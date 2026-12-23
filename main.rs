//! Briker PTT V.4 — server Rust async + relay frame Opus.
//! Akun daftar sendiri / dibuat admin, foto profil kecil, channel user maks 1
//! (kadaluarsa 24 jam), channel permanen admin, colek/buzz, floor control 40 detik.
//! Audio Opus diteruskan apa adanya (tanpa transcode), TIDAK disimpan.
//! Data tersimpan hanya akun, foto profil kecil, daftar channel, sesi (SQLite).
use axum::{
    extract::{
        ws::{Message, WebSocket, WebSocketUpgrade},
        State,
    },
    http::{header, HeaderMap, StatusCode},
    response::{IntoResponse, Response},
    routing::{get, post},
    Json, Router,
};
use base64::{engine::general_purpose::STANDARD as B64, Engine};
use futures_util::{SinkExt, StreamExt};
use hmac::{Hmac, Mac};
use rusqlite::{params, Connection, OptionalExtension};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::HashMap,
    sync::{Arc, Mutex},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
use tokio::sync::mpsc;

const MAX_TALK_SECS: u64 = 40;
const MAX_FRAME: usize = 64 * 1024;
const MAX_PHOTO: usize = 30 * 1024;
const CHANNEL_TTL: i64 = 24 * 3600;
const SESSION_TTL: i64 = 30 * 86400;
const PBKDF2_ITERS: u32 = 120_000;

fn now() -> i64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs() as i64
}
fn rand_bytes(n: usize) -> Vec<u8> {
    use std::io::Read;
    let mut b = vec![0u8; n];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut b))
        .expect("urandom");
    b
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn sha256_hex(s: &str) -> String {
    hex(&Sha256::digest(s.as_bytes()))
}
/// PBKDF2-HMAC-SHA256 (kompatibel format V.3: salt hex, hash hex, 120rb iterasi)
fn hash_pass(pw: &str, salt_hex: &str) -> String {
    let salt: Vec<u8> = (0..salt_hex.len())
        .step_by(2)
        .filter_map(|i| u8::from_str_radix(salt_hex.get(i..i + 2)?, 16).ok())
        .collect();
    let mut u = {
        let mut m = Hmac::<Sha256>::new_from_slice(pw.as_bytes()).unwrap();
        m.update(&salt);
        m.update(&1u32.to_be_bytes());
        m.finalize().into_bytes()
    };
    let mut out = u;
    for _ in 1..PBKDF2_ITERS {
        let mut m = Hmac::<Sha256>::new_from_slice(pw.as_bytes()).unwrap();
        m.update(&u);
        u = m.finalize().into_bytes();
        for i in 0..32 {
            out[i] ^= u[i];
        }
    }
    hex(&out)
}
fn ct_eq(a: &str, b: &str) -> bool {
    a.len() == b.len() && a.bytes().zip(b.bytes()).fold(0u8, |acc, (x, y)| acc | (x ^ y)) == 0
}

// ---------------- state ----------------
#[derive(Clone)]
struct User {
    username: String,
    role: String,
}
struct Member {
    id: u64,
    username: String,
    tx: mpsc::UnboundedSender<Message>,
}
#[derive(Default)]
struct Room {
    members: Vec<Member>,
    talker: Option<u64>,
    talker_name: String,
    since: Option<Instant>,
}
struct App {
    db: Mutex<Connection>,
    rooms: Mutex<HashMap<String, Room>>,
    next_id: Mutex<u64>,
    /// rate limit login/daftar: ip -> (jumlah, jendela mulai)
    rate: Mutex<HashMap<String, (u32, Instant)>>,
}
type Shared = Arc<App>;

impl App {
    fn cleanup(&self) {
        let db = self.db.lock().unwrap();
        let _ = db.execute(
            "DELETE FROM channels WHERE permanent=0 AND expires_at IS NOT NULL AND expires_at<?1",
            params![now()],
        );
        let _ = db.execute("DELETE FROM sessions WHERE expires_at<?1", params![now()]);
    }
    fn channels_json(&self) -> Value {
        self.cleanup();
        let db = self.db.lock().unwrap();
        let mut st = db
            .prepare("SELECT name,owner,permanent,expires_at FROM channels ORDER BY permanent DESC,name")
            .unwrap();
        let rows = st
            .query_map([], |r| {
                Ok(json!({"name":r.get::<_,String>(0)?,"owner":r.get::<_,Option<String>>(1)?,
                          "permanent":r.get::<_,i64>(2)?!=0,"expires_at":r.get::<_,Option<i64>>(3)?}))
            })
            .unwrap();
        json!(rows.filter_map(|r| r.ok()).collect::<Vec<_>>())
    }
    fn user_by_token(&self, token: &str) -> Option<User> {
        if token.is_empty() {
            return None;
        }
        let db = self.db.lock().unwrap();
        db.query_row(
            "SELECT u.username,u.role FROM sessions s JOIN users u ON u.username=s.username \
             WHERE s.token_hash=?1 AND s.expires_at>?2",
            params![sha256_hex(token), now()],
            |r| Ok(User { username: r.get(0)?, role: r.get(1)? }),
        )
        .optional()
        .ok()
        .flatten()
    }
    fn new_session(&self, username: &str) -> String {
        let token = B64.encode(rand_bytes(32)).replace('+', "-").replace('/', "_").trim_end_matches('=').to_string();
        let db = self.db.lock().unwrap();
        let _ = db.execute(
            "INSERT INTO sessions(token_hash,username,expires_at) VALUES(?1,?2,?3)",
            params![sha256_hex(&token), username, now() + SESSION_TTL],
        );
        token
    }
    fn create_user(&self, username: &str, pw: &str, role: &str) -> Result<String, String> {
        let u = username.trim().to_lowercase();
        if u.len() < 3 || u.len() > 24 || !u.chars().all(|c| c.is_alphanumeric() || "._-".contains(c)) {
            return Err("Nama user 3-24 huruf/angka/titik/strip".into());
        }
        if pw.len() < 6 {
            return Err("Password minimal 6 karakter".into());
        }
        let salt = hex(&rand_bytes(16));
        let db = self.db.lock().unwrap();
        db.execute(
            "INSERT INTO users(username,pass_hash,salt,role,created) VALUES(?1,?2,?3,?4,?5)",
            params![u, hash_pass(pw, &salt), salt, role, now()],
        )
        .map_err(|_| "Nama user sudah dipakai".to_string())?;
        Ok(u)
    }
    fn verify_user(&self, username: &str, pw: &str) -> Option<User> {
        let (hash, salt, role, name) = {
            let db = self.db.lock().unwrap();
            db.query_row(
                "SELECT pass_hash,salt,role,username FROM users WHERE username=?1",
                params![username.trim().to_lowercase()],
                |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?, r.get::<_, String>(2)?, r.get::<_, String>(3)?)),
            )
            .optional()
            .ok()
            .flatten()?
        };
        if ct_eq(&hash_pass(pw, &salt), &hash) {
            Some(User { username: name, role })
        } else {
            None
        }
    }
    fn rate_ok(&self, ip: &str) -> bool {
        let mut rate = self.rate.lock().unwrap();
        let e = rate.entry(ip.to_string()).or_insert((0, Instant::now()));
        if e.1.elapsed() > Duration::from_secs(60) {
            *e = (0, Instant::now());
        }
        e.0 += 1;
        e.0 <= 30 // maks 30 percobaan login/daftar per menit per IP
    }
    fn broadcast(&self, channel: &str, msg: Message, skip: Option<u64>) {
        let txs: Vec<_> = {
            let rooms = self.rooms.lock().unwrap();
            match rooms.get(channel) {
                Some(r) => r.members.iter().filter(|m| Some(m.id) != skip).map(|m| m.tx.clone()).collect(),
                None => vec![],
            }
        };
        for tx in txs {
            let _ = tx.send(msg.clone());
        }
    }
    fn presence(&self, channel: &str) {
        let names: Vec<String> = {
            let rooms = self.rooms.lock().unwrap();
            rooms.get(channel).map(|r| r.members.iter().map(|m| m.username.clone()).collect()).unwrap_or_default()
        };
        let users: Vec<Value> = names
            .iter()
            .map(|n| {
                let photo = {
                    let db = self.db.lock().unwrap();
                    db.query_row("SELECT photo FROM users WHERE username=?1", params![n], |r| {
                        r.get::<_, Option<Vec<u8>>>(0)
                    })
                    .optional()
                    .ok()
                    .flatten()
                    .flatten()
                };
                json!({"name":n,"photo":photo.map(|p| B64.encode(p)).unwrap_or_default()})
            })
            .collect();
        self.broadcast(channel, Message::Text(json!({"t":"presence","users":users}).to_string().into()), None);
    }
    fn release_floor(&self, channel: &str, who_id: u64, who_name: &str, reason: &str) -> bool {
        {
            let mut rooms = self.rooms.lock().unwrap();
            match rooms.get_mut(channel) {
                Some(r) if r.talker == Some(who_id) => {
                    r.talker = None;
                    r.since = None;
                }
                _ => return false,
            }
        }
        self.broadcast(
            channel,
            Message::Text(json!({"t":"end","from":who_name,"reason":reason}).to_string().into()),
            None,
        );
        true
    }
}

// ---------------- HTTP helpers ----------------
fn err(code: StatusCode, msg: &str) -> Response {
    (code, Json(json!({"ok":false,"error":msg}))).into_response()
}
fn ok(v: Value) -> Response {
    Json(v).into_response()
}
fn bearer(h: &HeaderMap) -> String {
    h.get(header::AUTHORIZATION)
        .and_then(|v| v.to_str().ok())
        .and_then(|s| s.strip_prefix("Bearer ").or_else(|| s.strip_prefix("bearer ")))
        .unwrap_or("")
        .to_string()
}
fn client_ip(h: &HeaderMap) -> String {
    h.get("x-forwarded-for")
        .and_then(|v| v.to_str().ok())
        .and_then(|s| s.split(',').next())
        .unwrap_or("unknown")
        .trim()
        .to_string()
}
#[derive(Deserialize, Default)]
struct AuthIn {
    username: Option<String>,
    user: Option<String>,
    password: Option<String>,
    pass: Option<String>,
}
impl AuthIn {
    fn u(&self) -> String {
        self.username.clone().or_else(|| self.user.clone()).unwrap_or_default()
    }
    fn p(&self) -> String {
        self.password.clone().or_else(|| self.pass.clone()).unwrap_or_default()
    }
}

async fn health() -> Response {
    ok(json!({"ok":true,"app":"Briker PTT V.4","codec":"opus"}))
}
async fn register(State(app): State<Shared>, h: HeaderMap, Json(d): Json<AuthIn>) -> Response {
    if !app.rate_ok(&client_ip(&h)) {
        return err(StatusCode::TOO_MANY_REQUESTS, "Terlalu banyak percobaan, tunggu sebentar");
    }
    match app.create_user(&d.u(), &d.p(), "user") {
        Ok(u) => ok(json!({"ok":true,"token":app.new_session(&u),"username":u,"role":"user"})),
        Err(e) => err(StatusCode::BAD_REQUEST, &e),
    }
}
async fn login(State(app): State<Shared>, h: HeaderMap, Json(d): Json<AuthIn>) -> Response {
    if !app.rate_ok(&client_ip(&h)) {
        return err(StatusCode::TOO_MANY_REQUESTS, "Terlalu banyak percobaan, tunggu sebentar");
    }
    match app.verify_user(&d.u(), &d.p()) {
        Some(u) => ok(json!({"ok":true,"token":app.new_session(&u.username),"username":u.username,"role":u.role})),
        None => err(StatusCode::UNAUTHORIZED, "Nama user atau password salah"),
    }
}
async fn logout(State(app): State<Shared>, h: HeaderMap) -> Response {
    let db = app.db.lock().unwrap();
    let _ = db.execute("DELETE FROM sessions WHERE token_hash=?1", params![sha256_hex(&bearer(&h))]);
    ok(json!({"ok":true}))
}
fn me(app: &Shared, h: &HeaderMap) -> Option<User> {
    app.user_by_token(&bearer(h))
}
async fn channels_get(State(app): State<Shared>, h: HeaderMap) -> Response {
    if me(&app, &h).is_none() {
        return err(StatusCode::UNAUTHORIZED, "Silakan login dulu");
    }
    ok(json!({"ok":true,"channels":app.channels_json()}))
}
#[derive(Deserialize, Default)]
struct ChanIn {
    name: Option<String>,
    permanent: Option<bool>,
}
async fn channels_post(State(app): State<Shared>, h: HeaderMap, Json(d): Json<ChanIn>) -> Response {
    let Some(me) = me(&app, &h) else { return err(StatusCode::UNAUTHORIZED, "Silakan login dulu") };
    let name: String = d.name.unwrap_or_default().trim().to_lowercase().chars().take(32).collect();
    let permanent = d.permanent.unwrap_or(false) && me.role == "admin";
    if name.len() < 3 {
        return err(StatusCode::BAD_REQUEST, "Nama channel minimal 3 huruf");
    }
    app.cleanup();
    {
        let db = app.db.lock().unwrap();
        if me.role != "admin" {
            let mine: i64 = db
                .query_row("SELECT COUNT(*) FROM channels WHERE owner=?1 AND permanent=0", params![me.username], |r| r.get(0))
                .unwrap_or(0);
            if mine >= 1 {
                return err(StatusCode::BAD_REQUEST, "Anda sudah punya 1 channel. Tunggu kadaluarsa 24 jam atau hapus dulu.");
            }
        }
        if db
            .execute(
                "INSERT INTO channels(name,owner,permanent,expires_at,created) VALUES(?1,?2,?3,?4,?5)",
                params![name, me.username, permanent as i64, if permanent { None } else { Some(now() + CHANNEL_TTL) }, now()],
            )
            .is_err()
        {
            return err(StatusCode::BAD_REQUEST, "Nama channel sudah dipakai");
        }
    }
    ok(json!({"ok":true,"channels":app.channels_json()}))
}
async fn channels_delete(State(app): State<Shared>, h: HeaderMap, Json(d): Json<ChanIn>) -> Response {
    let Some(me) = me(&app, &h) else { return err(StatusCode::UNAUTHORIZED, "Silakan login dulu") };
    let name = d.name.unwrap_or_default().trim().to_lowercase();
    {
        let db = app.db.lock().unwrap();
        let owner: Option<Option<String>> = db
            .query_row("SELECT owner FROM channels WHERE name=?1", params![name], |r| r.get(0))
            .optional()
            .ok()
            .flatten()
            .map(Some);
        match owner {
            None => return err(StatusCode::NOT_FOUND, "Channel tidak ada"),
            Some(o) if me.role != "admin" && o.as_deref() != Some(me.username.as_str()) => {
                return err(StatusCode::FORBIDDEN, "Bukan channel Anda")
            }
            _ => {}
        }
        let _ = db.execute("DELETE FROM channels WHERE name=?1", params![name]);
    }
    ok(json!({"ok":true,"channels":app.channels_json()}))
}
#[derive(Deserialize, Default)]
struct PhotoIn {
    photo: Option<String>,
}
async fn photo_post(State(app): State<Shared>, h: HeaderMap, Json(d): Json<PhotoIn>) -> Response {
    let Some(me) = me(&app, &h) else { return err(StatusCode::UNAUTHORIZED, "Silakan login dulu") };
    let raw = match B64.decode(d.photo.unwrap_or_default()) {
        Ok(r) => r,
        Err(_) => return err(StatusCode::BAD_REQUEST, "Foto tidak valid"),
    };
    if raw.len() > MAX_PHOTO {
        return err(StatusCode::BAD_REQUEST, "Foto terlalu besar, maks 30 KB");
    }
    let db = app.db.lock().unwrap();
    let _ = db.execute("UPDATE users SET photo=?1 WHERE username=?2", params![raw, me.username]);
    ok(json!({"ok":true}))
}
#[derive(Deserialize, Default)]
struct PassIn {
    old: Option<String>,
    new: Option<String>,
}
async fn password_post(State(app): State<Shared>, h: HeaderMap, Json(d): Json<PassIn>) -> Response {
    let Some(me) = me(&app, &h) else { return err(StatusCode::UNAUTHORIZED, "Silakan login dulu") };
    if app.verify_user(&me.username, &d.old.unwrap_or_default()).is_none() {
        return err(StatusCode::UNAUTHORIZED, "Password lama salah");
    }
    let new = d.new.unwrap_or_default();
    if new.len() < 6 {
        return err(StatusCode::BAD_REQUEST, "Password baru minimal 6 karakter");
    }
    let salt = hex(&rand_bytes(16));
    let db = app.db.lock().unwrap();
    let _ = db.execute(
        "UPDATE users SET pass_hash=?1,salt=?2 WHERE username=?3",
        params![hash_pass(&new, &salt), salt, me.username],
    );
    ok(json!({"ok":true}))
}
// ---- admin ----
fn admin(app: &Shared, h: &HeaderMap) -> Option<User> {
    me(app, h).filter(|u| u.role == "admin")
}
async fn admin_users_get(State(app): State<Shared>, h: HeaderMap) -> Response {
    if admin(&app, &h).is_none() {
        return err(StatusCode::FORBIDDEN, "Khusus admin");
    }
    let db = app.db.lock().unwrap();
    let mut st = db.prepare("SELECT username,role,LENGTH(photo) FROM users ORDER BY username").unwrap();
    let rows = st
        .query_map([], |r| {
            Ok(json!({"username":r.get::<_,String>(0)?,"role":r.get::<_,String>(1)?,
                      "photo_kb":((r.get::<_,Option<i64>>(2)?.unwrap_or(0) as f64)/1024.0*10.0).round()/10.0}))
        })
        .unwrap();
    ok(json!({"ok":true,"users":rows.filter_map(|r| r.ok()).collect::<Vec<_>>()}))
}
#[derive(Deserialize, Default)]
struct AdminUserIn {
    username: Option<String>,
    password: Option<String>,
    role: Option<String>,
}
async fn admin_users_post(State(app): State<Shared>, h: HeaderMap, Json(d): Json<AdminUserIn>) -> Response {
    if admin(&app, &h).is_none() {
        return err(StatusCode::FORBIDDEN, "Khusus admin");
    }
    let role = if d.role.as_deref() == Some("admin") { "admin" } else { "user" };
    match app.create_user(&d.username.unwrap_or_default(), &d.password.unwrap_or_default(), role) {
        Ok(_) => ok(json!({"ok":true})),
        Err(e) => err(StatusCode::BAD_REQUEST, &e),
    }
}
async fn admin_users_delete(State(app): State<Shared>, h: HeaderMap, Json(d): Json<AdminUserIn>) -> Response {
    let Some(me) = admin(&app, &h) else { return err(StatusCode::FORBIDDEN, "Khusus admin") };
    let target = d.username.unwrap_or_default().trim().to_lowercase();
    if target == me.username {
        return err(StatusCode::BAD_REQUEST, "Tidak bisa menghapus diri sendiri");
    }
    let db = app.db.lock().unwrap();
    let _ = db.execute("DELETE FROM users WHERE username=?1", params![target]);
    let _ = db.execute("DELETE FROM sessions WHERE username=?1", params![target]);
    ok(json!({"ok":true}))
}
async fn admin_users_reset(State(app): State<Shared>, h: HeaderMap, Json(d): Json<AdminUserIn>) -> Response {
    if admin(&app, &h).is_none() {
        return err(StatusCode::FORBIDDEN, "Khusus admin");
    }
    let target = d.username.unwrap_or_default().trim().to_lowercase();
    let new = d.password.unwrap_or_default();
    if new.len() < 6 {
        return err(StatusCode::BAD_REQUEST, "Password minimal 6 karakter");
    }
    let salt = hex(&rand_bytes(16));
    let db = app.db.lock().unwrap();
    let n = db
        .execute("UPDATE users SET pass_hash=?1,salt=?2 WHERE username=?3", params![hash_pass(&new, &salt), salt, target])
        .unwrap_or(0);
    let _ = db.execute("DELETE FROM sessions WHERE username=?1", params![target]);
    if n == 0 {
        return err(StatusCode::NOT_FOUND, "User tidak ada");
    }
    ok(json!({"ok":true}))
}
async fn admin_chan_permanent(State(app): State<Shared>, h: HeaderMap, Json(d): Json<ChanIn>) -> Response {
    if admin(&app, &h).is_none() {
        return err(StatusCode::FORBIDDEN, "Khusus admin");
    }
    let name = d.name.unwrap_or_default().trim().to_lowercase();
    let n = {
        let db = app.db.lock().unwrap();
        db.execute("UPDATE channels SET permanent=1,expires_at=NULL WHERE name=?1", params![name]).unwrap_or(0)
    };
    if n == 0 {
        return err(StatusCode::NOT_FOUND, "Channel tidak ada");
    }
    ok(json!({"ok":true,"channels":app.channels_json()}))
}

// ---------------- static ----------------
fn env_path(key: &str, default: &str) -> String {
    std::env::var(key).unwrap_or_else(|_| default.to_string())
}
async fn index() -> Response {
    match tokio::fs::read(env_path("BRIKER_WEB", "/app/web.html")).await {
        Ok(b) => ([(header::CONTENT_TYPE, "text/html; charset=utf-8")], b).into_response(),
        Err(_) => err(StatusCode::NOT_FOUND, "web.html belum ada"),
    }
}
async fn manifest() -> Response {
    (
        [(header::CONTENT_TYPE, "application/manifest+json")],
        json!({"name":"Briker PTT V.4","short_name":"Briker","start_url":"/","display":"standalone",
               "background_color":"#f4f8f7","theme_color":"#0d5c63",
               "icons":[{"src":"/icon-192.png","sizes":"192x192","type":"image/png"}]})
        .to_string(),
    )
        .into_response()
}
async fn sw() -> Response {
    ([(header::CONTENT_TYPE, "application/javascript")], "self.addEventListener('fetch',function(e){});").into_response()
}
async fn icon() -> Response {
    match tokio::fs::read(env_path("BRIKER_ICON", "/app/icon-192.png")).await {
        Ok(b) => ([(header::CONTENT_TYPE, "image/png")], b).into_response(),
        Err(_) => err(StatusCode::NOT_FOUND, "ikon belum ada"),
    }
}
async fn apk() -> Response {
    match tokio::fs::read(env_path("BRIKER_APK", "/app/Briker_PTT_V4.apk")).await {
        Ok(b) => (
            [
                (header::CONTENT_TYPE, "application/vnd.android.package-archive"),
                (header::CONTENT_DISPOSITION, "attachment; filename=Briker_PTT_V4.apk"),
            ],
            b,
        )
            .into_response(),
        Err(_) => err(StatusCode::NOT_FOUND, "File APK belum ada di server"),
    }
}

// ---------------- WebSocket ----------------
async fn ws_upgrade(State(app): State<Shared>, ws: WebSocketUpgrade) -> Response {
    ws.max_message_size(MAX_FRAME)
        .max_frame_size(MAX_FRAME)
        .on_upgrade(move |socket| handle_ws(app, socket))
}

async fn handle_ws(app: Shared, socket: WebSocket) {
    let (mut sink, mut stream) = socket.split();
    let (tx, mut rx) = mpsc::unbounded_channel::<Message>();
    let send_task = tokio::spawn(async move {
        while let Some(m) = rx.recv().await {
            if sink.send(m).await.is_err() {
                break;
            }
        }
    });
    let my_id = {
        let mut n = app.next_id.lock().unwrap();
        *n += 1;
        *n
    };
    let mut username = String::new();
    let mut channel = String::new();
    let send_json = |tx: &mpsc::UnboundedSender<Message>, v: Value| {
        let _ = tx.send(Message::Text(v.to_string().into()));
    };
    while let Some(Ok(msg)) = stream.next().await {
        match msg {
            Message::Binary(data) => {
                if !channel.is_empty() {
                    let is_talker = {
                        let rooms = app.rooms.lock().unwrap();
                        rooms.get(&channel).map(|r| r.talker == Some(my_id)).unwrap_or(false)
                    };
                    if is_talker {
                        app.broadcast(&channel, Message::Binary(data), Some(my_id));
                    }
                }
            }
            Message::Text(text) => {
                let Ok(v) = serde_json::from_str::<Value>(&text) else { continue };
                match v.get("t").and_then(|t| t.as_str()).unwrap_or("") {
                    "join" => {
                        let token = v.get("token").and_then(|t| t.as_str()).unwrap_or("");
                        let Some(me) = app.user_by_token(token) else {
                            send_json(&tx, json!({"t":"error","error":"Sesi berakhir, login lagi"}));
                            break;
                        };
                        let ch = v.get("channel").and_then(|t| t.as_str()).unwrap_or("").trim().to_lowercase();
                        app.cleanup();
                        let exists = {
                            let db = app.db.lock().unwrap();
                            db.query_row("SELECT 1 FROM channels WHERE name=?1", params![ch], |_| Ok(()))
                                .optional()
                                .ok()
                                .flatten()
                                .is_some()
                        };
                        if !exists {
                            send_json(&tx, json!({"t":"error","error":"Channel tidak ada atau sudah kadaluarsa"}));
                            continue;
                        }
                        if !channel.is_empty() && channel != ch {
                            app.release_floor(&channel, my_id, &username, "pindah");
                            {
                                let mut rooms = app.rooms.lock().unwrap();
                                if let Some(r) = rooms.get_mut(&channel) {
                                    r.members.retain(|m| m.id != my_id);
                                }
                            }
                            app.presence(&channel);
                        }
                        username = me.username;
                        channel = ch;
                        {
                            let mut rooms = app.rooms.lock().unwrap();
                            let r = rooms.entry(channel.clone()).or_default();
                            r.members.retain(|m| m.id != my_id);
                            r.members.push(Member { id: my_id, username: username.clone(), tx: tx.clone() });
                        }
                        send_json(&tx, json!({"t":"joined","channel":channel,"max_talk":MAX_TALK_SECS,"codec":"opus"}));
                        app.presence(&channel);
                    }
                    "floor" if !channel.is_empty() => {
                        let (granted, busy) = {
                            let mut rooms = app.rooms.lock().unwrap();
                            match rooms.get_mut(&channel) {
                                Some(r) if r.talker.is_none() => {
                                    r.talker = Some(my_id);
                                    r.talker_name = username.clone();
                                    r.since = Some(Instant::now());
                                    (true, String::new())
                                }
                                Some(r) => (false, r.talker_name.clone()),
                                None => (false, String::new()),
                            }
                        };
                        if granted {
                            send_json(&tx, json!({"t":"grant","max_talk":MAX_TALK_SECS}));
                            app.broadcast(
                                &channel,
                                Message::Text(json!({"t":"talking","from":username}).to_string().into()),
                                Some(my_id),
                            );
                        } else {
                            send_json(&tx, json!({"t":"busy","from":busy}));
                        }
                    }
                    "release" if !channel.is_empty() => {
                        app.release_floor(&channel, my_id, &username, "release");
                    }
                    "buzz" if !channel.is_empty() => {
                        let target = v.get("to").and_then(|t| t.as_str()).unwrap_or("").trim().to_lowercase();
                        let txs: Vec<_> = {
                            let rooms = app.rooms.lock().unwrap();
                            rooms
                                .get(&channel)
                                .map(|r| {
                                    r.members
                                        .iter()
                                        .filter(|m| m.username == target && m.id != my_id)
                                        .map(|m| m.tx.clone())
                                        .collect()
                                })
                                .unwrap_or_default()
                        };
                        for t in txs {
                            send_json(&t, json!({"t":"buzz","from":username,"channel":channel}));
                        }
                    }
                    "ping" => send_json(&tx, json!({"t":"pong"})),
                    _ => {}
                }
            }
            Message::Close(_) => break,
            _ => {}
        }
    }
    if !channel.is_empty() {
        app.release_floor(&channel, my_id, &username, "disconnect");
        {
            let mut rooms = app.rooms.lock().unwrap();
            if let Some(r) = rooms.get_mut(&channel) {
                r.members.retain(|m| m.id != my_id);
                if r.members.is_empty() {
                    rooms.remove(&channel);
                }
            }
        }
        app.presence(&channel);
    }
    send_task.abort();
}

async fn security_headers(req: axum::extract::Request, next: axum::middleware::Next) -> Response {
    let mut res = next.run(req).await;
    let h = res.headers_mut();
    h.insert("strict-transport-security", "max-age=31536000; includeSubDomains".parse().unwrap());
    h.insert("x-content-type-options", "nosniff".parse().unwrap());
    h.insert("x-frame-options", "DENY".parse().unwrap());
    h.insert("referrer-policy", "no-referrer".parse().unwrap());
    res
}

#[tokio::main]
async fn main() {
    let db_path = env_path("BRIKER_DB", "/data/briker.db");
    if let Some(dir) = std::path::Path::new(&db_path).parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    let conn = Connection::open(&db_path).expect("buka SQLite");
    conn.execute_batch(
        "CREATE TABLE IF NOT EXISTS users(id INTEGER PRIMARY KEY, username TEXT UNIQUE NOT NULL,
           pass_hash TEXT NOT NULL, salt TEXT NOT NULL, role TEXT NOT NULL DEFAULT 'user',
           photo BLOB, created INTEGER);
         CREATE TABLE IF NOT EXISTS channels(id INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL,
           owner TEXT, permanent INTEGER NOT NULL DEFAULT 0, expires_at INTEGER, created INTEGER);
         CREATE TABLE IF NOT EXISTS sessions(token_hash TEXT PRIMARY KEY, username TEXT NOT NULL, expires_at INTEGER);
         PRAGMA journal_mode=WAL;",
    )
    .expect("skema");
    let app = Arc::new(App {
        db: Mutex::new(conn),
        rooms: Mutex::new(HashMap::new()),
        next_id: Mutex::new(0),
        rate: Mutex::new(HashMap::new()),
    });
    {
        let db = app.db.lock().unwrap();
        let _ = db.execute(
            "INSERT OR IGNORE INTO channels(name,owner,permanent,created) VALUES('umum','admin',1,?1)",
            params![now()],
        );
    }
    let admin_user = std::env::var("BRIKER_ADMIN_USER").unwrap_or_else(|_| "admin".into()).trim().to_lowercase();
    let admin_pass = std::env::var("BRIKER_ADMIN_PASS").unwrap_or_default();
    if !admin_pass.is_empty() {
        let exists = {
            let db = app.db.lock().unwrap();
            db.query_row("SELECT 1 FROM users WHERE username=?1", params![admin_user], |_| Ok(()))
                .optional()
                .ok()
                .flatten()
                .is_some()
        };
        if !exists {
            let _ = app.create_user(&admin_user, &admin_pass, "admin");
            println!("admin awal dibuat: {admin_user}");
        }
    }
    // watchdog: batas 40 detik + bersih-bersih
    {
        let app = app.clone();
        tokio::spawn(async move {
            loop {
                tokio::time::sleep(Duration::from_millis(500)).await;
                let expired: Vec<(String, u64, String)> = {
                    let rooms = app.rooms.lock().unwrap();
                    rooms
                        .iter()
                        .filter(|(_, r)| r.since.map(|s| s.elapsed() >= Duration::from_secs(MAX_TALK_SECS)).unwrap_or(false))
                        .map(|(n, r)| (n.clone(), r.talker.unwrap_or(0), r.talker_name.clone()))
                        .collect()
                };
                for (ch, id, name) in expired {
                    app.release_floor(&ch, id, &name, "timeout40");
                }
                app.cleanup();
            }
        });
    }
    let router = Router::new()
        .route("/", get(index))
        .route("/index.html", get(index))
        .route("/health", get(health))
        .route("/manifest.json", get(manifest))
        .route("/sw.js", get(sw))
        .route("/icon-192.png", get(icon))
        .route("/download/Briker_PTT_V4.apk", get(apk))
        .route("/ws", get(ws_upgrade))
        .route("/api/register", post(register))
        .route("/api/login", post(login))
        .route("/api/logout", post(logout))
        .route("/api/channels", get(channels_get).post(channels_post))
        .route("/api/channels/delete", post(channels_delete))
        .route("/api/photo", post(photo_post))
        .route("/api/password", post(password_post))
        .route("/api/admin/users", get(admin_users_get).post(admin_users_post))
        .route("/api/admin/users/delete", post(admin_users_delete))
        .route("/api/admin/users/reset", post(admin_users_reset))
        .route("/api/admin/channels/permanent", post(admin_chan_permanent))
        .layer(axum::middleware::from_fn(security_headers))
        .layer(axum::extract::DefaultBodyLimit::max(256 * 1024))
        .with_state(app);
    let port: u16 = std::env::var("PORT").ok().and_then(|p| p.parse().ok()).unwrap_or(8096);
    let listener = tokio::net::TcpListener::bind(("0.0.0.0", port)).await.expect("bind");
    println!("Briker PTT V.4 (Rust+Opus) jalan di 0.0.0.0:{port} (audio tidak disimpan)");
    axum::serve(listener, router).await.expect("serve");
}
