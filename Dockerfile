# Briker PTT V.4 — Rust + Opus relay, satu binary
FROM rust:1-slim AS build
WORKDIR /src
COPY Cargo.toml ./
COPY src ./src
RUN cargo build --release && strip target/release/briker-ptt

FROM debian:bookworm-slim
RUN useradd -r -u 10001 briker && mkdir -p /data /app && chown -R briker /data /app
WORKDIR /app
COPY --from=build /src/target/release/briker-ptt /app/briker-ptt
COPY web.html icon-192.png ./
COPY Briker_PTT_V4.apk ./
ENV PORT=8096 BRIKER_DB=/data/briker.db BRIKER_WEB=/app/web.html BRIKER_ICON=/app/icon-192.png BRIKER_APK=/app/Briker_PTT_V4.apk
VOLUME ["/data"]
EXPOSE 8096
USER briker
CMD ["/app/briker-ptt"]
