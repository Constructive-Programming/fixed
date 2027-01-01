# Stateless compile-to-WASM backend for fixed.constructive.dev/playground.html.
#
# Build from the repository root after running `sbt nativeImage`:
#   docker build -f playground/Dockerfile -t fixed-playground .
#
# Run locally:
#   docker run --rm -p 8080:8080 fixed-playground

FROM node:24.14.0-bookworm-slim

ARG WASI_SDK_MAJOR=35
ARG WASI_SDK_VERSION=35.0
ARG WASI_SDK_ARCH=x86_64-linux

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl \
    && rm -rf /var/lib/apt/lists/* \
    && curl --proto '=https' --tlsv1.2 -fsSL \
         "https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-${WASI_SDK_MAJOR}/wasi-sdk-${WASI_SDK_VERSION}-${WASI_SDK_ARCH}.tar.gz" \
       | tar -xz -C /opt \
    && ln -s "/opt/wasi-sdk-${WASI_SDK_VERSION}-${WASI_SDK_ARCH}" /opt/wasi-sdk \
    && groupadd --system playground \
    && useradd --system --gid playground --create-home --home-dir /home/playground playground

WORKDIR /app

# Copy the prebuilt ahead-of-time native-image compiler binary + licences + API server.
COPY target/native/fixed /usr/local/bin/fixed
COPY target/native/licenses /usr/local/share/fixed/licenses
COPY playground/server.mjs /app/server.mjs

RUN chmod 0755 /usr/local/bin/fixed \
    && mkdir -p /home/playground/.cache \
    && chown -R playground:playground /app /home/playground

ENV PORT=8080 \
    HOST=0.0.0.0 \
    FIXED_BIN=/usr/local/bin/fixed \
    WASI_SDK_PATH=/opt/wasi-sdk \
    XDG_CACHE_HOME=/home/playground/.cache \
    ALLOWED_ORIGINS=https://fixed.constructive.dev

USER playground

# Pre-warm the WASI runtime bitcode cache so the first request compiles in ~150 ms.
RUN printf 'use std.io.Console\nfn main() -> () with Console =\n    Console.printLine("ok")\n' > /tmp/warmup.fixed \
    && /usr/local/bin/fixed ship --no-prop-cache --target=wasm32-wasip1 /tmp/warmup.fixed -o /tmp/warmup.wasm \
    && rm -f /tmp/warmup.fixed /tmp/warmup.wasm

EXPOSE 8080

HEALTHCHECK --interval=30s --timeout=3s --start-period=5s --retries=3 \
    CMD node -e "fetch('http://127.0.0.1:8080/health').then(r => process.exit(r.ok ? 0 : 1)).catch(() => process.exit(1))"

CMD ["node", "/app/server.mjs"]
