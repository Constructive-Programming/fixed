#!/bin/sh
# Fixed compiler installer.
# Downloads a packaged native-image release from GitHub Releases, verifies its
# SHA-256 checksum, and installs `fixed` + third-party licenses.
#
# Usage:
#   curl -fsSL https://fixed.constructive.dev/install.sh | sh
#
# Environment overrides:
#   FIXED_VERSION      Release tag to install (default: latest release)
#   FIXED_INSTALL_DIR  Install prefix (default: "$HOME/.local")
#   FIXED_REPO         GitHub repository (default: "Constructive-Programming/fixed")

set -eu

REPO="${FIXED_REPO:-Constructive-Programming/fixed}"
PREFIX="${FIXED_INSTALL_DIR:-${HOME}/.local}"
BIN_DIR="${PREFIX}/bin"
LICENSE_DIR="${PREFIX}/share/fixed/licenses"
VERSION="${FIXED_VERSION:-}"

say() {
    printf '%s\n' "$*"
}

err() {
    printf 'error: %s\n' "$*" >&2
    exit 1
}

need_cmd() {
    command -v "$1" >/dev/null 2>&1 || err "required command not found: $1"
}

# Validate user-overridable inputs against a strict allowlist so they cannot
# manipulate URLs or paths.
validate_token() {
    label="$1"
    value="$2"
    case "$value" in
        ""|*[!A-Za-z0-9._/-]*|*..*)
            err "invalid ${label}: ${value}"
            ;;
    esac
}

detect_target() {
    os="$(uname -s)"
    arch="$(uname -m)"

    case "$os" in
        Linux)  os_part="linux" ;;
        Darwin) os_part="darwin" ;;
        *)      err "unsupported operating system: ${os} (see https://fixed.constructive.dev/contributing.html to build from source)" ;;
    esac

    case "$arch" in
        x86_64|amd64)   arch_part="x86_64" ;;
        aarch64|arm64)  arch_part="aarch64" ;;
        *)              err "unsupported CPU architecture: ${arch} (see https://fixed.constructive.dev/contributing.html to build from source)" ;;
    esac

    printf '%s-%s' "$os_part" "$arch_part"
}

fetch() {
    url="$1"
    dest="$2"
    curl --proto '=https' --tlsv1.2 -fsSL -o "$dest" "$url"
}

resolve_latest_version() {
    # Follow GitHub's /releases/latest redirect to obtain the tag without needing
    # API rate limits or jq.
    latest_url="$(curl --proto '=https' --tlsv1.2 -fsSLI -o /dev/null -w '%{url_effective}' "https://github.com/${REPO}/releases/latest")" \
        || err "failed to look up the latest release at https://github.com/${REPO}/releases"
    tag="${latest_url##*/}"
    case "$tag" in
        ""|latest|releases)
            err "no published release found yet at https://github.com/${REPO}/releases (see https://fixed.constructive.dev/contributing.html to build from source)"
            ;;
    esac
    printf '%s' "$tag"
}

verify_sha256() {
    archive_path="$1"
    checksum_path="$2"

    expected="$(awk 'NR==1 { print $1 }' "$checksum_path")"
    case "$expected" in
        [0-9a-fA-F]*) ;;
        *) err "malformed checksum file" ;;
    esac
    if [ "${#expected}" -ne 64 ]; then
        err "unexpected SHA-256 length in checksum file"
    fi

    if command -v sha256sum >/dev/null 2>&1; then
        actual="$(sha256sum "$archive_path" | awk '{ print $1 }')"
    elif command -v shasum >/dev/null 2>&1; then
        actual="$(shasum -a 256 "$archive_path" | awk '{ print $1 }')"
    elif command -v openssl >/dev/null 2>&1; then
        actual="$(openssl dgst -sha256 "$archive_path" | awk '{ print $NF }')"
    else
        err "no SHA-256 tool found (need sha256sum, shasum, or openssl)"
    fi

    if [ "$actual" != "$expected" ]; then
        err "SHA-256 mismatch for ${archive_path}: expected ${expected}, got ${actual}"
    fi
}

main() {
    need_cmd curl
    need_cmd tar
    need_cmd mktemp
    need_cmd awk

    validate_token "repository" "$REPO"
    target="$(detect_target)"

    if [ -z "$VERSION" ]; then
        say "Looking up latest Fixed release..."
        VERSION="$(resolve_latest_version)"
    fi
    validate_token "version" "$VERSION"

    archive_name="fixed-${VERSION}-${target}.tar.gz"
    base_url="https://github.com/${REPO}/releases/download/${VERSION}"

    tmp_dir="$(mktemp -d)"
    trap 'rm -rf "$tmp_dir"' EXIT INT TERM HUP

    say "Downloading ${archive_name} (${VERSION})..."
    fetch "${base_url}/${archive_name}" "${tmp_dir}/${archive_name}" \
        || err "failed to download ${base_url}/${archive_name} — check available platforms at https://github.com/${REPO}/releases/tag/${VERSION}"
    fetch "${base_url}/${archive_name}.sha256" "${tmp_dir}/${archive_name}.sha256" \
        || err "failed to download checksum ${base_url}/${archive_name}.sha256"

    say "Verifying SHA-256 checksum..."
    verify_sha256 "${tmp_dir}/${archive_name}" "${tmp_dir}/${archive_name}.sha256"

    extract_dir="${tmp_dir}/extract"
    mkdir -p "$extract_dir"
    tar -xzf "${tmp_dir}/${archive_name}" -C "$extract_dir"

    # Locate the extracted `fixed` binary (either at archive root or inside a single subdir).
    if [ -f "${extract_dir}/fixed" ]; then
        src_root="$extract_dir"
    elif [ -f "${extract_dir}/fixed-${VERSION}-${target}/fixed" ]; then
        src_root="${extract_dir}/fixed-${VERSION}-${target}"
    else
        err "archive did not contain the expected 'fixed' binary"
    fi

    mkdir -p "$BIN_DIR" "$LICENSE_DIR"
    cp "${src_root}/fixed" "${BIN_DIR}/fixed.tmp.$$"
    chmod 0755 "${BIN_DIR}/fixed.tmp.$$"
    mv "${BIN_DIR}/fixed.tmp.$$" "${BIN_DIR}/fixed"

    if [ -d "${src_root}/licenses" ]; then
        rm -rf "$LICENSE_DIR"
        mkdir -p "$LICENSE_DIR"
        cp -R "${src_root}/licenses/." "$LICENSE_DIR/"
    fi

    say ""
    say "Installed fixed ${VERSION} to ${BIN_DIR}/fixed"
    if [ -d "$LICENSE_DIR" ]; then
        say "Third-party licences installed to ${LICENSE_DIR}"
    fi

    case ":${PATH}:" in
        *":${BIN_DIR}:"*) ;;
        *)
            say ""
            say "Add ${BIN_DIR} to your PATH:"
            say "  export PATH=\"${BIN_DIR}:\$PATH\""
            ;;
    esac

    if ! command -v clang >/dev/null 2>&1; then
        say ""
        say "Note: 'clang' was not found on PATH."
        say "  - 'fixed file.fixed' (type-checking & proving) works right now."
        say "  - 'fixed ship' (native executables) requires clang."
    fi

    say ""
    say "Run 'fixed --help' to verify, or follow https://fixed.constructive.dev/getting-started.html"
}

main "$@"
