#!/usr/bin/env bash
# Install the pinned Bend, Goose and Blood toolchains for ci.py under a directory, on Linux x86-64:
#   bench/comparison/peers.sh DIR > peers.env && . ./peers.env
# It prints the environment that they need, and its progress on standard error. A git commit names
# its content; each downloaded archive is checked against its SHA-256 before it is unpacked. Needs
# git, curl, unzip, cmake and a C++ compiler. The pins of
# memory.py are of benchmark sources, and need not move with these.
set -euo pipefail

bend=6dda2093ab084e21529e1906b3d0e55b8b5ebe50
goose=939062aadc8cc6665e9947b2eaf7f3f89cd00f36
bun=1.5.0
bun_sha256=a88270d43012c3dd0bf41f1977af753851c383b179c889ae1dba822c43533b8e
blood=0.0.26
blood_sha256=48d8559540831112ae35d5699db990eec5176566eee8e3ac29505fd34e62c1e6

[ $# = 1 ] || { echo "usage: peers.sh DIR" >&2; exit 2; }
[ ! -e "$1" ] || { echo "$1 exists already" >&2; exit 2; }
mkdir -p "$1/bin"
dir=$(cd "$1" && pwd)

checkout() { # repository commit directory [path]: only the files under path, if there is one
  git init -q "$3"
  git -C "$3" remote add origin "https://github.com/$1"
  [ -z "${4:-}" ] || git -C "$3" sparse-checkout set "$4"
  git -C "$3" fetch -q --depth 1 --filter=blob:none origin "$2"
  git -C "$3" checkout -q FETCH_HEAD
}
download() { # url sha256 file
  curl -fsSL --retry 3 -o "$3" "$1"
  echo "$2  $3" | sha256sum --check --quiet
}

{
  echo "Bend, on Bun $bun"
  checkout bendlang/bend "$bend" "$dir/bend" bend2
  download "https://github.com/oven-sh/bun/releases/download/bun-v$bun/bun-linux-x64.zip" "$bun_sha256" "$dir/bun.zip"
  unzip -q "$dir/bun.zip" -d "$dir"
  printf '#!/bin/sh\nexec "%s" "%s" "$@"\n' "$dir/bun-linux-x64/bun" "$dir/bend/bend2/main.ts" > "$dir/bin/bend"
  chmod +x "$dir/bin/bend"

  echo "Goose"
  checkout aardappel/goose "$goose" "$dir/goose"
  cmake -S "$dir/goose" -B "$dir/goose-build" -DCMAKE_BUILD_TYPE=Release
  cmake --build "$dir/goose-build" --target goose --parallel 4
  ln -s "$dir/goose-build/goose" "$dir/bin/goose"

  echo "Blood $blood"
  download "https://github.com/anomalyco/blood/releases/download/v$blood/blood-$blood-linux-x86_64.tar.gz" \
    "$blood_sha256" "$dir/blood.tar.gz"
  mkdir "$dir/blood"
  tar -xzf "$dir/blood.tar.gz" -C "$dir/blood"
  ln -s "$dir/blood/blood" "$dir/bin/blood"
} >&2

# BLOOD_HOME keeps Blood's state away from an installed one.
printf 'export %s=%q\n' BEND_VERSION "${bend:0:12} on Bun $bun" BEND "$dir/bin/bend" GOOSE_STDLIB "$dir/goose/stdlib" BLOOD_HOME "$dir/blood-home"
printf 'export PATH=%q:"$PATH"\n' "$dir/bin"
