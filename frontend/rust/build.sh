#!/usr/bin/env bash
# Build the Rust frontend and `diva-contracts` with cargo, and copy the frontend to
# .lake/build/bin/rust-frontend, next to `diva`. Needs cargo and rustc (`nix develop` gives them). The build files go in
# .lake/build/rust.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root="$here/../.."
out="$root/.lake/build/bin"
export CARGO_TARGET_DIR="$root/.lake/build/rust"
cargo build --release --locked --workspace --manifest-path "$here/Cargo.toml"
mkdir -p "$out"
cp -f "$CARGO_TARGET_DIR/release/rust-frontend" "$out/rust-frontend"
