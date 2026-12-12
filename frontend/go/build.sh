#!/usr/bin/env bash
# Build the Go frontend, and copy it to .lake/build/bin/go-frontend, next to `diva`. Needs
# go (`nix develop` gives it). The build files go in .lake/build/go.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root="$here/../.."
out="$root/.lake/build/bin"
mkdir -p "$out"
export GOCACHE="$root/.lake/build/go"
cd "$here"
go build -o "$out/go-frontend" .
