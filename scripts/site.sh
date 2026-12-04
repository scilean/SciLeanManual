#!/usr/bin/env bash
# Build the committed manual (HEAD) and regenerate the HTML served from _out/html-multi
# (scripts/serve.sh, http://127.0.0.1:8071/). Builds in a worktree at .lake/site so chapters that agents
# are still writing (uncommitted) never break the site. The worktree uses the main checkout's packages
# through a symlink (no copies, no hard links), and runs under the shared build lock.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$PWD
W=$ROOT/.lake/site
exec flock "$ROOT/.lake/manual-build.lock" bash -c '
  set -euo pipefail
  ROOT='"'$ROOT'"'; W='"'$W'"'
  if [ ! -d "$W" ]; then
    git -C "$ROOT" worktree add -q --detach "$W" HEAD
    mkdir -p "$W/.lake"
    ln -s "$ROOT/.lake/packages" "$W/.lake/packages"
  fi
  git -C "$W" checkout -q --detach "$(git -C "$ROOT" rev-parse HEAD)"
  cd "$W"
  if ! timeout 1800 nice lake build > "$ROOT/.lake/site-build.log" 2>&1; then
    grep -E "^error" -A4 "$ROOT/.lake/site-build.log" | head -30
    echo "site: build of HEAD failed, see .lake/site-build.log"; exit 1
  fi
  if ! timeout 1800 lake exe generate-manual > "$ROOT/.lake/generate-manual.log" 2>&1; then
    echo "site: generate-manual failed, see .lake/generate-manual.log"; exit 1
  fi
  mkdir -p "$ROOT/_out/html-multi"
  rsync -a --delete "$W/_out/html-multi/" "$ROOT/_out/html-multi/"
  echo "site: regenerated _out/html-multi from $(git rev-parse --short HEAD) ($(date +%H:%M))"'
