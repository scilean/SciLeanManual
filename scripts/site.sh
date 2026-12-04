#!/usr/bin/env bash
# Build the whole manual and regenerate the HTML in _out/html-multi, under the shared build lock.
# Served at http://127.0.0.1:8071/ (scripts/serve.sh).
set -euo pipefail
cd "$(dirname "$0")/.."
exec flock .lake/manual-build.lock bash -c '
  timeout 1800 nice lake build 2>&1 | grep -E "^(error|warning)" -A4 | head -40
  timeout 1800 lake exe generate-manual > .lake/generate-manual.log 2>&1 \
    && echo "site: regenerated _out/html-multi ($(date +%H:%M))" \
    || { echo "site: generate-manual failed, see .lake/generate-manual.log"; exit 1; }'
