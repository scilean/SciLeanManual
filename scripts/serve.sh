#!/usr/bin/env bash
# Serve the generated HTML at http://127.0.0.1:8071/ (regenerate with scripts/site.sh).
cd "$(dirname "$0")/.."
exec python3 -m http.server 8071 --bind 127.0.0.1 --directory _out/html-multi
