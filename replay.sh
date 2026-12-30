#!/bin/sh
# Regenerate only the adjacent-change search required for this review package.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/erdos434.XXXXXXXX")
trap 'rm -f "$tmp/transitions" "$tmp/transitions50.txt"; rmdir "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 peer_review/transitions.cpp -o "$tmp/transitions"
"$tmp/transitions" 50 12 > "$tmp/transitions50.txt"
cmp "$tmp/transitions50.txt" peer_review/transitions50.txt
echo 'The regenerated transition records match.'
python3 -I -B overlapping_blocks/verify.py
