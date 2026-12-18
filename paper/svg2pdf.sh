#!/bin/sh
# Converts the architecture drawings to PDF for the paper, with headless Edge (Windows).
# Usage, from the repository root: sh paper/svg2pdf.sh
edge="/c/Program Files (x86)/Microsoft/Edge/Application/msedge.exe"
tmp=$(mktemp -d)
for svg in docs/images/*.svg; do
  name=$(basename "$svg" .svg)
  vb=$(grep -o 'viewBox="[^"]*"' "$svg" | head -1 | tr -d '"' | cut -d' ' -f3,4)
  w=${vb% *}; h=${vb#* }
  { echo "<!DOCTYPE html><html><head><style>@page{size:${w}px ${h}px;margin:0}html,body{margin:0}svg{display:block}</style></head><body>"
    sed '1{/^<?xml/d}' "$svg"; echo "</body></html>"; } > "$tmp/$name.html"
  "$edge" --headless=new --disable-gpu --no-pdf-header-footer --print-to-pdf="$(cygpath -w "$PWD/paper/figures/$name.pdf")" "file:///$(cygpath -m "$tmp/$name.html")" 2>/dev/null
  echo "$name.pdf $(wc -c < paper/figures/$name.pdf) bytes"
done
rm -rf "$tmp"
