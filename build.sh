#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p tmp/texcache output/pdf
export TMPDIR="$PWD/tmp" XDG_CACHE_HOME="$PWD/tmp/texcache"
export TZ=UTC SOURCE_DATE_EPOCH=1797768000
python3 -B figures.py
nice -n 12 tectonic -C -o output/pdf many.tex
if command -v pdftotext >/dev/null 2>&1; then
    pdftotext -layout output/pdf/many.pdf tmp/pages.txt
    if grep -F '??' tmp/pages.txt; then
        echo "Unresolved reference" >&2
        exit 1
    fi
    rm tmp/pages.txt
fi
