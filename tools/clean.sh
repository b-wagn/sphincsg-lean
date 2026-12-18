#!/bin/bash
# usage: clean.sh Module path  -- remove unused simp args and add `omit` lines until stable
cd "$(dirname "$0")/.."
mod=$1; path=$2
for i in 1 2 3 4; do o=$(python3 tools/unused2.py $mod $path); echo "  unused: $o"; [ "$o" = "removed 0 of 0" ] && break; done
for i in 1 2 3 4 5 6 7 8; do o=$(python3 tools/omitfix.py $mod $path); echo "  omit: ${o:0:90}"; [ "$o" = "omits added at []" ] && break; done
