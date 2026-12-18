#!/bin/bash
# usage: lb.sh Module.Name  -- build and show only SphincsG errors (and non-omit warnings) with context
cd "$(dirname "$0")/.."
lake build "$1" 2>&1 | awk '
/^(error|warning): SphincsG/ { if ($0 ~ /automatically included section variable/) {show=0} else {show=1; n=0} }
/^(error|warning): / && !/SphincsG/ {show=0}
/^⚠|^✔|^✖|^- |^Some required/ {show=0}
show {print; n++; if (n>45) show=0}' | head -500
lake build "$1" 2>&1 | tail -1
