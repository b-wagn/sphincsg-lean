#!/bin/bash
# Independent kernel checks of the whole development (Mathlib and VCVio included) with every
# checker bundled with the Lean toolchain except nanoda, which needs more than 20 GB of memory.
# `lake check --paranoid` runs all five and cannot leave one out; this script is the substitute
# and feeds the checkers the same way Lake does: one `leanexport` of the default target, then
# leanchecker-paranoid, lean4lean, con-leche and con-ron on the export, one after the other.
# Output: .lake/check/{check.log,SphincsG.ndjson,*.out}.  Exit status: 0 only if the export and
# every checker succeeded; the last line of check.log says which failed.
#
# Run it detached and memory-capped so a kill cannot take the shell down, e.g.
#   systemd-run --user --unit=sphincsg-check -p MemoryMax=21G "$PWD/tools/check.sh"
# Takes a few hours.  Do not `lake build` while it runs.  The project must be built.
set -u
cd "$(dirname "$0")/.." || exit 2
export PATH="$HOME/.elan/bin:$PATH"             # a systemd unit starts without the user's PATH
B="$(lake env printenv LEAN_SYSROOT)/bin"   # the toolchain's bin: leanexport and the checkers live there
[ -x "$B/leanexport" ] || { echo "no leanexport in $B" >&2; exit 2; }
OUT=.lake/check; mkdir -p "$OUT"
LOG=$OUT/check.log
EXP=$OUT/SphincsG.ndjson
FAILED=""
log(){ echo "$(date +%F_%T) $*" >> "$LOG"; }
run(){ # run NAME CMD... : log start, exit code and last output line; remember a failure
  local name=$1; shift
  log "START $name"
  "$@" > "$OUT/$name.out" 2>&1; local rc=$?
  log "$name exit $rc : $(tail -1 "$OUT/$name.out")"
  [ "$rc" -eq 0 ] || FAILED="$FAILED $name"
}
log "START export (toolchain $B)"
lake env "$B/leanexport" SphincsG > "$EXP" 2> "$OUT/export.err"; rc=$?
log "export exit $rc size $(stat -c %s "$EXP")"
if [ "$rc" -ne 0 ] || [ ! -s "$EXP" ]; then log "FAILED: export"; exit 1; fi
run leanchecker-paranoid "$B/leanchecker-paranoid" --from-export "$EXP"
run lean4lean            "$B/lean4lean" --import "$EXP"
run con-leche            "$B/con-leche" --progress "$EXP"
run con-ron              "$B/con-ron" --progress "$EXP"
if [ -n "$FAILED" ]; then log "FAILED:$FAILED"; exit 1; fi
log "ALL DONE: export and every checker succeeded"
