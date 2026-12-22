#!/bin/sh
# Run inside the Lean environment of ../formal/two-marked/lean.
# Only Statement.lean is read from the original project.
set -eu
umask 077
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here"/../formal/two-marked/lean/Statement.lean "$tmp/"
for n in D4Coordinates Tangent OrbitLists SegreLift TranslatedBall SliceWidths PrimeTests SelmerLists; do
    cp "$here/$n.lean" "$tmp/"
done
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean --version
frag() {
    lean -DwarningAsError=true -o "$1.olean" "$1.lean" > "$1.log" 2>&1
}
base="Statement D4Coordinates Tangent OrbitLists SegreLift TranslatedBall SliceWidths"
pids=
for n in $base; do
    frag "$n" &
    pids="$pids $!"
done
status=0
for pid in $pids; do
    wait "$pid" || status=1
done
for n in $base; do
    echo "== $n.lean =="
    cat "$n.log"
done
if [ "$status" != 0 ]; then exit "$status"; fi
frag SelmerLists &
last=$!
frag PrimeTests || status=1
wait "$last" || status=1
for n in PrimeTests SelmerLists; do
    echo "== $n.lean =="
    cat "$n.log"
done
exit "$status"
