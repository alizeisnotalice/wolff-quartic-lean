#!/bin/sh
set -eu

if [ "$#" -ne 1 ] || [ ! -f "$1" ]; then
    printf '%s\n' 'Usage: sh run_theorem_audit.sh probe.lean (from the Lake project root)' >&2
    exit 2
fi

script_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
case $1 in
    /*) probe=$1 ;;
    *) probe="$PWD/$1" ;;
esac

scratch=$(mktemp -d "${TMPDIR:-/tmp}/lean-theorem-audit.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
cp "$script_dir/LeanTheoremAudit.lean" "$scratch/LeanTheoremAudit.lean"

lake env lean --version
lake env lean --root="$scratch" -o "$scratch/LeanTheoremAudit.olean" "$scratch/LeanTheoremAudit.lean"
lake env sh -c '
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    exec lean "$2"
' lean-theorem-audit "$scratch" "$probe"
