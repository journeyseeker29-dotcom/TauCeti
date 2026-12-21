#!/usr/bin/env bash
# Usage: tauceti-worktree.sh <dir> <new-branch> [base-ref=origin/main]
# Creates a git worktree of /workspace/tauceti/TauCeti with .lake symlinked to the shared cache.
set -euo pipefail
MAIN=/workspace/tauceti/TauCeti
DIR=$1; BR=$2; BASE=${3:-origin/main}
git -C "$MAIN" fetch -q origin
git -C "$MAIN" worktree add -b "$BR" "$DIR" "$BASE"
ln -sfn "$(readlink -f "$MAIN/.lake")" "$DIR/.lake"
echo "worktree $DIR on $BR (from $BASE); .lake -> $(readlink "$DIR/.lake")"
