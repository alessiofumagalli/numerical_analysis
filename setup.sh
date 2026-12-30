#!/usr/bin/env bash
# One-time setup: Lean toolchain, prebuilt mathlib, first build. Log in setup.log.
set -euo pipefail
cd "$(dirname "$0")"
exec > >(tee setup.log) 2>&1
trap 'echo "FAILED at line $LINENO: $BASH_COMMAND"' ERR
set -x

export PATH="$HOME/.elan/bin:$PATH"
command -v elan || curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y

# Use the same Lean version as mathlib
curl -sSfL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
cat lean-toolchain

# Keep the multi-GB build folder out of Dropbox sync
mkdir -p .lake
python3 -c 'import os; os.setxattr(".lake", "user.com.dropbox.ignored", b"1")'
getfattr -d .lake || true

lake update
lake exe cache get
[ -d .git ] || git init

# The drafts have never been compiled: errors here are expected
lake build || echo "Setup OK, but some drafts do not compile yet: ask Claude Code to fix them"
