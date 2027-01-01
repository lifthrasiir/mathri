#!/bin/bash
# Prepare a fresh Ubuntu machine to build mathri: elan, MPFR, the Python venv, Mathlib's .olean
# cache, then FloatLib alone (a parallel start of its modules with ours exhausts memory).
# Run it in the background; it prints SETUP-DONE at the end.
set -ex
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
if ! command -v lean >/dev/null; then
  d=$(mktemp -d)
  curl -sSfL https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz | tar xz -C "$d"
  "$d/elan-init" -y --default-toolchain none
fi
lean --version
dpkg -s libmpfr-dev >/dev/null 2>&1 || { apt-get update -q; apt-get install -y -q libmpfr-dev libgmp-dev; }
[ -d .venv ] || python3 -m venv .venv
.venv/bin/pip -q install mpmath gmpy2 numpy scipy
lake exe cache get
RUNCAP_MAX_GB=13 RUNCAP_TIMEOUT=7000 python3 tools/runcap.py lake build Mathri.F64.NbrIR Mathri.F64.TQ
echo SETUP-DONE
