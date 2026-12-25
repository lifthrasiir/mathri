#!/usr/bin/env bash
# Set up a fresh Linux machine to check the proofs and run the tests: Lean (elan), Mathlib's build
# cache, MPFR, and .venv with mpmath, gmpy2 and python-flint. About 3 minutes, and then FloatLib's build, 15 on
# 4 cores. Then:
#
#     export PATH=$HOME/.elan/bin:$PATH
#     tools/buildpar.py --budget 20 --jobs 5 --root Mathri.X
#
# An unmeasured module counts as 2 GB, which runs a first build on a small machine one module at a
# time; most take 0.2 to 0.5 GB of their own, so unknown costs are seeded with that.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
command -v lake >/dev/null || curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
lake exe cache get >/dev/null &
(apt-get update -qq || true; DEBIAN_FRONTEND=noninteractive apt-get install -y -qq libmpfr-dev libgmp-dev libflint-dev) >/dev/null
[ -x .venv/bin/python ] || python3 -m venv .venv
.venv/bin/pip install -q mpmath gmpy2 numpy python-flint
wait %1
# FloatLib by one Lake first: the Lakes that tools/buildpar.py runs side by side would build it
# together, each writing the others' files
grep -rhoE '^(public |meta |private )*import FloatLib\.\S+' Mathri MathriEmit*.lean tests/*.lean |
  awk '{print $NF}' | sort -u | xargs lake build --quiet
python3 - <<'P'
import sys
sys.path.insert(0, 'tools')
import buildpar as b
c = b.load_costs()
for m in b.graph(('Mathri',)):
    c.setdefault(m, {'mem': 0.5, 'time': 6.0})
b.COSTS.parent.mkdir(exist_ok=True)
b.save_costs(c)
P
