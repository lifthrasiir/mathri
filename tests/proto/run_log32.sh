#!/bin/bash
# Builds and runs tests/proto/exhaustive.c on the prototypes of the binary32 logarithm-like
# functions named (default: all). Needs c/build/libmathri.a built with -DMATHRI_IMPLS=1, the
# tables of tools/reftab.py and Python with mpmath (PYTHON).
set -e
cd "$(dirname "$0")/../.."
mkdir -p build/proto
${PYTHON:-.venv/bin/python} tests/proto/gen_log32.py > build/proto/log32_tab.h
for f in ${@:-logf log2f log10f log1pf log2p1f log10p1f acoshf asinhf atanhf}; do
  ${CC:-clang} -O3 -std=gnu99 -march=native -frounding-math -ffp-contract=off -fno-math-errno -Itests -Ibuild/proto \
    -DFN=proto_$f "-DREFTAB=\"$f\"" '-DPROTO="proto/log32_log.h"' -DOLD=mathri_impl_${f}_cr \
    tests/proto/exhaustive.c c/build/libmathri.a -lm -lpthread -o build/proto/ex_$f
  echo "$f: $(MATHRI_REFTAB=build/reftab build/proto/ex_$f ${NTHREADS:-4} | tr '\n' ' ')"
done
