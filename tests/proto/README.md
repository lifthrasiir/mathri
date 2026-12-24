C prototypes of designs, to measure their speed before (or without) a proof. Nothing here is part of
the library, and nothing here is certified: each file says how to build, check and time it.

* `log64_fast.h`, `log64_fast.c`: the fast paths of `log`, `log2`, `log10`, `log1p`, `asinh`,
  `acosh` and `atanh` in front of the present correctly rounded programs. `log64_fast_tab.h` is
  written by `tools/synth_log64_fast.py`.
