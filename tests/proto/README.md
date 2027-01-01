C prototypes of designs, to measure their speed before (or without) a proof. Nothing here is part of
the library, and nothing here is certified: each file says how to build, check and time it.

* `log64_fast.h`, `log64_fast.c`: the fast paths of `log`, `log2`, `log10`, `log1p`, `asinh`,
  `acosh` and `atanh` in front of the present correctly rounded programs. `log64_fast_tab.h` is
  written by `tools/gen/log/synth_log64_fast.py`.
* `log64_var.h`, `log64_var.c`: variants of them, `log` on 512 intervals (not taken) and `atanh` without the
  final halving (`mathri_atanh_cr` now) (`docs/log.md`). `log64_var_tab.h` is written by
  `tools/gen/log/synth_log64_fast.py var`.
