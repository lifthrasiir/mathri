# asinh, acosh, atanh (binary64)

## Files

* `Mathri/Asinh/F64/CR/Gen.lean`: `asinh_cr` and `atanh_cr` with FMA return a tiny `x` in line (`tinyCrFn`, as without FMA).

## Estimates

Before and after by `tools/m4est.py` and `tools/zen5est.py`; the library's cells are measured.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| asinh_cr:1 | thr | log | RN | 21.2 | 20.4 | 30.9 | 29.7 | 21.8 pxfm / 29.9 metallic |
| asinh_cr:2 | thr | log | RN | 26.6 | 12.0 | 29.6 | 18.4 | 21.8 / 29.9 |
| asinh_cr:4 | thr | log | RN | 22.4 | 10.0 | 30.0 | 11.1 | 21.8 / 29.9 |
| asinh_cr:8 | thr | log | RN | 23.1 | 10.7 | 29.0 | 8.4 | 21.8 / 29.9 |
| atanh_cr:1 | thr | log | RN | 5.4 | 5.4 | 7.2 | 6.2 | 5.3 pxfm / 6.3 core-math |
| atanh_cr:2 | thr | log | RN | 7.5 | 3.0 | 9.1 | 4.2 | 5.3 / 6.3 |
| atanh_cr:4 | thr | log | RN | 7.7 | 2.0 | 9.4 | 2.7 | 5.3 / 6.3 |
| atanh_cr:8 | thr | log | RN | 7.4 | 2.2 | 9.2 | 2.0 | 5.3 / 6.3 |
