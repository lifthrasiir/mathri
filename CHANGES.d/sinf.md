# sinf: the binary32 sine family

Estimates are those of `tools/m4est.py` and `tools/zen5est.py` before and after, in cycles (not measurements); the best libm is the measured cell of the speed page.

## Files

* `Mathri/IR/PrimNear.lean`, `c/prelude.h`: `rintd`, `rintw`, `snapd`, roundings to nearest in any rounding mode.
* `Mathri/F64/Rint.lean`: what the first two give.
* `Mathri/IR/RnDir.lean`: a program of two, for round-to-nearest and for the other modes.
* `Mathri/Sin/F32/AnyMode/RowErr.lean`, `Row.lean`, `RowDir.lean`: the row kernel of `sinf` and `cosf` in every mode.
* `Mathri/{Sin,Cos}/F32/CR/RowCert.lean`, `RowInst.lean`: `mathri_sinf_cr` and `mathri_cosf_cr` with it in the directed modes.
* `Mathri/{Sin,Cos}/F32/CrAlt.lean`: these as the `_p0` programs of every mode that the scalar `_p0`, `_p3` and `_p12` run outside round-to-nearest.

## Estimates

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| sinf_cr:1 | lat | typical | RD | 73.0 | 41.0 | 66.0 | 46.1 | 42.10 / 43.17 |
| sinf_cr:1 | thr | typical | RD | 10.7 | 7.0 | 21.52 | 9.38 | 7.37 / 8.25 |
| cosf_cr:1 | lat | typical | RD | 75.0 | 43.1 | 69.0 | 47.1 | 42.27 / 43.09 |
| cosf_cr:1 | thr | typical | RD | 11.2 | 7.0 | 23.27 | 9.71 | 10.01 / 8.46 |
| sinf_cr:1 | lat | log | RU | 65.7 | 61.6 | 64.6 | 59.7 | 50.63 / 60.40 |
| sinf_cr:1 | thr | log | RU | 22.4 | 22.5 | 32.76 | 31.07 | — |
| cosf_cr:1 | lat | log | RU | 61.3 | 56.8 | 56.5 | 49.2 | 50.11 / — |
| cosf_cr:1 | thr | log | RU | 22.4 | 22.6 | 32.38 | 30.72 | — |
