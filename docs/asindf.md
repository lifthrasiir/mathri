# `mathri_asindf_*`, `mathri_acosdf_*`, `mathri_atandf_*`: binary32 arc sine, arc cosine and arc tangent in degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acosdf_p0` | [-1, 1] | 154 / 38.6<br>(154 / 38.7) | 236 / 238<br>(237 / 238) | 237 / 238<br>(236 / 238) | 237 / 238<br>(235 / 238) |
| | All (log-uniform) | 50.2 / 26.8<br>(50.4 / 26.9) | 150 / 152<br>(150 / 153) | 150 / 152<br>(150 / 152) | 150 / 152<br>(150 / 152) |
| `mathri_acosdf_p0_x4` | [-1, 1] | 263 / 50.8<br>(263 / 50.8) | 351 / 88.1<br>(350 / 88.2) | 350 / 88.2<br>(351 / 88.4) | 350 / 88.2<br>(351 / 88.3) |
| | All (log-uniform) | 149 / 25.3<br>(149 / 25.2) | 236 / 60.5<br>(236 / 60.6) | 236 / 60.5<br>(237 / 60.7) | 236 / 60.4<br>(237 / 60.5) |
| `mathri_acosdf_p0_x8` | [-1, 1] | 482 / 53.0<br>(482 / 53.0) | 582 / 71.2<br>(582 / 71.3) | 583 / 71.4<br>(582 / 71.3) | 582 / 71.4<br>(581 / 71.3) |
| | All (log-uniform) | 254 / 26.2<br>(254 / 26.3) | 355 / 43.0<br>(355 / 43.1) | 356 / 43.1<br>(355 / 43.1) | 355 / 43.1<br>(356 / 43.0) |
| `mathri_acosdf_p0_x16` | [-1, 1] | 951 / 57.4<br>(954 / 57.6) | 1061 / 65.2<br>(1063 / 65.0) | 1059 / 65.0<br>(1063 / 65.2) | 1062 / 65.0<br>(1056 / 65.4) |
| | All (log-uniform) | 487 / 29.0<br>(487 / 28.7) | 592 / 36.3<br>(598 / 36.9) | 593 / 36.5<br>(598 / 36.8) | 592 / 36.2<br>(598 / 36.7) |
| `mathri_asindf_p0` | [-1, 1] | 162 / 32.4<br>(162 / 32.5) | 239 / 241<br>(239 / 242) | 239 / 242<br>(239 / 242) | 239 / 242<br>(239 / 241) |
| | All (log-uniform) | 43.5 / 13.7<br>(43.5 / 13.8) | 121 / 122<br>(121 / 122) | 121 / 122<br>(121 / 122) | 121 / 122<br>(121 / 122) |
| `mathri_asindf_p0_x4` | [-1, 1] | 189 / 32.4<br>(189 / 32.4) | 280 / 70.3<br>(278 / 70.3) | 279 / 70.5<br>(279 / 70.5) | 281 / 70.6<br>(280 / 70.3) |
| | All (log-uniform) | 102 / 14.8<br>(102 / 14.9) | 185 / 47.1<br>(185 / 47.1) | 185 / 47.1<br>(185 / 47.1) | 185 / 47.0<br>(186 / 47.1) |
| `mathri_asindf_p0_x8` | [-1, 1] | 308 / 30.9<br>(308 / 30.8) | 407 / 49.5<br>(408 / 49.5) | 408 / 49.6<br>(408 / 49.5) | 408 / 49.4<br>(407 / 49.5) |
| | All (log-uniform) | 164 / 15.0<br>(165 / 14.9) | 260 / 31.4<br>(260 / 31.3) | 260 / 31.2<br>(260 / 31.2) | 260 / 31.3<br>(260 / 31.3) |
| `mathri_asindf_p0_x16` | [-1, 1] | 515 / 30.5<br>(513 / 30.3) | 626 / 38.4<br>(625 / 38.3) | 628 / 38.0<br>(624 / 38.0) | 630 / 38.3<br>(622 / 38.0) |
| | All (log-uniform) | 288 / 16.3<br>(287 / 16.3) | 399 / 24.2<br>(398 / 24.2) | 399 / 24.2<br>(399 / 24.2) | 399 / 24.3<br>(398 / 24.3) |
| `mathri_atandf_p0` | [-π/2, π/2] | 108 / 20.5<br>(108 / 20.3) | 180 / 184<br>(180 / 184) | 180 / 184<br>(180 / 184) | 180 / 184<br>(180 / 184) |
| | All (log-uniform) | 57.9 / 26.0<br>(58.0 / 25.9) | 135 / 139<br>(135 / 137) | 135 / 139<br>(134 / 137) | 135 / 139<br>(135 / 138) |
| `mathri_atandf_p0_x4` | [-π/2, π/2] | 131 / 19.2<br>(131 / 19.2) | 216 / 54.8<br>(215 / 54.7) | 217 / 54.8<br>(215 / 54.8) | 216 / 54.8<br>(215 / 54.7) |
| | All (log-uniform) | 110 / 16.1<br>(110 / 16.2) | 189 / 48.9<br>(188 / 48.6) | 189 / 48.8<br>(188 / 48.6) | 189 / 48.9<br>(188 / 48.6) |
| `mathri_atandf_p0_x8` | [-π/2, π/2] | 204 / 20.5<br>(204 / 20.6) | 297 / 35.6<br>(298 / 35.7) | 298 / 35.7<br>(297 / 35.6) | 298 / 35.6<br>(297 / 35.6) |
| | All (log-uniform) | 170 / 16.1<br>(170 / 16.1) | 260 / 31.6<br>(261 / 31.8) | 260 / 31.6<br>(260 / 31.6) | 261 / 31.7<br>(261 / 31.6) |
| `mathri_atandf_p0_x16` | [-π/2, π/2] | 346 / 20.4<br>(341 / 20.2) | 450 / 27.5<br>(447 / 27.5) | 449 / 27.5<br>(450 / 27.4) | 449 / 27.6<br>(450 / 27.6) |
| | All (log-uniform) | 288 / 17.0<br>(284 / 16.8) | 392 / 23.7<br>(392 / 23.8) | 393 / 23.8<br>(391 / 23.7) | 392 / 23.7<br>(391 / 23.7) |

## What is promised

`arcsin x`, `arccos x` and `arctan x` times `180/π`, faithful (`p0`: within 1 ulp), with no axiom. `asind` and `acosd` give NaN outside `[-1, 1]`. `asind(±0)` and `atand(±0)` are `±0`, and `atand(±∞)` is exactly `±90`. NaN gives NaN. The statements are `Mathri.Special.ArcDeg.AsinDSpec32`, `AcosDSpec32` and `AtanDSpec32` in [`Mathri/Special/ArcDeg/Spec.lean`](../Mathri/Special/ArcDeg/Spec.lean). At the other rational values (`asind(0.5)`, `atand(1)`) they promise 1 ulp; the tests find the exact value.

There is no `cr` and no `in` yet: they need a search of the hard cases, which has not been made.

## Programs

`RN32(g(x)·RN(180/π))` in binary64, where `g` is the faithful binary64 [`asin`, `acos` or `atan`](atan.md) without FMA, so one program serves both kinds of targets. The value before the last rounding is within `2^-48` relative of the exact one (`Mathri/Special/ArcDeg/F32/P0/Fn.lean`).

## Tests

[`tests/ext_arcdeg.c`](../tests/ext_arcdeg.c) compares every name and its SPMD versions with MPFR's `mpfr_asinu`, `mpfr_acosu` and `mpfr_atanu`, in the four rounding modes.
