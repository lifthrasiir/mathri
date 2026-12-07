# `mathri_sin_*`: binary64 sine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `sin` | 16.1 / 4.2 |
| `mathri_sin_cr` | 16.7 / 5.4 |
| `mathri_sin_cr_x2` | 20.0 / 4.4 |
| `mathri_sin_cr_x4` | 29.5 / 4.2 |
| `mathri_sin_cr_x8` | 41.5 / 4.3 |
| `mathri_sin_cr_acc` | 208 / 198 |
| `mathri_sin_cr_acc_x2` | 411 / 198 |
| `mathri_sin_cr_acc_x4` | 799 / 199 |
| `mathri_sin_cr_acc_x8` | 1600 / 199 |
| `mathri_sin_p0` | 10.2 / 2.7 |
| `mathri_sin_p0_x2` | 13.9 / 2.1 |
| `mathri_sin_p0_x4` | 22.1 / 2.2 |
| `mathri_sin_p0_x8` | 26.5 / 2.1 |
| `mathri_sin_p2` | 10.6 / 2.5 |
| `mathri_sin_p2_x2` | 12.9 / 1.9 |
| `mathri_sin_p2_x4` | 20.4 / 1.9 |
| `mathri_sin_p2_x8` | 24.3 / 2.0 |
| `mathri_sin_p10` | 9.8 / 2.1 |
| `mathri_sin_p10_x2` | 11.0 / 1.5 |
| `mathri_sin_p10_x4` | 18.3 / 1.6 |
| `mathri_sin_p10_x8` | 21.7 / 1.6 |
| `mathri_sin_p29` | 9.0 / 2.0 |
| `mathri_sin_p29_x2` | 11.0 / 1.3 |
| `mathri_sin_p29_x4` | 17.3 / 1.3 |
| `mathri_sin_p29_x8` | 20.1 / 1.4 |
| `mathri_sin_p29_f32` | 11.1 / 1.9 |
| `mathri_sin_p29_f32_x2` | 13.1 / 1.6 |
| `mathri_sin_p29_f32_x4` | 20.3 / 1.6 |
| `mathri_sin_p29_f32_x8` | 24.2 / 1.6 |

## Programs

The faithful `p0`, `p2`, `p10` and `p29`, and the fast path of `cr`, share:

* the table;
* a three-part Cody–Waite reduction below 2<sup>30</sup>;
* a 1152-bit Payne–Hanek reduction above it.

`mathri_sin_cr` takes its accurate path (`cr_acc`) only on rare inputs. The vector versions of `cr_acc` call the scalar function lane by lane.

## Correct rounding

`mathri_sin_cr` and `mathri_sin_cr_acc` rest on `Mathri.TMD.sin_tmd` in [`Mathri/Sin/F64/CR/TMD.lean`](../Mathri/Sin/F64/CR/TMD.lean). It states that no `sin x`, for finite `|x| ≥ 2^-26`, is within `2^-120·|sin x|` of a rounding boundary. The statement is taken from CORE-MATH's list of hard-to-round inputs, with about 5 bits of margin.

## Without FMA

* Every faithful accuracy uses one FMA-free program: a Payne–Hanek reduction on every `|x| ≥ 2^-26` and a kernel whose products are split by clearing bits.
* `mathri_sin_cr` uses the same reduction and kernel with a wider Ziv test (`3·2^-60`), before the integer accurate path of `mathri_sin_cr_acc`. It is correctly rounded under the same axiom.

The code is in [`Mathri/Sin/F64/NoFma/`](../Mathri/Sin/F64/NoFma/) and [`Mathri/Sin/F64/CR/NoFma/`](../Mathri/Sin/F64/CR/NoFma/). Their timings, with `mathri_sin_p0` for every faithful accuracy and `mathri_sin_cr_acc` as with FMA:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_sin_cr` | 39.4 / 16.9 |
| `mathri_sin_cr_x2` | 55.8 / 18.8 |
| `mathri_sin_cr_x4` | 85.3 / 17.7 |
| `mathri_sin_cr_x8` | 139 / 16.3 |
| `mathri_sin_p0` | 27.6 / 7.3 |
| `mathri_sin_p0_x2` | 37.0 / 9.8 |
| `mathri_sin_p0_x4` | 52.9 / 9.6 |
| `mathri_sin_p0_x8` | 77.2 / 8.3 |
