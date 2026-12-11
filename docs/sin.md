# `mathri_sin_*`: binary64 sine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `sin` | 15.9 / 4.2 |
| `mathri_sin_cr` | 16.6 / 5.4 |
| `mathri_sin_cr_x2` | 21.0 / 4.6 |
| `mathri_sin_cr_x4` | 29.9 / 4.4 |
| `mathri_sin_cr_x8` | 42.8 / 4.4 |
| `mathri_sin_p0` | 10.0 / 2.5 |
| `mathri_sin_p0_x2` | 15.6 / 2.3 |
| `mathri_sin_p0_x4` | 22.2 / 2.3 |
| `mathri_sin_p0_x8` | 28.2 / 2.3 |
| `mathri_sin_p2` | 10.1 / 2.5 |
| `mathri_sin_p2_x2` | 12.4 / 2.0 |
| `mathri_sin_p2_x4` | 21.1 / 2.1 |
| `mathri_sin_p2_x8` | 25.6 / 2.1 |
| `mathri_sin_p9` | 9.7 / 2.2 |
| `mathri_sin_p9_x2` | 11.4 / 1.6 |
| `mathri_sin_p9_x4` | 18.3 / 1.7 |
| `mathri_sin_p9_x8` | 22.9 / 1.7 |
| `mathri_sin_p26` | 8.9 / 1.7 |
| `mathri_sin_p26_x2` | 10.9 / 1.3 |
| `mathri_sin_p26_x4` | 18.0 / 1.5 |
| `mathri_sin_p26_x8` | 20.5 / 1.5 |

## Programs

The faithful `p0`, `p2`, `p9` and `p26`, and the fast path of `cr`, share:

* the table;
* a three-part Cody–Waite reduction below 2<sup>30</sup>;
* a 1152-bit Payne–Hanek reduction above it.

`mathri_sin_cr` takes its accurate path, an integer reduction and kernel, only on rare inputs. Its vector versions take it lane by lane.

## Correct rounding

`mathri_sin_cr` rests on `Mathri.TMD.sin_tmd` in [`Mathri/Sin/F64/CR/TMD.lean`](../Mathri/Sin/F64/CR/TMD.lean). It states that no `sin x`, for finite `|x| ≥ 2^-26`, is within `2^-120·|sin x|` of a rounding boundary. The statement is taken from CORE-MATH's list of hard-to-round inputs, with about 5 bits of margin.

## Without FMA

* Every faithful accuracy uses one FMA-free program: a Payne–Hanek reduction on every `|x| ≥ 2^-26` and a kernel whose products are split by clearing bits.
* `mathri_sin_cr` uses the same reduction and kernel with a wider Ziv test (`3·2^-60`), before the same integer accurate path. It is correctly rounded under the same axiom.

The code is in [`Mathri/Sin/F64/NoFma/`](../Mathri/Sin/F64/NoFma/) and [`Mathri/Sin/F64/CR/NoFma/`](../Mathri/Sin/F64/CR/NoFma/). Their timings, with `mathri_sin_p0` for every faithful accuracy:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_sin_cr` | 38.3 / 16.8 |
| `mathri_sin_cr_x2` | 51.1 / 17.9 |
| `mathri_sin_cr_x4` | 77.2 / 16.1 |
| `mathri_sin_cr_x8` | 129.1 / 15.1 |
| `mathri_sin_p0` | 27.2 / 7.3 |
| `mathri_sin_p0_x2` | 33.6 / 9.2 |
| `mathri_sin_p0_x4` | 46.1 / 8.1 |
| `mathri_sin_p0_x8` | 68.2 / 7.2 |
