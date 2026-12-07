# `mathri_sin_*`: binary64 sine

The system libm on the M4 takes 15.4 / 4.2 ns (latency / throughput).

## Programs

The faithful `p0`, `p2`, `p10` and `p29`, and the fast path of `cr`, share:

* the table;
* a three-part Cody–Waite reduction below 2<sup>30</sup>;
* a 1152-bit Payne–Hanek reduction above it.

`mathri_sin_cr` takes its accurate path (`cr_acc`) only on rare inputs. The vector versions of `cr_acc` call the scalar function lane by lane.

## Correct rounding

`mathri_sin_cr` and `mathri_sin_cr_acc` rest on `Mathri.TMD.sin_tmd` in [`Mathri/Sin/F64/CR/TMD.lean`](../Mathri/Sin/F64/CR/TMD.lean). It states that no `sin x`, for finite `|x| ≥ 2^-26`, is within `2^-120·|sin x|` of a rounding boundary. The statement is taken from CORE-MATH's list of hard-to-round inputs, with about 5 bits of margin.

## Without FMA

* Every faithful accuracy uses one FMA-free program: a Payne–Hanek reduction on every `|x| ≥ 2^-26` and a kernel whose products are split by clearing bits, 28.8 / 7.2 ns.
* `mathri_sin_cr` uses the same reduction and kernel with a wider Ziv test (`3·2^-60`), before the integer accurate path of `mathri_sin_cr_acc`. It is correctly rounded under the same axiom, 40.9 / 16.9 ns.

The code is in [`Mathri/Sin/F64/NoFma/`](../Mathri/Sin/F64/NoFma/) and [`Mathri/Sin/F64/CR/NoFma/`](../Mathri/Sin/F64/CR/NoFma/).
