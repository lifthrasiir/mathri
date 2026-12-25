# `i0f`, `i1f`

The modified Bessel functions of the first kind `I₀(x) = Σ (x/2)^(2k)/k!²` and
`I₁(x) = Σ (x/2)^(2k+1)/(k!·(k+1)!)`, in binary32. `I₀` is even and at least 1, `I₁` is odd. From
`|x| ≈ 91.9` on (the words `0x42b7cd32` and `0x42b7d002`) they are at least `2^128` and the functions return
`+∞` (`I₀`) or `±∞` (`I₁`). `±∞` give the same limits, NaN gives NaN, `mathri_i1f` returns `±0` on `±0`.

## Accuracy

`_p0` with no axiom: the result is within an ulp of the exact value. There is no `_cr` or `_in`, for want of
a search of the hardest cases, and no binary64 version: there the series would need hundreds of terms,
and coefficients below the smallest normal number.

## Programs

The series in `t = x²`, which is exact in binary64, by Horner's scheme:

    I₀(x) = Σ t^k/(4^k·k!²)            I₁(x) = x·Σ t^k/(2·4^k·k!·(k+1)!)

then one rounding to binary32. The number of terms depends on `|x|`:

| `\|x\| <` | 2 | 8  | 16 | 32 | 64 | overflow |
|-----------|---|----|----|----|----|----------|
| `i0f`     | 9 | 16 | 24 | 38 | 62 | 81       |
| `i1f`     | 8 | 16 | 24 | 37 | 61 | 80       |

The scheme is a chain, so the time grows with `|x|`. An asymptotic form for large `|x|`,
`e^x·p(1/x)/√x`, would be faster there, but needs an enclosure of the function that the series does not give.

## Proof

- **Rounding** (`Mathri.BesselI.horn_err`). All the coefficients and `t` are positive, so nothing cancels:
  a step takes a relative error `ε` to at most `ε + 2^-49`, with an FMA or with a product and a sum. For
  81 terms that is below `2^-42`. No interval certificate is needed.
- **Truncation** (`Mathri.BesselI.ser_tail`). The first term left out, against a term `m` that is kept, grows with
  `t`, so its bound is needed at the end of the range only, a comparison of integers (`tailOK`). The later
  terms at least halve. What is left out is below `2^-30` of the sum.
- **Overflow** (`BesOK.lo`, `BesOK.hi`). The functions are monotone on `x ≥ 0`. At the last finite input the
  polynomial, evaluated on rationals, stays below `2^128·(1 - 3·2^-24)`; at the next it is at least `2^128`.

`tools/gen_besseli.py` writes the coefficients (`Mathri/BesselI/F32/Data.lean`); the proofs check each one
against its factorials.

## Tests

`tests/ext_besseli.c` compares the public names with the series summed in MPFR (`tools/check_ext.py`).
