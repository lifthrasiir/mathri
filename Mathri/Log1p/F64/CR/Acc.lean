/-
The accurate path of the correctly rounded binary64 `log1p` for `|x| ≥ 2^-26`, as a model on
natural numbers, on `asinh_cr`'s kernel of `log2 (V/2^376)` (`Mathri.Asinh.asLogV`).

On the word `w` of `x`, `|x| = a = M·2^(E - 1075)`. With `K = E - min(E, 1024)` and

    V = P + M·2^(min(E, 1024) - 699),   P = 2^(376 - K) (0 for K > 376),

`V = (1 + a)·2^(376 - K)` exactly up to `K = 376`, and `v = V/2^376` is in `[1 + 2^-26, 2)` below
`1`, in `[2, 5)` above (`lpV_range`, `lpV_log`). Beyond `K = 376`, `V = a·2^(376 - K)`, and `log2 a` is within
`2^-376` of `log2(1 + a)`.

* `x > 0` (`lpAcc`): `T' = (S1 - S2)·⌊log 2·2^256⌋/2^256 ≈ log(1 + x)·2^256`, with
  `(S1, S2) = asLogV D K V`, and `log2`'s output.
* `x < 0` (`lpNAcc`): `log(1 - a) = log(1 + a) - log u`, `u = (1 + a)/(1 - a)`: `atanh_cr`'s `V` of
  `u` (`Mathri.Asinh.atCRV`, with `atan`'s reciprocal) and the `V` of `1 + a` above (`K = 0`), each
  through the kernel; `T' = ((Su1 - Su2) - (Sp1 - Sp2))·⌊log 2·2^256⌋/2^256 ≈ |log(1 - a)|·2^256`,
  output with the sign of `x`. `log2 u` is at most twice `|log2(1 - a)|`, so the kernel's errors
  stay relative to the result.
-/
module

public import Mathri.Asinh.F64.CR.AtanhAcc
public import Mathri.Asinh.F64.CR.Acc

@[expose] public section

namespace Mathri.Log1p

open Mathri.Atan Mathri.Log2 Mathri.Asinh

/-- `K = E - min(E, 1024)`. -/
def lpK (w : ℕ) : ℕ := arcE w - min (arcE w) 1024

/-- `P = 2^(376 - K)`, `0` beyond `K = 376`. -/
def lpP (w : ℕ) : ℕ := if lpK w ≤ 376 then 2 ^ (376 - lpK w) else 0

/-- `V ≈ (1 + a)·2^(376 - K)`. -/
def lpV (w : ℕ) : ℕ := lpP w + arcM w * 2 ^ (min (arcE w) 1024 - 699)

/-- `T' ≈ log(1 + x)·2^256`, for `x > 0`. -/
def lpTo (D : L64AccData) (w : ℕ) : ℕ :=
  let S := asLogV D (lpK w) (lpV w)
  (S.1 - S.2) * Mathri.Real.ln2N256 / 2 ^ 256

/-- **The accurate path for `x ≥ 2^-26`**: the word of `RN(log1p x)` from the word `w` of `x`. -/
def lpAcc (D : L64AccData) (w : ℕ) : ℕ := l64OutT (lpTo D w) (arcS w)

/-- `Su1 - Su2 ≈ log2 u·2^256` and `Sp1 - Sp2 ≈ log2(1 + a)·2^256`, for `x < 0`. -/
def lpNS (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ × ℕ :=
  let Su := asLogV D (atCRK w) (atCRV DA w)
  let Sp := asLogV D (lpK w) (lpV w)
  (Su.1 - Su.2, Sp.1 - Sp.2)

/-- `T' ≈ |log(1 + x)|·2^256`, for `x < 0`. -/
def lpNTo (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ :=
  ((lpNS DA D w).1 - (lpNS DA D w).2) * Mathri.Real.ln2N256 / 2 ^ 256

/-- **The accurate path for `-1 < x ≤ -2^-26`**: the word of `RN(log1p x)`. -/
def lpNAcc (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutT (lpNTo DA D w) (arcS w)

end Mathri.Log1p
