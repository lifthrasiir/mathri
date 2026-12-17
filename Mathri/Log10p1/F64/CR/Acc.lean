/-
The accurate paths of the correctly rounded binary64 `log10p1` for `|x| ≥ 2^-26`, as models on natural
numbers: those of the binary64 `log1p_cr` (`Mathri.Log1p.lpAcc`, `lpNAcc`) with `⌊log10 2·2^256⌋`
(`Mathri.Log10.lg2N256`) in place of `⌊log 2·2^256⌋`, and the sign and magnitude of `log10`'s
`Mathri.Log10.lgT`.

* `x > 0` (`lgpAcc`): `S = asLogV D K V` on `V ≈ (1 + x)·2^(376 - K)` (`Mathri.Log1p.lpV`), `S1 - S2 ≈
  log2(1 + x)·2^256`, `T' = ⌊(S1 - S2)·C/2^256⌋ ≈ log10(1 + x)·2^256`, `log2`'s output; but
  `Mathri.TMD.log10p1HardY` at `Mathri.TMD.log10p1HardX`.
* `x < 0` (`lgpNAcc`): the two kernels of `log1p_accurate_neg` (`Mathri.Log1p.lpNS`, on `u = (1 + a)/(1 - a)`
  and on `1 + a`), `T' ≈ |log10(1 + x)|·2^256` from their difference, output with the sign of `x`.
-/
module

public import Mathri.Log1p.F64.CR.Acc
public import Mathri.Log10.F64.CR.Acc
public import Mathri.Log10p1.F64.CR.TMD

@[expose] public section

namespace Mathri.Log10p1

open Mathri.Atan Mathri.Log2 Mathri.Asinh Mathri.Log1p

/-- `T' ≈ log10(1 + x)·2^256`, for `x > 0`. -/
def lgpTo (D : L64AccData) (w : ℕ) : ℕ :=
  Mathri.Log10.lgT (asLogV D (lpK w) (lpV w)).1 (asLogV D (lpK w) (lpV w)).2

/-- The accurate path for `x ≥ 2^-26` without the exception. -/
def lgpAccM (D : L64AccData) (w : ℕ) : ℕ := l64OutT (lgpTo D w) (arcS w)

/-- **The accurate path for `x ≥ 2^-26`**: the word of `RN(log10p1 x)` from the word `w` of `x`. -/
def lgpAcc (D : L64AccData) (w : ℕ) : ℕ :=
  if w = Mathri.TMD.log10p1HardX then Mathri.TMD.log10p1HardY else lgpAccM D w

/-- `T' ≈ |log10(1 + x)|·2^256`, for `x < 0`. -/
def lgpNTo (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ :=
  Mathri.Log10.lgT (lpNS DA D w).1 (lpNS DA D w).2

/-- **The accurate path for `-1 < x ≤ -2^-26`**: the word of `RN(log10p1 x)`. -/
def lgpNAcc (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutT (lgpNTo DA D w) (arcS w)

end Mathri.Log10p1
