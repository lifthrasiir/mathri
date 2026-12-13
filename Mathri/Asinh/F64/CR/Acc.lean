/-
The accurate path of the correctly rounded binary64 `asinh`, as a model on natural numbers.

On the word `w` of `x`, `a = |x| = M·2^(E - 1075)` with `2^-26 ≤ a` finite. With `ea = max(E - 1023, 0)`
and `m = a·2^-ea` (`m = a` below `1`, `m ∈ [1, 2)` above):

    A  = m·2^188 = M·2^(min(E, 1023) - 887)                       exact
    P2 = 2^(376 - 2·ea)  (0 for ea > 188)
    S  ≈ √(A² + P2)                                               atan's square root, 2^-145
    T  = A + S          ≈ t·2^(188 - ea),  t = a + √(1 + a²)
    V  = 2·A·T + P2     ≈ u·2^(376 - 2·ea),  u = 1 + 2·a·t = t²

so that `asinh a = log t = (1/2)·log u`, and the product `2·a·t` carries the relative error of `T`
alone: `V - 2^376` (below `1`) is as accurate as `T`, with no cancellation near `a = 0`.

`log2 (V/2^376)` (`asLogV`) runs the accurate kernel of `log2` (`Mathri.Log2.l64AccKer`) on the long
number `v = V/2^376 ∈ [1, 32)`: the word of `v` truncated to 53 bits gives `k` and the index `j`,
`z = v/2^k` exactly as `Z = V·2^(5 - k) = z·2^381`, and

    P  = Z·Rn[j] = z·R·2^424,   wf = ⌊|P - 2^424|/2^232⌋ = ⌊|w|·2^192⌋,   neg = (w < 0)
    H  = l64Hor neg (wf/2^64) C                                   Horner on ⌊|w|·2^128⌋
    M  = 2·⌊wf·H/2^64⌋  ≈ |log2(1 + w)|·2^256

`M` multiplies `H` by `w` to 192 bits, so it stays relative to `w` near `v = 1`. With `K = 2·ea`,
`S1 - S2 ≈ log2 u·2^256`, `T' = ⌊(S1 - S2)·C/2^257⌋ ≈ asinh a·2^256` (`C = ⌊log 2·2^256⌋`), and
`log2`'s output rounds it with the sign of `x`.
-/
module

public import Mathri.Atan.F64.CR.Acc
public import Mathri.Log2.F64.CR.Acc
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh

open Mathri.Atan Mathri.Log2

/-- `S ≈ √W` for `2^327 ≤ W < 2^380`: atan's square root (`Mathri.Atan.arcSqrt`) on `W`. -/
def asSqrt (D : ArcAccData) (W : ℕ) : ℕ :=
  let k := arcSqK W
  let wt := W * 4 ^ k / aF
  let y := (arcRsqStep wt)^[4] (D.SD.getD (wt / 2 ^ 180 % 1024) 0 * 2 ^ 178)
  wt * y / aF / 2 ^ k

/-- The exponent `⌊log2 (V/2^376)⌋` of `v`, for `2^376 ≤ V < 2^381`. -/
def asEv (V : ℕ) : ℕ := Nat.log2 (V / 2 ^ 320) - 56

/-- The word of `v = V/2^376` truncated to 53 bits. -/
def asWv (V : ℕ) : ℕ := V / 2 ^ (324 + asEv V) + (1022 + asEv V) * 2 ^ 52

/-- `q = k + 1024` of the reduction of `v`. -/
def asQ (V : ℕ) : ℕ := (asWv V + 7201068154180949) / 2 ^ 52

/-- The index `j` of the reduction of `v`. -/
def asJ (V : ℕ) : ℕ := (asWv V + 7201068154180949) / 2 ^ 45 % 128

/-- `P = z·R[j]·2^424`. -/
def asP (D : L64AccData) (V : ℕ) : ℕ := V * 2 ^ (1029 - asQ V) * D.Rn.getD (asJ V) 0

/-- `⌊|w|·2^192⌋` from `P = (1 + w)·2^424`. -/
def asWf (P : ℕ) : ℕ := if P < 2 ^ 424 then (2 ^ 424 - P) / 2 ^ 232 else (P - 2 ^ 424) / 2 ^ 232

/-- `M ≈ |log2(1 + w)|·2^256`. -/
def asM (D : L64AccData) (wf : ℕ) (neg : Bool) : ℕ :=
  2 * (wf * l64Hor neg (wf / 2 ^ 64) D.C / 2 ^ 64)

/-- `S1` and `S2`, with `K + log2 (V/2^376) ≈ (S1 - S2)/2^256`. -/
def asLogV (D : L64AccData) (K V : ℕ) : ℕ × ℕ :=
  let neg := decide (asP D V < 2 ^ 424)
  let M := asM D (asWf (asP D V)) neg
  ((K + asQ V + 1024) * 2 ^ 256 + D.Lam.getD (asJ V) 0 + (if neg then 0 else M),
    2049 * 2 ^ 256 + (if neg then M else 0))

/-- `ea = max(E - 1023, 0)`. -/
def asEa (w : ℕ) : ℕ := arcE w - min (arcE w) 1023

/-- `A = m·2^188`. -/
def asA (w : ℕ) : ℕ := arcM w * 2 ^ (min (arcE w) 1023 - 887)

/-- `P2 = 2^(376 - 2·ea)`, `0` for `ea > 188`. -/
def asP2 (w : ℕ) : ℕ := if asEa w ≤ 188 then 2 ^ (376 - 2 * asEa w) else 0

/-- `V ≈ u·2^(376 - 2·ea)`. -/
def asV (DA : ArcAccData) (w : ℕ) : ℕ :=
  2 * asA w * (asA w + asSqrt DA (asA w * asA w + asP2 w)) + asP2 w

/-- `T' ≈ asinh a·2^256`. -/
def asTo (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ :=
  let S := asLogV D (2 * asEa w) (asV DA w)
  (S.1 - S.2) * Mathri.Real.ln2N256 / 2 ^ 257

/-- **The accurate path**: the word of `RN(asinh x)` from the word `w` of `x`. -/
def asAcc (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutT (asTo DA D w) (arcS w)

end Mathri.Asinh
