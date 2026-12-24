/-
**`2^X` of a double-double and its rounding**, the second half of the binary64 double-double mid
path (`Mathri.Log2.F64.Dd.Fn` is the first). Generic in where `X = Xh + Xl` comes from: the caller
gives `X` and a width `w` covering its error.

`ddExp2`, on `Xh`, `Xl` (`|Xl| ≤ |Xh|·2^-52`), with the shifter and tables of `exp2`'s fast path
(`Mathri.Exp2.e64Ker`, `E64Words`: `T0[i] = 2^(i/64)`, `T1[j] = 2^(j/4096)` within `2^-100`):

    s  = Xh + 1.5·2^40,  sb = bits(s),  kd = s - 1.5·2^40         kd = X·2^12 rounded, /2^12
    rh0 = Xh - kd                                                 exact, |rh0| ≤ 2^-13
    (rh, rl) = TwoSum(rh0, Xl)
    t  = e3 + rh·(e4 + rh·(e5 + rh·e6))                           doubles
    (h, l) = e2 + rh·(t, 0),  then e1 + rh·(h, l)                 `ddStep`, `e1 = ln 2`
    (oh, ol) = 1 + rh·(h, l)                                      ≈ 2^rh
    ol' = fma(oh, cl + cl²/2, ol),  cl = rl·ln 2                  times 2^rl
    (th, tl) = T0[sb >> 6]·T1[sb]                                 as `e64Ker`
    (Rh, Rl) = (th, tl)·(oh, ol')                                 ≈ 2^X / 2^(sb >> 12)

`ddRoundW` (`cr`): for `-1021 < Xh < 1022`, `eps = Rh·w`; if `Rh + (Rl - eps)` and
`Rh + (Rl + eps)` are the same word, that word plus the exponent `(sb >> 12) << 52` (as
`Mathri.Pow.pcBodyW`); otherwise `wUnd`. `ddRoundInW` (`_in`): `y = Rh + Rl`,
`d = (Rh - y) + Rl`; if `eps < |d|`, the word of `y` scaled, less one where `d < 0` (the lower end
of `[RD, RU]`, as `Mathri.Pow.pcFastInW`); otherwise `wUnd`. Both never decide an exact `2^X`.

The width: `w ≥ ln 2·dX·(1 + 2^-20) + 2^-93` for `|Xh + Xl - X| ≤ dX`; `R` is proved within
`(127/128)·2^-93` (relative) of `2^(Xh + Xl)` scaled (measured `2^-96.1` with these words:
`ddQOK` checks `e3 … e6` to `2^-50` only, which alone allows `0.89·2^-93`).
-/
module

public import Mathri.Exp2.F64.Dd.Fn
public import Mathri.F64.Result
import Mathri.Exp2.F64.Dd.Err
import Mathri.Exp2.F64.Dd.Round

@[expose] public section

namespace Mathri.Exp2


open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (DdWords ddQOK)

/-! ## The programs compute the models -/

theorem ddExp2IR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl : Binary64) (ρ : Env Γ) :
    (ddExp2IR E Q).evalP pool (.cons Xh (.cons Xl ρ)) =
      ((ddExp2 E Q Xh Xl).1, (ddExp2 E Q Xh Xl).2.1, (ddExp2 E Q Xh Xl).2.2, ()) := by
  simp only [ddExp2IR, ddExp2, ddStepIR_eval, tabIR, tabF, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux]

attribute [local irreducible] ddExp2 ddExp2IR ExecFloat.Binary.ofNatBits in
theorem ddRoundIR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl w : Binary64) (ρ : Env Γ) :
    (ddRoundIR E Q).evalP pool (.cons Xh (.cons Xl (.cons w ρ))) = ddRoundW E Q Xh Xl w := by
  simp only [ddRoundIR, ddRoundW, ddExp2IR_eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    Bool.and_eq_true, decide_eq_true_eq]
  simp only [d64, word64, ite_and]

attribute [local irreducible] ddExp2 ddExp2IR ExecFloat.Binary.ofNatBits in
theorem ddRoundInIR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl w : Binary64) (ρ : Env Γ) :
    (ddRoundInIR E Q).evalP pool (.cons Xh (.cons Xl (.cons w ρ))) = ddRoundInW E Q Xh Xl w := by
  simp only [ddRoundInIR, ddRoundInW, ddExp2IR_eval, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, Bool.and_eq_true, decide_eq_true_eq]
  simp only [d64, word64, absF, ite_and]
  rfl

theorem ddRoundIR_fails (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl w : Binary64) (ρ : Env Γ) :
    (ddRoundIR E Q).failsP pool (.cons Xh (.cons Xl (.cons w ρ))) = false := by
  simp [ddRoundIR, ddExp2IR, ddStepIR, tabIR, Exp.failsP]

theorem ddRoundInIR_fails (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl w : Binary64) (ρ : Env Γ) :
    (ddRoundInIR E Q).failsP pool (.cons Xh (.cons Xl (.cons w ρ))) = false := by
  simp [ddRoundInIR, ddExp2IR, ddStepIR, tabIR, Exp.failsP]

/-! ## The error and the words -/

/-- **`ddExp2`'s error**: `Rh + Rl` within `(127/128)·2^-93` (relative) of `2^(Xh + Xl)/2^K`,
`K` the exponent `(sb >> 12) << 52` adds, for `-1021 < Xh < 1022`, `|Xl| ≤ |Xh|·2^-52`. -/
theorem ddExp2_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {Xh Xl : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl)
    (hlo : -1021 < val Xh) (hhi : val Xh < 1022) (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) :
    ∃ K : ℤ, (((ddExp2 E Q Xh Xl).2.2 >>> 12) <<< 52) = BitVec.ofInt 64 (K * 2 ^ 52) ∧
      Fin64 (ddExp2 E Q Xh Xl).1 ∧ Fin64 (ddExp2 E Q Xh Xl).2.1 ∧
      1 / 2 ≤ val (ddExp2 E Q Xh Xl).1 ∧ val (ddExp2 E Q Xh Xl).1 ≤ 2 ∧
      |val (ddExp2 E Q Xh Xl).2.1| ≤ val (ddExp2 E Q Xh Xl).1 / 2 ^ 50 ∧
      |(val (ddExp2 E Q Xh Xl).1 + val (ddExp2 E Q Xh Xl).2.1) * 2 ^ K -
          (2 : ℝ) ^ (val Xh + val Xl)| ≤ (2 : ℝ) ^ (val Xh + val Xl) * (127 / 128) / 2 ^ 93 := by
  obtain ⟨K, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := ddExp2_err hE hQ fXh fXl hlo hhi hXl
  exact ⟨K, h1, h2, h3, h4, h5, h6, h7⟩

/-- **The mid path's `cr` word is `RN(2^X)`** where it is not `wUnd`, for `Xh + Xl` within `dX`
of `X` and `w ≥ ln 2·dX·(1 + 2^-20) + 2^-93`. -/
theorem ddRound_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {Xh Xl w : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl) (fw : Fin64 w)
    (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) {X dX : ℝ} (hdX : dX ≤ 1 / 2 ^ 80)
    (hX : |val Xh + val Xl - X| ≤ dX)
    (hw : Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w)
    (hne : ddRoundW E Q Xh Xl w ≠ wUnd) :
    RN64 (ofW64 (ddRoundW E Q Xh Xl w)) ((2 : ℝ) ^ X) :=
  DdExp.round_cr hE hQ fXh fXl fw hXl hdX hX hw hne

/-- **The mid path's `_in` word encloses `2^X`** where it is not `wUnd`. -/
theorem ddRoundIn_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {Q : DdWords} (hQ : ddQOK Q = true) {Xh Xl w : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl)
    (fw : Fin64 w) (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) {X dX : ℝ} (hdX : dX ≤ 1 / 2 ^ 80)
    (hX : |val Xh + val Xl - X| ≤ dX)
    (hw : Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w)
    (hne : ddRoundInW E Q Xh Xl w ≠ wUnd) :
    (ddRoundInW E Q Xh Xl w).toNat < 2 ^ 63 ∧
      InN64 (ddRoundInW E Q Xh Xl w).toNat ((2 : ℝ) ^ X) :=
  DdExp.round_in hE hQ fXh fXl fw hXl hdX hX hw hne

end Mathri.Exp2
