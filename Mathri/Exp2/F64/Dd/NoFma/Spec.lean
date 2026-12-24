/-
**The error of the FMA-free `ddExp2N` and its roundings** (`ddExp2N_spec`, `ddRoundN_spec`,
`ddRoundInN_spec`): the statements of `Mathri.Exp2.ddExp2_spec`, `ddRound_spec` and
`ddRoundIn_spec`. The proofs follow `Mathri.Exp2.F64.Dd.Parts`, `….Series`, `….Err` and `….Round`:
`table_err` and the coefficient lemmas (`Mathri.Exp2.F64.Dd.Coef`) are reused; FMA-free twins with
the same conclusions (`Mathri.Exp2.F64.Dd.NoFma.Parts`):

    dd_stepN     `dd_step`     pl = dkP(z, h, ph) (`dkP_near`), pl2 = RN(RN(z·l) + pl)
    tail_errN    `tail_err`    t in three products and three sums
    head_errN    `head_err`    pl = dkP(rh, s, ph) (`dkP_near`), pl2 = RN(RN(rh·t) + pl)
    scale_errN   `scale_err`   q, ol2 in two roundings each
    table_errN   `table_err`   dkP(T0h, T1h, th): the same value
    prod_errN    `prod_err`    dkP(th, oh, Rh) (`dkP_spec`: th ∈ [1, 2], oh ≈ 1)

then `series_errN` (`Mathri.Exp2.F64.Dd.NoFma.Series`), `ddExp2N_err` (`….NoFma.Err`) and
`round_crN`/`round_inN` (`….NoFma.Round`).
-/
module

public import Mathri.Exp2.F64.Dd.NoFma
public import Mathri.Exp2.F64.Dd.Spec
public import Mathri.Exp2.F64.Dd.NoFma.Err
import Mathri.Exp2.F64.Dd.NoFma.Round

@[expose] public section

namespace Mathri.Exp2


open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (DdWords ddQOK)

/-- **`ddExp2N`'s error**: `ddExp2_spec`'s conclusion, for `ddExp2N`. -/
theorem ddExp2N_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {Q : DdWords} (hQ : ddQOK Q = true) {Xh Xl : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl)
    (hlo : -1021 < val Xh) (hhi : val Xh < 1022) (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) :
    ∃ K : ℤ, (((ddExp2N E Q Xh Xl).2.2 >>> 12) <<< 52) = BitVec.ofInt 64 (K * 2 ^ 52) ∧
      Fin64 (ddExp2N E Q Xh Xl).1 ∧ Fin64 (ddExp2N E Q Xh Xl).2.1 ∧
      1 / 2 ≤ val (ddExp2N E Q Xh Xl).1 ∧ val (ddExp2N E Q Xh Xl).1 ≤ 2 ∧
      |val (ddExp2N E Q Xh Xl).2.1| ≤ val (ddExp2N E Q Xh Xl).1 / 2 ^ 50 ∧
      |(val (ddExp2N E Q Xh Xl).1 + val (ddExp2N E Q Xh Xl).2.1) * 2 ^ K -
          (2 : ℝ) ^ (val Xh + val Xl)| ≤
        (2 : ℝ) ^ (val Xh + val Xl) * (127 / 128) / 2 ^ 93 := by
  obtain ⟨K, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := ddExp2N_err hE hQ fXh fXl hlo hhi hXl
  exact ⟨K, h1, h2, h3, h4, h5, h6, h7⟩

/-- **The FMA-free mid path's `cr` word is `RN(2^X)`** where it is not `wUnd`. -/
theorem ddRoundN_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {Q : DdWords} (hQ : ddQOK Q = true) {Xh Xl w : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl)
    (fw : Fin64 w) (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) {X dX : ℝ} (hdX : dX ≤ 1 / 2 ^ 80)
    (hX : |val Xh + val Xl - X| ≤ dX)
    (hw : Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w)
    (hne : ddRoundWN E Q Xh Xl w ≠ wUnd) :
    RN64 (ofW64 (ddRoundWN E Q Xh Xl w)) ((2 : ℝ) ^ X) :=
  DdExp.round_crN hE hQ fXh fXl fw hXl hdX hX hw hne

/-- **The FMA-free mid path's `_in` word encloses `2^X`** where it is not `wUnd`. -/
theorem ddRoundInN_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {Q : DdWords} (hQ : ddQOK Q = true) {Xh Xl w : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl)
    (fw : Fin64 w) (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) {X dX : ℝ} (hdX : dX ≤ 1 / 2 ^ 80)
    (hX : |val Xh + val Xl - X| ≤ dX)
    (hw : Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w)
    (hne : ddRoundInWN E Q Xh Xl w ≠ wUnd) :
    (ddRoundInWN E Q Xh Xl w).toNat < 2 ^ 63 ∧
      InN64 (ddRoundInWN E Q Xh Xl w).toNat ((2 : ℝ) ^ X) :=
  DdExp.round_inN hE hQ fXh fXl fw hXl hdX hX hw hne

end Mathri.Exp2
