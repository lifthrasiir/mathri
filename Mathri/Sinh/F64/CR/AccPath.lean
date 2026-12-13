/-
**The accurate path of the correctly rounded binary64 `cosh` keeps its promise** (axiom
`Mathri.TMD.cosh_tmd`): on a finite `x` with `2^-26 ≤ |x|` below the overflow word, the accurate
path on the word of `a = |x|` is finite and holds `RN(cosh x)` (`chAccPathF_spec`).

`Y⁺` is the reduction of `exp` on `a` (`Mathri.Exp.ae64Red_spec_abs`, which holds up to
`1075·log 2`), and on the word of `-a` it is `Y⁻ = 2^140 - 2 - Y⁺` (`ae64Red_neg`), at most `2`
below `(-X + 2048)·2^128`; `cosh x = 2^X/2 + 2^-X/2` with `X = a/log 2` (`cosh_two`), and
`chAcc_spec` applies.
-/
module

public import Mathri.Sinh.F64.CR.AccSpec
public import Mathri.Sinh.F64.CR.Fn
import Mathri.Sinh.F64.CR.TMD
import Mathri.Sinh.F64.Spec
public import Mathri.Exp.F64.CR.AccRed
import Mathri.Exp.F64.Spec
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The reduction on the word of `-a` mirrors that on the word of `a`. -/
theorem ae64Red_neg (I : ℕ) {W : ℕ} (hW : W < 2 ^ 63) (h : ae64Red I W + 2 ≤ 2 ^ 140) :
    ae64Red I (W + 2 ^ 63) + ae64Red I W + 2 = 2 ^ 140 := by
  have hm : (W + 2 ^ 63) % 2 ^ 52 = W % 2 ^ 52 := by
    rw [show W + 2 ^ 63 = W + 2 ^ 52 * 2 ^ 11 by norm_num, Nat.add_mul_mod_self_left]
  have hs1 : (W + 2 ^ 63) / 2 ^ 63 % 2 = 1 := by
    rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hW]
  have hs0 : ¬ W / 2 ^ 63 % 2 = 1 := by rw [Nat.div_eq_of_lt hW]; simp
  unfold ae64Red at h ⊢
  simp only [hm, exp_neg_word W, hs1, hs0, ite_true, ite_false] at h ⊢
  omega

theorem wordAbs_tinyC : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wordAbs_tinyC' : wordAbs 0x3e4fffffffffffff = 1 / 2 ^ 26 - 1 / 2 ^ 79 := by
  unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- **The accurate path on `2^-26 ≤ |x|` below the overflow word.** -/
theorem chAccPathF_spec {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d) :
    Fin64 (chAccPathF I D (ExecFloat.Binary.abs x)) ∧
      val (chAccPathF I D (ExecFloat.Binary.abs x)) = Model.roundAt fmt (Real.cosh (val x)) := by
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hL1 := chLog2_gt
  have ha1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) hw1
  rw [wordAbs_tinyC] at ha1
  have ha2 := word_le hx (c := 0x408633ce8fb9f87d) (by norm_num) hw2
  rw [wordAbs_hiC'] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  set W := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hWd
  have hWa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = W := toNatBits_abs64 x
  have hW63 : W < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  set X := |val x| / Real.log 2 with hXd
  have hX1 : X ≤ 1025 - 1 / 2 ^ 44 := by rw [hXd, div_le_iff₀ hL0]; linarith only [ha2, hiC_le]
  have hX0 : 1 / 2 ^ 26 ≤ X := by
    rw [hXd, le_div_iff₀ hL0]
    have : Real.log 2 < 1 := by linarith only [chLog2_lt]
    nlinarith only [ha1, this, hL0]
  -- the two reductions
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec_abs hI fa
    (by rw [va, abs_abs]; nlinarith only [ha2, hL1]) (by rw [va, abs_abs]; linarith only [ha1])
  rw [hWa] at hE1 hE2 hY1 hY2
  rw [va] at hY1 hY2
  set Yp := ae64Red I W with hYpd
  have hYp2 : Yp + 2 ≤ 2 ^ 140 := by
    have : (Yp : ℝ) + 2 ≤ ((2 ^ 140 : ℕ) : ℝ) := by push_cast; linarith only [hY1, hX1]
    exact_mod_cast this
  have hneg := ae64Red_neg I hW63 hYp2
  set Yn := ae64Red I (W + 2 ^ 63) with hYnd
  have hYn : (Yn : ℝ) = 2 ^ 140 - 2 - Yp := by
    have : ((Yn + Yp + 2 : ℕ) : ℝ) = ((2 ^ 140 : ℕ) : ℝ) := by rw [hneg]
    push_cast at this; linarith only [this]
  have e140 : (2 : ℝ) ^ 140 = 4096 * 2 ^ 128 := by norm_num
  have hn1 : (Yn : ℝ) ≤ (-X + 2048) * 2 ^ 128 := by rw [hYn]; linarith only [hY2, e140]
  have hn2 : (-X + 2048) * 2 ^ 128 ≤ (Yn : ℝ) + 2 := by rw [hYn]; linarith only [hY1, e140]
  -- the axiom
  have hch := cosh_two (val x)
  have hlt := cosh_lt_of_word hx (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e by omega)
  have htmd := Mathri.TMD.cosh_tmd x hx ha1 hlt
  unfold Mathri.TMD.coshB at htmd
  rw [hch] at htmd
  obtain ⟨hYp, hYn', hp1, hT, hie1, hie2, hfin, hval⟩ :=
    chAcc_spec hD (Yp := Yp) (Yn := Yn) (X := X) hY1 hY2 hn1 hn2 hX0 hX1 htmd
  have hok : Mathri.Sinh.ChAccOK I D W := ⟨hW63, hE1, hE2, hYp, hYn', hp1, hT, hie1, hie2⟩
  have hev : chAccPathF I D (ExecFloat.Binary.abs x) =
      ExecFloat.Binary.ofNatBits (chAccW D Yp Yn) := by
    unfold chAccPathF chAccF
    rw [hWa]
    exact chAccCall_eval _ hI hL .nil hok
  rw [hev, hch]
  exact ⟨hfin, hval⟩

end Mathri.Sinh
