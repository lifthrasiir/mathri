/-
**`atan2pif_cr` and `atan2pif_in`** (axiom `Mathri.TMD.atan2pif_tmd`). On finite nonzero `y`, `x`
the general case gives `r` within `12·2^-53·G` of the magnitude `G` of `atan2(y, x)`
(`Mathri.Atanpi.a2pBody_cases`), and `s = r·RN(1/π)` lies within `16·2^-53·v` of `v = G/π`
(`fast_spec`):

* `cr`: Ziv's test on `s` gives `RN(v)` (`ziv_pass'`); otherwise the fallback is `v` or in its cell
  of the 25-bit grid (`a2pFb_rep`, under the axiom), so it rounds to `RN(v)`;
* `in`: the gate on `s` gives ends around `v` (`gate_enclX`); otherwise those of the fallback
  (`exact_enclX`, `sameCell_enclX`).

The axiom for every binary32 `a' < b` in place of `a` (`A2pFar`) is the axiom at `y' = a'` or
`x' = ±a'` (`far_of_tmd`). The sign of `y` gives the sign of the result, or negates and swaps the
ends.
-/
module

public import Mathri.Atanpi.F32.CR.Atan2Fn
public import Mathri.Atanpi.F32.CR.Atan2FbSpec
public import Mathri.Atanpi.F32.Atan2ShellSpec
public import Mathri.Atanpi.Atan2Spec
import Mathri.Atanpi.F32.CR.Atan2TMD
import Mathri.Atanpi.F32.Atan2Fast
import Mathri.Atanpi.F32.Atan2Ends
import Mathri.Atan2.F32.Spec
import Mathri.Atan2.F32.IN.Fn
import Mathri.F32.Directed
import Mathri.F32.InShellSpec
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.F32 (Ends32 wordOf)
open Mathri.Atan (AtWords AtInst ArcAccData ArcAccInst ArcLinOK atB)
open Mathri.Atan2 (a2fG a2fF a2fG_eq a2fBodyA quot_spec negEnds)

set_option exponentiation.threshold 2000

/-! ## The axiom on every `a' < b` -/

/-- **The bound `A2pFar`** from `Mathri.TMD.atan2pif_tmd`. -/
theorem far_of_tmd {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x) {a b : Binary64}
    {xpos inv : Bool} (hxp : xpos = true ↔ 0 < F32.val x)
    (vb : val b = (if inv then |F32.val y| else |F32.val x|)) (gb : F32.OnGrid (val b)) :
    A2pFar xpos inv (val a) (val b) := by
  intro a' ga' ha'0 ha'b _ n h1 h2
  have hbm : val b ≤ F32.maxR := by
    rw [vb]; split_ifs
    · exact F32.abs_val_le_max hy
    · exact F32.abs_val_le_max hx
  have hb0 : 0 < val b := ha'0.trans ha'b
  obtain ⟨Y, fY, vY⟩ := F32.exists_of_grid (g := if inv then val b else a')
    (by split_ifs <;> assumption) (by split_ifs <;> rw [abs_of_pos (by assumption)] <;>
      linarith only [hbm, ha'b])
  obtain ⟨X0, fX0, vX0⟩ := F32.exists_of_grid (g := if inv then a' else val b)
    (by split_ifs <;> assumption) (by split_ifs <;> rw [abs_of_pos (by assumption)] <;>
      linarith only [hbm, ha'b])
  have hY0 : 0 < F32.val Y := by rw [vY]; split_ifs <;> assumption
  have hX00 : 0 < F32.val X0 := by rw [vX0]; split_ifs <;> assumption
  obtain ⟨X, fX, hXa, hXp⟩ : ∃ X : Binary32, F32.Fin32 X ∧ |F32.val X| = F32.val X0 ∧
      (xpos = true ↔ 0 < F32.val X) := by
    cases xpos
    · refine ⟨-X0, F32.neg_fin fX0, by rw [F32.val_neg fX0, abs_neg, abs_of_pos hX00], ?_⟩
      rw [F32.val_neg fX0]; simp only [Bool.false_eq_true, false_iff, not_lt]; linarith only [hX00]
    · exact ⟨X0, fX0, abs_of_pos hX00, by simp only [true_iff]; exact hX00⟩
  have hX0 : F32.val X ≠ 0 := fun h => by rw [h, abs_zero] at hXa; linarith only [hXa, hX00]
  have hne : F32.val Y ≠ |F32.val X| := by
    rw [hXa, vY, vX0]; split_ifs
    · exact ha'b.ne'
    · exact ha'b.ne
  have ax := Mathri.TMD.atan2pif_tmd Y X fY fX hY0 hX0 hne n h1 h2
  have e1 : Mathri.Real.atan2R (F32.val Y) (F32.val X) = a2fF (F32.val Y) (F32.val X) := by
    rw [Mathri.Real.atan2R_abs hY0.ne' hX0, ite_eq_left hY0, one_mul]; rfl
  have e2 := a2fG_eq hX0 hY0.ne' xpos inv hXp
  have e3 : (if inv = true then |F32.val X| else |F32.val Y|) /
      (if inv = true then |F32.val Y| else |F32.val X|) = a' / val b := by
    rw [hXa, abs_of_pos hY0, vY, vX0]; cases inv <;> simp
  rw [e3] at e2
  rw [e1, ← e2, div_eq_mul_one_div _ π] at ax
  exact ax

/-! ## The range of `G` -/

theorem a2pG_bnd {xpos inv : Bool} {Q : ℝ} (h0 : 1 / 2 ^ 277 ≤ Q) (h1 : Q ≤ 1) :
    1 / 2 ^ 302 ≤ a2fG xpos inv Q ∧ a2fG xpos inv Q ≤ 4 := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num) h0
  have hφ0 : 0 ≤ arctan Q := arctan_nonneg.2 hQ0.le
  have hφ1 : arctan Q ≤ π / 4 := Mathri.Real.arctan_le_pi_div_four h1
  have hφh := Mathri.Atan2.atan_half hQ0.le h1
  have hp3 := pi_gt_three
  have hp4 := pi_lt_four
  unfold a2fG
  cases xpos <;> cases inv
  · simp only [Bool.false_eq_true, ite_false]
    constructor <;> linarith only [hφ0, hφ1, hp3, hp4]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    constructor <;> linarith only [hφ0, hφ1, hp3, hp4]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    constructor <;> linarith only [hφh, h0, hφ1, hp4]
  · simp only [ite_true]
    constructor <;> linarith only [hφ0, hφ1, hp3, hp4]

/-! ## The tails -/

/-- The setup of the tails: `v = G/π`, `s = r·RN(1/π)`, the fallback represents `v`. -/
private theorem tail_setup {D : ArcAccData} (hD : ArcAccInst D) (hL : ArcLinOK D = true)
    {a b r : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ga : F32.OnGrid (val a)) (ha0 : 0 < val a)
    (hb1 : val b < 2 ^ (128 : ℤ)) (hab : val a ≤ val b) {xpos inv : Bool}
    (far : A2pFar xpos inv (val a) (val b)) (rf : Fin64 r)
    (re : |val r - a2fG xpos inv (val a / val b)| ≤ atB (a2fG xpos inv (val a / val b))) :
    Fin64 (r * f64w wAtpInvPi) ∧ 1 / 2 ^ 400 ≤ a2fG xpos inv (val a / val b) * (1 / π) ∧
      a2fG xpos inv (val a / val b) * (1 / π) ≤ 2 ∧
      |val (r * f64w wAtpInvPi) - a2fG xpos inv (val a / val b) * (1 / π)| ≤
        16 / 2 ^ 53 * (a2fG xpos inv (val a / val b) * (1 / π)) ∧
      Rep (a2fG xpos inv (val a / val b) * (1 / π)) (a2pFb D a b xpos inv) := by
  have hb0 : 0 < val b := lt_of_lt_of_le ha0 hab
  obtain ⟨-, -, -, -, hQlo, hQ1⟩ := quot_spec fa fb ga ha0 hb0 hb1 hab
  obtain ⟨hGlo, hG4⟩ := a2pG_bnd (xpos := xpos) (inv := inv) hQlo hQ1
  obtain ⟨sf, hv0, hv2, se⟩ := fast_spec rf hGlo hG4 re
  exact ⟨sf, le_trans (by norm_num) hv0, hv2, se, a2pFb_rep _ hD hL fa fb ga ha0 hb1 hab far⟩

/-- **The tail of `atan2pif_cr`**: the word of `RN(G/π)`. -/
theorem tailCR_spec {D : ArcAccData} (hD : ArcAccInst D) (hL : ArcLinOK D = true)
    {a b r : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ga : F32.OnGrid (val a)) (ha0 : 0 < val a)
    (hb1 : val b < 2 ^ (128 : ℤ)) (hab : val a ≤ val b) {xpos inv : Bool}
    (far : A2pFar xpos inv (val a) (val b)) (rf : Fin64 r)
    (re : |val r - a2fG xpos inv (val a / val b)| ≤ atB (a2fG xpos inv (val a / val b))) :
    ∃ z : Binary32, F32.Fin32 z ∧
      F32.val z = Model.roundAt F32.fmt (a2fG xpos inv (val a / val b) * (1 / π)) ∧
      a2pTailCR (a2pFb D) r a b xpos inv = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) := by
  obtain ⟨sf, hv0, hv2, se, hrep⟩ := tail_setup hD hL fa fb ga ha0 hb1 hab far rf re
  unfold a2pTailCR
  dsimp only
  by_cases hp : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wAtpInvPi * f64w Mathri.Atan2.wZhi))) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wAtpInvPi * f64w Mathri.Atan2.wZlo)))
  · rw [ite_eq_left (by rw [decide_eq_true_eq]; exact hp)]
    obtain ⟨f, v⟩ := ziv_pass' sf hv0 hv2 se hp
    exact ⟨_, f, v, rfl⟩
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact hp)]
    obtain ⟨zf, z0, z2, hz⟩ := hrep
    obtain ⟨f, v⟩ := rnd_spec zf (by rw [abs_of_pos z0]; exact z2.trans (by norm_num))
    refine ⟨_, f, ?_, rfl⟩
    rw [v]
    rcases hz with ⟨e, -⟩ | h
    · rw [e]
    · exact (h.round _).symm

/-- **The tail of `atan2pif_in`**: ends around `G/π`. -/
theorem tailIn_spec {D : ArcAccData} (hD : ArcAccInst D) (hL : ArcLinOK D = true)
    {a b r : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ga : F32.OnGrid (val a)) (ha0 : 0 < val a)
    (hb1 : val b < 2 ^ (128 : ℤ)) (hab : val a ≤ val b) {xpos inv : Bool}
    (far : A2pFar xpos inv (val a) (val b)) (rf : Fin64 r)
    (re : |val r - a2fG xpos inv (val a / val b)| ≤ atB (a2fG xpos inv (val a / val b))) :
    F32.EnclX (a2pTailIn (a2pFb D) r a b xpos inv).1 (a2pTailIn (a2pFb D) r a b xpos inv).2.1
      (a2fG xpos inv (val a / val b) * (1 / π)) := by
  obtain ⟨sf, hv0, hv2, se, hrep⟩ := tail_setup hD hL fa fb ga ha0 hb1 hab far rf re
  unfold a2pTailIn
  dsimp only
  split_ifs with hg
  · exact gate_enclX sf hv0 hv2 se hg
  · obtain ⟨zf, z0, z2, hz⟩ := hrep
    rcases hz with ⟨e, g⟩ | h
    · rw [← e]; exact exact_enclX zf z0 z2 (e ▸ g)
    · exact sameCell_enclX zf (lt_of_lt_of_le (by norm_num) hv0) z2 h

/-! ## The general case -/

/-- The general case on finite nonzero `y`, `x`: the tail on `r ≈ G`, `G = a2fF y x`. -/
private theorem gen_cases {α : Type} {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → α) {y x : Binary32} (hy : F32.Fin32 y)
    (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0) :
    ∃ (a b r : Binary64) (xpos inv : Bool), Fin64 a ∧ Fin64 b ∧ F32.OnGrid (val a) ∧ 0 < val a ∧
      val b < 2 ^ (128 : ℤ) ∧ val a ≤ val b ∧ A2pFar xpos inv (val a) (val b) ∧ Fin64 r ∧
      |val r - a2fG xpos inv (val a / val b)| ≤ atB (a2fG xpos inv (val a / val b)) ∧
      a2fG xpos inv (val a / val b) = a2fF (F32.val y) (F32.val x) ∧
      a2pGenA W tl (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        tl r a b xpos inv := by
  obtain ⟨a, b, xpos, inv, hxp, -, vb, fa, fb, ga, gb, ha0, hab, hb1, hG, hgen⟩ :=
    a2pGen_setup W tl hx hy hx0 hy0
  obtain ⟨r, rf, re, hbody⟩ := a2pBody_cases hI tl fa fb ga ha0 hb1 hab xpos inv
  exact ⟨a, b, r, xpos, inv, fa, fb, ga, ha0, hb1, hab, far_of_tmd hy hx hxp vb gb, rf, re, hG,
    hgen.trans hbody⟩

/-- `atan2pi` from the magnitude. -/
private theorem atan2piR_sgn {y x : Binary32} (hy : F32.Fin32 y) (hy0 : F32.val y ≠ 0)
    (hx0 : F32.val x ≠ 0) :
    atan2piR (F32.val y) (F32.val x) =
      (if ExecFloat.Binary.toNatBits y < 2 ^ 31 then 1 else -1) * (a2fF (F32.val y) (F32.val x) * (1 / π)) := by
  unfold atan2piR
  rw [Mathri.Atan2.atan2R_sgn hy hy0 hx0]
  ring

/-! ## Correct rounding -/

/-- **`atan2pif_cr` correctly rounded** (axiom `Mathri.TMD.atan2pif_tmd`). -/
theorem atan2pfG_cr {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {D : ArcAccData}
    (hD : ArcAccInst D) (hL : ArcLinOK D = true) :
    Atan2piSpec32CR (atan2pfG (a2pGenA W (a2pTailCR (a2pFb D)))) := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2pfG_ends _⟩
  obtain ⟨a, b, r, xpos, inv, fa, fb, ga, ha0, hb1, hab, far, rf, re, hG, hgen⟩ :=
    gen_cases hI (a2pTailCR (a2pFb D)) hy hx hy0 hx0
  obtain ⟨z, zf, zv, hz⟩ := tailCR_spec hD hL fa fb ga ha0 hb1 hab far rf re
  rw [atan2pfG_gen _ hy hx hy0 hx0 (hgen.trans hz), F32.sgnOr_eq, atan2piR_sgn hy hy0 hx0, ← hG]
  split_ifs
  · exact ⟨zf, by rw [zv, one_mul]⟩
  · refine ⟨F32.neg_fin zf, ?_⟩
    rw [F32.val_neg zf, zv, neg_one_mul, Model.roundAt_neg_nearest]

/-! ## The interval version -/

private theorem signBit_neg {z : Binary32} (h : F32.signBit z = false) : F32.signBit (-z) = true := by
  have hw := F32.bits32_lt z
  have h31 : ExecFloat.Binary.toNatBits z < 2 ^ 31 := by
    unfold F32.signBit at h; simpa using h
  rw [← F32.ofNatBits_xor_sign z]
  unfold F32.signBit
  rw [F32.toNatBits_ofNatBits32 _ (by rw [Mathri.F32.toNat_xor_sign h31]; omega),
    Mathri.F32.toNat_xor_sign h31]
  simp

/-- The ends of `-v` for `v > 0`: negated and swapped. -/
private theorem enclX_neg {lo hi : Binary32} {v : ℝ} (h : F32.EnclX lo hi v) (hv : 0 < v) :
    F32.EnclX (-hi) (-lo) (-v) := by
  obtain ⟨he, hs, hz, -⟩ := h
  refine ⟨F32.encl_neg he, fun hne z fz e => ?_, fun h => absurd h (by linarith),
    fun _ hf h0 => ?_⟩
  · refine hs (fun e' => hne (by rw [e'])) (-z) (F32.neg_fin fz) ?_
    rw [F32.val_neg fz, e, neg_neg]
  · have fl : F32.Fin32 lo := by
      have := hf; unfold F32.Fin32 at this ⊢; rwa [ExecFloat.Binary.isFinite_neg] at this
    have hl0 : F32.val lo = 0 := by rw [F32.val_neg fl] at h0; linarith
    exact signBit_neg (hz hv fl hl0)

private theorem negEnds_eq (e : Ends32) : negEnds e = (-e.2.1, -e.1, ()) := by
  unfold negEnds F32.endsW
  rw [F32.ofNatBits_xor_sign, F32.ofNatBits_xor_sign]

/-- **`atan2pif_in` encloses `atan2pi` strictly** (axiom `Mathri.TMD.atan2pif_tmd`). -/
theorem atan2pfGI_in {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {D : ArcAccData}
    (hD : ArcAccInst D) (hL : ArcLinOK D = true) :
    Atan2piSpec32In (fun y x =>
      ((atan2pfGI (a2pGenA W (a2pTailIn (a2pFb D))) y x).1,
        (atan2pfGI (a2pGenA W (a2pTailIn (a2pFb D))) y x).2.1)) := by
  obtain ⟨e1, e2⟩ := atan2pfGI_ends (a2pGenA W (a2pTailIn (a2pFb D)))
  refine ⟨fun y x hy hx hy0 hx0 => ?_, e1, e2⟩
  obtain ⟨a, b, r, xpos, inv, fa, fb, ga, ha0, hb1, hab, far, rf, re, hG, hgen⟩ :=
    gen_cases hI (a2pTailIn (a2pFb D)) hy hx hy0 hx0
  have hE := tailIn_spec hD hL fa fb ga ha0 hb1 hab far rf re
  rw [← hgen, hG] at hE
  have hF0 : 0 < a2fF (F32.val y) (F32.val x) * (1 / π) := by
    have hq : 0 < |F32.val y| / |F32.val x| := div_pos (abs_pos.2 hy0) (abs_pos.2 hx0)
    have h0 := arctan_pos.2 hq
    have h1 := arctan_lt_pi_div_two (|F32.val y| / |F32.val x|)
    have hp := pi_pos
    have : 0 < a2fF (F32.val y) (F32.val x) := by
      unfold a2fF; split_ifs <;> linarith only [h0, h1, hp]
    positivity
  dsimp only
  rw [atan2pfGI_gen _ hy hx hy0 hx0, atan2piR_sgn hy hy0 hx0]
  dsimp only
  split_ifs
  · rw [one_mul]; exact hE
  · rw [negEnds_eq, neg_one_mul]; exact enclX_neg hE hF0

end Mathri.Atanpi
