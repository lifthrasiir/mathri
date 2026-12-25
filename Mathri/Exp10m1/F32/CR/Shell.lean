/-
The shell of `mathri_exp10m1f_cr` (`Mathri.Exp10m1.x1CRF`) in every rounding mode: the ends,
the special inputs, and the promise `Exp10m1Spec32RM`; with it `Exp10m1Spec32CR` in round to
nearest.
-/
module

public import Mathri.Exp10m1.F32.CR.Spec
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F64.ModeRound
import Mathri.Exp2.F32.CR.Spec
import Mathri.Exp2.F32.Spec

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.F32 (inf32 ninf32 zero32)

set_option exponentiation.threshold 2000

private theorem xhi_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wXHI : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wXHI : Binary32) = 10100891 / 262144 := by
  have := Mathri.F32.of_decodes (w := wXHI) (q := 10100891 / 262144) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem xlo_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wXLO : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wXLO : Binary32) = -8 := by
  have := Mathri.F32.of_decodes (w := wXLO) (q := -8) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Below `-8`: `rnd(-(1 - 2^-40))` rounds like `10^x - 1`. -/
theorem x1_m1 (m : Mode) {X : ℝ} (h : X < -8) :
    F32.IsRound m ((10 : ℝ) ^ X - 1) (rndM m (f64w wM1c)) := by
  obtain ⟨zf, zv⟩ := of_decodes (w := wM1c) (q := -(1 - 1 / 2 ^ 40)) (by decide +kernel)
  push_cast at zv
  obtain ⟨hneg, h1, h2⟩ := x1_below8 h
  obtain ⟨g1, g2⟩ := g25_nM1
  have hz : |val (f64w wM1c)| = 1 - 1 / 2 ^ 40 := by
    rw [zv, abs_of_neg (by norm_num)]; ring
  exact F32.isRound_of_cell_signed m nM1 zf (by rw [zv]; norm_num)
    (by rw [zv]; constructor <;> intro _ <;> [exact hneg; norm_num])
    (by rw [hz, F32.maxR, F32.posMax_eq]; norm_num)
    (by rw [hz, g1]; norm_num) (by rw [hz, g2]; norm_num) (by rw [g1]; exact h1)
    (by rw [g2]; exact h2)

/-- **Every finite nonzero input**: the program's result in the mode `m` is the rounding of
`10^x - 1` in `m`. -/
theorem x1CRF_isRound {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n0 : ℕ} {il : ℚ}
    {L : List (BitVec 64)} {cQ : List ℚ} {X near : List (ℕ × ℕ)}
    (h : X1CROK W nLH cS n0 il L cQ X near) (hax : Mathri.TMD.Exp10m1fCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.IsRound m ((10 : ℝ) ^ F32.val x - 1) (x1CRF m W X x) := by
  have hfin := Mathri.Exp2.e2_finlt hx
  obtain ⟨hHf, hHv⟩ := xhi_spec
  obtain ⟨hLf, hLv⟩ := xlo_spec
  unfold x1CRF
  dsimp only
  rw [ite_eq_left hfin]
  by_cases h1 : F32.val x < 10100891 / 262144
  · rw [ite_eq_left ((F32.lt_iff hx hHf).2 (by rw [hHv]; exact h1))]
    by_cases h2 : F32.val x < -8
    · rw [ite_eq_left ((F32.lt_iff hx hLf).2 (by rw [hLv]; exact h2))]
      exact x1_m1 m h2
    · rw [ite_eq_right (fun h' => h2 (by have := (F32.lt_iff hx hLf).1 h'; rwa [hLv] at this))]
      exact x1CR_main h hax m hx h0 (not_lt.1 h2) h1
  · rw [ite_eq_right (fun h' => h1 (by have := (F32.lt_iff hx hHf).1 h'; rwa [hHv] at this))]
    exact Mathri.Exp2.e2CP_big m (x1_above (not_lt.1 h1))

/-- The test of `Mathri.Exp10m1.x1DirFn_runM` holds past the overflow threshold. -/
theorem x1Dir_big {x : Binary32} (hx : F32.Fin32 x) (h : 2 ^ 128 ≤ e10m1 (F32.val x)) {a b : Binary32} :
    (if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat ∧
      ¬ x < (ExecFloat.Binary.ofNatBits wXHI : Binary32) then a else b) = a := by
  refine ite_eq_left ⟨Mathri.Exp2.e2_finlt hx, fun h' => ?_⟩
  have h1 := (F32.lt_iff hx xhi_spec.1).1 h'
  rw [xhi_spec.2] at h1
  have h2 := x1_below hx h1
  unfold e10m1 at h
  norm_num at h h2; linarith only [h, h2]

/-- It fails elsewhere. -/
theorem x1Dir_rest {x : Binary32} (h : F32.Fin32 x → e10m1 (F32.val x) < 2 ^ 128) {a b : Binary32} :
    (if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat ∧
      ¬ x < (ExecFloat.Binary.ofNatBits wXHI : Binary32) then a else b) = b := by
  refine ite_eq_right fun ⟨h1, h2⟩ => ?_
  have hx : F32.Fin32 x := F32.fin_of_magword (by
    rw [F32.word_abs_toNat _ (F32.bits32_lt x)] at h1; exact h1)
  refine h2 ((F32.lt_iff hx xhi_spec.1).2 ?_)
  rw [xhi_spec.2]
  by_contra hc
  exact absurd (x1_above (not_lt.1 hc)) (not_le.2 (h hx))

/-- The non-finite inputs: NaN to NaN, `+∞` to `+∞`, `-∞` to `-1`. -/
theorem x1CRF_special (m : Mode) (W : X1Words) (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (x1CRF m W X x) = true) ∧
    x1CRF m W X inf32 = inf32 ∧ x1CRF m W X ninf32 = mone32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold x1CRF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold x1CRF inf32; simp +decide only [ite_true, ite_false]
  · unfold x1CRF ninf32 mone32; simp +decide only [ite_true, ite_false]

/-- The zeros of a finite binary32. -/
theorem zero_cases {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have hw := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
  rcases this with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

/-- **`mathri_exp10m1f_cr` in every mode**, from the checks and the axiom's statement. -/
theorem x1CRFn_spec {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n0 : ℕ} {il : ℚ}
    {L : List (BitVec 64)} {cQ : List ℚ} {X near : List (ℕ × ℕ)}
    (h : X1CROK W nLH cS n0 il L cQ X near) (hax : Mathri.TMD.Exp10m1fCell near) {H : ExHash}
    (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    Exp10m1Spec32RM m ((x1CRFn W X H name).runM m) := by
  rw [show (x1CRFn W X H name).runM m = x1CRF m W X from funext (x1CRFn_runM m W hH name)]
  obtain ⟨s1, s2, s3⟩ := x1CRF_special m W X
  refine ⟨fun x hx h0 => x1CRF_isRound h hax m hx h0, s1, s2, s3, fun x hx h0 => ?_⟩
  rcases zero_cases hx h0 with rfl | rfl
  · exact (h.zeros m).1
  · exact (h.zeros m).2

/-- **Round to nearest**: `Exp10m1Spec32CR`. -/
theorem x1Spec32CR_of_RM {f : Binary32 → Binary32} (h : Exp10m1Spec32RM .nearest f) :
    Exp10m1Spec32CR f := by
  have hM : Model.roundAt F32.fmt F32.maxR .nearest = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hm1 : Model.roundAt F32.fmt (-1 : ℝ) .nearest = -1 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-1, 0, by norm_num, by norm_num, by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hmax : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hmax2 : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun x hx hlt => ?_, ⟨fun x hx hge => ?_, h2, h3, h4, h5⟩⟩
  · by_cases h0 : F32.val x = 0
    · rw [h5 x hx h0]
      refine ⟨hx, ?_⟩
      unfold e10m1; rw [h0, Real.rpow_zero, sub_self, hz]
    · have hb : F32.val x < 10100891 / 262144 := by
        by_contra hc
        have := x1_above (x := x) (not_lt.1 hc)
        unfold e10m1 at hlt; linarith only [hlt, this]
      have hF := x1_below hx hb
      have hF1 : -1 < (10 : ℝ) ^ F32.val x - 1 := by
        have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (F32.val x); linarith only [this]
      have r1 : Model.roundAt F32.fmt ((10 : ℝ) ^ F32.val x - 1) .nearest ≤ F32.maxR :=
        hM ▸ Model.roundAt_mono F32.fmt (hF.trans hmax2) _
      have r2 : -1 ≤ Model.roundAt F32.fmt ((10 : ℝ) ^ F32.val x - 1) .nearest :=
        hm1 ▸ Model.roundAt_mono F32.fmt hF1.le _
      have hr := h1 x hx h0
      unfold F32.IsRound e10m1 at hr
      unfold e10m1
      rw [ite_eq_left (by
        rw [abs_le]; constructor
        · have : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
          linarith only [r2, this]
        · exact r1)] at hr
      exact ⟨hr.1, hr.2.1⟩
  · have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) .nearest = 2 ^ 128 :=
      Model.roundAt_of_genericFormat F32.fmt
        ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _
    have h0 : F32.val x ≠ 0 := by
      intro h0; unfold e10m1 at hge; rw [h0, Real.rpow_zero] at hge; norm_num at hge
    have hr' : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt (e10m1 (F32.val x)) .nearest :=
      hg ▸ Model.roundAt_mono F32.fmt hge _
    have hr := h1 x hx h0
    unfold F32.IsRound at hr
    rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr'])]; linarith only [hr', hmax]),
      ite_eq_left (by linarith only [hr']), ite_eq_right (by decide)] at hr
    exact hr

end Mathri.Exp10m1
