/-
`mathri_logistic_p2` with FMA, in every rounding mode: the kernel on the table (`Mathri.Special.Logistic.lgTabFn`)
for `2^-52 ≤ |x| < 40`, the trivial results by selects, and the FMA-free program of the mode from 40 to 746, on
`±∞` and NaN (`lgFull_spec`).
-/
module

public import Mathri.Special.Logistic.F64.P2.TabFn
public import Mathri.Special.Logistic.F64.P2.Inst
public import Mathri.Special.Logistic.F64.AnyMode.NoFma
public import Mathri.Exp2.F64.CR.QuickHData
import Mathri.Special.Logistic.F64.P2.Tab
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The trivial results -/

/-- `1/2`, `1`, or a product that underflows. -/
private theorem lgValD_evalM (m : Mode) (x : Binary64) :
    lgValD.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if aw x < wLgS then ExecFloat.Binary.mul (d64 wLgHalf) (d64 0x3ff0000000000000) m
      else if x < d64 0 then ExecFloat.Binary.mul (d64 0x1a70000000000000) (d64 0x1a70000000000000) m
      else ExecFloat.Binary.mul (d64 0x3ff0000000000000) (d64 0x3ff0000000000000) m := by
  have ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (BitVec.ofNat 64 wLgS).toNat ↔ aw x < wLgS := by
    rw [word64_abs_toNat]; exact Iff.rfl
  unfold lgValD
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, ht]
  by_cases h : aw x < wLgS
  · simp only [h, ite_true]
  · by_cases h0 : x < d64 0
    · simp only [h, h0, ite_true, ite_false]
    · simp only [h, h0, ite_false]

private theorem prods (m : Mode) (hm : m.InC) :
    ExecFloat.Binary.mul (d64 wLgHalf) (d64 0x3ff0000000000000) m = d64 wLgHalf ∧
      ExecFloat.Binary.mul (d64 0x3ff0000000000000) (d64 0x3ff0000000000000) m = d64 0x3ff0000000000000 ∧
      (ExecFloat.Binary.mul (d64 0x1a70000000000000) (d64 0x1a70000000000000) m = d64 0 ∨
        ExecFloat.Binary.mul (d64 0x1a70000000000000) (d64 0x1a70000000000000) m = d64 1) := by
  rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem exp_far {x : ℝ} (h : x ≤ -746) : Real.exp x ≤ 2 ^ (-1074 : ℤ) := by
  rw [← Real.log_le_log_iff (Real.exp_pos x) (by positivity), Real.log_exp, Real.log_zpow]
  have := Real.log_two_lt_d9
  push_cast; linarith only [h, this]

private theorem half_near {t : ℝ} (h : |t| < 1 / 2 ^ 52) : |1 / 2 - logistic t| ≤ 1 / 2 ^ 54 := by
  have pos : ∀ u : ℝ, 0 < u → u < 1 / 2 ^ 52 → |1 / 2 - logistic u| ≤ 1 / 2 ^ 54 := fun u h0 h1 => by
    obtain ⟨a, b⟩ := logistic_near h0 (h1.le.trans (by norm_num))
    have h3 : u ^ 3 ≤ u := by
      have := pow_le_pow_left₀ h0.le (h1.le.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1)) 2
      rw [one_pow] at this
      have := mul_le_mul_of_nonneg_left this h0.le
      linarith only [this]
    rw [abs_le]; constructor <;> norm_num at h1 ⊢ <;> linarith only [a, b, h1, h3, h0]
  rcases lt_trichotomy t 0 with h0 | h0 | h0
  · rw [abs_of_neg h0] at h
    have := pos (-t) (by linarith only [h0]) h
    rw [logistic_neg, abs_sub_comm] at this
    rwa [show 1 / 2 - logistic t = 1 - logistic t - 1 / 2 by ring]
  · rw [h0, logistic_zero, sub_self, abs_zero]; positivity
  · rw [abs_of_pos h0] at h; exact pos t h0 h

private theorem val_spec (m : Mode) (hm : m.InC) {x : Binary64} (hx : Fin64 x) (h : aw x < wLgS ∨ wLgB ≤ aw x) :
    Fin64 (lgValD.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) ∧
      |val (lgValD.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) - logistic (val x)| ≤
        2 ^ (2 : ℤ) * ulp (logistic (val x)) := by
  obtain ⟨p1, p2, p3⟩ := prods m hm
  obtain ⟨fh, vh⟩ := of_decodes (w := wLgHalf) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vh v1 v0
  rw [lgValD_evalM]
  by_cases hs : aw x < wLgS
  · rw [ite_eq_left hs, p1]
    have hb := (word_cmp hx (c := wLgS) (by decide)).1 hs
    rw [show wordAbs wLgS = 1 / 2 ^ 52 by unfold wordAbs wLgS; norm_num] at hb
    have := half_near hb
    refine ⟨fh, p2_of_rel ?_⟩
    rw [show val (d64 wLgHalf) = 1 / 2 from vh, abs_of_pos (logistic_pos _)]
    obtain ⟨-, b⟩ := abs_le.1 this
    norm_num at this b ⊢; linarith only [this, b]
  · rw [ite_eq_right hs]
    have hB := h.resolve_left hs
    have hb : 746 ≤ |val x| := by
      obtain ⟨-, he, hg⟩ := word_cmp hx (c := wLgB) (by decide)
      rw [show wordAbs wLgB = 746 by unfold wordAbs wLgB; norm_num] at he hg
      rcases hB.eq_or_lt with h | h
      · exact (he h.symm).ge
      · exact (hg h).le
    have hlt : x < d64 0 ↔ val x < 0 := by rw [lt_iff hx f0]; rw [show val (d64 0) = 0 from v0]
    by_cases hn : x < d64 0
    · rw [ite_eq_left hn]
      have h0 := hlt.1 hn
      rw [abs_of_neg h0] at hb
      have l0 := logistic_pos (val x)
      have l1 := (logistic_lt_exp (val x)).le.trans (exp_far (by linarith only [hb]))
      have hu := ulp64_ge_min (logistic (val x))
      obtain ⟨f1', v1'⟩ := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
      have v1'' : val (d64 1) = 2 ^ (-1074 : ℤ) := by
        rw [show val (d64 1) = _ from v1', zpow_neg]; push_cast; rw [one_div]; norm_cast
      have four : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
      rw [four]
      generalize (2 : ℝ) ^ (-1074 : ℤ) = e at l1 hu v1''
      rcases p3 with h | h <;> rw [h]
      · refine ⟨f0, ?_⟩
        rw [show val (d64 0) = 0 from v0, abs_le]; constructor <;> linarith only [l0, l1, hu]
      · refine ⟨f1', ?_⟩
        rw [v1'', abs_le]; constructor <;> linarith only [l0, l1, hu]
    · rw [ite_eq_right hn, p2]
      have h0 := not_lt.1 (mt hlt.2 hn)
      rw [abs_of_nonneg h0] at hb
      have a := one_sub_lt_logistic (val x)
      have b := logistic_lt_one (val x)
      have c := exp_le_two_pow (x := -val x) 57 (by norm_num; linarith only [hb])
      refine ⟨f1, p2_of_rel ?_⟩
      rw [show val (d64 0x3ff0000000000000) = 1 from v1, abs_of_pos (logistic_pos _),
        abs_of_pos (by linarith only [b])]
      norm_num at c ⊢; linarith only [a, c]

/-! ## Every input -/

private theorem hyAbs_spec {x : Binary64} (hx : Fin64 x) : Fin64 (hyAbs x) ∧ val (hyAbs x) = |val x| := by
  have e : hyAbs x = ExecFloat.Binary.abs x := by rw [abs_eq_word]; unfold hyAbs; rw [word64_abs_toNat]
  rw [e]; exact ⟨abs_fin hx, val_abs hx⟩

/-- **`logistic` in the mode `m` on every input**, within 4 ulp, if `far` is. -/
theorem lgFull_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    {far : Fn1D} (farName name : String) (m : Mode) (hm : m.InC)
    (hf : Spec64 DomAll logistic LogisticEnds64 (far.runM m) 2) :
    Spec64 DomAll logistic LogisticEnds64 ((lgFull T far farName name).runM m) 2 := by
  have key := fun x => fullFn_cases (val := lgValD) (near := lgTabFn T name) (far := far) (farName := farName)
    (name := name) (S := wLgS) (H := wLg40) (B := wLgB) (by decide) (by decide) (by decide) (by decide) (by decide) m x
  have sp : ∀ x : Binary64, ¬ Fin64 x → (lgFull T far farName name).runM m x = far.runM m x := by
    intro x hx
    rcases key x with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, e⟩
    · exact absurd (fin_of_aw (h.trans (by decide))) hx
    · exact absurd h hx
    · exact e
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases key x with ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨-, e⟩
    · change (lgFull T far farName name).runM m x = _ at e
      rw [e, lgTabFn_runM]
      obtain ⟨fa, va⟩ := hyAbs_spec hx
      have hb := (word_cmp hx (c := wLg40) (by decide)).1 h
      rw [show wordAbs wLg40 = 40 by unfold wordAbs wLg40; norm_num] at hb
      obtain ⟨f, k⟩ := lgTab_spec hT hs m hx fa va hb
      exact ⟨f, p2_of_rel k⟩
    · change (lgFull T far farName name).runM m x = _ at e
      rw [e]; exact val_spec m hm hx h
    · change (lgFull T far farName name).runM m x = _ at e
      rw [e]; exact hf.1 x hx hd
  · rw [sp x (Mathri.Sinh.nan_not_fin hx)]; exact hf.2.1 x hx
  · rw [sp inf64 (by decide)]; exact hf.2.2.1
  · rw [sp ninf64 (by decide)]; exact hf.2.2.2

namespace F64.P2.TabInst

open Mathri.Exp2.F64.CR

/-- `mathri_logistic_p2` with FMA. -/
def logistic_p2 : Certified64 DomAll logistic LogisticEnds64 where
  fn := lgFull QuickHData.H512 P2.Inst.logistic_p2.fn "logistic_far" "mathri_logistic_p2"
  p := 2
  theorem_ := "Mathri.Special.Logistic.F64.P2.TabInst.logistic_p2"
  sound := by
    have := lgFull_spec QuickHData.tabOK QuickHData.shortOK (far := P2.Inst.logistic_p2.fn) "logistic_far"
      "mathri_logistic_p2" .nearest (.inl rfl) (by
        rw [show P2.Inst.logistic_p2.fn.runM .nearest = P2.Inst.logistic_p2.fn.run from funext (Fn1D.runM_nearest _)]
        exact P2.Inst.logistic_p2.sound)
    rwa [show (lgFull QuickHData.H512 P2.Inst.logistic_p2.fn "logistic_far" "mathri_logistic_p2").runM .nearest = _
      from funext (Fn1D.runM_nearest _)] at this

/-- What it runs outside round-to-nearest: itself, with the end of the mode. The entry for
`Mathri.Registry.altModes64`. -/
def alt : AltMode64 where
  F := logistic64
  onRun g := fun | .cr => False | .p n => Spec64 DomAll logistic LogisticEnds64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLogistic logistic_p2
  alt := lgFull QuickHData.H512 AnyMode.anyFn "logistic_any_far" "mathri_logistic_p2_any"
  bound := wEvery64
  anyMode := runAlt64_every (P := fun f => Spec64 DomAll logistic LogisticEnds64 f 2) logistic_p2.sound fun m hm =>
    lgFull_spec QuickHData.tabOK QuickHData.shortOK _ _ m (.inr hm) (AnyMode.anyFn_spec hm)
  theorem_ := "Mathri.Special.Logistic.F64.P2.TabInst.alt"

end F64.P2.TabInst

end Mathri.Special.Logistic
