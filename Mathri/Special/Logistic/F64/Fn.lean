/-
The binary64 `logistic` and `log1pexp`, within `2^2` ulp in round-to-nearest with no axiom, around any
`e^x` (`E`) and `log(1 + x)` (`L`) within one ulp:

    logistic:  x < -40          E(x)                              e^x - logistic x ≤ e^(2x)
               -40 ≤ x < -2     b - b·(b/(1 + b)), b = E(x)
               -2 ≤ x < 40      1/(1 + E(-x))
               x ≥ 40           1
    log1pexp:  x < -40          E(x)
               -40 ≤ x < 40     L(E(x))
               x ≥ 40           x

The kernels are bounded in `Mathri.Special.Logistic.F64.Ulp`; `logit` is `Mathri.Special.Logistic.F64.AnyMode.ltFn`.
-/
module

public import Mathri.Special.Logistic.F64.Ulp
public import Mathri.Special.Logistic.Spec
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Cell
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `-2`, `-40`, `40`. -/
def wM2 : Nat := 0xc000000000000000
def wM40 : Nat := 0xc044000000000000
def w40 : Nat := 0x4044000000000000

/-! ## The models -/

/-- `logistic`. -/
def lg64 (E : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  if decide ((ux &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat) then
    if decide (x < f64w wM2) then
      if decide (x < f64w wM40) then E x else lgB E x
    else if decide (x < f64w w40) then lgQ E x
    else f64w 0x3ff0000000000000
  else if decide (ux = 0x7ff0000000000000#64) then f64w 0x3ff0000000000000
  else if decide (ux = 0xfff0000000000000#64) then f64w 0
  else f64w 0x7ff8000000000000

/-- `log1pexp`. -/
def sp64 (E L : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  if decide ((ux &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat) then
    if decide (x < f64w w40) then (if decide (x < f64w wM40) then E x else spQ E L x)
    else x
  else if decide (ux = 0x7ff0000000000000#64) then x
  else if decide (ux = 0xfff0000000000000#64) then f64w 0
  else f64w 0x7ff8000000000000

/-! ## The programs -/

/-- A call of the one-argument function `f` as the C function `name`. -/
def callF (name : String) (f : Fn1D) {Γ : List Ty} (a : Exp Γ .f64) (h : Inline := .hot) :
    Exp Γ .f64 :=
  .call (ps := [.f64]) name h f.body (.tcons a .tnil)

theorem callF_eval (name : String) (f : Fn1D) {Γ : List Ty} (a : Exp Γ .f64) (h : Inline)
    (ρ : Env Γ) : (callF name f a h).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      f.run (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

/-- `lg64`, in the context `[x]`. -/
def lg64IR (E : Fn1D) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
      true)
    (.ite (.lt64 (v# 1) (.f64 wM2))
      -- b: [b, ux, x]
      (.let_ "b" (callF "logistic_exp" E (v# 1))
        (.ite (.lt64 (v# 2) (.f64 wM40)) (v# 0)
          (.sub64 (v# 0) (.mul64 (v# 0)
            (.div64 (v# 0) (.add64 (.f64 0x3ff0000000000000) (v# 0)))))))
    (.ite (.lt64 (v# 1) (.f64 w40))
      (.div64 (.f64 0x3ff0000000000000)
        (.add64 (.f64 0x3ff0000000000000) (callF "logistic_exp" E (.neg64 (v# 1)))))
      (.f64 0x3ff0000000000000)))
  (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (.f64 0x3ff0000000000000)
  (.ite (.eq (v# 0) (.word 0xfff0000000000000#64)) (.f64 0)
    (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- `sp64`, in the context `[x]`, with `E` and `L` called `nE` and `nL`. -/
def sp64NamedIR (nE nL : String) (E L : Fn1D) : Exp [.f64] .f64 :=
  .let_ "" (.bits64 (v# 0))
  (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
      true)
    (.ite (.lt64 (v# 1) (.f64 w40))
      (.ite (.lt64 (v# 1) (.f64 wM40)) (callF nE E (v# 1))
        (callF nL L (callF nE E (v# 1))))
      (v# 1))
  (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (v# 1)
  (.ite (.eq (v# 0) (.word 0xfff0000000000000#64)) (.f64 0)
    (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- `sp64`, in the context `[x]`. -/
def sp64IR (E L : Fn1D) : Exp [.f64] .f64 := sp64NamedIR "logistic_exp" "logistic_log1p" E L

def logisticFn (E : Fn1D) (name : String) : Fn1D := ⟨name, lg64IR E⟩
def log1pexpFn (E L : Fn1D) (name : String) : Fn1D := ⟨name, sp64IR E L⟩

theorem logisticFn_run (E : Fn1D) (name : String) : (logisticFn E name).run = lg64 E.run := by
  funext x
  unfold logisticFn Fn1D.run Exp.eval
  simp only [lg64IR, Exp.evalP, callF_eval]
  rfl

theorem log1pexpFn_run (E L : Fn1D) (name : String) :
    (log1pexpFn E L name).run = sp64 E.run L.run := by
  funext x
  unfold log1pexpFn Fn1D.run Exp.eval
  simp only [sp64IR, sp64NamedIR, Exp.evalP, callF_eval]
  rfl

theorem sp64NamedFn_run (nE nL : String) (E L : Fn1D) (name : String) :
    (Fn1D.mk name (sp64NamedIR nE nL E L)).run = sp64 E.run L.run := by
  funext x
  unfold Fn1D.run Exp.eval
  simp only [sp64NamedIR, Exp.evalP, callF_eval]
  rfl

/-! ## The word of `x` -/

theorem word_eq_iff64 (x : Binary64) (w : ℕ) (hw : w < 2 ^ 64) :
    bits64 x = BitVec.ofNat 64 w ↔ x = ExecFloat.Binary.ofNatBits w := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [word64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this
    rw [← this, ExecFloat.Binary.ofNatBits_toNatBits]
  · rintro rfl
    unfold bits64
    rw [toNatBits_ofNatBits64 _ hw]

theorem fin_word64 {x : Binary64} (hx : Fin64 x) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
  rw [word64_abs_toNat]; exact sp64_fin_lt hx

theorem nan_word64 {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat ∧
      bits64 x ≠ 0x7ff0000000000000#64 ∧ bits64 x ≠ 0xfff0000000000000#64 := by
  have h := sp64_nan_word hx
  refine ⟨?_, ?_, ?_⟩
  · rw [word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
  · intro h2; have := (word_eq_iff64 x _ (by norm_num)).1 h2; rw [this] at hx
    exact absurd hx (by decide)
  · intro h2; have := (word_eq_iff64 x _ (by norm_num)).1 h2; rw [this] at hx
    exact absurd hx (by decide)

theorem nan64 : ExecFloat.Binary.isNaN (f64w 0x7ff8000000000000) = true := by decide

theorem lt_c {y : Binary64} (hy : Fin64 y) {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    y < f64w w ↔ val y < (q : ℝ) := by
  obtain ⟨h1, h2⟩ := of_decodes h
  rw [lt_iff hy h1, h2]

theorem dM2 : decodes wM2 (-2) = true := by decide +kernel
theorem dM40 : decodes wM40 (-40) = true := by decide +kernel
theorem d40 : decodes w40 40 = true := by decide +kernel

/-! ## `logistic` -/

/-- Below `-40`, `e^x` for a value between `e^x - e^(2x)` and `e^x`. -/
theorem low_spec {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) {x : Binary64}
    (hx : Fin64 x) (h : val x < -40) {v : ℝ} (v0 : 0 < v) (h1 : v < Real.exp (val x))
    (h2 : Real.exp (val x) - Real.exp (val x) * Real.exp (val x) ≤ v) :
    Fin64 (E x) ∧ |val (E x) - v| ≤ 2 ^ (2 : ℤ) * ulp v := by
  have hl := Real.log_two_gt_d9
  obtain ⟨hf, he⟩ := hE.1 x hx (by linarith only [h, hl])
  rw [zpow_zero, one_mul] at he
  have h3 := exp_le_two_pow (x := val x) 57 (by push_cast; linarith only [h])
  have e0 := Real.exp_pos (val x)
  refine ⟨hf, p2_of_near he v0 e0 ?_⟩
  have h4 : Real.exp (val x) * Real.exp (val x) ≤ 1 / 2 ^ 57 * Real.exp (val x) :=
    mul_le_mul_of_nonneg_right h3 e0.le
  rw [abs_of_pos (by linarith only [h1])]
  norm_num at h4 ⊢
  linarith only [h2, h4, e0]

theorem lg64_spec {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) :
    Spec64 DomAll logistic LogisticEnds64 (lg64 E) 2 := by
  refine ⟨fun x hx _ => ?_, fun x hx => ?_, ?_, ?_⟩
  · have c1 := lt_c hx dM40
    have c2 := lt_c hx d40
    have c3 := lt_c hx dM2
    push_cast at c1 c2 c3
    unfold lg64
    simp only [fin_word64 hx, c1, c2, c3, decide_true, ite_true, decide_eq_true_eq]
    by_cases h3 : val x < -2
    · by_cases h1 : val x < -40
      · simp only [h1, h3, ite_true]
        exact low_spec hE hx h1 (logistic_pos _) (logistic_lt_exp _) (logistic_ge_exp _)
      · simp only [h1, h3, ite_true, ite_false]
        exact lgB_ulp hE hx (not_lt.1 h1) h3.le
    · by_cases h2 : val x < 40
      · simp only [h2, h3, ite_true, ite_false]
        exact lgQ_ulp hE hx (not_lt.1 h3) h2.le
      · simp only [h2, h3, ite_false]
        obtain ⟨o1, o2⟩ := one_spec
        refine ⟨o1, p2_of_rel ?_⟩
        rw [o2, abs_of_pos (logistic_pos _)]
        have h3 := one_sub_lt_logistic (val x)
        have h4 := logistic_lt_one (val x)
        have h5 := exp_le_two_pow (x := -val x) 57 (by push_cast; linarith only [not_lt.1 h2])
        rw [abs_of_pos (by linarith only [h4])]
        norm_num at h5 ⊢
        linarith only [h3, h4, h5]
  · obtain ⟨h1, h2, h3⟩ := nan_word64 hx
    unfold lg64
    simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ite_false]
    exact nan64
  · unfold lg64 inf64; simp +decide only [ite_true, ite_false]
  · unfold lg64 ninf64 zero64; simp +decide only [ite_true, ite_false]

/-! ## `log1pexp` -/

theorem sp64_spec {E L : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hL : Mathri.Log1p.Log1pSpec64 L 0) :
    Spec64 DomAll log1pexp Log1pexpEnds64 (sp64 E L) 2 := by
  refine ⟨fun x hx _ => ?_, fun x hx => ?_, ?_, ?_⟩
  · have c1 := lt_c hx dM40
    have c2 := lt_c hx d40
    push_cast at c1 c2
    unfold sp64
    simp only [fin_word64 hx, c1, c2, decide_true, ite_true, decide_eq_true_eq]
    by_cases h2 : val x < 40
    · by_cases h1 : val x < -40
      · simp only [h1, h2, ite_true]
        exact low_spec hE hx h1 (log1pexp_pos _) (log1pexp_lt_exp _) (log1pexp_ge_exp _)
      · simp only [h1, h2, ite_true, ite_false]
        exact spQ_ulp hE hL hx (not_lt.1 h1) h2.le
    · simp only [h2, ite_false]
      refine ⟨hx, p2_of_rel ?_⟩
      obtain ⟨h3, h4⟩ := log1pexp_sub (val x)
      have h5 := exp_le_two_pow (x := -val x) 57 (by push_cast; linarith only [not_lt.1 h2])
      rw [abs_of_pos (log1pexp_pos _), abs_of_neg (by linarith only [h3])]
      norm_num at h5 ⊢
      linarith only [h3, h4, h5, not_lt.1 h2]
  · obtain ⟨h1, h2, h3⟩ := nan_word64 hx
    unfold sp64
    simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ite_false]
    exact nan64
  · unfold sp64 inf64; simp +decide only [ite_true, ite_false]
  · unfold sp64 ninf64 zero64; simp +decide only [ite_true, ite_false]

end Mathri.Special.Logistic
