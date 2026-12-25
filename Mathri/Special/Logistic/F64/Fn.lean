/-
The binary64 `logistic`, `log1pexp` and `logit`, within `2^2` ulp in round-to-nearest with no axiom,
around any `e^x` (`E`), `log(1 + x)` (`L`) and `log x` (`G`) within one ulp:

    logistic:  x < -40          E(x)                              e^x - logistic x ≤ e^(2x)
               -40 ≤ x < -2     b - b·(b/(1 + b)), b = E(x)
               -2 ≤ x < 40      1/(1 + E(-x))
               x ≥ 40           1
    log1pexp:  x < -40          E(x)
               -40 ≤ x < 40     L(E(x))
               x ≥ 40           x
    logit:     0 < x < 2^-1000  G(x)                              log x - logit x = log(1 - x)
               2^-1000 ≤ x < 1  ±L(|1 - 2x|/min(x, 1 - x))

The kernels are bounded in `Mathri.Special.Logistic.F64.Ulp` and `UlpLogit`.
-/
module

public import Mathri.Special.Logistic.F64.Ulp
public import Mathri.Special.Logistic.F64.UlpLogit
public import Mathri.Special.Logistic.Spec
public import Mathri.Log.Spec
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

/-- `-2`, `-40`, `40`, `2^-1000`. -/
def wM2 : Nat := 0xc000000000000000
def wM40 : Nat := 0xc044000000000000
def w40 : Nat := 0x4044000000000000
def wP1000 : Nat := 0x0170000000000000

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

/-- `logit`. -/
def lt64 (L G : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  if decide ((ux - 1#64).toNat < (0x3fefffffffffffff#64).toNat) then
    if decide (x < f64w wP1000) then G x
    else if decide (ux = 0x3fe0000000000000#64) then f64w 0
    else
      let z := ltQ L x
      let n := -z
      if decide (x < f64w 0x3fe0000000000000) then n else z
  else if decide (ux &&& 0x7fffffffffffffff#64 = 0#64) then f64w 0xfff0000000000000
  else if decide (ux = 0x3ff0000000000000#64) then f64w 0x7ff0000000000000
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

/-- `sp64`, in the context `[x]`. -/
def sp64IR (E L : Fn1D) : Exp [.f64] .f64 :=
  .let_ "" (.bits64 (v# 0))
  (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
      true)
    (.ite (.lt64 (v# 1) (.f64 w40))
      (.ite (.lt64 (v# 1) (.f64 wM40)) (callF "logistic_exp" E (v# 1))
        (callF "logistic_log1p" L (callF "logistic_exp" E (v# 1))))
      (v# 1))
  (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (v# 1)
  (.ite (.eq (v# 0) (.word 0xfff0000000000000#64)) (.f64 0)
    (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- `ltQ` on `x` in `v# 1`. -/
def ltQ64IR (L : Fn1D) : Exp [.u64, .f64] .f64 :=
  .ite (.lt64 (v# 1) (.f64 0x3fe0000000000000))
    (callF "logistic_log1p" L
      (.div64 (.sub64 (.f64 0x3ff0000000000000) (.add64 (v# 1) (v# 1))) (v# 1)))
    (callF "logistic_log1p" L
      (.div64 (.sub64 (.add64 (v# 1) (v# 1)) (.f64 0x3ff0000000000000))
        (.sub64 (.f64 0x3ff0000000000000) (v# 1))))

/-- `lt64`, in the context `[x]`. -/
def lt64IR (L G : Fn1D) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#64)) (.word 0x3fefffffffffffff#64)) true)
    (.ite (.lt64 (v# 1) (.f64 wP1000)) (callF "logistic_log" G (v# 1) .cold)
    (.ite (.eq (v# 0) (.word 0x3fe0000000000000#64)) (.f64 0)
      -- z: [z, ux, x]; n: [n, z, ux, x]
      (.let_ "z" (ltQ64IR L)
      (.let_ "n" (.neg64 (v# 0)) (.ite (.lt64 (v# 3) (.f64 0x3fe0000000000000)) (v# 0) (v# 1))))))
  (.ite (.eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0#64))
    (.flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64)))
  (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64))
    (.flag .divByZero (v# 1) (.ofBits64 (.word 0x7ff0000000000000#64)))
  (.ite (.ult (.word 0x7ff0000000000000#64) (.and (v# 0) (.word 0x7fffffffffffffff#64)))
    (.ofBits64 (.word 0x7ff8000000000000#64))
    (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

def logisticFn (E : Fn1D) (name : String) : Fn1D := ⟨name, lg64IR E⟩
def log1pexpFn (E L : Fn1D) (name : String) : Fn1D := ⟨name, sp64IR E L⟩
def logitFn (L G : Fn1D) (name : String) : Fn1D := ⟨name, lt64IR L G⟩

theorem logisticFn_run (E : Fn1D) (name : String) : (logisticFn E name).run = lg64 E.run := by
  funext x
  unfold logisticFn Fn1D.run Exp.eval
  simp only [lg64IR, Exp.evalP, callF_eval]
  rfl

theorem log1pexpFn_run (E L : Fn1D) (name : String) :
    (log1pexpFn E L name).run = sp64 E.run L.run := by
  funext x
  unfold log1pexpFn Fn1D.run Exp.eval
  simp only [sp64IR, Exp.evalP, callF_eval]
  rfl

theorem logitFn_run (L G : Fn1D) (name : String) : (logitFn L G name).run = lt64 L.run G.run := by
  funext x
  unfold logitFn Fn1D.run Exp.eval
  simp only [lt64IR, ltQ64IR, Exp.evalP, callF_eval, Env.get, ite_self, lt64, ltQ]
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
theorem dP1000 : decodes wP1000 (1 / 2 ^ 1000) = true := by decide +kernel
theorem dH : decodes 0x3fe0000000000000 (1 / 2) = true := by decide +kernel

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

/-! ## `logit` -/

theorem one64_val : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := one_spec

/-- `0 < x < 1` on the word. -/
theorem unit_word64 {x : Binary64} :
    ((bits64 x - 1#64).toNat < (0x3fefffffffffffff#64).toNat) ↔
      Fin64 x ∧ 0 < val x ∧ val x < 1 := by
  have hb := toNatBits_lt64 x
  have e : (bits64 x - 1#64).toNat = (ExecFloat.Binary.toNatBits x + (2 ^ 64 - 1)) % 2 ^ 64 := by
    unfold bits64
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, show (0x3fefffffffffffff#64).toNat = 0x3fefffffffffffff from rfl]
  have w1 : wordAbs 0x3ff0000000000000 = 1 := sp64_wa_one
  constructor
  · intro h
    have hw : 0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
      omega
    have hx : Fin64 x := fin_of_magword (by omega)
    obtain ⟨s1, -, s3, -⟩ := val_word_sign x hx
    have p := s1 (by omega)
    have hc := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
    rw [w1, abs_of_nonneg p] at hc
    exact ⟨hx, lt_of_le_of_ne p (Ne.symm (s3 (by omega))), hc⟩
  · rintro ⟨hx, p, q⟩
    obtain ⟨-, s2, -, s4⟩ := val_word_sign x hx
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra h; have := s2 (by omega); linarith only [this, p]
    have hz : ExecFloat.Binary.toNatBits x ≠ 0 := by
      intro h; have := s4 (by omega); linarith only [this, p]
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
      by_contra h
      have := word_ge hx (c := 0x3ff0000000000000) (by norm_num) h
      rw [w1, abs_of_pos p] at this; linarith only [this, q]
    omega

theorem lt64_spec {L G : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0)
    (hG : Mathri.Log.LogSpec64 G 0) : Spec64 DomUnit logit LogitEnds64 (lt64 L G) 2 := by
  obtain ⟨o1, o2⟩ := one64_val
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := hd
    have c1 := lt_c hx dP1000
    have c2 := lt_c hx dH
    push_cast at c1 c2
    unfold lt64
    simp only [unit_word64.2 ⟨hx, h0, h1⟩, c1, c2, decide_true, ite_true, decide_eq_true_eq]
    by_cases ht : val x < 1 / 2 ^ 1000
    · simp only [ht, ite_true]
      obtain ⟨f, v⟩ := hG.1 x hx h0
      rw [zpow_zero, one_mul] at v
      -- `logit x = log x - log (1 - x)`, `0 ≤ -log (1 - x) ≤ 2x`
      have e : logit (val x) = Real.log (val x) - Real.log (1 - val x) := by
        unfold logit; exact Real.log_div h0.ne' (by linarith only [h1])
      have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have t3 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 := by norm_num
      have l1 : Real.log (1 - val x) ≤ 0 :=
        Real.log_nonpos (by linarith only [h1]) (by linarith only [h0])
      have l2 : -(2 * val x) ≤ Real.log (1 - val x) := by
        have := Real.one_sub_inv_le_log_of_pos (by linarith only [h1] : 0 < 1 - val x)
        have e2 : 1 - (1 - val x)⁻¹ = -(val x / (1 - val x)) := by
          have : (1 : ℝ) - val x ≠ 0 := by linarith only [h1]
          field_simp; ring
        have e3 : val x / (1 - val x) ≤ 2 * val x := by
          rw [div_le_iff₀ (by linarith only [h1])]
          have := mul_le_mul_of_nonneg_left (by linarith only [ht, t2, t3] : 1 / 2 ≤ 1 - val x) h0.le
          linarith only [this]
        rw [e2] at this; linarith only [this, e3]
      have l3 : Real.log (val x) ≤ -1 := by
        have h5 : Real.log (val x) ≤ Real.log (1 / 2 ^ 1000) := Real.log_le_log h0 ht.le
        rw [one_div, Real.log_inv, Real.log_pow] at h5
        have hl := Real.log_two_gt_d9
        push_cast at h5; linarith only [h5, hl]
      have hneg : logit (val x) ≤ -(1 / 2) := by rw [e]; linarith only [l2, l3, ht, t2, t3]
      have lp : 0 < -Real.log (val x) := by linarith only [l3]
      have := p2_of_near (a := -val (G x)) (v := -logit (val x)) (w := -Real.log (val x))
        (by rw [ulp_neg, show -val (G x) - -Real.log (val x) = -(val (G x) - Real.log (val x)) by ring,
              abs_neg]; exact v)
        (by linarith only [hneg]) lp (by
          norm_num at t2
          rw [show -Real.log (val x) - -logit (val x) = -Real.log (1 - val x) by rw [e]; ring,
            abs_of_nonneg (by linarith only [l1])]
          norm_num
          linarith only [l2, ht, t2, hneg])
      rw [ulp_neg, show -val (G x) - -logit (val x) = -(val (G x) - logit (val x)) by ring,
        abs_neg] at this
      exact ⟨f, this⟩
    · simp only [ht, ite_false]
      by_cases hh : bits64 x = 0x3fe0000000000000#64
      · simp only [hh, ite_true]
        rw [(word_eq_iff64 x _ (by norm_num)).1 hh, show val (ExecFloat.Binary.ofNatBits
          0x3fe0000000000000 : Binary64) = 1 / 2 from half_spec.2, logit_half]
        obtain ⟨z1, z2⟩ := sp64_zero64
        have z1' : Fin64 (f64w 0) := z1
        have z2' : val (f64w 0) = 0 := z2
        refine ⟨z1', p2_of_rel ?_⟩
        rw [z2']; simp
      · simp only [hh, ite_false]
        have hne : val x ≠ 1 / 2 := by
          intro h
          apply hh
          rw [word_eq_iff64 x _ (by norm_num)]
          have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
            by_contra hc
            have := (val_word_sign x hx).2.1 (by omega); linarith only [this, h0]
          have hc := word_cmp hx (c := 0x3fe0000000000000) (by norm_num)
          rw [show wordAbs 0x3fe0000000000000 = 1 / 2 by unfold wordAbs; norm_num, h,
            abs_of_pos (by norm_num)] at hc
          rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3fe0000000000000 with h' | h' | h'
          · exact absurd (hc.1 h') (lt_irrefl _)
          · rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
          · exact absurd (hc.2.2 h') (lt_irrefl _)
        obtain ⟨-, -, s1, s2⟩ := ltQ_spec hL hx (not_lt.1 ht) h1 hne
        obtain ⟨f, v⟩ := ltQ_ulp hL hx (not_lt.1 ht) h1 hne
        by_cases hlt : val x < 1 / 2
        · simp only [hlt, ite_true]
          refine ⟨neg_fin f, ?_⟩
          rw [abs_of_neg (s1 hlt), ulp_neg] at v
          rw [val_neg f, show -val (ltQ L x) - logit (val x) =
            -(val (ltQ L x) - -logit (val x)) by ring, abs_neg]
          exact v
        · simp only [hlt, ite_false]
          rw [abs_of_pos (s2 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)))] at v
          exact ⟨f, v⟩
  · unfold lt64
    dsimp only
    rw [ite_eq_right (by
        rw [decide_eq_true_eq]; intro h2
        obtain ⟨a, b, d⟩ := unit_word64.1 h2; exact hx ⟨a, b.le, d.le⟩),
      ite_eq_right (by
        rw [decide_eq_true_eq]; intro h2
        have h3 := congrArg BitVec.toNat h2
        rw [word64_abs_toNat] at h3
        have h3' : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := h3
        have hf : Fin64 x := fin_of_magword (by omega)
        have := (val_word_sign x hf).2.2.2 h3'
        exact hx ⟨hf, by rw [this], by rw [this]; norm_num⟩),
      ite_eq_right (by
        rw [decide_eq_true_eq]; intro h2
        rw [(word_eq_iff64 x _ (by norm_num)).1 h2] at hx
        exact hx ⟨o1, by rw [o2]; norm_num, o2.le⟩)]
    exact nan64
  · have hz : bits64 x &&& 0x7fffffffffffffff#64 = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [word64_abs_toNat, word_zero hx h0]; rfl)
    unfold lt64
    dsimp only
    rw [ite_eq_right (by
        rw [decide_eq_true_eq]; intro h
        have := (unit_word64.1 h).2.1; linarith only [this, h0]),
      ite_eq_left (decide_eq_true hz)]
    rfl
  · unfold lt64 inf64; simp +decide only [ite_true, ite_false]
  · unfold lt64 zero64; simp +decide only [ite_true, ite_false]

end Mathri.Special.Logistic
