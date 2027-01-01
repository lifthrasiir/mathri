/-
The certified programs of `hypot` to nearest on the function `wideF` (`Mathri.Hypot.F64.WideFn`): a kernel that keeps
`Ok`, or `OkP p`, in the middle of the range (`KerOk`) makes a program that does everywhere (`vFn_ok`, `sFn_ok`).
-/
module

public import Mathri.Hypot.F64.WideFn
import Mathri.Hypot.F64.AnyMode.Root
import Mathri.F64.Interval
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Hypot.F64.WideInst

open Mathri.IR Mathri.Hypot Mathri.Hypot.F64.Wide Mathri.F64 FloatLib.Floats

set_option maxRecDepth 8000

local notation "pl" => (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32)

/-! ## The promises -/

/-- What a kernel keeps on `|x|`, `|y| <= 2^494`, one of them at least `2^-400`. -/
def KerOk (p : Binary64 → Binary64 → Binary64 → Prop) (K : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {x y : Binary64}, Fin64 x → Fin64 y → |val x| ≤ 2 ^ (494 : ℤ) → |val y| ≤ 2 ^ (494 : ℤ) →
    (2 : ℝ) ^ (-400 : ℤ) ≤ |val x| ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val y| → p x y (K x y)

theorem nK_ker : KerOk Ok nK := fun fx fy hx hy h => nK_ok (n_range fx fy hx hy h)
theorem qK_ker : KerOk (OkP 0) qK := fun fx fy hx hy h => .inr (qK_spec (q_range fx fy hx hy h))
theorem nTh_ker : KerOk (OkP 1) nTh := fun fx fy hx hy h => .inr (p1_ker (n_range fx fy hx hy h))

/-- Words below `1517·2^52`, one of them from `623·2^52` up. -/
theorem mid_facts {x y : Binary64} (hx : (wAbs x).toNat < 1517 * 2 ^ 52) (hy : (wAbs y).toNat < 1517 * 2 ^ 52)
    (h : 623 * 2 ^ 52 ≤ (wAbs x).toNat ∨ 623 * 2 ^ 52 ≤ (wAbs y).toNat) :
    Fin64 x ∧ Fin64 y ∧ |val x| ≤ 2 ^ (494 : ℤ) ∧ |val y| ≤ 2 ^ (494 : ℤ) ∧
      ((2 : ℝ) ^ (-400 : ℤ) ≤ |val x| ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val y|) := by
  have e : ∀ z : Binary64, (wAbs z).toNat = ExecFloat.Binary.toNatBits z % 2 ^ 63 := word64_abs_toNat
  have f : ∀ {z : Binary64}, (wAbs z).toNat < 1517 * 2 ^ 52 → Fin64 z := fun {z} h =>
    (fin_iff_wAbs z).2 (h.trans (by norm_num))
  have up : ∀ {z : Binary64}, (wAbs z).toNat < 1517 * 2 ^ 52 → |val z| ≤ 2 ^ (494 : ℤ) := fun {z} h => by
    have := abs_lt_of_word (f h) (T := 1517) (by norm_num) (by have := e z; omega)
    exact this.le.trans (le_of_eq (by norm_num))
  have lo : ∀ {z : Binary64}, (wAbs z).toNat < 1517 * 2 ^ 52 → 623 * 2 ^ 52 ≤ (wAbs z).toNat →
      (2 : ℝ) ^ (-400 : ℤ) ≤ |val z| := fun {z} h h' => by
    have := (le_abs_of_word (f h) (T := 623) (by norm_num) (by have := e z; omega)).1
    exact (le_of_eq (by norm_num)).trans this
  exact ⟨f hx, f hy, up hx, up hy, h.imp (lo hx) (lo hy)⟩

private theorem ker_at {p : Binary64 → Binary64 → Binary64 → Prop} {K : Binary64 → Binary64 → Binary64}
    (hK : KerOk p K) {x y : Binary64} (hx : (wAbs x).toNat < 1517 * 2 ^ 52) (hy : (wAbs y).toNat < 1517 * 2 ^ 52)
    (h : 623 * 2 ^ 52 ≤ (wAbs x).toNat ∨ 623 * 2 ^ 52 ≤ (wAbs y).toNat) : p x y (K x y) := by
  obtain ⟨fx, fy, x1, y1, h⟩ := mid_facts hx hy h
  exact hK fx fy x1 y1 h

/-- The words that the test of the SPMD programs lets through. -/
theorem near_words {a b : BitVec 64} (h1 : (a - b + 0x01b0000000000000#64).toNat < (0x0360000000000000#64).toNat)
    (h2 : (a - 0x26f0000000000000#64).toNat < (0x3630000000000000#64).toNat) :
    a.toNat < 1517 * 2 ^ 52 ∧ b.toNat < 1517 * 2 ^ 52 ∧ 623 * 2 ^ 52 ≤ a.toNat := by
  have := a.isLt
  have := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (0x01b0000000000000#64).toNat = 27 * 2 ^ 52 from rfl,
    show (0x0360000000000000#64).toNat = 54 * 2 ^ 52 from rfl] at h1
  rw [BitVec.toNat_sub, show (0x26f0000000000000#64).toNat = 623 * 2 ^ 52 from rfl,
    show (0x3630000000000000#64).toNat = 867 * 2 ^ 52 from rfl] at h2
  omega

/-- The words that the test of the scalar programs lets through. -/
theorem hi_words {a b : BitVec 64}
    (h : (hiW a b - 0x26f0000000000000#64).toNat < (0x3630000000000000#64).toNat) :
    a.toNat < 1517 * 2 ^ 52 ∧ b.toNat < 1517 * 2 ^ 52 ∧ (623 * 2 ^ 52 ≤ a.toNat ∨ 623 * 2 ^ 52 ≤ b.toNat) := by
  have := (hiW a b).isLt
  rw [BitVec.toNat_sub, show (0x26f0000000000000#64).toNat = 623 * 2 ^ 52 from rfl,
    show (0x3630000000000000#64).toNat = 867 * 2 ^ 52 from rfl] at h
  unfold hiW at h this
  split_ifs at h this <;> omega

theorem vFn_ok {p : Binary64 → Binary64 → Binary64 → Prop} {K : Binary64 → Binary64 → Binary64}
    {ker : Exp KCtx .f64} (hk : ∀ x y, ker.evalP pl (kEnv x y) = K x y) (hK : KerOk p K)
    (hw : ∀ x y, p x y (wideF x y)) (name : String) (x y : Binary64) : p x y ((vFn name ker).run x y) := by
  have e : (vFn name ker).run x y =
      if (wAbs x - wAbs y + 0x01b0000000000000#64).toNat < (0x0360000000000000#64).toNat ∧
          (wAbs x - 0x26f0000000000000#64).toNat < (0x3630000000000000#64).toNat then K x y else wideF x y := by
    rw [Fn2D.run, show (vFn name ker).body = _ from rfl, Exp.eval]
    unfold vFn
    simp only [Exp.evalP, Env.get, and_ite]
    exact if_congr Iff.rfl (hk x y) (wide_up x y)
  rw [e]
  split_ifs with h
  · obtain ⟨a, b, c⟩ := near_words h.1 h.2
    exact ker_at hK a b (.inl c)
  · exact hw x y

theorem sIR_ok {p : Binary64 → Binary64 → Binary64 → Prop} {K : Binary64 → Binary64 → Binary64}
    {ker : Exp KCtx .f64} (hk : ∀ x y, ker.evalP pl (kEnv x y) = K x y) (hK : KerOk p K)
    (hw : ∀ x y, p x y (wideF x y)) (x y : Binary64) : p x y ((sIR ker).evalP pl (.cons y (.cons x .nil))) := by
  have e : (sIR ker).evalP pl (.cons y (.cons x .nil)) =
      if isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y)) then
        if decide (absW x < absW y) = true then absW y else absW x
      else if (hiW (wAbs x) (wAbs y) - 0x26f0000000000000#64).toNat < (0x3630000000000000#64).toNat then K x y
      else wideF x y := by
    unfold sIR
    rw [farIR_eval]
    refine if_congr Iff.rfl rfl ?_
    exact if_congr decide_eq_true_iff ((ker_up ker x y).trans (hk x y)) (wide_plain x y)
  rw [e]
  split_ifs with hf c h
  · obtain ⟨fx, fy, -⟩ := far_spec hf
    have := hw x y
    unfold wideF at this
    rw [ite_eq_left hf] at this
    have s := (AnyMode.sel_words fx fy).1
    rw [ite_eq_left c] at s
    rw [s]; exact this
  · obtain ⟨fx, fy, -⟩ := far_spec hf
    have := hw x y
    unfold wideF at this
    rw [ite_eq_left hf] at this
    have s := (AnyMode.sel_words fx fy).1
    rw [ite_eq_right c] at s
    rw [s]; exact this
  · obtain ⟨a, b, c⟩ := hi_words h
    exact ker_at hK a b c
  · exact hw x y

private theorem body_run (b : Exp [.f64, .f64] .f64) (name : String) {x y : Binary64} {P : Binary64 → Prop}
    (h : P (b.evalP pl (.cons y (.cons x .nil)))) : P (Fn2D.run ⟨name, b⟩ x y) := h

theorem sFn_ok {p : Binary64 → Binary64 → Binary64 → Prop} {K : Binary64 → Binary64 → Binary64}
    {ker : Exp KCtx .f64} (hk : ∀ x y, ker.evalP pl (kEnv x y) = K x y) (hK : KerOk p K)
    (hw : ∀ x y, p x y (wideF x y)) (name : String) (x y : Binary64) : p x y ((sFn name ker).run x y) := by
  unfold sFn
  exact body_run (sIR ker) _ (P := p x y) (sIR_ok hk hK hw x y)

/-! ## The certified programs -/

theorem wide_p {p : ℤ} (hp : 0 ≤ p) (x y : Binary64) : OkP p x y (wideF x y) := (wideF_ok x y).p hp

/-! The SPMD programs. -/

def crV : CertifiedHypotCR := ⟨vFn "mathri_hypot_cr" crKer, "Mathri.Hypot.F64.WideInst.crV",
  cr_of_ok (vFn_ok crKer_eval nK_ker wideF_ok _)⟩
def p0V : CertifiedHypot := ⟨vFn "mathri_hypot_p0" p0Ker, 0, "Mathri.Hypot.F64.WideInst.p0V",
  p_of_ok le_rfl (vFn_ok p0Ker_eval qK_ker (wide_p le_rfl) _)⟩
def p1V : CertifiedHypot := ⟨vFn "mathri_hypot_p1" p1Ker, 1, "Mathri.Hypot.F64.WideInst.p1V",
  p_of_ok zero_le_one (vFn_ok p1Ker_eval nTh_ker (wide_p zero_le_one) _)⟩

/-! The scalar ones. -/

def cr : CertifiedHypotCR := ⟨sFn "mathri_hypot_cr" crKer, "Mathri.Hypot.F64.WideInst.cr",
  cr_of_ok (sFn_ok crKer_eval nK_ker wideF_ok _)⟩
def p0 : CertifiedHypot := ⟨sFn "mathri_hypot_p0" p0Ker, 0, "Mathri.Hypot.F64.WideInst.p0",
  p_of_ok le_rfl (sFn_ok p0Ker_eval qK_ker (wide_p le_rfl) _)⟩
def p1 : CertifiedHypot := ⟨sFn "mathri_hypot_p1" p1Ker, 1, "Mathri.Hypot.F64.WideInst.p1",
  p_of_ok zero_le_one (sFn_ok p1Ker_eval nTh_ker (wide_p zero_le_one) _)⟩

end Mathri.Hypot.F64.WideInst
