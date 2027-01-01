/-
`tanh` of the directed modes on every input (`Mathri.Sinh.tanhFull`), from any program that is faithful
between the trivial results.
-/
module

public import Mathri.Sinh.F64.AnyMode.Full
import Mathri.Sinh.F64.AnyMode.NoFma.Inst
import Mathri.Sinh.F64.AnyMode.NoFma.SinhSpec
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Sinh.F64.TanhSpec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Real.Tanh
import Mathri.Sinh.F64.IN.Tiny

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## `tanh` -/

/-- A program within `2^p` ulp of `tanh` in the directed modes from `2^-27` up to where `tanh` rounds to `1`. -/
def TanhNear (g : Fn1D) (p : ℤ) : Prop :=
  ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x → wTanhTinyQ ≤ aw x →
    aw x < 0x40330fc1931f09ca →
    Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.tanh (val x)| ≤ 2 ^ p * ulp (Real.tanh (val x))

/-- `±1` for `±∞`, `x` for NaN. -/
def tanhFar : Fn1D :=
  ⟨"tanh_any_far", .ite (.ult (.word 0x7ff0000000000000#64) axE) (v# 0)
    (.ofBits64 (.or sgE (.word 0x3ff0000000000000#64)))⟩

/-- `tanh` in the directed modes. -/
def tanhFull (near : Fn1D) (name : String) : Fn1D :=
  fullFn wTanhTinyQ 0x40330fc1931f09ca 0x40330fc1931f09ca tanhValD near tanhFar "tanh_any_far" name

private theorem tiny_ulp {x : ℝ} (h : |x| < 1 / 2 ^ 27) : |x - Real.tanh x| ≤ ulp (Real.tanh x) := by
  have ht := tanh_tiny (h.le.trans (by norm_num))
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 54 := by
    calc |x| ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h.le 2
      _ = 1 / 2 ^ 54 := by norm_num
  have h3 : |x| ^ 3 ≤ |x| * (1 / 2 ^ 54) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg x)
  have tri := abs_sub_abs_le_abs_sub x (Real.tanh x)
  have ht' : |x - Real.tanh x| ≤ |x| ^ 3 / 2 := by rw [abs_sub_comm]; exact ht
  have hu := ulp_ge (Real.tanh x)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  linarith only [ht', h3, tri, abs_nonneg x, hu]

private theorem one_ulp' {a : ℝ} (h : 19 ≤ a) : |1 - Real.tanh a| ≤ ulp (Real.tanh a) := by
  obtain ⟨h1, h2⟩ := tanh_big h
  have hu := ulp_ge_pow (v := Real.tanh a) (E := -1)
    (by rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hu
  rw [abs_le]; constructor <;> linarith only [h1, h2, hu]

private theorem w_one : (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 : BitVec 64).toNat : Binary64) = one64 := by
  decide +kernel
private theorem w_none : (ExecFloat.Binary.ofNatBits
    (0x8000000000000000#64 ||| 0x3ff0000000000000#64 : BitVec 64).toNat : Binary64) = -one64 := by
  decide +kernel
private theorem neg_one : -one64 = none64 := by decide +kernel

private theorem far_inf (m : Mode) : tanhFar.runM m inf64 = one64 ∧ tanhFar.runM m ninf64 = none64 := by
  cases m <;> decide +kernel

/-- **`tanh` in the directed modes on every input**: within `2^p` ulp, with its ends. -/
theorem tanhFull_spec {near : Fn1D} {p : ℤ} (hp : 0 ≤ p) (name : String) (hn : TanhNear near p) (m : Mode)
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) : TanhSpec64 ((tanhFull near name).runM m) p := by
  have mono : ∀ {a v : ℝ}, a ≤ ulp v → a ≤ 2 ^ p * ulp v := fun {a v} h => by
    have hu : 0 ≤ ulp v := le_trans (by positivity) (ulp_ge v)
    exact h.trans (le_mul_of_one_le_left hu (one_le_zpow₀ (by norm_num) hp))
  have hS : wTanhTinyQ < 2 ^ 63 := by decide
  -- what each case returns
  have key : ∀ x : Binary64,
      (wTanhTinyQ ≤ aw x ∧ aw x < 0x40330fc1931f09ca ∧
          (tanhFull near name).runM m x = near.runM m x) ∨
        (Fin64 x ∧ aw x < wTanhTinyQ ∧ (tanhFull near name).runM m x = x) ∨
        (Fin64 x ∧ 0x40330fc1931f09ca ≤ aw x ∧ (tanhFull near name).runM m x =
          if ExecFloat.Binary.toNatBits x < 2 ^ 63 then one64 else -one64) ∨
        (0x7ff0000000000000 ≤ aw x ∧ (tanhFull near name).runM m x = tanhFar.runM m x) := by
    intro x
    have h := fullFn_cases (val := tanhValD) (near := near) (far := tanhFar) (farName := "tanh_any_far")
      (name := name) (S := wTanhTinyQ) (H := 0x40330fc1931f09ca) (B := 0x40330fc1931f09ca) (by decide)
      (by decide) (by decide) (by decide) (by decide) m x
    change _ ∨ _ ∨ _ ∧ (tanhFull near name).runM m x = _ at h
    rcases h with h | ⟨hx, h, e⟩ | ⟨h, e⟩
    · exact .inl h
    · change (tanhFull near name).runM m x =
        (oddVal wTanhTinyQ 0x3ff0000000000000#64).evalM m _ (.cons x .nil) at e
      by_cases ht : aw x < wTanhTinyQ
      · exact .inr (.inl ⟨hx, ht, e.trans (oddVal_small hS ht)⟩)
      · refine .inr (.inr (.inl ⟨hx, h.resolve_left ht, e.trans ?_⟩))
        rw [oddVal_big hS ht, w_one, w_none]
    · exact .inr (.inr (.inr ⟨by omega, e⟩))
  have nofin : ∀ x : Binary64, 0x7ff0000000000000 ≤ aw x → ¬ Fin64 x := fun x h hx => by
    have := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold aw at h
    omega
  have sp : ∀ x : Binary64, ¬ Fin64 x → (tanhFull near name).runM m x = tanhFar.runM m x := by
    intro x hx
    rcases key x with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, e⟩
    · exact absurd (fin_of_aw (h.trans (by decide))) hx
    · exact absurd h hx
    · exact absurd h hx
    · exact e
  obtain ⟨f1, v1⟩ : Fin64 one64 ∧ val one64 = 1 := th_one64
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with ⟨a, b, e⟩ | ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨h, -⟩
    · rw [e]; exact hn m hm x hx a b
    · rw [e]
      have := (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 h
      rw [th_wa_tiny] at this
      exact ⟨hx, mono (tiny_ulp this)⟩
    · rw [e]
      have h19 : 19 ≤ |val x| := by
        obtain ⟨-, he, hg⟩ := word_cmp hx (c := 0x40330fc1931f09ca) (by norm_num)
        rw [th_wa_one] at he hg
        have c : (19 : ℝ) ≤ 2682674314446053 / 2 ^ 47 := by norm_num
        rcases h.eq_or_lt with h | h
        · rw [he h.symm]; exact c
        · exact c.trans (hg h).le
      obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
      split_ifs with hs
      · rw [abs_of_nonneg (s0 hs)] at h19
        refine ⟨f1, ?_⟩
        rw [v1]; exact mono (one_ulp' h19)
      · rw [abs_of_nonpos (s1 (not_lt.1 hs))] at h19
        refine ⟨neg_fin f1, ?_⟩
        have k := one_ulp' h19
        rw [Real.tanh_neg, ulp_neg] at k
        rw [val_neg f1, v1]
        refine mono (le_of_eq_of_le ?_ k)
        rw [← abs_neg]; congr 1; ring
    · exact absurd hx (nofin x h)
  · rw [sp inf64 (by decide)]; exact (far_inf m).1
  · rw [sp ninf64 (by decide)]; exact (far_inf m).2
  · rw [sp x (nan_not_fin hx)]
    have h := sp64_nan_word hx
    have e : tanhFar.runM m x = x := by
      refine ite_eq_left (decide_eq_true ?_)
      change (0x7ff0000000000000#64).toNat < BitVec.toNat (axE.evalM m _ (.cons x .nil))
      rw [axE_toNat, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
      omega
    rw [e]; exact hx
  · have hw : aw x = 0 := by
      by_contra h; exact (val_word_sign x hx).2.2.1 h h0
    rcases key x with ⟨a, -⟩ | ⟨-, -, e⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · rw [hw] at a; exact absurd a (by decide)
    · exact e
    · rw [hw] at h; exact absurd h (by decide)
    · rw [hw] at h; exact absurd h (by decide)

end Mathri.Sinh
