/-
An interval version of a binary32 function from a binary64 kernel in the caller's rounding mode, whatever it
is (docs/atanf.md, "Interval versions"): on the words `[lo, lo + len)` of `|x|`

    y = K(x)                                       within 2^-48 of f(x), relatively
    r = the low 28 bits of y
    64 ≤ r < 2^28 - 64:  y and f(x) lie in one cell of the 25-bit grid, so the ends are the binary32 below |y|,
                         the word cut after its 23rd fraction bit, and the next word (`Mathri.F32.normalEnds`)
    else, once in 2^21 inputs, and for the other x:  another program

No floating-point operation follows the kernel, and no axiom is needed.
-/
module

public import Mathri.F32.EndsNormal
public import Mathri.F32.Word
public import Mathri.F64.Mode
public import Mathri.IR.ModeIn
public import Mathri.IR.Cold
import Mathri.F32.CellIn
import Mathri.F64.Bits
import Mathri.F64.EndsZ
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan.AnyRow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf normalEnds normalEndsIR normalEndsIR_evalM)

set_option exponentiation.threshold 2000

/-! ## The program and its model -/

/-- The ends from `y`, with the sign of the word `u`, or `s` near the grid. -/
def endsF (u : BitVec 32) (y : Binary64) (s : Binary32 × Binary32) : Binary32 × Binary32 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0xfffffff#64) - 64#64).toNat < (0xfffff80#64).toNat
  then ((normalEnds u y).1, (normalEnds u y).2.1) else s

/-- The sign of the result: that of `x` for an odd function, none for a positive one. -/
def signOf (odd : Bool) (x : Binary32) : BitVec 32 := if odd then wordOf x else 0#32

/-- The model of `fn`: `K` is the kernel and `s` the other program. -/
def anyF (lo len : BitVec 32) (odd : Bool) (K : Binary32 → Binary64) (s : Binary32 → Binary32 × Binary32)
    (x : Binary32) : Binary32 × Binary32 :=
  if ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat then endsF (signOf odd x) (K x) (s x) else s x

/-- `endsF` on `[y, aw, x]`. -/
def endsBIR (odd : Bool) (S : {Γ : List Ty} → Exp Γ .f32 → Exp Γ (.tup [.f32, .f32])) :
    Exp [.f64, .u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "The binary32 on both sides of y, from its bits; within 64 units in the last place of y of the
      25-bit grid, where the error of y could matter, the slow path.") <|
  .let_ "b" (.bits64 (v# 0))
  (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0xfffffff#64)) (.word 64#64)) (.word 0xfffff80#64)) true)
    (.let_ "sign" (if odd then .bits (v# 3) else .word 0#32) (.let_ "q" (.trunc (.shr (v# 1) 29)) normalEndsIR))
    (S (v# 3)))

/-- The program: `P` is the kernel on `[aw, x]`. -/
def fn (lo len : BitVec 32) (odd : Bool) (P : Exp [.u32, .f32] .f64)
    (S : {Γ : List Ty} → Exp Γ .f32 → Exp Γ (.tup [.f32, .f32])) (name : String) : Fn1I :=
  ⟨name, .let_ "aw" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
    (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word len)) true) (.let_ "y" P (endsBIR odd S)) (S (v# 1)))⟩

/-- `S` computes `s` in the mode `m`. -/
def RestM (m : Mode) (S : {Γ : List Ty} → Exp Γ .f32 → Exp Γ (.tup [.f32, .f32]))
    (s : Binary32 → Binary32 × Binary32) : Prop :=
  ∀ {Γ : List Ty} (e : Exp Γ .f32) (ρ : Env Γ) (x : Binary32),
    e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (S e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = ((s x).1, (s x).2, ())

theorem restM_cold (m : Mode) (slow : Fn1I) (cold : String) : RestM m (slow.cold cold) (slow.runM m) := by
  intro Γ e ρ x h
  subst h; rfl

theorem fn_runM (m : Mode) {lo len : BitVec 32} {odd : Bool} {P : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64} {S : {Γ : List Ty} → Exp Γ .f32 → Exp Γ (.tup [.f32, .f32])}
    {s : Binary32 → Binary32 × Binary32} (hs : RestM m S s)
    (hP : ∀ x : Binary32, ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat →
      P.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = K x) (name : String) (x : Binary32) :
    (fn lo len odd P S name).runM m x = anyF lo len odd K s x := by
  unfold fn endsBIR Fn1I.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  unfold anyF endsF
  have hP' := hP x
  unfold wordOf at hP'
  simp only [wordOf]
  by_cases h : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - lo).toNat < len.toNat
  · rw [hP' h]
    simp only [h, ite_true]
    by_cases h2 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (K x)) &&& 0xfffffff#64) - 64#64).toNat <
        (0xfffff80#64).toNat
    · simp only [h2, ite_true]
      cases odd
      · simp only [Bool.false_eq_true, ite_false, signOf]
        rw [normalEndsIR_evalM]; rfl
      · simp only [ite_true, signOf]
        rw [normalEndsIR_evalM]; rfl
    · simp only [h2, ite_false]
      refine congrArg (fun t => (t.1, t.2.1)) (hs (v# 3) _ x ?_); rfl
  · simp only [h, ite_false]
    refine congrArg (fun t => (t.1, t.2.1)) (hs (v# 1) _ x ?_); rfl

/-! ## The cell of `y` -/

/-- A point of the 25-bit grid as a binary64 word. -/
private theorem g25_word {n : ℕ} (h : 2 ^ 24 ≤ n) :
    F32.g25 n = ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) := by
  unfold F32.g25; rw [ite_eq_right (by omega)]

/-- **The cell of the 25-bit grid from the bits of `y`**: a real within `2^-48` of `y` relatively is in it too. -/
theorem cell_of_bits {y : Binary64} (fy : Fin64 y) {F : ℝ} (h0 : 1 / 2 ^ 124 ≤ |F|)
    (hy : |val y - F| ≤ 1 / 2 ^ 48 * |F|)
    (h1 : 64 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 28) (h2 : ExecFloat.Binary.toNatBits y % 2 ^ 28 < 2 ^ 28 - 64) :
    ∃ n : ℕ, F32.g25 n < |val y| ∧ |val y| < F32.g25 (n + 1) ∧ F32.g25 n < |F| ∧ |F| < F32.g25 (n + 1) := by
  have vb := F64.abs_val_word fy
  have t1 := abs_sub_abs_le_abs_sub (val y) F
  have t2 := abs_sub_abs_le_abs_sub F (val y)
  rw [abs_sub_comm F] at t2
  have hY : 1 / 2 ^ 125 ≤ |val y| := by linarith only [t2, hy, h0]
  obtain ⟨b, hb⟩ : ∃ b, ExecFloat.Binary.toNatBits y % 2 ^ 63 = b := ⟨_, rfl⟩
  have hb28 : ExecFloat.Binary.toNatBits y % 2 ^ 28 = b % 2 ^ 28 := by rw [← hb]; omega
  rw [hb28] at h1 h2
  rw [hb] at vb
  -- a normal binary32 size
  have hE : 898 * 2 ^ 52 ≤ b := by
    by_contra hc
    have := F64.wordVal_lt (a := b) (c := 898 * 2 ^ 52) (by omega)
    rw [← vb, show F64.wordVal (898 * 2 ^ 52) = 1 / 2 ^ 125 by norm_num [F64.wordVal, F64.wordAbs]] at this
    linarith only [this, hY]
  obtain ⟨n, hn⟩ : ∃ n, n = b / 2 ^ 28 - 896 * 2 ^ 24 := ⟨_, rfl⟩
  have n24 : 2 ^ 24 ≤ n := by omega
  have e1 : b / 2 ^ 52 = n / 2 ^ 24 + 896 := by omega
  have e2 : b % 2 ^ 52 = (n % 2 ^ 24) * 2 ^ 28 + b % 2 ^ 28 := by omega
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 179) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  have eG : (2 : ℝ) ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) = 2 ^ 28 * G := by
    rw [hG, ← zpow_natCast (2 : ℝ) 28, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have v1 : |val y| = ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * (2 ^ 28 * G) + ((b % 2 ^ 28 : ℕ) : ℝ) * G := by
    rw [vb, F64.wordVal, ite_eq_right (by omega), F64.wordAbs, e1, e2,
      show (((n / 2 ^ 24 + 896 : ℕ) : ℤ) - 1075) = ((n / 2 ^ 24 : ℕ) : ℤ) - 179 by push_cast; ring, ← hG]
    push_cast; ring
  have g1 : F32.g25 n = ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * (2 ^ 28 * G) := by rw [g25_word n24, eG]
  have g2 : F32.g25 (n + 1) = ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * (2 ^ 28 * G) + 2 ^ 28 * G := by
    rw [g25_word (by omega)]
    by_cases hc : n % 2 ^ 24 = 2 ^ 24 - 1
    · rw [show (n + 1) / 2 ^ 24 = n / 2 ^ 24 + 1 by omega, show (n + 1) % 2 ^ 24 = 0 by omega, hc,
        show (((n / 2 ^ 24 + 1 : ℕ) : ℤ) - 151) = (((n / 2 ^ 24 : ℕ) : ℤ) - 151) + 1 by push_cast; ring,
        zpow_add₀ (by norm_num), eG]
      push_cast; norm_num; ring
    · rw [show (n + 1) / 2 ^ 24 = n / 2 ^ 24 by omega, show (n + 1) % 2 ^ 24 = n % 2 ^ 24 + 1 by omega, eG]
      push_cast; ring
  have r1 : (64 : ℝ) * G ≤ ((b % 2 ^ 28 : ℕ) : ℝ) * G :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hG0.le
  have r2 : ((b % 2 ^ 28 : ℕ) : ℝ) * G ≤ (2 ^ 28 - 64) * G := by
    refine mul_le_mul_of_nonneg_right ?_ hG0.le
    have h3 : b % 2 ^ 28 + 64 ≤ 2 ^ 28 := by omega
    have h4 := (Nat.cast_le (α := ℝ)).2 h3
    push_cast at h4 ⊢; linarith only [h4]
  have r3 : ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * (2 ^ 28 * G) ≤ 2 ^ 25 * (2 ^ 28 * G) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 : 2 ^ 24 + n % 2 ^ 24 ≤ 2 ^ 25 := by omega
    exact_mod_cast h3
  rw [v1] at t1 t2
  refine ⟨n, ?_⟩
  rw [g1, g2, v1]
  generalize ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * (2 ^ 28 * G) = A at *
  generalize ((b % 2 ^ 28 : ℕ) : ℝ) * G = B at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [t1, t2, hy, r1, r2, r3, hG0]

/-- **The ends enclose `F`**, which has the sign of the word `u`, when `s` does. -/
theorem endsF_encl {u : BitVec 32} {y : Binary64} (fy : Fin64 y) {F : ℝ} (hs : 2 ^ 31 ≤ u.toNat ↔ F < 0)
    (h0 : 1 / 2 ^ 124 ≤ |F|) (h4 : |F| ≤ 4) (hy : |val y - F| ≤ 1 / 2 ^ 48 * |F|)
    {s : Binary32 × Binary32} (hS : F32.EnclX s.1 s.2 F) : F32.EnclX (endsF u y s).1 (endsF u y s).2 F := by
  unfold endsF
  split_ifs with h
  · have hb := toNatBits_lt64 y
    have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0xfffffff#64).toNat =
        ExecFloat.Binary.toNatBits y % 2 ^ 28 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact Nat.and_two_pow_sub_one_eq_mod _ 28
    rw [BitVec.toNat_sub, e, show (64#64).toNat = 64 from rfl, show (0xfffff80#64).toNat = 0xfffff80 from rfl] at h
    obtain ⟨n, c1, c2, c3, c4⟩ := cell_of_bits fy h0 hy (by omega) (by omega)
    refine F32.NormalEnds.enclose hs fy ?_ ?_ c1 c2 c3 c4
    · have t1 := abs_sub_abs_le_abs_sub (val y) F
      have : (8 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [t1, hy, h4, this]
    · refine le_trans ?_ h0
      rw [show (1 : ℝ) / 2 ^ 124 = 2 ^ (-124 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact hS

end Mathri.Atan.AnyRow
