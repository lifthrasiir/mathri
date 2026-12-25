/-
The words of `|x|` and `|y|` sorted by selects (`sortIR`), without a comparison of floats, which would
raise invalid on a NaN: `h` the larger word, `l` the smaller. Their values keep the norm
(`norm_sorted`), and the program sees them in the context `[l, h, c, wy, wx, y, x]`.

`clampW K l h` raises `l` to `h - K` when it is lower: `K = k·2^23` puts `2^-k·h` for a small argument
no larger than that, so that its square neither underflows nor needs a branch (`clampW_spec`).
-/
module

public import Mathri.Hypot.F32.Fn
public import Mathri.F32.Interval
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The larger word. -/
def hiW (a b : BitVec 32) : BitVec 32 := if a.toNat < b.toNat then b else a

/-- The smaller word. -/
def loW (a b : BitVec 32) : BitVec 32 := if a.toNat < b.toNat then a else b

/-- `l`, or `h - K` when that is larger. -/
def clampW (K l h : BitVec 32) : BitVec 32 := if (l + K).toNat < h.toNat then h - K else l

/-- The context of a program on the sorted words: `[l, h, c, wy, wx, y, x]`. -/
abbrev SCtx : List Ty := [.u32, .u32, .bool, .u32, .u32, .f32, .f32]

/-- The words sorted, before `body`. -/
def sortIR {τ : Ty} (body : Exp SCtx τ) : Exp [.f32, .f32] τ :=
  .let_ "wx" (.note (.rem "h >= l: the words of |x| and |y|.") (.and (.bits (v# 1)) (.word 0x7fffffff#32)))
  (.let_ "wy" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ "c" (.ult (v# 1) (v# 0))
  (.let_ "h" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "l" (.ite (v# 1) (v# 3) (v# 2)) body))))

/-- The environment of `body`. -/
def sEnv (x y : Binary32) : Env SCtx :=
  .cons (loW (wAbs x) (wAbs y)) (.cons (hiW (wAbs x) (wAbs y))
    (.cons (decide ((wAbs x).toNat < (wAbs y).toNat)) (.cons (wAbs y) (.cons (wAbs x)
      (.cons y (.cons x .nil))))))

theorem sortIR_eval {τ : Ty} (body : Exp SCtx τ) (x y : Binary32) :
    (sortIR body).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (sEnv x y) := by
  unfold sortIR sEnv hiW loW wAbs
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

/-- `clampW` of the words in scope. -/
def clampIR {Γ : List Ty} (K : BitVec 32) (l h : Exp Γ .u32) : Exp Γ .u32 :=
  .ite (.ult (.iadd l (.word K)) h) (.isub h (.word K)) l

/-! ## Values -/

theorem wAbs_toNat (x : Binary32) : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have := bits32_lt x
  unfold wAbs
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this,
    show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem fin_iff_wAbs (x : Binary32) : Fin32 x ↔ (wAbs x).toNat < 0x7f800000 := by
  have := bits32_lt x
  rw [wAbs_toNat, Fin32, fin_iff_word]
  omega

theorem abs_val_wAbs {x : Binary32} (hx : Fin32 x) : |val x| = wordVal (wAbs x).toNat := by
  rw [← val_abs hx, val_eq_wordVal (abs_fin hx) (by rw [toNatBits_abs32]; omega), toNatBits_abs32,
    wAbs_toNat]

/-- The value of a finite nonnegative word. -/
theorem val_word32 {w : BitVec 32} (h : w.toNat < 0x7f800000) :
    Fin32 (ExecFloat.Binary.ofNatBits w.toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits w.toNat : Binary32) = wordVal w.toNat := by
  have f := fin_of_word h
  have e := bits_lt32 w.toNat w.isLt
  refine ⟨f, ?_⟩
  rw [val_eq_wordVal f (by rw [e]; omega), e]

theorem lo_le_hi (a b : BitVec 32) : (loW a b).toNat ≤ (hiW a b).toNat := by
  unfold loW hiW; split_ifs <;> omega

/-- The larger word is finite exactly when both are. -/
theorem fin_iff_hi (x y : Binary32) :
    (hiW (wAbs x) (wAbs y)).toNat < 0x7f800000 ↔ Fin32 x ∧ Fin32 y := by
  rw [fin_iff_wAbs, fin_iff_wAbs]
  unfold hiW; split_ifs <;> omega

theorem wordVal_nonneg (n : ℕ) : 0 ≤ wordVal n := by
  have h0 : wordVal 0 = 0 := by unfold wordVal; norm_num
  rw [← h0]; exact wordVal_le (Nat.zero_le n)

/-- **Sorting keeps the norm.** -/
theorem norm_sorted {x y : Binary32} (hx : Fin32 x) (hy : Fin32 y) :
    norm (val x) (val y) =
      norm (wordVal (hiW (wAbs x) (wAbs y)).toNat) (wordVal (loW (wAbs x) (wAbs y)).toNat) := by
  unfold norm hiW loW
  rw [← sq_abs (val x), ← sq_abs (val y), abs_val_wAbs hx, abs_val_wAbs hy]
  split_ifs
  · rw [add_comm]
  · rfl

/-- The value of a word moved by `k` exponents. -/
theorem wordAbs32_shift {a b : ℕ} {k : ℤ} (h1 : a % 2 ^ 23 = b % 2 ^ 23)
    (h2 : ((b / 2 ^ 23 : ℕ) : ℤ) = ((a / 2 ^ 23 : ℕ) : ℤ) + k) :
    wordAbs32 b = wordAbs32 a * 2 ^ k := by
  unfold wordAbs32
  rw [h1, h2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

theorem wordVal_normal {n : ℕ} (h : 2 ^ 23 ≤ n) : wordVal n = wordAbs32 n := by
  unfold wordVal; rw [ite_eq_right (by omega)]

/-- **The clamp**: either `l` stays, and is at least `2^-k` of `h` up to a binade, or it was below the
`h·2^-k` that replaces it. -/
theorem clampW_spec {l h : BitVec 32} {K : BitVec 32} {k : ℕ} (hK : K.toNat = k * 2 ^ 23)
    (hk : k < 100) (hlh : l.toNat ≤ h.toNat) (hh : h.toNat < 2 ^ 31) :
    (clampW K l h = l ∧ (h.toNat : ℤ) ≤ l.toNat + k * 2 ^ 23) ∨
      ((clampW K l h).toNat = h.toNat - k * 2 ^ 23 ∧ k * 2 ^ 23 < h.toNat ∧
        l.toNat < (clampW K l h).toNat) := by
  have e : (l + K).toNat = l.toNat + k * 2 ^ 23 := by rw [BitVec.toNat_add, hK]; omega
  unfold clampW
  rw [e]
  split_ifs with hc
  · right
    have e2 : (h - K).toNat = h.toNat - k * 2 ^ 23 := by rw [BitVec.toNat_sub, hK]; omega
    rw [e2]
    exact ⟨rfl, by omega, by omega⟩
  · exact .inl ⟨rfl, by omega⟩

end Mathri.Hypot.F32
