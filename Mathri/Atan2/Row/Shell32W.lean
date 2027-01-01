/-
The shell `Mathri.Atan2.Row.rowIR32` without a bound on the quotient, for the kernels in binary64:
`2^-99 ≤ max(|x|, |y|)`, both finite and nonzero. Below the rows the centre is `0`, whose row is
exact however small the quotient is (`Mathri.Atan2.Row.rowArg0`); the smaller operand may be
subnormal. SPMD code then leaves the fast path for almost no lane (`rowIR32W_cases`).

With `cl` the shell takes the quotients below about `2^-25` next to a constant (`x` small against `y`,
or `y` small against `x < 0`) as `2^-25` (`Moved`): the interval `atan2pif`, whose constants there are
binary32 values, needs a result off them (`Mathri.Atanpi.F32.IN.near_enclX`).
-/
module

public import Mathri.Atan2.Row.Shell32
import Mathri.Atan2.F32.Spec
import Mathri.F32.InM1
import Mathri.Atan2.F32.Kernel

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (ofW wordOf wordAbs32)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

/-- Whether the words leave the range: the sign bit is set. -/
def outWw (lo hi : BitVec 32) : BitVec 32 :=
  ((lo - 1#32) ||| (0x7f7fffff#32 - hi)) ||| (hi - 0x0e000000#32)

private theorem outWw_spec {lo hi : BitVec 32} (h1 : hi.toNat < 2 ^ 31)
    (h : (outWw lo hi).toNat < (0x80000000#32).toNat) :
    1 ≤ lo.toNat ∧ hi.toNat ≤ 0x7f7fffff ∧ 0x0e000000 ≤ hi.toNat := by
  unfold outWw at h
  have key : ∀ a b : BitVec 32, (a ||| b).toNat < (0x80000000#32).toNat →
      a.toNat < 2 ^ 31 ∧ b.toNat < 2 ^ 31 := fun a b h => by
    rw [BitVec.toNat_or] at h
    exact ⟨lt_of_le_of_lt Nat.left_le_or h, lt_of_le_of_lt Nat.right_le_or h⟩
  obtain ⟨h2, h3⟩ := key _ _ h
  obtain ⟨h4, h5⟩ := key _ _ h2
  clear h h2 key
  refine ⟨?_, ?_, ?_⟩
  · clear h3 h5; bv_omega
  · clear h3 h4; bv_omega
  · clear h4 h5; bv_omega

/-- The smaller word, clamped with `cl`. -/
def loWw (cl inv : Bool) (ax ay ux : BitVec 32) : BitVec 32 :=
  if cl then
    (if inv then (if (ax - 1#32).toNat < (ay - 0x0c800001#32).toNat then ay - 0x0c800000#32 else ax)
    else (if ux.toNat < (0x80000000#32).toNat then ay
      else (if (ay - 1#32).toNat < (ax - 0x0c800001#32).toNat then ax - 0x0c800000#32 else ay)))
  else (if inv then ax else ay)

/-! ## The program -/

/-- `loWw` on `[inv, ax, ay, ux, …]`. -/
def loIRw (cl : Bool) {Γ : List Ty} : Exp (.bool :: .u32 :: .u32 :: .u32 :: Γ) .u32 :=
  if cl then
    -- [lo0, inv, …], [lo1, lo0, inv, …]: the word for each order, then a select
    .let_ "lo_y" (.ite (.ult (.isub (v# 1) (.word 1#32)) (.isub (v# 2) (.word 0x0c800001#32)))
        (.isub (v# 2) (.word 0x0c800000#32)) (v# 1))
      (.let_ "lo_n" (.ite (.ult (.isub (v# 3) (.word 1#32)) (.isub (v# 2) (.word 0x0c800001#32)))
          (.isub (v# 2) (.word 0x0c800000#32)) (v# 3))
        (.let_ "lo_x" (.ite (.ult (v# 5) (.word 0x80000000#32)) (v# 4) (v# 0))
          (.ite (v# 3) (v# 2) (v# 0))))
  else .ite (v# 0) (v# 1) (v# 2)

private theorem loIRw_eval (m : Mode) (cl inv : Bool) {Γ : List Ty} (ax ay ux : BitVec 32) (ρ : Env Γ) :
    (loIRw cl).evalM m consts (.cons inv (.cons ax (.cons ay (.cons ux ρ)))) =
      loWw cl inv ax ay ux := by
  cases cl
  · rfl
  · unfold loIRw loWw
    simp only [ite_true, Exp.evalM, Env.get, decide_eq_true_eq]

/-- The range test and the rows, on `[hi, lo, inv, …]`. -/
def rowBody32W (K : Tab) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) :
    Exp [.u32, .u32, .bool, .u32, .u32, .u32, .u32, .f32, .f32] τ :=
  .ite (.expect (.ult (.or (.or (.isub (v# 1) (.word 1#32)) (.isub (.word 0x7f7fffff#32) (v# 0)))
        (.isub (v# 0) (.word 0x0e000000#32))) (.word 0x80000000#32)) true)
    -- [i, hi, lo, inv, ax, ay, ux, uy, x, y], [j, i, hi, lo, …]
    (.let_ "i" (.note (.rem "i, j: twice the row of the two tables (two words a row).") <|
        .shl (.shr (.ite (.ult (.iadd (v# 1) (.word 0x0c800000#32)) (v# 0)) (.word 0#32)
        (.isub (.iadd (v# 1) (.word 0x0c800000#32)) (v# 0))) 19) 1)
    (.let_ "j" (.shl (.or (.shl (.shr (v# 7) 31) 2) (.or (.shl (.shr (v# 6) 31) 1)
        (.ite (v# 3) (.word 1#32) (.word 0#32)))) 1)
    (fetch32 K tail)))
    (slow (v# 8) (v# 7))

/-- The program on `[x, y]`. -/
def rowIR32W (K : Tab) (cl : Bool) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) : Exp [.f32, .f32] τ :=
  .let_ "uy" (.note (.rem "The words of y and x and of |y| and |x|; lo, hi: the smaller and the larger.")
      (.bits (v# 1)))
  (.let_ "ux" (.bits (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "inv" (.ult (v# 0) (v# 1))
  (.let_ "lo" (loIRw cl)
  (.let_ "hi" (.ite (v# 1) (v# 3) (v# 2)) (rowBody32W K tail slow)))))))

private theorem rowBody32W_eval (m : Mode) (K : Tab) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) {f : Binary32 → Binary32 → τ.denote}
    (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f32) (ρ : Env Γ),
      (slow a b).evalM m consts ρ = f (a.evalM m consts ρ) (b.evalM m consts ρ)) (y x : Binary32) (hi lo ax ay ux uy : BitVec 32)
    (inv : Bool) :
    (rowBody32W K tail slow).evalM m consts (.cons hi (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux
        (.cons uy (.cons x (.cons y .nil))))))))) =
      if (outWw lo hi).toNat < (0x80000000#32).toNat then
        (fetch32 K tail).evalM m consts (.cons (octW uy ux inv <<< 1)
          (.cons (rowWw lo hi <<< 1) (.cons hi (.cons lo (.cons inv
            (.cons ax (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil)))))))))))
      else f y x := by
  simp only [rowBody32W, Exp.evalM, Env.get, hs, decide_eq_true_eq]
  rfl

/-! ## The arguments -/

/-- A nonzero finite operand, normal or not, and its word. -/
private theorem word_factsW {x : Binary32} (h0 : 1 ≤ (wordOf x &&& 0x7fffffff#32).toNat)
    (h1 : (wordOf x &&& 0x7fffffff#32).toNat < 0x7f800000) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ Fin64 (ofW (wordOf x &&& 0x7fffffff#32)) ∧
      val (ofW (wordOf x &&& 0x7fffffff#32)) = |F32.val x| ∧
      (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| ∧
      ((wordOf x &&& 0x7fffffff#32).toNat < 0x00800000 → |F32.val x| < 2 ^ (-126 : ℤ)) ∧
      (0x00800000 ≤ (wordOf x &&& 0x7fffffff#32).toNat →
        |F32.val x| = wordAbs32 (wordOf x &&& 0x7fffffff#32).toNat) := by
  rw [ax_nat] at h0 h1 ⊢
  have fx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨f, v, -⟩ := Mathri.Atan.abs_spec fx
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x fx
  have h0' := hnz (by omega)
  exact ⟨fx, h0', f, v, F32.abs_ge_m149 fx h0', fun h => Mathri.Atan.abs_lt_of_exp0 (by omega),
    fun h => F32.abs_val_word fx (by omega)⟩

/-- The arguments of the kernel, from the words. -/
private theorem rowArg32W {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) {y x : Binary32} {lo hi : BitVec 32} {inv : Bool}
    (fy : F32.Fin32 y) (fx : F32.Fin32 x) (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0)
    (fa : Fin64 (ofW lo)) (fb : Fin64 (ofW hi))
    (va : val (ofW lo) = if inv then |F32.val x| else |F32.val y|)
    (vb : val (ofW hi) = if inv then |F32.val y| else |F32.val x|)
    (la : (2 : ℝ) ^ (-149 : ℤ) ≤ val (ofW lo))
    (ls : lo.toNat < 0x00800000 → val (ofW lo) < 2 ^ (-126 : ℤ))
    (wa : 0x00800000 ≤ lo.toNat → val (ofW lo) = wordAbs32 lo.toNat)
    (wb : val (ofW hi) = wordAbs32 hi.toNat)
    (h1 : lo.toNat ≤ hi.toNat) (h2 : 0x0e000000 ≤ hi.toNat) (h3 : hi.toNat < 0x7f800000) :
    (rowWw lo hi).toNat < 401 ∧
    ∃ H A₀ C₀ : ℝ, RowArg κ (κ * atan2R (F32.val y) (F32.val x)) H A₀ C₀ (ofW lo) (ofW hi)
      (at2 K.T (rowWw lo hi) 0) (at2 K.T (rowWw lo hi) 1)
      (at2 K.O (octW (wordOf y) (wordOf x) inv) 0) (at2 K.O (octW (wordOf y) (wordOf x) inv) 1) := by
  obtain ⟨u1, u2⟩ := F32.wordAbs32_bounds hi.toNat
  rw [← wb] at u1 u2
  have hb0 : (2 : ℝ) ^ (-99 : ℤ) ≤ val (ofW hi) :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) u1
  have hb1 : val (ofW hi) ≤ 2 ^ (128 : ℤ) :=
    u2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hbp : 0 < val (ofW hi) := (F32.two_zpow_pos _).trans_le hb0
  have hap : 0 < val (ofW lo) := (F32.two_zpow_pos _).trans_le la
  have hb0' : 1 / 2 ^ 600 ≤ val (ofW hi) := le_trans (by
    rw [two_neg600]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hb0
  have hb1' : val (ofW hi) ≤ 2 ^ 600 := hb1.trans (by
    rw [two_600]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hxp : decide ((wordOf x).toNat < 2 ^ 31) = true ↔ 0 < F32.val x := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x fx
    rw [decide_eq_true_iff, ux_nat]
    constructor
    · intro h; exact lt_of_le_of_ne (hs0 h) (Ne.symm hx0)
    · intro h; by_contra hc; have := hs1 (by omega); linarith only [this, h]
  have eF : (if (wordOf y).toNat < 2 ^ 31 then (1 : ℝ) else -1) *
      (κ * a2fG (decide ((wordOf x).toNat < 2 ^ 31)) inv (val (ofW lo) / val (ofW hi))) =
      κ * atan2R (F32.val y) (F32.val x) := by
    rw [atan2R_sgn fy hy0 hx0, ← a2fG_eq hx0 hy0 _ inv hxp, ← va, ← vb, ux_nat]; ring
  rw [← eF]
  by_cases hc : hi.toNat ≤ lo.toNat + 0x0c800000
  · have hln : 0x00800000 ≤ lo.toNat := by omega
    have hi' : (rowWw lo hi).toNat = (lo.toNat + 0x0c800000 - hi.toNat) / 2 ^ 19 := by
      unfold rowWw
      rw [ite_eq_right (show ¬ (lo + 0x0c800000#32).toNat < hi.toNat by bv_omega)]
      bv_omega
    have hilt := row_lt h1
    obtain ⟨r1, r2⟩ := quot_range h1 hc
    rw [← wa hln, ← wb, ← hi'] at r1 r2
    rw [← hi'] at hilt
    have hab : val (ofW lo) ≤ val (ofW hi) := by
      rw [wa hln, wb]
      rcases h1.eq_or_lt with h | h
      · rw [h]
      · exact (F32.wordAbs32_lt h).le
    refine ⟨hilt, ?_⟩
    obtain ⟨H, A₀, C₀, R, -⟩ := rowArg hK (uy := wordOf y) (ux := wordOf x) (inv := inv) hilt fa fb hap
      hab hb0' hb1' r1 r2
    exact ⟨H, A₀, C₀, R⟩
  · have hi' : rowWw lo hi = 0#32 := by
      unfold rowWw
      rw [ite_eq_left (show (lo + 0x0c800000#32).toNat < hi.toNat by bv_omega)]
      rfl
    have r2 : val (ofW lo) ≤ 1 / 32 * val (ofW hi) := by
      rw [show (1 : ℝ) / 32 = 2 ^ (-5 : ℤ) by norm_num]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left u1 (F32.two_zpow_pos _).le)
      rw [← zpow_add₀ (by norm_num)]
      rcases Nat.lt_or_ge lo.toNat 0x00800000 with hl | hl
      · exact (ls hl).le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      · rw [wa hl]
        exact (F32.wordAbs32_bounds lo.toNat).2.le.trans
          (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have r1 : 1 / 2 ^ 290 ≤ val (ofW lo) / val (ofW hi) := by
      rw [le_div_iff₀ hbp, show (1 : ℝ) / 2 ^ 290 = 2 ^ (-290 : ℤ) by
        rw [show (-290 : ℤ) = -((290 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]]
      refine le_trans (mul_le_mul_of_nonneg_left hb1 (F32.two_zpow_pos _).le) (le_trans ?_ la)
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [hi']
    exact ⟨by decide, rowArg0 hK hz fa fb hap (by linarith only [r2, hbp]) hb0' hb1' r1
      ((div_le_iff₀ hbp).2 r2)⟩

/-- The operands of the kernel: the program's, or, with `cl` next to a constant, one moved to a
quotient of `2^-25`. -/
def Moved (cl : Bool) (y x y' x' : ℝ) : Prop :=
  (y' = y ∧ x' = x) ∨ (cl = true ∧
    ((y' = y ∧ x' ≠ 0 ∧ (0 < x' ↔ 0 < x) ∧ |x| < 1 / 2 ^ 24 * |y| ∧ |x'| < 1 / 2 ^ 24 * |y|) ∨
      (x' = x ∧ x < 0 ∧ y' ≠ 0 ∧ (0 < y' ↔ 0 < y) ∧ |y| < 1 / 2 ^ 24 * |x| ∧ |y'| < 1 / 2 ^ 24 * |x|)))

/-- `z` with its magnitude's word traded for `m`. -/
private theorem trade {z : Binary32} {m : BitVec 32} (fz : F32.Fin32 z) (z0 : F32.val z ≠ 0)
    (h1 : 1 ≤ m.toNat) (h2 : m.toNat < 0x7f800000) : ∃ z' : Binary32,
      wordOf z' &&& 0x7fffffff#32 = m ∧ wordOf z' >>> 31 = wordOf z >>> 31 ∧
        (0 < F32.val z' ↔ 0 < F32.val z) := by
  have hz : ExecFloat.Binary.toNatBits z < 2 ^ 32 := by rw [← ux_nat]; exact (wordOf z).isLt
  let w : ℕ := ExecFloat.Binary.toNatBits z / 2 ^ 31 * 2 ^ 31 + m.toNat
  have hw : w < 2 ^ 32 := by unfold w; omega
  have ew : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w :=
    F32.toNatBits_ofNatBits32 w hw
  have ux : ∀ a : Binary32, (wordOf a).toNat = ExecFloat.Binary.toNatBits a := ux_nat
  have f' : F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) := (F32.fin_iff_word _).2 (by
    rw [ew]; unfold w; omega)
  refine ⟨ExecFloat.Binary.ofNatBits w, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [ax_nat, ew]; unfold w; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, ux, ux, ew, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    unfold w; omega
  · obtain ⟨a1, a2, a3, -⟩ := F32.val_word_sign _ f'
    obtain ⟨b1, b2, -, -⟩ := F32.val_word_sign z fz
    rw [ew] at a1 a2 a3
    have n0 := a3 (by unfold w; omega)
    by_cases h : ExecFloat.Binary.toNatBits z < 2 ^ 31
    · exact ⟨fun _ => lt_of_le_of_ne (b1 h) (Ne.symm z0),
        fun _ => lt_of_le_of_ne (a1 (by unfold w; omega)) (Ne.symm n0)⟩
    · exact ⟨fun k => absurd (a2 (by unfold w; omega)) (not_le.2 k), fun k => absurd (b2 (by omega)) (not_le.2 k)⟩

/-- Words `25·2^23` apart or more, the larger one normal. -/
private theorem far_ratio {a b : BitVec 32} {va vb : ℝ} (hb : vb = wordAbs32 b.toNat)
    (ls : a.toNat < 0x00800000 → va < 2 ^ (-126 : ℤ)) (wa : 0x00800000 ≤ a.toNat → va = wordAbs32 a.toNat)
    (h : a.toNat + 0x0c800000 ≤ b.toNat) : va < 1 / 2 ^ 24 * vb := by
  obtain ⟨u1, -⟩ := F32.wordAbs32_bounds b.toNat
  rw [← hb] at u1
  rw [show (1 : ℝ) / 2 ^ 24 = 2 ^ (-24 : ℤ) by rw [zpow_neg, one_div]; norm_num]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left u1 (F32.two_zpow_pos _).le)
  rw [← zpow_add₀ (by norm_num)]
  rcases Nat.lt_or_ge a.toNat 0x00800000 with hl | hl
  · exact (ls hl).trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  · rw [wa hl]
    exact (F32.wordAbs32_bounds a.toNat).2.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))

/-- The words the shell passes on are those of moved operands. -/
private theorem moved_words {y x : Binary32} {cl inv : Bool} {lo hi : BitVec 32}
    (ei : inv = decide ((wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat))
    (el : lo = loWw cl inv (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) (wordOf x))
    (eh : hi = if inv = true then wordOf y &&& 0x7fffffff#32 else wordOf x &&& 0x7fffffff#32)
    (h1 : 1 ≤ lo.toNat) (h2 : hi.toNat ≤ 0x7f7fffff) (h3 : 0x0e000000 ≤ hi.toNat) :
    F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ ∃ y' x' : Binary32,
      Moved cl (F32.val y) (F32.val x) (F32.val y') (F32.val x') ∧
      wordOf y' >>> 31 = wordOf y >>> 31 ∧ wordOf x' >>> 31 = wordOf x >>> 31 ∧
      lo = (if inv = true then wordOf x' &&& 0x7fffffff#32 else wordOf y' &&& 0x7fffffff#32) ∧
      hi = (if inv = true then wordOf y' &&& 0x7fffffff#32 else wordOf x' &&& 0x7fffffff#32) ∧
      lo.toNat ≤ hi.toNat := by
  have wx := word_factsW (x := x)
  have wy := word_factsW (x := y)
  have sx : 0x80000000 ≤ (wordOf x).toNat → F32.Fin32 x → F32.val x ≠ 0 → F32.val x < 0 := fun h fx x0 => by
    rw [ux_nat] at h
    exact lt_of_le_of_ne ((F32.val_word_sign x fx).2.1 (by omega)) x0
  generalize hax : wordOf x &&& 0x7fffffff#32 = ax at *
  generalize hay : wordOf y &&& 0x7fffffff#32 = ay at *
  have t1 : (0x80000000#32).toNat = 0x80000000 := rfl
  -- the operands are not moved
  have same : 1 ≤ ax.toNat → 1 ≤ ay.toNat → ax.toNat < 0x7f800000 → ay.toNat < 0x7f800000 →
      lo = (if inv = true then ax else ay) → _ := fun a1 a2 a3 a4 e =>
    (⟨(wy a2 a4).1, (wx a1 a3).1, (wy a2 a4).2.1, (wx a1 a3).2.1, y, x, .inl ⟨rfl, rfl⟩, rfl, rfl,
      by rw [hax, hay]; exact e, by rw [hax, hay]; exact eh, by
        rw [e, eh, ei]
        by_cases g : ax.toNat < ay.toNat
        · simp only [g, decide_true, ite_true]; exact g.le
        · simp only [g, decide_false, Bool.false_eq_true, ite_false]; exact not_lt.1 g⟩ :
      F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ ∃ y' x' : Binary32,
      Moved cl (F32.val y) (F32.val x) (F32.val y') (F32.val x') ∧
      wordOf y' >>> 31 = wordOf y >>> 31 ∧ wordOf x' >>> 31 = wordOf x >>> 31 ∧
      lo = (if inv = true then wordOf x' &&& 0x7fffffff#32 else wordOf y' &&& 0x7fffffff#32) ∧
      hi = (if inv = true then wordOf y' &&& 0x7fffffff#32 else wordOf x' &&& 0x7fffffff#32) ∧
      lo.toNat ≤ hi.toNat)
  by_cases g : ax.toNat < ay.toNat
  · have hi1 : inv = true := by rw [ei]; exact decide_eq_true g
    subst hi1
    simp only [ite_true] at eh
    subst eh
    by_cases c : cl = true ∧ (ax - 1#32).toNat < (hi - 0x0c800001#32).toNat
    · obtain ⟨c1, c2⟩ := c
      have e : lo = hi - 0x0c800000#32 := by rw [el, c1]; unfold loWw; simp only [ite_true, c2]
      have a1 : 1 ≤ ax.toNat ∧ ax.toNat + 0x0c800000 ≤ hi.toNat := by
        clear wx wy sx same el e; constructor <;> bv_omega
      have e' : lo.toNat = hi.toNat - 0x0c800000 := by clear wx wy sx same el; bv_omega
      obtain ⟨fx, x0, -, -, -, x2, x3⟩ := wx a1.1 (by omega)
      obtain ⟨fy, y0, -, -, -, -, y3⟩ := wy (by omega) (by omega)
      obtain ⟨x', k1, k2, k3⟩ := trade (m := lo) fx x0 h1 (by omega)
      have wx' := word_factsW (x := x')
      rw [k1] at wx'
      obtain ⟨-, x0', -, -, -, x2', x3'⟩ := wx' h1 (by omega)
      have y4 := y3 (by omega)
      exact ⟨fy, fx, y0, x0, y, x', .inr ⟨c1, .inl ⟨rfl, x0', k3, far_ratio y4 x2 x3 a1.2,
        far_ratio y4 x2' x3' (by omega)⟩⟩, rfl, k2, by simp only [ite_true]; exact k1.symm,
        by simp only [ite_true]; exact hay.symm, by omega⟩
    · have e : lo = ax := by
        rw [el]; unfold loWw
        cases cl
        · simp
        · simp only [ite_true, true_and] at c ⊢; rw [ite_eq_right c]
      exact same (by rw [← e]; exact h1) (by omega) (by omega) (by omega) (by simp only [ite_true]; exact e)
  · have hi1 : inv = false := by rw [ei]; exact decide_eq_false g
    subst hi1
    simp only [Bool.false_eq_true, ite_false] at eh
    subst eh
    by_cases c : cl = true ∧ ¬ (wordOf x).toNat < (0x80000000#32).toNat ∧
        (ay - 1#32).toNat < (hi - 0x0c800001#32).toNat
    · obtain ⟨c1, c3, c2⟩ := c
      have e : lo = hi - 0x0c800000#32 := by
        rw [el, c1]; unfold loWw; simp only [ite_true, Bool.false_eq_true, ite_false, c3, c2]
      have a1 : 1 ≤ ay.toNat ∧ ay.toNat + 0x0c800000 ≤ hi.toNat := by
        clear wx wy sx same el e c3; constructor <;> bv_omega
      have e' : lo.toNat = hi.toNat - 0x0c800000 := by clear wx wy sx same el c3; bv_omega
      obtain ⟨fy, y0, -, -, -, y2, y3⟩ := wy a1.1 (by omega)
      obtain ⟨fx, x0, -, -, -, -, x3⟩ := wx (by omega) (by omega)
      obtain ⟨y', k1, k2, k3⟩ := trade (m := lo) fy y0 h1 (by omega)
      have wy' := word_factsW (x := y')
      rw [k1] at wy'
      obtain ⟨-, y0', -, -, -, y2', y3'⟩ := wy' h1 (by omega)
      have x4 := x3 (by omega)
      exact ⟨fy, fx, y0, x0, y', x, .inr ⟨c1, .inr ⟨rfl, sx (by rw [t1] at c3; omega) fx x0, y0', k3,
        far_ratio x4 y2 y3 a1.2, far_ratio x4 y2' y3' (by omega)⟩⟩, k2, rfl,
        by simp only [Bool.false_eq_true, ite_false]; exact k1.symm,
        by simp only [Bool.false_eq_true, ite_false]; exact hax.symm, by omega⟩
    · have e : lo = ay := by
        rw [el]; unfold loWw
        cases cl
        · simp
        · simp only [ite_true, Bool.false_eq_true, ite_false, true_and] at c ⊢
          split_ifs with c1 c2
          · rfl
          · exact absurd ⟨c1, c2⟩ c
          · rfl
      exact same (by omega) (by rw [← e]; exact h1) (by omega) (by omega)
        (by simp only [Bool.false_eq_true, ite_false]; exact e)

/-- **The shell**: the slow path, or `tail` on the arguments of a kernel for `κ·atan2(y', x')`,
in any mode. -/
theorem rowIR32W_movedM (m : Mode) {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) (cl : Bool) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) {f : Binary32 → Binary32 → τ.denote}
    (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f32) (ρ : Env Γ),
      (slow a b).evalM m consts ρ = f (a.evalM m consts ρ) (b.evalM m consts ρ)) (y x : Binary32) :
    (rowIR32W K cl tail slow).evalM m consts (.cons x (.cons y .nil)) = f y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ ∃ y' x' : Binary32,
        Moved cl (F32.val y) (F32.val x) (F32.val y') (F32.val x') ∧
        ∃ (H A₀ C₀ : ℝ) (i j h l ax ay ux uy : BitVec 32) (inv : Bool),
          RowArg κ (κ * atan2R (F32.val y') (F32.val x')) H A₀ C₀ (ofW l) (ofW h) (at2 K.T i 0)
            (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) ∧
          (rowIR32W K cl tail slow).evalM m consts (.cons x (.cons y .nil)) =
            tail.evalM m consts (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
              (.cons (ofW h) (.cons (ofW l) (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
              (.cons l (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x
                (.cons y .nil)))))))))))))))))) := by
  have hlt : ∀ a : BitVec 32, (a &&& 0x7fffffff#32).toNat < 2 ^ 31 := fun a => by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  obtain ⟨inv, ei⟩ : ∃ b, b = decide ((wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat) :=
    ⟨_, rfl⟩
  obtain ⟨lo, el⟩ : ∃ w, w = loWw cl inv (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) (wordOf x) :=
    ⟨_, rfl⟩
  obtain ⟨hi, eh⟩ : ∃ w, w = if inv = true then wordOf y &&& 0x7fffffff#32 else wordOf x &&& 0x7fffffff#32 :=
    ⟨_, rfl⟩
  have r : (rowIR32W K cl tail slow).evalM m consts (.cons x (.cons y .nil)) =
      if (outWw lo hi).toNat < (0x80000000#32).toNat then
        (fetch32 K tail).evalM m consts (.cons (octW (wordOf y) (wordOf x) inv <<< 1)
          (.cons (rowWw lo hi <<< 1) (.cons hi (.cons lo (.cons inv
            (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf y &&& 0x7fffffff#32)
              (.cons (wordOf x) (.cons (wordOf y) (.cons x (.cons y .nil)))))))))))
      else f y x := by
    have e := loIRw_eval m (Γ := [.u32, .f32, .f32]) cl inv (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) (wordOf x)
      (.cons (wordOf y) (.cons x (.cons y .nil)))
    rw [← el] at e
    rw [← rowBody32W_eval m K tail slow hs]
    subst eh
    rw [← e, ei]
    rfl
  split_ifs at r with h
  swap
  · exact .inl r
  have hhi : hi.toNat < 2 ^ 31 := by rw [eh]; split_ifs <;> exact hlt _
  obtain ⟨h2, h3, h4⟩ := outWw_spec hhi h
  obtain ⟨fy, fx, y0, x0, y', x', hm, sy, sx, l1, l2, l3⟩ := moved_words ei el eh h2 h3 h4
  refine .inr ⟨fy, fx, y0, x0, y', x', hm, ?_⟩
  have eo : octW (wordOf y) (wordOf x) inv = octW (wordOf y') (wordOf x') inv := by unfold octW; rw [sy, sx]
  rw [eo] at r
  have wx := word_factsW (x := x')
  have wy := word_factsW (x := y')
  cases inv
  · simp only [Bool.false_eq_true, ite_false] at l1 l2
    rw [← l2] at wx
    rw [← l1] at wy
    obtain ⟨fx', hx0, ax, vx, x1, x2, x3⟩ := wx (by omega) (by omega)
    obtain ⟨fy', hy0, ay, vy, y1, y2, y3⟩ := wy h2 (by omega)
    rw [← vx] at x1 x2 x3
    rw [← vy] at y1 y2 y3
    obtain ⟨i9, H, A₀, C₀, R⟩ := rowArg32W hK hz (inv := false) fy' fx' hy0 hx0 ay ax vy vx y1 y2 y3
      (x3 (by omega)) l3 h4 (by omega)
    rw [fetch32_evalM m hT hO tail (by omega) (octW_lt _ _ _) (by omega) (by omega)] at r
    exact ⟨H, A₀, C₀, _, _, _, _, _, _, _, _, _, R, r⟩
  · simp only [ite_true] at l1 l2
    rw [← l1] at wx
    rw [← l2] at wy
    obtain ⟨fx', hx0, ax, vx, x1, x2, x3⟩ := wx h2 (by omega)
    obtain ⟨fy', hy0, ay, vy, y1, y2, y3⟩ := wy (by omega) (by omega)
    rw [← vx] at x1 x2 x3
    rw [← vy] at y1 y2 y3
    obtain ⟨i9, H, A₀, C₀, R⟩ := rowArg32W hK hz (inv := true) fy' fx' hy0 hx0 ax ay vx vy x1 x2 x3
      (y3 (by omega)) l3 h4 (by omega)
    rw [fetch32_evalM m hT hO tail (by omega) (octW_lt _ _ _) (by omega) (by omega)] at r
    exact ⟨H, A₀, C₀, _, _, _, _, _, _, _, _, _, R, r⟩

/-- **The shell** without the clamp, in any mode. -/
theorem rowIR32W_casesM (m : Mode) {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) {f : Binary32 → Binary32 → τ.denote}
    (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f32) (ρ : Env Γ),
      (slow a b).evalM m consts ρ = f (a.evalM m consts ρ) (b.evalM m consts ρ)) (y x : Binary32) :
    (rowIR32W K false tail slow).evalM m consts (.cons x (.cons y .nil)) = f y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        ∃ (H A₀ C₀ : ℝ) (i j h l ax ay ux uy : BitVec 32) (inv : Bool),
          RowArg κ (κ * atan2R (F32.val y) (F32.val x)) H A₀ C₀ (ofW l) (ofW h) (at2 K.T i 0)
            (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) ∧
          (rowIR32W K false tail slow).evalM m consts (.cons x (.cons y .nil)) =
            tail.evalM m consts (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
              (.cons (ofW h) (.cons (ofW l) (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
              (.cons l (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x
                (.cons y .nil)))))))))))))))))) := by
  refine (rowIR32W_movedM m hK hz hT hO false tail slow hs y x).imp_right ?_
  rintro ⟨a, b, c, d, y', x', ⟨e1, e2⟩ | ⟨e, -⟩, r⟩
  · rw [e1, e2] at r; exact ⟨a, b, c, d, r⟩
  · exact Bool.noConfusion e

/-- In round-to-nearest. -/
private theorem evalM_rn {Γ : List Ty} {τ : Ty} (e : Exp Γ τ) (ρ : Env Γ) :
    e.evalM .nearest consts ρ = e.eval ρ := Exp.evalM_nearest _ _ _

/-- **The shell**: the slow path, or `tail` on the arguments of a kernel for `κ·atan2(y', x')`. -/
theorem rowIR32W_moved {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) (cl : Bool) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) {f : Binary32 → Binary32 → τ.denote}
    (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f32) (ρ : Env Γ),
      (slow a b).eval ρ = f (a.eval ρ) (b.eval ρ)) (y x : Binary32) :
    (rowIR32W K cl tail slow).eval (.cons x (.cons y .nil)) = f y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ ∃ y' x' : Binary32,
        Moved cl (F32.val y) (F32.val x) (F32.val y') (F32.val x') ∧
        ∃ (H A₀ C₀ : ℝ) (i j h l ax ay ux uy : BitVec 32) (inv : Bool),
          RowArg κ (κ * atan2R (F32.val y') (F32.val x')) H A₀ C₀ (ofW l) (ofW h) (at2 K.T i 0)
            (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) ∧
          (rowIR32W K cl tail slow).eval (.cons x (.cons y .nil)) =
            tail.eval (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
              (.cons (ofW h) (.cons (ofW l) (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
              (.cons l (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x
                (.cons y .nil)))))))))))))))))) := by
  have h := rowIR32W_movedM .nearest hK hz hT hO cl tail slow (f := f) (fun a b ρ => by
    rw [evalM_rn, evalM_rn, evalM_rn]; exact hs a b ρ) y x
  simpa only [evalM_rn] using h

/-- **The shell** without the clamp. -/
theorem rowIR32W_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) {f : Binary32 → Binary32 → τ.denote}
    (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f32) (ρ : Env Γ),
      (slow a b).eval ρ = f (a.eval ρ) (b.eval ρ)) (y x : Binary32) :
    (rowIR32W K false tail slow).eval (.cons x (.cons y .nil)) = f y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        ∃ (H A₀ C₀ : ℝ) (i j h l ax ay ux uy : BitVec 32) (inv : Bool),
          RowArg κ (κ * atan2R (F32.val y) (F32.val x)) H A₀ C₀ (ofW l) (ofW h) (at2 K.T i 0)
            (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) ∧
          (rowIR32W K false tail slow).eval (.cons x (.cons y .nil)) =
            tail.eval (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
              (.cons (ofW h) (.cons (ofW l) (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
              (.cons l (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x
                (.cons y .nil)))))))))))))))))) := by
  have h := rowIR32W_casesM .nearest hK hz hT hO tail slow (f := f) (fun a b ρ => by
    rw [evalM_rn, evalM_rn, evalM_rn]; exact hs a b ρ) y x
  simpa only [evalM_rn] using h

end Mathri.Atan2.Row
