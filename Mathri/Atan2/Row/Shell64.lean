/-
The binary64 programs on the rows of `Mathri.Atan2.Row`, as `Mathri.Atan2.Row.Shell32`, in the frame
`Mathri.Atan2.flatIR`: on the scaled words, the row `(lo - hi + 25·2^52)/2^48` of the quotient (`0` when
that is negative) and that of the signs, around any end `tail` (`rowNearIR`). `rowNear_cases`: a run is
that of the frame's `rest`, or `tail`'s on the arguments of `RowArg`.
-/
module

public import Mathri.Atan2.Row.Arg
public import Mathri.Atan2.F64.Word
public import Mathri.Atan2.F64.Flat
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Real (atan2R)

/-! ## The quotient's row -/

/-- **The quotient lies between the ends of its row**, for words of normal binary64. -/
theorem quot_range64 {L H : ℕ} (h1 : L ≤ H) (h2 : H ≤ L + 25 * 2 ^ 52) :
    ((qlo ((L + 25 * 2 ^ 52 - H) / 2 ^ 48) : ℚ) : ℝ) ≤ wordAbs L / wordAbs H ∧
      wordAbs L / wordAbs H ≤ ((qhi ((L + 25 * 2 ^ 52 - H) / 2 ^ 48) : ℚ) : ℝ) := by
  set i := (L + 25 * 2 ^ 52 - H) / 2 ^ 48 with hi
  set k := i % 16 with hk
  have hk15 : (k : ℝ) ≤ 15 := by exact_mod_cast (by omega : k ≤ 15)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  -- the fractions, scaled to binary32's
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = ((L % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 29 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ((H % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 29 := ⟨_, rfl⟩
  have eL : ((L % 2 ^ 52 : ℕ) : ℝ) = f * 2 ^ 29 := by rw [hf]; field_simp
  have eH : ((H % 2 ^ 52 : ℕ) : ℝ) = g * 2 ^ 29 := by rw [hg]; field_simp
  have f1h : f ≤ 8388608 := by
    have : ((L % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 52 := by exact_mod_cast (by omega : L % 2 ^ 52 ≤ 2 ^ 52)
    rw [hf, div_le_iff₀ (by positivity)]; linarith only [this]
  have f2h : g ≤ 8388608 := by
    have : ((H % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 52 := by exact_mod_cast (by omega : H % 2 ^ 52 ≤ 2 ^ 52)
    rw [hg, div_le_iff₀ (by positivity)]; linarith only [this]
  have f10 : 0 ≤ f := by rw [hf]; positivity
  have f20 : 0 ≤ g := by rw [hg]; positivity
  have hP := two_zpow_pos ((L / 2 ^ 52 : ℕ) - 1075)
  have el : ((qlo i : ℚ) : ℝ) = 32 / (32 - k) / 2 ^ (25 - i / 16) := by unfold qlo; push_cast; rfl
  have eh : ((qhi i : ℚ) : ℝ) = (17 + k) / 16 / 2 ^ (25 - i / 16) := by unfold qhi; push_cast; rfl
  have ew : ∀ w : ℕ, ∀ φ : ℝ, ((w % 2 ^ 52 : ℕ) : ℝ) = φ * 2 ^ 29 →
      wordAbs w = (8388608 + φ) * (2 ^ 29 * 2 ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1075)) := by
    intro w φ h; unfold wordAbs; rw [Nat.cast_add, h]; push_cast; ring
  rw [el, eh, ew L f eL, ew H g eH]
  have hP' : (2 : ℝ) ^ 29 * 2 ^ (((L / 2 ^ 52 : ℕ) : ℤ) - 1075) ≠ 0 := (mul_pos (by positivity) hP).ne'
  by_cases hc : H % 2 ^ 52 ≤ L % 2 ^ 52
  · have hE : H / 2 ^ 52 = L / 2 ^ 52 + (25 - i / 16) := by omega
    have eP : (2 : ℝ) ^ 29 * 2 ^ (((H / 2 ^ 52 : ℕ) : ℤ) - 1075) =
        2 ^ 29 * 2 ^ (((L / 2 ^ 52 : ℕ) : ℤ) - 1075) * 2 ^ (25 - i / 16) := by
      rw [mul_assoc, ← zpow_natCast (2 : ℝ) (25 - i / 16), ← zpow_add₀ (by norm_num)]; congr 2; omega
    have r1 : 2 ^ 48 * k + H % 2 ^ 52 ≤ L % 2 ^ 52 := by omega
    have r2 : L % 2 ^ 52 ≤ 2 ^ 48 * (k + 1) + H % 2 ^ 52 := by omega
    have r1' : (2 : ℝ) ^ 48 * k + ((H % 2 ^ 52 : ℕ) : ℝ) ≤ ((L % 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast r1
    have r2' : ((L % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 48 * ((k : ℝ) + 1) + ((H % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast r2
    rw [eL, eH] at r1' r2'
    obtain ⟨g1, g2⟩ := range1 f1h f20 hk0 (by linarith only [r1']) (by linarith only [r2']) hk15
    rw [eP, scale hP']
    exact ⟨div_le_div_of_nonneg_right g1 (by positivity), div_le_div_of_nonneg_right g2 (by positivity)⟩
  · have hE : H / 2 ^ 52 + 1 = L / 2 ^ 52 + (25 - i / 16) := by omega
    obtain ⟨n, hn⟩ : ∃ n, 25 - i / 16 = n + 1 := ⟨24 - i / 16, by omega⟩
    rw [hn] at hE ⊢
    have eP : (2 : ℝ) ^ 29 * 2 ^ (((H / 2 ^ 52 : ℕ) : ℤ) - 1075) =
        2 ^ 29 * 2 ^ (((L / 2 ^ 52 : ℕ) : ℤ) - 1075) * 2 ^ n := by
      rw [mul_assoc, ← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num)]; congr 2; omega
    have r1 : 2 ^ 48 * k + H % 2 ^ 52 ≤ 2 ^ 52 + L % 2 ^ 52 := by omega
    have r2 : 2 ^ 52 + L % 2 ^ 52 ≤ 2 ^ 48 * (k + 1) + H % 2 ^ 52 := by omega
    have r1' : (2 : ℝ) ^ 48 * k + ((H % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 52 + ((L % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast r1
    have r2' : (2 : ℝ) ^ 52 + ((L % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 48 * ((k : ℝ) + 1) + ((H % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast r2
    rw [eL, eH] at r1' r2'
    obtain ⟨g1, g2⟩ := range2 f10 f2h f20 hk0 (by linarith only [r1']) (by linarith only [r2']) hk15
    rw [eP, scale hP', pow_succ, show ∀ x : ℝ, x / 2 ^ n = 2 * x / (2 ^ n * 2) by intro x; field_simp]
    exact ⟨div_le_div_of_nonneg_right g1 (by positivity), div_le_div_of_nonneg_right g2 (by positivity)⟩

/-! ## The program -/

/-- The high half of a word. -/
def hi32 (u : BitVec 64) : BitVec 32 := (u >>> 32).setWidth 32

/-- The row of the quotient: that of the centre `0` below them all. -/
def rowW64 (lo hi : BitVec 64) : BitVec 32 :=
  ((if (lo + 0x0190000000000000#64).toNat < hi.toNat then 0#64
    else (lo + 0x0190000000000000#64) - hi) >>> 48).setWidth 32

/-- What follows `g, C, t, c, b, a` in the context of `tail`: twice the rows `j`, `i`, the scaled
words, and `FlatK`. -/
abbrev Rest64 : List Ty := .u32 :: .u32 :: .u64 :: .u64 :: FlatK

/-- The context of `tail`. -/
abbrev Ctx64 : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Rest64

/-- The rows and the operands, on `[j, i, hi, lo, …]`. -/
def fetch64 (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ) : Exp Rest64 τ :=
  .let_ "a" (.note (.rem "a <= b: the magnitudes; c, t: the row by the words of a/b, t = arctan c (times")
      (.note (.rem "kappa); C, g: the row of the signs of y, x and of |y| > |x|.") (.ofBits64 (v# 3))))
  (.let_ "b" (.ofBits64 (v# 3))
  (.let_ "c" (.ofBits64 (.table "" K.T (.or (v# 3) (.word 0#32))))
  (.let_ "t" (.ofBits64 (.table "" K.T (.or (v# 4) (.word 1#32))))
  (.let_ "C" (.ofBits64 (.table "" K.O (.or (v# 4) (.word 0#32))))
  (.let_ "g" (.ofBits64 (.table "" K.O (.or (v# 5) (.word 1#32)))) tail)))))

/-- The scaled words and the rows, below `k`. -/
def rowNearIR (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ) : Exp FlatK τ :=
  -- [lo', k, hi, lo, inv, …], [hi', lo', k, …]
  .let_ "lop" (.isub (v# 2) (v# 0))
  (.let_ "hip" (.isub (v# 2) (v# 1))
  -- [i, hi', lo', k, hi, lo, inv, ax, ay, ux, uy, x, y], [j, i, hi', lo', …]
  (.let_ "i" (.note (.rem "i, j: twice the row of the two tables (two words a row).") <|
      .shl (.trunc (.shr (.ite (.ult (.iadd (v# 1) (.word 0x0190000000000000#64)) (v# 0))
      (.word 0#64) (.isub (.iadd (v# 1) (.word 0x0190000000000000#64)) (v# 0))) 48)) 1)
  (.let_ "j" (.shl (.or (.shl (.shr (.trunc (.shr (v# 10) 32)) 31) 2)
      (.or (.shl (.shr (.trunc (.shr (v# 9) 32)) 31) 1) (.ite (v# 6) (.word 1#32) (.word 0#32)))) 1)
  (fetch64 K tail))))

private theorem fetch64_eval {K : Tab} (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4) {τ : Ty}
    (tail : Exp Ctx64 τ) {j i : BitVec 32} (hi : i.toNat < 2 ^ 9) (hj : j.toNat < 2 ^ 3)
    (h l : BitVec 64) (ρ : Env FlatK) :
    (fetch64 K tail).eval (.cons (j <<< 1) (.cons (i <<< 1) (.cons h (.cons l ρ)))) =
      tail.eval (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
        (.cons (d64 h.toNat) (.cons (d64 l.toNat) (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
          (.cons l ρ)))))))))) := by
  have t0 := table_eq hT (by norm_num) hi (k := 0) (by norm_num)
  have t1 := table_eq hT (by norm_num) hi (k := 1) (by norm_num)
  have o0 := table_eq hO (by norm_num) hj (k := 0) (by norm_num)
  have o1 := table_eq hO (by norm_num) hj (k := 1) (by norm_num)
  rw [← t0, ← t1, ← o0, ← o1]
  rfl

private theorem rowNearIR_eval' (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ) (y x : Binary64)
    (k hi lo ax ay ux uy : BitVec 64) (inv : Bool) :
    (rowNearIR K tail).eval (.cons k (.cons hi (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux
        (.cons uy (.cons x (.cons y .nil)))))))))) =
      (fetch64 K tail).eval (.cons (octW (hi32 uy) (hi32 ux) inv <<< 1)
        (.cons (rowW64 (lo - k) (hi - k) <<< 1) (.cons (hi - k) (.cons (lo - k) (.cons k
          (.cons hi (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x
            (.cons y .nil)))))))))))))) := by
  unfold Exp.eval
  simp only [rowNearIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

private theorem rowNearIR_eval (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ) (y x : Binary64) (k : BitVec 64) :
    (rowNearIR K tail).eval (.cons k (flatEnv y x)) =
      (fetch64 K tail).eval (.cons (octW (hi32 (bits64 y)) (hi32 (bits64 x))
          (decide ((absW x).toNat < (absW y).toNat)) <<< 1)
        (.cons (rowW64 (flatLo y x - k) (flatHi y x - k) <<< 1) (.cons (flatHi y x - k)
          (.cons (flatLo y x - k) (.cons k (flatEnv y x)))))) :=
  rowNearIR_eval' K tail y x k _ _ _ _ _ _ _

/-! ## The arguments -/

private theorem hi32_lt (u : BitVec 64) : (hi32 u).toNat < 2 ^ 31 ↔ u.toNat < 2 ^ 63 := by
  unfold hi32
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := u.isLt
  omega

/-- A word in the range of the fast path. -/
private theorem word_facts64 {x : Binary64} (h0 : 0x2000000000000000 ≤ (absW x).toNat)
    (h1 : (absW x).toNat < 0x6000000000000000) :
    Fin64 x ∧ val x ≠ 0 ∧ Fin64 (d64 (absW x).toNat) ∧ val (d64 (absW x).toNat) = |val x| ∧
      val (d64 (absW x).toNat) = wordAbs (absW x).toNat := by
  rw [sp64_absW] at h0 h1 ⊢
  have hw := toNatBits_lt64 x
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨f, -, v⟩ := w64_abs fx
  exact ⟨fx, val_ne_zero_of_word fx (by omega), f, v, w64_val_normal (by omega) (by omega)⟩

/-- A quotient below the rows. -/
private theorem quot_far64 {L H : ℕ} (h1 : L + 25 * 2 ^ 52 < H) (h2 : H ≤ L + 56 * 2 ^ 52) :
    1 / 2 ^ 58 ≤ wordAbs L / wordAbs H ∧ wordAbs L / wordAbs H ≤ 1 / 32 := by
  obtain ⟨l1, l2⟩ := wordAbs_bounds L
  obtain ⟨u1, u2⟩ := wordAbs_bounds H
  have hH : 0 < wordAbs H := lt_of_lt_of_le (two_zpow_pos _) u1
  constructor
  · rw [le_div_iff₀ hH, show (1 : ℝ) / 2 ^ 58 = 2 ^ (-58 : ℤ) by norm_num]
    refine le_trans (mul_le_mul_of_nonneg_left u2.le (two_zpow_pos _).le) (le_trans ?_ l1)
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · rw [div_le_iff₀ hH, show (1 : ℝ) / 32 = 2 ^ (-5 : ℤ) by norm_num]
    refine le_trans l2.le (le_trans ?_ (mul_le_mul_of_nonneg_left u1 (two_zpow_pos _).le))
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The arguments of the kernel, from the words. -/
theorem rowArg64 {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) {y x : Binary64} {lo hi : BitVec 64} {inv : Bool}
    (fy : Fin64 y) (fx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0)
    (fa : Fin64 (d64 lo.toNat)) (fb : Fin64 (d64 hi.toNat))
    (va : val (d64 lo.toNat) = if inv then |val x| else |val y|)
    (vb : val (d64 hi.toNat) = if inv then |val y| else |val x|)
    (wa : val (d64 lo.toNat) = wordAbs lo.toNat) (wb : val (d64 hi.toNat) = wordAbs hi.toNat)
    (h1 : lo.toNat ≤ hi.toNat) (h2 : 0x2000000000000000 ≤ lo.toNat) (h3 : hi.toNat < 0x6000000000000000)
    (h4 : hi.toNat ≤ lo.toNat + 56 * 2 ^ 52) :
    (rowW64 lo hi).toNat < 2 ^ 9 ∧ 1 / 2 ^ 58 ≤ val (d64 lo.toNat) / val (d64 hi.toNat) ∧
    ∃ H A₀ C₀ : ℝ, RowArg κ (κ * atan2R (val y) (val x)) H A₀ C₀ (d64 lo.toNat) (d64 hi.toNat)
      (at2 K.T (rowW64 lo hi) 0) (at2 K.T (rowW64 lo hi) 1)
      (at2 K.O (octW (hi32 (bits64 y)) (hi32 (bits64 x)) inv) 0)
      (at2 K.O (octW (hi32 (bits64 y)) (hi32 (bits64 x)) inv) 1) := by
  have b1 := (wordAbs_bounds lo.toNat).1
  have b2 := (wordAbs_bounds hi.toNat).2
  rw [← wa] at b1
  rw [← wb] at b2
  have ha0 : 1 / 2 ^ 600 ≤ val (d64 lo.toNat) := le_trans (by
    rw [two_neg600]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)) b1
  have hb1 : val (d64 hi.toNat) ≤ 2 ^ 600 := b2.le.trans (by
    rw [two_600]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hap : 0 < val (d64 lo.toNat) := lt_of_lt_of_le (by positivity) ha0
  have hab : val (d64 lo.toNat) ≤ val (d64 hi.toNat) := by
    rw [wa, wb]
    rcases h1.eq_or_lt with h | h
    · rw [h]
    · exact (wordAbs_lt (by omega) h).le
  have hxp : decide ((hi32 (bits64 x)).toNat < 2 ^ 31) = true ↔ 0 < val x := by
    obtain ⟨hs0, hs1, -, -⟩ := val_word_sign x fx
    rw [decide_eq_true_iff, hi32_lt, sp64_bits]
    constructor
    · intro h; exact lt_of_le_of_ne (hs0 h) (Ne.symm hx0)
    · intro h; by_contra hc; have := hs1 (by omega); linarith only [this, h]
  have hsg : atan2R (val y) (val x) =
      (if (hi32 (bits64 y)).toNat < 2 ^ 31 then 1 else -1) * a2fF (val y) (val x) := by
    rw [Mathri.Real.atan2R_abs hy0 hx0]
    obtain ⟨hs0, hs1, -, -⟩ := val_word_sign y fy
    simp only [hi32_lt, sp64_bits]
    congr 1
    by_cases h : ExecFloat.Binary.toNatBits y < 2 ^ 63
    · rw [ite_eq_left (lt_of_le_of_ne (hs0 h) (Ne.symm hy0)), ite_eq_left h]
    · rw [ite_eq_right (not_lt.2 (hs1 (by omega))), ite_eq_right h]
  have eF : (if (hi32 (bits64 y)).toNat < 2 ^ 31 then (1 : ℝ) else -1) *
      (κ * a2fG (decide ((hi32 (bits64 x)).toNat < 2 ^ 31)) inv
        (val (d64 lo.toNat) / val (d64 hi.toNat))) = κ * atan2R (val y) (val x) := by
    rw [hsg, ← a2fG_eq hx0 hy0 _ inv hxp, ← va, ← vb]; ring
  rw [← eF]
  by_cases hc : hi.toNat ≤ lo.toNat + 25 * 2 ^ 52
  · have hi' : (rowW64 lo hi).toNat = (lo.toNat + 25 * 2 ^ 52 - hi.toNat) / 2 ^ 48 := by
      unfold rowW64
      rw [ite_eq_right (show ¬ (lo + 0x0190000000000000#64).toNat < hi.toNat by bv_omega)]
      bv_omega
    have hilt : (lo.toNat + 25 * 2 ^ 52 - hi.toNat) / 2 ^ 48 < 401 := by omega
    obtain ⟨r1, r2⟩ := quot_range64 h1 hc
    rw [← wa, ← wb, ← hi'] at r1 r2
    rw [← hi'] at hilt
    refine ⟨by omega, ?_, ?_⟩
    · obtain ⟨l1, -⟩ := wordAbs_bounds lo.toNat
      obtain ⟨-, u2⟩ := wordAbs_bounds hi.toNat
      have hH : 0 < wordAbs hi.toNat := wordAbs_pos _
      rw [wa, wb, le_div_iff₀ hH, show (1 : ℝ) / 2 ^ 58 = 2 ^ (-58 : ℤ) by norm_num]
      refine le_trans (mul_le_mul_of_nonneg_left u2.le (two_zpow_pos _).le) (le_trans ?_ l1)
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    obtain ⟨H, A₀, C₀, R, -⟩ := rowArg hK (uy := hi32 (bits64 y)) (ux := hi32 (bits64 x)) (inv := inv)
      hilt fa fb hap hab (ha0.trans hab) hb1 r1 r2
    exact ⟨H, A₀, C₀, R⟩
  · have hi' : rowW64 lo hi = 0#32 := by
      unfold rowW64
      rw [ite_eq_left (show (lo + 0x0190000000000000#64).toNat < hi.toNat by bv_omega)]
      rfl
    obtain ⟨r1, r2⟩ := quot_far64 (by omega) h4
    rw [← wa, ← wb] at r1 r2
    rw [hi']
    exact ⟨by decide, r1, rowArg0 hK hz fa fb hap hab (ha0.trans hab) hb1 ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans r1) r2⟩

private theorem octW_congr {u u' v v' : BitVec 64} (inv : Bool) (hu : u >>> 63 = u' >>> 63)
    (hv : v >>> 63 = v' >>> 63) : octW (hi32 u) (hi32 v) inv = octW (hi32 u') (hi32 v') inv := by
  have e : ∀ w : BitVec 64, hi32 w >>> 31 = (w >>> 63).setWidth 32 := fun w => by
    unfold hi32
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have := w.isLt
    omega
  unfold octW
  rw [e u, e v, hu, hv, ← e u', ← e v']

/-- **The program**: `rest`, or `tail` on the arguments of a kernel for `κ·atan2(y, x)`. -/
theorem rowNear_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {τ : Ty} (tail : Exp Ctx64 τ) (rest : Exp Flat τ) (y x : Binary64) :
    (flatIR (rowNearIR K tail) rest).eval (.cons x (.cons y .nil)) = rest.eval (flatEnv y x) ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
        ∃ (H A₀ C₀ : ℝ) (i j : BitVec 32) (a b : Binary64) (ρ : Env Rest64), j.toNat < 2 ^ 3 ∧
          1 / 2 ^ 58 ≤ val a / val b ∧
          RowArg κ (κ * atan2R (val y) (val x)) H A₀ C₀ a b (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0)
            (at2 K.O j 1) ∧
          (flatIR (rowNearIR K tail) rest).eval (.cons x (.cons y .nil)) =
            tail.eval (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
              (.cons b (.cons a ρ))))))) := by
  rw [flatIR_eval]
  split_ifs with h
  swap
  · exact .inl rfl
  obtain ⟨fy, fx, y0, x0, y', x', fy', fx', y0', x0', eA, wy, wx, sy, sx, l1, l2, l3, l4, hc, d1, d2⟩ :=
    flat_near h
  refine .inr ⟨fy, fx, y0, x0, ?_⟩
  rw [rowNearIR_eval, ← octW_congr _ sy sx, ← eA]
  obtain ⟨-, -, ax, vx, ux⟩ := word_facts64 (x := x') (by omega) (by omega)
  obtain ⟨-, -, ay, vy, uy⟩ := word_facts64 (x := y') (by omega) (by omega)
  obtain ⟨inv, lo, hi, e1, e2, e3, i9, q0, H, A₀, C₀, R⟩ : ∃ (inv : Bool) (lo hi : BitVec 64),
      decide ((absW x).toNat < (absW y).toNat) = inv ∧ flatLo y x - flatK (flatHi y x) = lo ∧
      flatHi y x - flatK (flatHi y x) = hi ∧
      (rowW64 lo hi).toNat < 2 ^ 9 ∧ 1 / 2 ^ 58 ≤ val (d64 lo.toNat) / val (d64 hi.toNat) ∧
      ∃ H A₀ C₀ : ℝ, RowArg κ (κ * atan2R (val y') (val x')) H A₀ C₀
        (d64 lo.toNat) (d64 hi.toNat) (at2 K.T (rowW64 lo hi) 0) (at2 K.T (rowW64 lo hi) 1)
        (at2 K.O (octW (hi32 (bits64 y')) (hi32 (bits64 x')) inv) 0)
        (at2 K.O (octW (hi32 (bits64 y')) (hi32 (bits64 x')) inv) 1) := by
    by_cases hi : (absW x).toNat < (absW y).toNat
    · have eL : flatLo y x = absW x := ite_eq_left hi
      have eH : flatHi y x = absW y := ite_eq_left hi
      exact ⟨true, absW x', absW y', decide_eq_true hi, by rw [wx, eL], by rw [wy, eH],
        rowArg64 hK hz (inv := true) fy' fx' y0' x0' ax ay vx vy ux uy (hc.2 hi).le (by omega) (by omega)
          (by omega)⟩
    · have eL : flatLo y x = absW y := ite_eq_right hi
      have eH : flatHi y x = absW x := ite_eq_right hi
      exact ⟨false, absW y', absW x', decide_eq_false hi, by rw [wy, eL], by rw [wx, eH],
        rowArg64 hK hz (inv := false) fy' fx' y0' x0' ay ax vy vx uy ux (not_lt.1 (hc.not.2 hi)) (by omega)
          (by omega) (by omega)⟩
  rw [e1, e2, e3, fetch64_eval hT hO tail i9 (octW_lt _ _ _)]
  exact ⟨H, A₀, C₀, _, _, _, _, _, octW_lt _ _ _, q0, R, rfl⟩

end Mathri.Atan2.Row
