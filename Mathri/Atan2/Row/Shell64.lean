/-
The binary64 shell of the programs on the rows of `Mathri.Atan2.Row`, as `Mathri.Atan2.Row.Shell32`:
for `2^-511 ≤ |x|, |y| < 2^513` whose words differ by at most `25·2^52`, the row
`(lo - hi + 25·2^52)/2^48` of the quotient and that of the signs, around any end `tail`; outside, the
slow path. `rowIR64_cases`: a run is the slow path's, or `tail`'s on the arguments of `RowArg`.
-/
module

public import Mathri.Atan2.Row.Arg
public import Mathri.Atan2.F64.Word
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

/-- Whether the words leave the range: the sign bit is set. -/
def outW64 (lo hi : BitVec 64) : BitVec 64 :=
  ((lo - 0x2000000000000000#64) ||| (0x5fffffffffffffff#64 - hi)) |||
    (0x0190000000000000#64 - (hi - lo))

/-- The high half of a word. -/
def hi32 (u : BitVec 64) : BitVec 32 := (u >>> 32).setWidth 32

/-- The row of the quotient. -/
def rowW64 (lo hi : BitVec 64) : BitVec 32 := (((lo + 0x0190000000000000#64) - hi) >>> 48).setWidth 32

/-- What follows `g, C, t, c, b, a` in the context of `tail`, as `Rest32`; `x`, `y` are `v# 15`,
`v# 16`. -/
abbrev Rest64 : List Ty :=
  [.u32, .u32, .u64, .u64, .bool, .u64, .u64, .u64, .u64, .f64, .f64]

/-- The context of `tail`. -/
abbrev Ctx64 : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Rest64

/-- The rows and the operands, on `[j, i, hi, lo, …]`. -/
def fetch64 (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ) : Exp Rest64 τ :=
  .let_ (.ofBits64 (v# 3))
  (.let_ (.ofBits64 (v# 3))
  (.let_ (.ofBits64 (.table K.T (.or (v# 3) (.word 0#32))))
  (.let_ (.ofBits64 (.table K.T (.or (v# 4) (.word 1#32))))
  (.let_ (.ofBits64 (.table K.O (.or (v# 4) (.word 0#32))))
  (.let_ (.ofBits64 (.table K.O (.or (v# 5) (.word 1#32)))) tail)))))

/-- The range test and the rows, on `[hi, lo, inv, …]`. -/
def rowBody64 (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) :
    Exp [.u64, .u64, .bool, .u64, .u64, .u64, .u64, .f64, .f64] τ :=
  .ite (.expect (.ult (.or (.or (.isub (v# 1) (.word 0x2000000000000000#64))
        (.isub (.word 0x5fffffffffffffff#64) (v# 0)))
        (.isub (.word 0x0190000000000000#64) (.isub (v# 0) (v# 1)))) (.word 0x8000000000000000#64)) true)
    -- [i, hi, lo, inv, ax, ay, ux, uy, x, y], [j, i, hi, lo, …]
    (.let_ (.shl (.trunc (.shr (.isub (.iadd (v# 1) (.word 0x0190000000000000#64)) (v# 0)) 48)) 1)
    (.let_ (.shl (.or (.shl (.shr (.trunc (.shr (v# 7) 32)) 31) 2)
        (.or (.shl (.shr (.trunc (.shr (v# 6) 32)) 31) 1) (.ite (v# 3) (.word 1#32) (.word 0#32)))) 1)
    (fetch64 K tail)))
    (slow (v# 8) (v# 7))

/-- The program on `[x, y]`. -/
def rowIR64 (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) : Exp [.f64, .f64] τ :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .let_ (.bits64 (v# 1))
  (.let_ (.bits64 (v# 1))
  (.let_ (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ (.and (v# 1) (.word 0x7fffffffffffffff#64))
  -- [inv, …], [lo, inv, …], [hi, lo, inv, …]
  (.let_ (.ult (v# 0) (v# 1))
  (.let_ (.ite (v# 0) (v# 1) (v# 2))
  (.let_ (.ite (v# 1) (v# 3) (v# 2)) (rowBody64 K tail slow)))))))

private theorem fetch64_eval {K : Tab} (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4) {τ : Ty}
    (tail : Exp Ctx64 τ) {j i : BitVec 32} (hi : i.toNat < 2 ^ 9) (hj : j.toNat < 2 ^ 3)
    (h l : BitVec 64) (ρ : Env [.bool, .u64, .u64, .u64, .u64, .f64, .f64]) :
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

private theorem rowBody64_eval (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) {f : Binary64 → Binary64 → τ.denote}
    (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f64) (ρ : Env Γ),
      (slow a b).eval ρ = f (a.eval ρ) (b.eval ρ)) (y x : Binary64) (hi lo ax ay ux uy : BitVec 64)
    (inv : Bool) :
    (rowBody64 K tail slow).eval (.cons hi (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux
        (.cons uy (.cons x (.cons y .nil))))))))) =
      if (outW64 lo hi).toNat < (0x8000000000000000#64).toNat then
        (fetch64 K tail).eval (.cons (octW (hi32 uy) (hi32 ux) inv <<< 1)
          (.cons (rowW64 lo hi <<< 1) (.cons hi (.cons lo (.cons inv
            (.cons ax (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil)))))))))))
      else f y x := by
  unfold Exp.eval at hs ⊢
  simp only [rowBody64, Exp.evalP, Env.get, hs, decide_eq_true_eq]
  rfl

/-! ## The arguments -/

private theorem outW64_spec {lo hi : BitVec 64} (h1 : hi.toNat < 2 ^ 63)
    (h : (outW64 lo hi).toNat < (0x8000000000000000#64).toNat) :
    0x2000000000000000 ≤ lo.toNat ∧ hi.toNat < 0x6000000000000000 ∧
      hi.toNat ≤ lo.toNat + 25 * 2 ^ 52 := by
  unfold outW64 at h
  have key : ∀ a b : BitVec 64, (a ||| b).toNat < (0x8000000000000000#64).toNat →
      a.toNat < 2 ^ 63 ∧ b.toNat < 2 ^ 63 := fun a b h => by
    rw [BitVec.toNat_or] at h
    exact ⟨lt_of_le_of_lt Nat.left_le_or h, lt_of_le_of_lt Nat.right_le_or h⟩
  obtain ⟨h2, h3⟩ := key _ _ h
  obtain ⟨h4, h5⟩ := key _ _
    (show ((lo - 0x2000000000000000#64) ||| (0x5fffffffffffffff#64 - hi)).toNat < _ from h2)
  clear h h2 key
  refine ⟨?_, ?_, ?_⟩
  · clear h3 h5; bv_omega
  · clear h3 h4; bv_omega
  · clear h4 h5; bv_omega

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

/-- The arguments of the kernel, from the words. -/
theorem rowArg64 {K : Tab} {κ : ℝ} (hK : TabOK K κ) {y x : Binary64} {lo hi : BitVec 64} {inv : Bool}
    (fy : Fin64 y) (fx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0)
    (fa : Fin64 (d64 lo.toNat)) (fb : Fin64 (d64 hi.toNat))
    (va : val (d64 lo.toNat) = if inv then |val x| else |val y|)
    (vb : val (d64 hi.toNat) = if inv then |val y| else |val x|)
    (wa : val (d64 lo.toNat) = wordAbs lo.toNat) (wb : val (d64 hi.toNat) = wordAbs hi.toNat)
    (h1 : lo.toNat ≤ hi.toNat) (h2 : 0x2000000000000000 ≤ lo.toNat) (h3 : hi.toNat < 0x6000000000000000)
    (h4 : hi.toNat ≤ lo.toNat + 25 * 2 ^ 52) :
    (rowW64 lo hi).toNat < 2 ^ 9 ∧
    ∃ H A₀ C₀ : ℝ, RowArg κ (κ * atan2R (val y) (val x)) H A₀ C₀ (d64 lo.toNat) (d64 hi.toNat)
      (at2 K.T (rowW64 lo hi) 0) (at2 K.T (rowW64 lo hi) 1)
      (at2 K.O (octW (hi32 (bits64 y)) (hi32 (bits64 x)) inv) 0)
      (at2 K.O (octW (hi32 (bits64 y)) (hi32 (bits64 x)) inv) 1) := by
  have hi' : (rowW64 lo hi).toNat = (lo.toNat + 25 * 2 ^ 52 - hi.toNat) / 2 ^ 48 := by
    unfold rowW64; bv_omega
  have hilt : (lo.toNat + 25 * 2 ^ 52 - hi.toNat) / 2 ^ 48 < 401 := by omega
  obtain ⟨r1, r2⟩ := quot_range64 h1 h4
  rw [← wa, ← wb, ← hi'] at r1 r2
  rw [← hi'] at hilt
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
  refine ⟨by omega, ?_⟩
  have R := rowArg hK (uy := hi32 (bits64 y)) (ux := hi32 (bits64 x)) (inv := inv) hilt fa fb hap hab
    (ha0.trans hab) hb1 r1 r2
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
  rw [eF] at R
  exact R

/-- **The shell**: the slow path, or `tail` on the arguments of a kernel for `κ·atan2(y, x)`. -/
theorem rowIR64_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {τ : Ty} (tail : Exp Ctx64 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) {f : Binary64 → Binary64 → τ.denote}
    (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f64) (ρ : Env Γ),
      (slow a b).eval ρ = f (a.eval ρ) (b.eval ρ)) (y x : Binary64) :
    (rowIR64 K tail slow).eval (.cons x (.cons y .nil)) = f y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
        ∃ (H A₀ C₀ : ℝ) (i j : BitVec 32) (a b : Binary64) (h l ax ay ux uy : BitVec 64) (inv : Bool),
          j.toNat < 8 ∧ i.toNat < 2 ^ 9 ∧
          RowArg κ (κ * atan2R (val y) (val x)) H A₀ C₀ a b (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0)
            (at2 K.O j 1) ∧
          (rowIR64 K tail slow).eval (.cons x (.cons y .nil)) =
            tail.eval (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
              (.cons b (.cons a (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
              (.cons l (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x
                (.cons y .nil)))))))))))))))))) := by
  have hlt : ∀ a : Binary64, (absW a).toNat < 2 ^ 63 := fun a => by rw [sp64_absW]; omega
  have hx := hlt x
  have hy := hlt y
  have wx := word_facts64 (x := x)
  have wy := word_facts64 (x := y)
  have run : ∀ (lo hi : BitVec 64) (inv : Bool),
      inv = decide ((absW x).toNat < (absW y).toNat) →
      lo = (if inv = true then absW x else absW y) → hi = (if inv = true then absW y else absW x) →
      (rowIR64 K tail slow).eval (.cons x (.cons y .nil)) =
        if (outW64 lo hi).toNat < (0x8000000000000000#64).toNat then
          (fetch64 K tail).eval (.cons (octW (hi32 (bits64 y)) (hi32 (bits64 x)) inv <<< 1)
            (.cons (rowW64 lo hi <<< 1) (.cons hi (.cons lo (.cons inv
              (.cons (absW x) (.cons (absW y) (.cons (bits64 x) (.cons (bits64 y) (.cons x
                (.cons y .nil)))))))))))
        else f y x := by
    intro lo hi inv e1 e2 e3
    rw [← rowBody64_eval K tail slow hs]
    subst e1 e2 e3
    rfl
  by_cases hi : (absW x).toNat < (absW y).toNat
  · have r := run (absW x) (absW y) true (decide_eq_true hi).symm rfl rfl
    split_ifs at r with h
    · obtain ⟨h2, h3, h4⟩ := outW64_spec hy h
      obtain ⟨fx, hx0, ax, vx, ux⟩ := wx h2 (by omega)
      obtain ⟨fy, hy0, ay, vy, uy⟩ := wy (by omega) h3
      obtain ⟨i9, H, A₀, C₀, R⟩ := rowArg64 hK (inv := true) fy fx hy0 hx0 ax ay vx vy ux uy hi.le h2 h3 h4
      rw [fetch64_eval hT hO tail i9 (octW_lt _ _ _)] at r
      exact .inr ⟨fy, fx, hy0, hx0, H, A₀, C₀, _, _, _, _, _, _, _, _, _, _, _, octW_lt _ _ _, i9, R, r⟩
    · exact .inl r
  · have r := run (absW y) (absW x) false (decide_eq_false hi).symm rfl rfl
    split_ifs at r with h
    · obtain ⟨h2, h3, h4⟩ := outW64_spec hx h
      obtain ⟨fx, hx0, ax, vx, ux⟩ := wx (by omega) h3
      obtain ⟨fy, hy0, ay, vy, uy⟩ := wy h2 (by omega)
      obtain ⟨i9, H, A₀, C₀, R⟩ :=
        rowArg64 hK (inv := false) fy fx hy0 hx0 ay ax vy vx uy ux (not_lt.1 hi) h2 h3 h4
      rw [fetch64_eval hT hO tail i9 (octW_lt _ _ _)] at r
      exact .inr ⟨fy, fx, hy0, hx0, H, A₀, C₀, _, _, _, _, _, _, _, _, _, _, _, octW_lt _ _ _, i9, R, r⟩
    · exact .inl r

end Mathri.Atan2.Row
