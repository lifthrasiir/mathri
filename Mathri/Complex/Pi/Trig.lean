/-
`sinpi` and `cospi` correctly rounded in binary64, as factors: within `2^-53` of `sin πv` and `cos πv`,
relatively, with exact zeros. The values are 0 at the integers (half-integers) and at least
`min(2|v|, 2^-53)` (`2^-53`) elsewhere, since `v` is a multiple of `2^-54` where `|v| ≥ 1/4`.
-/
module

public import Mathri.Complex.Sinh.Rel
public import Mathri.Complex.Sinh.Special
public import Mathri.Pi.Spec
public import Mathri.Complex.Basic
import Mathri.F64.EndsX
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Pi

open FloatLib.Floats Mathri.Complex
open Mathri.F64 (Fin64 val zero64)

/-- A `sinpi` and a `cospi` correctly rounded. -/
def IsSin (c : Mathri.Pi.CertifiedPi64) : Prop := c.which = .sin ∧ c.p = none
def IsCos (c : Mathri.Pi.CertifiedPi64) : Prop := c.which = .cos ∧ c.p = none

theorem IsSin.sound {c : Mathri.Pi.CertifiedPi64} (h : IsSin c) :
    Mathri.Pi.SinPiSpec64 c.fn.run none := by
  have := c.sound; rw [h.1, h.2] at this; exact this

theorem IsCos.sound {c : Mathri.Pi.CertifiedPi64} (h : IsCos c) :
    Mathri.Pi.CosPiSpec64 c.fn.run none := by
  have := c.sound; rw [h.1, h.2] at this; exact this

/-- `|sin πw| ≥ 2|w - n|` for the integer `n` nearest to `w`. -/
theorem sin_pi_ge (w : ℝ) : 2 * |w - round w| ≤ |Real.sin (Real.pi * w)| := by
  have h1 := abs_sub_round w
  have hp := Real.pi_pos
  have h2 : |Real.sin (Real.pi * w)| = |Real.sin (Real.pi * (w - round w))| := by
    rw [show Real.pi * (w - round w) = Real.pi * w - (round w : ℤ) * Real.pi by ring,
      Real.sin_sub_int_mul_pi, abs_mul]
    rw [abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [h2]
  have h3 : |Real.pi * (w - round w)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp]
    have := mul_le_mul_of_nonneg_left h1 hp.le
    linarith only [this]
  have h4 := Real.mul_abs_le_abs_sin h3
  rw [abs_mul, abs_of_pos hp] at h4
  refine le_trans (le_of_eq ?_) h4
  field_simp

/-- A multiple of `2^-54` is an integer or `2^-54` from every one. -/
private theorem dist_ge {w : ℝ} {k : ℤ} (hw : w = k * 2 ^ (-54 : ℤ)) (h : ∀ n : ℤ, w ≠ n) :
    (2 : ℝ) ^ (-54 : ℤ) ≤ |w - round w| := by
  have h1 : w - round w = ((k - round w * 2 ^ 54 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
    have : (2 : ℝ) ^ 54 * 2 ^ (-54 : ℤ) = 1 := by norm_num
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, sub_mul, ← hw, mul_assoc, this, mul_one]
  have h2 : k - round w * 2 ^ 54 ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_mul, sub_eq_zero] at h1
    exact h _ h1
  have h3 : (1 : ℝ) ≤ |((k - round w * 2 ^ 54 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h2
  rw [h1, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-54 : ℤ) by positivity)]
  exact le_mul_of_one_le_left (by positivity) h3

/-- A binary64 value of at least `1/4` is a multiple of `2^-54`. -/
private theorem grid54 {v : ℝ} (hv : F64.OnGrid v) (h : 1 / 4 ≤ |v|) :
    ∃ k : ℤ, v = k * 2 ^ (-54 : ℤ) := by
  obtain ⟨m, e, h1, h2, -⟩ := hv
  have h3 : -54 ≤ e := by
    by_contra hc
    have h4 : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast h2
    have h5 : (2 : ℝ) ^ e ≤ 2 ^ (-55 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [h1, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity)] at h
    have h6 := mul_lt_mul_of_pos_right h4 (show (0 : ℝ) < 2 ^ e by positivity)
    have h7 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    norm_num at h6 h7
    linarith only [h, h6, h7]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = e + 54 := ⟨(e + 54).toNat, by omega⟩
  refine ⟨m * 2 ^ n, ?_⟩
  rw [h1, show e = (n : ℤ) + -54 by omega, zpow_add₀ (by norm_num), zpow_natCast]
  push_cast; ring

theorem sin_pi_lower {v : ℝ} (hv : F64.OnGrid v) (h : ∀ n : ℤ, v ≠ n) :
    min (2 * |v|) (2 ^ (-53 : ℤ)) ≤ |Real.sin (Real.pi * v)| := by
  refine le_trans ?_ (sin_pi_ge v)
  by_cases h1 : |v| < 1 / 2
  · have : round v = 0 := by
      rw [round_eq_zero_iff]
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      exact ⟨by linarith only [h2], h3⟩
    rw [this, Int.cast_zero, sub_zero]; exact min_le_left _ _
  · obtain ⟨k, hk⟩ := grid54 hv (le_trans (by norm_num) (not_lt.1 h1))
    refine (min_le_right _ _).trans ?_
    have := dist_ge hk h
    norm_num at this ⊢; linarith only [this]

theorem cos_pi_lower {v : ℝ} (hv : F64.OnGrid v) (h : ∀ n : ℤ, v ≠ n + 1 / 2) :
    (2 : ℝ) ^ (-53 : ℤ) ≤ |Real.cos (Real.pi * v)| := by
  by_cases h1 : |v| < 1 / 4
  · have hp := Real.pi_lt_d2
    have hp0 := Real.pi_pos
    have h2 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * v)
    have h3 : |Real.pi * v| ≤ 3.15 * (1 / 4) := by
      rw [abs_mul, abs_of_pos hp0]
      exact mul_le_mul hp.le h1.le (abs_nonneg _) (by norm_num)
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    refine le_trans ?_ (h2.trans (le_abs_self _))
    norm_num at h4 ⊢; linarith only [h4]
  · obtain ⟨k, hk⟩ := grid54 hv (not_lt.1 h1)
    have h2 : Real.cos (Real.pi * v) = Real.sin (Real.pi * (v + 1 / 2)) := by
      rw [mul_add, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    rw [h2]
    refine le_trans ?_ (sin_pi_ge _)
    have := dist_ge (w := v + 1 / 2) (k := k + 2 ^ 53)
      (by rw [hk]; push_cast; norm_num; ring) (fun n hn => h (n - 1) (by
        push_cast; linarith only [hn]))
    norm_num at this ⊢; linarith only [this]

section

variable {f : Binary64 → Binary64} {v : Binary64}

theorem sin_pi_int (n : ℤ) : Real.sin (Real.pi * n) = 0 := by
  rw [mul_comm]; exact Real.sin_int_mul_pi n

theorem cos_pi_half (n : ℤ) : Real.cos (Real.pi * (n + 1 / 2)) = 0 := by
  rw [show Real.pi * ((n : ℝ) + 1 / 2) = n * Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
    Real.sin_int_mul_pi, neg_zero]

/-- The zero of `sinpi` at an integer has the sign of `v`. -/
theorem sinpi_int (h : Mathri.Pi.SinPiSpec64 f none) (hv : Fin64 v) {n : ℤ} (hn : val v = n) :
    f v = ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf64 v) := by
  rw [← h.2.1 v hv n hn, ExecFloat.Binary.ofNatBits_toNatBits]

theorem zeroOf64_cases (v : Binary64) :
    (ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf64 v) : Binary64) = zero64 ∨
      (ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf64 v) : Binary64) = nzero64 := by
  have h2 := F64.toNatBits_lt64 v
  unfold Mathri.Pi.zeroOf64
  rcases (by omega : ExecFloat.Binary.toNatBits v / 2 ^ 63 = 0 ∨
    ExecFloat.Binary.toNatBits v / 2 ^ 63 = 1) with h | h <;> rw [h]
  · left; rfl
  · right; rfl

theorem zeros : (Fin64 zero64 ∧ val zero64 = 0) ∧ (Fin64 nzero64 ∧ val nzero64 = 0) := by
  have h1 : Fin64 zero64 := by decide
  have h2 : Fin64 nzero64 := by decide
  exact ⟨⟨h1, (F64.val_word_sign _ h1).2.2.2 (by decide)⟩,
    ⟨h2, (F64.val_word_sign _ h2).2.2.2 (by decide)⟩⟩

theorem zero_of_cases {z : Binary64} (h : z = zero64 ∨ z = nzero64) : Fin64 z ∧ val z = 0 := by
  rcases h with rfl | rfl
  · exact zeros.1
  · exact zeros.2

/-- `sinpi v = v` at `v = ±0`. -/
theorem sinpi_zero (h : Mathri.Pi.SinPiSpec64 f none) (hv : Fin64 v) (h0 : val v = 0) : f v = v := by
  rw [sinpi_int h hv (n := 0) (by rw [h0, Int.cast_zero])]
  rcases eq_zero64 hv h0 with rfl | rfl <;> decide

theorem rel_sinpi (h : Mathri.Pi.SinPiSpec64 f none) (hv : Fin64 v)
    (h0 : val v = 0 ∨ (2 : ℝ) ^ (-1023 : ℤ) ≤ |val v|) :
    Rel (f v) (Real.sin (Real.pi * val v)) uu := by
  by_cases hi : ∃ n : ℤ, val v = n
  · obtain ⟨n, hn⟩ := hi
    obtain ⟨h1, h2⟩ := zero_of_cases (zeroOf64_cases v)
    rw [sinpi_int h hv hn, hn, sin_pi_int]
    exact ⟨h1, by rw [h2]; simp⟩
  · push Not at hi
    refine .of_rn (h.1 v hv hi) (.inr (le_trans (le_min ?_ ?_) (sin_pi_lower (F64.onGrid_val hv) hi)))
    · have := h0.resolve_left (fun h => hi 0 (by rw [h, Int.cast_zero]))
      rw [show (-1022 : ℤ) = 1 + -1023 by norm_num, zpow_add₀ (by norm_num), zpow_one]
      linarith only [this]
    · exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem rel_cospi (h : Mathri.Pi.CosPiSpec64 f none) (hv : Fin64 v) :
    Rel (f v) (Real.cos (Real.pi * val v)) uu := by
  by_cases hi : ∃ n : ℤ, val v = n + 1 / 2
  · obtain ⟨n, hn⟩ := hi
    have h1 : f v = zero64 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (f v), h.2.1 v hv n hn]; rfl
    rw [h1, hn, cos_pi_half]
    exact ⟨zeros.1.1, by rw [zeros.1.2]; simp⟩
  · push Not at hi
    exact .of_rn (h.1 v hv hi) (.inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans
      (cos_pi_lower (F64.onGrid_val hv) hi)))

end

/-- An approximation of a positive value is positive. -/
theorem rel_pos {w : Binary64} {r k : ℝ} (h : Rel w r k) (hk : k < 1) (h0 : 0 < r) : 0 < val w := by
  have h1 := (abs_le.1 h.2).1
  rw [abs_of_pos h0] at h1
  have := mul_lt_mul_of_pos_right hk h0
  linarith only [h1, this]

/-- `π(x + iy)`, by parts. -/
theorem pi_mk (x y : ℝ) : (Real.pi : ℂ) * ⟨x, y⟩ = ⟨Real.pi * x, Real.pi * y⟩ := by
  apply Complex.ext <;> simp

/-! ## Constants and cuts -/

/-- `a` cut to `[n, m]`, given by their words. -/
def clampE {Γ : List IR.Ty} (m n : Nat) (a : IR.Exp Γ .f64) : IR.Exp Γ .f64 :=
  .let_ "w" a (.ite (.lt64 (.f64 m) (v# 0)) (.f64 m) (.ite (.lt64 (v# 0) (.f64 n)) (.f64 n) (v# 0)))

def clampF (m n a : Binary64) : Binary64 := if m < a then m else if a < n then n else a

theorem clampE_eval {Γ : List IR.Ty} (m n : Nat) (a : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    (clampE m n a).eval ρ =
      clampF (ExecFloat.Binary.ofNatBits m) (ExecFloat.Binary.ofNatBits n) (a.eval ρ) := by
  show (if decide _ = true then _ else if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]
  rfl

/-- The cut keeps `|a| ≤ M`, and gives `±M` with the sign of `a` beyond. -/
theorem clampF_spec {m n a : Binary64} {M : ℝ} (hM : 0 < M) (hm : Fin64 m ∧ val m = M)
    (hn : Fin64 n ∧ val n = -M) (ha : Fin64 a) :
    Fin64 (clampF m n a) ∧ |val (clampF m n a)| ≤ M ∧
      (val (clampF m n a) = val a ∨
        (|val (clampF m n a)| = M ∧ M < |val a| ∧ 0 < val (clampF m n a) * val a)) := by
  obtain ⟨f1, v1⟩ := hm
  obtain ⟨f2, v2⟩ := hn
  unfold clampF
  split_ifs with h1 h2
  · rw [F64.lt_iff f1 ha, v1] at h1
    rw [v1, abs_of_pos hM]
    exact ⟨f1, le_rfl, .inr ⟨rfl, h1.trans_le (le_abs_self _), mul_pos hM (hM.trans h1)⟩⟩
  · rw [F64.lt_iff ha f2, v2] at h2
    rw [v2, abs_neg, abs_of_pos hM]
    exact ⟨f2, le_rfl, .inr ⟨rfl, lt_of_lt_of_le (by linarith only [h2]) (neg_le_abs _),
      mul_pos_of_neg_of_neg (by linarith only [hM]) (by linarith only [h2, hM])⟩⟩
  · rw [F64.lt_iff f1 ha, v1] at h1
    rw [F64.lt_iff ha f2, v2] at h2
    exact ⟨ha, abs_le.2 ⟨not_lt.1 h2, not_lt.1 h1⟩, .inl rfl⟩

/-- `a·b`, but `a` where it is a zero. -/
def zmulE {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) : IR.Exp Γ .f64 := .ite (IR.isZero64E a) a (.mul64 b a)

/-- `π` rounded. -/
def piH : Binary64 := ExecFloat.Binary.ofNatBits 0x400921fb54442d18

theorem piH_spec : Fin64 piH ∧ val piH = 884279719003555 / 281474976710656 := by
  have := F64.of_decodes (w := 0x400921fb54442d18) (q := 884279719003555 / 281474976710656)
    (by decide +kernel)
  exact ⟨this.1, by rw [piH, this.2]; norm_num⟩

theorem rel_piH : Rel piH Real.pi uu := by
  refine ⟨piH_spec.1, ?_⟩
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [piH_spec.2, uu_eq, abs_of_pos Real.pi_pos, abs_le]
  norm_num at h1 h2 ⊢
  constructor <;> linarith only [h1, h2]

theorem val_rel_zero {a : Binary64} {k : ℝ} (h : Rel a 0 k) : val a = 0 := by
  have := h.2; rw [abs_zero, mul_zero, sub_zero] at this
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

/-- A finite value times a zero is a zero. -/
theorem mul_zero' {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : val b = 0) :
    Fin64 (a * b) ∧ val (a * b) = 0 := by
  have h : val a * val b = 0 := by rw [h0, mul_zero]
  have f := F64.mul_fin ha hb (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [F64.mul_exact f (by rw [h]; exact F64.onGrid_zero), h]⟩

/-! ## Hyperbolic functions at a perturbed argument -/

/-- `0 ≤ cosh d - 1 ≤ d²` and `|sinh d - d| ≤ d²` for `|d| ≤ 1`. -/
theorem hyp_small {d : ℝ} (hd : |d| ≤ 1) :
    0 ≤ Real.cosh d - 1 ∧ Real.cosh d - 1 ≤ d ^ 2 ∧ |Real.sinh d - d| ≤ d ^ 2 := by
  have h1 := Real.one_le_cosh d
  obtain ⟨a1, a2⟩ := abs_le.1 (Real.abs_exp_sub_one_sub_id_le hd)
  obtain ⟨b1, b2⟩ := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -d) (by rwa [abs_neg]))
  rw [neg_sq] at b1 b2
  rw [abs_le, Real.cosh_eq, Real.sinh_eq] at *
  exact ⟨by linarith only [h1], by linarith only [a2, b2],
    by linarith only [a1, a2, b1, b2], by linarith only [a1, a2, b1, b2]⟩

/-- **The first-order correction**: `sinh` and `cosh` at `h + d` from their values at `h`. -/
theorem hyp_add {h d : ℝ} (hd : |d| ≤ 1) :
    |Real.sinh (h + d) - (Real.sinh h + Real.cosh h * d)| ≤ 2 * d ^ 2 * Real.cosh h ∧
      |Real.cosh (h + d) - (Real.cosh h + Real.sinh h * d)| ≤ 2 * d ^ 2 * Real.cosh h := by
  obtain ⟨h1, h2, h3⟩ := hyp_small hd
  have hs := abs_sinh_le_cosh h
  have hc := (Real.cosh_pos h).le
  have key : ∀ a b : ℝ, |a| ≤ Real.cosh h → |b| ≤ Real.cosh h →
      |a * (Real.cosh d - 1) + b * (Real.sinh d - d)| ≤ 2 * d ^ 2 * Real.cosh h := by
    intro a b ha hb
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 := mul_le_mul ha (show |Real.cosh d - 1| ≤ d ^ 2 by rwa [abs_of_nonneg h1])
      (abs_nonneg _) hc
    have e2 := mul_le_mul hb h3 (abs_nonneg _) hc
    linarith only [e1, e2]
  have hc' : |Real.cosh h| ≤ Real.cosh h := (abs_of_nonneg hc).le
  constructor
  · rw [Real.sinh_add]
    refine le_trans (le_of_eq (congrArg _ ?_)) (key _ _ hs hc'); ring
  · rw [Real.cosh_add]
    refine le_trans (le_of_eq (congrArg _ ?_)) (key _ _ hc' hs); ring

/-- `|h|·cosh h ≤ (1 + |h|)·|sinh h|`. -/
theorem mul_cosh_le (h : ℝ) : |h| * Real.cosh h ≤ (1 + |h|) * |Real.sinh h| := by
  rw [Real.abs_sinh, ← Real.cosh_abs]
  have h0 := abs_nonneg h
  generalize |h| = a at h0 ⊢
  have h1 := Real.self_le_sinh_iff.2 h0
  have h2 : Real.cosh a - Real.sinh a ≤ 1 := by
    rw [Real.cosh_sub_sinh]; exact Real.exp_le_one_iff.2 (by linarith only [h0])
  have := mul_le_mul_of_nonneg_left h2 h0
  linarith only [h1, this]

/-- `sinh` and `cosh` at an argument known to a relative `ε`. -/
theorem hyp_rel {T h ε : ℝ} (hT : |T| ≤ 1600) (hε0 : 0 ≤ ε) (hε : ε ≤ 2 ^ (-30 : ℤ)) (h1 : |h - T| ≤ ε * |T|) :
    |Real.sinh h - Real.sinh T| ≤ 1602 * ε * |Real.sinh T| ∧
      |Real.cosh h - Real.cosh T| ≤ 1602 * ε * |Real.cosh T| := by
  by_cases hT0 : T = 0
  · rw [hT0, abs_zero, mul_zero, sub_zero] at h1
    have : h = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
    rw [this, hT0, sub_self, sub_self, abs_zero]
    exact ⟨by positivity, by positivity⟩
  set d := h - T with hdd
  have e : h = T + d := by rw [hdd]; ring
  have hε1 : ε ≤ 1 / 2 ^ 30 := hε.trans (by norm_num)
  have h2 : |d| ≤ 1600 * ε := h1.trans (by
    have := mul_le_mul_of_nonneg_left hT hε0; linarith only [this])
  have h3 : |d| ≤ 1 / 2 ^ 19 := h2.trans (by norm_num at hε1 ⊢; linarith only [hε1])
  obtain ⟨a1, a2⟩ := hyp_add (h := T) (h3.trans (by norm_num))
  rw [← e] at a1 a2
  have hc := Real.cosh_pos T
  have h4 : 2 * d ^ 2 * Real.cosh T ≤ 1 / 2 ^ 18 * (|d| * Real.cosh T) := by
    have := mul_le_mul_of_nonneg_right h3 (mul_nonneg (abs_nonneg d) hc.le)
    rw [← sq_abs]; linarith only [this]
  have h5 : |d| * Real.cosh T ≤ ε * (1601 * |Real.sinh T|) := by
    have e1 := mul_le_mul_of_nonneg_right h1 hc.le
    have e2 := mul_le_mul_of_nonneg_left (mul_cosh_le T) hε0
    have e3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (abs_nonneg (Real.sinh T))) hε0
    linarith only [e1, e2, e3]
  have h5' : |d| * Real.cosh T ≤ 1600 * ε * Real.cosh T := mul_le_mul_of_nonneg_right h2 hc.le
  constructor
  · have h6 := abs_sub_le (Real.sinh h) (Real.sinh T + Real.cosh T * d) (Real.sinh T)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hc] at h6
    have h7 : 0 ≤ ε * |Real.sinh T| := mul_nonneg hε0 (abs_nonneg _)
    linarith only [h6, a1, h4, h5, h7]
  · have h6 := abs_sub_le (Real.cosh h) (Real.cosh T + Real.sinh T * d) (Real.cosh T)
    rw [add_sub_cancel_left, abs_mul] at h6
    have h7 : 0 ≤ ε * Real.cosh T := mul_nonneg hε0 hc.le
    have h8 := mul_le_mul_of_nonneg_right (abs_sinh_le_cosh T) (abs_nonneg d)
    rw [abs_of_pos hc]
    linarith only [h6, a2, h4, h5', h7, h8]

end Mathri.Complex.Pi
