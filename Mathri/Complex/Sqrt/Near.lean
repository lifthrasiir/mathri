/-
Nonnegative binary64 values with their relative error in units of `U`, a little above `2^-53`, and
their range (`Nr`): every operation adds one unit, the second-order terms included; and the calls of
`hypot`, `asinh` and `atan2` that the square roots and the inverse functions make.
-/
module

public import Mathri.Complex.Err
public import Mathri.Complex.Sqrt.Real
public import Mathri.Asinh.Spec
public import Mathri.Atan2.Spec
import Mathri.F64.Exact
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.Real.Atan
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Mathri.Real (atan2R)

/-- The unit of the relative errors: `2^-53 (1 + 2^-20)`. -/
noncomputable def U : ℝ := 1048577 / 2 ^ 73

/-- A real is `0` or its magnitude in `[2^-b, 2^b]`. -/
def Rg (b : ℕ) (r : ℝ) : Prop := r = 0 ∨ (1 / 2 ^ b ≤ |r| ∧ |r| ≤ 2 ^ b)

theorem Rg.mono {b c : ℕ} {r : ℝ} (h : Rg b r) (hbc : b ≤ c) : Rg c r := by
  have h1 : (2 : ℝ) ^ b ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hbc
  rcases h with h | ⟨h2, h3⟩
  · exact .inl h
  · exact .inr ⟨(one_div_le_one_div_of_le (by positivity) h1).trans h2, h3.trans h1⟩

theorem Rg.nml {b : ℕ} {r : ℝ} (h : Rg b r) (hb : b ≤ 1000) : r = 0 ∨ Nml r := by
  rcases h.mono hb with h | ⟨h2, h3⟩
  · exact .inl h
  · refine .inr ⟨le_trans ?_ h2, h3.trans ?_⟩
    · rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem Rg.le {b : ℕ} {r : ℝ} (h : Rg b r) : |r| ≤ 2 ^ b := by
  rcases h with rfl | h
  · rw [abs_zero]; positivity
  · exact h.2

theorem Rg.abs {b : ℕ} {r : ℝ} (h : Rg b r) : Rg b |r| := by
  rcases h with rfl | h
  · exact .inl abs_zero
  · exact .inr (by rwa [abs_abs])

theorem Rg.mul {b c : ℕ} {r s : ℝ} (h : Rg b r) (h' : Rg c s) : Rg (b + c) (r * s) := by
  rcases h with rfl | h
  · exact .inl (zero_mul _)
  rcases h' with rfl | h'
  · exact .inl (mul_zero _)
  refine .inr ?_
  rw [abs_mul, pow_add, ← one_div_mul_one_div]
  exact ⟨mul_le_mul h.1 h'.1 (by positivity) (abs_nonneg _),
    mul_le_mul h.2 h'.2 (abs_nonneg _) (by positivity)⟩

theorem Rg.inv {b : ℕ} {r : ℝ} (h : Rg b r) : Rg b r⁻¹ := by
  rcases h with rfl | h
  · exact .inl inv_zero
  · have h0 : 0 < |r| := lt_of_lt_of_le (by positivity) h.1
    refine .inr ?_
    rw [abs_inv]
    constructor
    · rw [one_div]; exact inv_anti₀ h0 h.2
    · have := inv_anti₀ (by positivity) h.1
      rwa [one_div, inv_inv] at this

theorem Rg.div {b c : ℕ} {r s : ℝ} (h : Rg b r) (h' : Rg c s) : Rg (b + c) (r / s) := by
  rw [div_eq_mul_inv]; exact h.mul h'.inv

theorem Rg.add {b : ℕ} {r s : ℝ} (h : Rg b r) (h' : Rg b s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rg (b + 1) (r + s) := by
  have hu : |r + s| ≤ 2 ^ (b + 1) := by
    have := abs_add_le r s
    rw [pow_succ]; linarith only [this, h.le, h'.le]
  have hl : (1 : ℝ) / 2 ^ (b + 1) ≤ 1 / 2 ^ b :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  rcases h with rfl | h
  · rcases h' with rfl | h'
    · exact .inl (add_zero _)
    · refine .inr ⟨hl.trans ?_, hu⟩; rw [zero_add]; exact h'.1
  · refine .inr ⟨(hl.trans h.1).trans ?_, hu⟩
    rw [abs_of_nonneg hr, abs_of_nonneg (add_nonneg hr hs)]; linarith only [hs]

theorem Rg.sqrt {b : ℕ} {r : ℝ} (h : Rg b r) (hr : 0 ≤ r) : Rg b (√r) := by
  rcases h with rfl | h
  · exact .inl Real.sqrt_zero
  rw [abs_of_nonneg hr] at h
  have h1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) / 2 ^ b ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  refine .inr ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg r)]
  constructor
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ h.1)
    rw [sq]; exact mul_le_of_le_one_right (by positivity) h2
  · refine Real.sqrt_le_iff.2 ⟨by positivity, h.2.trans ?_⟩
    rw [sq]; exact le_mul_of_one_le_right (by positivity) h1

/-- `w` is finite, within `n` units of the nonnegative `r`, which is `0` or in `[2^-b, 2^b]`. -/
structure Nr (n b : ℕ) (w : Binary64) (r : ℝ) : Prop where
  rel : Rel w r (n * U)
  nn : 0 ≤ r
  rg : Rg b r

theorem U_pos : 0 < U := by unfold U; norm_num

theorem nU_le {n : ℕ} (hn : n ≤ 1000) : 0 ≤ (n : ℝ) * U ∧ (n : ℝ) * U ≤ 1 / 2 ^ 42 := by
  have h : (n : ℝ) ≤ 1000 := by exact_mod_cast hn
  refine ⟨by have := U_pos; positivity, ?_⟩
  unfold U; linarith only [h]

/-- One rounding on top of an error of at most `n + 2^-30` units. -/
theorem unit_step {n : ℕ} {k : ℝ} (hn : n ≤ 1000) (hk : k ≤ n * U + 1 / 2 ^ 80) :
    k + 2 ^ (-53 : ℤ) * (1 + k) ≤ (n + 1 : ℕ) * U := by
  have h : (n : ℝ) ≤ 1000 := by exact_mod_cast hn
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  push_cast
  unfold U at *
  linarith only [h, hk]

variable {n m b c : ℕ} {v w : Binary64} {r s : ℝ}

theorem Nr.mono (h : Nr n b v r) (hn : n ≤ m) (hb : b ≤ c) : Nr m c v r :=
  ⟨h.rel.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) U_pos.le), h.nn, h.rg.mono hb⟩

theorem Nr.zero (h : Nr n b v r) (hr : r = 0) : val v = 0 := by
  have := h.rel.2; rw [hr] at this; simpa using this

/-- The sign of a value within a small relative error. -/
theorem rel_pos {k : ℝ} (h : Rel v r k) (hk : k < 1) : (0 < val v ↔ 0 < r) ∧ (val v < 0 ↔ r < 0) := by
  have h1 := abs_le.1 h.2
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [abs_of_neg hr] at h1
    have : val v < 0 := by nlinarith only [h1.2, hr, hk]
    exact ⟨⟨fun h => absurd h (not_lt.2 this.le), fun h => absurd h (not_lt.2 hr.le)⟩,
      ⟨fun _ => hr, fun _ => this⟩⟩
  · have : val v = 0 := by have := h.2; simpa using this
    rw [this]; simp
  · rw [abs_of_pos hr] at h1
    have : 0 < val v := by nlinarith only [h1.1, hr, hk]
    exact ⟨⟨fun _ => hr, fun _ => this⟩,
      ⟨fun h => absurd h (not_lt.2 this.le), fun h => absurd h (not_lt.2 hr.le)⟩⟩

theorem Nr.pos_iff (h : Nr n b v r) (hn : n ≤ 1000) : 0 < val v ↔ 0 < r :=
  (rel_pos h.rel ((nU_le hn).2.trans_lt (by norm_num))).1

theorem Nr.val_nn (h : Nr n b v r) (hn : n ≤ 1000) : 0 ≤ val v := by
  by_contra hc
  exact absurd ((rel_pos h.rel ((nU_le hn).2.trans_lt (by norm_num))).2.1 (not_le.1 hc))
    (not_lt.2 h.nn)

theorem prod_small (hn : n ≤ 1000) (hm : m ≤ 1000) : (n * U) * (m * U) ≤ 1 / 2 ^ 84 := by
  obtain ⟨a1, a2⟩ := nU_le hn
  obtain ⟨b1, b2⟩ := nU_le hm
  calc (n * U) * (m * U) ≤ 1 / 2 ^ 42 * (1 / 2 ^ 42) := mul_le_mul a2 b2 b1 (by positivity)
    _ = _ := by norm_num

theorem Nr.mul (h : Nr n b v r) (h' : Nr m c w s) (hn : n + m ≤ 1000) (hb : b + c ≤ 1000) :
    Nr (n + m + 1) (b + c) (v * w) (r * s) := by
  have hn1 : n ≤ 1000 := by omega
  have hm1 : m ≤ 1000 := by omega
  have p := prod_small hn1 hm1
  have q := (nU_le hn).2
  push_cast at q
  refine ⟨h.rel.mul h'.rel (nU_le hn1).1 (by linarith only [p, q])
    ((h.rg.mul h'.rg).nml hb) (unit_step hn ?_), mul_nonneg h.nn h'.nn, h.rg.mul h'.rg⟩
  push_cast; linarith only [p]

theorem Nr.div (h : Nr n b v r) (h' : Nr m c w s) (hs : s ≠ 0) (hn : n + m ≤ 1000)
    (hb : b + c ≤ 1000) : Nr (n + m + 1) (b + c) (v / w) (r / s) := by
  have hn1 : n ≤ 1000 := by omega
  have hm1 : m ≤ 1000 := by omega
  obtain ⟨a1, a2⟩ := nU_le hn1
  obtain ⟨b1, b2⟩ := nU_le hm1
  have q := nU_le hn
  push_cast at q
  have hk : (n * U + m * U) / (1 - m * U) ≤ (n + m : ℕ) * U + 1 / 2 ^ 80 := by
    rw [div_le_iff₀ (by linarith only [b2])]
    push_cast
    have := mul_le_mul q.2 b2 b1 (by positivity)
    nlinarith only [this, b2, q.1]
  refine ⟨h.rel.div h'.rel hs (by linarith only [b2]) (hk.trans ?_)
    ((h.rg.div h'.rg).nml hb) (unit_step hn hk), div_nonneg h.nn h'.nn, h.rg.div h'.rg⟩
  push_cast; linarith only [q.2]

theorem Nr.add (h : Nr n b v r) (h' : Nr n b w s) (hn : n ≤ 1000) (hb : b + 1 ≤ 1000) :
    Nr (n + 1) (b + 1) (v + w) (r + s) := by
  have a2 := (nU_le hn).2
  exact ⟨h.rel.add h'.rel (mul_nonneg h.nn h'.nn) (a2.trans (by norm_num))
    ((h.rg.add h'.rg h.nn h'.nn).nml hb) (unit_step hn (by linarith)), add_nonneg h.nn h'.nn,
    h.rg.add h'.rg h.nn h'.nn⟩

theorem Nr.sqrt (h : Nr n b v r) (hn : n ≤ 1000) (hb : b ≤ 1000) :
    Nr (n + 1) b (ExecFloat.Binary.sqrt v) (√r) := by
  have a2 := (nU_le hn).2
  exact ⟨h.rel.sqrt h.nn (a2.trans (by norm_num)) ((h.rg.sqrt h.nn).nml hb)
    (unit_step hn (by linarith)), Real.sqrt_nonneg _, h.rg.sqrt h.nn⟩

/-- Halving, or any factor that is an exact power of two. -/
theorem half_spec : Nr 0 1 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) (1 / 2) := by
  have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  refine ⟨⟨this.1, ?_⟩, by norm_num, .inr ?_⟩
  · rw [this.2]; push_cast; norm_num
  · rw [abs_of_pos (by norm_num)]; norm_num

/-! ## `hypot` -/

theorem norm_mono {a b c d : ℝ} (h1 : |a| ≤ |c|) (h2 : |b| ≤ |d|) :
    Hypot.norm a b ≤ Hypot.norm c d :=
  Real.sqrt_le_sqrt (add_le_add (sq_le_sq.2 h1) (sq_le_sq.2 h2))

theorem norm_scale {k : ℝ} (hk : 0 ≤ k) (a b : ℝ) :
    Hypot.norm (k * a) (k * b) = k * Hypot.norm a b := by
  unfold Hypot.norm
  rw [show (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

/-- The norm of two values with small relative errors. -/
theorem norm_rel {a b x y k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 1) (h1 : |a - x| ≤ k * |x|)
    (h2 : |b - y| ≤ k * |y|) : |Hypot.norm a b - Hypot.norm x y| ≤ k * |Hypot.norm x y| := by
  have up : ∀ {a x : ℝ}, |a - x| ≤ k * |x| → |a| ≤ |(1 + k) * x| := fun {a x} h => by
    rw [abs_mul, abs_of_nonneg (by linarith only [hk0] : (0 : ℝ) ≤ 1 + k)]
    linarith only [abs_sub_abs_le_abs_sub a x, h]
  have lo : ∀ {a x : ℝ}, |a - x| ≤ k * |x| → |(1 - k) * x| ≤ |a| := fun {a x} h => by
    rw [abs_mul, abs_of_nonneg (by linarith only [hk] : (0 : ℝ) ≤ 1 - k)]
    have := abs_sub_abs_le_abs_sub x a
    rw [abs_sub_comm] at this
    linarith only [this, h]
  have h3 := norm_mono (up h1) (up h2)
  have h4 := norm_mono (lo h1) (lo h2)
  rw [norm_scale (by linarith only [hk0])] at h3
  rw [norm_scale (by linarith only [hk])] at h4
  rw [abs_of_nonneg (norm_nonneg' x y), abs_le]
  constructor <;> linarith only [h3, h4]

theorem Rg.norm {x y : ℝ} (hx : Rg b x) (hy : Rg b y) : Rg (b + 1) (Hypot.norm x y) := by
  have h1 := abs_le_norm x y
  have h2 := abs_le_norm' x y
  have h0 := norm_nonneg' x y
  have hl : (1 : ℝ) / 2 ^ (b + 1) ≤ 1 / 2 ^ b :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hu : |Hypot.norm x y| ≤ 2 ^ (b + 1) := by
    rw [abs_of_nonneg h0]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 := sq_le_sq' (by linarith only [hx.le, abs_nonneg x]) hx.le
    have h4 := sq_le_sq' (by linarith only [hy.le, abs_nonneg y]) hy.le
    rw [sq_abs] at h3 h4
    have : (0 : ℝ) ≤ (2 ^ b) ^ 2 := by positivity
    rw [pow_succ (2 : ℝ) b, mul_pow]; linarith only [h3, h4, this]
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · left; unfold Hypot.norm; simp
    · right; rw [abs_of_nonneg h0] at hu ⊢; exact ⟨(hl.trans hy.1).trans h2, hu⟩
  · right; rw [abs_of_nonneg h0] at hu ⊢; exact ⟨(hl.trans hx.1).trans h1, hu⟩

/-- `RN` of a value within `n` units: one unit more. -/
theorem Nr.of_rn {z : ℝ} (hw : |z| ≤ 2 ^ (1023 : ℤ) → Fin64 w ∧
      val w = Formats.BinaryInterchange.Model.roundAt F64.fmt z)
    (hz : |z - r| ≤ n * U * |r|) (hr : 0 ≤ r) (hg : Rg b r) (hn : n ≤ 1000) (hb : b ≤ 1000) :
    Nr (n + 1) b w r := by
  have a2 := (nU_le hn).2
  exact ⟨.of_op (a2.trans (by norm_num)) hz (hg.nml hb) hw (unit_step hn (by linarith)), hr, hg⟩

theorem hypot_near {f : Binary64 → Binary64 → Binary64} (hf : Hypot.HypotSpec64CR f) {x y : ℝ}
    (hx : Rel v x (n * U)) (hy : Rel w y (n * U)) (gx : Rg b x) (gy : Rg b y)
    (hn : n ≤ 1000) (hb : b + 1 ≤ 1000) : Nr (n + 1) (b + 1) (f v w) (Hypot.norm x y) := by
  obtain ⟨a1, a2⟩ := nU_le hn
  refine .of_rn (fun h => hf.1 v w hx.1 hy.1 ?_) (norm_rel a1 (a2.trans (by norm_num)) hx.2 hy.2)
    (norm_nonneg' _ _) (gx.norm gy) hn hb
  rw [abs_of_nonneg (norm_nonneg' _ _)] at h
  refine h.trans_lt ?_
  have h1 : (2 : ℝ) ^ 970 < 2 ^ 1023 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_ofNat 2 1023, F64.ovf64_def,
    show (2 : ℝ) ^ 1024 = 2 ^ 1023 * 2 from pow_succ 2 1023]
  generalize (2 : ℝ) ^ 1023 = p at *
  generalize (2 : ℝ) ^ 970 = q at *
  linarith only [h1]

/-! ## `arsinh` and `arctan`: concave from 0 -/

/-- A concave function through the origin does not increase a relative error. -/
theorem concave_rel {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) f) (h0 : f 0 = 0)
    (hm : Monotone f) {t z k : ℝ} (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk : k ≤ 1)
    (hz : |z - t| ≤ k * |t|) : |f z - f t| ≤ k * |f t| := by
  have hft : 0 ≤ f t := h0 ▸ hm ht
  have key : ∀ {x l : ℝ}, 0 ≤ x → 0 ≤ l → l ≤ 1 → l * f x ≤ f (l * x) := fun {x l} hx h1 h2 => by
    have := hc.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx)
      (show 0 ≤ 1 - l by linarith only [h2]) h1 (by ring)
    simpa [h0] using this
  rw [abs_of_nonneg ht, abs_le] at hz
  rw [abs_of_nonneg hft, abs_le]
  constructor
  · have h1 := key ht (show 0 ≤ 1 - k by linarith only [hk]) (by linarith only [hk0])
    have h2 := hm (show (1 - k) * t ≤ z by linarith only [hz.1])
    linarith only [h1, h2]
  · have h1 := key (x := (1 + k) * t) (l := 1 / (1 + k)) (by positivity) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith only [hk0])
    have h2 := hm (show z ≤ (1 + k) * t by linarith only [hz.2])
    rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul, one_div_mul_eq_div,
      div_le_iff₀ (by positivity)] at h1
    linarith only [h1, h2]

theorem arctan_concave : ConcaveOn ℝ (Set.Ici 0) Real.arctan := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn ?_
  rw [interior_Ici, Real.deriv_arctan]
  intro a ha b _ hab
  have ha : 0 < a := ha
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem arsinh_concave : ConcaveOn ℝ (Set.Ici 0) Real.arsinh := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Real.continuous_arsinh.continuousOn
    Real.differentiable_arsinh.differentiableOn ?_
  rw [interior_Ici]
  intro a ha b _ hab
  have ha : 0 < a := ha
  rw [(Real.hasDerivAt_arsinh a).deriv, (Real.hasDerivAt_arsinh b).deriv]
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by gcongr))

/-- The range of a concave function through the origin that is at least `1/2` at `1`. -/
theorem concave_rg {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) f) (h0 : f 0 = 0) (hm : Monotone f)
    (h1 : 1 / 2 ≤ f 1) {t : ℝ} (ht : 0 ≤ t) (hu : f t ≤ 2 * t) (g : Rg b t) :
    Rg (b + 1) (f t) := by
  have hft : 0 ≤ f t := h0 ▸ hm ht
  have hle := g.le
  rcases g with rfl | g
  · exact .inl h0
  right
  rw [abs_of_nonneg ht] at g hle
  rw [abs_of_nonneg hft, pow_succ]
  constructor
  · have hp : (1 : ℝ) / (2 ^ b * 2) = 1 / 2 ^ b * (1 / 2) := (one_div_mul_one_div _ _).symm
    rw [hp]
    rcases le_total t 1 with h | h
    · have := hc.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one)
        (show 0 ≤ 1 - t by linarith only [h]) ht (by ring)
      simp only [smul_eq_mul, h0, mul_zero, zero_add, mul_one] at this
      exact (mul_le_mul g.1 h1 (by norm_num) ht).trans this
    · have h2 : (1 : ℝ) / 2 ^ b ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      exact (mul_le_of_le_one_left (by norm_num) h2).trans (h1.trans (hm h))
  · linarith only [hu, hle]

theorem arsinh_le_self {t : ℝ} (ht : 0 ≤ t) : Real.arsinh t ≤ t := by
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
  exact Real.self_le_sinh_iff.2 ht

theorem half_le_arsinh_one : 1 / 2 ≤ Real.arsinh 1 := by
  unfold Real.arsinh
  have h2 := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ 1 + √(1 + 1 ^ 2) by
      have : (1 : ℝ) ≤ √(1 + 1 ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
      linarith only [this])
  exact le_trans (le_of_lt (lt_trans (by norm_num) h2)) this

theorem asinh_near {f : Binary64 → Binary64} (hf : Asinh.AsinhSpec64CR f) (h : Nr n b v r)
    (hn : n ≤ 1000) (hb : b + 1 ≤ 1000) : Nr (n + 1) (b + 1) (f v) (Real.arsinh r) := by
  obtain ⟨a1, a2⟩ := nU_le hn
  refine .of_rn (fun _ => hf.1 v h.rel.1) (concave_rel arsinh_concave Real.arsinh_zero
    Real.arsinh_strictMono.monotone h.nn a1 (a2.trans (by norm_num)) h.rel.2)
    (Real.arsinh_nonneg_iff.2 h.nn) (concave_rg arsinh_concave Real.arsinh_zero
      Real.arsinh_strictMono.monotone half_le_arsinh_one h.nn
      (by linarith only [arsinh_le_self h.nn, h.nn]) h.rg) hn hb

/-- `RN(π/2)`. -/
theorem pi2_near : Nr 1 1 (ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18) (Real.pi / 2) := by
  have h := F64.of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312)
    (by decide +kernel)
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hp : |Real.pi / 2| = Real.pi / 2 := abs_of_pos (by positivity)
  refine ⟨⟨h.1, ?_⟩, by positivity, .inr ?_⟩
  · rw [h.2, hp, abs_le]
    push_cast; unfold U
    constructor <;> linarith only [p1, p2]
  · rw [hp]; constructor <;> linarith only [p1, p2]

/-- `atan2(y, x)` for `y`, `x ≥ 0` with small relative errors. -/
theorem atan2_near {f : Binary64 → Binary64 → Binary64} (hf : Atan2.Atan2Spec64CR f)
    (hy : Nr n b v r) (hx : Nr m c w s) (h0 : r ≠ 0 ∨ s ≠ 0)
    (hzy : r = 0 → v = F64.zero64) (hzx : ExecFloat.Binary.toNatBits w < 2 ^ 63)
    (hn : n + m + 1 ≤ 1000) (hb : b + c + 1 ≤ 1000) :
    Nr (n + m + 2) (b + c + 1) (f v w) (atan2R r s) := by
  have hn1 : n ≤ 1000 := by omega
  have hm1 : m ≤ 1000 := by omega
  obtain ⟨-, e1, e2, -, -⟩ := hf.2
  have hnx : ExecFloat.Binary.isNaN w = false := F64.not_nan_of_fin hx.rel.1
  by_cases hr : r = 0
  · have hv := hzy hr
    have hs : 0 < s := lt_of_le_of_ne hx.nn (Ne.symm (h0.resolve_left (not_not.2 hr)))
    have hz : atan2R r s = 0 := by unfold atan2R; simp [hr, hs]
    have : f v w = F64.zero64 := by
      have h := e1 v w hy.rel.1 (hy.zero hr) hnx
      exact (h.trans (ite_eq_right fun h' => absurd (of_decide_eq_true h') (not_le.2 hzx))).trans hv
    rw [this, hz]
    exact ⟨⟨F64.zero64_spec.1, by rw [F64.zero64_spec.2]; simp⟩, le_rfl, .inl rfl⟩
  have hr' : 0 < r := lt_of_le_of_ne hy.nn (Ne.symm hr)
  have hv' := (hy.pos_iff hn1).2 hr'
  by_cases hs : s = 0
  · have hw := hx.zero hs
    have hz : atan2R r s = Real.pi / 2 := by unfold atan2R; simp [hs, hr']
    have : f v w = ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18 := by
      have h := e2 v w hy.rel.1 hv'.ne' hx.rel.1 hw
      have hs : ExecFloat.Binary.toNatBits v < 2 ^ 63 := by
        by_contra hc
        exact absurd ((F64.val_word_sign v hy.rel.1).2.1 (not_lt.1 hc)) (not_le.2 hv')
      exact h.trans (congrArg ExecFloat.Binary.ofNatBits
        (ite_eq_right fun h' => absurd (of_decide_eq_true h') (not_le.2 hs)))
    rw [this, hz]
    exact pi2_near.mono (by omega) (by omega)
  have hs' : 0 < s := lt_of_le_of_ne hx.nn (Ne.symm hs)
  have hw' := (hx.pos_iff hm1).2 hs'
  have hz : atan2R r s = Real.arctan (r / s) := by unfold atan2R; simp [hs']
  have hz' : atan2R (val v) (val w) = Real.arctan (val v / val w) := by unfold atan2R; simp [hw']
  rw [hz]
  obtain ⟨a1, a2⟩ := nU_le hn1
  obtain ⟨b1, b2⟩ := nU_le hm1
  have q := nU_le (show n + m ≤ 1000 by omega)
  push_cast at q
  have hk : (n * U + m * U) / (1 - m * U) ≤ (n + m + 1 : ℕ) * U := by
    rw [div_le_iff₀ (by linarith only [b2])]
    push_cast
    have := mul_le_mul q.2 b2 b1 (by positivity)
    have h4 : (1 : ℝ) / 2 ^ 42 * (1 / 2 ^ 42) ≤ U / 2 := by unfold U; norm_num
    have h5 : U * (m * U) ≤ U / 2 := by nlinarith only [b2, U_pos]
    nlinarith only [this, h4, h5, q.1]
  have hd := div_rel hs (by linarith only [b2]) hy.rel.2 hx.rel.2
  have hd2 : |val v / val w - r / s| ≤ ((n + m + 1 : ℕ) * U) * |r / s| :=
    hd.2.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  obtain ⟨c1, c2⟩ := nU_le hn
  have ht : 0 ≤ r / s := by positivity
  refine .of_rn (fun _ => ?_) (concave_rel arctan_concave Real.arctan_zero
    Real.arctan_strictMono.monotone ht c1 (c2.trans (by norm_num)) hd2)
    (Real.arctan_nonneg.2 ht) (concave_rg arctan_concave Real.arctan_zero
      Real.arctan_strictMono.monotone (by rw [Real.arctan_one]; linarith only [Real.pi_gt_three])
      ht ?_ (hy.rg.div hx.rg)) hn hb
  · have := hf.1 v w hy.rel.1 hx.rel.1 hv'.ne' hw'.ne'
    rwa [hz'] at this
  · have := Mathri.Real.abs_arctan_le (r / s)
    rw [abs_of_nonneg ht] at this
    linarith only [le_abs_self (Real.arctan (r / s)), this, ht]

end Mathri.Complex
