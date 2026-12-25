/-
The magnitudes of `crootn_pe4` are near those of the root (`mags_res`): the scale, the two real roots
and the two ways of `anglesF` (`polar_close`, `tiny_close`).
-/
module

public import Mathri.Complex.Rootn.F64.PE4.Core
public import Mathri.Complex.Rootn.F64.Tiny
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Rootn.F64.PE4

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64 cvt64F)

set_option exponentiation.threshold 2000

/-! ## Constants -/

private theorem kw_of {w : Nat} {q : ℚ} {r : ℝ} (h : F64.decodes w q = true) (hq : (q : ℝ) = r) :
    Fin64 (kw w) ∧ val (kw w) = r := by
  obtain ⟨a, b⟩ := F64.of_decodes h
  exact ⟨a, b.trans hq⟩

private theorem k600 : Fin64 (kw 0x6570000000000000) ∧ val (kw 0x6570000000000000) = 2 ^ (600 : ℤ) :=
  kw_of (q := 2 ^ 600) (by decide +kernel) (by norm_num)
private theorem km600 :
    Fin64 (kw 0x1a70000000000000) ∧ val (kw 0x1a70000000000000) = 2 ^ (-600 : ℤ) :=
  kw_of (q := 1 / 2 ^ 600) (by decide +kernel) (by norm_num)
private theorem k1 : Fin64 (kw 0x3ff0000000000000) ∧ val (kw 0x3ff0000000000000) = 2 ^ (0 : ℤ) :=
  kw_of (q := 1) (by decide +kernel) (by norm_num)
private theorem k400 : Fin64 (kw 0x58f0000000000000) ∧ val (kw 0x58f0000000000000) = 2 ^ (400 : ℤ) :=
  kw_of (q := 2 ^ 400) (by decide +kernel) (by norm_num)
private theorem km400 :
    Fin64 (kw 0x26f0000000000000) ∧ val (kw 0x26f0000000000000) = 2 ^ (-400 : ℤ) :=
  kw_of (q := 1 / 2 ^ 400) (by decide +kernel) (by norm_num)
private theorem k450 : Fin64 (kw 0x5c10000000000000) ∧ val (kw 0x5c10000000000000) = 2 ^ (450 : ℤ) :=
  kw_of (q := 2 ^ 450) (by decide +kernel) (by norm_num)
private theorem km450 :
    Fin64 (kw 0x23d0000000000000) ∧ val (kw 0x23d0000000000000) = 2 ^ (-450 : ℤ) :=
  kw_of (q := 1 / 2 ^ 450) (by decide +kernel) (by norm_num)
private theorem km350 :
    Fin64 (kw 0x2a10000000000000) ∧ val (kw 0x2a10000000000000) = 2 ^ (-350 : ℤ) :=
  kw_of (q := 1 / 2 ^ 350) (by decide +kernel) (by norm_num)
private theorem km800 :
    Fin64 (kw 0x0df0000000000000) ∧ val (kw 0x0df0000000000000) = 2 ^ (-800 : ℤ) :=
  kw_of (q := 1 / 2 ^ 800) (by decide +kernel) (by norm_num)

private theorem kw_zero : Fin64 (kw 0) ∧ val (kw 0) = 0 :=
  kw_of (q := 0) (by decide +kernel) (by norm_num)

/-! ## The scale -/

private theorem scale_spec {m : Binary64} {N : ℝ} (fm : Fin64 m) (h0 : 0 < val m) (h1 : val m ≤ N)
    (h2 : N ≤ 2 * val m) : ∃ k : ℤ, (0 ≤ k ∨ k = -600) ∧
      (Fin64 (scaleF m 0x1a70000000000000 0x6570000000000000 0x3ff0000000000000) ∧
        val (scaleF m 0x1a70000000000000 0x6570000000000000 0x3ff0000000000000) = 2 ^ k) ∧
      (Fin64 (scaleF m 0x6570000000000000 0x1a70000000000000 0x3ff0000000000000) ∧
        val (scaleF m 0x6570000000000000 0x1a70000000000000 0x3ff0000000000000) = 2 ^ (-k)) ∧
      1 / 2 ^ 474 ≤ N * 2 ^ k ∧ N * 2 ^ k ≤ 2 ^ 425 ∧
      (1 : ℝ) / 2 ^ 600 ≤ 2 ^ (-k) ∧ (2 : ℝ) ^ (-k) ≤ 2 ^ 600 := by
  have hM := val_lt_1024 fm
  have hL := val_lower64 fm h0.ne'
  rw [abs_of_pos h0] at hM hL
  have lo : ∀ {k : ℤ} {t : ℝ}, t ≤ val m → 1 / 2 ^ 474 ≤ t * 2 ^ k → 1 / 2 ^ 474 ≤ N * 2 ^ k :=
    fun h h' => h'.trans (mul_le_mul_of_nonneg_right (h.trans h1) (by positivity))
  have hi : ∀ {k : ℤ} {t : ℝ}, val m ≤ t → 2 * t * 2 ^ k ≤ 2 ^ 425 → N * 2 ^ k ≤ 2 ^ 425 :=
    fun h h' => (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h (by norm_num)))
      (by positivity)).trans h'
  unfold scaleF
  by_cases c1 : kw 0x58f0000000000000 < m
  · have c1' := (F64.lt_iff k400.1 fm).1 c1
    rw [k400.2] at c1'
    refine ⟨-600, .inr rfl, ?_, ?_, lo c1'.le (by norm_num), hi hM.le (by norm_num), by norm_num,
      by norm_num⟩
    · rw [ite_eq_left c1]; exact km600
    · rw [ite_eq_left c1]; exact k600
  have c1' := not_lt.1 (fun h => c1 ((F64.lt_iff k400.1 fm).2 h))
  rw [k400.2] at c1'
  by_cases c2 : m < kw 0x26f0000000000000
  · have c2' := (F64.lt_iff fm km400.1).1 c2
    rw [km400.2] at c2'
    refine ⟨600, .inl (by norm_num), ?_, ?_, lo hL (by norm_num), hi c2'.le (by norm_num),
      by norm_num, by norm_num⟩
    · rw [ite_eq_right c1, ite_eq_left c2]; exact k600
    · rw [ite_eq_right c1, ite_eq_left c2]; exact km600
  · have c2' := not_lt.1 (fun h => c2 ((F64.lt_iff fm km400.1).2 h))
    rw [km400.2] at c2'
    refine ⟨0, .inl le_rfl, ?_, ?_, lo c2' (by norm_num), hi c1' (by norm_num), by norm_num,
      by norm_num⟩
    · rw [ite_eq_right c1, ite_eq_right c2]; exact k1
    · rw [ite_eq_right c1, ite_eq_right c2, neg_zero]; exact k1

/-- Every modulus is below `2^627` where the argument is not tiny. -/
private theorem rootR_le {x y : ℝ} {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1)
    (hl : (2 : ℝ) ^ (-626 : ℤ) ≤ Hypot.norm x y) (hu : Hypot.norm x y ≤ 2 ^ 1025) :
    rootR x y n ≤ 2 ^ 627 := by
  have hN : 0 < Hypot.norm x y := lt_of_lt_of_le (by positivity) hl
  have e : rootR x y n = Hypot.norm x y ^ ((1 : ℝ) / n) := by
    rw [Real.rpow_def_of_pos hN]; unfold rootR; rw [mul_one_div]
  rw [e]
  generalize Hypot.norm x y = N at *
  have s1 := (abs_le.1 (inv_int_range h0)).1
  rcases le_total 1 N with h | h
  · have s2 : (1 : ℝ) / n ≤ 1 / 2 := by
      rcases lt_or_gt_of_ne h0 with k | k
      · have : (n : ℝ) < 0 := by exact_mod_cast k
        exact (div_nonpos_of_nonneg_of_nonpos (by norm_num) this.le).trans (by norm_num)
      · have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        exact one_div_le_one_div_of_le (by norm_num) this
    refine (Real.rpow_le_rpow_of_exponent_le h s2).trans ?_
    rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.2 ⟨by positivity, hu.trans ?_⟩
    norm_num
  · refine (Real.rpow_le_rpow_of_exponent_ge hN h s1).trans ?_
    rw [Real.rpow_neg_one]
    refine (inv_anti₀ (by positivity) hl).trans ?_
    norm_num

section

variable (h : Hypot.CertifiedHypotCR) (a : Atan2.CertifiedAtan2CR)
  (g : _root_.Mathri.Rootn.CertifiedRootn) (s : Sin.CertifiedSin64CR)
  (c : Cos.CertifiedCos64CR)

/-- `|n|` in binary64. -/
private theorem nabs_rel {n : BitVec 64} (hn : n.toInt ≠ 0) :
    Rel (abs64F (cvt64F n)) |(n.toInt : ℝ)| uu ∧ 1 ≤ |(n.toInt : ℝ)| ∧
      |(n.toInt : ℝ)| ≤ 2 ^ 64 := by
  have h1 := BitVec.toInt_lt (x := n)
  have h2 := BitVec.le_toInt (x := n)
  have b1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have b2 : |(n.toInt : ℝ)| ≤ 2 ^ 64 := by
    rw [← Int.cast_abs]
    have : |n.toInt| ≤ 2 ^ 64 := by
      rw [abs_le]; constructor <;> push_cast at h1 h2 <;> omega
    exact_mod_cast this
  have r := Rel.of_rn (F64.cvt64_spec n) (.inr (le_trans (by norm_num) b1))
  obtain ⟨f, v⟩ := abs64F_spec r.1
  exact ⟨⟨f, by rw [v, abs_abs]; exact (abs_abs_sub_abs_le _ _).trans r.2⟩, b1, b2⟩

private theorem near_abs {r Z u e : ℝ} (hZ : 0 < Z) (hu : u ≤ 1 / 4) (h : |r - Z| ≤ u * |Z| + e) :
    r ≤ 5 / 4 * Z + e ∧ 3 / 4 * Z - e ≤ r := by
  rw [abs_of_pos hZ] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h3 := mul_le_mul_of_nonneg_right hu hZ.le
  constructor <;> linarith only [h1, h2, h3]

/-- The two ways of `anglesF`. -/
private theorem angles_res {r2 r1 N A B : Binary64} {R1 R2 ν : ℝ} (F : Facs r1 r2 N R1 R2 ν)
    (hR : (2 : ℝ) ^ (-626 : ℤ) ≤ val B → R1 * R2 ≤ 2 ^ 627) (fA : Fin64 A) (pA : Pz A)
    (hA : 0 ≤ val A) (fB : Fin64 B) (hz : ¬ (val A = 0 ∧ val B = 0))
    (hp : Complex.arg ⟨val B, val A⟩ / ν ≤ Real.pi / 3) :
    Res (anglesF a s c r2 r1 N A B).1 (R1 * Real.cos (Complex.arg ⟨val B, val A⟩ / ν) * R2) ∧
      Res (anglesF a s c r2 r1 N A B).2 (R1 * Real.sin (Complex.arg ⟨val B, val A⟩ / ν) * R2) := by
  have hBM := val_lt_1024 fB
  have p450 : (0 : ℝ) < 2 ^ (-450 : ℤ) := by positivity
  have fZ := F64.mul_fin fB km450.1 (by
    rw [km450.2, abs_mul, abs_of_pos p450]
    exact (mul_le_mul_of_nonneg_right hBM.le p450.le).trans (by norm_num))
  have vZ := F64.mul_val fZ
  rw [km450.2] at vZ
  have lZ := F64.lt_iff fA fZ
  have eZ := F64.round_err (val B * 2 ^ (-450 : ℤ))
  rw [← vZ] at eZ
  have hη : F64.η * 2 = 2 ^ (-1074 : ℤ) := by unfold F64.η; norm_num
  have hu : F64.u ≤ 1 / 4 := by unfold F64.u; norm_num
  have e450 : (2 : ℝ) ^ (-450 : ℤ) * 2 ^ (450 : ℤ) = 1 := by norm_num
  unfold anglesF
  by_cases ht : A < B * kw 0x23d0000000000000
  · rw [ite_eq_left ht]
    have ht := lZ.1 ht
    have hZ : val A < val B * 2 ^ (-450 : ℤ) := by
      by_contra h'
      have := F64.rn_le (F64.onGrid_val fA) (not_lt.1 h')
      rw [← vZ] at this
      exact absurd ht (not_lt.2 this)
    have hB0 : 0 < val B := pos_of_mul_pos_left (hA.trans_lt hZ) p450.le
    have hZ0 : 0 < val B * 2 ^ (-450 : ℤ) := mul_pos hB0 p450
    have hAB : val A * 2 ^ (450 : ℤ) < val B := by
      have := mul_lt_mul_of_pos_right hZ (by positivity : (0 : ℝ) < 2 ^ (450 : ℤ))
      rwa [mul_assoc, e450, mul_one] at this
    have hB : (2 : ℝ) ^ (-626 : ℤ) ≤ val B := by
      have h1 := val_lower64 fZ (hA.trans_lt ht).ne'
      rw [abs_of_pos (hA.trans_lt ht)] at h1
      have h2 := (near_abs hZ0 hu eZ).1
      have h4 : (2 : ℝ) ^ (-1076 : ℤ) ≤ val B * 2 ^ (-450 : ℤ) := by
        rw [show (-1076 : ℤ) = -2 + -1074 by norm_num, zpow_add₀ (by norm_num)]
        rw [← hη] at h1 ⊢
        rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
        generalize val B * 2 ^ (-450 : ℤ) = Z at h2 hZ0 ⊢
        generalize val (B * kw 0x23d0000000000000) = z at h1 h2
        generalize F64.η = e at *
        linarith only [h1, h2, hZ0]
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 ^ (450 : ℤ))
      rw [mul_assoc, e450, mul_one, ← zpow_add₀ (by norm_num)] at h5
      exact h5
    exact tiny_close F (hR hB) fA hA fB hAB hB k450 km350 km800
  · rw [ite_eq_right ht]
    have ht := not_lt.1 (fun h' => ht (lZ.2 h'))
    obtain ⟨T, gT⟩ := angle_rel a.sound fA pA hA fB hz (fun hA0 => by
      rcases le_or_gt (val B) 0 with hB | hB
      · exact .inr hB
      left
      have hZ0 : 0 < val B * 2 ^ (-450 : ℤ) := mul_pos hB p450
      have h1 := val_lower64 fA hA0
      have h2 := (near_abs hZ0 hu eZ).2
      rw [abs_of_nonneg hA, ← hη] at h1
      have h4 : val B * 2 ^ (-450 : ℤ) ≤ 2 * val A := by
        generalize val B * 2 ^ (-450 : ℤ) = Z at h2 ⊢
        generalize val (B * kw 0x23d0000000000000) = z at h2 ht
        generalize F64.η = e at *
        linarith only [h1, h2, ht]
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 ^ (450 : ℤ))
      rw [mul_assoc, e450, mul_one] at h5
      rw [abs_of_pos hB, show (451 : ℕ) = 450 + 1 by norm_num, pow_succ]
      rw [show (2 : ℝ) ^ (450 : ℤ) = 2 ^ (450 : ℕ) by norm_num] at h5
      linarith only [h5])
    exact polar_close s.sound c.sound F T gT (Complex.arg_nonneg_iff.2 hA) hp

/-- **The magnitudes.** -/
theorem mags_res (hg : g.p ≤ 0) {x y : Binary64} {n : BitVec 64} (hx : Fin64 x) (hy : Fin64 y)
    (hz : ¬ (val x = 0 ∧ val y = 0)) (h0 : n.toInt ≠ 0) (h1 : n.toInt ≠ 1) :
    Res (magsF h a g s c x (abs64F x) (abs64F y) n).1
        (rootR (val x) (val y) n.toInt * Real.cos (ang (val x) (val y) n.toInt)) ∧
      Res (magsF h a g s c x (abs64F x) (abs64F y) n).2
        (rootR (val x) (val y) n.toInt * Real.sin (ang (val x) (val y) n.toInt)) := by
  obtain ⟨fX, vX⟩ := abs64F_spec hx
  obtain ⟨fY, vY⟩ := abs64F_spec hy
  have pX := abs64F_pz x
  have pY := abs64F_pz y
  have hN := norm_pos hz
  have b1 := abs_le_norm (val x) (val y)
  have b2 := abs_le_norm' (val x) (val y)
  have eN : Hypot.norm (val (abs64F x)) (val (abs64F y)) = Hypot.norm (val x) (val y) := by
    rw [vX, vY]; unfold Hypot.norm; rw [sq_abs, sq_abs]
  have b3 : Hypot.norm (val x) (val y) ≤ |val x| + |val y| := by
    have := norm_lip (val x) (val y) 0 0
    rw [sub_zero, sub_zero, show Hypot.norm 0 0 = 0 by unfold Hypot.norm; simp, sub_zero,
      abs_of_pos hN] at this
    exact this
  have hu : Hypot.norm (val x) (val y) ≤ 2 ^ 1025 := by
    have c1 := val_lt_1024 hx
    have c2 := val_lt_1024 hy
    rw [show (2 : ℝ) ^ 1025 = 2 ^ (1024 : ℤ) + 2 ^ (1024 : ℤ) by norm_num]
    generalize (2 : ℝ) ^ (1024 : ℤ) = M at *
    linarith only [b3, c1, c2]
  have hang := (root_mag hz h0 h1).1.2
  have lt : abs64F x < abs64F y ↔ |val x| < |val y| := by rw [F64.lt_iff fX fY, vX, vY]
  -- the coordinates of the angle
  have tl : TallF (abs64F x) (abs64F y) n ↔ Tall (val x) (val y) n.toInt := and_congr_right fun _ => lt
  have A : Fin64 (angAF (abs64F x) (abs64F y) n) ∧ Pz (angAF (abs64F x) (abs64F y) n) ∧
      val (angAF (abs64F x) (abs64F y) n) = angA (val x) (val y) n.toInt := by
    unfold angAF angA
    by_cases t : TallF (abs64F x) (abs64F y) n
    · rw [ite_eq_left t, ite_eq_left (tl.1 t)]; exact ⟨fX, pX, vX⟩
    · rw [ite_eq_right t, ite_eq_right (fun h => t (tl.2 h))]; exact ⟨fY, pY, vY⟩
  have B : Fin64 (angBF x (abs64F x) (abs64F y) n) ∧
      val (angBF x (abs64F x) (abs64F y) n) = angB (val x) (val y) n.toInt ∧
      |angB (val x) (val y) n.toInt| ≤ Hypot.norm (val x) (val y) ∧
      ¬ (angA (val x) (val y) n.toInt = 0 ∧ angB (val x) (val y) n.toInt = 0) := by
    unfold angBF angB angA
    by_cases t : TallF (abs64F x) (abs64F y) n
    · rw [ite_eq_left t, ite_eq_left (tl.1 t), ite_eq_left (tl.1 t), abs_abs]
      exact ⟨fY, vY, b2, fun h => hz ⟨abs_eq_zero.1 h.1, abs_eq_zero.1 h.2⟩⟩
    · rw [ite_eq_right t, ite_eq_right (fun h => t (tl.2 h)), ite_eq_right (fun h => t (tl.2 h))]
      by_cases j : n.toInt = -1 ∨ n.toInt = 2 ∨ n.toInt = -2
      · rw [ite_eq_left j, ite_eq_left j, abs_abs]
        exact ⟨fX, vX, b1, fun h => hz ⟨abs_eq_zero.1 h.2, abs_eq_zero.1 h.1⟩⟩
      · rw [ite_eq_right j, ite_eq_right j]
        exact ⟨hx, rfl, b1, fun h => hz ⟨h.2, abs_eq_zero.1 h.1⟩⟩
  -- the scale
  have M : Fin64 (if abs64F x < abs64F y then abs64F y else abs64F x) ∧
      0 < val (if abs64F x < abs64F y then abs64F y else abs64F x) ∧
      val (if abs64F x < abs64F y then abs64F y else abs64F x) ≤ Hypot.norm (val x) (val y) ∧
      Hypot.norm (val x) (val y) ≤ 2 * val (if abs64F x < abs64F y then abs64F y else abs64F x) := by
    by_cases t : abs64F x < abs64F y
    · rw [ite_eq_left t, vY]
      have t := lt.1 t
      exact ⟨fY, lt_of_le_of_lt (abs_nonneg _) t, b2, by linarith only [b3, t]⟩
    · rw [ite_eq_right t, vX]
      have t := not_lt.1 (fun h => t (lt.2 h))
      refine ⟨fX, ?_, b1, by linarith only [b3, t]⟩
      linarith only [b3, t, hN]
  unfold magsF
  dsimp only
  generalize (if abs64F x < abs64F y then abs64F y else abs64F x) = m at M ⊢
  obtain ⟨k, hk, hc, hd, s1, s2, d1, d2⟩ := scale_spec M.1 M.2.1 M.2.2.1 M.2.2.2
  generalize scaleF m 0x1a70000000000000 0x6570000000000000 0x3ff0000000000000 = cc at hc ⊢
  generalize scaleF m 0x6570000000000000 0x1a70000000000000 0x3ff0000000000000 = dd at hd ⊢
  -- the modulus
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have pk' : (0 : ℝ) < 2 ^ (-k) := by positivity
  have H := hyp_rel h.sound fX fY hc hk (by rw [eN]; exact s1) (by rw [eN]; exact s2)
  rw [eN] at H
  have hS : 1 / 2 ^ 600 ≤ Hypot.norm (val x) (val y) * 2 ^ k := le_trans (by norm_num) s1
  have q1 := rootn_rel g.sound hg H (by positivity) (by norm_num [uu]) hS
    (s2.trans (by norm_num)) h0 (by norm_num [uu] : _ ≤ 3 * uu + 2 ^ (-90 : ℤ))
  have q2 := rootn_rel g.sound hg (⟨hd.1, by rw [hd.2]; simp⟩ : Rel dd (2 ^ (-k)) 0) le_rfl
    (by norm_num) d1 d2 h0 (by norm_num [uu] : _ ≤ 2 * uu + 2 ^ (-90 : ℤ))
  obtain ⟨n1, n2, n3⟩ := nabs_rel h0
  have e := rootR_split hz n.toInt pk pk' (by rw [← zpow_add₀ (by norm_num)]; simp)
  have F : Facs _ _ _ _ _ _ := ⟨q1, q2, n1, rpow_range (inv_int_range h0) (by norm_num) s1
    (s2.trans (by norm_num)), Real.rpow_pos_of_pos pk' _, n2, n3⟩
  obtain ⟨A1, A2, A3⟩ := A
  obtain ⟨B1, B2, B3, B4⟩ := B
  have hB : (2 : ℝ) ^ (-626 : ℤ) ≤ val (angBF x (abs64F x) (abs64F y) n) →
      rootR (val x) (val y) n.toInt ≤ 2 ^ 627 := fun h' => by
    rw [B2] at h'
    exact rootR_le h0 h1 (h'.trans ((le_abs_self _).trans B3)) hu
  rw [e] at hB
  have := angles_res a s c F hB A1 A2 (by rw [A3]; exact angA_nonneg _ _ _) B1
    (by rw [A3, B2]; exact B4) (by rw [A3, B2]; exact hang)
  rw [A3, B2] at this
  rw [e, mul_right_comm, mul_right_comm _ _ (Real.sin _)]
  exact this

end

end Mathri.Complex.Rootn.F64.PE4
