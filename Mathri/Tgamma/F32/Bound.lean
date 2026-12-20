/-
Bounds of `Γ` on binary32 inputs, for the paths of `tgammaf` beside the kernel:

* `gamma_xhi`: `Γ(x) ≥ 2^128` from `0x1.18522p5 = 574097/16384` on (overflow);
* `abs_gamma_dom`: `|Γ(x)| ≤ 2^128 - 2^105` on the kernel's domain (so the kernel's result is at
  most the largest finite binary32);
* `abs_gamma_negTiny`: `|Γ(x)| < 2^-150` below `-42.5`;
* `neg_gap`: a negative non-integer binary32 at least `2^-k` away from the integers when it is a
  multiple of `2^-k`.

Both ends of the top binade take `Γ(3 + s)` from the kernel's polynomial (`pv cs s ± E`, its
`PolyOK.approx`), times `(3 + s)(4 + s)…(34 + s)`, checked in rationals (`EndsOK`).
-/
module

public import Mathri.Real.ListPoly
public import Mathri.Real.GammaBounds
public import Mathri.F32.Grid
public import Mathri.F32.Ops
import Mathri.Real.GammaShift

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F32 FloatLib.Floats Finset _root_.Real
open Mathri.Real (pv pv_cons)

set_option exponentiation.threshold 2000

/-! ## Rational evaluation -/

/-- `pv` in rationals. -/
def pvQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * pvQ cs x

theorem pv_cast : ∀ (p : List ℚ) (x : ℚ), pv p (x : ℝ) = ((pvQ p x : ℚ) : ℝ)
  | [], _ => by simp [pvQ]
  | c :: cs, x => by rw [pv_cons, pv_cast cs x, pvQ]; push_cast; ring

/-- `(3 + s)(4 + s)…(34 + s)`. -/
def prod32 (s : ℚ) : ℚ := ((List.range 32).map fun j : ℕ => 3 + s + j).prod

private theorem cast_prod_map (s : ℚ) : ∀ l : List ℕ,
    (((l.map fun j : ℕ => 3 + s + j).prod : ℚ) : ℝ) = (l.map fun j : ℕ => 3 + (s : ℝ) + j).prod
  | [] => by simp
  | j :: l => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Rat.cast_mul, cast_prod_map s l]
    push_cast; ring

/-- The checks of the ends of the top binade. -/
structure EndsOK (cs : List ℚ) (E : ℚ) : Prop where
  lo : 2 ^ 128 ≤ (pvQ cs (657 / 16384) - E) * prod32 (657 / 16384)
  hi : (pvQ cs (10511 / 262144) + E) * prod32 (10511 / 262144) ≤ 2 ^ 128 - 2 ^ 105

/-- The kernel polynomial's accuracy, as `PolyOK.approx` states it. -/
def Approx (cs : List ℚ) (E : ℚ) : Prop :=
  ∀ h : ℝ, |h| ≤ 1 / 2 → |pv cs h - Real.Gamma (3 + h)| ≤ E ∧ (13 / 10 : ℝ) ≤ Real.Gamma (3 + h)

private theorem gamma_35 (s : ℚ) (hs : 0 ≤ s) :
    Real.Gamma (35 + s) = Real.Gamma (3 + s) * (prod32 s : ℝ) := by
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have h := Mathri.Real.gamma_shift (3 + (s : ℝ)) 32 (fun j _ => by positivity)
  rw [show (3 + (s : ℝ)) + ((32 : ℕ) : ℝ) = 35 + s by push_cast; ring] at h
  rw [h, prod32, cast_prod_map, Mathri.Real.list_prod_range]

private theorem prod32_pos (s : ℚ) (hs : 0 ≤ s) : (0 : ℝ) < (prod32 s : ℝ) := by
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  rw [prod32, cast_prod_map, Mathri.Real.list_prod_range]
  exact prod_pos fun j _ => by positivity

/-- `Γ(0x1.18522p5) ≥ 2^128`. -/
theorem gamma_xhi_ge {cs : List ℚ} {E : ℚ} (ha : Approx cs E) (hE : EndsOK cs E) :
    2 ^ 128 ≤ Real.Gamma (574097 / 16384) := by
  have e := gamma_35 (657 / 16384) (by norm_num)
  rw [show (35 : ℝ) + ((657 / 16384 : ℚ) : ℝ) = 574097 / 16384 by push_cast; norm_num] at e
  have hp := prod32_pos (657 / 16384) (by norm_num)
  have h1 := (abs_le.1 (ha ((657 / 16384 : ℚ) : ℝ) (by push_cast; rw [abs_of_pos (by norm_num)]; norm_num)).1).2
  rw [pv_cast] at h1
  have h2 : (((pvQ cs (657 / 16384) - E) * prod32 (657 / 16384) : ℚ) : ℝ) ≤
      Real.Gamma (3 + ((657 / 16384 : ℚ) : ℝ)) * (prod32 (657 / 16384) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [h1]) hp.le
  have h3 : ((2 ^ 128 : ℚ) : ℝ) ≤ (((pvQ cs (657 / 16384) - E) * prod32 (657 / 16384) : ℚ) : ℝ) := by
    exact_mod_cast hE.lo
  rw [e]
  push_cast at h2 h3
  linarith only [h2, h3]

/-- **Overflow**: `Γ(x) ≥ 2^128` from `0x1.18522p5` on. -/
theorem gamma_xhi {cs : List ℚ} {E : ℚ} (ha : Approx cs E) (hE : EndsOK cs E) {x : ℝ}
    (hx : 574097 / 16384 ≤ x) : 2 ^ 128 ≤ Real.Gamma x :=
  (gamma_xhi_ge ha hE).trans (_root_.Real.Gamma_strictMonoOn_Ici.monotoneOn
    (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by linarith only [hx])) hx)

/-- `Γ ≤ 2^128 - 2^105` on `[2, 0x1.18521cp5]`. -/
theorem gamma_top_le {cs : List ℚ} {E : ℚ} (ha : Approx cs E) (hE : EndsOK cs E) {x : ℝ}
    (h2 : 2 ≤ x) (hx : x ≤ 9185551 / 262144) : Real.Gamma x ≤ 2 ^ 128 - 2 ^ 105 := by
  have hm := _root_.Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 h2)
    (Set.mem_Ici.2 (show (2 : ℝ) ≤ 9185551 / 262144 by norm_num)) hx
  have e := gamma_35 (10511 / 262144) (by norm_num)
  rw [show (35 : ℝ) + ((10511 / 262144 : ℚ) : ℝ) = 9185551 / 262144 by push_cast; norm_num] at e
  have hp := prod32_pos (10511 / 262144) (by norm_num)
  have h1 := (abs_le.1 (ha ((10511 / 262144 : ℚ) : ℝ) (by push_cast; rw [abs_of_pos (by norm_num)]; norm_num)).1).1
  rw [pv_cast] at h1
  have h2 : Real.Gamma (3 + ((10511 / 262144 : ℚ) : ℝ)) * (prod32 (10511 / 262144) : ℝ) ≤
      (((pvQ cs (10511 / 262144) + E) * prod32 (10511 / 262144) : ℚ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [h1]) hp.le
  have h3 : (((pvQ cs (10511 / 262144) + E) * prod32 (10511 / 262144) : ℚ) : ℝ) ≤
      ((2 ^ 128 - 2 ^ 105 : ℚ) : ℝ) := by exact_mod_cast hE.hi
  push_cast at h2 h3
  rw [e] at hm
  linarith only [hm, h2, h3]

/-! ## The grid -/

/-- A binary32 is an integer multiple of `2^-149`. -/
theorem exists_int_149 {x : Binary32} (hx : Fin32 x) : ∃ K : ℤ, val x = K * 2 ^ (-149 : ℤ) := by
  obtain ⟨m, e, hv, -, he⟩ := onGrid_val hx
  refine ⟨m * 2 ^ (e + 149).toNat, ?_⟩
  rw [hv]; push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- Above `2^-128`, a binary32 is at least `2^-128 + 2^-149`. -/
theorem abs_ge_128 {x : Binary32} (hx : Fin32 x) (h : 1 / 2 ^ 128 < |val x|) :
    (2 ^ 21 + 1) / 2 ^ 149 ≤ |val x| := by
  obtain ⟨K, hK⟩ := exists_int_149 hx
  have p : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
  rw [hK, p, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 149)] at h ⊢
  have h1 : ((2 ^ 21 : ℤ) : ℝ) < ((|K| : ℤ) : ℝ) := by
    push_cast
    have : (1 : ℝ) / 2 ^ 128 = 2 ^ 21 * (1 / 2 ^ 149) := by norm_num
    rw [this] at h
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 1 / 2 ^ 149 by norm_num)
    linarith only [this, h]
  have h2 : (2 : ℤ) ^ 21 + 1 ≤ |K| := by exact_mod_cast h1
  have h3 : ((2 : ℝ) ^ 21 + 1) ≤ |(K : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h2
  rw [div_eq_mul_one_div ((2 : ℝ) ^ 21 + 1)]
  exact mul_le_mul_of_nonneg_right h3 (by norm_num)

/-- A non-integer `x = K·2^-k < 0` lies at least `2^-k` inside `(-n - 1, -n)` for some `n`. -/
theorem neg_gap (k : ℕ) {x : ℝ} (K : ℤ) (hK : x = K * 2 ^ (-(k : ℤ))) (hneg : x < 0)
    (hreg : ∀ n : ℕ, x ≠ -(n : ℝ)) :
    ∃ n : ℕ, -(n : ℝ) - 1 + 2 ^ (-(k : ℤ)) ≤ x ∧ x ≤ -(n : ℝ) - 2 ^ (-(k : ℤ)) := by
  have hp : (0 : ℝ) < 2 ^ (-(k : ℤ)) := by positivity
  have hpk : (2 : ℝ) ^ (-(k : ℤ)) * 2 ^ k = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  set q := K / 2 ^ k with hq
  set r := K % 2 ^ k with hr
  have hKqr : K = 2 ^ k * q + r := by rw [hq, hr]; exact (Int.mul_ediv_add_emod K (2 ^ k)).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by positivity)
  have hr1 : r < 2 ^ k := Int.emod_lt_of_pos _ (by positivity)
  have hx : x = q + r * 2 ^ (-(k : ℤ)) := by
    rw [hK, hKqr]; push_cast
    rw [add_mul, show (2 : ℝ) ^ k * q * 2 ^ (-(k : ℤ)) = q * (2 ^ (-(k : ℤ)) * 2 ^ k) by ring, hpk,
      mul_one]
  have hrpos : 1 ≤ r := by
    by_contra h
    have : r = 0 := by omega
    rw [this] at hx; simp only [Int.cast_zero, zero_mul, add_zero] at hx
    have hq0 : q ≤ 0 := by
      by_contra h'; have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      linarith only [this, hx, hneg]
    have e : (((-q).toNat : ℕ) : ℝ) = -q := by
      rw [show (((-q).toNat : ℕ) : ℝ) = (((-q).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]; push_cast; ring
    exact hreg (-q).toNat (by rw [hx, e]; ring)
  have hrle : (r : ℝ) ≤ 2 ^ k - 1 := by
    have : r ≤ 2 ^ k - 1 := by omega
    exact_mod_cast this
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
  have hq1 : q ≤ -1 := by
    by_contra h
    have : (0 : ℝ) ≤ q := by exact_mod_cast (show 0 ≤ q by omega)
    have : 0 < (r : ℝ) * 2 ^ (-(k : ℤ)) := mul_pos (by linarith only [hr1']) hp
    linarith only [hx, hneg, this, ‹(0 : ℝ) ≤ q›]
  refine ⟨(-q - 1).toNat, ?_, ?_⟩
  · have e : ((-q - 1).toNat : ℝ) = -q - 1 := by
      rw [show (((-q - 1).toNat : ℕ) : ℝ) = (((-q - 1).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [e, hx]
    have : (1 : ℝ) * 2 ^ (-(k : ℤ)) ≤ r * 2 ^ (-(k : ℤ)) := mul_le_mul_of_nonneg_right hr1' hp.le
    linarith only [this]
  · have e : ((-q - 1).toNat : ℝ) = -q - 1 := by
      rw [show (((-q - 1).toNat : ℕ) : ℝ) = (((-q - 1).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [e, hx]
    have : (r : ℝ) * 2 ^ (-(k : ℤ)) ≤ (2 ^ k - 1) * 2 ^ (-(k : ℤ)) :=
      mul_le_mul_of_nonneg_right hrle hp.le
    have e2 : ((2 : ℝ) ^ k - 1) * 2 ^ (-(k : ℤ)) = 1 - 2 ^ (-(k : ℤ)) := by
      rw [sub_mul, mul_comm, hpk, one_mul]
    linarith only [this, e2]

/-- A negative non-pole binary32 with `|x| ≥ 2^E` (`E ≥ -126`) is `2^(E-23)` inside its gap. -/
theorem neg_gap32 {x : Binary32} (hx : Fin32 x) (E : ℕ) (hE' : (2 : ℝ) ^ (-(E : ℤ)) ≤ |val x|)
    (hneg : val x < 0) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) :
    ∃ n : ℕ, -(n : ℝ) - 1 + 2 ^ (-((E + 23 : ℕ) : ℤ)) ≤ val x ∧
      val x ≤ -(n : ℝ) - 2 ^ (-((E + 23 : ℕ) : ℤ)) := by
  obtain ⟨K, hK⟩ := exists_int_of_le (onGrid_val hx) (-(E : ℤ)) hE'
  exact neg_gap (E + 23) K (by rw [hK]; congr 2; push_cast; ring) hneg hreg

/-! ## The domain of the kernel -/

private theorem pi_lt : π < 4 := by exact _root_.Real.pi_lt_four

/-- `|Γ(x)| ≤ 2^26` for a negative non-pole binary32 with `|x| ≥ 2^-18`. -/
theorem abs_gamma_neg_le {x : Binary32} (hx : Fin32 x) (hneg : val x < 0)
    (hsm : 1 / 2 ^ 18 ≤ |val x|) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) :
    |Real.Gamma (val x)| ≤ 2 ^ 26 := by
  have hd : (0 : ℝ) < 1 / 2 ^ 24 := by norm_num
  obtain ⟨n, h1, h2⟩ : ∃ n : ℕ, -(n : ℝ) - 1 + 1 / 2 ^ 24 ≤ val x ∧ val x ≤ -(n : ℝ) - 1 / 2 ^ 24 := by
    rcases le_or_gt (1 / 2) |val x| with hh | hh
    · obtain ⟨n, a, b⟩ := neg_gap32 hx 1 (by norm_num; exact hh) hneg hreg
      refine ⟨n, ?_, ?_⟩ <;> norm_num at a b ⊢ <;> linarith only [a, b]
    · refine ⟨0, ?_, ?_⟩
      · rw [abs_of_neg hneg] at hh; push_cast; linarith only [hh]
      · rw [abs_of_neg hneg] at hsm; push_cast; linarith only [hsm]
  have hb := Mathri.Real.abs_gamma_le_refl hd (by norm_num) h1 h2
  have hg := Mathri.Real.gamma_ge_half (y := 1 - val x) (by linarith only [hneg])
  have hpi := _root_.Real.pi_pos
  have hden : 1 / 2 ^ 24 ≤ 2 * (1 / 2 ^ 24) * Real.Gamma (1 - val x) := by nlinarith
  calc |Real.Gamma (val x)| ≤ π / (2 * (1 / 2 ^ 24) * Real.Gamma (1 - val x)) := hb
    _ ≤ π / (1 / 2 ^ 24) := div_le_div_of_nonneg_left hpi.le hd hden
    _ ≤ 2 ^ 26 := by rw [div_le_iff₀ hd]; linarith only [pi_lt]

/-- **The kernel's domain**: `|Γ(x)| ≤ 2^128 - 2^105` for a binary32 with `2^-128 < |x|`,
`-42.5 ≤ x < 0x1.18522p5`, not a pole. -/
theorem abs_gamma_dom {cs : List ℚ} {E : ℚ} (ha : Approx cs E) (hE : EndsOK cs E) {x : Binary32}
    (hx : Fin32 x) (hlo : 1 / 2 ^ 128 < |val x|) (hhi : val x < 574097 / 16384)
    (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) : |Real.Gamma (val x)| ≤ 2 ^ 128 - 2 ^ 105 := by
  have h0 : val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  rcases lt_or_ge |val x| (1 / 2 ^ 18) with hs | hs
  · -- near 0
    have hg := abs_ge_128 hx hlo
    have hax : 0 < |val x| := abs_pos.2 h0
    have hinv : 1 / |val x| ≤ 2 ^ 149 / (2 ^ 21 + 1) := by
      rw [div_le_div_iff₀ hax (by norm_num)]
      have := mul_le_mul_of_nonneg_left hg (show (0 : ℝ) ≤ 2 ^ 149 by norm_num)
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self (by norm_num), mul_one] at this
      linarith only [this]
    have hnum : (2 : ℝ) ^ 149 / (2 ^ 21 + 1) + 2 ≤ 2 ^ 128 - 2 ^ 105 := by norm_num
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [abs_of_neg hn] at hs hinv
      obtain ⟨a, b⟩ := Mathri.Real.gamma_small_neg hn (by linarith only [hs])
      rw [abs_le]; constructor <;> linarith only [a, b, hinv, hnum, show 0 < 1 / -val x from
        one_div_pos.2 (by linarith only [hn])]
    · rw [abs_of_pos hp] at hs hinv
      obtain ⟨a, b⟩ := Mathri.Real.gamma_small_pos hp (by linarith only [hs])
      rw [abs_le]; constructor <;> linarith only [a, b, hinv, hnum, show 0 < 1 / val x from one_div_pos.2 hp]
  · rcases lt_or_gt_of_ne h0 with hn | hp
    · exact (abs_gamma_neg_le hx hn hs hreg).trans (by norm_num)
    · rw [abs_of_pos hp] at hs
      have gp : 0 < Real.Gamma (val x) := _root_.Real.Gamma_pos_of_pos hp
      rw [abs_of_pos gp]
      rcases le_or_gt (val x) 1 with h1 | h1
      · have := Mathri.Real.gamma_le_inv hp h1
        have : 1 / val x ≤ 2 ^ 18 := by
          rw [div_le_iff₀ hp]; have := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 ^ 18 by norm_num)
          norm_num at this ⊢; linarith only [this]
        linarith only [this, ‹Real.Gamma (val x) ≤ 1 / val x›, show (2 : ℝ) ^ 18 ≤ 2 ^ 128 - 2 ^ 105 by
          norm_num]
      rcases le_or_gt (val x) 2 with h2 | h2
      · have := Mathri.Real.gamma_le_one h1.le h2
        linarith only [this, show (1 : ℝ) ≤ 2 ^ 128 - 2 ^ 105 by norm_num]
      · refine gamma_top_le ha hE h2.le ?_
        rcases lt_or_ge (val x) 32 with h32 | h32
        · linarith only [h32]
        · obtain ⟨K, hK⟩ := exists_int_of_le (onGrid_val hx) 5
            (by rw [abs_of_pos hp]; norm_num; linarith only [h32])
          rw [hK] at hhi ⊢
          have p : (2 : ℝ) ^ ((5 : ℤ) - 23) = 1 / 2 ^ 18 := by norm_num
          rw [p] at hhi ⊢
          have hK1 : (K : ℝ) < 9185552 := by
            have := mul_lt_mul_of_pos_right hhi (show (0 : ℝ) < 2 ^ 18 by norm_num)
            norm_num at this; linarith only [this]
          have hK2 : K ≤ 9185551 := by
            have : K < 9185552 := by exact_mod_cast hK1
            omega
          have hK3 : (K : ℝ) ≤ 9185551 := by exact_mod_cast hK2
          have : (K : ℝ) * (1 / 2 ^ 18) ≤ 9185551 * (1 / 2 ^ 18) :=
            mul_le_mul_of_nonneg_right hK3 (by norm_num)
          norm_num at this ⊢; linarith only [this]

/-! ## Below `-42.5` -/

/-- **Below `-42.5`**: `|Γ(x)| < 2^-150`. -/
theorem abs_gamma_negTiny {x : Binary32} (hx : Fin32 x) (hlo : val x < -85 / 2)
    (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) : |Real.Gamma (val x)| < 1 / 2 ^ 150 := by
  have hneg : val x < 0 := by linarith only [hlo]
  obtain ⟨n, h1, h2⟩ := neg_gap32 hx 0 (by
    rw [abs_of_neg hneg]; norm_num; linarith only [hlo]) hneg hreg
  -- the gap at `|x| ≥ 32` is `2^-18`
  obtain ⟨K, hK⟩ := exists_int_of_le (onGrid_val hx) 5
    (by rw [abs_of_neg hneg]; norm_num; linarith only [hlo])
  obtain ⟨n', a, b⟩ := neg_gap 18 K (by rw [hK]; norm_num) hneg hreg
  have hd : (0 : ℝ) < 2 ^ (-((18 : ℕ) : ℤ)) := by positivity
  have hb := Mathri.Real.abs_gamma_le_refl hd (by norm_num) a b
  -- `Γ(1 - x) ≥ Γ(43) = 42!`
  have hm := _root_.Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (show (2 : ℝ) ≤ 43 by
    norm_num)) (Set.mem_Ici.2 (show (2 : ℝ) ≤ 1 - val x by linarith only [hlo]))
    (show (43 : ℝ) ≤ 1 - val x by linarith only [hlo])
  have hf : Real.Gamma 43 = (Nat.factorial 42 : ℝ) := by
    rw [show (43 : ℝ) = ((42 : ℕ) : ℝ) + 1 by norm_num, _root_.Real.Gamma_nat_eq_factorial]
  have hfac : (2 : ℝ) ^ 169 ≤ (Nat.factorial 42 : ℝ) := by
    have : 2 ^ 169 ≤ Nat.factorial 42 := by decide
    exact_mod_cast this
  have hG : (2 : ℝ) ^ 169 ≤ Real.Gamma (1 - val x) := by linarith only [hm, hf, hfac]
  have hpi := _root_.Real.pi_pos
  have e : (2 : ℝ) ^ (-((18 : ℕ) : ℤ)) = 1 / 2 ^ 18 := by norm_num
  rw [e] at hb
  have hden : 2 * (1 / 2 ^ 18) * 2 ^ 169 ≤ 2 * (1 / 2 ^ 18) * Real.Gamma (1 - val x) :=
    mul_le_mul_of_nonneg_left hG (by norm_num)
  calc |Real.Gamma (val x)| ≤ π / (2 * (1 / 2 ^ 18) * Real.Gamma (1 - val x)) := hb
    _ ≤ π / (2 * (1 / 2 ^ 18) * 2 ^ 169) := div_le_div_of_nonneg_left hpi.le (by norm_num) hden
    _ < 1 / 2 ^ 150 := by
      rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith only [pi_lt]

end Mathri.Tgamma
