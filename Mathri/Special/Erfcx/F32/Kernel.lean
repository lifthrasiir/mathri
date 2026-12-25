/-
The binary32 `erfcx` kernel in any rounding mode (`Mathri.Special.Erfcx.valM` on the words of
`Mathri.Erf.F32.Data`, `Mathri.Erfc.F32.Data` and `exp`'s table `T512`): for a finite binary32 `x`
with `2^-26 ≤ |x|` and `-0x1.2c3cbep+3 < x`, within `2^-49·erfcx x` of `erfcx x` (`val_spec`).
With `a = |x|`:

* `a < 7/16`: `E·(1 ∓ K)`, `E` within `5·2^-54·e^(a²)` of `e^(a²)` (`Mathri.Exp.expE_spec`; `a²` is
  exact), `K` within `2^-50·erf a` of `erf a` (`Mathri.Erf.ker_spec`), and
  `erf a ≤ 1 ∓ erf a`: `29/16·2^-50`;
* `7/16 ≤ x < 10.0625`: the cells of `erfcf`, within `2^-50` (`Mathri.Erfc.cells_spec`);
* `x ≥ 10.0625`: the asymptotic expansion (`Mathri.Special.Erfcx.asym_spec`);
* `x ≤ -7/16`: `2E - P`, as `erfcx (-a) = 2·e^(a²) - erfcx a` with `erfcx a ≤ 1 ≤ e^(a²)`:
  `15/8·2^-50`.
-/
module

public import Mathri.Special.Erfcx.F32.Fn
public import Mathri.Erfc.F32.Kernel
public import Mathri.Erfc.F32.CR.Spec
import Mathri.F64.Mode
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf (erfIdx erfA erfKerM erfB)
open Mathri.Erfc (erfcTabM erfcxB wTiny wOne wOneP one_spec)
open Mathri.Erfc.F32.Data (words)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## On reals -/

private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem hη : 2 * η ≤ 1 / 2 ^ 60 := by norm_num [η]

/-- `E·P` against `V·G`, for `E ≈ V = e^(a²)` and `P ≈ G = 1 ∓ erf a`. -/
private theorem prod_real {V G E P y : ℝ} (hV : 1 ≤ V) (hG : 1 / 2 ≤ G)
    (hE : |E - V| ≤ 5 / 2 ^ 54 * V) (hP : |P - G| ≤ 1.26 / 2 ^ 50 * G)
    (hy : |y - E * P| ≤ 2 * u * |E * P| + 2 * η) : |y - V * G| ≤ 1 / 2 ^ 49 * (V * G) := by
  have hη := hη
  rw [hu] at hy
  have hV0 : 0 ≤ V := by linarith only [hV]
  have hG0 : 0 ≤ G := by linarith only [hG]
  have hW : 1 / 2 ≤ V * G := by
    have := mul_le_mul hV hG (by norm_num) hV0
    linarith only [this]
  have hPa : |P| ≤ (1 + 1.26 / 2 ^ 50) * G := by
    have := abs_sub_abs_le_abs_sub P G
    rw [abs_of_nonneg hG0] at this; linarith only [this, hP]
  have h1 : |(E - V) * P| ≤ 5 / 2 ^ 54 * V * ((1 + 1.26 / 2 ^ 50) * G) := by
    rw [abs_mul]; exact mul_le_mul hE hPa (abs_nonneg _) (by positivity)
  have h2 : |V * (P - G)| ≤ V * (1.26 / 2 ^ 50 * G) := by
    rw [abs_mul, abs_of_nonneg hV0]; exact mul_le_mul_of_nonneg_left hP hV0
  have hEP : |E * P - V * G| ≤ (5 / 2 ^ 54 * (1 + 1.26 / 2 ^ 50) + 1.26 / 2 ^ 50) * (V * G) := by
    have := abs_add_le ((E - V) * P) (V * (P - G))
    rw [show (E - V) * P + V * (P - G) = E * P - V * G by ring] at this
    have e1 : 5 / 2 ^ 54 * V * ((1 + 1.26 / 2 ^ 50) * G) =
        5 / 2 ^ 54 * (1 + 1.26 / 2 ^ 50) * (V * G) := by ring
    have e2 : V * (1.26 / 2 ^ 50 * G) = 1.26 / 2 ^ 50 * (V * G) := by ring
    linarith only [this, h1, h2, e1, e2]
  have hEPa : |E * P| ≤ |E * P - V * G| + V * G := by
    have := abs_add_le (E * P - V * G) (V * G)
    rwa [show E * P - V * G + V * G = E * P by ring, abs_of_nonneg (mul_nonneg hV0 hG0)] at this
  have h3 := abs_sub_le y (E * P) (V * G)
  norm_num at h3 hy hEP hEPa hη hW ⊢
  linarith only [h3, hy, hEP, hEPa, hη, hW]

/-- `1 ∓ K` against `G = 1 ∓ F`, for `0 ≤ F ≤ G`. -/
private theorem one_real {F G K s p : ℝ} (hF0 : 0 ≤ F) (hG : 1 / 2 ≤ G) (hFG : F ≤ G)
    (hK : |K - F| ≤ 1 / 2 ^ 50 * F) (hs : |s - G| = |K - F|)
    (hp : |p - s| ≤ 2 * u * |s| + 2 * η) : |p - G| ≤ 1.26 / 2 ^ 50 * G := by
  have hη := hη
  rw [hu] at hp
  have h1 : |s| ≤ |s - G| + G := by
    have := abs_add_le (s - G) G
    rwa [sub_add_cancel, abs_of_nonneg (by linarith only [hG] : 0 ≤ G)] at this
  have h2 := abs_sub_le p s G
  rw [hs] at h1 h2
  norm_num at hη hK hp h1 h2 ⊢
  linarith only [h1, h2, hp, hK, hη, hF0, hFG, hG]

/-- `2E - P` against `2V - X`, for `E ≈ V = e^(a²) ≥ 1` and `P ≈ X = erfcx a ≤ 1`. -/
private theorem dbl_real {V X E P y : ℝ} (hV : 1 ≤ V) (hX : X ≤ 1)
    (hE : |E - V| ≤ 5 / 2 ^ 54 * V) (hP : |P - X| ≤ 1 / 2 ^ 50 * X)
    (hy : |y - (E + E - P)| ≤ 2 * u * |E + E - P| + 2 * η) :
    |y - (2 * V - X)| ≤ 1 / 2 ^ 49 * (2 * V - X) := by
  have hη := hη
  rw [hu] at hy
  have h1 : |E + E - P - (2 * V - X)| ≤ 10 / 2 ^ 54 * V + 1 / 2 ^ 50 * X := by
    have := abs_sub (2 * (E - V)) (P - X)
    rw [show 2 * (E - V) - (P - X) = E + E - P - (2 * V - X) by ring, abs_mul, abs_two] at this
    linarith only [this, hE, hP]
  have h2 : |E + E - P| ≤ |E + E - P - (2 * V - X)| + (2 * V - X) := by
    have := abs_add_le (E + E - P - (2 * V - X)) (2 * V - X)
    rwa [sub_add_cancel, abs_of_nonneg (by linarith only [hV, hX] : 0 ≤ 2 * V - X)] at this
  have h3 := abs_sub_le y (E + E - P) (2 * V - X)
  linarith only [h1, h2, h3, hy, hη, hV, hX]

/-! ## The parts -/

/-- `e^(a²)`. -/
theorem sqE_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (h : |F32.val a| ≤ 11) :
    Fin64 (sqE m T512 (extM m a)) ∧
      |val (sqE m T512 (extM m a)) - Real.exp (F32.val a ^ 2)| ≤
        5 / 2 ^ 54 * Real.exp (F32.val a ^ 2) ∧
      |val (sqE m T512 (extM m a))| ≤ 2 ^ 200 := by
  obtain ⟨zf, zv⟩ := extM_spec m ha
  have h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
  have h2 : F32.val a * F32.val a ≤ 121 := by
    obtain ⟨h1, h2⟩ := abs_le.1 h; nlinarith only [h1, h2]
  have h0 : 0 ≤ F32.val a * F32.val a := mul_self_nonneg _
  obtain ⟨sf, sv⟩ := mulM_exact (m := m) zf zf
    (by rw [zv, abs_of_nonneg h0, h1023]; exact h2.trans (by norm_num))
    (by rw [zv]; exact sq_onGrid ha)
  rw [zv] at sv
  obtain ⟨Ef, Ee, -⟩ := Exp.expE_spec tab512OK m sf (by
    rw [sv, abs_of_nonneg h0]; linarith only [h2])
  rw [sv, ← pow_two] at Ee
  refine ⟨Ef, Ee, ?_⟩
  have hb : Real.exp (F32.val a ^ 2) ≤ 2 ^ 199 := by
    have h3 : Real.exp 1 ≤ 2.72 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith only [this]
    calc Real.exp (F32.val a ^ 2) ≤ Real.exp ((121 : ℕ) * 1) := by
          apply Real.exp_le_exp.2; push_cast; rw [pow_two]; linarith only [h2]
      _ = Real.exp 1 ^ 121 := Real.exp_nat_mul 1 121
      _ ≤ 2.72 ^ 121 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
      _ ≤ 2 ^ 199 := by norm_num
  have := abs_sub_abs_le_abs_sub (val (sqE m T512 (extM m a))) (Real.exp (F32.val a ^ 2))
  rw [abs_of_pos (Real.exp_pos _)] at this
  have hp := Real.exp_pos (F32.val a ^ 2)
  have e : (2 : ℝ) ^ 200 = 2 * 2 ^ 199 := by norm_num
  unfold sqE at this ⊢
  linarith only [this, Ee, hb, hp, e]

/-- `erf a < 1/2` for `0 ≤ a < 7/16`. -/
private theorem erf_small {a : ℝ} (h0 : 0 ≤ a) (ha : a < 7 / 16) : erf a < 1 / 2 := by
  have h := abs_erf_sub_erf_le a 0
  rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg h0] at h
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith only [this]
  have hk : 2 / √Real.pi < 2 / (177 / 100) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  have := mul_le_mul hk.le ha.le h0 (by norm_num)
  have := le_abs_self (erf a)
  linarith

theorem word_A (a : Binary32) :
    erfA (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) = a := by
  have hw : ExecFloat.Binary.toNatBits a < 2 ^ 32 := F32.bits32_lt a
  unfold erfA; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ExecFloat.Binary.ofNatBits_toNatBits]

/-- A binary64 product of factors up to `2^200` and `4` does not overflow. -/
private theorem prod_bound {E P : ℝ} (hE : |E| ≤ 2 ^ 200) (hP : |P| ≤ 4) :
    |E * P| ≤ 2 ^ (1023 : ℤ) := by
  have h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
  rw [abs_mul, h1023]
  exact (mul_le_mul hE hP (abs_nonneg _) (by positivity)).trans (by norm_num)

private theorem le1023 {z : ℝ} (h : z ≤ 2 ^ 210) : z ≤ 2 ^ (1023 : ℤ) := by
  have h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
  rw [h1023]; exact h.trans (by norm_num)

/-- **The small path**, for both signs. -/
theorem small_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (hs : ExecFloat.Binary.toNatBits a < Erf.wSmall) :
    let E := sqE m T512 (extM m a)
    let K := erfKerM m Erf.F32.Data.words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))
    (Fin64 (mul64M m E (sub64M m (f64w wOne) K)) ∧
      |val (mul64M m E (sub64M m (f64w wOne) K)) - erfcx (F32.val a)| ≤
        1 / 2 ^ 49 * erfcx (F32.val a)) ∧
    (Fin64 (mul64M m E (add64M m (f64w wOne) K)) ∧
      |val (mul64M m E (add64M m (f64w wOne) K)) - erfcx (-F32.val a)| ≤
        1 / 2 ^ 49 * erfcx (-F32.val a)) := by
  intro E K
  unfold Erf.wSmall at hs
  obtain ⟨kf, ke⟩ := Erf.ker_spec m ha hp (by unfold Erf.wBig; omega)
  have hav : F32.val a < 7 / 16 := by
    have hc := Mathri.Erfc.abs_lt_word ha (by norm_num) Mathri.Erfc.wa_small
      (by rw [Nat.mod_eq_of_lt (by omega)]; exact hs)
    rwa [abs_of_pos hp] at hc
  obtain ⟨Ef, Ee, Eb⟩ := sqE_spec m ha (by rw [abs_of_pos hp]; linarith only [hav])
  have hF := erf_small hp.le hav
  have hF0 := (erf_pos hp).le
  have hB : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
  rw [hB] at ke
  obtain ⟨onf, ov⟩ := one_spec
  set F := erf (F32.val a)
  have hKa : |val K| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val K) F
    rw [abs_of_nonneg hF0] at this
    linarith only [this, ke, hF]
  have hV : 1 ≤ Real.exp (F32.val a ^ 2) := Real.one_le_exp (sq_nonneg _)
  obtain ⟨k1, k2⟩ := abs_le.1 hKa
  constructor
  · obtain ⟨pf, pe⟩ := subM_err (m := m) onf kf (le1023 (by
      rw [ov]; exact (abs_le.2 ⟨by linarith only [k2], by linarith only [k1]⟩ :
        |1 - val K| ≤ 2).trans (by norm_num)))
    rw [ov] at pe
    have hP := one_real hF0 (G := 1 - F) (by linarith only [hF]) (by linarith only [hF]) ke
      (by rw [show 1 - val K - (1 - F) = -(val K - F) by ring, abs_neg]) pe
    have hPb : |val (sub64M m (f64w wOne) K)| ≤ 4 := by
      obtain ⟨q1, q2⟩ := abs_le.1 hP
      norm_num at q1 q2
      rw [abs_le]; constructor <;> linarith only [q1, q2, hF, hF0]
    obtain ⟨yf, ye⟩ := mulM_err (m := m) Ef pf (prod_bound Eb hPb)
    exact ⟨yf, prod_real (G := 1 - F) hV (by linarith only [hF]) Ee hP ye⟩
  · obtain ⟨pf, pe⟩ := addM_err (m := m) onf kf (le1023 (by
      rw [ov]; exact (abs_le.2 ⟨by linarith only [k1], by linarith only [k2]⟩ :
        |1 + val K| ≤ 2).trans (by norm_num)))
    rw [ov] at pe
    have hP := one_real hF0 (G := 1 + F) (by linarith only [hF0]) (by linarith only []) ke
      (by rw [show 1 + val K - (1 + F) = val K - F by ring]) pe
    have hPb : |val (add64M m (f64w wOne) K)| ≤ 4 := by
      obtain ⟨q1, q2⟩ := abs_le.1 hP
      norm_num at q1 q2
      rw [abs_le]; constructor <;> linarith only [q1, q2, hF, hF0]
    obtain ⟨yf, ye⟩ := mulM_err (m := m) Ef pf (prod_bound Eb hPb)
    have e : erfcx (-F32.val a) = Real.exp (F32.val a ^ 2) * (1 + F) := by
      unfold erfcx erfc; rw [erf_neg, neg_sq]; ring
    rw [e]
    exact ⟨yf, prod_real hV (by linarith only [hF0]) Ee hP ye⟩

/-- **The cells for `x < 0`**: `2E - P`. -/
theorem neg_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (hlo : 0x3ee00000 ≤ ExecFloat.Binary.toNatBits a)
    (hhi : ExecFloat.Binary.toNatBits a < wOver) :
    let E := sqE m T512 (extM m a)
    let P := erfcTabM m words (extM m a)
      (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)))
    Fin64 (sub64M m (add64M m E E) P) ∧
      |val (sub64M m (add64M m E E) P) - erfcx (-F32.val a)| ≤
        1 / 2 ^ 49 * erfcx (-F32.val a) := by
  intro E P
  unfold wOver at hhi
  obtain ⟨Pf, Pe, -⟩ := Mathri.Erfc.cells_spec m ha hp hlo (by unfold wTiny; omega)
  have hav : F32.val a < 161 / 16 := by
    have hc := Mathri.Erfc.abs_lt_word ha (by norm_num) Mathri.Erfc.wa_tiny
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rwa [abs_of_pos hp] at hc
  obtain ⟨Ef, Ee, Eb⟩ := sqE_spec m ha (by rw [abs_of_pos hp]; linarith only [hav])
  have hV : 1 ≤ Real.exp (F32.val a ^ 2) := Real.one_le_exp (sq_nonneg _)
  have hX := erfcx_le_one hp.le
  have hX0 := (erfcx_pos (F32.val a)).le
  have hB : (erfcxB : ℝ) = 1 / 2 ^ 50 := by unfold erfcxB; push_cast; ring
  rw [hB] at Pe
  have hPb : |val P| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val P) (erfcx (F32.val a))
    rw [abs_of_nonneg hX0] at this
    linarith only [this, Pe, hX]
  have h2E : |val E + val E| ≤ 2 ^ 201 := by
    refine (abs_add_le _ _).trans ?_
    have e : (2 : ℝ) ^ 201 = 2 ^ 200 + 2 ^ 200 := by norm_num
    rw [e]; exact add_le_add Eb Eb
  obtain ⟨Df, Dv⟩ := addM_exact (m := m) Ef Ef (le1023 (h2E.trans (by norm_num))) (by
    obtain ⟨mm, ee, he, hm, hee⟩ := onGrid_val Ef
    refine ⟨mm, ee + 1, ?_, hm, by omega⟩
    rw [he, zpow_add₀ (by norm_num), zpow_one]; ring)
  obtain ⟨yf, ye⟩ := subM_err (m := m) Df Pf (le1023 (by
    rw [Dv]; refine (abs_sub _ _).trans ?_
    have e : (2 : ℝ) ^ 201 + 2 ≤ 2 ^ 210 := by norm_num
    linarith only [h2E, hPb, e]))
  rw [Dv] at ye
  rw [erfcx_neg]
  exact ⟨yf, dbl_real hV hX Ee Pe ye⟩

/-! ## The kernel -/

theorem wa_over : F32.wordAbs32 0x41161e5f = 9838175 / 1048576 := by
  unfold F32.wordAbs32; norm_num
theorem wa_last : F32.wordAbs32 0x41161e5e = 9838174 / 1048576 := by
  unfold F32.wordAbs32; norm_num

/-- **The kernel's value**, for `2^-26 ≤ |x|` and `-0x1.2c3cbep+3 < x`. -/
theorem val_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 0x32800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hin : ExecFloat.Binary.toNatBits x < 2 ^ 31 ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < wOver) :
    Fin64 (valM m Erf.F32.Data.words T512 words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (valM m Erf.F32.Data.words T512 words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - erfcx (F32.val x)| ≤
        1 / 2 ^ 49 * erfcx (F32.val x) := by
  have hw := F32.bits32_lt x
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  have hab := F32.toNatBits_abs32 x
  have h0 : F32.val x ≠ 0 := by
    intro h; have := F32.word_zero hx h; omega
  have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact abs_pos.2 h0
  have hA := word_A (ExecFloat.Binary.abs x)
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  set w := ExecFloat.Binary.toNatBits x with hwd
  rw [hab] at hA
  unfold valM
  dsimp only
  rw [Mathri.Erfc.mask_eq w hw, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega : w % 2 ^ 31 < 2 ^ 32),
    ite_eq_right (by unfold wNear; omega), hA]
  by_cases hs : w % 2 ^ 31 < Erf.wSmall
  · rw [ite_eq_left hs]
    have h := small_spec m haf hap (by rw [hab]; exact hs)
    dsimp only at h
    rw [hab, hav] at h
    by_cases hp : w < 0x80000000
    · rw [ite_eq_left hp]
      have := h.1
      rwa [abs_of_nonneg (s1 hp)] at this
    · rw [ite_eq_right hp]
      have := h.2
      rwa [abs_of_nonpos (s2 (by omega)), neg_neg] at this
  · rw [ite_eq_right hs]
    unfold Erf.wSmall at hs
    by_cases hp : w < 0x80000000
    · rw [ite_eq_left hp]
      have hx0 := s1 hp
      by_cases ht : w % 2 ^ 31 < wTiny
      · rw [ite_eq_left ht]
        obtain ⟨f, e, -⟩ := Mathri.Erfc.cells_spec m haf hap (by rw [hab]; omega)
          (by rw [hab]; exact ht)
        rw [hab, hav, abs_of_nonneg hx0] at e
        rw [hab] at f
        refine ⟨f, e.trans ?_⟩
        have hB : (erfcxB : ℝ) = 1 / 2 ^ 50 := by unfold erfcxB; push_cast; ring
        rw [hB]
        exact mul_le_mul_of_nonneg_right (by norm_num) (erfcx_pos _).le
      · rw [ite_eq_right ht]
        unfold wTiny at ht
        have hb := Mathri.Erfc.le_abs_word hx (by norm_num) Mathri.Erfc.wa_tiny
          (by rw [← hwd]; omega)
        have h := asym_spec m haf (by rw [hav]; exact hb)
        rwa [hav, abs_of_nonneg hx0] at h
    · rw [ite_eq_right hp]
      have ho : w % 2 ^ 31 < wOver := by
        rcases hin with h | h
        · exact absurd h hp
        · exact h
      rw [ite_eq_left ho]
      have h := neg_spec m haf hap (by rw [hab]; omega) (by rw [hab]; exact ho)
      dsimp only at h
      rwa [hab, hav, abs_of_nonpos (s2 (by omega)), neg_neg] at h

end Mathri.Special.Erfcx
