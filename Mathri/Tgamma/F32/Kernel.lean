/-
The general path of the binary32 `tgamma` kernel in any rounding mode (`genM_err`): for a binary32
`x` with `2^-18 ≤ |x|`, `-42.5 ≤ x < 35.5`, not a pole, `genM` is finite and within `2^-48·|Γ(x)|`
of `Γ(x)` on `[-2.5, 6.5)` (the short products) and `2^-46·|Γ(x)|` elsewhere, given a polynomial
`P` within `E` of `Γ(3 + t)` on `|t| ≤ 1/2` (`PolyOK`).
-/
module

public import Mathri.Tgamma.F32.Fn
public import Mathri.Real.ListPoly
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathri.Tgamma.F32.Red
import Mathri.Tgamma.F32.Prod
import Mathri.Tgamma.F32.Block
import Mathri.Tgamma.F32.Err

@[expose] public section

namespace Mathri.Tgamma

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM hornerR hornerB hornerE hornerR_le hornerM_err hornerFM
  hornerFM_err)
open Mathri.Real (pv)

theorem hornerR_eq_pv (r : ℝ) : ∀ cs : List ℚ, hornerR r cs = pv cs r
  | [] => by simp [hornerR]
  | [c] => by simp [hornerR]
  | c :: d :: cs => by
    simp only [hornerR, hornerR_eq_pv r (d :: cs), Mathri.Real.pv_cons]

/-- What the general path needs of the coefficients `cs` of `P` (the words `W.P`): `P` within `E`
of `Γ(3 + t)` on `|t| ≤ 1/2`, `Γ(3 + t) ≥ 1.3` there, and Horner's scheme accurate enough: `P`
within the relative error `ep` (`11 / 2^53` for the long polynomial: `PolyOK`; a shorter one has a
larger `E` and `ep`, and a kernel `2·(ep - 11 / 2^53)` less accurate: `kerBe`). -/
structure PolyOKe (W : TgWords) (cs : List ℚ) (E ep : ℚ) : Prop where
  dec : List.Forall₂ (fun w c => decodes w c = true) W.P cs
  small : ∀ c ∈ cs, |c| ≤ 8
  ne : cs ≠ []
  approx : ∀ h : ℝ, |h| ≤ 1 / 2 → |pv cs h - Real.Gamma (3 + h)| ≤ E ∧ (13 / 10 : ℝ) ≤ Real.Gamma (3 + h)
  ep_ge : 11 / 2 ^ 53 ≤ ep
  err : hornerE (1 / 2) cs + E ≤ 13 / 10 * ep
  bnd : hornerB (1 / 2) cs + E ≤ 4

/-- The long polynomial: the relative error `11 / 2^53`. -/
abbrev PolyOK (W : TgWords) (cs : List ℚ) (E : ℚ) : Prop := PolyOKe W cs E (11 / 2 ^ 53)

/-! ## The products' magnitudes -/

theorem num_bounds {X : ℝ} {k : ℤ} (hk1 : k ≤ X - 5 / 2) (hk0 : 0 ≤ k) (hk : k ≤ 32)
    (hhi : X < 71 / 2) :
    1 ≤ |∏ j ∈ range k.toNat, (X - (j + 1))| ∧ |∏ j ∈ range k.toNat, (X - (j + 1))| ≤ 2 ^ 200 := by
  rw [abs_prod]
  have hK : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
  have hf : ∀ j ∈ range k.toNat, 1 ≤ |X - (j + 1)| ∧ |X - (j + 1)| ≤ 64 := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ k := by
      have := mem_range.1 hj; rw [← hK]; exact_mod_cast this
    have hpos : 1 ≤ X - (j + 1) := by linarith only [hk1, hj']
    rw [abs_of_pos (by linarith only [hpos])]
    constructor <;> linarith [(j : ℕ).cast_nonneg (α := ℝ)]
  constructor
  · calc (1 : ℝ) = ∏ _j ∈ range k.toNat, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) (fun j hj => (hf j hj).1)
  · calc ∏ j ∈ range k.toNat, |X - (j + 1)| ≤ ∏ _j ∈ range k.toNat, (64 : ℝ) :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j hj => (hf j hj).2)
      _ = 64 ^ k.toNat := by simp
      _ ≤ 64 ^ 32 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 2 ^ 200 := by norm_num

theorem den_bounds {X : ℝ} {k : ℤ} (hk1 : k ≤ X - 5 / 2) (hk2 : X - 5 / 2 < k + 1) (hk0 : -45 ≤ k)
    (hneg : k < 0) (hreg : ∀ n : ℕ, X ≠ -(n : ℝ)) {M : ℤ} (hM : X = M * 2 ^ (-41 : ℤ)) :
    1 / 2 ^ 90 ≤ |∏ j ∈ range (-k).toNat, (X + j)| ∧ |∏ j ∈ range (-k).toNat, (X + j)| ≤ 2 ^ 300 := by
  rw [abs_prod]
  set n := (-k).toNat with hnd
  have hn : (n : ℤ) = -k := Int.toNat_of_nonneg (by omega)
  have hnR : (n : ℝ) = -k := by exact_mod_cast hn
  have hk0' : (-45 : ℝ) ≤ k := by exact_mod_cast hk0
  have hup : ∀ j ∈ range n, |X + j| ≤ 64 := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ n := by have := mem_range.1 hj; exact_mod_cast this
    rw [abs_le]; constructor <;> linarith [(j : ℕ).cast_nonneg (α := ℝ)]
  have hlo : ∀ j ∈ range n, (if j + 3 = n then (1 / 2 ^ 41 : ℝ) else 1 / 2) ≤ |X + j| := by
    intro j hj
    split_ifs with h3
    · have hj : (j : ℝ) = n - 3 := by
        have : ((j + 3 : ℕ) : ℝ) = n := by rw [h3]
        push_cast at this; linarith only [this]
      have hne : X + j ≠ 0 := fun h => hreg j (by linarith only [h])
      have e : X + j = ((M + j * 2 ^ 41 : ℤ) : ℝ) * 2 ^ (-41 : ℤ) := by
        rw [hM]; push_cast
        have h1 : (2 : ℝ) ^ (-41 : ℤ) * 2199023255552 = 1 := by norm_num
        linear_combination (-(j : ℝ)) * h1
      rw [e] at hne ⊢
      have hi : M + j * 2 ^ 41 ≠ 0 := fun h => hne (by rw [h]; simp)
      have : (1 : ℝ) ≤ |((M + j * 2 ^ 41 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-41 : ℤ))]
      have h41 : (2 : ℝ) ^ (-41 : ℤ) = 1 / 2 ^ 41 := by norm_num
      rw [h41]
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 2 ^ 41 by norm_num)
      linarith only [this]
    · -- `X + j` lies within `1/2` of the nonzero integer `j + k + 3`
      have hi : (j : ℤ) + k + 3 ≠ 0 := by omega
      rcases lt_or_gt_of_ne hi with h | h
      · have : (j : ℝ) + k + 3 ≤ -1 := by exact_mod_cast (show (j : ℤ) + k + 3 ≤ -1 by omega)
        rw [abs_of_neg (by linarith only [hk2, this])]; linarith only [hk2, this]
      · have : (1 : ℝ) ≤ j + k + 3 := by exact_mod_cast (show (1 : ℤ) ≤ j + k + 3 by omega)
        rw [abs_of_pos (by linarith only [hk1, this])]; linarith only [hk1, this]
  constructor
  · have hp := prod_le_prod₀ (fun j _ => by split_ifs <;> norm_num) hlo
    refine le_trans ?_ hp
    rw [prod_ite]
    simp only [prod_const]
    have hc1 : ((range n).filter fun j => j + 3 = n).card ≤ 1 :=
      card_le_one.2 fun a ha b hb => by simp at ha hb; omega
    have hc2 : ((range n).filter fun j => ¬ j + 3 = n).card ≤ 45 :=
      (card_filter_le _ _).trans (by simp; omega)
    have h1 : (1 / 2 ^ 41 : ℝ) ≤ (1 / 2 ^ 41) ^ ((range n).filter fun j => j + 3 = n).card := by
      interval_cases ((range n).filter fun j => j + 3 = n).card <;> norm_num
    have h2 : (1 / 2 : ℝ) ^ 45 ≤ (1 / 2) ^ ((range n).filter fun j => ¬ j + 3 = n).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hc2
    calc (1 : ℝ) / 2 ^ 90 ≤ 1 / 2 ^ 41 * (1 / 2) ^ 45 := by norm_num
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
  · calc ∏ j ∈ range n, |X + j| ≤ ∏ _j ∈ range n, (64 : ℝ) :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) hup
      _ = 64 ^ n := by simp
      _ ≤ 64 ^ 45 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 2 ^ 300 := by norm_num

/-! ## The general path -/

private theorem rho_small {n : ℕ} (hn : n ≤ 45) :
    0 ≤ relE n + absE n / 1 ∧ relE n + absE n / 1 ≤ 1 / 100 ∧
      0 ≤ relE n + absE n / (1 / 2 ^ 90) ∧ relE n + absE n / (1 / 2 ^ 90) ≤ 1 / 100 := by
  have h1 := relE_nonneg n
  have h2 : 0 ≤ absE n := by unfold absE η; positivity
  have h3 := relE_mono hn
  have h4 := absE_mono hn
  have h5 : relE 45 + absE 45 * 2 ^ 90 ≤ 1 / 100 := by unfold relE absE u η; norm_num
  have h6 : absE n * 2 ^ 90 ≤ absE 45 * 2 ^ 90 := mul_le_mul_of_nonneg_right h4 (by norm_num)
  have h7 : absE n ≤ absE n * 2 ^ 90 := le_mul_of_one_le_right h2 (by norm_num)
  rw [div_one, div_div_eq_mul_div, div_one]
  refine ⟨by positivity, by linarith only [h3, h5, h6, h7], by positivity, by linarith only [h3, h5, h6]⟩

/-- The branch condition of `genM`: the short products for `-5 ≤ k ≤ 3`. -/
private theorem short_iff {ko : BitVec 32} {k : ℤ} (hko : ko.toNat = (k + 64).toNat) (hk0 : -45 ≤ k)
    (hk : k ≤ 33) : (ko - 59#32).toNat < (9#32).toNat ↔ (-5 ≤ k ∧ k ≤ 3) := by
  rw [BitVec.toNat_sub, hko]
  simp only [BitVec.toNat_ofNat]
  omega

/-- One branch of the general path: `(p·N)/D` with the node counts of `k`. -/
private theorem branch (m : Mode) {p Nc Dc : Binary64} {G3 X ep : ℝ} {k : ℤ}
    (hp : Fin64 p) (hpe : |val p - G3| ≤ ep * |G3|) (hep : 0 ≤ ep ∧ ep ≤ 1 / 100)
    (hG : 13 / 10 ≤ G3) (hG4 : G3 ≤ 4)
    (hk0 : -45 ≤ k) (hk32 : k ≤ 32)
    (hN : ONode k.toNat Nc (∏ j ∈ range k.toNat, (X - (j + 1))))
    (hD : ONode (-k).toNat Dc (∏ j ∈ range (-k).toNat, (X + j)))
    (hNb : 1 ≤ |∏ j ∈ range k.toNat, (X - (j + 1))| ∧ |∏ j ∈ range k.toNat, (X - (j + 1))| ≤ 2 ^ 200)
    (hDb : 1 / 2 ^ 90 ≤ |∏ j ∈ range (-k).toNat, (X + j)| ∧
      |∏ j ∈ range (-k).toNat, (X + j)| ≤ 2 ^ 300)
    (hch : Real.Gamma X * ∏ j ∈ range (-k).toNat, (X + j) =
      G3 * ∏ j ∈ range k.toNat, (X - (j + 1))) :
    Fin64 (div64M m (mul64M m p Nc) Dc) ∧
      |val (div64M m (mul64M m p Nc) Dc) - Real.Gamma X| ≤
        etot ep (relE k.toNat + absE k.toNat / 1)
          (relE (-k).toNat + absE (-k).toNat / (1 / 2 ^ 90)) * |Real.Gamma X| := by
  set N := ∏ j ∈ range k.toNat, (X - (j + 1))
  set D := ∏ j ∈ range (-k).toNat, (X + j)
  obtain ⟨hNf, hNe⟩ := onode_rel (by norm_num) hNb.1 hN
  obtain ⟨hDf, hDe⟩ := onode_rel (by positivity) hDb.1 hD
  have hD0 : D ≠ 0 := by intro h; have := hDb.1; rw [h, abs_zero] at this; norm_num at this
  have hΓ : Real.Gamma X = G3 * N / D := by rw [eq_div_iff hD0]; exact hch
  obtain ⟨r1, r2, r3, r4⟩ := rho_small (n := k.toNat) (by omega)
  obtain ⟨s1, s2, s3, s4⟩ := rho_small (n := (-k).toNat) (by omega)
  rw [hΓ]
  exact assemble m hp hpe (by linarith only [hG]) hG4 hep hNf hNe hNb.1 hNb.2 ⟨r1, r2⟩
    hDf hDe hDb.1 hDb.2 ⟨s3, s4⟩

/-- The total error where `-5 ≤ k ≤ 3`. -/
private theorem etot_short_k {k : ℤ} (hc : -5 ≤ k ∧ k ≤ 3) :
    etot (11 / 2 ^ 53) (relE k.toNat + absE k.toNat / 1)
      (relE (-k).toNat + absE (-k).toNat / (1 / 2 ^ 90)) ≤ 1 / 2 ^ 48 := by
  refine (etot_mono (by norm_num) (rho_small (by omega)).1 ?_ ?_
    (by linarith only [(rho_small (n := 5) (by norm_num)).2.2.2])).trans etot_short
  · exact add_le_add (relE_mono (by omega)) (div_le_div_of_nonneg_right (absE_mono (by omega)) (by norm_num))
  · exact add_le_add (relE_mono (by omega)) (div_le_div_of_nonneg_right (absE_mono (by omega)) (by norm_num))

/-- The total error for `-45 ≤ k ≤ 32`. -/
private theorem etot_long_k {k : ℤ} (hk0 : -45 ≤ k) (hk32 : k ≤ 32) :
    etot (11 / 2 ^ 53) (relE k.toNat + absE k.toNat / 1)
      (relE (-k).toNat + absE (-k).toNat / (1 / 2 ^ 90)) ≤ 1 / 2 ^ 46 := by
  rcases le_or_gt 0 k with h | h
  · refine (etot_mono (by norm_num) (rho_small (by omega)).1 ?_ ?_
      (by linarith only [(rho_small (n := 0) (by norm_num)).2.2.2])).trans etot_longN
    · exact add_le_add (relE_mono (by omega)) (div_le_div_of_nonneg_right (absE_mono (by omega)) (by norm_num))
    · rw [show (-k).toNat = 0 by omega]
  · refine (etot_mono (by norm_num) (rho_small (by omega)).1 ?_ ?_
      (by linarith only [(rho_small (n := 45) (by norm_num)).2.2.2])).trans etot_longD
    · rw [show k.toNat = 0 by omega]
    · exact add_le_add (relE_mono (by omega)) (div_le_div_of_nonneg_right (absE_mono (by omega)) (by norm_num))

/-- The total error of the general path, for a polynomial of relative error `ep`. -/
private theorem etot_ep {ep a b c : ℝ} (hep : 11 / 2 ^ 53 ≤ ep)
    (hN : 0 ≤ a ∧ a ≤ 1 / 100) (hD : 0 ≤ b ∧ b ≤ 1 / 100) (h : etot (11 / 2 ^ 53) a b ≤ c) :
    etot ep a b ≤ c + 2 * (ep - 11 / 2 ^ 53) := by
  unfold etot at h ⊢
  have hu : 0 ≤ 2 * u + 2 * η * 4 := by unfold u η; positivity
  have hu' : 0 ≤ 2 * u + 2 * η * 2 ^ 400 := by unfold u η; positivity
  have hu1 : 2 * u + 2 * η * 4 ≤ 1 / 100 := by unfold u η; norm_num
  have hu2 : 2 * u + 2 * η * 2 ^ 400 ≤ 1 / 100 := by unfold u η; norm_num
  set K : ℝ := (1 + a) * (1 + (2 * u + 2 * η * 4)) / (1 - b) * (1 + (2 * u + 2 * η * 2 ^ 400))
    with hK
  have hb : 0 < 1 - b := by linarith only [hD.2]
  have hK2 : K ≤ 2 := by
    have h1 : (1 + a) * (1 + (2 * u + 2 * η * 4)) ≤ 101 / 100 * (101 / 100) := by
      apply mul_le_mul <;> linarith only [hN.2, hu1, hN.1, hu]
    have h2 : (1 + a) * (1 + (2 * u + 2 * η * 4)) / (1 - b) ≤ 101 / 100 * (101 / 100) / (1 - 1 / 100) :=
      div_le_div₀ (by norm_num) h1 (by norm_num) (by linarith only [hD.2])
    have := mul_le_mul h2 (show 1 + (2 * u + 2 * η * 2 ^ 400) ≤ 101 / 100 by linarith only [hu2])
      (by linarith only [hu']) (by norm_num)
    rw [hK]
    linarith only [this]
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hN.1]) (by linarith only [hu]))
      hb.le) (by linarith only [hu'])
  have e1 : (1 + ep) * (1 + a) * (1 + (2 * u + 2 * η * 4)) / (1 - b) *
      (1 + (2 * u + 2 * η * 2 ^ 400)) = (1 + ep) * K := by rw [hK]; ring
  have e0 : (1 + 11 / 2 ^ 53) * (1 + a) * (1 + (2 * u + 2 * η * 4)) / (1 - b) *
      (1 + (2 * u + 2 * η * 2 ^ 400)) = (1 + 11 / 2 ^ 53) * K := by rw [hK]; ring
  rw [e1]; rw [e0] at h
  have := mul_nonneg (sub_nonneg.2 hep) (sub_nonneg.2 hK2)
  linarith only [h, this]

private theorem etot_ep_short {k : ℤ} {ep : ℝ} (hc : -5 ≤ k ∧ k ≤ 3) (hep : 11 / 2 ^ 53 ≤ ep) :
    etot ep (relE k.toNat + absE k.toNat / 1)
      (relE (-k).toNat + absE (-k).toNat / (1 / 2 ^ 90)) ≤ 1 / 2 ^ 48 + 2 * (ep - 11 / 2 ^ 53) :=
  etot_ep hep (by have := rho_small (n := k.toNat) (by omega); exact ⟨this.1, this.2.1⟩)
    (by have := rho_small (n := (-k).toNat) (by omega); exact ⟨this.2.2.1, this.2.2.2⟩)
    (etot_short_k hc)

private theorem etot_ep_long {k : ℤ} {ep : ℝ} (hk0 : -45 ≤ k) (hk32 : k ≤ 32)
    (hep : 11 / 2 ^ 53 ≤ ep) :
    etot ep (relE k.toNat + absE k.toNat / 1)
      (relE (-k).toNat + absE (-k).toNat / (1 / 2 ^ 90)) ≤ 1 / 2 ^ 46 + 2 * (ep - 11 / 2 ^ 53) :=
  etot_ep hep (by have := rho_small (n := k.toNat) (by omega); exact ⟨this.1, this.2.1⟩)
    (by have := rho_small (n := (-k).toNat) (by omega); exact ⟨this.2.2.1, this.2.2.2⟩)
    (etot_long_k hk0 hk32)

/-- **The general path in any mode.** -/
theorem genM_err_gen (m : Mode) (W : TgWords) {cs : List ℚ} {E ep : ℚ} (hP : PolyOKe W cs E ep)
    (hep1 : (ep : ℝ) ≤ 1 / 100)
    {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|) (hlo : -85 / 2 ≤ F32.val x)
    (hhi : F32.val x < 71 / 2) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    Fin64 (genM m W (extM m x)) ∧
      |val (genM m W (extM m x)) - Real.Gamma (F32.val x)| ≤
        ((if -5 / 2 ≤ F32.val x ∧ F32.val x < 13 / 2 then 1 / 2 ^ 48 else 1 / 2 ^ 46) +
          2 * ((ep : ℝ) - 11 / 2 ^ 53)) * |Real.Gamma (F32.val x)| := by
  obtain ⟨k, hk1, hk2, hk0, hk33, htf, htv, hko⟩ := red_spec m hx hsm hlo (by linarith only [hhi])
  set X := F32.val x with hXd
  have hk32 : k ≤ 32 := by
    have : (k : ℝ) < 33 := by linarith only [hhi, hk1]
    have : k < 33 := by exact_mod_cast this
    omega
  set t := X - k - 3 with htd
  have ht : |t| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith only [hk1, hk2]
  -- the polynomial
  obtain ⟨hpf, hpe⟩ : Fin64 (hornerW m W (redT m (extM m x))) ∧
      |val (hornerW m W (redT m (extM m x))) - hornerR (val (redT m (extM m x))) cs| ≤
        hornerE (1 / 2) cs := by
    unfold hornerW
    split_ifs
    · exact hornerFM_err m (R := 1 / 2) (by norm_num) (by norm_num) htf
        (by rw [htv]; push_cast; exact ht) hP.dec hP.small hP.ne
    · exact hornerM_err m (R := 1 / 2) (by norm_num) (by norm_num) htf
        (by rw [htv]; push_cast; exact ht) hP.dec hP.small hP.ne
  rw [hornerR_eq_pv, htv] at hpe
  obtain ⟨hap, hG3⟩ := hP.approx t ht
  have hB := hornerR_le (R := 1 / 2) (by norm_num) (r := t) (by push_cast; exact ht) cs
  rw [hornerR_eq_pv] at hB
  have hepR : (11 / 2 ^ 53 : ℝ) ≤ ep := by
    have h := (Rat.cast_le (K := ℝ)).2 hP.ep_ge; push_cast at h; exact h
  have herr : ((hornerE (1 / 2) cs : ℚ) : ℝ) + (E : ℝ) ≤ 13 / 10 * ep := by
    have h := (Rat.cast_le (K := ℝ)).2 hP.err; push_cast at h; exact h
  have hbnd : ((hornerB (1 / 2) cs : ℚ) : ℝ) + (E : ℝ) ≤ 4 := by
    have h := (Rat.cast_le (K := ℝ)).2 hP.bnd; push_cast at h; exact h
  set G3 := Real.Gamma (3 + t)
  have hG4 : G3 ≤ 4 := by
    have := (abs_le.1 hap).1
    have := le_abs_self (pv cs t)
    linarith
  have hpe' : |val (hornerW m W (redT m (extM m x))) - G3| ≤ ep * |G3| := by
    rw [abs_of_pos (show 0 < G3 by linarith only [hG3])]
    have h1 : |val (hornerW m W (redT m (extM m x))) - G3| ≤
        |val (hornerW m W (redT m (extM m x))) - pv cs t| + |pv cs t - G3| := abs_sub_le _ _ _
    have h3 : ep * (13 / 10) ≤ ep * G3 :=
      mul_le_mul_of_nonneg_left hG3 (by linarith only [hepR, show (0 : ℝ) ≤ 11 / 2 ^ 53 by norm_num])
    linarith only [hpe, herr, hap, h1, h3]
  -- the chain
  have hch := gamma_chain (X := X) (t := t) (k := k) (by rw [htd]; ring) (by linarith [(abs_le.1 ht).1]) hreg
  obtain ⟨M, hM⟩ := mult41 hx hsm
  rw [← hXd] at hM
  -- the products' bounds
  have hNb : 1 ≤ |∏ j ∈ range k.toNat, (X - (j + 1))| ∧ |∏ j ∈ range k.toNat, (X - (j + 1))| ≤ 2 ^ 200 := by
    rcases le_or_gt 0 k with h | h
    · exact num_bounds hk1 h hk32 hhi
    · rw [show k.toNat = 0 by omega]; norm_num
  have hDb : 1 / 2 ^ 90 ≤ |∏ j ∈ range (-k).toNat, (X + j)| ∧
      |∏ j ∈ range (-k).toNat, (X + j)| ≤ 2 ^ 300 := by
    rcases lt_or_ge k 0 with h | h
    · exact den_bounds hk1 hk2 hk0 h hreg hM
    · rw [show (-k).toNat = 0 by omega]; norm_num
  have hreg' : -5 / 2 ≤ X ∧ X < 13 / 2 ↔ (-5 ≤ k ∧ k ≤ 3) := by
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : (-6 : ℝ) < k := by linarith only [hk2, h1]
        have : -6 < k := by exact_mod_cast this
        omega
      · have : (k : ℝ) < 4 := by linarith only [hk1, h2]
        have : k < 4 := by exact_mod_cast this
        omega
    · rintro ⟨h1, h2⟩
      have h1' : (-5 : ℝ) ≤ k := by exact_mod_cast h1
      have h2' : (k : ℝ) ≤ 3 := by exact_mod_cast h2
      constructor <;> linarith only [hk1, h1', hk2, h2']
  unfold genM
  simp only []
  by_cases hc : -5 ≤ k ∧ k ≤ 3
  · rw [ite_eq_left ((short_iff hko hk0 hk33).2 hc), ite_eq_left (hreg'.2 hc)]
    have hN := num_spec m hx hsm (by linarith only [hhi]) hk1 hk0 hko (nN := 3) (dN := 2) (by norm_num)
      (by push_cast; omega) (by norm_num)
    have hD := den_spec m hx hsm hlo hk2 hk0 hko (nD := 5) (dD := 3) (by norm_num)
      (by push_cast; omega) (by norm_num)
    obtain ⟨hf, he⟩ := branch m hpf hpe' ⟨by linarith only [hepR, show (0 : ℝ) ≤ 11 / 2 ^ 53 by norm_num], hep1⟩ hG3 hG4 hk0 hk32 hN hD hNb hDb hch
    exact ⟨hf, he.trans (mul_le_mul_of_nonneg_right (etot_ep_short hc hepR) (abs_nonneg _))⟩
  · rw [ite_eq_right (mt (short_iff hko hk0 hk33).1 hc), ite_eq_right (mt hreg'.1 hc)]
    obtain ⟨huf, huv⟩ := u_spec m hx hsm hlo (by linarith only [hhi]) hk1 hk2 hk0 hk33 htf htv
    have hP := prodB_spec m hx hsm hlo (by linarith only [hhi]) hk1 hk2 hk0 hk32 hko huf huv
    have hN := numB_spec hk0 hko hP
    have hD := denB_spec hk0 hko hP
    obtain ⟨hf, he⟩ := branch m hpf hpe' ⟨by linarith only [hepR, show (0 : ℝ) ≤ 11 / 2 ^ 53 by norm_num], hep1⟩ hG3 hG4 hk0 hk32 hN hD hNb hDb hch
    exact ⟨hf, he.trans (mul_le_mul_of_nonneg_right (etot_ep_long hk0 hk32 hepR) (abs_nonneg _))⟩

/-- **The general path in any mode**, for the long polynomial. -/
theorem genM_err (m : Mode) (W : TgWords) {cs : List ℚ} {E : ℚ} (hP : PolyOK W cs E)
    {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|) (hlo : -85 / 2 ≤ F32.val x)
    (hhi : F32.val x < 71 / 2) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    Fin64 (genM m W (extM m x)) ∧
      |val (genM m W (extM m x)) - Real.Gamma (F32.val x)| ≤
        (if -5 / 2 ≤ F32.val x ∧ F32.val x < 13 / 2 then 1 / 2 ^ 48 else 1 / 2 ^ 46) *
          |Real.Gamma (F32.val x)| := by
  have := genM_err_gen (ep := 11 / 2 ^ 53) m W hP (by push_cast; norm_num) hx hsm hlo hhi hreg
  push_cast at this
  simpa only [sub_self, mul_zero, add_zero] using this

end Mathri.Tgamma
