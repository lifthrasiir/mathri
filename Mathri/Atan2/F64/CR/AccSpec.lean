/-
The accurate path of the binary64 `atan2`, on the binary64 `A ≤ B` of the tail: when the rounding test
passes (the word is not `0`), `a2Acc` gives the word of `RN(a2G xpos inv (arctan (A/B)))`, for `1/2 ≤ B < 1` and
`A/B ≥ 2^-57` (`a2Acc_exact`). No axiom: the test is checked at run time.
-/
module

public import Mathri.Atan2.F64.CR.AccQuad
public import Mathri.Real.Atan
public import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (arcM arcE)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The decoded positive normal input: `x = M·2^(E-1075)`. -/
private theorem a2Acc_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 1000 ≤ val x) :
    1 ≤ a2E (ExecFloat.Binary.toNatBits x) ∧
      val x = (a2M (ExecFloat.Binary.toNatBits x) : ℝ) *
        2 ^ ((a2E (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hn : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have h1 := abs_val_lt_of_word (x := x) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 1000 := by
      rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 : |val x| = val x := abs_of_pos (lt_of_lt_of_le (by positivity) hlo)
    rw [h3] at h1
    exact absurd (h1.trans_le h2) (not_lt.2 hlo)
  have hv := val_word hx hn
  rw [← hw] at hv
  have hpos : 0 < val x := lt_of_lt_of_le (by positivity) hlo
  have habs : val x = wordAbs (w % 2 ^ 63) := by
    have : |val x| = wordAbs (w % 2 ^ 63) := by
      rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
    rwa [abs_of_pos hpos] at this
  have hwa : wordAbs (w % 2 ^ 63) = (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075) := by
    unfold wordAbs arcM arcE
    rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  refine ⟨?_, habs.trans hwa⟩
  unfold a2E arcE; omega

/-- The parts of `A`, `B`: `d = E_B - E_A ≤ 57` and `A/B = M_A/(M_B·2^d)`. -/
private theorem a2_parts {Ma Mb Ea Eb : ℕ} (hMa : 2 ^ 52 ≤ Ma) (hMa2 : Ma < 2 ^ 53) (hMb : 2 ^ 52 ≤ Mb)
    (hMb2 : Mb < 2 ^ 53) {A B : ℝ} (hA : A = Ma * 2 ^ ((Ea : ℤ) - 1075))
    (hB : B = Mb * 2 ^ ((Eb : ℤ) - 1075)) (hAB : A ≤ B) (hq : 1 / 2 ^ 57 ≤ A / B) :
    Ea ≤ Eb ∧ Eb - Ea ≤ 57 ∧ A / B = (Ma : ℝ) / (Mb * 2 ^ (Eb - Ea)) := by
  have hMa' : (2 : ℝ) ^ 52 ≤ Ma := by exact_mod_cast hMa
  have hMa2' : (Ma : ℝ) < 2 ^ 53 := by exact_mod_cast hMa2
  have hMb' : (2 : ℝ) ^ 52 ≤ Mb := by exact_mod_cast hMb
  have hMb2' : (Mb : ℝ) < 2 ^ 53 := by exact_mod_cast hMb2
  have hle : Ea ≤ Eb := by
    by_contra h
    have e : (2 : ℝ) ^ ((Ea : ℤ) - 1075) = 2 ^ ((Eb : ℤ) - 1075) * 2 ^ (Ea - Eb) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast [show Eb ≤ Ea by omega]
      ring
    have h1 : (2 : ℝ) ≤ 2 ^ (Ea - Eb) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Ea - Eb) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp : (0 : ℝ) < 2 ^ ((Eb : ℤ) - 1075) := by positivity
    rw [hA, e] at hAB; rw [hB] at hAB
    have : (Mb : ℝ) * 2 ^ ((Eb : ℤ) - 1075) < Ma * (2 ^ ((Eb : ℤ) - 1075) * 2 ^ (Ea - Eb)) := by
      have m : (Mb : ℝ) < Ma * 2 ^ (Ea - Eb) := by nlinarith only [hMa', hMb2', h1]
      nlinarith only [m, hp]
    linarith only [this, hAB]
  have hq' : A / B = (Ma : ℝ) / (Mb * 2 ^ (Eb - Ea)) := by
    have e : (2 : ℝ) ^ ((Eb : ℤ) - 1075) = 2 ^ ((Ea : ℤ) - 1075) * 2 ^ (Eb - Ea) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast [hle]; ring
    rw [hA, hB, e]
    have : (0 : ℝ) < 2 ^ ((Ea : ℤ) - 1075) := by positivity
    field_simp
  refine ⟨hle, ?_, hq'⟩
  by_contra h
  rw [hq'] at hq
  have h1 : (2 : ℝ) ^ 58 ≤ 2 ^ (Eb - Ea) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < Mb * 2 ^ (Eb - Ea) := by positivity
  rw [le_div_iff₀ hpos] at hq
  have : (Mb : ℝ) * 2 ^ 58 ≤ Mb * 2 ^ (Eb - Ea) := mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith only [hq, this, hMa2', hMb']

/-- `t = arctan Q` with `r = Q·2^d ∈ [1/2, 2)`, `Q ≤ 1`: `1/3 ≤ t·2^d < 2`. -/
private theorem a2_t_bounds {Q s : ℝ} (hs : 1 ≤ s) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hr1 : 1 / 2 ≤ Q * s)
    (hr2 : Q * s < 2) :
    1 / 3 ≤ Real.arctan Q * s ∧ Real.arctan Q * s < 2 := by
  have hl := Mathri.Real.div_one_add_sq_le_arctan hQ0
  have hu := Real.arctan_le_self hQ0
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  constructor
  · have hQ2 : Q ^ 2 ≤ Q * s := by nlinarith only [hQ0, hQ1, hs]
    have h1 : Q / (1 + Q ^ 2) * s ≤ Real.arctan Q * s := mul_le_mul_of_nonneg_right hl hs0.le
    have h2 : 1 / 3 ≤ Q / (1 + Q ^ 2) * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith only [hQ2, hr1]
    linarith only [h1, h2]
  · have := mul_le_mul_of_nonneg_right hu hs0.le
    linarith only [this, hr2]

/-- What the accurate path computes on `A ≤ B`: the program's precondition, and the value rounded
within `bErr` of the result scaled. -/
theorem a2Acc_core {D : A2AccData} (hD : A2AccInst D) {a b : Binary64} (ha : Fin64 a)
    (hb : Fin64 b) (ha0 : 0 < val a) (hab : val a ≤ val b) (hb1 : 1 / 2 ≤ val b)
    (hq : 1 / 2 ^ 57 ≤ val a / val b) (xpos inv : Bool) :
    let N := a2N D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv
    A2AccPre D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv ∧
      2 ^ 252 ≤ N.1 ∧ N.2 ≤ 57 ∧
      |(N.1 : ℝ) - a2G xpos inv (Real.arctan (val a / val b)) * 2 ^ (254 + N.2)| ≤ bErr := by
  intro N
  have hbpos : 0 < val b := lt_of_lt_of_le ha0 hab
  have halo : 1 / 2 ^ 1000 ≤ val a := by
    have h1 : 1 / 2 ^ 57 * val b ≤ val a := by rwa [le_div_iff₀ hbpos] at hq
    nlinarith only [h1, hb1]
  obtain ⟨-, hA⟩ := a2Acc_word ha halo
  obtain ⟨-, hB⟩ := a2Acc_word hb (le_trans (by norm_num) hb1)
  have hQ1 : val a / val b ≤ 1 := by rw [div_le_one hbpos]; exact hab
  have hQ0 : 0 ≤ val a / val b := by positivity
  unfold A2AccPre
  simp only [N]
  dsimp only [a2N, a2Th]
  generalize ExecFloat.Binary.toNatBits a = wa at hA ⊢
  generalize ExecFloat.Binary.toNatBits b = wb at hB ⊢
  have hMa : 2 ^ 52 ≤ a2M wa := by unfold a2M arcM; omega
  have hMa2 : a2M wa < 2 ^ 53 := by
    unfold a2M arcM; have := Nat.mod_lt wa (show 0 < 2 ^ 52 by norm_num); omega
  have hMb : 2 ^ 52 ≤ a2M wb := by unfold a2M arcM; omega
  have hMb2 : a2M wb < 2 ^ 53 := by
    unfold a2M arcM; have := Nat.mod_lt wb (show 0 < 2 ^ 52 by norm_num); omega
  obtain ⟨hle, hd, hQ⟩ := a2_parts hMa hMa2 hMb hMb2 hA hB hab hq
  generalize val a / val b = Q at hQ hQ0 hQ1 ⊢
  generalize a2E wb - a2E wa = d at hd hQ ⊢
  generalize a2M wa = Ma at hMa hMa2 hQ ⊢
  generalize a2M wb = Mb at hMb hMb2 hQ ⊢
  -- `θ'`
  have hY : Ma * 2 ^ 202 = Ma * 2 ^ (202 - d) * 2 ^ d := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have hMb0 : (0 : ℝ) < Mb := by positivity
  have hYX : Ma * 2 ^ (202 - d) ≤ Mb * 2 ^ 202 := by
    have h1 : (Ma : ℝ) ≤ Mb * 2 ^ d := by
      rw [hQ, div_le_one (by positivity)] at hQ1; exact hQ1
    have h1' : Ma ≤ Mb * 2 ^ d := by exact_mod_cast h1
    calc Ma * 2 ^ (202 - d) ≤ Mb * 2 ^ d * 2 ^ (202 - d) := Nat.mul_le_mul_right _ h1'
      _ = Mb * 2 ^ 202 := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have hth := bTheta_spec hD (X := Mb * 2 ^ 202) (Y := Ma * 2 ^ (202 - d)) (d := d)
    (by unfold bF; omega) (by unfold bF; omega) (by positivity) hYX (by rw [← hY]; omega)
  rw [← hY] at hth
  have hYQ : ((Ma * 2 ^ (202 - d) : ℕ) : ℝ) / ((Mb * 2 ^ 202 : ℕ) : ℝ) = Q := by
    have e : (2 : ℝ) ^ 202 = 2 ^ (202 - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
    rw [hQ, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, e]
    field_simp
  rw [hYQ] at hth
  -- `t`
  have hs1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hr : Q * 2 ^ d = (Ma : ℝ) / Mb := by rw [hQ]; field_simp
  have hMa' : (2 : ℝ) ^ 52 ≤ Ma := by exact_mod_cast hMa
  have hMa2' : (Ma : ℝ) < 2 ^ 53 := by exact_mod_cast hMa2
  have hMb' : (2 : ℝ) ^ 52 ≤ Mb := by exact_mod_cast hMb
  have hMb2' : (Mb : ℝ) < 2 ^ 53 := by exact_mod_cast hMb2
  have hr1 : 1 / 2 ≤ Q * 2 ^ d := by
    rw [hr, le_div_iff₀ hMb0]; linarith only [hMa', hMb2']
  have hr2 : Q * 2 ^ d < 2 := by
    rw [hr, div_lt_iff₀ hMb0]; linarith only [hMa2', hMb']
  obtain ⟨hts, hts2⟩ := a2_t_bounds hs1 hQ0 hQ1 hr1 hr2
  have ht1 := Mathri.Real.arctan_le_pi_div_four hQ1
  obtain ⟨h1, h2, he, herr⟩ := b_quad hD ht1 hts hts2 hth xpos inv
  refine ⟨⟨hd, ?_, h2⟩, h1, by omega, herr⟩
  -- `θ' < 2^256`
  have hT2 : Real.arctan Q * 2 ^ d * 2 ^ 254 ≤ 2 * 2 ^ 254 :=
    mul_le_mul_of_nonneg_right hts2.le (by positivity)
  have hT : Real.arctan Q * 2 ^ d * 2 ^ 254 / 2 ^ 237 ≤ 2 ^ 18 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hT2]
  have h3 := (abs_le.1 hth).2
  have h4 := lt_of_le_of_lt (sub_le_iff_le_add.1 h3)
    (show Real.arctan Q * 2 ^ d * 2 ^ 254 / 2 ^ 237 + 125 + Real.arctan Q * 2 ^ d * 2 ^ 254 <
      (2 : ℝ) ^ 256 by linarith only [hT, hT2])
  exact_mod_cast h4

/-- **The accurate path is exact when its test passes**. -/
theorem a2Acc_exact {D : A2AccData} (hD : A2AccInst D) {a b : Binary64} (ha : Fin64 a)
    (hb : Fin64 b) (ha0 : 0 < val a) (hab : val a ≤ val b) (hb1 : 1 / 2 ≤ val b)
    (hq : 1 / 2 ^ 57 ≤ val a / val b) (xpos inv : Bool)
    (hF : a2Acc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv ≠ 0) :
    Fin64 (ExecFloat.Binary.ofNatBits
        (a2Acc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv) :
        Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        (a2Acc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv) :
        Binary64) = Model.roundAt fmt (a2G xpos inv (Real.arctan (val a / val b))) := by
  obtain ⟨⟨-, -, h2⟩, h1, he, herr⟩ := a2Acc_core hD ha hb ha0 hab hb1 hq xpos inv
  exact a2Out_round h1 h2 (by omega) hF herr

/-- **The accurate path does not fail** where everything within `2^-224` of the target, relatively,
rounds alike. -/
theorem a2Acc_ne {D : A2AccData} (hD : A2AccInst D) {a b : Binary64} (ha : Fin64 a)
    (hb : Fin64 b) (ha0 : 0 < val a) (hab : val a ≤ val b) (hb1 : 1 / 2 ≤ val b)
    (hq : 1 / 2 ^ 57 ≤ val a / val b) (xpos inv : Bool)
    (hT : Model.roundAt fmt (a2G xpos inv (Real.arctan (val a / val b)) -
        |a2G xpos inv (Real.arctan (val a / val b))| / 2 ^ 224) =
      Model.roundAt fmt (a2G xpos inv (Real.arctan (val a / val b)) +
        |a2G xpos inv (Real.arctan (val a / val b))| / 2 ^ 224)) :
    a2Acc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv ≠ 0 := by
  obtain ⟨⟨-, -, h2⟩, h1, he, herr⟩ := a2Acc_core hD ha hb ha0 hab hb1 hq xpos inv
  exact fun hF => a2Out_tmd h1 h2 (by omega) hF herr hT

end Mathri.Atan2
