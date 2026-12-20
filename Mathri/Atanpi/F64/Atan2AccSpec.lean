/-
The accurate path of the binary64 `atan2pi_cr` and `atan2pi_in` on the tail: `atan2`'s value `N`
(`Mathri.Atan2.a2N`), its product by `1/π` (`a2pN2`) and `atan2`'s outputs on it.

* `a2p_low`: `N ≥ (79/50)·2^252` (`a2p_prod`'s condition): for `x > 0`, `|y| < |x|` the value is
  `arctan(Q)·2^d ≥ 2/5` with `Q·2^d ∈ [1/2, 2)`, elsewhere at least `π/4`.
* `a2pAcc_exact`: where the word is not `0`, it is the word of `RN(a2G xpos inv (arctan Q)/π)`.
* `a2pAcc_ne`: it is not `0` where everything within `2^-224` of the result, relatively, rounds
  alike.
* `a2pAccIn_encl`: the interval version's word encloses the result where no binary64 lies within
  `2^-224` of it.
-/
module

public import Mathri.Atanpi.F64.Atan2AccOut
public import Mathri.Atan2.F64.IN.AccOut
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (arcM arcE)
open Mathri.Atan2 (A2AccData A2AccInst a2N a2E a2M a2G a2Out a2OutZ bErr)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The accurate path of `atan2pi_cr` on the words of `A ≤ B`: `a2Out` on `N₂`. -/
def a2pAcc (D : A2AccData) (wa wb : ℕ) (xpos inv : Bool) : ℕ :=
  a2Out (a2pN2 (a2N D wa wb xpos inv).1) (a2pE (a2N D wa wb xpos inv).2)

/-- The accurate path of `atan2pi_in`: `a2OutZ` on `N₂`, the word of the truncation. -/
def a2pAccIn (D : A2AccData) (wa wb : ℕ) (xpos inv : Bool) : ℕ :=
  a2OutZ (a2pN2 (a2N D wa wb xpos inv).1) (a2pE (a2N D wa wb xpos inv).2)

/-! ## The lower bound of `N` -/

/-- The decoded positive normal input (`Mathri.Atan2`'s private `a2Acc_word`). -/
theorem a2p_word_dec {x : Binary64} (hx : Fin64 x) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    val x = (arcM (ExecFloat.Binary.toNatBits x) : ℝ) *
        2 ^ ((arcE (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hpos : 0 < val x := lt_of_lt_of_le (by positivity) hlo
  have hn : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have h1 := abs_val_lt_of_word (x := x) (by omega)
    rw [abs_of_pos hpos] at h1
    exact absurd h1 (not_lt.2 hlo)
  have hv := val_word hx hn
  rw [← hw] at hv
  have habs : val x = wordAbs (w % 2 ^ 63) := by
    have : |val x| = wordAbs (w % 2 ^ 63) := by
      rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
    rwa [abs_of_pos hpos] at this
  have hwa : wordAbs (w % 2 ^ 63) = (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075) := by
    unfold wordAbs arcM arcE
    rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  exact habs.trans hwa

/-- `Q·2^d = M_A/M_B` for `A ≤ B` (`Mathri.Atan2`'s private `a2_parts`). -/
private theorem parts {Ma Mb Ea Eb : ℕ} (hMa : 2 ^ 52 ≤ Ma) (hMa2 : Ma < 2 ^ 53)
    (hMb : 2 ^ 52 ≤ Mb) (hMb2 : Mb < 2 ^ 53) {A B : ℝ} (hA : A = Ma * 2 ^ ((Ea : ℤ) - 1075))
    (hB : B = Mb * 2 ^ ((Eb : ℤ) - 1075)) (hAB : A ≤ B) :
    A / B * 2 ^ (Eb - Ea) = (Ma : ℝ) / Mb := by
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
  have e : (2 : ℝ) ^ ((Eb : ℤ) - 1075) = 2 ^ ((Ea : ℤ) - 1075) * 2 ^ (Eb - Ea) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast [hle]; ring
  rw [hA, hB, e]
  have : (0 : ℝ) < 2 ^ ((Ea : ℤ) - 1075) := by positivity
  have : (0 : ℝ) < Mb := by positivity
  field_simp

/-- `arctan(Q)·2^d ≥ 2/5` for `Q ≤ 1` and `Q·2^d ∈ [1/2, 2)`. -/
private theorem t_low {Q : ℝ} {d : ℕ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hr1 : 1 / 2 ≤ Q * 2 ^ d)
    (hr2 : Q * 2 ^ d < 2) : 2 / 5 ≤ Real.arctan Q * 2 ^ d := by
  have hl := Mathri.Real.div_one_add_sq_le_arctan hQ0
  have hs : (0 : ℝ) < 2 ^ d := by positivity
  have h1 : Q / (1 + Q ^ 2) * 2 ^ d ≤ Real.arctan Q * 2 ^ d := mul_le_mul_of_nonneg_right hl hs.le
  suffices h : 2 / 5 ≤ Q / (1 + Q ^ 2) * 2 ^ d from h.trans h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0
    simp only [pow_zero, mul_one] at hr1 hr2 ⊢
    nlinarith only [mul_nonneg (show 0 ≤ 2 * Q - 1 by linarith only [hr1])
      (show 0 ≤ 2 - Q by linarith only [hQ1])]
  · have hs2 : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) h0
    set x := Q * 2 ^ d with hx
    have hq4 : Q ^ 2 * 4 ≤ x ^ 2 := by
      rw [hx, mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hs2]) (by positivity)
    have hx2 : x ^ 2 ≤ 2 * x := by nlinarith only [hr1, hr2]
    linarith only [hq4, hx2, hr1]

/-- **The lower bound of `N`**, on the domain of `atan2`'s accurate path. -/
theorem a2p_low {D : A2AccData} (hD : A2AccInst D) {a b : Binary64} (ha : Fin64 a)
    (hb : Fin64 b) (ha0 : 0 < val a) (hab : val a ≤ val b) (hb1 : 1 / 2 ≤ val b)
    (hq : 1 / 2 ^ 57 ≤ val a / val b) (xpos inv : Bool) :
    (79 / 50 : ℝ) * 2 ^ 252 ≤
      ((a2N D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv).1 : ℝ) := by
  obtain ⟨-, -, -, herr⟩ := Mathri.Atan2.a2Acc_core hD ha hb ha0 hab hb1 hq xpos inv
  have hbpos : 0 < val b := lt_of_lt_of_le ha0 hab
  have hQ1 : val a / val b ≤ 1 := by rw [div_le_one hbpos]; exact hab
  have hQ0 : 0 ≤ val a / val b := by positivity
  have hE : ((bErr : ℕ) : ℝ) = 2 ^ 24 := by norm_num [bErr]
  rw [hE] at herr
  have hlo := (abs_le.1 herr).1
  have hpi := Real.pi_gt_three
  have ht0 : 0 ≤ Real.arctan (val a / val b) := Real.arctan_nonneg.2 hQ0
  have ht1 := Mathri.Real.arctan_le_pi_div_four hQ1
  -- the codes other than `xpos ∧ ¬inv`: `e = 0` and the value is at least `π/4`
  have hother : ∀ e : ℕ, e = 0 → Real.pi / 4 ≤ a2G xpos inv (Real.arctan (val a / val b)) →
      (79 / 50 : ℝ) * 2 ^ 252 ≤ a2G xpos inv (Real.arctan (val a / val b)) * 2 ^ (254 + e) - 2 ^ 24 := by
    intro e he hg
    subst he
    simp only [add_zero]
    have : (3 / 4 : ℝ) * 2 ^ 254 ≤ a2G xpos inv (Real.arctan (val a / val b)) * 2 ^ 254 :=
      mul_le_mul_of_nonneg_right (by linarith only [hg, hpi]) (by positivity)
    linarith only [this]
  generalize hN : a2N D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv = N
    at herr hlo
  cases xpos <;> cases inv
  · have h2 : N.2 = 0 := by rw [← hN]; simp [a2N]
    have := hother N.2 h2 (by simp only [a2G, Bool.false_eq_true, ↓reduceIte]; linarith only [ht1, hpi])
    linarith only [this, hlo]
  · have h2 : N.2 = 0 := by rw [← hN]; simp [a2N]
    have := hother N.2 h2 (by simp only [a2G, Bool.false_eq_true, ↓reduceIte]; linarith only [ht0, hpi])
    linarith only [this, hlo]
  · -- `xpos ∧ ¬inv`: `e = d`
    have halo : 1 / 2 ^ 1000 ≤ val a := by
      have h1 : 1 / 2 ^ 57 * val b ≤ val a := by rwa [le_div_iff₀ hbpos] at hq
      nlinarith only [h1, hb1]
    have h1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 1000 := by
      rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hA := a2p_word_dec ha (h1022.trans halo)
    have hB := a2p_word_dec hb (h1022.trans (le_trans (by norm_num) hb1))
    have h2 : N.2 = a2E (ExecFloat.Binary.toNatBits b) - a2E (ExecFloat.Binary.toNatBits a) := by
      rw [← hN]; simp [a2N]
    generalize ExecFloat.Binary.toNatBits a = wa at hA h2
    generalize ExecFloat.Binary.toNatBits b = wb at hB h2
    have hMa : 2 ^ 52 ≤ a2M wa := by unfold a2M arcM; omega
    have hMa2 : a2M wa < 2 ^ 53 := by
      unfold a2M arcM; have := Nat.mod_lt wa (show 0 < 2 ^ 52 by norm_num); omega
    have hMb : 2 ^ 52 ≤ a2M wb := by unfold a2M arcM; omega
    have hMb2 : a2M wb < 2 ^ 53 := by
      unfold a2M arcM; have := Nat.mod_lt wb (show 0 < 2 ^ 52 by norm_num); omega
    have hr := parts hMa hMa2 hMb hMb2 hA hB hab
    rw [← h2] at hr
    have hMa' : (2 : ℝ) ^ 52 ≤ a2M wa := by exact_mod_cast hMa
    have hMa2' : (a2M wa : ℝ) < 2 ^ 53 := by exact_mod_cast hMa2
    have hMb' : (2 : ℝ) ^ 52 ≤ a2M wb := by exact_mod_cast hMb
    have hMb2' : (a2M wb : ℝ) < 2 ^ 53 := by exact_mod_cast hMb2
    have hMb0 : (0 : ℝ) < a2M wb := by positivity
    have hr1 : 1 / 2 ≤ val a / val b * 2 ^ N.2 := by
      rw [hr, le_div_iff₀ hMb0]; linarith only [hMa', hMb2']
    have hr2 : val a / val b * 2 ^ N.2 < 2 := by
      rw [hr, div_lt_iff₀ hMb0]; linarith only [hMa2', hMb']
    have ht := t_low hQ0 hQ1 hr1 hr2
    have : (2 / 5 : ℝ) * 2 ^ 254 ≤
        a2G true false (Real.arctan (val a / val b)) * 2 ^ (254 + N.2) := by
      rw [pow_add, show a2G true false (Real.arctan (val a / val b)) = Real.arctan (val a / val b) by
        simp [a2G]]
      nlinarith only [ht, show (0 : ℝ) < 2 ^ 254 by positivity]
    linarith only [this, hlo]
  · have h2 : N.2 = 0 := by rw [← hN]; simp [a2N]
    have := hother N.2 h2 (by simp only [a2G, ↓reduceIte]; linarith only [ht1, hpi])
    linarith only [this, hlo]

/-! ## The outputs -/

/-- `N₂` and its error, on the domain of the accurate path. -/
private theorem a2p_N2 {D : A2AccData} (hD : A2AccInst D) {a b : Binary64} (ha : Fin64 a)
    (hb : Fin64 b) (ha0 : 0 < val a) (hab : val a ≤ val b) (hb1 : 1 / 2 ≤ val b)
    (hq : 1 / 2 ^ 57 ≤ val a / val b) (xpos inv : Bool) :
    2 ^ 252 ≤ a2pN2 (a2N D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv).1 ∧
      a2pN2 (a2N D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv).1 < 2 ^ 256 ∧
      a2pE (a2N D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv).2 ≤ 58 ∧
      |(a2pN2 (a2N D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv).1 : ℝ) -
        a2G xpos inv (Real.arctan (val a / val b)) / Real.pi *
          2 ^ (254 + a2pE (a2N D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos
            inv).2)| ≤ bErr := by
  obtain ⟨⟨-, -, h2⟩, -, he, herr⟩ := Mathri.Atan2.a2Acc_core hD ha hb ha0 hab hb1 hq xpos inv
  have hlow := a2p_low hD ha hb ha0 hab hb1 hq xpos inv
  generalize a2N D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv = N
    at h2 he herr hlow ⊢
  have hE : ((bErr : ℕ) : ℝ) = 2 ^ 24 := by norm_num [bErr]
  rw [hE] at herr ⊢
  obtain ⟨p1, p2, p3⟩ := a2p_prod hlow h2 herr
  have hae : a2pE N.2 = N.2 + 1 := by unfold a2pE; rw [ite_eq_left (by omega)]
  refine ⟨p1, p2, by omega, ?_⟩
  rw [hae]; exact p3

/-- **The accurate path is exact when its test passes.** -/
theorem a2pAcc_exact {D : A2AccData} (hD : A2AccInst D) {a b : Binary64} (ha : Fin64 a)
    (hb : Fin64 b) (ha0 : 0 < val a) (hab : val a ≤ val b) (hb1 : 1 / 2 ≤ val b)
    (hq : 1 / 2 ^ 57 ≤ val a / val b) (xpos inv : Bool)
    (hF : a2pAcc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv ≠ 0) :
    Fin64 (ExecFloat.Binary.ofNatBits
        (a2pAcc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv) :
        Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        (a2pAcc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv) :
        Binary64) =
        Model.roundAt fmt (a2G xpos inv (Real.arctan (val a / val b)) / Real.pi) := by
  obtain ⟨h1, h2, he, herr⟩ := a2p_N2 hD ha hb ha0 hab hb1 hq xpos inv
  exact Mathri.Atan2.a2Out_round h1 h2 (by omega) hF herr

/-- **The accurate path does not fail** where everything within `2^-224` of the result,
relatively, rounds alike. -/
theorem a2pAcc_ne {D : A2AccData} (hD : A2AccInst D) {a b : Binary64} (ha : Fin64 a)
    (hb : Fin64 b) (ha0 : 0 < val a) (hab : val a ≤ val b) (hb1 : 1 / 2 ≤ val b)
    (hq : 1 / 2 ^ 57 ≤ val a / val b) (xpos inv : Bool)
    (hT : Model.roundAt fmt (a2G xpos inv (Real.arctan (val a / val b)) / Real.pi -
        |a2G xpos inv (Real.arctan (val a / val b)) / Real.pi| / 2 ^ 224) =
      Model.roundAt fmt (a2G xpos inv (Real.arctan (val a / val b)) / Real.pi +
        |a2G xpos inv (Real.arctan (val a / val b)) / Real.pi| / 2 ^ 224)) :
    a2pAcc D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv ≠ 0 := by
  obtain ⟨h1, h2, he, herr⟩ := a2p_N2 hD ha hb ha0 hab hb1 hq xpos inv
  exact fun hF => Mathri.Atan2.a2Out_tmd h1 h2 (by omega) hF herr hT

/-- **The interval accurate path encloses the result** where no binary64 lies within `2^-224` of
it, relatively. -/
theorem a2pAccIn_encl {D : A2AccData} (hD : A2AccInst D) {a b : Binary64} (ha : Fin64 a)
    (hb : Fin64 b) (ha0 : 0 < val a) (hab : val a ≤ val b) (hb1 : 1 / 2 ≤ val b)
    (hq : 1 / 2 ^ 57 ≤ val a / val b) (xpos inv : Bool)
    (hax : ∀ z : Binary64, Fin64 z →
      |a2G xpos inv (Real.arctan (val a / val b)) / Real.pi| / 2 ^ 224 <
        |val z - a2G xpos inv (Real.arctan (val a / val b)) / Real.pi|) :
    let w := a2pAccIn D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv
    w < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits w) (BitVec.ofNat 64 w)).1
        (endsSF (ExecFloat.Binary.ofNatBits w) (BitVec.ofNat 64 w)).2
        (a2G xpos inv (Real.arctan (val a / val b)) / Real.pi) := by
  obtain ⟨h1, h2, he, herr⟩ := a2p_N2 hD ha hb ha0 hab hb1 hq xpos inv
  exact Mathri.Atan2.a2OutZ_encl h1 h2 (by omega) herr hax

end Mathri.Atanpi
