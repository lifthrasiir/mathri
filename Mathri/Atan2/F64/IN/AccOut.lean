/-
The output of the binary64 `atan2_in` accurate path: `cr`'s value `N` (`Mathri.Atan2.a2N`) with
the truncating output `a2OutZ` in place of `a2Out`:

    c = RZ(N/2^(254+e))    the exponent field `1023 - k - e` and the 53 leading bits of `N·2^k`

with `k = 255 - log₂ N` (`a2K`), without `a2Out`'s round bit and failure test. `a2OutZ_encl`: when
`N` is within `bErr = 2^24` of `f·2^(254+e)` and no binary64 lies within `2^-224·|f|` of `f`, the
ends `endsSF c (bits c)` enclose `f` (`Mathri.Log2.trunc_encl`). `a2AccIn_encl` is that on the
accurate path's `N` (`a2Acc_core`).
-/
module

public import Mathri.Atan2.F64.CR.AccSpec
public import Mathri.F64.EndsS
import Mathri.Log2.F64.IN.AccOut
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `RZ(N/2^(254+e))` for `2^252 ≤ N < 2^256`. -/
def a2OutZ (N e : ℕ) : ℕ := (1023 - a2K N - e) * 2 ^ 52 + N * 2 ^ a2K N / 2 ^ 203

/-- The accurate path of `atan2_in`: the word of `RZ` of the magnitude. -/
def a2AccIn (D : A2AccData) (wa wb : ℕ) (xpos inv : Bool) : ℕ :=
  a2OutZ (a2N D wa wb xpos inv).1 (a2N D wa wb xpos inv).2

/-- The shift `k`: `N·2^k ∈ [2^255, 2^256)`. -/
private theorem a2K_shift_bounds {N : ℕ} (h1 : 2 ^ 252 ≤ N) (h2 : N < 2 ^ 256) :
    a2K N ≤ 3 ∧ 2 ^ 255 ≤ N * 2 ^ a2K N ∧ N * 2 ^ a2K N < 2 ^ 256 := by
  unfold a2K
  by_cases c1 : N < 2 ^ 253
  · rw [ite_eq_left (by omega : N < 2 ^ 255), ite_eq_left (by omega : N < 2 ^ 254), ite_eq_left c1]
    norm_num; omega
  by_cases c2 : N < 2 ^ 254
  · rw [ite_eq_left (by omega : N < 2 ^ 255), ite_eq_left c2, ite_eq_right c1]
    norm_num; omega
  by_cases c3 : N < 2 ^ 255
  · rw [ite_eq_left c3, ite_eq_right c2, ite_eq_right c1]
    norm_num; omega
  · rw [ite_eq_right c3, ite_eq_right c2, ite_eq_right c1]
    norm_num; omega

set_option maxRecDepth 40000 in
/-- **The truncating output encloses `f`**: if `N` is within `bErr` of `f·2^(254+e)`,
`2^252 ≤ N < 2^256`, `e ≤ 700`, and no binary64 lies within `2^-224·|f|` of `f`. -/
theorem a2OutZ_encl {N e : ℕ} {f : ℝ} (h1 : 2 ^ 252 ≤ N) (h2 : N < 2 ^ 256) (he : e ≤ 700)
    (hf : |(N : ℝ) - f * 2 ^ (254 + e)| ≤ bErr)
    (hax : ∀ z : Binary64, Fin64 z → |f| / 2 ^ 224 < |val z - f|) :
    a2OutZ N e < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (a2OutZ N e) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (a2OutZ N e))
          (BitVec.ofNat 64 (a2OutZ N e))).1
        (endsSF (ExecFloat.Binary.ofNatBits (a2OutZ N e)) (BitVec.ofNat 64 (a2OutZ N e))).2 f := by
  obtain ⟨hk3, hN1, hN2⟩ := a2K_shift_bounds h1 h2
  set k := a2K N with hkd
  set Np := N * 2 ^ k with hNp
  set Q := Np / 2 ^ 203 with hQd
  have hQ1 : 2 ^ 52 ≤ Q := by rw [hQd, Nat.le_div_iff_mul_le (by positivity)]; omega
  have hQ2 : Q < 2 ^ 53 := by rw [hQd, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hq1 : Q * 2 ^ 203 ≤ Np := Nat.div_mul_le_self _ _
  have hq2 : Np < (Q + 1) * 2 ^ 203 := by
    rw [hQd, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hw : a2OutZ N e = (if false then 2 ^ 63 else 0) + (1024 - k - e) * 2 ^ 52 + (Q - 2 ^ 52) := by
    unfold a2OutZ; rw [← hkd, ← hNp, ← hQd]; simp only [Bool.false_eq_true, ite_false]
    rw [show 1023 - k - e = (1024 - k - e) - 1 by omega, Nat.sub_mul, one_mul]
    have : 2 ^ 52 ≤ (1024 - k - e) * 2 ^ 52 := by
      calc 2 ^ 52 = 1 * 2 ^ 52 := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨hfin, hv⟩ := val_ofNatBits_normal false (1024 - k - e) (Q - 2 ^ 52) (by omega)
    (by omega) (by omega)
  rw [← hw] at hfin hv
  have hlt : a2OutZ N e < 2 ^ 64 := by rw [hw]; simp only [Bool.false_eq_true, ite_false]; omega
  refine ⟨hlt, hfin, ?_⟩
  set g : ℤ := -51 - (k : ℤ) - e with hg
  have hv' : val (ExecFloat.Binary.ofNatBits (a2OutZ N e) : Binary64) =
      (if false then -1 else 1) * ((Q : ℝ) * 2 ^ g) := by
    rw [hv, show 2 ^ 52 + (Q - 2 ^ 52) = Q by omega]
    simp only [Bool.false_eq_true, ite_false, one_mul]
    congr 2
    rw [hg]; omega
  -- `z = N/2^(254+e)` between `Q·2^g` and `(Q+1)·2^g`
  set P : ℝ := 2 ^ (254 + e) with hP
  have hP0 : 0 < P := by positivity
  have hscale : ∀ m : ℕ, (m : ℝ) * 2 ^ g = ((m * 2 ^ 203 : ℕ) : ℝ) / (2 ^ k * P) := by
    intro m
    have e1 : (2 : ℝ) ^ (-51 - (k : ℤ) - e) * (2 ^ k * 2 ^ (254 + e)) = 2 ^ (203 : ℕ) := by
      rw [← zpow_natCast (2 : ℝ) k, ← zpow_natCast (2 : ℝ) (254 + e), ← zpow_natCast (2 : ℝ) 203,
        ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      congr 1; push_cast; ring
    rw [eq_div_iff (by positivity), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hP, hg, mul_assoc, e1]
  have hz : (N : ℝ) / P = (Np : ℝ) / (2 ^ k * P) := by
    rw [hNp]; push_cast; field_simp
  have hz1 : (Q : ℝ) * 2 ^ g ≤ (N : ℝ) / P := by
    rw [hscale, hz]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hq1) (by positivity)
  have hz2 : (N : ℝ) / P < ((Q : ℝ) + 1) * 2 ^ g := by
    have := hscale (Q + 1)
    push_cast at this
    rw [this, hz]
    exact div_lt_div_of_pos_right (by exact_mod_cast hq2) (by positivity)
  -- `z` within `B = 2^24/P` of `f`, and `B ≤ |f|/2^224`
  have hf' : |(N : ℝ) - f * P| ≤ 2 ^ 24 := by
    have := hf
    rw [show ((bErr : ℕ) : ℝ) = 2 ^ 24 by norm_num [bErr]] at this
    exact this
  have hzY : |(if false then (-1 : ℝ) else 1) * ((N : ℝ) / P) - f| ≤ (2 : ℝ) ^ 24 / P := by
    simp only [Bool.false_eq_true, ite_false, one_mul]
    rw [show (N : ℝ) / P - f = ((N : ℝ) - f * P) / P by field_simp, abs_div, abs_of_pos hP0]
    exact div_le_div_of_nonneg_right hf' hP0.le
  have hB : (2 : ℝ) ^ 24 / P ≤ |f| / 2 ^ 224 := by
    have hlo : (2 : ℝ) ^ 252 - 2 ^ 24 ≤ f * P := by
      have := (abs_le.1 hf').2
      have hN : (2 : ℝ) ^ 252 ≤ N := by exact_mod_cast h1
      linarith only [this, hN]
    have hfP : (2 : ℝ) ^ 248 ≤ |f| * P := by
      have := le_abs_self f
      have h3 : f * P ≤ |f| * P := mul_le_mul_of_nonneg_right this hP0.le
      linarith only [hlo, h3]
    rw [div_le_div_iff₀ hP0 (by positivity)]
    linarith only [hfP]
  have hg' : -1074 ≤ g := by rw [hg]; omega
  have hax' : ∀ z : Binary64, Fin64 z → (2 : ℝ) ^ 24 / P < |val z - f| :=
    fun z hz' => lt_of_le_of_lt hB (hax z hz')
  clear_value g P
  rw [show BitVec.ofNat 64 (a2OutZ N e) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (a2OutZ N e) : Binary64))
    by rw [toNatBits_ofNatBits_lt _ hlt]]
  exact Mathri.Log2.trunc_encl false hfin hv' hQ1 hg' hz1 hz2 hzY hax'

/-- **The accurate path of `atan2_in` encloses the magnitude** `a2G xpos inv (arctan (A/B))`, where
no binary64 lies within `2^-224` of it, relatively. -/
theorem a2AccIn_encl {D : A2AccData} (hD : A2AccInst D) {a b : Binary64} (ha : Fin64 a)
    (hb : Fin64 b) (ha0 : 0 < val a) (hab : val a ≤ val b) (hb1 : 1 / 2 ≤ val b)
    (hq : 1 / 2 ^ 57 ≤ val a / val b) (xpos inv : Bool)
    (hax : ∀ z : Binary64, Fin64 z → |a2G xpos inv (Real.arctan (val a / val b))| / 2 ^ 224 <
      |val z - a2G xpos inv (Real.arctan (val a / val b))|) :
    let w := a2AccIn D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) xpos inv
    w < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits w) (BitVec.ofNat 64 w)).1
        (endsSF (ExecFloat.Binary.ofNatBits w) (BitVec.ofNat 64 w)).2
        (a2G xpos inv (Real.arctan (val a / val b))) := by
  obtain ⟨⟨-, -, h2⟩, h1, he, herr⟩ := a2Acc_core hD ha hb ha0 hab hb1 hq xpos inv
  exact a2OutZ_encl h1 h2 (by omega) herr hax

end Mathri.Atan2
