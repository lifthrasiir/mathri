/-
The neighbour test (`Mathri.F64.Nbr`) for results of either sign and any last addition: from a
kernel value `a + β` of known error, `lo = a + f` and `hi = a + g` with `f ≈ β - w`, `g ≈ β + w`,
`w = nbrHalf K s` a little less than half a unit of the binade of `s` (`a`, or a closer estimate of
the result).

* `nbrOKS lo hi`: the test on the words, one comparison: they differ by one either way, with the
  same sign and exponent.
* `nbr_ends`: ends that pass it enclose strictly.
* `nbrTQS`: `f = fma(t, q, -w)`, for `a + β = t + t·q` of either sign (`nbr_tqs`).
* `nbrAB`: `f = b - w`, for a kernel value `a + b` (`nbr_ab`); without FMA too.
-/
module

public import Mathri.F64.Nbr
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.EndsX
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Nbr

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The test: the words of `lo` and `hi` differ by one, with the same sign and exponent. -/
def nbrOKS (lo hi : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits hi) -
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lo) + 1#64) &&& 0xfffffffffffffffd#64) |||
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lo) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits hi)) >>> 52) = 0#64

instance (lo hi : Binary64) : Decidable (nbrOKS lo hi) := by unfold nbrOKS; infer_instance

private theorem nbrS_mask {x : BitVec 64} (h : x &&& 0xfffffffffffffffd#64 = 0#64) :
    x.toNat = 0 ∨ x.toNat = 2 := by
  have e : x = x &&& 2#64 := by
    have h1 : x &&& (0xfffffffffffffffd#64 ||| 2#64) = x := by
      rw [show (0xfffffffffffffffd#64 ||| 2#64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
    rw [BitVec.and_or_distrib_left, h, BitVec.zero_or] at h1
    exact h1.symm
  have e2 := congrArg BitVec.toNat e
  rw [BitVec.toNat_and, show (2#64).toNat = 2 ^ 1 from rfl, Nat.and_two_pow] at e2
  rcases Bool.eq_false_or_eq_true (x.toNat.testBit 1) with t | t <;> rw [t] at e2 <;>
    simp at e2 <;> omega

/-- The words that pass: one exponent and sign, one apart. -/
theorem nbrOKS_words {lo hi : Binary64} (h : nbrOKS lo hi) :
    ExecFloat.Binary.toNatBits lo / 2 ^ 52 = ExecFloat.Binary.toNatBits hi / 2 ^ 52 ∧
      (ExecFloat.Binary.toNatBits hi = ExecFloat.Binary.toNatBits lo + 1 ∨
        ExecFloat.Binary.toNatBits lo = ExecFloat.Binary.toNatBits hi + 1) := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h
  have hl := toNatBits_lt64 lo
  have hh := toNatBits_lt64 hi
  set a := ExecFloat.Binary.toNatBits lo
  set b := ExecFloat.Binary.toNatBits hi
  rw [BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff] at h2
  have h4 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hh] at h4
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h4
  have h5 := nbrS_mask h1
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h5
  omega

/-- Two words that pass, as neighbours `M·2^J` and `(M+1)·2^J` in some order. -/
private theorem nbrOKS_vals {lo hi : Binary64} (h : nbrOKS lo hi) (fl : Fin64 lo) (fh : Fin64 hi)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits lo % 2 ^ 63) :
    ∃ M J : ℤ, -1074 ≤ J ∧ ((2 ^ 52 ≤ M ∧ M + 1 < 2 ^ 53) ∨ (-2 ^ 53 < M ∧ M + 1 ≤ -2 ^ 52)) ∧
      ((val lo = M * 2 ^ J ∧ val hi = (M + 1) * 2 ^ J) ∨
        (val hi = M * 2 ^ J ∧ val lo = (M + 1) * 2 ^ J)) := by
  obtain ⟨he, hd⟩ := nbrOKS_words h
  have hl := val_word fl hn
  have hh := val_word fh (by omega)
  have ll := toNatBits_lt64 lo
  unfold wordAbs at hl hh
  set a := ExecFloat.Binary.toNatBits lo
  set b := ExecFloat.Binary.toNatBits hi
  rw [show b % 2 ^ 63 / 2 ^ 52 = a % 2 ^ 63 / 2 ^ 52 by omega,
    show b % 2 ^ 63 % 2 ^ 52 = b % 2 ^ 52 by omega] at hh
  rw [show a % 2 ^ 63 % 2 ^ 52 = a % 2 ^ 52 by omega] at hl
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = ((a % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1075 := ⟨_, rfl⟩
  rw [← hJ] at hl hh
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 52 + a % 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ 52 + b % 2 ^ 52 := ⟨_, rfl⟩
  rw [← hm] at hl
  rw [← hk] at hh
  have hJ1 : -1074 ≤ J := by omega
  by_cases hs : a < 2 ^ 63
  · rw [ite_eq_left hs, one_mul] at hl
    rw [ite_eq_left (by omega), one_mul] at hh
    rcases hd with hd | hd
    · have e : k = m + 1 := by omega
      refine ⟨m, J, hJ1, .inl (by omega), .inl ⟨by rw [hl]; norm_cast, by rw [hh, e]; push_cast; ring⟩⟩
    · have e : m = k + 1 := by omega
      refine ⟨k, J, hJ1, .inl (by omega), .inr ⟨by rw [hh]; norm_cast, by rw [hl, e]; push_cast; ring⟩⟩
  · rw [ite_eq_right hs] at hl
    rw [ite_eq_right (by omega)] at hh
    rcases hd with hd | hd
    · have e : k = m + 1 := by omega
      refine ⟨-(k : ℤ), J, hJ1, .inr (by omega), .inr ⟨by rw [hh]; push_cast; ring, by
        rw [hl, e]; push_cast; ring⟩⟩
    · have e : m = k + 1 := by omega
      refine ⟨-(m : ℤ), J, hJ1, .inr (by omega), .inl ⟨by rw [hl]; push_cast; ring, by
        rw [hh, e]; push_cast; ring⟩⟩

/-- **The neighbour test, either sign**: `lo` and `hi`, the roundings of values within `ε` of
`V - w` and `V + w`, pass it; then a `Y` within `e` of `V` is strictly between them. -/
theorem nbrS_core {lo hi : Binary64} {A B V w Y e ε δ : ℝ} {i : ℤ} (fl : Fin64 lo) (fh : Fin64 hi)
    (hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val lo|) (ht : nbrOKS lo hi)
    (vl : val lo = Model.roundAt fmt A) (vh : val hi = Model.roundAt fmt B)
    (hA : |A - (V - w)| ≤ ε) (hB : |B - (V + w)| ≤ ε) (hw : w = 2 ^ i * (1 - δ))
    (hδ : δ ≤ 1 / 4) (hV : |V - Y| ≤ e) (he : e + ε < δ * 2 ^ i) :
    EnclX lo hi Y ∧ val lo < Y ∧ Y < val hi := by
  obtain ⟨M, J, hJ, hM, hv⟩ := nbrOKS_vals ht fl fh (by
    by_contra hc
    exact absurd (abs_val_lt_of_word (x := lo) (by omega)) (not_lt.2 hn))
  have hU := two_zpow_pos J
  have G : ∀ n : ℤ, |n| ≤ 2 ^ 53 → OnGrid ((n : ℝ) * 2 ^ J) := fun n hn => onGrid_of_int_le n J hn hJ
  obtain ⟨hl, hh, h1, h2⟩ := Mathri.Real.nbr_real (rd := Model.roundAt fmt) (G := OnGrid)
    (fun g hg z => round_nearest hg z) (G _ (by rw [abs_le]; omega)) (G _ (by rw [abs_le]; omega))
    (G _ (by rw [abs_le]; omega)) (G _ (by rw [abs_le]; omega)) hv vl vh hA hB hw hδ hV he
  -- nothing in between
  have hgap : ∀ z : Binary64, Fin64 z → val lo < val z → val z < val hi → False := by
    intro z fz hz1 hz2
    rw [hl] at hz1
    rw [hh] at hz2
    have hz : (2 : ℝ) ^ (J + 52) ≤ |val z| := by
      rw [zpow_add₀ (by norm_num), show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_cast]
      rcases hM with ⟨m1, -⟩ | ⟨-, m2⟩
      · have : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast m1
        have := mul_le_mul_of_nonneg_right this hU.le
        exact le_abs.2 (.inl (by linarith only [this, hz1]))
      · have : (M : ℝ) + 1 ≤ -2 ^ 52 := by exact_mod_cast m2
        have := mul_le_mul_of_nonneg_right this hU.le
        exact le_abs.2 (.inr (by linarith only [this, hz2]))
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fz) (J + 52) hz
    rw [add_sub_cancel_right] at hn
    rw [hn] at hz1 hz2
    have k1 : M < n := by exact_mod_cast lt_of_mul_lt_mul_right hz1 hU.le
    have k2 : n < M + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hz2 hU.le
    omega
  have hl0 : val lo ≠ 0 := by
    rw [hl]; refine mul_ne_zero ?_ hU.ne'; exact_mod_cast (by omega : M ≠ 0)
  have hh0 : val hi ≠ 0 := by
    rw [hh]; refine mul_ne_zero ?_ hU.ne'; exact_mod_cast (by omega : M + 1 ≠ 0)
  refine ⟨enclX_of ⟨.inr ⟨fl, h1.le⟩, .inr ⟨fh, h2.le⟩, fun z fz k1 k2 => ?_⟩
    (fun z fz k => hgap z fz (by rw [k]; exact h1) (by rw [k]; exact h2))
    (fun _ _ k => absurd k hl0) (fun _ _ k => absurd k hh0), h1, h2⟩
  rcases k1 with k1 | ⟨-, k1⟩
  · exact absurd (k1 ▸ fl) ninf_not_fin
  rcases k2 with k2 | ⟨-, k2⟩
  · exact absurd (k2 ▸ fh) pinf_not_fin
  exact hgap z fz k1 k2

/-- **The ends of `a + β`**: `lo = a + f` and `hi = a + g`, with `f` and `g` within `ρ·|a|` of
`β - w` and `β + w`, `w` from the binade of `s`, when they pass the neighbour test and `a + β` is
within `ε·|a|` of `Y`. -/
theorem nbr_endsW {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {a s f g : Binary64} {β Y ε ρ κ : ℝ} (fa : Fin64 a) (fs : Fin64 s)
    (ff : Fin64 f) (fg : Fin64 g) (hs1 : (2 : ℝ) ^ (-960 : ℤ) ≤ |val s|)
    (hsa : |val s| ≤ 2 * |val a|) (ha2 : |val a| ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hβ : |β| ≤ κ * |val a|) (hρ : ρ ≤ 1 / 2 ^ 10)
    (hf : |val f - (β - val (nbrHalf K s))| ≤ ρ * |val a|)
    (hg : |val g - (β + val (nbrHalf K s))| ≤ ρ * |val a|)
    (hV : |val a + β - Y| ≤ ε * |val a|)
    (hε : (ε + ρ) * |val a| ≤ (D : ℝ) / 2 ^ 107 * |val s|)
    (h : nbrOKS (a + f) (a + g)) : EnclX (a + f) (a + g) Y := by
  obtain ⟨-, i, vw, i1, i2⟩ := nbrHalf_specW hK hD0 hD fs hs1
  set w := val (nbrHalf K s)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDr' : (D : ℝ) ≤ 2 ^ 51 := by exact_mod_cast hD
  have hi := two_zpow_pos i
  have ha0 : 0 < |val a| := by
    have := (two_zpow_pos (-960)).trans_le hs1
    linarith only [this, hsa]
  have hw0 : 0 ≤ w := by
    rw [vw]; exact mul_nonneg hi.le (by linarith only [hDr'])
  have hwa : w ≤ |val a| / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hDr] : 1 - (D : ℝ) / 2 ^ 53 ≤ 1) hi.le
    rw [← vw] at this
    linarith only [this, i1, hsa]
  have hκa := mul_le_mul_of_nonneg_right hκ ha0.le
  have hρa := mul_le_mul_of_nonneg_right hρ ha0.le
  obtain ⟨b1, b2⟩ := abs_le.1 hβ
  obtain ⟨f1, f2⟩ := abs_le.1 hf
  obtain ⟨g1, g2⟩ := abs_le.1 hg
  have hf3 : |val f| ≤ 6 / 10 * |val a| := by
    rw [abs_le]; constructor <;> linarith only [b1, b2, f1, f2, hκa, hρa, hw0, hwa, ha0]
  have hg3 : |val g| ≤ 6 / 10 * |val a| := by
    rw [abs_le]; constructor <;> linarith only [b1, b2, g1, g2, hκa, hρa, hw0, hwa, ha0]
  have hb : (2 : ℝ) ^ (1001 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1001 + 22 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have fl : Fin64 (a + f) := add_fin fa ff
    ((abs_add_le _ _).trans (by linarith only [hf3, ha2, hb, ha0]))
  have fh : Fin64 (a + g) := add_fin fa fg
    ((abs_add_le _ _).trans (by linarith only [hg3, ha2, hb, ha0]))
  have vl := add_val fl
  have vh := add_val fh
  refine (nbrS_core (δ := (D : ℝ) / 2 ^ 53) (V := val a + β) (w := w) (e := ε * |val a|)
    (ε := ρ * |val a|) (i := i) fl fh ?_ h vl vh ?_ ?_ vw (by linarith only [hDr']) hV ?_).1
  · have e1 := roundAt_err (val a + val f)
    rw [← vl, u_val] at e1
    have hη : η ≤ |val a| / 2 ^ 100 := by
      have h1 : η = 2 ^ (-960 : ℤ) / 2 ^ 115 := by unfold η; norm_num
      have h3 : (2 : ℝ) ^ (-960 : ℤ) ≤ 2 * |val a| := hs1.trans hsa
      rw [h1]
      refine (div_le_div_of_nonneg_right h3 (by norm_num)).trans ?_
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith only [ha0]
    have e2 : 4 / 10 * |val a| ≤ |val a + val f| := by
      have := abs_sub_abs_le_abs_sub (val a) (-val f)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, hf3]
    have e3 : |val a + val f| ≤ 2 * |val a| :=
      (abs_add_le _ _).trans (by linarith only [hf3, ha0])
    have e4 := abs_sub_abs_le_abs_sub (val a + val f) (val (a + f))
    rw [abs_sub_comm] at e4
    have e5 : (2 : ℝ) ^ (-1022 : ℤ) * 100 ≤ 2 ^ (-960 : ℤ) := by
      rw [show (-960 : ℤ) = -1022 + 62 by norm_num, zpow_add₀ (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left (by norm_num : (100 : ℝ) ≤ 2 ^ (62 : ℤ))
        (two_zpow_pos (-1022)).le]
    linarith only [e1, e2, e3, e4, e5, hη, hs1, hsa, ha0]
  · rw [show val a + val f - (val a + β - w) = val f - (β - w) by ring]; exact hf
  · rw [show val a + val g - (val a + β + w) = val g - (β + w) by ring]; exact hg
  · have h2 := mul_lt_mul_of_pos_left i2 (by positivity : 0 < (D : ℝ) / 2 ^ 107)
    linarith only [hε, h2]

/-- `nbr_endsW` from `2^-900` up. -/
theorem nbr_ends {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {a s f g : Binary64} {β Y ε ρ κ : ℝ} (fa : Fin64 a) (fs : Fin64 s)
    (ff : Fin64 f) (fg : Fin64 g) (hs1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val s|)
    (hsa : |val s| ≤ 2 * |val a|) (ha2 : |val a| ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hβ : |β| ≤ κ * |val a|) (hρ : ρ ≤ 1 / 2 ^ 10)
    (hf : |val f - (β - val (nbrHalf K s))| ≤ ρ * |val a|)
    (hg : |val g - (β + val (nbrHalf K s))| ≤ ρ * |val a|)
    (hV : |val a + β - Y| ≤ ε * |val a|)
    (hε : (ε + ρ) * |val a| ≤ (D : ℝ) / 2 ^ 107 * |val s|)
    (h : nbrOKS (a + f) (a + g)) : EnclX (a + f) (a + g) Y :=
  nbr_endsW hK hD0 hD fa fs ff fg ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hs1) hsa ha2 hκ hβ hρ hf hg hV hε h

/-- The ends of `t + t·q`: `t + fma(t, q, -w)` and `t + fma(t, q, w)`. The same as `nbrTQ`. -/
def nbrTQS (K : BitVec 64) (t q : Binary64) : Binary64 × Binary64 := nbrTQ K t q

/-- The ends of `a + b`: `a + (b - w)` and `a + (b + w)`, `w` from the binade of `s`. -/
def nbrAB (K : BitVec 64) (s a b : Binary64) : Binary64 × Binary64 :=
  (a + (b - nbrHalf K s), a + (b + nbrHalf K s))

/-- `RN(z)` for `|z| ≤ (κ + 2^-52)·m`, with an error relative to `m ≥ 2^-961`. -/
private theorem rnd_err {z m κ : ℝ} (hm : (2 : ℝ) ^ (-961 : ℤ) ≤ m) (hz : |z| ≤ κ * m + m / 2 ^ 52) :
    |Model.roundAt fmt z - z| ≤ (κ / 2 ^ 53 + 1 / 2 ^ 100) * m := by
  have e := roundAt_err z
  rw [u_val] at e
  have hm0 := (two_zpow_pos (-961)).trans_le hm
  have hη : η ≤ m / 2 ^ 110 := by
    have h1 : η = 2 ^ (-961 : ℤ) / 2 ^ 114 := by unfold η; norm_num
    rw [h1]
    exact (div_le_div_of_nonneg_right hm (by norm_num)).trans
      (div_le_div_of_nonneg_left hm0.le (by norm_num) (by norm_num))
  refine e.trans ?_
  linarith only [hz, hη, hm0]

private theorem half_two : (2 : ℝ) ^ (-960 : ℤ) = 2 * 2 ^ (-961 : ℤ) := by
  rw [show (-960 : ℤ) = 1 + -961 by norm_num, zpow_add₀ (by norm_num), zpow_one]

/-- **The ends of `t + t·q`, either sign**: strict when they pass the neighbour test, for `t + t·q`
within `ε·|t|` of `Y`. -/
theorem nbr_tqsW {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {t q : Binary64} {Y ε κ : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : (2 : ℝ) ^ (-960 : ℤ) ≤ |val t|) (ht2 : |val t| ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hq : |val q| ≤ κ) (hV : |val t * val q + val t - Y| ≤ ε * |val t|)
    (hε : ε + (κ / 2 ^ 53 + 1 / 2 ^ 100) ≤ (D : ℝ) / 2 ^ 107)
    (h : nbrOKS (nbrTQS K t q).1 (nbrTQS K t q).2) :
    EnclX (nbrTQS K t q).1 (nbrTQS K t q).2 Y := by
  obtain ⟨fw, i, vw, i1, -⟩ := nbrHalf_specW hK hD0 hD ft ht1
  have ht0 : 0 < |val t| := (two_zpow_pos _).trans_le ht1
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDr' : (D : ℝ) ≤ 2 ^ 51 := by exact_mod_cast hD
  have hw1 : |val (nbrHalf K t)| ≤ |val t| / 2 ^ 52 := by
    rw [vw, abs_of_nonneg (mul_nonneg (two_zpow_pos i).le (by linarith only [hDr']))]
    have := mul_le_mul_of_nonneg_left (by linarith only [hDr] : 1 - (D : ℝ) / 2 ^ 53 ≤ 1)
      (two_zpow_pos i).le
    linarith only [this, i1, ht0]
  have hm : |val t * val q| ≤ κ * |val t| := by
    rw [abs_mul, mul_comm κ]; exact mul_le_mul_of_nonneg_left hq ht0.le
  have hκt := mul_le_mul_of_nonneg_right hκ ht0.le
  have hb : (2 : ℝ) ^ (1001 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1001 + 22 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have key : ∀ c : Binary64, Fin64 c → |val c| ≤ |val t| / 2 ^ 52 →
      Fin64 (ExecFloat.Binary.fma t q c) ∧
        |val (ExecFloat.Binary.fma t q c) - (val t * val q + val c)| ≤
          (κ / 2 ^ 53 + 1 / 2 ^ 100) * |val t| := by
    intro c fc hc
    have hs := (abs_add_le (val t * val q) (val c)).trans (add_le_add hm hc)
    have ff : Fin64 (ExecFloat.Binary.fma t q c) := fma_fin ft fq fc
      (hs.trans (by linarith only [hκt, ht0, ht2, hb]))
    refine ⟨ff, ?_⟩
    rw [fma_val ff]
    exact rnd_err (by linarith only [half_two, ht1, two_zpow_pos (-961)]) hs
  obtain ⟨f1, e1⟩ := key _ (neg_fin fw) (by rw [val_neg fw, abs_neg]; exact hw1)
  obtain ⟨f2, e2⟩ := key _ fw hw1
  rw [val_neg fw, ← sub_eq_add_neg] at e1
  unfold nbrTQS nbrTQ at h ⊢
  exact nbr_endsW hK hD0 hD ft ft f1 f2 ht1 (by linarith only [ht0]) ht2 hκ hm
    (by linarith only [hκ]) e1 e2 (by rwa [add_comm (val t)])
    (mul_le_mul_of_nonneg_right hε ht0.le) h

/-- `nbr_tqsW` from `2^-900` up. -/
theorem nbr_tqs {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {t q : Binary64} {Y ε κ : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val t|) (ht2 : |val t| ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hq : |val q| ≤ κ) (hV : |val t * val q + val t - Y| ≤ ε * |val t|)
    (hε : ε + (κ / 2 ^ 53 + 1 / 2 ^ 100) ≤ (D : ℝ) / 2 ^ 107)
    (h : nbrOKS (nbrTQS K t q).1 (nbrTQS K t q).2) :
    EnclX (nbrTQS K t q).1 (nbrTQS K t q).2 Y :=
  nbr_tqsW hK hD0 hD ft fq ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ht1) ht2 hκ hq hV hε h

/-- **The ends of `a + b`, either sign**: strict when they pass the neighbour test, for `a + b`
within `ε·|a|` of `Y` and `w` from the binade of `s`, `|s| ≤ 2·|a|`. -/
theorem nbr_abW {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {s a b : Binary64} {Y ε κ : ℝ} (fs : Fin64 s) (fa : Fin64 a) (fb : Fin64 b)
    (hs1 : (2 : ℝ) ^ (-960 : ℤ) ≤ |val s|) (hsa : |val s| ≤ 2 * |val a|)
    (ha2 : |val a| ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2) (hq : |val b| ≤ κ * |val a|)
    (hV : |val a + val b - Y| ≤ ε * |val a|)
    (hε : (ε + (κ / 2 ^ 53 + 1 / 2 ^ 100)) * |val a| ≤ (D : ℝ) / 2 ^ 107 * |val s|)
    (h : nbrOKS (nbrAB K s a b).1 (nbrAB K s a b).2) :
    EnclX (nbrAB K s a b).1 (nbrAB K s a b).2 Y := by
  obtain ⟨fw, i, vw, i1, -⟩ := nbrHalf_specW hK hD0 hD fs hs1
  have hs0 : 0 < |val s| := (two_zpow_pos _).trans_le hs1
  have ha0 : 0 < |val a| := by linarith only [hs0, hsa]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDr' : (D : ℝ) ≤ 2 ^ 51 := by exact_mod_cast hD
  have hw1 : |val (nbrHalf K s)| ≤ |val a| / 2 ^ 52 := by
    rw [vw, abs_of_nonneg (mul_nonneg (two_zpow_pos i).le (by linarith only [hDr']))]
    have := mul_le_mul_of_nonneg_left (by linarith only [hDr] : 1 - (D : ℝ) / 2 ^ 53 ≤ 1)
      (two_zpow_pos i).le
    linarith only [this, i1, hsa]
  have hκa := mul_le_mul_of_nonneg_right hκ ha0.le
  have hb : (2 : ℝ) ^ (1001 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1001 + 22 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have hma : (2 : ℝ) ^ (-961 : ℤ) ≤ |val a| := by linarith only [half_two, hs1, hsa]
  have h1 := (abs_sub (val b) (val (nbrHalf K s))).trans (add_le_add hq hw1)
  have h2 := (abs_add_le (val b) (val (nbrHalf K s))).trans (add_le_add hq hw1)
  have f1 : Fin64 (b - nbrHalf K s) := sub_fin fb fw
    (h1.trans (by linarith only [hκa, ha0, ha2, hb]))
  have f2 : Fin64 (b + nbrHalf K s) := add_fin fb fw
    (h2.trans (by linarith only [hκa, ha0, ha2, hb]))
  unfold nbrAB at h ⊢
  exact nbr_endsW hK hD0 hD fa fs f1 f2 hs1 hsa ha2 hκ hq (by linarith only [hκ])
    (by rw [sub_val f1]; exact rnd_err hma h1) (by rw [add_val f2]; exact rnd_err hma h2) hV hε h

/-- `nbr_abW` from `2^-900` up. -/
theorem nbr_ab {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {s a b : Binary64} {Y ε κ : ℝ} (fs : Fin64 s) (fa : Fin64 a) (fb : Fin64 b)
    (hs1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val s|) (hsa : |val s| ≤ 2 * |val a|)
    (ha2 : |val a| ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2) (hq : |val b| ≤ κ * |val a|)
    (hV : |val a + val b - Y| ≤ ε * |val a|)
    (hε : (ε + (κ / 2 ^ 53 + 1 / 2 ^ 100)) * |val a| ≤ (D : ℝ) / 2 ^ 107 * |val s|)
    (h : nbrOKS (nbrAB K s a b).1 (nbrAB K s a b).2) :
    EnclX (nbrAB K s a b).1 (nbrAB K s a b).2 Y :=
  nbr_abW hK hD0 hD fs fa fb ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hs1) hsa ha2 hκ hq hV hε h

end Mathri.F64
