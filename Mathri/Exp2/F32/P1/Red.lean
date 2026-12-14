/-
The fast path of the binary32 `exp2f_p1`, on `|x| < 126`, all in binary32:

    t = x + 1.5·2^23                 -- 1.5·2^23 + k, k = round(x) ∈ [-126, 126]
    r = x - (t - 1.5·2^23)           -- x - k, exact, |r| ≤ 1/2
    s = ofBits((bits(t) + 127 - 0x4b400000) << 23)    -- 2^k, a normal power of two
    p·s                              -- p = K(r) ≈ 2^r (the kernel), exact

`p·s` is exact: `p ∈ [1/2, 2)` is a multiple of `2^-24` (of `2^-23` from `1` up), and at `k = -126`
the input is above `-126`, so `r ≥ 2^-17` and `p ≥ 1`. The result is then within the kernel's
relative error of `2^x = 2^k·2^r` (`e2pFast_spec`).
-/
module

public import Mathri.Exp2.F32.P1.Poly
public import Mathri.Pi.F32.PolyRed
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- `127 - 0x4b400000` modulo `2^32`: added to the word of `t = 1.5·2^23 + k`, it gives `k + 127`. -/
def wK : BitVec 32 := 0xb4c0007f#32

/-- `2^k` from the word of `t = 1.5·2^23 + k`. -/
def e2pScale (t : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t) + wK) <<< 23).toNat)

/-- The fast path on `|x| < 126`, on the kernel `K`. -/
def e2pFast (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let t := x + Mathri.Pi.c15
  K (x - (t - Mathri.Pi.c15)) * e2pScale t

/-! ## Words -/

set_option maxRecDepth 8000 in
/-- The word of a binary32 that holds an integer `n ∈ [2^23, 2^24)`: `0x4b000000 + (n - 2^23)`. -/
private theorem toNatBits_int32 (t : Binary32) (hfin : Fin32 t) (n : ℤ) (ht : val t = n)
    (hlo : 8388608 ≤ n) (hhi : n < 16777216) :
    (ExecFloat.Binary.toNatBits t : ℤ) = 1258291200 + (n - 8388608) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel t = m := ⟨_, rfl⟩
  have hv : m.toReal = n := by rw [← hm]; exact ht
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  have hb : ExecFloat.Binary.toNatBits t = m.bits.toNat := by rw [← hm]; rfl
  rw [hb]
  have hn : (8388608 : ℝ) ≤ n := by exact_mod_cast hlo
  have hn' : (n : ℝ) < 16777216 := by exact_mod_cast hhi
  by_cases he : m.expField = 0
  · have := model_abs_toReal_lt_of_expField_eq_zero m he
    rw [hv] at this
    have h1 : (2 : ℝ) ^ (-126 : ℤ) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [abs_of_pos (by linarith only [hn])]; linarith only [hn]
    linarith only [this, h1, h2]
  have hd := model_toReal_normal m hfin' he
  rw [hv] at hd
  have hf := fracField_lt m
  have hs : m.signBit = false := by
    cases hsb : m.signBit
    · rfl
    · rw [hsb] at hd; simp only [ite_true] at hd
      have : (0 : ℝ) ≤ ((2 ^ 23 + m.fracField : ℕ) : ℝ) * 2 ^ ((m.expField : ℤ) - 150) := by
        positivity
      linarith only [this, hd, hn]
  rw [hs] at hd
  simp only [Bool.false_eq_true, ite_false, one_mul] at hd
  have hF : (8388608 : ℝ) ≤ ((2 ^ 23 + m.fracField : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 8388608 ≤ 2 ^ 23 + m.fracField)
  have hF' : ((2 ^ 23 + m.fracField : ℕ) : ℝ) < 16777216 := by
    exact_mod_cast (by omega : 2 ^ 23 + m.fracField < 16777216)
  have hE : (m.expField : ℤ) - 150 = 0 := by
    generalize (m.expField : ℤ) - 150 = E at hd
    generalize ((2 ^ 23 + m.fracField : ℕ) : ℝ) = F at hd hF hF'
    rcases lt_trichotomy E 0 with h | h | h
    · have h1 : (2 : ℝ) ^ E ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [h2] at h1
      generalize (2 : ℝ) ^ E = P at hd h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith only [hF] : (0 : ℝ) ≤ F)
      linarith only [this, hd, hn, hF']
    · exact h
    · have h1 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
      rw [h2] at h1
      generalize (2 : ℝ) ^ E = P at hd h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith only [hF] : (0 : ℝ) ≤ F)
      linarith only [this, hd, hn', hF]
  rw [hE, zpow_zero, mul_one] at hd
  have hnf : n = 2 ^ 23 + m.fracField := by exact_mod_cast hd
  obtain ⟨hsw, hEw, hFw⟩ := fields_of_word m
  rw [hs] at hsw
  have hlt : m.bits.toNat < 2 ^ 32 := m.bits.isLt
  have hs31 : m.bits.toNat / 2 ^ 31 ≠ 1 := by
    intro h; rw [h] at hsw; simp at hsw
  have he150 : m.expField = 150 := by omega
  rw [hnf, hFw]
  rw [he150] at hEw
  omega

/-- A normal power-of-two word `E·2^23` (`0 < E < 255`) is `2^(E - 127)`. -/
private theorem pow2_word {E : ℕ} (h0 : 0 < E) (h1 : E < 255) :
    Fin32 (ExecFloat.Binary.ofNatBits (E * 2 ^ 23) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (E * 2 ^ 23) : Binary32) = 2 ^ ((E : ℤ) - 127) := by
  have hlt : E * 2 ^ 23 < 2 ^ 32 := by omega
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (E * 2 ^ 23) : Binary32) =
      E * 2 ^ 23 := ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _ hlt
  have hfin : Fin32 (ExecFloat.Binary.ofNatBits (E * 2 ^ 23) : Binary32) := by
    exact (fin_iff_word _).2 (by rw [hb]; omega)
  refine ⟨hfin, ?_⟩
  rw [val_of_word _ hfin (by rw [hb]; omega), hb]
  have e1 : E * 2 ^ 23 / 2 ^ 31 = 0 := by omega
  have e2 : E * 2 ^ 23 % 2 ^ 23 = 0 := by omega
  have e3 : E * 2 ^ 23 / 2 ^ 23 % 256 = E := by omega
  rw [e1, e2, e3]
  simp only [zero_ne_one, ite_false, one_mul, add_zero]
  rw [show (((2 ^ 23 : ℕ) : ℝ)) = (2 : ℝ) ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

private theorem scale_word (b : ℕ) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 32 b + wK) <<< 23).toNat = (b + 3032481919) % 2 ^ 32 * 2 ^ 23 % 2 ^ 32 := by
  have hK : wK.toNat = 3032481919 := rfl
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, hK,
    Nat.shiftLeft_eq]

/-- `s = 2^k` from `t = 1.5·2^23 + k`, `|k| ≤ 126`. -/
theorem e2pScale_spec {t : Binary32} (ht : Fin32 t) {k : ℤ} (hv : val t = 12582912 + k)
    (hk : |k| ≤ 126) : Fin32 (e2pScale t) ∧ val (e2pScale t) = 2 ^ k := by
  have hk' := abs_le.1 hk
  have hbt := toNatBits_int32 t ht (12582912 + k) (by rw [hv]; push_cast; ring)
    (by linarith only [hk'.1]) (by linarith only [hk'.2])
  have hlt : ExecFloat.Binary.toNatBits t < 2 ^ 32 :=
    (ExecFloat.Binary.toModel t).toNatBits_lt_two_pow
  have hw : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t) + wK) <<< 23).toNat =
      (k + 127).toNat * 2 ^ 23 := by
    rw [scale_word _ hlt]
    generalize ExecFloat.Binary.toNatBits t = b at hbt hlt
    omega
  unfold e2pScale
  rw [hw]
  obtain ⟨hf, hval⟩ := pow2_word (E := (k + 127).toNat) (by omega) (by omega)
  refine ⟨hf, ?_⟩
  rw [hval, show (((k + 127).toNat : ℕ) : ℤ) - 127 = k by omega]

/-! ## The reduction -/

/-- **The reduction**: `t = 1.5·2^23 + k` and `r = x - k` exactly, with `|k| ≤ 126` and
`|r| ≤ 1/2`; at `k = -126`, `r ≥ 2^-17`. -/
private theorem e2pRed_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 126) :
    ∃ k : ℤ, |k| ≤ 126 ∧ Fin32 (x + Mathri.Pi.c15) ∧ val (x + Mathri.Pi.c15) = 12582912 + k ∧
      Fin32 (x - (x + Mathri.Pi.c15 - Mathri.Pi.c15)) ∧
      val (x - (x + Mathri.Pi.c15 - Mathri.Pi.c15)) = val x - k ∧ |val x - k| ≤ 1 / 2 ∧
      (k = -126 → 1 / 2 ^ 17 ≤ val x - k) := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  have hx' := abs_lt.1 h
  obtain ⟨n, hn, hd, hlo, hhi⟩ := Mathri.Pi.round_int (y := val x + 12582912) 0 le_rfl
    (by norm_num; linarith only [hx'.1]) (by norm_num; linarith only [hx'.2])
  rw [zpow_zero, mul_one, mul_one] at hn
  have htf : Fin32 (x + Mathri.Pi.c15) := add_fin hx c15f (by
    rw [c15v, abs_le]; constructor <;> linarith only [hx'.1, hx'.2])
  have htv : val (x + Mathri.Pi.c15) = n := by rw [add_val htf, c15v, hn]
  set k : ℤ := n - 12582912 with hkd
  have hd' := abs_le.1 hd
  have hkr : (k : ℝ) = n - 12582912 := by rw [hkd]; push_cast; ring
  have hxk : |val x - k| ≤ 1 / 2 := by
    rw [abs_le, hkr]; constructor <;> linarith only [hd'.1, hd'.2]
  have hk : |k| ≤ 126 := by
    have h1 : (k : ℝ) < 127 := by rw [hkr]; linarith only [hd'.2, hx'.2]
    have h2 : (-127 : ℝ) < k := by rw [hkr]; linarith only [hd'.1, hx'.1]
    have h1' : k < 127 := by exact_mod_cast h1
    have h2' : -127 < k := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hk' := abs_le.1 hk
  have hkR : |(k : ℝ)| ≤ 126 := by exact_mod_cast hk
  -- `t - 1.5·2^23 = k`
  have hkf : Fin32 (x + Mathri.Pi.c15 - Mathri.Pi.c15) := sub_fin htf c15f (by
    rw [htv, c15v, show (n : ℝ) - 12582912 = k by rw [hkr]]
    exact hkR.trans (by norm_num))
  have hkv : val (x + Mathri.Pi.c15 - Mathri.Pi.c15) = k := by
    have hg := onGrid_of_int k 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [sub_exact hkf (by rw [htv, c15v, ← hkr]; exact hg), htv, c15v, hkr]
  -- `r = x - k`, a grid point
  have hgrid : OnGrid (val x - k) := by
    by_cases hx2 : 1 / 2 ≤ |val x|
    · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) (-1) (by norm_num; exact hx2)
      have e : val x - k = ((m - k * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
        rw [hm]; push_cast; norm_num; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have hb := hxk
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-24 : ℤ))] at hb
      have : |((m - k * 2 ^ 24 : ℤ) : ℝ)| < 2 ^ 24 := by
        have e2 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
        rw [e2] at hb
        generalize |((m - k * 2 ^ 24 : ℤ) : ℝ)| = z at hb ⊢
        have : z ≤ 2 ^ 23 := by
          have := mul_le_mul_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2 ^ 24)
          rw [mul_assoc, show (1 / 2 ^ 24 * 2 ^ 24 : ℝ) = 1 by norm_num] at this
          linarith only [this]
        linarith only [this]
      exact_mod_cast this
    · push Not at hx2
      have hk0 : k = 0 := by
        have h1 : (k : ℝ) < 1 := by linarith only [(abs_le.1 hxk).1, (abs_lt.1 hx2).2]
        have h2 : (-1 : ℝ) < k := by linarith only [(abs_le.1 hxk).2, (abs_lt.1 hx2).1]
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      rw [hk0]; simpa using onGrid_val hx
  have hrf : Fin32 (x - (x + Mathri.Pi.c15 - Mathri.Pi.c15)) := sub_fin hx hkf (by
    rw [hkv]; exact hxk.trans (by norm_num))
  have hrv : val (x - (x + Mathri.Pi.c15 - Mathri.Pi.c15)) = val x - k := by
    rw [sub_exact hrf (by rw [hkv]; exact hgrid), hkv]
  refine ⟨k, hk, htf, by rw [htv, hkr]; ring, hrf, hrv, hxk, fun hk126 => ?_⟩
  -- at `k = -126`, `x > -126` is a multiple of `2^-17`
  rw [hk126]
  have hx64 : (2 : ℝ) ^ (6 : ℤ) ≤ |val x| := by
    have : val x ≤ -125 := by
      have := (abs_le.1 hxk).2; rw [hk126] at this; push_cast at this; linarith only [this]
    rw [abs_of_neg (by linarith only [this])]; norm_num; linarith only [this]
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) 6 hx64
  have e : (2 : ℝ) ^ ((6 : ℤ) - 23) = 1 / 2 ^ 17 := by norm_num
  rw [e] at hm
  have hm1 : (-126 * 2 ^ 17 : ℝ) < m := by
    have := hx'.1; rw [hm] at this
    have := mul_lt_mul_of_pos_right this (by norm_num : (0 : ℝ) < 2 ^ 17)
    rw [mul_assoc, show (1 / 2 ^ 17 * 2 ^ 17 : ℝ) = 1 by norm_num, mul_one] at this
    linarith only [this]
  have hm2 : (-126 * 2 ^ 17 + 1 : ℝ) ≤ m := by
    have : -126 * 2 ^ 17 < m := by exact_mod_cast hm1
    exact_mod_cast (by omega : -126 * 2 ^ 17 + 1 ≤ m)
  rw [hm]; push_cast
  linarith only [hm2]

/-! ## The fast path -/

/-- `2^(1/2) ≤ 3/2` and `7/10 ≤ 2^(-1/2)`. -/
private theorem two_rpow_half : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 ∧ 7 / 10 ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) := by
  have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ) = 2 := by
    rw [← Mathri.Real.two_rpow_add]; norm_num
  have h2 : (2 : ℝ) ^ (-1 / 2 : ℝ) * 2 ^ (-1 / 2 : ℝ) = 1 / 2 := by
    rw [← Mathri.Real.two_rpow_add, show (-1 / 2 + -1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num,
      Mathri.Real.two_rpow_int]; norm_num
  have p1 := Mathri.Real.two_rpow_pos (1 / 2)
  have p2 := Mathri.Real.two_rpow_pos (-1 / 2)
  constructor <;> nlinarith

/-! ## Exact products -/

/-- `p·2^k` is a grid point for `p ∈ [1/2, 2)`, `|k| ≤ 126`, and `p ≥ 1` at `k = -126`. -/
theorem mul_pow2_onGrid {p : Binary32} (hpf : Fin32 p) (hplo : 1 / 2 ≤ val p) (hphi : val p < 2)
    {k : ℤ} (hk : |k| ≤ 126) (hp1 : k = -126 → 1 ≤ val p) : OnGrid (val p * 2 ^ k) := by
  have hk' := abs_le.1 hk
  by_cases hp1' : 1 ≤ val p
  · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hpf) 0 (by
      rw [abs_of_pos (by linarith only [hplo])]; norm_num; exact hp1')
    have e : val p = n / 2 ^ 23 := by rw [hn]; norm_num; ring
    have hn' : (n : ℝ) < 2 ^ 24 := by
      rw [e] at hphi
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 23)).1 hphi
      linarith only [this]
    have hn0 : (0 : ℝ) ≤ n := by
      rw [e] at hplo
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 23)).1 hplo
      linarith only [this]
    rw [hn, mul_assoc, ← zpow_add₀ (by norm_num)]
    refine onGrid_of_int n _ ?_ (by omega)
    have : |(n : ℝ)| < 2 ^ 24 := by rw [abs_of_nonneg hn0]; exact hn'
    exact_mod_cast this
  · push Not at hp1'
    have hk125 : -125 ≤ k := by
      by_contra hc
      have : k = -126 := by omega
      linarith only [hp1 this, hp1']
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hpf) (-1) (by
      rw [abs_of_pos (by linarith only [hplo])]; norm_num; exact hplo)
    have e : val p = n / 2 ^ 24 := by rw [hn]; norm_num; ring
    have hn' : (n : ℝ) < 2 ^ 24 := by
      rw [e] at hp1'
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 24)).1 hp1'
      linarith only [this]
    have hn0 : (0 : ℝ) ≤ n := by
      rw [e] at hplo
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 24)).1 hplo
      linarith only [this]
    rw [hn, mul_assoc, ← zpow_add₀ (by norm_num)]
    refine onGrid_of_int n _ ?_ (by omega)
    have : |(n : ℝ)| < 2 ^ 24 := by rw [abs_of_nonneg hn0]; exact hn'
    exact_mod_cast this

/-- **The fast path**: within the kernel's relative error `ε ≤ 2^-23` of `2^x`. -/
theorem e2pFast_spec {K : Binary32 → Binary32} {ε : ℝ} (hε : ε ≤ 1 / 2 ^ 23)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
      Fin32 (K r) ∧ |val (K r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r)
    {x : Binary32} (hx : Fin32 x) (h : |val x| < 126) :
    Fin32 (e2pFast K x) ∧ |val (e2pFast K x) - (2 : ℝ) ^ val x| ≤ ε * (2 : ℝ) ^ val x := by
  obtain ⟨k, hk, htf, htv, hrf, hrv, hxk, hk126⟩ := e2pRed_spec hx h
  obtain ⟨hsf, hsv⟩ := e2pScale_spec htf htv hk
  set r := x - (x + Mathri.Pi.c15 - Mathri.Pi.c15) with hr
  set R := val x - k with hRd
  obtain ⟨hpf, hp⟩ := hK r hrf (by rw [hrv]; exact hxk)
  rw [hrv] at hp
  set p := K r with hpd
  -- `2^R` and `p`
  have hR := abs_le.1 hxk
  obtain ⟨hs1, hs2⟩ := two_rpow_half
  have hT0 := Mathri.Real.two_rpow_pos R
  have hT1 : (2 : ℝ) ^ R ≤ 3 / 2 := (Mathri.Real.two_rpow_le hR.2).trans hs1
  have hT2 : 7 / 10 ≤ (2 : ℝ) ^ R :=
    hs2.trans (Mathri.Real.two_rpow_le (by linarith only [hR.1]))
  have hεT : ε * (2 : ℝ) ^ R ≤ 3 / 2 / 2 ^ 23 := by
    calc ε * (2 : ℝ) ^ R ≤ 1 / 2 ^ 23 * (3 / 2) := mul_le_mul hε hT1 hT0.le (by norm_num)
      _ = 3 / 2 / 2 ^ 23 := by ring
  have hp' := abs_le.1 hp
  have hplo : 1 / 2 ≤ val p := by linarith only [hp'.1, hεT, hT2]
  have hphi : val p < 2 := by linarith only [hp'.2, hεT, hT1]
  have hp1 : k = -126 → 1 ≤ val p := by
    intro hk1
    have hr17 := hk126 hk1
    obtain ⟨hL, -⟩ := Mathri.Real.ln2_mem
    have hL' : (69 / 100 : ℝ) ≤ Real.log 2 := by
      have : (69 / 100 : ℝ) ≤ (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
      linarith only [this, hL]
    have hexp : 1 + R * Real.log 2 ≤ (2 : ℝ) ^ R := by
      rw [Mathri.Real.two_rpow_eq]; linarith only [Real.add_one_le_exp (R * Real.log 2)]
    have : 1 / 2 ^ 17 * (69 / 100) ≤ R * Real.log 2 :=
      mul_le_mul hr17 hL' (by norm_num) (by linarith only [hr17])
    linarith only [hp'.1, hεT, hexp, this]
  -- `p·2^k` is exact and finite
  have hk' := abs_le.1 hk
  have hgrid : OnGrid (val p * 2 ^ k) := mul_pow2_onGrid hpf hplo hphi hk hp1
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk'.2
  have h2k0 : (0 : ℝ) < 2 ^ k := by positivity
  have hmf : Fin32 (p * e2pScale (x + Mathri.Pi.c15)) := mul_fin hpf hsf (by
    rw [hsv, abs_mul, abs_of_pos (by linarith only [hplo] : (0 : ℝ) < val p), abs_of_pos h2k0]
    calc val p * 2 ^ k ≤ 2 * 2 ^ (126 : ℤ) := mul_le_mul hphi.le h2k h2k0.le (by norm_num)
      _ = 2 ^ (127 : ℤ) := by norm_num)
  have hmv : val (p * e2pScale (x + Mathri.Pi.c15)) = val p * 2 ^ k := by
    rw [mul_val hmf, hsv, roundAt_of_onGrid hgrid]
  have hfast : e2pFast K x = p * e2pScale (x + Mathri.Pi.c15) := rfl
  rw [hfast]
  refine ⟨hmf, ?_⟩
  -- `2^x = 2^k·2^R`
  have hx2 : (2 : ℝ) ^ val x = 2 ^ k * 2 ^ R := by
    rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, hRd]; ring_nf
  rw [hmv, hx2, show val p * 2 ^ k - 2 ^ k * 2 ^ R = 2 ^ k * (val p - 2 ^ R) by ring, abs_mul,
    abs_of_pos h2k0]
  calc (2 : ℝ) ^ k * |val p - 2 ^ R| ≤ 2 ^ k * (ε * 2 ^ R) := mul_le_mul_of_nonneg_left hp h2k0.le
    _ = ε * (2 ^ k * 2 ^ R) := by ring


/-! ## The test on the word -/

set_option maxRecDepth 4000 in
/-- Below the word of `M/2^17` (a value in `[64, 128]`), `x` is finite and `|x| < M/2^17`: the test
of the binary32 `p1` programs on the word of `|x|`. -/
theorem abs_lt_of_word {x : Binary32} {M : ℕ} (hM1 : 2 ^ 23 ≤ M) (hM2 : M ≤ 2 ^ 24)
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      0x42800000 + (M - 2 ^ 23)) : Fin32 x ∧ |val x| < M / 2 ^ 17 := by
  have h64 : (64 : ℝ) ≤ M / 2 ^ 17 := by
    have hM : (8388608 : ℝ) ≤ M := by exact_mod_cast hM1
    rw [le_div_iff₀ (by norm_num)]; linarith only [hM]
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [Mathri.F32.word_abs_toNat _ hw] at h
  have hfin : Fin32 x := (fin_iff_word x).2 (by omega)
  refine ⟨hfin, ?_⟩
  by_cases h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
    have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
    have he0 : m.expField = 0 := (fields_of_word m).2.1.trans (hb ▸ h0)
    have h1 := model_abs_toReal_lt_of_expField_eq_zero m he0
    have hv : val x = m.toReal := by rw [← hm]; rfl
    rw [hv]
    exact h1.trans_le (le_trans (by norm_num) h64)
  rw [val_of_word x hfin h0, abs_mul, abs_mul]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity)]
  have hE : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≤ 133 := by omega
  by_cases h133 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 133
  · rw [h133]
    have hM : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) < M := by
      exact_mod_cast (by omega : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 < M)
    have e : (2 : ℝ) ^ (((133 : ℕ) : ℤ) - 150) = 1 / 2 ^ 17 := by norm_num
    rw [e]
    calc ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) * (1 / 2 ^ 17)
        < M * (1 / 2 ^ 17) := mul_lt_mul_of_pos_right hM (by norm_num)
      _ = M / 2 ^ 17 := by ring
  · have hM : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
      have : ExecFloat.Binary.toNatBits x % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
      exact_mod_cast (by omega : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 < 2 ^ 24)
    have hE' : (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤ -18 := by omega
    calc ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
          2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150)
        < 2 ^ 24 * 2 ^ (-18 : ℤ) :=
          mul_lt_mul hM (zpow_le_zpow_right₀ (by norm_num) hE') (by positivity) (by positivity)
      _ ≤ M / 2 ^ 17 := le_trans (by norm_num) h64

end Mathri.Exp2
