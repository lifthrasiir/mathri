/-
The half-angle kernel (`Mathri.Asinh.HalfReal`) in binary64: its last part, common to `asinh`, `acosh` and
`atanh`, and `atanh` whole. No table, one division, FMA.

    haEnd c Q k0 sL s:   t = s·s;  fma(k0, c, fma(sL·t, Q(t), sL))          sL = s, or s + s

    atanh, a = |x|, 2^-26 ≤ a < 1 - 2^-17:
      n = 1 + a,  D = 1 - a
      kk = (bits n - bits D + C) >> 52                    k = kk - 1023 ≥ 0,  C = (1023 + 1/4)·2^52
      P = 2^k,  s = fma(a, 1 + P, 1 - P)/fma(a, 1 - P, 1 + P)
      haEnd(log 2/2, Q, k, s, s)

`(1 + a)/(1 - a) = 2^k·z` with `z` in `[0.799, 1.751]`, and `s = (z - 1)/(z + 1)`; for `k = 0` it is `a`,
exactly.
-/
module

public import Mathri.Asinh.HalfReal
public import Mathri.Asinh.F64.CR.AtanhFastXFn
public import Mathri.F64.Cvt
public import Mathri.F64.Word
public import Mathri.Log2.F64.Fn
import Mathri.Asinh.HalfSel
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.Log.F64.CR.FastDD
import Mathri.Log2.Red
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Relative rounding -/

/-- The relative error of an operation whose result is above `2^-900`, or `0`. -/
noncomputable def hU : ℝ := 1 / 2 ^ 53 + 1 / 2 ^ 100

theorem hU_pos : 0 ≤ hU := by unfold hU; positivity
theorem hU_le : hU ≤ 1 / 2 ^ 20 := by unfold hU; norm_num

theorem rel_round {x : ℝ} (h : x = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ |x|) :
    Rel hU (Model.roundAt fmt x) x := by
  rcases h with h | h
  · rw [h, Rel, roundAt_of_onGrid onGrid_zero]; simp
  · refine (roundAt_err x).trans ?_
    have h1 : η = 2 ^ (-900 : ℤ) / 2 ^ 175 := by unfold η; norm_num
    rw [u_val, h1]
    unfold hU
    have := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2 ^ 175)
    have h2 : |x| / 2 ^ 175 ≤ |x| / 2 ^ 100 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
    linarith only [this, h2]

theorem rel_of_small {x : ℝ} {n : ℕ} (hn : n ≤ 900) (h : x = 0 ∨ 1 / 2 ^ n ≤ |x|) :
    x = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ |x| := by
  refine h.imp_right fun h => le_trans ?_ h
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-! ## The last part -/

/-- `-1023`-biased exponents. -/
def haEnd (c : Nat) (Q : Binary64 → Binary64) (k0 sL s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma k0 (d64 c) (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)

/-- A polynomial of the kernel: for `|s| ≤ 0.2735` and `t ≈ s²`, `Q(t)` is within `3u` of a `p` with
`s + s³·p` within `ε·|s|` of `artanh s`. -/
def HalfQ (Q : Binary64 → Binary64) (ε : ℝ) : Prop :=
  ∀ (s : ℝ) (t : Binary64), Fin64 t → |s| ≤ 2735 / 10000 → Rel hU (val t) (s * s) →
    Fin64 (Q t) ∧ |val (Q t)| ≤ 36 / 100 ∧
      ∃ p : ℝ, |val (Q t) - p| ≤ 3 * hU ∧ |s + s * (s * s) * p - Real.artanh s| ≤ ε * |s|

/-- The inner FMA, for `half_arg`. -/
theorem haInner {Q : Binary64 → Binary64} {ε L : ℝ} (hQ : HalfQ Q ε) (hL : 1 ≤ L) (hL2 : L ≤ 2)
    {sL s : Binary64} (fs : Fin64 s) (fL : Fin64 sL) (vL : val sL = L * val s)
    (h0 : val s = 0 ∨ 1 / 2 ^ 200 ≤ |val s|) (h26 : |val s| ≤ 2735 / 10000) :
    Fin64 (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL) ∧
      |val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)| ≤ 1 ∧
      |val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL) - L * Real.artanh (val s)| ≤
        (ε + 132 / 100 * hU) * (L * |val s|) := by
  have hU1 := hU_le
  have hU0 := hU_pos
  have hss : |val s * val s| ≤ 2735 / 10000 * (2735 / 10000) := by
    rw [abs_mul]; exact mul_le_mul h26 h26 (abs_nonneg _) (by norm_num)
  obtain ⟨ft, vt⟩ := mul_ok fs fs (hss.trans (by norm_num))
  have rt : Rel hU (val (s * s)) (val s * val s) := by
    rw [vt]
    refine rel_round (rel_of_small (n := 400) (by norm_num) (h0.imp (fun h => by rw [h, zero_mul]) fun h => ?_))
    rw [abs_mul]
    have := mul_le_mul h h (by norm_num) (abs_nonneg _)
    exact le_trans (by norm_num) this
  have bt := rt.abs_le
  have bt1 : |val (s * s)| ≤ 75 / 1000 := by
    have := mul_le_mul_of_nonneg_right (show 1 + hU ≤ 1001 / 1000 by linarith only [hU1]) (abs_nonneg (val s * val s))
    linarith only [bt, this, hss]
  have bL : |val sL| ≤ 55 / 100 := by
    rw [vL, abs_mul, abs_of_nonneg (by linarith only [hL])]
    have := mul_le_mul hL2 h26 (abs_nonneg _) (by norm_num); linarith only [this]
  have bm : |val sL * val (s * s)| ≤ 42 / 1000 := by
    rw [abs_mul]
    have := mul_le_mul bL bt1 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fm, vm⟩ := mul_ok fL ft (bm.trans (by norm_num))
  have rm : Rel hU (val (sL * (s * s))) (L * val s * val (s * s)) := by
    rw [vm, vL]
    refine rel_round (rel_of_small (n := 700) (by norm_num) (h0.imp (fun h => by rw [h]; ring) fun h => ?_))
    have h1 : 1 / 2 ^ 401 ≤ |val (s * s)| := by
      have h2 := abs_sub_abs_le_abs_sub (val s * val s) (val (s * s))
      rw [abs_sub_comm] at h2
      have h3 : 1 / 2 ^ 400 ≤ |val s * val s| := by
        rw [abs_mul]; exact le_trans (by norm_num) (mul_le_mul h h (by norm_num) (abs_nonneg _))
      have h4 := mul_le_mul_of_nonneg_right hU1 (abs_nonneg (val s * val s))
      have h5 : (1 : ℝ) / 2 ^ 401 = 1 / 2 ^ 400 / 2 := by norm_num
      rw [h5]
      linarith only [h2, h3, h4, rt]
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hL])]
    have h2 := mul_le_mul (mul_le_mul hL h (by norm_num) (by linarith only [hL])) h1 (by norm_num)
      (mul_nonneg (by linarith only [hL]) (abs_nonneg _))
    exact le_trans (by norm_num) h2
  have bm1 : |val (sL * (s * s))| ≤ 5 / 100 := by
    have h1 := rm.abs_le
    rw [← vL] at h1
    have := mul_le_mul_of_nonneg_right (show 1 + hU ≤ 1001 / 1000 by linarith only [hU1])
      (abs_nonneg (val sL * val (s * s)))
    linarith only [h1, this, bm]
  obtain ⟨fq, bq, p, hp1, hp2⟩ := hQ (val s) (s * s) ft h26 rt
  have bmq : |val (sL * (s * s)) * val (Q (s * s))| ≤ 2 / 100 := by
    rw [abs_mul]
    have := mul_le_mul bm1 bq (abs_nonneg _) (by norm_num); linarith only [this]
  have bi : |val (sL * (s * s)) * val (Q (s * s)) + val sL| ≤ 6 / 10 := by
    have := abs_add_le (val (sL * (s * s)) * val (Q (s * s))) (val sL); linarith only [this, bmq, bL]
  have fi := fma_fin fm fq fL (big64 (bi.trans (by norm_num)))
  have vi := fma_val fi
  have ri : Rel hU (val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL))
      (val (sL * (s * s)) * val (Q (s * s)) + L * val s) := by
    rw [vi, vL]
    refine rel_round (rel_of_small (n := 300) (by norm_num) (h0.imp (fun h => ?_) fun h => ?_))
    · have : val (sL * (s * s)) = 0 := by
        have h1 := rm.abs_le
        rw [h, mul_zero, zero_mul, abs_zero, mul_zero] at h1
        exact abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
      rw [this, h]; ring
    · have h1 : |val (sL * (s * s)) * val (Q (s * s))| ≤ 1 / 2 * (L * |val s|) := by
        rw [abs_mul]
        have h2 := rm.abs_le
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hL] : 0 ≤ L)] at h2
        have h3 := mul_nonneg (by linarith only [hL] : 0 ≤ L) (abs_nonneg (val s))
        have h4 : |val (sL * (s * s))| ≤ L * |val s| := by
          have h5 := mul_le_mul_of_nonneg_left bt1 h3
          have h6 := mul_le_mul (show 1 + hU ≤ 1001 / 1000 by linarith only [hU1]) h5
            (mul_nonneg h3 (abs_nonneg _)) (by norm_num)
          linarith only [h2, h6, h3]
        have := mul_le_mul h4 bq (abs_nonneg _) h3
        linarith only [this, h3]
      have h2 := abs_sub_abs_le_abs_sub (L * val s) (-(val (sL * (s * s)) * val (Q (s * s))))
      rw [abs_neg, sub_neg_eq_add, abs_mul L, abs_of_nonneg (by linarith only [hL] : 0 ≤ L), add_comm (L * val s)] at h2
      have h3 := mul_le_mul hL h (by norm_num) (by linarith only [hL])
      refine le_trans (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 * (1 * (1 / 2 ^ 200))) ?_
      linarith only [h1, h2, h3]
  refine ⟨fi, ?_, half_inner hU0 hU1 (by linarith only [hL]) h26 rt rm hp1 bq hp2 ri⟩
  have h1 := ri.abs_le
  rw [← vL] at h1
  have := mul_le_mul_of_nonneg_right (show 1 + hU ≤ 1001 / 1000 by linarith only [hU1])
    (abs_nonneg (val (sL * (s * s)) * val (Q (s * s)) + val sL))
  linarith only [h1, this, bi]

/-! ## `atanh` -/

/-- The word `C`: `1023 + 1/4` in the exponent field. -/
def wAtSel : BitVec 64 := 0x3ff4000000000000#64

/-- `kk = k + 1023`. -/
def atKK (n D : Binary64) : BitVec 64 := (F64.bits64 n - F64.bits64 D + wAtSel) >>> 52

/-- `2^k`. -/
def haP (kk : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (kk <<< 52).toNat

/-- `k`. -/
def haK (kk : BitVec 64) : Binary64 := cvt64F (kk - 1023#64)

/-- `atanh a`, for `a = |x|`. -/
def atHalf (c : Nat) (Q : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  let P := haP (atKK (d64 wOne64 + a) (d64 wOne64 - a))
  let s := ExecFloat.Binary.fma a (d64 wOne64 + P) (d64 wOne64 - P) /
    ExecFloat.Binary.fma a (d64 wOne64 - P) (d64 wOne64 + P)
  haEnd c Q (haK (atKK (d64 wOne64 + a) (d64 wOne64 - a))) s s

/-- A positive normal binary64 in `[2^-1000, 2^1000]` as `2^e·(1 + f)`, and its word. -/
theorem word_split {x : Binary64} (hx : Fin64 x) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val x) :
    ∃ (e : ℕ) (m : ℕ), ExecFloat.Binary.toNatBits x = e * 2 ^ 52 + m ∧ m < 2 ^ 52 ∧ 1 ≤ e ∧ e < 2047 ∧
      val x = 2 ^ ((e : ℤ) - 1023) * (1 + (m : ℝ) / 2 ^ 52) := by
  have hp : 0 < val x := (two_zpow_pos _).trans_le h0
  obtain ⟨-, w1⟩ := word_pos hx hp
  have hf := (fin_iff_word64 x).1 hx
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra hc
    have h1 := abs_val_lt_of_word (x := x) (by omega)
    rw [abs_of_pos hp] at h1
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h0]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt (by omega)
  have hv := val_word hx (by omega)
  rw [ite_eq_left (by omega), one_mul, hm] at hv
  refine ⟨ExecFloat.Binary.toNatBits x / 2 ^ 52, ExecFloat.Binary.toNatBits x % 2 ^ 52, by omega,
    by omega, by omega, by omega, ?_⟩
  rw [hv]
  unfold wordAbs
  rw [show (((ExecFloat.Binary.toNatBits x / 2 ^ 52 : ℕ) : ℤ) - 1075) =
    ((ExecFloat.Binary.toNatBits x / 2 ^ 52 : ℕ) : ℤ) - 1023 + -52 by ring, zpow_add₀ (by norm_num)]
  push_cast
  rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
  ring

set_option maxRecDepth 8000 in
/-- The word of `2^k` and `k`, for `0 ≤ k ≤ 1000`. -/
theorem haPK_spec {kk : BitVec 64} {k : ℕ} (hk : kk.toNat = k + 1023) (h1 : k ≤ 1000) :
    Fin64 (haP kk) ∧ val (haP kk) = 2 ^ (k : ℤ) ∧ Fin64 (haK kk) ∧ val (haK kk) = k := by
  have hw : (kk <<< 52).toNat = (k + 1023) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, hk, Nat.shiftLeft_eq]; omega
  have hs : (kk - 1023#64).toNat = k := by
    rw [BitVec.toNat_sub, hk]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨f1, v1⟩ := Mathri.Log.lf_word_fin (a := (k + 1023) * 2 ^ 52) (by omega) (by omega)
  obtain ⟨f2, v2⟩ := Mathri.Log2.cvt_small (a := kk - 1023#64) (by omega)
  rw [hs] at v2
  rw [Mathri.Log.lf_wordAbs_exp, show (((k + 1023 : ℕ) : ℤ) - 1023) = k by push_cast; ring] at v1
  unfold haP haK
  rw [hw]
  exact ⟨f1, v1, f2, v2⟩

/-- The word of the choice, on naturals. -/
private theorem atKK_word {n D : Binary64} {e m d g : ℕ} (w1 : ExecFloat.Binary.toNatBits n = e * 2 ^ 52 + m)
    (w2 : ExecFloat.Binary.toNatBits D = d * 2 ^ 52 + g) (hm : m < 2 ^ 52) (hg : g < 2 ^ 52) (he1 : 1023 ≤ e)
    (he2 : e ≤ 1024) (hd1 : 1006 ≤ d) (hd2 : d < 1023 ∨ (d = 1023 ∧ g = 0)) :
    ∃ k : ℕ, (atKK n D).toNat = k + 1023 ∧ k ≤ 20 ∧
      (k + 1023) * 2 ^ 52 + d * 2 ^ 52 + g ≤ (e + 1023) * 2 ^ 52 + m + 1125899906842624 ∧
      (e + 1023) * 2 ^ 52 + m + 1125899906842624 < (k + 1023 + 1) * 2 ^ 52 + d * 2 ^ 52 + g := by
  have hT : (F64.bits64 n - F64.bits64 D + wAtSel).toNat =
      (e + 1023) * 2 ^ 52 + m + 1125899906842624 - (d * 2 ^ 52 + g) := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, sp64_bits, sp64_bits, w1, w2,
      show wAtSel.toNat = 1023 * 2 ^ 52 + 1125899906842624 from by
        decide]
    omega
  have hkk : (atKK n D).toNat =
      ((e + 1023) * 2 ^ 52 + m + 1125899906842624 - (d * 2 ^ 52 + g)) / 2 ^ 52 := by
    unfold atKK; rw [BitVec.toNat_ushiftRight, hT, Nat.shiftRight_eq_div_pow]
  refine ⟨((e + 1023) * 2 ^ 52 + m + 1125899906842624 - (d * 2 ^ 52 + g)) / 2 ^ 52 - 1023, ?_, ?_, ?_, ?_⟩
  · rw [hkk]; omega
  all_goals omega

/-- The choice of `k` on `n` and `D`. -/
theorem atKK_spec {n D : Binary64} (fn : Fin64 n) (fD : Fin64 D) (n0 : 1 ≤ val n) (n1 : val n ≤ 2)
    (D0 : 1 / 2 ^ 17 ≤ val D) (D1 : val D ≤ 1) :
    ∃ k : ℕ, (atKK n D).toNat = k + 1023 ∧ k ≤ 20 ∧
      8 / 10 ≤ val n / (2 ^ (k : ℤ) * val D) ∧ val n / (2 ^ (k : ℤ) * val D) ≤ 175 / 100 := by
  have m1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 17 := by
    rw [show (1 : ℝ) / 2 ^ 17 = 2 ^ (-17 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨e, m, w1, hm, e1, e2, v1⟩ := word_split fn (m1000.trans (le_trans (by norm_num) n0))
  obtain ⟨d, g, w2, hg, d1, d2, v2⟩ := word_split fD (m1000.trans D0)
  have fr : ∀ {j : ℕ}, j < 2 ^ 52 → (0 : ℝ) ≤ (j : ℝ) / 2 ^ 52 ∧ (j : ℝ) / 2 ^ 52 < 1 := fun h =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; exact_mod_cast h⟩
  obtain ⟨f0, f1⟩ := fr hm
  obtain ⟨g0, g1⟩ := fr hg
  -- the exponents
  have lt_of : ∀ {i j : ℤ}, (2 : ℝ) ^ i < 2 ^ j → i < j := fun h =>
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  have p1 := two_zpow_pos ((e : ℤ) - 1023)
  have p2 := two_zpow_pos ((d : ℤ) - 1023)
  have he1 : 1023 ≤ e := by
    have : (0 : ℤ) < (e : ℤ) - 1023 + 1 := lt_of (by
      rw [zpow_add₀ (by norm_num), zpow_zero, zpow_one]
      have := mul_lt_mul_of_pos_left (show 1 + (m : ℝ) / 2 ^ 52 < 2 by linarith only [f1]) p1
      linarith only [this, v1, n0])
    omega
  have he2 : e ≤ 1024 := by
    have : (e : ℤ) - 1023 < 2 := lt_of (by
      have := mul_nonneg p1.le f0
      norm_num; linarith only [this, v1, n1])
    omega
  have hd1 : 1006 ≤ d := by
    have : (-17 : ℤ) < (d : ℤ) - 1023 + 1 := lt_of (by
      rw [zpow_add₀ (by norm_num), zpow_one, show (2 : ℝ) ^ (-17 : ℤ) = 1 / 2 ^ 17 by norm_num]
      have := mul_lt_mul_of_pos_left (show 1 + (g : ℝ) / 2 ^ 52 < 2 by linarith only [g1]) p2
      linarith only [this, v2, D0])
    omega
  have hd2 : d < 1023 ∨ (d = 1023 ∧ g = 0) := by
    have h1 : (d : ℤ) - 1023 < 1 := lt_of (by
      have := mul_nonneg p2.le g0
      norm_num; linarith only [this, v2, D1])
    by_cases h : d < 1023
    · exact .inl h
    · refine .inr ⟨by omega, ?_⟩
      rw [show (d : ℤ) - 1023 = 0 by omega, zpow_zero, one_mul] at v2
      have h2 : (g : ℝ) / 2 ^ 52 ≤ 0 := by linarith only [v2, D1]
      rw [div_le_iff₀ (by positivity), zero_mul] at h2
      exact_mod_cast le_antisymm h2 (Nat.cast_nonneg g)
  obtain ⟨k, hk, hk20, a1, a2⟩ := atKK_word w1 w2 hm hg he1 he2 hd1 hd2
  refine ⟨k, hk, hk20, ?_⟩
  rw [v1, v2]
  have b1 : (((k + 1023) * 2 ^ 52 + d * 2 ^ 52 + g : ℕ) : ℝ) ≤
      (((e + 1023) * 2 ^ 52 + m + 1125899906842624 : ℕ) : ℝ) := by exact_mod_cast a1
  have b2 : (((e + 1023) * 2 ^ 52 + m + 1125899906842624 : ℕ) : ℝ) <
      (((k + 1023 + 1) * 2 ^ 52 + d * 2 ^ 52 + g : ℕ) : ℝ) := by exact_mod_cast a2
  push_cast at b1 b2
  refine sel_quot f0 f1 g0 g1 ?_ ?_ <;>
    push_cast <;> linarith only [b1, b2]

/-- The last FMA. -/
theorem haEnd_spec {c : Nat} {C : ℚ} (hc : decodes c C = true) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    {Q : Binary64 → Binary64} {k0 sL s : Binary64} {k : ℕ} (fk : Fin64 k0) (vk : val k0 = k) (hk : k ≤ 1000)
    (fi : Fin64 (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL))
    (bi : |val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)| ≤ 1)
    (h0 : 1 / 2 ^ 100 ≤ |(k : ℝ) * C + val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)|) :
    Fin64 (haEnd c Q k0 sL s) ∧ Rel hU (val (haEnd c Q k0 sL s))
      ((k : ℝ) * C + val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)) := by
  obtain ⟨fc, vc⟩ := of_decodes hc
  have hC0' : (0 : ℝ) ≤ C := by exact_mod_cast hC0
  have hC1' : (C : ℝ) ≤ 1 := by exact_mod_cast hC1
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  unfold haEnd
  set i := ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL
  have b : |val k0 * val (d64 c) + val i| ≤ 2 ^ 64 := by
    rw [vk, vc]
    have h1 := abs_add_le ((k : ℝ) * C) (val i)
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hC0')] at h1
    have h2 := mul_le_mul hk' hC1' hC0' (by norm_num)
    linarith only [h1, h2, bi]
  have f := fma_fin fk fc fi (big64 b)
  refine ⟨f, ?_⟩
  rw [fma_val f, vk, vc]
  exact rel_round (rel_of_small (n := 100) (by norm_num) (.inr h0))

/-- `1 ± 2^k`, exactly. -/
private theorem one_pm {P : Binary64} {k : ℕ} (fP : Fin64 P) (vP : val P = 2 ^ (k : ℤ)) (hk : k ≤ 20) :
    Fin64 (d64 wOne64 + P) ∧ val (d64 wOne64 + P) = 1 + 2 ^ k ∧
      Fin64 (d64 wOne64 - P) ∧ val (d64 wOne64 - P) = 1 - 2 ^ k := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hp : (2 : ℤ) ^ k ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hk
  have hp0 : (0 : ℤ) < 2 ^ k := by positivity
  rw [zpow_natCast] at vP
  have hpr : (2 : ℝ) ^ k ≤ 2 ^ 20 := by exact_mod_cast hp
  have hpr0 : (0 : ℝ) < 2 ^ k := by positivity
  have g1 : OnGrid (1 + 2 ^ k) := by
    have := onGrid_int (1 + 2 ^ k) (by rw [abs_lt]; constructor <;> linarith only [hp, hp0])
    push_cast at this; exact this
  have g2 : OnGrid (1 - 2 ^ k) := by
    have := onGrid_int (1 - 2 ^ k) (by rw [abs_lt]; constructor <;> linarith only [hp, hp0])
    push_cast at this; exact this
  obtain ⟨a1, a2⟩ := add_ex f1 fP (by rw [v1, vP]; exact g1) (by
    rw [v1, vP, abs_le]; constructor <;> linarith only [hpr, hpr0])
  obtain ⟨b1, b2⟩ := sub_ex f1 fP (by rw [v1, vP]; exact g2) (by
    rw [v1, vP, abs_le]; constructor <;> linarith only [hpr, hpr0])
  exact ⟨a1, by rw [a2, v1, vP], b1, by rw [b2, v1, vP]⟩

/-- The constant `log 2/2`, good to `0.31·hU`. -/
def wHalfLn2 : Nat := 0x3fd62e42fefa39ef

private theorem half_ln2 : ∃ C : ℚ, decodes wHalfLn2 C = true ∧ 0 ≤ C ∧ C ≤ 1 ∧
    |(C : ℝ) - Real.log 2 / 2| ≤ 31 / 100 * hU * (Real.log 2 / 2) := by
  refine ⟨6243314768165359 / 2 ^ 54, by decide +kernel, by norm_num, by norm_num, ?_⟩
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have h3 : 1 / 2 ^ 53 ≤ hU := by unfold hU; norm_num
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h4]

/-- `n` and `D` against `1 ± a`. -/
private theorem at_nD {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a ≤ 1 - 1 / 2 ^ 17) :
    ∃ k : ℕ, k ≤ 20 ∧ (atKK (d64 wOne64 + a) (d64 wOne64 - a)).toNat = k + 1023 ∧
      799 / 1000 ≤ (1 + val a) / (2 ^ k * (1 - val a)) ∧
      (1 + val a) / (2 ^ k * (1 - val a)) ≤ 1751 / 1000 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hU1 : hU ≤ 1 / 2 ^ 50 := by unfold hU; norm_num
  have hU0 := hU_pos
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hM : 1 / 2 ^ 17 ≤ 1 - val a := by linarith only [h1]
  obtain ⟨fn, vn⟩ := add_ok f1 fa (by rw [v1, abs_of_pos (by linarith only [hA0])]; linarith only [h1])
  obtain ⟨fD, vD⟩ := sub_ok f1 fa (by rw [v1, abs_of_pos (by linarith only [hM])]; linarith only [hA0])
  rw [v1] at vn vD
  have rn := rel_round (x := 1 + val a) (rel_of_small (n := 1) (by norm_num) (.inr (by
    rw [abs_of_pos (by linarith only [hA0])]; linarith only [hA0])))
  have rD := rel_round (x := 1 - val a) (rel_of_small (n := 17) (by norm_num) (.inr (by
    rw [abs_of_pos (by linarith only [hM])]; exact hM)))
  rw [← vn, Rel, abs_of_pos (show 0 < 1 + val a by linarith only [hA0])] at rn
  rw [← vD, Rel, abs_of_pos (show 0 < 1 - val a by linarith only [hM])] at rD
  have n0 : 1 ≤ val (d64 wOne64 + a) := by rw [vn]; exact rn_ge onGrid_one (by linarith only [hA0])
  have n1 : val (d64 wOne64 + a) ≤ 2 := by
    rw [vn]; exact rn_le (by simpa using onGrid_int 2 (by norm_num)) (by linarith only [h1])
  have D0 : 1 / 2 ^ 17 ≤ val (d64 wOne64 - a) := by rw [vD]; exact rn_ge (onGrid_pow 17 (by norm_num)) hM
  have D1 : val (d64 wOne64 - a) ≤ 1 := by rw [vD]; exact rn_le onGrid_one (by linarith only [hA0])
  obtain ⟨k, hk, hk20, z1, z2⟩ := atKK_spec fn fD n0 n1 D0 D1
  refine ⟨k, hk20, hk, ?_⟩
  rw [zpow_natCast] at z1 z2
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have hDp : 0 < val (d64 wOne64 - a) := lt_of_lt_of_le (by norm_num) D0
  have hMp : 0 < 1 - val a := lt_of_lt_of_le (by norm_num) hM
  rw [le_div_iff₀ (mul_pos hP hDp)] at z1
  rw [div_le_iff₀ (mul_pos hP hDp)] at z2
  have q1 := mul_le_mul_of_nonneg_left (abs_le.1 rD).1 hP.le
  have q2 := mul_le_mul_of_nonneg_left (abs_le.1 rD).2 hP.le
  have hPM : 0 < 2 ^ k * (1 - val a) := mul_pos hP hMp
  have q3 := mul_le_mul_of_nonneg_right hU1 hPM.le
  have q4 := mul_le_mul_of_nonneg_right hU1 (show 0 ≤ 1 + val a by linarith only [hA0])
  obtain ⟨r1, r2⟩ := abs_le.1 rn
  constructor
  · rw [le_div_iff₀ hPM]; linarith only [z1, q1, q3, q4, r2, hPM, hA0]
  · rw [div_le_iff₀ hPM]; linarith only [z2, q2, q3, q4, r1, hPM, hA0]

/-- **`atanh`'s kernel**: within `(1.01·ε + 3.9·hU)` of `artanh a`, relatively. -/
theorem atHalf_spec {Q : Binary64 → Binary64} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a ≤ 1 - 1 / 2 ^ 17) :
    Fin64 (atHalf wHalfLn2 Q a) ∧ |val (atHalf wHalfLn2 Q a) - Real.artanh (val a)| ≤
      (101 / 100 * ε + 39 / 10 * hU) * Real.artanh (val a) := by
  have hU0 := hU_pos
  have hU1 := hU_le
  obtain ⟨C, hC, hC0, hC1, hCe⟩ := half_ln2
  obtain ⟨k, hk20, hk, z1, z2⟩ := at_nD fa h0 h1
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hM : 0 < 1 - val a := lt_of_lt_of_le (by norm_num) (by linarith only [h1] : 1 / 2 ^ 17 ≤ 1 - val a)
  obtain ⟨fP, vP, fK, vK⟩ := haPK_spec hk (hk20.trans (by norm_num))
  obtain ⟨fA, vA, fB, vB⟩ := one_pm fP vP hk20
  unfold atHalf
  simp only []
  set kk := atKK (d64 wOne64 + a) (d64 wOne64 - a)
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hP2 : (2 : ℝ) ^ k ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hk20
  -- numerator and denominator
  set x1 := val a * (1 + 2 ^ k) + (1 - 2 ^ k) with hx1
  set x2 := val a * (1 - 2 ^ k) + (1 + 2 ^ k) with hx2
  have hPM : 0 < 2 ^ k * (1 - val a) := mul_pos hP hM
  have e1 : x1 = (1 + val a) - 2 ^ k * (1 - val a) := by rw [hx1]; ring
  have e2 : x2 = (1 + val a) + 2 ^ k * (1 - val a) := by rw [hx2]; ring
  have hx20 : 1 ≤ x2 := by rw [e2]; linarith only [hPM, hA0]
  have hPM2 : 2 ^ k * (1 - val a) ≤ 2 ^ 20 := by
    have := mul_le_mul hP2 (show 1 - val a ≤ 1 by linarith only [hA0]) hM.le (by norm_num); linarith only [this]
  have hx21 : x2 ≤ 2 ^ 21 := by rw [e2]; linarith only [hPM2, h1]
  have hx11 : |x1| ≤ x2 := by
    rw [e1, e2, abs_le]; constructor <;> linarith only [hPM, hA0]
  have f1 := fma_fin fa fA fB (big64 (by rw [vA, vB]; exact hx11.trans (by linarith only [hx21])))
  have f2 := fma_fin fa fB fA (big64 (by
    rw [vA, vB, abs_of_pos (by linarith only [hx20])]; linarith only [hx21]))
  have v1 := fma_val f1
  have v2 := fma_val f2
  rw [vA, vB, ← hx1] at v1
  rw [vA, vB, ← hx2] at v2
  have gx : x1 = 0 ∨ 1 / 2 ^ 78 ≤ |x1| := by
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fa) (-26) (by
      rw [abs_of_pos hA0]; exact le_of_eq_of_le (by norm_num) h0)
    have e : x1 = ((m * (1 + 2 ^ k) + (1 - 2 ^ k) * 2 ^ 78 : ℤ) : ℝ) * (1 / 2 ^ 78) := by
      rw [hx1, hm, show (-26 : ℤ) - 52 = -78 by norm_num, show (2 : ℝ) ^ (-78 : ℤ) = 1 / 2 ^ 78 by norm_num]
      push_cast; ring
    rw [e]
    by_cases h : (m * (1 + 2 ^ k) + (1 - 2 ^ k) * 2 ^ 78 : ℤ) = 0
    · left; rw [h]; simp
    · right
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 78)]
      have : (1 : ℝ) ≤ |((m * (1 + 2 ^ k) + (1 - 2 ^ k) * 2 ^ 78 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      exact le_mul_of_one_le_left (by norm_num) this
  have r1 : Rel hU _ x1 := rel_round (rel_of_small (n := 78) (by norm_num) gx)
  have r2 : Rel hU _ x2 := rel_round (rel_of_small (n := 1) (by norm_num) (.inr (by
    rw [abs_of_pos (by linarith only [hx20])]; linarith only [hx20])))
  rw [← v1] at r1
  rw [← v2] at r2
  set nu : Binary64 := ExecFloat.Binary.fma a (d64 wOne64 + haP kk) (d64 wOne64 - haP kk)
  set de : Binary64 := ExecFloat.Binary.fma a (d64 wOne64 - haP kk) (d64 wOne64 + haP kk)
  have hde : 1 / 2 ≤ val de := by
    rw [Rel, abs_of_pos (show 0 < x2 by linarith only [hx20])] at r2
    have := mul_le_mul_of_nonneg_right hU1 (show 0 ≤ x2 by linarith only [hx20])
    linarith only [(abs_le.1 r2).1, this, hx20]
  have hdp : 0 < val de := by linarith only [hde]
  have hnu : |val nu| ≤ 2 ^ 22 := by
    have := r1.abs_le
    have h2 := mul_le_mul (show 1 + hU ≤ 2 by linarith only [hU1]) (hx11.trans hx21) (abs_nonneg _) (by norm_num)
    linarith only [this, h2]
  have hnd : |val nu / val de| ≤ 2 ^ 23 := by
    rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    linarith only [hnu, hde]
  have hde0 : val de ≠ 0 := hdp.ne'
  obtain ⟨fs, vs⟩ := div_ok f1 f2 hde0 (hnd.trans (by norm_num))
  have hq0 : val nu / val de = 0 ∨ 1 / 2 ^ 110 ≤ |val nu / val de| := by
    rcases gx with h | h
    · left
      have := r1.abs_le
      rw [h, abs_zero, mul_zero] at this
      rw [abs_eq_zero.1 (le_antisymm this (abs_nonneg _)), zero_div]
    · right
      have h2 := abs_sub_abs_le_abs_sub x1 (val nu)
      rw [abs_sub_comm] at h2
      have h3 := mul_le_mul_of_nonneg_right hU1 (abs_nonneg x1)
      have h4 : 1 / 2 ^ 79 ≤ |val nu| := by
        have h5 : (1 : ℝ) / 2 ^ 79 = 1 / 2 ^ 78 / 2 := by norm_num
        rw [h5]; linarith only [h2, h3, r1, h]
      have h6 : val de ≤ 2 ^ 22 := by
        have := r2.abs_le
        rw [abs_of_pos (show 0 < x2 by linarith only [hx20])] at this
        have h7 := mul_le_mul (show 1 + hU ≤ 2 by linarith only [hU1]) hx21 (by linarith only [hx20]) (by norm_num)
        linarith only [this, h7, le_abs_self (val de)]
      rw [abs_div, abs_of_pos hdp, le_div_iff₀ hdp]
      have h8 : (1 : ℝ) / 2 ^ 110 * 2 ^ 22 ≤ 1 / 2 ^ 79 := by norm_num
      have h9 := mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 110)
      linarith only [h4, h8, h9]
  have rs : Rel hU (val (nu / de)) (val nu / val de) := by
    rw [vs]; exact rel_round (rel_of_small (n := 110) (by norm_num) hq0)
  have hs := rel_div hU0 hU1 (by linarith only [hx20]) r1 r2 rs
  set s : Binary64 := nu / de
  -- `z`
  set z := (1 + val a) / (2 ^ k * (1 - val a)) with hz
  have hs0 : x1 / x2 = (z - 1) / (z + 1) := by
    rw [e1, e2, hz]; field_simp
  have hF : Real.artanh (val a) = ((k : ℤ) : ℝ) * Real.log 2 / 2 + Real.artanh (x1 / x2) := by
    rw [hs0, ← half_split (by linarith only [z1]) (k : ℤ), Real.artanh_eq_half_log
      ⟨by linarith only [hA0], by linarith only [hM]⟩, zpow_natCast]
    rw [show 2 ^ k * z = (1 + val a) / (1 - val a) by rw [hz]; field_simp]; ring
  have hs2 : |x1 / x2| ≤ 2733 / 10000 := by
    rw [hs0, abs_le]
    have : 0 < z + 1 := by linarith only [z1]
    constructor
    · rw [le_div_iff₀ this]; linarith only [z1]
    · rw [div_le_iff₀ this]; linarith only [z2]
  have vL : val s = 1 * val s := (one_mul _).symm
  have hsη := mul_le_mul_of_nonneg_right (show 302 / 100 * hU ≤ 1 / 2 ^ 18 by linarith only [hU1])
    (abs_nonneg (x1 / x2))
  have hs3 : |val s| ≤ 2735 / 10000 := by
    have := abs_sub_abs_le_abs_sub (val s) (x1 / x2)
    linarith only [this, hs, hsη, hs2]
  have hs4 : val s = 0 ∨ 1 / 2 ^ 200 ≤ |val s| := by
    rcases hq0 with h | h
    · left; rw [vs, h]; exact roundAt_of_onGrid onGrid_zero
    · right
      have h2 := abs_sub_abs_le_abs_sub (val nu / val de) (val s)
      rw [abs_sub_comm] at h2
      have h3 := mul_le_mul_of_nonneg_right hU1 (abs_nonneg (val nu / val de))
      have h5 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 110 / 2 := by norm_num
      linarith only [h2, h3, h5, rs, h]
  obtain ⟨fi, bi, ei⟩ := haInner hQ le_rfl one_le_two fs fs vL hs4 hs3
  have hκ0 : 0 ≤ ε + 132 / 100 * hU := by positivity
  have hκ1 : ε + 132 / 100 * hU ≤ 1 / 2 ^ 12 := by linarith only [hε, hU1]
  have hF0 : 0 ≤ Real.artanh (val a) := by
    have := le_artanh hA0.le (by linarith only [hM]); linarith only [this, hA0]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · -- `s = a`
    subst hk0
    have x1a : x1 = 2 * val a := by rw [hx1]; norm_num; ring
    have x2a : x2 = 2 := by rw [hx2]; norm_num
    have n1 : val nu = 2 * val a := by
      rw [v1, x1a]; exact roundAt_of_onGrid (onGrid_two_mul (onGrid_val fa))
    have d1 : val de = 2 := by
      rw [v2, x2a]; exact roundAt_of_onGrid (by simpa using onGrid_int 2 (by norm_num))
    have sa : val s = val a := by
      rw [vs, n1, d1, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact roundAt_of_onGrid (onGrid_val fa)
    rw [sa] at hs3 ei
    rw [abs_of_pos hA0] at hs3
    have hi := (abs_le.1 (ei)).1
    have la := le_artanh hA0.le (by linarith only [hM])
    have h5 : 1 / 2 ^ 100 ≤ |((0 : ℕ) : ℝ) * C + val (ExecFloat.Binary.fma (s * (s * s)) (Q (s * s)) s)| := by
      rw [Nat.cast_zero, zero_mul, zero_add]
      refine le_trans ?_ (le_abs_self _)
      rw [abs_of_pos hA0] at hi
      have h6 := mul_le_mul_of_nonneg_right hκ1 hA0.le
      have h7 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 26 / 2 := by norm_num
      linarith only [hi, h6, la, h0, h7]
    obtain ⟨fy, ry⟩ := haEnd_spec hC hC0 hC1 fK vK (by norm_num) fi bi h5
    refine ⟨fy, ?_⟩
    rw [Nat.cast_zero] at ry
    have := half_zero hU0 hU1 hκ0 hκ1 (le_refl (0 : ℝ)) (by norm_num) zero_le_one hA0.le
      (s := val a) (s0 := val a) (by
        have e : val a = (z - 1) / (z + 1) := by rw [← hs0, x1a, x2a]; ring
        have := (abs_le.1 hs2).2
        rwa [hs0, ← e] at this) (one_mul _).symm (by simp) (fun _ => ei) ry
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hF0)
    linarith only [hε0, hU0]
  · have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk0
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have h5 : 1 / 2 ^ 100 ≤ |(k : ℝ) * C + val (ExecFloat.Binary.fma (s * (s * s)) (Q (s * s)) s)| := by
      refine le_trans ?_ (le_abs_self _)
      have hl := Real.log_two_gt_d9
      have c1 : 34 / 100 ≤ (C : ℝ) := by
        have h6 := mul_le_mul_of_nonneg_right hU1 (by linarith only [hl] : 0 ≤ Real.log 2 / 2)
        have h7 := Real.log_two_lt_d9
        linarith only [(abs_le.1 hCe).1, h6, hl, h7]
      have c2 := mul_le_mul_of_nonneg_right hk1 (by linarith only [c1] : (0 : ℝ) ≤ C)
      have a1 := artanh_abs_le (hs3.trans (by norm_num))
      have a2 := mul_le_mul hκ1 (show 1 * |val s| ≤ 1 by linarith only [hs3])
        (by rw [one_mul]; exact abs_nonneg _) (by norm_num)
      have h7 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 100 := by norm_num
      linarith only [c1, c2, a1, a2, hs3, (abs_le.1 ei).1, (abs_le.1 a1).1, h7]
    obtain ⟨fy, ry⟩ := haEnd_spec hC hC0 hC1 fK vK (hk20.trans (by norm_num)) fi bi h5
    refine ⟨fy, ?_⟩
    have := half_atanh (k := (k : ℤ)) (z := z) (s0 := x1 / x2) hU0 hU1 hκ0 hκ1
      (by positivity : 0 ≤ 302 / 100 * hU) (by linarith only [hU1]) hkZ z1 z2 hs0 hF hCe hs
      (fun _ => ei) (by rw [Int.cast_natCast]; exact ry)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hF0)
    linarith only [hε0, hU0]

end Mathri.Asinh
