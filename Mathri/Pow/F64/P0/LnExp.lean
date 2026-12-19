/-
**`2^(th + tl)` for the fast path of `pow_p0`** (`Mathri.Pow.F64.Ln.pfE`), on the 512-word table of
`exp2_p0` (`Mathri.Exp2.p0T_spec`) with `tl` folded into the polynomial:

    q = r·(E1 + E2·r + … + E5·r⁴) + tl·(E1 + 2·E2·r) + tr ≈ 2^(r + tl) - 1 + tr,

* `pfApprox`: within `12·2^-60` for `|r| ≤ 2^-9`, `|tl| ≤ 2^-36`;
* `pfQ_round`: the rounded `q` within `2^-60` of that;
* `pfE_spec`: for `|th| < 1012` and `th + tl` within `1128·2^-65` of `X`, `pfE` within an ulp of
  `2^X`.
-/
module

public import Mathri.Pow.F64.P0.LnFn
public import Mathri.Exp2.F64.P0.Kernel
import Mathri.Exp2.F64.P1.Red
import Mathri.Exp2.F64.Table
import Mathri.Pow.F64.Kernel
import Mathri.Real.Exp2
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Pow.F64.P0.LnLo
import Mathri.F64.Bits
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Pow.F64.Ln

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E64Words P0FastInst p0T_spec p1_red tabW e64D e64D_spec wSH44)

set_option exponentiation.threshold 2000

/-! ## The coefficients -/

def qE1 : ℚ := 6243314768165359 / 9007199254740992
def qE2 : ℚ := 8655072057804175 / 36028797018963968
def qE3 : ℚ := 124984141550211 / 2251799813685248
def qE4 : ℚ := 5544473941134967 / 576460752303423488
def qE5 : ℚ := 6149018367977265 / 4611686018427387904

theorem cE1 : Fin64 (d64 wE1) ∧ val (d64 wE1) = qE1 := of_decodes (by decide +kernel)
theorem cE2 : Fin64 (d64 wE2) ∧ val (d64 wE2) = qE2 := of_decodes (by decide +kernel)
theorem cE3 : Fin64 (d64 wE3) ∧ val (d64 wE3) = qE3 := of_decodes (by decide +kernel)
theorem cE4 : Fin64 (d64 wE4) ∧ val (d64 wE4) = qE4 := of_decodes (by decide +kernel)
theorem cE5 : Fin64 (d64 wE5) ∧ val (d64 wE5) = qE5 := of_decodes (by decide +kernel)
theorem cE2X2 : Fin64 (d64 wE2X2) ∧ val (d64 wE2X2) = ((2 * qE2 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

/-- The coefficients against Taylor's over `|z| ≤ 1/511`, with the remainder of degree 6. -/
private theorem pfTaylorOK :
    ((1 / 511 : ℚ) * e64D qE1 1 1 + (1 / 511 : ℚ) ^ 2 * e64D qE2 2 2 +
      (1 / 511 : ℚ) ^ 3 * e64D qE3 3 6 + (1 / 511 : ℚ) ^ 4 * e64D qE4 4 24 +
      (1 / 511 : ℚ) ^ 5 * e64D qE5 5 120 + (Mathri.Real.ln2Hi / 511 : ℚ) ^ 6 * (7 / 4320 : ℚ)) ≤
      (1 / 2 ^ 62 : ℚ) := by
  decide +kernel

private theorem pfTerm {z : ℝ} (hz : |z| ≤ 1 / 511) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |z ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 511) ^ i * (e64D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hz i) (e64D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

/-- `E1·z + … + E5·z⁵` against `2^z - 1` for `|z| ≤ 1/511`. -/
private theorem pfTaylor {z : ℝ} (hz : |z| ≤ 1 / 511) :
    |(qE1 : ℝ) * z + qE2 * z ^ 2 + qE3 * z ^ 3 + qE4 * z ^ 4 + qE5 * z ^ 5 - ((2 : ℝ) ^ z - 1)| ≤
      1 / 2 ^ 62 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL := (⟨h1, h2⟩ : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi)
  have h' := (Rat.cast_le (K := ℝ)).2 pfTaylorOK
  push_cast at h'
  set t := z * L with ht
  have hta : |t| ≤ (Mathri.Real.ln2Hi : ℝ) / 511 := by
    rw [ht, abs_mul, abs_of_pos hL0]
    calc |z| * L ≤ 1 / 511 * (Mathri.Real.ln2Hi : ℝ) := mul_le_mul hz h2 hL0.le (by norm_num)
      _ = (Mathri.Real.ln2Hi : ℝ) / 511 := by ring
  have htb : (Mathri.Real.ln2Hi : ℝ) / 511 ≤ 1 := by unfold Mathri.Real.ln2Hi; norm_num
  have hT := Mathri.Real.exp_taylor5 (t := t) (hta.trans htb)
  have hT6 : |t| ^ 6 * (7 / 4320) ≤ ((Mathri.Real.ln2Hi : ℝ) / 511) ^ 6 * (7 / 4320) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hta 6; linarith only [this]
  have t1 := pfTerm hz qE1 1 1 (by norm_num) hL
  have t2 := pfTerm hz qE2 2 2 (by norm_num) hL
  have t3 := pfTerm hz qE3 3 6 (by norm_num) hL
  have t4 := pfTerm hz qE4 4 24 (by norm_num) hL
  have t5 := pfTerm hz qE5 5 120 (by norm_num) hL
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at t1 t2 t3 t4 t5
  rw [Mathri.Real.two_rpow_eq]
  have e : (qE1 : ℝ) * z + qE2 * z ^ 2 + qE3 * z ^ 3 + qE4 * z ^ 4 + qE5 * z ^ 5 -
      (Real.exp (z * L) - 1) =
      z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2) + z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6) +
        z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24) + z ^ 5 * ((qE5 : ℝ) - L ^ 5 / 120) -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by
    rw [ht]; ring
  rw [e]
  have a1 := abs_sub (z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6) + z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24) +
    z ^ 5 * ((qE5 : ℝ) - L ^ 5 / 120))
    (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
  have a2 := abs_add_le (z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6) + z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24))
    (z ^ 5 * ((qE5 : ℝ) - L ^ 5 / 120))
  have a3 := abs_add_le (z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6)) (z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24))
  have a4 := abs_add_le (z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2))
    (z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6))
  have a5 := abs_add_le (z * ((qE1 : ℝ) - L)) (z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2))
  linarith only [a1, a2, a3, a4, a5, t1, t2, t3, t4, t5, hT, hT6, h']

private theorem pw1 {a : ℝ} (ha : |a| ≤ 1 / 511) (i : ℕ) : |a ^ i| ≤ (1 / 511) ^ i := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg a) ha i

private theorem pw2 {a b : ℝ} (ha : |a| ≤ 1 / 511) (hb : |b| ≤ 1 / 511) (i j : ℕ) :
    |a ^ i * b ^ j| ≤ (1 / 511) ^ i * (1 / 511) ^ j := pm (pw1 ha i) (pw1 hb j)

/-- **The approximation** with `tl` folded in. -/
theorem pfApprox {r tl : ℝ} (hr : |r| ≤ 1 / 512) (htl : |tl| ≤ 1 / 2 ^ 36) :
    |r * ((qE1 : ℝ) + qE2 * r + qE3 * r ^ 2 + qE4 * r ^ 3 + qE5 * r ^ 4) +
        tl * ((qE1 : ℝ) + 2 * qE2 * r) - ((2 : ℝ) ^ (r + tl) - 1)| ≤ 12 / 2 ^ 60 := by
  have hz : |r + tl| ≤ 1 / 511 := (abs_add_le _ _).trans (by linarith only [hr, htl])
  have hT := pfTaylor hz
  have hz' := hr.trans (by norm_num : (1 : ℝ) / 512 ≤ 1 / 511)
  have hz2 : |(r + tl) ^ 2 + (r + tl) ^ 1 * r ^ 1 + r ^ 2| ≤ 3 / 511 ^ 2 := by
    have a := pw1 hz 2; have b := pw2 hz hz' 1 1; have c := pw1 hz' 2
    have := abs_add_le ((r + tl) ^ 2 + (r + tl) ^ 1 * r ^ 1) (r ^ 2)
    have := abs_add_le ((r + tl) ^ 2) ((r + tl) ^ 1 * r ^ 1)
    linarith only [a, b, c, ‹|(r + tl) ^ 2 + (r + tl) ^ 1 * r ^ 1 + r ^ 2| ≤ _›, ‹|(r + tl) ^ 2 + (r + tl) ^ 1 * r ^ 1| ≤ _›]
  have hz3 : |(r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1 + (r + tl) ^ 1 * r ^ 2 + r ^ 3| ≤ 4 / 511 ^ 3 := by
    have a := pw1 hz 3; have b := pw2 hz hz' 2 1; have c := pw2 hz hz' 1 2; have d := pw1 hz' 3
    have := abs_add_le ((r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1 + (r + tl) ^ 1 * r ^ 2) (r ^ 3)
    have := abs_add_le ((r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1) ((r + tl) ^ 1 * r ^ 2)
    have := abs_add_le ((r + tl) ^ 3) ((r + tl) ^ 2 * r ^ 1)
    linarith only [a, b, c, d, ‹|(r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1 + (r + tl) ^ 1 * r ^ 2 + r ^ 3| ≤ _›,
      ‹|(r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1 + (r + tl) ^ 1 * r ^ 2| ≤ _›, ‹|(r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1| ≤ _›]
  have hz4 : |(r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1 + (r + tl) ^ 2 * r ^ 2 + (r + tl) ^ 1 * r ^ 3 +
      r ^ 4| ≤ 5 / 511 ^ 4 := by
    have a := pw1 hz 4; have b := pw2 hz hz' 3 1; have c := pw2 hz hz' 2 2
    have d := pw2 hz hz' 1 3; have f := pw1 hz' 4
    have := abs_add_le ((r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1 + (r + tl) ^ 2 * r ^ 2 +
      (r + tl) ^ 1 * r ^ 3) (r ^ 4)
    have := abs_add_le ((r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1 + (r + tl) ^ 2 * r ^ 2)
      ((r + tl) ^ 1 * r ^ 3)
    have := abs_add_le ((r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1) ((r + tl) ^ 2 * r ^ 2)
    have := abs_add_le ((r + tl) ^ 4) ((r + tl) ^ 3 * r ^ 1)
    linarith only [a, b, c, d, f, ‹|(r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1 + (r + tl) ^ 2 * r ^ 2 +
      (r + tl) ^ 1 * r ^ 3 + r ^ 4| ≤ _›, ‹|(r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1 + (r + tl) ^ 2 * r ^ 2 +
      (r + tl) ^ 1 * r ^ 3| ≤ _›, ‹|(r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1 + (r + tl) ^ 2 * r ^ 2| ≤ _›,
      ‹|(r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1| ≤ _›]
  have m2 := pm htl htl
  have m3 := pm htl hz2
  have m4 := pm htl hz3
  have m5 := pm htl hz4
  have e : r * ((qE1 : ℝ) + qE2 * r + qE3 * r ^ 2 + qE4 * r ^ 3 + qE5 * r ^ 4) +
      tl * ((qE1 : ℝ) + 2 * qE2 * r) - ((2 : ℝ) ^ (r + tl) - 1) =
      ((qE1 : ℝ) * (r + tl) + qE2 * (r + tl) ^ 2 + qE3 * (r + tl) ^ 3 + qE4 * (r + tl) ^ 4 +
        qE5 * (r + tl) ^ 5 - ((2 : ℝ) ^ (r + tl) - 1)) -
      (qE2 * (tl * tl) + qE3 * (tl * ((r + tl) ^ 2 + (r + tl) ^ 1 * r ^ 1 + r ^ 2)) +
        qE4 * (tl * ((r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1 + (r + tl) ^ 1 * r ^ 2 + r ^ 3)) +
        qE5 * (tl * ((r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1 + (r + tl) ^ 2 * r ^ 2 + (r + tl) ^ 1 * r ^ 3 +
          r ^ 4))) := by ring
  rw [e]
  have q2 : |(qE2 : ℝ)| ≤ 1 / 4 := by unfold qE2; rw [abs_le]; constructor <;> norm_num
  have q3 : |(qE3 : ℝ)| ≤ 56 / 1000 := by unfold qE3; rw [abs_le]; constructor <;> norm_num
  have q4 : |(qE4 : ℝ)| ≤ 1 / 100 := by unfold qE4; rw [abs_le]; constructor <;> norm_num
  have q5 : |(qE5 : ℝ)| ≤ 1 / 700 := by unfold qE5; rw [abs_le]; constructor <;> norm_num
  have n2 := pm q2 m2
  have n3 := pm q3 m3
  have n4 := pm q4 m4
  have n5 := pm q5 m5
  have s1 := abs_sub ((qE1 : ℝ) * (r + tl) + qE2 * (r + tl) ^ 2 + qE3 * (r + tl) ^ 3 +
    qE4 * (r + tl) ^ 4 + qE5 * (r + tl) ^ 5 - ((2 : ℝ) ^ (r + tl) - 1))
    (qE2 * (tl * tl) + qE3 * (tl * ((r + tl) ^ 2 + (r + tl) ^ 1 * r ^ 1 + r ^ 2)) +
        qE4 * (tl * ((r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1 + (r + tl) ^ 1 * r ^ 2 + r ^ 3)) +
        qE5 * (tl * ((r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1 + (r + tl) ^ 2 * r ^ 2 + (r + tl) ^ 1 * r ^ 3 +
          r ^ 4)))
  have s2 := abs_add_le (qE2 * (tl * tl) + qE3 * (tl * ((r + tl) ^ 2 + (r + tl) ^ 1 * r ^ 1 + r ^ 2)) +
        qE4 * (tl * ((r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1 + (r + tl) ^ 1 * r ^ 2 + r ^ 3)))
    ((qE5 : ℝ) * (tl * ((r + tl) ^ 4 + (r + tl) ^ 3 * r ^ 1 + (r + tl) ^ 2 * r ^ 2 +
      (r + tl) ^ 1 * r ^ 3 + r ^ 4)))
  have s3 := abs_add_le (qE2 * (tl * tl) + qE3 * (tl * ((r + tl) ^ 2 + (r + tl) ^ 1 * r ^ 1 + r ^ 2)))
    ((qE4 : ℝ) * (tl * ((r + tl) ^ 3 + (r + tl) ^ 2 * r ^ 1 + (r + tl) ^ 1 * r ^ 2 + r ^ 3)))
  have s4 := abs_add_le ((qE2 : ℝ) * (tl * tl))
    ((qE3 : ℝ) * (tl * ((r + tl) ^ 2 + (r + tl) ^ 1 * r ^ 1 + r ^ 2)))
  have k : (1 / 4 * (1 / 2 ^ 36 * (1 / 2 ^ 36)) + 56 / 1000 * (1 / 2 ^ 36 * (3 / 511 ^ 2)) +
      1 / 100 * (1 / 2 ^ 36 * (4 / 511 ^ 3)) + 1 / 700 * (1 / 2 ^ 36 * (5 / 511 ^ 4)) : ℝ) +
      1 / 2 ^ 62 ≤ 12 / 2 ^ 60 := by norm_num
  linarith only [s1, s2, s3, s4, hT, n2, n3, n4, n5, k]

/-! ## The rounded polynomial -/

private theorem eb {x z : ℝ} {B : ℝ} (h : |x - z| ≤ u * |z| + η) (hz : |z| ≤ B) :
    |x - z| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have := weaken_η h
  have h2 := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  linarith only [this, h2]

set_option maxHeartbeats 1000000 in
/-- **The rounded `q`** against `r·(E1 + … + E5·r⁴) + tl·(E1 + 2·E2·r) + tr`. -/
theorem pfQ_round {r tl tr : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 512) (ftl : Fin64 tl)
    (htl : |val tl| ≤ 1 / 2 ^ 36) (ftr : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    Fin64 (ExecFloat.Binary.fma r (pfQ0 r)
        (ExecFloat.Binary.fma tl (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) tr)) ∧
      |val (ExecFloat.Binary.fma r (pfQ0 r)
          (ExecFloat.Binary.fma tl (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) tr)) -
        (val r * ((qE1 : ℝ) + qE2 * val r + qE3 * val r ^ 2 + qE4 * val r ^ 3 + qE5 * val r ^ 4) +
          val tl * ((qE1 : ℝ) + 2 * qE2 * val r) + val tr)| ≤ 1 / 2 ^ 60 := by
  obtain ⟨f1, v1⟩ := cE1
  obtain ⟨f2, v2⟩ := cE2
  obtain ⟨f3, v3⟩ := cE3
  obtain ⟨f4, v4⟩ := cE4
  obtain ⟨f5, v5⟩ := cE5
  obtain ⟨f22, v22⟩ := cE2X2
  push_cast at v22
  have q1 : |val (d64 wE1)| ≤ 6932 / 10000 := by
    rw [v1]; unfold qE1; rw [abs_le]; constructor <;> norm_num
  have q2 : |val (d64 wE2)| ≤ 1 / 4 := by rw [v2]; unfold qE2; rw [abs_le]; constructor <;> norm_num
  have q3 : |val (d64 wE3)| ≤ 556 / 10000 := by
    rw [v3]; unfold qE3; rw [abs_le]; constructor <;> norm_num
  have q4 : |val (d64 wE4)| ≤ 1 / 100 := by
    rw [v4]; unfold qE4; rw [abs_le]; constructor <;> norm_num
  have q5 : |val (d64 wE5)| ≤ 1 / 700 := by
    rw [v5]; unfold qE5; rw [abs_le]; constructor <;> norm_num
  have q22 : |val (d64 wE2X2)| ≤ 1 / 2 := by
    rw [v22]; unfold qE2; rw [abs_le]; constructor <;> norm_num
  rw [show pfQ0 r = ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) (d64 wE5)
    (ExecFloat.Binary.fma r (d64 wE4) (d64 wE3))) (ExecFloat.Binary.fma r (d64 wE2) (d64 wE1))
    from rfl]
  set R := val r with hR
  -- `r2`, `a`, `b`, `c`, `Q0`
  obtain ⟨g2, e2, -⟩ := rn_mul fr fr hr hr (by norm_num)
  set r2 := r * r with hr2
  have m2 : |R * R| ≤ 1 / 512 * (1 / 512) := pm hr hr
  have e2' := eb e2 m2
  have b2 : |val r2| ≤ 1 / 262000 := by have := abs_le_of_sub e2'; linarith only [this, m2]
  obtain ⟨ga, ea, -⟩ := rn_fma fr f4 f3 hr q4 q3 (by norm_num)
  set a := ExecFloat.Binary.fma r (d64 wE4) (d64 wE3) with had
  have ma : |R * val (d64 wE4) + val (d64 wE3)| ≤ 1 / 512 * (1 / 100) + 556 / 10000 :=
    (abs_add_le _ _).trans (add_le_add (pm hr q4) q3)
  have ea' := eb ea ma
  have ba : |val a| ≤ 557 / 10000 := by have := abs_le_of_sub ea'; linarith only [this, ma]
  obtain ⟨gb, eb1, -⟩ := rn_fma g2 f5 ga b2 q5 ba (by norm_num)
  set b := ExecFloat.Binary.fma r2 (d64 wE5) a with hbd
  have mb : |val r2 * val (d64 wE5) + val a| ≤ 1 / 262000 * (1 / 700) + 557 / 10000 :=
    (abs_add_le _ _).trans (add_le_add (pm b2 q5) ba)
  have eb2 := eb eb1 mb
  have bb : |val b| ≤ 558 / 10000 := by have := abs_le_of_sub eb2; linarith only [this, mb]
  obtain ⟨gc, ec, -⟩ := rn_fma fr f2 f1 hr q2 q1 (by norm_num)
  set c := ExecFloat.Binary.fma r (d64 wE2) (d64 wE1) with hcd
  have mc : |R * val (d64 wE2) + val (d64 wE1)| ≤ 1 / 512 * (1 / 4) + 6932 / 10000 :=
    (abs_add_le _ _).trans (add_le_add (pm hr q2) q1)
  have ec' := eb ec mc
  have bc : |val c| ≤ 6938 / 10000 := by have := abs_le_of_sub ec'; linarith only [this, mc]
  obtain ⟨gQ, eQ, -⟩ := rn_fma g2 gb gc b2 bb bc (by norm_num)
  set Q0 := ExecFloat.Binary.fma r2 b c with hQd
  have mQ : |val r2 * val b + val c| ≤ 1 / 262000 * (558 / 10000) + 6938 / 10000 :=
    (abs_add_le _ _).trans (add_le_add (pm b2 bb) bc)
  have eQ' := eb eQ mQ
  have bQ : |val Q0| ≤ 694 / 1000 := by have := abs_le_of_sub eQ'; linarith only [this, mQ]
  -- `Q0` against the polynomial
  have hQP : |val Q0 - ((qE1 : ℝ) + qE2 * R + qE3 * R ^ 2 + qE4 * R ^ 3 + qE5 * R ^ 4)| ≤
      15 / 10 / 2 ^ 53 := by
    rw [v1, v2, v3, v4, v5] at *
    have e : val Q0 - ((qE1 : ℝ) + qE2 * R + qE3 * R ^ 2 + qE4 * R ^ 3 + qE5 * R ^ 4) =
        (val Q0 - (val r2 * val b + val c)) + (val r2 - R * R) * val b +
        (R * R) * (val b - (val r2 * qE5 + val a)) + (R * R) * ((val r2 - R * R) * qE5) +
        (R * R) * (val a - (R * qE4 + qE3)) + (val c - (R * qE2 + qE1)) := by ring
    rw [e]
    have n1 := pm e2' bb
    have n2 := pm m2 eb2
    have n3 := pm m2 (pm e2' q5)
    have n4 := pm m2 ea'
    have s := abs_add6 (val Q0 - (val r2 * val b + val c)) ((val r2 - R * R) * val b)
      ((R * R) * (val b - (val r2 * qE5 + val a))) ((R * R) * ((val r2 - R * R) * qE5))
      ((R * R) * (val a - (R * qE4 + qE3))) (val c - (R * qE2 + qE1))
    linarith only [s, eQ', n1, n2, n3, n4, ec']
  -- `d`, `e`, `q`
  obtain ⟨gd, ed, -⟩ := rn_fma fr f22 f1 hr q22 q1 (by norm_num)
  set d := ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1) with hdd
  have md : |R * val (d64 wE2X2) + val (d64 wE1)| ≤ 1 / 512 * (1 / 2) + 6932 / 10000 :=
    (abs_add_le _ _).trans (add_le_add (pm hr q22) q1)
  have ed' := eb ed md
  have bd : |val d| ≤ 6943 / 10000 := by have := abs_le_of_sub ed'; linarith only [this, md]
  obtain ⟨ge, ee, -⟩ := rn_fma ftl gd ftr htl bd htr (by norm_num)
  set e := ExecFloat.Binary.fma tl d tr with hed
  have me : |val tl * val d + val tr| ≤ 1 / 2 ^ 36 * (6943 / 10000) + 1 / 2 ^ 53 :=
    (abs_add_le _ _).trans (add_le_add (pm htl bd) htr)
  have ee' := eb ee me
  have be : |val e| ≤ 1 / 2 ^ 36 := by have := abs_le_of_sub ee'; linarith only [this, me]
  obtain ⟨gq, eq, -⟩ := rn_fma fr gQ ge hr bQ be (by norm_num)
  have mq : |R * val Q0 + val e| ≤ 1 / 512 * (694 / 1000) + 1 / 2 ^ 36 :=
    (abs_add_le _ _).trans (add_le_add (pm hr bQ) be)
  have eq' := eb eq mq
  refine ⟨gq, ?_⟩
  rw [v1, v22] at ed'
  have n1 := pm hr hQP
  have n2 := pm htl ed'
  have e' : val (ExecFloat.Binary.fma r Q0 e) -
      (R * ((qE1 : ℝ) + qE2 * R + qE3 * R ^ 2 + qE4 * R ^ 3 + qE5 * R ^ 4) +
        val tl * ((qE1 : ℝ) + 2 * qE2 * R) + val tr) =
      (val (ExecFloat.Binary.fma r Q0 e) - (R * val Q0 + val e)) +
      R * (val Q0 - ((qE1 : ℝ) + qE2 * R + qE3 * R ^ 2 + qE4 * R ^ 3 + qE5 * R ^ 4)) +
      (val e - (val tl * val d + val tr)) + val tl * (val d - (R * (2 * qE2) + qE1)) := by ring
  rw [e']
  have s1 := abs_add_le ((val (ExecFloat.Binary.fma r Q0 e) - (R * val Q0 + val e)) +
      R * (val Q0 - ((qE1 : ℝ) + qE2 * R + qE3 * R ^ 2 + qE4 * R ^ 3 + qE5 * R ^ 4)) +
      (val e - (val tl * val d + val tr))) (val tl * (val d - (R * (2 * qE2) + qE1)))
  have s2 := abs_add_le ((val (ExecFloat.Binary.fma r Q0 e) - (R * val Q0 + val e)) +
      R * (val Q0 - ((qE1 : ℝ) + qE2 * R + qE3 * R ^ 2 + qE4 * R ^ 3 + qE5 * R ^ 4)))
      (val e - (val tl * val d + val tr))
  have s3 := abs_add_le (val (ExecFloat.Binary.fma r Q0 e) - (R * val Q0 + val e))
      (R * (val Q0 - ((qE1 : ℝ) + qE2 * R + qE3 * R ^ 2 + qE4 * R ^ 3 + qE5 * R ^ 4)))
  linarith only [s1, s2, s3, eq', n1, n2, ee']

/-! ## The result -/

/-- `2^k·h·(1 + q)` against `2^(k + j/256 + s)`, for `q` within `13·2^-60` of `2^s - 1 + tr`. -/
private theorem pfV_err {k : ℤ} {j : ℕ} {h tr q s : ℝ} (h1 : 1 ≤ h)
    (htr : |tr| ≤ 1 / 2 ^ 53)
    (hT : |h * (1 + tr) - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤ h * (1 + tr) / 2 ^ 64)
    (hs : |s| ≤ 1 / 511) (hq : |q - (((2 : ℝ) ^ s - 1) + tr)| ≤ 13 / 2 ^ 60) :
    |q| ≤ 1 / 499 ∧
    |(2 : ℝ) ^ k * h * (1 + q) - (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + s)| ≤
      15 / 2 ^ 60 * (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + s) := by
  set g : ℝ := 2 ^ k
  have hg : 0 < g := two_zpow_pos k
  set E := (2 : ℝ) ^ s - 1
  have hE : |E| ≤ 1 / 500 := by
    have hl1 : Real.log 2 < 7 / 10 := by
      have := Mathri.Real.ln2_mem.2
      have h' : (Mathri.Real.ln2Hi : ℝ) < 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
      linarith only [this, h']
    rw [show E = Real.exp (s * Real.log 2) - 1 from Mathri.Real.two_rpow_eq _ ▸ rfl]
    have ha : |s * Real.log 2| ≤ 7 / 5110 := by
      rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))]
      exact (mul_le_mul hs hl1.le (Real.log_pos (by norm_num)).le (by norm_num)).trans
        (by norm_num)
    have h1' := Real.abs_exp_sub_one_sub_id_le (x := s * Real.log 2) (ha.trans (by norm_num))
    have h2' : (s * Real.log 2) ^ 2 ≤ (7 / 5110) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have he : Real.exp (s * Real.log 2) - 1 =
        (Real.exp (s * Real.log 2) - 1 - s * Real.log 2) + s * Real.log 2 := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith only [h1', h2', ha])
  have hqa : |q| ≤ 1 / 499 := by
    have := abs_le_of_sub hq
    have hEt : |E + tr| ≤ 1 / 500 + 1 / 2 ^ 53 := (abs_add_le _ _).trans (add_le_add hE htr)
    linarith only [this, hEt]
  set A := (2 : ℝ) ^ ((j : ℝ) / 256)
  have hX : (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + s) = g * A * (1 + E) := by
    rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]; ring
  have hA0 : 0 < A := Mathri.Real.two_rpow_pos _
  have hhtr_lo : h * (1 - 1 / 2 ^ 53) ≤ h * (1 + tr) :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 htr).1]) (by linarith only [h1])
  have hhtr_hi : h * (1 + tr) ≤ h * (1 + 1 / 2 ^ 53) :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 htr).2]) (by linarith only [h1])
  have hT_lo : h * (1 + tr) * (1 - 1 / 2 ^ 64) ≤ A := by
    have := (abs_le.1 hT).2; linarith only [this]
  have hh_le_A : h ≤ A * (1 + 1 / 2 ^ 51) := by
    have h1' : h * (1 - 1 / 2 ^ 52) ≤ h * (1 + tr) * (1 - 1 / 2 ^ 64) := by
      have : h * (1 - 1 / 2 ^ 53) * (1 - 1 / 2 ^ 64) ≤ h * (1 + tr) * (1 - 1 / 2 ^ 64) :=
        mul_le_mul_of_nonneg_right hhtr_lo (by norm_num)
      linarith only [this, h1]
    have h2' : h * (1 - 1 / 2 ^ 52) ≤ A := h1'.trans hT_lo
    nlinarith only [h2', h1, hA0]
  have hT_A : |h * (1 + tr) - A| ≤ 2 / 2 ^ 64 * A := by
    have : h * (1 + tr) ≤ 2 * A := by nlinarith only [hhtr_hi, hh_le_A, hA0]
    exact hT.trans (by linarith only [this])
  have hE1 : |1 + E| ≤ 1 + 1 / 500 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hE])
  have h1E_lo : 499 / 500 ≤ 1 + E := by linarith only [(abs_le.1 hE).1]
  have hh0 : |h| ≤ A * (1 + 1 / 2 ^ 51) := by rw [abs_of_pos (by linarith only [h1])]; exact hh_le_A
  have m1 : |(h * (1 + tr) - A) * (1 + E)| ≤ 2 / 2 ^ 64 * A * (1 + 1 / 500) := pm hT_A hE1
  have m2 : |h * (q - (E + tr))| ≤ A * (1 + 1 / 2 ^ 51) * (13 / 2 ^ 60) := pm hh0 hq
  have m3 : |h * (tr * E)| ≤ A * (1 + 1 / 2 ^ 51) * (1 / 2 ^ 53 * (1 / 500)) := pm hh0 (pm htr hE)
  have e : g * h * (1 + q) - g * A * (1 + E) =
      g * ((h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr)) - h * (tr * E)) := by ring
  refine ⟨hqa, ?_⟩
  rw [hX, e, abs_mul, abs_of_pos hg]
  have a1 := abs_sub ((h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr))) (h * (tr * E))
  have a2 := abs_add_le ((h * (1 + tr) - A) * (1 + E)) (h * (q - (E + tr)))
  have hsum : |(h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr)) - h * (tr * E)| ≤
      14 / 2 ^ 60 * A := by
    have := mul_le_mul_of_nonneg_left (by norm_num :
      (2 / 2 ^ 64 * (1 + 1 / 500) + (1 + 1 / 2 ^ 51) * (13 / 2 ^ 60) +
        (1 + 1 / 2 ^ 51) * (1 / 2 ^ 53 * (1 / 500)) : ℝ) ≤ 14 / 2 ^ 60) hA0.le
    linarith only [a1, a2, m1, m2, m3, this]
  have hm := mul_le_mul_of_nonneg_left hsum hg.le
  have h14 : 14 / 2 ^ 60 * (g * A) ≤ 15 / 2 ^ 60 * (g * A * (1 + E)) := by
    have hsA : 0 < g * A := mul_pos hg hA0
    have : 14 / 2 ^ 60 ≤ 15 / 2 ^ 60 * (1 + E) := by linarith only [h1E_lo]
    have := mul_le_mul_of_nonneg_right this hsA.le
    linarith only [this]
  linarith only [hm, h14]

set_option maxHeartbeats 1000000 in
/-- **`2^X` from `th + tl`**: within an ulp of `2^X` for `|th| < 1012`, `|tl| ≤ 2^-36` and `th + tl`
within `1128·2^-65` of `X`. -/
theorem pfE_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P0FastInst W T c1 c2 c3 c4) {th tl : Binary64} (fth : Fin64 th) (hth : |val th| < 1012)
    (ftl : Fin64 tl) (htl : |val tl| ≤ 1 / 2 ^ 36) {X : ℝ}
    (hX : |val th + val tl - X| ≤ 1128 / 2 ^ 65) :
    Fin64 (pfE T th tl) ∧ 0 < val (pfE T th tl) ∧
      |val (pfE T th tl) - (2 : ℝ) ^ X| ≤ ulp ((2 : ℝ) ^ X) := by
  obtain ⟨n, hn1, hn2, hrf, hrv, hnX, hmod⟩ := p1_red fth hth
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    p0T_spec hI.tab _ (toNatBits_lt64 (th + d64 wSH44)) n hn1 hn2 hmod
  set r := th - (th + d64 wSH44 - d64 wSH44)
  have hr : |val r| ≤ 1 / 512 := by rw [hrv]; exact hnX
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + d64 wSH44))
  obtain ⟨fq, hq⟩ := pfQ_round hrf hr ftl htl ftr (by rw [vtr]; exact htr)
  have hA := pfApprox hr htl
  set q := ExecFloat.Binary.fma r (pfQ0 r)
    (ExecFloat.Binary.fma tl (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) (Mathri.Exp2.p0TrF T sb))
  have hq' : |val q - (((2 : ℝ) ^ (val r + val tl) - 1) + val (tabW T (2 * j + 1)))| ≤
      13 / 2 ^ 60 := by
    rw [← vtr]
    have e : val q - (((2 : ℝ) ^ (val r + val tl) - 1) + val (Mathri.Exp2.p0TrF T sb)) =
        (val q - (val r * ((qE1 : ℝ) + qE2 * val r + qE3 * val r ^ 2 + qE4 * val r ^ 3 +
          qE5 * val r ^ 4) + val tl * ((qE1 : ℝ) + 2 * qE2 * val r) +
          val (Mathri.Exp2.p0TrF T sb))) +
        (val r * ((qE1 : ℝ) + qE2 * val r + qE3 * val r ^ 2 + qE4 * val r ^ 3 + qE5 * val r ^ 4) +
          val tl * ((qE1 : ℝ) + 2 * qE2 * val r) - ((2 : ℝ) ^ (val r + val tl) - 1)) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith only [hq, hA])
  have hs : |val r + val tl| ≤ 1 / 511 := (abs_add_le _ _).trans (by linarith only [hr, htl])
  obtain ⟨hqa, hVe⟩ := pfV_err (k := k) (j := j) h1 htr hTj hs hq'
  have hxe : (k : ℝ) + (j : ℝ) / 256 + (val r + val tl) = val th + val tl := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    rw [hrv, this]; ring
  rw [hxe] at hVe
  set t := Mathri.Exp2.p0TF T sb
  have hVeq : val t * val q + val t = (2 : ℝ) ^ k * val (tabW T (2 * j)) * (1 + val q) := by
    rw [vt]; ring
  have hVa : |val t * val q + val t| ≤ 2 ^ (k + 1) := by
    rw [hVeq, abs_mul, abs_mul, abs_of_pos (two_zpow_pos k),
      abs_of_pos (by linarith only [h1]), abs_of_pos (by linarith only [(abs_le.1 hqa).1]),
      zpow_add₀ (by norm_num), zpow_one]
    have hmul : val (tabW T (2 * j)) * (1 + val q) ≤ 2 := by
      have := mul_le_mul h2 (show 1 + val q ≤ 1 + 1 / 499 by linarith only [(abs_le.1 hqa).2])
        (by linarith only [(abs_le.1 hqa).1]) (by norm_num)
      linarith only [this]
    have := mul_le_mul_of_nonneg_left hmul (two_zpow_pos k).le
    linarith only [this]
  have hk1023 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have fy : Fin64 (ExecFloat.Binary.fma t q t) := fma_fin ft fq ft (hVa.trans hk1023)
  have hpe : pfE T th tl = ExecFloat.Binary.fma t q t := rfl
  rw [hpe]
  have hpos : 0 < val (ExecFloat.Binary.fma t q t) := by
    rw [fma_val fy]
    have hw : (2 : ℝ) ^ (k - 1) * (1 - 1 / 2 ^ 54) < val t * val q + val t := by
      rw [hVeq, zpow_sub₀ (by norm_num), zpow_one]
      have hk := two_zpow_pos k
      have h3 : (1 : ℝ) - 1 / 499 ≤ val (tabW T (2 * j)) * (1 + val q) := by
        have := mul_le_mul h1 (show 1 - 1 / 499 ≤ 1 + val q by linarith only [(abs_le.1 hqa).1])
          (by norm_num) (by linarith only [h1])
        linarith only [this]
      have := mul_le_mul_of_nonneg_left h3 hk.le
      have e : (2 : ℝ) ^ k * val (tabW T (2 * j)) * (1 + val q) =
        2 ^ k * (val (tabW T (2 * j)) * (1 + val q)) := by ring
      rw [e]; nlinarith only [this, hk]
    have := roundAt_ge_pow' (by omega) hw
    exact lt_of_lt_of_le (two_zpow_pos _) this
  refine ⟨fy, hpos, ?_⟩
  rw [fma_val fy]
  apply faithful
  -- `2^(th + tl)` against `2^X`
  set δ := val th + val tl - X with hδ
  have hδs : |δ| ≤ 1 / 2 ^ 40 := hX.trans (by norm_num)
  have h2δ := two_rpow_small hδs
  have hκ := Mathri.Real.log2_lt
  have hκ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδl : |δ * Real.log 2| ≤ 1128 / 2 ^ 65 * (6932 / 10000) := by
    rw [abs_mul, abs_of_pos hκ0]; exact mul_le_mul hX hκ.le hκ0.le (by norm_num)
  have hδ2 : (δ * Real.log 2) ^ 2 ≤ (1128 / 2 ^ 65 * (6932 / 10000)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδl 2
  have h2d : |(2 : ℝ) ^ δ - 1| ≤ 25 / 2 ^ 60 := by
    have := abs_add_le ((2 : ℝ) ^ δ - (1 + δ * Real.log 2)) (δ * Real.log 2)
    rw [show (2 : ℝ) ^ δ - (1 + δ * Real.log 2) + δ * Real.log 2 = (2 : ℝ) ^ δ - 1 by ring] at this
    have k : (1128 / 2 ^ 65 * (6932 / 10000) : ℝ) ^ 2 + 1128 / 2 ^ 65 * (6932 / 10000) ≤
      25 / 2 ^ 60 := by norm_num
    linarith only [this, h2δ, hδl, hδ2, k]
  have hP := Mathri.Real.two_rpow_pos X
  have hsplit : (2 : ℝ) ^ (val th + val tl) = 2 ^ X * 2 ^ δ := by
    rw [← Mathri.Real.two_rpow_add]; congr 1; rw [hδ]; ring
  have hm : |(2 : ℝ) ^ X * 2 ^ δ - 2 ^ X| ≤ 2 ^ X * (25 / 2 ^ 60) := by
    rw [show (2 : ℝ) ^ X * 2 ^ δ - 2 ^ X = 2 ^ X * (2 ^ δ - 1) by ring, abs_mul, abs_of_pos hP]
    exact mul_le_mul_of_nonneg_left h2d hP.le
  have hu := ulp_ge ((2 : ℝ) ^ X)
  rw [abs_of_pos hP] at hu
  rw [← hVeq, hsplit] at hVe
  have hb : (15 / 2 ^ 60 : ℝ) * (2 ^ X * 2 ^ δ) ≤ 15 / 2 ^ 60 * (2 ^ X * (1 + 25 / 2 ^ 60)) := by
    have : (2 : ℝ) ^ δ ≤ 1 + 25 / 2 ^ 60 := by linarith only [(abs_le.1 h2d).2]
    have := mul_le_mul_of_nonneg_left this hP.le
    linarith only [this]
  have := abs_sub_le (val t * val q + val t) ((2 : ℝ) ^ X * 2 ^ δ) (2 ^ X)
  have hz : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [hz] at hu
  linarith only [this, hVe, hm, hb, hu, hP]

end Mathri.Pow.F64.Ln
