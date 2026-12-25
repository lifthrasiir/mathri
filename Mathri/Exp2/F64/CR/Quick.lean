/-
Proof of the first stage of the correctly rounded binary64 `exp2` (`Mathri.Exp2.quickFn`): it
returns `RN(2^x)` whenever its rounding test passes, with no axiom (`quickFn_spec`, given a
correctly rounded second stage).

* `quickQ_round`: `q` is within `3.16·2^-63` of `(2^r - 1) + tr`: `1.65` for the polynomial
  (`quickApprox`), half a unit for each of the roundings of `fma(r, C2, C1)`, `P` and `q`.
* `quickV_err`: `V = t + t·q` is within `3.86·2^-63·t` of `2^x`; the term `tr·(2^r - 1)` that
  `V` leaves out is `0.69` of it.
* `quickEnd_spec`: the rounding test, for any `t` and `q` (also `exp` and `exp10`).
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Exp2.F64.CR.QuickPoly
import Mathri.Exp2.F64.CR.QuickRed
import Mathri.Exp2.F64.CR.QuickTest
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the kernel checks of the data: the coefficients' values, bounds and polynomial, and the
table. -/
structure QuickInst (W : QuickWords) (T : List (BitVec 64)) (c1 c2 c3 c4 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4) = true
  bnd : |c1| ≤ 6931472 / 10000000 ∧ |c2| ≤ 1 / 4 ∧ |c3| ≤ 1 / 16 ∧ |c4| ≤ 1 / 64
  tab : quickTabOK (1 / 2 ^ 53) T = true
  poly : quickPolyOK Mathri.Real.ln2Lo Mathri.Real.ln2Hi (1 / 1024) (165 / 100 / 2 ^ 63) c1 c2 c3 c4 = true

/-! ## The polynomial with its roundings -/

private theorem quickQ_real {r c1 c2 c3 c4 tr r2 a b p q : ℝ} (hr : |r| ≤ 1 / 1024)
    (h3 : |c3| ≤ 1 / 16) (h4 : |c4| ≤ 1 / 64)
    (er2 : |r2 - r * r| ≤ 1 / 2 ^ 74 + 1 / 2 ^ 200)
    (ea : |a - (r * c4 + c3)| ≤ 1 / 2 ^ 57 + 1 / 2 ^ 200)
    (eb : |b - (r * c2 + c1)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200)
    (ep : |p - (r2 * a + b)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200)
    (eq : |q - (r * p + tr)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200) :
    |q - (r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) + tr)| ≤ 151 / 100 / 2 ^ 63 := by
  have hrr : |r * r| ≤ 1 / 1024 * (1 / 1024) := pm hr hr
  have hA : |r * c4 + c3| ≤ 1 / 1024 * (1 / 64) + 1 / 16 :=
    (abs_add_le _ _).trans (add_le_add (pm hr h4) h3)
  have ha : |a| ≤ 1 / 15 := by have := abs_le_of_sub ea; linarith only [this, hA]
  have m1 := pm er2 ha
  have m2 := pm hrr ea
  have eP : |p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)| ≤ 2 / 2 ^ 54 + 1 / 2 ^ 72 := by
    have e : p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) =
        (p - (r2 * a + b)) + (r2 - r * r) * a + (r * r) * (a - (r * c4 + c3)) +
          (b - (r * c2 + c1)) := by ring
    rw [e]
    have a1 := abs_add4 (p - (r2 * a + b)) ((r2 - r * r) * a) ((r * r) * (a - (r * c4 + c3)))
      (b - (r * c2 + c1))
    linarith only [a1, ep, m1, m2, eb]
  have m3 := pm hr eP
  have e : q - (r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) + tr) =
      (q - (r * p + tr)) + r * (p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [eq, m3]

/-- `rnd_binade` for a bound `2^-m`. -/
theorem rnd_lt {v : ℝ} (m : ℕ) (hm : m ≤ 1000) (h : |v| ≤ 1 / 2 ^ m) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ (m + 54) + 1 / 2 ^ 200 := by
  have h1 := rnd_binade v (-(m : ℤ) - 1) (by omega) (by
    rw [sub_add_cancel, zpow_neg, zpow_natCast, ← one_div]; exact h)
  have h2 : (2 : ℝ) ^ (-(m : ℤ) - 1 - 53) = 1 / 2 ^ (m + 54) := by
    rw [show -(m : ℤ) - 1 - 53 = -((m + 54 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      one_div]
  rw [h2] at h1
  linarith only [h1, η_le]

/-- `q` against `(2^r - 1) + tr`, for a tail `tr` as large as `2^-41` (`exp2m1`). -/
theorem quickQ_round {W : QuickWords} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : QuickInst W T c1 c2 c3 c4) {r tr : Binary64} (hrf : Fin64 r) (hr : |val r| ≤ 1 / 1024)
    (htrf : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 41) :
    Fin64 (ExecFloat.Binary.fma r (quickPF W r) tr) ∧
      |val (ExecFloat.Binary.fma r (quickPF W r) tr) - (((2 : ℝ) ^ val r - 1) + val tr)| ≤
        316 / 100 / 2 ^ 63 := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  have r1 : |(c1 : ℝ)| ≤ 6931472 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b1 : |val (d64 W.wC1)| ≤ 6931472 / 10000000 := by rw [v1]; exact r1
  have b2 : |val (d64 W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (d64 W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  obtain ⟨gr2, -, ar2⟩ := rn_mul hrf hrf hr hr (by norm_num)
  obtain ⟨ga, -, aa⟩ := rn_fma hrf f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gb, -, ab⟩ := rn_fma hrf f2 f1 hr b2 b1 (by norm_num)
  obtain ⟨gp, -, ap⟩ := rn_fma gr2 ga gb ar2 aa ab (by norm_num)
  obtain ⟨gq, -, -⟩ := rn_fma hrf gp htrf hr ap htr (by norm_num)
  -- the roundings, by binade
  have er2 := rnd_lt (v := val r * val r) 20 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gr2] at er2
  have hA : |val r * val (d64 W.wC4) + val (d64 W.wC3)| ≤ 1 / 2 ^ 3 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr b4) b3).trans (by norm_num))
  have ea := rnd_lt 3 (by norm_num) hA
  rw [← fma_val ga] at ea
  have hB : |val r * val (d64 W.wC2) + val (d64 W.wC1)| ≤ 1 / 1024 * (1 / 4) + 6931472 / 10000000 :=
    (abs_add_le _ _).trans (add_le_add (pm hr b2) b1)
  have eb := rnd_lt 0 (by norm_num) (hB.trans (by norm_num))
  rw [← fma_val gb] at eb
  set a := ExecFloat.Binary.fma r (d64 W.wC4) (d64 W.wC3)
  set b := ExecFloat.Binary.fma r (d64 W.wC2) (d64 W.wC1)
  have hr2 : |val (r * r)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub er2; have h2 := pm hr hr; norm_num at this h2 ⊢; linarith only [this, h2]
  have ha' : |val a| ≤ 1 / 2 := by
    have := abs_le_of_sub ea; norm_num at this hA ⊢; linarith only [this, hA]
  have hb' : |val b| ≤ 694 / 1000 := by
    have := abs_le_of_sub eb; norm_num at this hB ⊢; linarith only [this, hB]
  have hP : |val (r * r) * val a + val b| ≤ 695 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr2 ha') hb').trans (by norm_num))
  have ep := rnd_lt 0 (by norm_num) (hP.trans (by norm_num))
  rw [← fma_val gp] at ep
  set p := ExecFloat.Binary.fma (r * r) a b
  have hp' : |val p| ≤ 696 / 1000 := by
    have := abs_le_of_sub ep; norm_num at this hP ⊢; linarith only [this, hP]
  have hQ : |val r * val p + val tr| ≤ 1 / 2 ^ 10 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr hp') htr).trans (by norm_num))
  have eq := rnd_lt 10 (by norm_num) hQ
  rw [← fma_val gq] at eq
  rw [v4, v3] at ea; rw [v2, v1] at eb
  have hR := quickQ_real hr r3 r4 er2 ea eb ep eq
  have hT := quickApprox hI.poly Mathri.Real.ln2_mem (z := val r) (by push_cast; exact hr)
  rw [← Mathri.Real.two_rpow_eq] at hT
  push_cast at hT
  refine ⟨gq, ?_⟩
  change |val (ExecFloat.Binary.fma r p tr) - (((2 : ℝ) ^ val r - 1) + val tr)| ≤ _
  have e : val (ExecFloat.Binary.fma r p tr) - (((2 : ℝ) ^ val r - 1) + val tr) =
      (val (ExecFloat.Binary.fma r p tr) -
        (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) + val tr)) +
      (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) -
        ((2 : ℝ) ^ val r - 1)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hR, hT]

/-! ## `V = t + t·q` -/

/-- `2^r - 1` for `|r| ≤ 2^-10`. -/
private theorem quickE {r : ℝ} (hr : |r| ≤ 1 / 1024) : |(2 : ℝ) ^ r - 1| ≤ 678 / 1000000 := by
  have hl1 : Real.log 2 < 6931472 / 10000000 := by
    have := Mathri.Real.ln2_mem.2
    have h' : (Mathri.Real.ln2Hi : ℝ) < 6931472 / 10000000 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, h']
  rw [Mathri.Real.two_rpow_eq]
  have ha : |r * Real.log 2| ≤ 1 / 1024 * (6931472 / 10000000) := by
    rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))]
    exact mul_le_mul hr hl1.le (Real.log_pos (by norm_num)).le (by norm_num)
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := r * Real.log 2) (ha.trans (by norm_num))
  have h2 : (r * Real.log 2) ^ 2 ≤ (1 / 1024 * (6931472 / 10000000)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have he : Real.exp (r * Real.log 2) - 1 =
      (Real.exp (r * Real.log 2) - 1 - r * Real.log 2) + r * Real.log 2 := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  norm_num at h1 h2 ha ⊢; linarith only [h1, h2, ha]

/-- The error of `V`, for a table entry `h·(1 + tr) ≈ A`, `b^r - 1 = E` and `q ≈ E + tr` within `δ`
(also `exp` and `exp10`). -/
theorem quickV_err {s h tr q E A δ : ℝ} (hs : 0 < s) (h1 : 1 ≤ h) (htr : |tr| ≤ 1 / 2 ^ 53)
    (hT : |h * (1 + tr) - A| ≤ h * (1 + tr) / 2 ^ 74) (hE : |E| ≤ 678 / 1000000)
    (hq : |q - (E + tr)| ≤ δ / 2 ^ 63) (hδ : δ ≤ 1000000) :
    |q| ≤ 1 / 1000 ∧
      |s * h * q + s * h - s * A * (1 + E)| ≤ (δ + 7 / 10) / 2 ^ 63 * (s * h) := by
  have hh : 0 < h := by linarith only [h1]
  have hEt : |E + tr| ≤ 678 / 1000000 + 1 / 2 ^ 53 := (abs_add_le _ _).trans (add_le_add hE htr)
  refine ⟨by have := abs_le_of_sub hq; linarith only [this, hEt, hδ], ?_⟩
  have hT' : |h * (1 + tr) - A| ≤ 2 / 2 ^ 74 * h := by
    have := (abs_le.1 htr).2
    nlinarith only [hT, this, hh]
  have hE1 : |1 + E| ≤ 1 + 678 / 1000000 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hE])
  have hha : |h| ≤ h := (abs_of_pos hh).le
  have m1 := pm hT' hE1
  have m2 := pm hha hq
  have m3 := pm hha (pm htr hE)
  have e : s * h * q + s * h - s * A * (1 + E) =
      s * ((h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr)) + -(h * (tr * E))) := by ring
  rw [e, abs_mul, abs_of_pos hs]
  have a1 := abs_add_le ((h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr))) (-(h * (tr * E)))
  have a2 := abs_add_le ((h * (1 + tr) - A) * (1 + E)) (h * (q - (E + tr)))
  rw [abs_neg] at a1
  have hsum : |(h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr)) + -(h * (tr * E))| ≤
      (δ + 7 / 10) / 2 ^ 63 * h := by linarith only [a1, a2, m1, m2, m3, hh]
  have := mul_le_mul_of_nonneg_left hsum hs.le
  linarith only [this]

/-- **The kernel**: `V = t + t·q` is within `3.86·2^-63·t` of `2^x`. -/
theorem quickTQ_spec {W : QuickWords} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : QuickInst W T c1 c2 c3 c4) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    Fin64 (quickTQ W T x).1 ∧ Fin64 (quickTQ W T x).2 ∧
      (2 : ℝ) ^ (-1013 : ℤ) ≤ val (quickTQ W T x).1 ∧ val (quickTQ W T x).1 ≤ 2 ^ (1013 : ℤ) ∧
      |val (quickTQ W T x).2| ≤ 1 / 1000 ∧
      |val (quickTQ W T x).1 * val (quickTQ W T x).2 + val (quickTQ W T x).1 - (2 : ℝ) ^ val x| ≤
        386 / 100 / 2 ^ 63 * val (quickTQ W T x).1 := by
  obtain ⟨n, hn1, hn2, hrf, hrv, hnX, hmod⟩ := quickRed hx hxa
  obtain ⟨k, j, h, tr, hj, hn, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    quickT_specW hI.tab _ n (by omega) (by omega) hmod
  unfold quickTQ
  dsimp only
  set r := x - (x + d64 wSH43 - d64 wSH43)
  set v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH43))
  have hr : |val r| ≤ 1 / 1024 := by rw [hrv]; exact hnX
  obtain ⟨fq, hq⟩ := quickQ_round hI hrf hr ftr (by rw [vtr]; exact htr.trans (by norm_num))
  rw [vtr] at hq
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := quickV_err hk h1 htr hTj (quickE hr) hq (by norm_num)
  have hX : (2 : ℝ) ^ val x = 2 ^ k * 2 ^ ((j : ℝ) / 512) * (1 + ((2 : ℝ) ^ val r - 1)) := by
    have hxe : val x = (k : ℝ) + (j : ℝ) / 512 + val r := by
      have : (n : ℝ) = 512 * k + j := by rw [hn]; push_cast; ring
      rw [hrv, this]; ring
    rw [hxe, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]; ring
  have vt' : val (quickTF T v) = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨ft, fq, ?_, ?_, hqa, ?_⟩
  · rw [vt']
    have : (2 : ℝ) ^ (-1013 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk1
    nlinarith only [this, h1, hk]
  · rw [vt']
    have h3 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (1013 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num), zpow_one] at h3
    nlinarith only [h3, h2, hk]
  · rw [vt', hX]
    refine hV.trans (le_of_eq ?_)
    norm_num

/-! ## The rounding test -/

private theorem big1001' : (2 : ℝ) ^ (1001 : ℤ) * 3 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1001 : ℤ) * 2 ^ (22 : ℤ) by
    rw [← zpow_add₀ (by norm_num)]; norm_num]
  exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le

/-- A word equal to that of a finite binary64. -/
theorem val_of_word_eq {a b : Binary64} (hb : Fin64 b)
    (h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) : Fin64 a ∧ val a = val b := by
  have h1 : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a),
      Nat.mod_eq_of_lt (toNatBits_lt64 b)] at this
  have ha : Fin64 a := (fin_iff_word64 a).2 (by rw [h1]; exact (fin_iff_word64 b).1 hb)
  have hab : a = b := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits a, h1, ExecFloat.Binary.ofNatBits_toNatBits]
  exact ⟨ha, by rw [hab]⟩

/-- **The end of the first stage**: `t` and `q` with `t + t·q` within `ε·t` of `Y` give `RN(Y)`, if
`z`, the result when the test fails, does. -/
theorem quickEnd_spec {C : ℕ} {c ε : ℚ} (hC : decodes C (1 + c) = true) (hc1 : 1 / 2 ^ 8 ≤ c)
    (hc2 : c ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54)) {t q z : Binary64} {Y : ℝ}
    (ft : Fin64 t) (fq : Fin64 q) (ht1 : (2 : ℝ) ^ (-990 : ℤ) ≤ val t)
    (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hq : |val q| ≤ 1 / 1000)
    (hV : |val t * val q + val t - Y| ≤ ε * val t)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (quickEndF C t q z) ∧ val (quickEndF C t q z) = Model.roundAt fmt Y := by
  have hbig := big1001'
  have h1001 := two_zpow_pos 1001
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  obtain ⟨fC, vC⟩ := of_decodes hC
  have hc1' : (1 : ℝ) / 2 ^ 8 ≤ c := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have hc2' : (c : ℝ) ≤ 1 := by exact_mod_cast hc2
  have hε0' : (0 : ℝ) ≤ ε := by exact_mod_cast hε0
  have hε' : (ε : ℝ) * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54) := by
    have := (Rat.cast_le (K := ℝ)).2 hε; push_cast at this; exact this
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  set V := val t * val q + val t with hVd
  have hV1 : val t * (1 - 1 / 1000) ≤ V := by nlinarith only [q1, ht0]
  have hV2 : V ≤ val t * (1 + 1 / 1000) := by nlinarith only [q2, ht0]
  have hη : η ≤ val t / 2 ^ 75 := by
    have h1 : η = 2 ^ (-1000 : ℤ) / 2 ^ 75 := by unfold η; norm_num
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-990 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [h1]; exact div_le_div_of_nonneg_right (h2.trans ht1) (by norm_num)
  have hV0 : 0 < V := by linarith only [hV1, ht0]
  -- y
  have fy : Fin64 (ExecFloat.Binary.fma t q t) := fma_fin ft fq ft (by
    change |V| ≤ _
    rw [abs_of_pos hV0]; linarith only [hV2, ht2, ht0, hbig, h1001])
  have vy : val (ExecFloat.Binary.fma t q t) = Model.roundAt fmt V := fma_val fy
  have ey := roundAt_err V
  rw [← vy, abs_of_pos hV0, u_val] at ey
  unfold quickEndF
  dsimp only
  set y := ExecFloat.Binary.fma t q t
  obtain ⟨y1, y2⟩ := abs_le.1 ey
  have hy1 : val t * (1 - 11 / 10000) ≤ val y := by linarith only [y1, hV1, hV2, hη, ht0]
  have hy2 : val y ≤ val t * (1 + 11 / 10000) := by linarith only [y2, hV1, hV2, hη, ht0]
  -- t - y, exactly
  have hg : OnGrid (val t - val y) := by
    have := sterbenz (onGrid_val ft) (onGrid_val fy) (by linarith only [hy1, ht0])
      (by linarith only [hy2, ht0])
    rw [← this]; exact onGrid_roundAt _
  have fs : Fin64 (t - y) := sub_fin ft fy (by
    rw [abs_le]; constructor <;> linarith only [hy1, hy2, ht0, ht2, hbig, h1001])
  have vs : val (t - y) = val t - val y := by rw [sub_val fs, roundAt_of_onGrid hg]
  -- d = RN(V - y)
  have hVy : val t * val q + val (t - y) = V - val y := by rw [vs, hVd]; ring
  have hVya : |V - val y| ≤ val t / 100 := by
    rw [abs_le]; constructor <;> linarith only [hV1, hV2, hy1, hy2, ht0]
  have fd : Fin64 (ExecFloat.Binary.fma t q (t - y)) := fma_fin ft fq fs (by
    rw [hVy]; exact hVya.trans (by linarith only [ht2, ht0, hbig, h1001]))
  have vd : val (ExecFloat.Binary.fma t q (t - y)) = Model.roundAt fmt (V - val y) := by
    rw [fma_val fd, hVy]
  set d := ExecFloat.Binary.fma t q (t - y)
  have ed := roundAt_err (V - val y)
  rw [← vd] at ed
  split_ifs with h
  · refine ⟨fy, ?_⟩
    obtain ⟨fw, vw⟩ := val_of_word_eq fy h
    rw [fma_val fw, vC] at vw
    push_cast at vw
    have hy900 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val y := by
      have h2 : (2 : ℝ) ^ (-1000 : ℤ) * 2 ≤ 2 ^ (-990 : ℤ) := by
        rw [show (2 : ℝ) ^ (-990 : ℤ) = 2 ^ (-1000 : ℤ) * 2 ^ (10 : ℤ) by
          rw [← zpow_add₀ (by norm_num)]; norm_num]
        exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
      linarith only [h2, ht1, hy1, ht0]
    refine (resTest (V := V) (d := val d) (c := c) (ε := ε * (1002 / 1000)) (onGrid_val fy) hy900
      hc1' hc2' (by positivity) hε' (hV.trans ?_) ed ?_).symm
    · have : val t ≤ 1002 / 1000 * val y := by linarith only [hy1, ht0]
      have := mul_le_mul_of_nonneg_left this hε0'
      linarith only [this]
    · rw [add_comm, mul_comm]; exact vw
  · exact hz

/-- `t` from the value: at least `2^m` and at most `2^M`. -/
theorem quick_low {t q Y ε : ℝ} {m M : ℤ} (h0 : 0 < t) (hq : |q| ≤ 1 / 1000)
    (hV : |t * q + t - Y| ≤ ε * t) (hε : ε ≤ 1 / 1000) (h1 : (2 : ℝ) ^ (m + 1) ≤ Y)
    (h2 : Y ≤ (2 : ℝ) ^ (M - 1)) : (2 : ℝ) ^ m ≤ t ∧ t ≤ (2 : ℝ) ^ M := by
  rw [zpow_add₀ (by norm_num), zpow_one] at h1
  have e : (2 : ℝ) ^ M = 2 ^ (M - 1) * 2 := by
    rw [← zpow_add_one₀ (by norm_num), sub_add_cancel]
  have h3 := mul_le_mul_of_nonneg_right hε h0.le
  have h4 := mul_le_mul_of_nonneg_left (abs_le.1 hq).2 h0.le
  have h5 := mul_le_mul_of_nonneg_left (abs_le.1 hq).1 h0.le
  constructor <;> linarith only [h1, h2, e, h3, h4, h5, (abs_le.1 hV).1, (abs_le.1 hV).2, h0]

/-! ## The whole function -/

/-- Outside the first stage's range (`|x| < H`, `H` the value of the word `hi`), `slow`. -/
theorem quickShell_or {α : Type} {lo hi : BitVec 64} {H : ℝ} (h1 : 2 ^ 52 ≤ lo.toNat)
    (h2 : lo.toNat ≤ hi.toNat) (h3 : hi.toNat < 2047 * 2 ^ 52) (hH : wordAbs hi.toNat = H)
    (fast slow : Binary64 → α) (x : Binary64) :
    Fin64 x ∧ |val x| < H ∧ quickShellF lo hi fast slow x = fast x ∨
      quickShellF lo hi fast slow x = slow x := by
  unfold quickShellF
  split_ifs with h
  · refine .inl ?_
    rw [BitVec.toNat_sub, BitVec.toNat_sub, word64_abs_toNat] at h
    have ha : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
    have hax : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat := by omega
    have hw := toNatBits_lt64 x
    have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have := (word_cmp hf (h1.trans h2)).1 hax
    rw [hH] at this
    exact ⟨hf, this, rfl⟩
  · exact .inr rfl

private theorem two_rpow_ge {n : ℤ} {X : ℝ} (h : (n : ℝ) ≤ X) : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ X := by
  rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le h

private theorem two_rpow_le' {n : ℤ} {X : ℝ} (h : X ≤ n) : (2 : ℝ) ^ X ≤ (2 : ℝ) ^ n := by
  rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le h

private theorem wordAbs_quick : wordAbs wQuickHi.toNat = 920 := by
  change wordAbs 0x408cc00000000000 = 920
  unfold wordAbs; norm_num

/-- What a two-stage function is outside the range of its first stage. -/
theorem quickShell_slow {α : Type} {lo hi : BitVec 64} {H : ℝ} (h1 : 2 ^ 52 ≤ lo.toNat)
    (h2 : lo.toNat ≤ hi.toNat) (h3 : hi.toNat < 2047 * 2 ^ 52) (hH : wordAbs hi.toNat = H)
    (fast slow : Binary64 → α) {x : Binary64} (hx : Fin64 x → H ≤ |val x|) :
    quickShellF lo hi fast slow x = slow x :=
  (quickShell_or h1 h2 h3 hH fast slow x).resolve_left
    fun h => absurd h.2.1 (not_lt.2 (hx h.1))

theorem not_fin_of_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) : ¬ Fin64 x := fun h => by
  have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
  exact Bool.false_ne_true (this.symm.trans h)

/-- **`exp2` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem quickFn_spec {W : QuickWords} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : QuickInst W T c1 c2 c3 c4) {slow : Fn1D} {rest : Fn1D} (hS : Exp2Spec64CR slow.run)
    (hR : Exp2Spec64CR rest.run)
    (slowName name : String) : Exp2Spec64CR (quickFn W T slow slowName rest name).run := by
  rw [show (quickFn W T slow slowName rest name).run = quickF W T slow.run rest.run from
    funext (quickFn_run W T slow slowName rest name)]
  have hcr := hS.1
  obtain ⟨hcr', hhi, hlo, hnan, hinf, hninf⟩ := hR
  have hslow : ∀ x : Binary64, (Fin64 x → 920 ≤ |val x|) → quickF W T slow.run rest.run x = rest.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quick _ _ hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quickF
    rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quick
      (fun x => quickEndF wQuickC (quickTQ W T x).1 (quickTQ W T x).2 (slow.run x)) rest.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, -, hq, hV⟩ := quickTQ_spec hI hx (hxa.trans (by norm_num))
      obtain ⟨h1, h2⟩ := quick_low (m := -990) (M := 1001) ((two_zpow_pos _).trans_le h1) hq hV
        (by norm_num) (two_rpow_ge (by push_cast; linarith only [(abs_lt.1 hxa).1]))
        (two_rpow_le' (by push_cast; linarith only [(abs_lt.1 hxa).2]))
      exact quickEnd_spec (c := 1 / 2 ^ 7) (ε := 386 / 100 / 2 ^ 63) (by decide +kernel)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ft fq h1 h2 hq
        (by push_cast; exact hV) (hcr x hx h1024)
    · rw [he]; exact hcr' x hx h1024
  · rw [hslow x (fun _ => le_abs.2 (.inl (by linarith only [h])))]; exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by linarith only [h])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Exp2
