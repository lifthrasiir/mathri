/-
The exponential of the faithful binary32 powers with FMA (`Mathri.Pow.pqE`): `exp2f`'s reduction
and table, then

    te = T[k mod 64]·2^⌊k/64⌋            exact
    E  = fma(te·r, fma(r, fma(r, E3, E2), E1), te)

Under the obligation on the coefficients (`PqEInst`, checked by `interval` in
`Mathri.Pow.F32.P0.Cert`), `r·(E1 + E2·r + E3·r²)` is within `3·2^-38 + 2^-50` of `2^r - 1` on
`|r| ≤ 1/128` (`pqEApprox`), and `E` within `2^-35·2^t` of `2^t` for `-151 ≤ t < 128`
(`pqE_spec`).
-/
module

public import Mathri.Pow.F32.P0.Fn
import Mathri.Exp2.F32.Kernel
import Mathri.Exp.F32.Red
import Mathri.Exp2.F32.Red
import Mathri.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of the coefficient words of the exponential, with their values `e1 e2 e3`:
`e1 + e2·r + e3·r²` within `3·2^-31` of the Taylor polynomial of `(2^r - 1)/r` of degree `4`. -/
structure PqEInst (e1 e2 e3 : ℚ) : Prop where
  dec : (F64.decodes pqE1 e1 && F64.decodes pqE2 e2 && F64.decodes pqE3 e3) = true
  bnd : |e1| ≤ 7 / 10 ∧ |e2| ≤ 1 / 4 ∧ |e3| ≤ 1 / 16
  approx : ∀ r ∈ Set.Icc (-1 / 128 : ℝ) (1 / 128),
    |((e1 : ℝ) - Real.log 2) + r * (((e2 : ℝ) - Real.log 2 ^ 2 / 2) +
      r * (((e3 : ℝ) - Real.log 2 ^ 3 / 6) + r * (-(Real.log 2 ^ 4 / 24) +
        r * (-(Real.log 2 ^ 5 / 120)))))| ≤ 3 / 2 ^ 31

/-- **The approximation**: `r·(e1 + e2·r + e3·r²)` against `2^r - 1`. -/
theorem pqEApprox {e1 e2 e3 : ℚ} (hI : PqEInst e1 e2 e3) {r : ℝ} (hr : |r| ≤ 1 / 128) :
    |r * ((e1 : ℝ) + r * ((e2 : ℝ) + r * (e3 : ℝ))) - ((2 : ℝ) ^ r - 1)| ≤ 3 / 2 ^ 38 + 1 / 2 ^ 50 := by
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL1 : L ≤ 7 / 10 := by
    obtain ⟨-, h2⟩ := Mathri.Real.ln2_mem
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hob := hI.approx r ⟨by linarith [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
  set R := ((e1 : ℝ) - L) + r * (((e2 : ℝ) - L ^ 2 / 2) + r * (((e3 : ℝ) - L ^ 3 / 6) +
      r * (-(L ^ 4 / 24) + r * (-(L ^ 5 / 120))))) with hRd
  set t := r * L with htd
  have ht : |t| ≤ 7 / 1280 := by
    rw [htd, abs_mul, abs_of_pos hL0]
    calc |r| * L ≤ 1 / 128 * (7 / 10) := mul_le_mul hr hL1 hL0.le (by norm_num)
      _ = 7 / 1280 := by norm_num
  have hT := Mathri.Real.exp_taylor5 (ht.trans (by norm_num))
  have e : r * ((e1 : ℝ) + r * ((e2 : ℝ) + r * (e3 : ℝ))) - ((2 : ℝ) ^ r - 1) =
      r * R - (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by
    rw [Mathri.Real.two_rpow_eq, hRd, htd]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h1 : |r| * |R| ≤ 1 / 128 * (3 / 2 ^ 31) := mul_le_mul hr hob (abs_nonneg _) (by norm_num)
  have h6 : |t| ^ 6 ≤ (7 / 1280) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) ht 6
  have h2 : |t| ^ 6 * (7 / 4320) ≤ (7 / 1280) ^ 6 * (7 / 4320) :=
    mul_le_mul_of_nonneg_right h6 (by norm_num)
  have h3 : (1 : ℝ) / 128 * (3 / 2 ^ 31) + (7 / 1280) ^ 6 * (7 / 4320) ≤ 3 / 2 ^ 38 + 1 / 2 ^ 50 := by
    norm_num
  linarith only [h1, h2, h3, hT]

private theorem cast_abs_le3 {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

/-- `|2^r - 1| ≤ 1/90` on `|r| ≤ 1/128`. -/
private theorem two_rpow_sub_one_128 {r : ℝ} (hr : |r| ≤ 1 / 128) : |(2 : ℝ) ^ r - 1| ≤ 1 / 90 :=
  Mathri.Exp2.two_rpow_sub_one_le (hr.trans (by norm_num))

/-- The polynomial `fma(r, fma(r, e3, e2), e1)` against `e1 + r·(e2 + r·e3)`, on real numbers. -/
private theorem pqEPoly_real {r e1 e2 e3 a b : ℝ} (hr : |r| ≤ 1 / 128) (he1 : |e1| ≤ 7 / 10)
    (he2 : |e2| ≤ 1 / 4) (he3 : |e3| ≤ 1 / 16)
    (ea : |a - (r * e3 + e2)| ≤ u * |r * e3 + e2| + η)
    (eb : |b - (r * a + e1)| ≤ u * |r * a + e1| + η) :
    |b - (e1 + r * (e2 + r * e3))| ≤ 1 / 2 ^ 52 ∧ |b| ≤ 71 / 100 := by
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  rw [u_eq] at ea eb
  generalize η = E at hη0 hη1 ea eb ⊢
  have ba : |r * e3 + e2| ≤ 2505 / 10000 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hr he3
    linarith only [this, he2]
  have hua : 1 / 9007199254740992 * |r * e3 + e2| ≤ 1 / 9007199254740992 * (2505 / 10000) :=
    mul_le_mul_of_nonneg_left ba (by norm_num)
  have ha : |a| ≤ 2506 / 10000 := by
    have := abs_le_of_sub ea; linarith only [this, ba, hua, hη1]
  have bb : |r * a + e1| ≤ 7020 / 10000 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hr ha
    linarith only [this, he1]
  have hub : 1 / 9007199254740992 * |r * a + e1| ≤ 1 / 9007199254740992 * (7020 / 10000) :=
    mul_le_mul_of_nonneg_left bb (by norm_num)
  have hd : |r * a - r * (r * e3 + e2)| ≤ 1 / 128 * (1 / 9007199254740992 * (2505 / 10000) + E) := by
    rw [← mul_sub]
    exact pm hr (by linarith only [ea, hua])
  constructor
  · have e : b - (e1 + r * (e2 + r * e3)) = (b - (r * a + e1)) + (r * a - r * (r * e3 + e2)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [eb, hub, hd, hη0, hη1]
  · have := abs_le_of_sub eb; linarith only [this, bb, hub, hη1]

/-- The last two operations, `tr = te·r` and `y = tr·b + te`, and the table's error, against
`G·(1 + Q)`: `A` is the exact `te`, `b` the polynomial, `Q = 2^r - 1`. -/
private theorem pqTotal_real {A G Q r b P tr y : ℝ} (hA : 0 < A) (hη : η ≤ A / 2 ^ 200)
    (hAG : |A - G| ≤ A / 2 ^ 53) (hQ : |Q| ≤ 1 / 90) (hr : |r| ≤ 1 / 128)
    (hb : |b - P| ≤ 1 / 2 ^ 52) (hba : |b| ≤ 71 / 100)
    (hP : |r * P - Q| ≤ 3 / 2 ^ 38 + 1 / 2 ^ 50)
    (etr : |tr - A * r| ≤ u * |A * r| + η)
    (ey : |y - (tr * b + A)| ≤ u * |tr * b + A| + η) :
    |y - G * (1 + Q)| ≤ 1 / 2 ^ 35 * (G * (1 + Q)) := by
  have hη0 : 0 ≤ η := by positivity
  rw [u_eq] at etr ey
  generalize η = E at hη hη0 etr ey
  obtain ⟨hQ1, hQ2⟩ := abs_le.1 hQ
  have hE : E ≤ A * (1 / 2 ^ 200) := by
    have : A / 2 ^ 200 = A * (1 / 2 ^ 200) := by ring
    linarith only [hη, this]
  -- `tr·b` against `A·Q`
  have hAr : |A * r| ≤ A * (1 / 128) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hr hA.le
  have h1 : |tr * b - A * r * b| ≤ (1 / 9007199254740992 * (A * (1 / 128)) + A * (1 / 2 ^ 200)) *
      (71 / 100) := by
    rw [← sub_mul, abs_mul]
    refine mul_le_mul ?_ hba (abs_nonneg _) (by positivity)
    have : 1 / 9007199254740992 * |A * r| ≤ 1 / 9007199254740992 * (A * (1 / 128)) :=
      mul_le_mul_of_nonneg_left hAr (by norm_num)
    linarith only [etr, this, hE]
  have h2 : |A * r * b - A * (r * P)| ≤ A * (1 / 128 * (1 / 2 ^ 52)) := by
    rw [show A * r * b - A * (r * P) = A * (r * (b - P)) by ring, abs_mul, abs_of_pos hA, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hr hb (abs_nonneg _) (by norm_num)) hA.le
  have h3 : |A * (r * P) - A * Q| ≤ A * (3 / 2 ^ 38 + 1 / 2 ^ 50) := by
    rw [← mul_sub, abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hP hA.le
  have hd : |tr * b - A * Q| ≤ A * (1 / 2 ^ 36) := by
    have e : tr * b - A * Q = (tr * b - A * r * b) + (A * r * b - A * (r * P)) +
        (A * (r * P) - A * Q) := by ring
    rw [e]
    have a1 := abs_add_le (tr * b - A * r * b + (A * r * b - A * (r * P))) (A * (r * P) - A * Q)
    have a2 := abs_add_le (tr * b - A * r * b) (A * r * b - A * (r * P))
    have : (1 / 9007199254740992 * (A * (1 / 128)) + A * (1 / 2 ^ 200)) * (71 / 100) +
        A * (1 / 128 * (1 / 2 ^ 52)) + A * (3 / 2 ^ 38 + 1 / 2 ^ 50) ≤ A * (1 / 2 ^ 36) := by
      nlinarith only [hA]
    linarith only [a1, a2, h1, h2, h3, this]
  -- `y` against `A·(1 + Q)`
  have hAQ : |A * Q| ≤ A * (1 / 90) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hQ hA.le
  have hS : |tr * b + A| ≤ A * (1 + 1 / 89) := by
    have e : tr * b + A = A + A * Q + (tr * b - A * Q) := by ring
    rw [e]
    have h4 : |A + A * Q| ≤ A + A * (1 / 90) :=
      (abs_add_le _ _).trans (by rw [abs_of_pos hA]; linarith only [hAQ])
    have := abs_add_le (A + A * Q) (tr * b - A * Q)
    linarith only [this, h4, hd, hA]
  have hu : 1 / 9007199254740992 * |tr * b + A| ≤ 1 / 9007199254740992 * (A * (1 + 1 / 89)) :=
    mul_le_mul_of_nonneg_left hS (by norm_num)
  have hy1 : |y - A * (1 + Q)| ≤ 1 / 9007199254740992 * (A * (1 + 1 / 89)) + A * (1 / 2 ^ 200) +
      A * (1 / 2 ^ 36) := by
    have e : y - A * (1 + Q) = (y - (tr * b + A)) + (tr * b - A * Q) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [ey, hu, hd, hE]
  -- the table
  have h1Q : |(A - G) * (1 + Q)| ≤ A / 2 ^ 53 * (1 + 1 / 90) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + Q)]
    exact mul_le_mul hAG (by linarith) (by linarith) (by positivity)
  have hG : A * (1 - 1 / 2 ^ 53) ≤ G := by have := (abs_le.1 hAG).2; linarith only [this]
  have hGQ : A * (1 - 1 / 2 ^ 53) * (1 - 1 / 90) ≤ G * (1 + Q) :=
    mul_le_mul hG (by linarith only [hQ1]) (by norm_num) (le_trans (by positivity) hG)
  have e : y - G * (1 + Q) = (y - A * (1 + Q)) + (A - G) * (1 + Q) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have hGQ' : 1 / 2 ^ 35 * (A * (1 - 1 / 2 ^ 53) * (1 - 1 / 90)) ≤ 1 / 2 ^ 35 * (G * (1 + Q)) :=
    mul_le_mul_of_nonneg_left hGQ (by norm_num)
  have hfin : 1 / 9007199254740992 * (A * (1 + 1 / 89)) + A * (1 / 2 ^ 200) + A * (1 / 2 ^ 36) +
      A / 2 ^ 53 * (1 + 1 / 90) ≤ 1 / 2 ^ 35 * (A * (1 - 1 / 2 ^ 53) * (1 - 1 / 90)) := by
    nlinarith only [hA]
  linarith only [hy1, h1Q, hfin, hGQ']

set_option maxHeartbeats 4000000 in
/-- **The core**: from a word `w` holding `k` and a finite `r` with `|r| ≤ 1/128`, the result is
within `2^-35·2^(k/64 + r)` of `2^(k/64 + r)`. -/
theorem pqCore_spec {e1 e2 e3 : ℚ} (hI : PqEInst e1 e2 e3)
    {w : ℕ} (hw : w < 2 ^ 64) {k : ℤ} (hk1 : -10240 ≤ k) (hk2 : k ≤ 8320)
    (hbits : (w : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {r : Binary64} (hrf : Fin64 r) (hra : |val r| ≤ 1 / 128) :
    Fin64 (pqCoreF (BitVec.ofNat 64 w) r) ∧
      |val (pqCoreF (BitVec.ofNat 64 w) r) - (2 : ℝ) ^ ((k : ℝ) / 64 + val r)| ≤
        1 / 2 ^ 35 * (2 : ℝ) ^ ((k : ℝ) / 64 + val r) := by
  obtain ⟨e, hke, he1, he2, hsc, hj⟩ := e2_bits w hw k hk1 hk2 hbits
  set j := w % 64 with hjd
  have hj64 : j < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hTl, hT⟩ := e2Tab_spec Exp2.F32.Inst.inst.tab
  obtain ⟨htf, ht1, ht2, htv⟩ := hT j hj64
  set t : Binary64 := ExecFloat.Binary.ofNatBits (Exp2.F32.Inst.W.T.getD j 0).toNat with htd
  set v := val t with hvd
  have hTab : e2TabF Exp2.F32.Inst.W (BitVec.ofNat 64 w) = t := by
    unfold e2TabF; rw [hTl, hj]
  obtain ⟨hscf, hscv⟩ := e2Scale_spec e he1 he2
  have hScale : e2ScaleF (BitVec.ofNat 64 w) =
      (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) := by
    unfold e2ScaleF; rw [hsc]
  -- te = t·2^e, exactly
  have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have h2e1 : (2 : ℝ) ^ e ≤ 2 ^ (130 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
  have h2e0 : (2 : ℝ) ^ (-160 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he1
  set sc : Binary64 := ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) with hscd
  have htef : Fin64 (t * sc) := mul_fin htf hscf (by
    rw [hscv, abs_mul, abs_of_pos h2e, abs_of_pos (by linarith)]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  have hgr : OnGrid (val t * val sc) := by
    rw [hscv]
    exact onGrid_mul_pow (onGrid_val htf) (by rw [abs_of_pos (by linarith)]; exact ht1) he1
  have htev : val (t * sc) = v * 2 ^ e := by
    rw [mul_exact htef hgr, hscv]
  set A := v * 2 ^ e with hAd
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 2 ^ (131 : ℤ) := by
    rw [hAd]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ = 2 ^ (131 : ℤ) := by norm_num
  have hA2 : 2 ^ (-160 : ℤ) ≤ A := by
    rw [hAd]; calc (2 : ℝ) ^ (-160 : ℤ) = 1 * 2 ^ (-160 : ℤ) := by ring
      _ ≤ v * 2 ^ e := mul_le_mul ht1 h2e0 (by positivity) (by linarith)
  have hA131 : (2 : ℝ) ^ (131 : ℤ) ≤ 2 ^ 131 := by norm_num
  set te := t * sc with hted
  -- the polynomial
  obtain ⟨hc1, hc2, hc3⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨f1, v1⟩ := F64.of_decodes d1
  obtain ⟨f2, v2⟩ := F64.of_decodes d2
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  have r1 := cast_abs_le3 hc1
  have r2 := cast_abs_le3 hc2
  have r3 := cast_abs_le3 hc3
  push_cast at r1 r2 r3
  have b1 : |val (f64w pqE1)| ≤ 7 / 10 := by rw [v1]; exact r1
  have b2 : |val (f64w pqE2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (f64w pqE3)| ≤ 1 / 16 := by rw [v3]; exact r3
  obtain ⟨ga, ea, aa⟩ := rn_fma hrf f3 f2 hra b3 b2 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_fma hrf ga f1 hra aa b1 (by norm_num)
  rw [v2, v3] at ea
  rw [v1] at eb
  obtain ⟨hpb, hpba⟩ := pqEPoly_real hra r1 r2 r3 ea eb
  set b := ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (f64w pqE3) (f64w pqE2)) (f64w pqE1)
    with hbd
  -- tr = te·r
  have hteA : |val te| ≤ 2 ^ 131 := by
    rw [htev, abs_of_pos hA0]; exact hA1.trans hA131
  have hAr : |A * val r| ≤ 2 ^ 131 * (1 / 128) := by
    rw [abs_mul, abs_of_pos hA0]
    exact mul_le_mul (hA1.trans hA131) hra (abs_nonneg _) (by positivity)
  have h1023 : (2 : ℝ) ^ 131 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have gtr : Fin64 (te * r) := mul_fin htef hrf (by
    rw [htev]; refine hAr.trans ?_; linarith only [h1023])
  have etr : |val (te * r) - A * val r| ≤ u * |A * val r| + η := by
    rw [mul_val gtr, htev]; exact roundAt_err _
  have htrb : |val (te * r)| ≤ 2 ^ 131 * (1 / 64) := by
    have := abs_le_of_sub etr
    have h2 : u * |A * val r| ≤ 1 / 2 * (2 ^ 131 * (1 / 128)) :=
      mul_le_mul (by rw [u_eq]; norm_num) hAr (abs_nonneg _) (by norm_num)
    have h3 : η ≤ 1 := η_le.trans (by norm_num)
    generalize u * |A * val r| = U at this h2
    generalize η = E at this h3
    linarith only [this, hAr, h2, h3]
  -- y = tr·b + te, rounded once
  have hyb : |val (te * r) * val b + val te| ≤ 2 ^ 131 * 2 := by
    refine (abs_add_le _ _).trans ?_
    have := pm htrb hpba
    linarith only [this, hteA]
  have gy : Fin64 (ExecFloat.Binary.fma (te * r) b te) := fma_fin gtr gb htef (by
    refine hyb.trans ?_; linarith only [h1023])
  have ey : |val (ExecFloat.Binary.fma (te * r) b te) - (val (te * r) * val b + A)| ≤
      u * |val (te * r) * val b + A| + η := by
    rw [fma_val gy, ← htev]; exact roundAt_err _
  have hη : η ≤ A / 2 ^ 200 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-160 : ℤ) / 2 ^ 200 := by norm_num
    have h2 : (2 : ℝ) ^ (-160 : ℤ) / 2 ^ 200 ≤ A / 2 ^ 200 := by gcongr
    exact this.trans h2
  -- against 2^x
  have hK : pqCoreF (BitVec.ofNat 64 w) r = ExecFloat.Binary.fma (te * r) b te := by
    unfold pqCoreF; dsimp only; rw [hTab, hScale]
  rw [hK]
  refine ⟨gy, ?_⟩
  set X := (k : ℝ) / 64 + val r with hXd
  have hX : X = (e : ℝ) + (j : ℝ) / 64 + val r := by
    have : (k : ℝ) = 64 * e + j := by rw [hke]; push_cast; ring
    rw [hXd, this]; ring
  set G := (2 : ℝ) ^ e * (2 : ℝ) ^ ((j : ℝ) / 64) with hGd
  have h2X : (2 : ℝ) ^ X = G * (1 + ((2 : ℝ) ^ val r - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hGd]; ring
  have hAG : |A - G| ≤ A / 2 ^ 53 := by
    rw [hAd, hGd, show v * 2 ^ e - 2 ^ e * (2 : ℝ) ^ ((j : ℝ) / 64) =
      (v - (2 : ℝ) ^ ((j : ℝ) / 64)) * 2 ^ e by ring, abs_mul, abs_of_pos h2e]
    calc |v - (2 : ℝ) ^ ((j : ℝ) / 64)| * 2 ^ e ≤ v / 2 ^ 53 * 2 ^ e :=
          mul_le_mul_of_nonneg_right htv h2e.le
      _ = v * 2 ^ e / 2 ^ 53 := by ring
  rw [h2X]
  exact pqTotal_real hA0 hη hAG (two_rpow_sub_one_128 hra) hra hpb hpba (pqEApprox hI hra) etr ey

/-! ## The reduction -/

set_option maxHeartbeats 1000000 in
/-- **The reduction** (as `Mathri.Pow.pw_red`). -/
private theorem pq_red {t : Binary64} (htf : Fin64 t) (hlo : -151 ≤ val t) (hhi : val t < 128) :
    ∃ k : ℤ, -9664 ≤ k ∧ k ≤ 8192 ∧
      Fin64 (t - (t + f64w wSH - f64w wSH)) ∧
      val (t - (t + f64w wSH - f64w wSH)) = val t - k / 64 ∧
      |val t - k / 64| ≤ 1 / 128 ∧
      (ExecFloat.Binary.toNatBits (t + f64w wSH) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  set T := val t with hTd
  obtain ⟨hSf, hSv⟩ := wSH_spec
  set SH : ℝ := 105553116266496 with hSHd
  -- s
  have hsf : Fin64 (t + f64w wSH) := add_fin htf hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ T + SH := by rw [hSHd]; linarith
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith)
  have hsv : val (t + f64w wSH) = Model.roundAt fmt (T + SH) := by
    rw [add_val hsf, hSv]
  -- the nearest multiple of 1/64
  set k0 : ℤ := ⌊64 * T + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * T + 1 / 2 := Int.floor_le _
  have hk0b : 64 * T + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -9665 < k0 := by
    have : (-9665 : ℝ) < k0 := by linarith
    exact_mod_cast this
  have hk0hi : k0 < 8193 := by
    have : (k0 : ℝ) < 8193 := by linarith
    exact_mod_cast this
  have hg : OnGrid (SH + k0 / 64) := by
    refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hnear := round_nearest hg (T + SH)
  have hgz : |SH + k0 / 64 - (T + SH)| ≤ 1 / 128 := by
    rw [show SH + k0 / 64 - (T + SH) = k0 / 64 - T by ring, abs_le]
    constructor <;> linarith
  rw [← hsv] at hnear
  have hs1 : |val (t + f64w wSH) - (T + SH)| ≤ 1 / 128 := hnear.trans hgz
  -- `s` is a multiple of `1/64`
  have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val (t + f64w wSH)| := by
    have := (abs_le.1 hs1).1
    have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
    rw [h46, abs_of_nonneg (by rw [hSHd] at this; linarith)]
    rw [hSHd] at this; linarith
  obtain ⟨n, hn⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (T + SH)) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hn
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (t + f64w wSH) = SH + k / 64 := by
    rw [hn, h64, hkd, hSHd]; push_cast; ring
  have hkX : |T - k / 64| ≤ 1 / 128 := by
    rw [hsk, show SH + k / 64 - (T + SH) = -(T - k / 64) by ring, abs_neg] at hs1
    exact hs1
  have hk1 : -9664 ≤ k := by
    have : (-9665 : ℝ) < k := by have := (abs_le.1 hkX).2; linarith
    have : (-9665 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8192 := by
    have : (k : ℝ) < 8193 := by have := (abs_le.1 hkX).1; linarith
    have : k < (8193 : ℤ) := by exact_mod_cast this
    omega
  -- kd = s - SH = k/64, exactly
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hkdf : Fin64 (t + f64w wSH - f64w wSH) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k / 64 - SH = (k : ℝ) / 64 by rw [hSHd]; ring]
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-9664 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 8192 := by exact_mod_cast hk2
      norm_num; linarith)
  have hkdv : val (t + f64w wSH - f64w wSH) = k / 64 := by
    have : val (t + f64w wSH) - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [this]; exact hkg), this]
  -- r = t - kd, exactly
  have hrg : OnGrid (T - k / 64) := Mathri.Exp.onGrid_sub_k64 (onGrid_val htf) k hkX
  have hrf : Fin64 (t - (t + f64w wSH - f64w wSH)) := sub_fin htf hkdf (by
    rw [hkdv]
    refine hkX.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hrv : val (t - (t + f64w wSH - f64w wSH)) = T - k / 64 := by
    rw [sub_exact hrf (by rw [hkdv]; exact hrg), hkdv]
  -- the low bits of s
  have hbits := toNatBits_mod_normal (t + f64w wSH) hsf (6755399441055744 + k) (-6)
    (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  refine ⟨k, hk1, hk2, hrf, hrv, hkX, ?_⟩
  rw [hbits]; ring

/-- **The exponential**: `E` within `2^-35·2^t` of `2^t` for `-151 ≤ t < 128`. -/
theorem pqE_spec {e1 e2 e3 : ℚ} (hI : PqEInst e1 e2 e3) {t : Binary64} (htf : Fin64 t)
    (hlo : -151 ≤ val t) (hhi : val t < 128) :
    Fin64 (pqE t) ∧ |val (pqE t) - (2 : ℝ) ^ val t| ≤ 1 / 2 ^ 35 * (2 : ℝ) ^ val t := by
  obtain ⟨k, hk1, hk2, hrf, hrv, hkX, hbits⟩ := pq_red htf hlo hhi
  have hT : val t = (k : ℝ) / 64 + val (t - (t + f64w wSH - f64w wSH)) := by rw [hrv]; ring
  have h := pqCore_spec hI (toNatBits_lt64 _) (by omega) (hk2.trans (by norm_num)) hbits hrf
    (by rw [hrv]; exact hkX)
  rw [← hT] at h
  exact h

end Mathri.Pow
