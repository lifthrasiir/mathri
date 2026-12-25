/-
The core of the binary32 `exp2` kernel of the correctly rounded programs with FMA
(`mathri_exp2f_cr`, `mathri_expf_cr`, `mathri_exp10f_cr` on targets with FMA; docs/cellpoly.md):
the table and the coefficients of `Mathri.Exp2.e2CoreM`, with Horner's scheme one FMA per step and
the last step one FMA, the product `te·r` taken off the chain of the polynomial,

    tr = te·r
    h  = fma(r, fma(r, fma(r, fma(r, c5, c4), c3), c2), c1)
    y  = fma(tr, h, te)

In any rounding mode `m` (`e2CoreCPFmaM`), from a word holding `k` and a finite `r` with
`|r| ≤ 1/63`, the result is within `2^-51·Q` of `Q = T[k mod 64]·2^⌊k/64⌋·(1 + P(r))`, and equal
to it at `r = 0` (`e2CoreCPFma_spec`): the bound of the FMA-free `Mathri.Exp2.e2CoreCP_spec`, so
the proofs of the programs carry over.
-/
module

public import Mathri.Exp2.F32.CR.Err
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The core with FMA, in a context `[sb, r, …]`. -/
def e2CoreCPFmaIR (W : E2Words) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .f64 :=
  -- te: context [sb, r, …]
  .note (.rem "te = 2^(k/64) = T[k mod 64] * 2^floor(k/64), k being the low bits of sb.") <|
  .let_ "te" (.mul64 (.ofBits64 (.table "" W.T (.trunc (v# 0))))
      (.ofBits64 (.iadd (.shl (.shr (v# 0) 6) 52) (.word wBias))))
  -- tr: context [te, sb, r, …]
  (.let_ "tr" (.mul64 (v# 0) (v# 2))
    -- y: context [tr, te, sb, r, …]
    (.note (.rem "y = te + te*r*h(r), h(r) = c1 + c2*r + ... + c5*r^4 by Horner with FMA.") <|
      .fma64 (v# 0)
      (.fma64 (v# 3) (.fma64 (v# 3) (.fma64 (v# 3) (.fma64 (v# 3) (.f64 W.wC5) (.f64 W.wC4))
        (.f64 W.wC3)) (.f64 W.wC2)) (.f64 W.wC1))
      (v# 1)))

section
variable (m : Mode)

/-- `h ≈ P(r)/r` with FMA in the mode `m`. -/
def e2HornerFmaM (W : E2Words) (r : Binary64) : Binary64 :=
  fma64M m r (fma64M m r (fma64M m r (fma64M m r (f64w W.wC5) (f64w W.wC4)) (f64w W.wC3))
    (f64w W.wC2)) (f64w W.wC1)

/-- The core with FMA in the mode `m`. -/
def e2CoreCPFmaM (W : E2Words) (sb : BitVec 64) (r : Binary64) : Binary64 :=
  let te := mul64M m (e2TabF W sb) (e2ScaleF sb)
  fma64M m (mul64M m te r) (e2HornerFmaM m W r) te

end

theorem e2CoreCPFmaIR_evalM (m : Mode) (W : E2Words) (pool : Nat → Binary32) {Γ : List Ty}
    (sb : BitVec 64) (r : Binary64) (ρ : Env Γ) :
    (e2CoreCPFmaIR W).evalM m pool (.cons sb (.cons r ρ)) = e2CoreCPFmaM m W sb r := by
  simp only [e2CoreCPFmaIR, Exp.evalM, Env.get]
  rfl

/-- One FMA in the mode `m` up to `2^1023`: finite, the rounding of the exact result. -/
private theorem fmaM_val (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

/-- One FMA in the mode `m` up to `2^1023`: finite, within `2u·|z| + 2η`. -/
private theorem fmaM_err' (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (hc : Fin64 c) (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        2 * u * |val a * val b + val c| + 2 * η := by
  obtain ⟨h1, h2⟩ := fmaM_val m ha hb hc hr
  exact ⟨h1, by rw [h2]; exact roundAtM_err m _⟩

/-- One step `a ≈ c + r·b` of Horner's scheme with FMA, `b` within `e` of `B` (`|B| ≤ Bm`). -/
private theorem fma_step {U H r b B c a R e Bm Cm : ℝ} (hU : 0 ≤ U) (hr : |r| ≤ R) (hb : |b - B| ≤ e)
    (_hB : |B| ≤ Bm) (hc : |c + r * B| ≤ Cm) (ha : |a - (r * b + c)| ≤ U * |r * b + c| + H) :
    |a - (c + r * B)| ≤ R * e + U * (Cm + R * e) + H := by
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have h1 : |r * b - r * B| ≤ R * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hr hb (abs_nonneg _) hR
  have h2 : |r * b + c| ≤ Cm + R * e := by
    have e' : r * b + c = (c + r * B) + (r * b - r * B) := by ring
    rw [e']; exact (abs_add_le _ _).trans (by linarith only [hc, h1])
  have h3 : U * |r * b + c| ≤ U * (Cm + R * e) := mul_le_mul_of_nonneg_left h2 hU
  have e' : a - (c + r * B) = (a - (r * b + c)) + (r * b - r * B) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [ha, h1, h3]

/-- The rounding error of Horner's scheme with FMA in any mode, on `|r| ≤ 1/63`: within `2^-52`
of `P1 = c1 + r·(c2 + r·(c3 + r·(c4 + r·c5)))`, which is at most `0.705`. -/
theorem e2HornerFma_real {r c1 c2 c3 c4 c5 f4 f3 f2 h : ℝ}
    (hr : |r| ≤ 1 / 63) (hc1 : |c1| ≤ 7 / 10) (hc2 : |c2| ≤ 1 / 4) (hc3 : |c3| ≤ 1 / 16)
    (hc4 : |c4| ≤ 1 / 64) (hc5 : |c5| ≤ 1 / 512)
    (e4 : |f4 - (r * c5 + c4)| ≤ 2 * u * |r * c5 + c4| + 2 * η)
    (e3 : |f3 - (r * f4 + c3)| ≤ 2 * u * |r * f4 + c3| + 2 * η)
    (e2 : |f2 - (r * f3 + c2)| ≤ 2 * u * |r * f3 + c2| + 2 * η)
    (e1 : |h - (r * f2 + c1)| ≤ 2 * u * |r * f2 + c1| + 2 * η) :
    |h - (c1 + r * (c2 + r * (c3 + r * (c4 + r * c5))))| ≤ 1 / 2 ^ 52 ∧
      |c1 + r * (c2 + r * (c3 + r * (c4 + r * c5)))| ≤ 705 / 1000 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  have hη0 : (0 : ℝ) ≤ 2 * η := by positivity
  rw [hu] at e4 e3 e2 e1
  have hU' : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  set P4 := c4 + r * c5 with hP4
  set P3 := c3 + r * P4 with hP3
  set P2 := c2 + r * P3 with hP2
  set P1 := c1 + r * P2 with hP1
  have b5 : |r * c5| ≤ 1 / 63 * (1 / 512) := pm hr hc5
  have b4 : |P4| ≤ 1 / 64 + 1 / 63 * (1 / 512) := (abs_add_le _ _).trans (by linarith only [hc4, b5])
  have b4' : |r * P4| ≤ 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)) := pm hr b4
  have b3 : |P3| ≤ 1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)) :=
    (abs_add_le _ _).trans (by linarith only [hc3, b4'])
  have b3' : |r * P3| ≤ 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512))) := pm hr b3
  have b2 : |P2| ≤ 1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512))) :=
    (abs_add_le _ _).trans (by linarith only [hc2, b3'])
  have b2' : |r * P2| ≤ 1 / 63 * (1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)))) :=
    pm hr b2
  have b1 : |P1| ≤ 7 / 10 + 1 / 63 * (1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)))) :=
    (abs_add_le _ _).trans (by linarith only [hc1, b2'])
  have s4 : |f4 - P4| ≤ 1 / 2 ^ 52 * (1 / 64 + 1 / 63 * (1 / 512)) + 2 * η := by
    rw [hP4, show c4 + r * c5 = r * c5 + c4 by ring]
    have := mul_le_mul_of_nonneg_left (show |r * c5 + c4| ≤ 1 / 64 + 1 / 63 * (1 / 512) by
      rw [show r * c5 + c4 = c4 + r * c5 by ring]; exact b4) hU'
    linarith only [e4, this]
  have s3 := fma_step hU' hr s4 b4 b3 e3
  have s2 := fma_step hU' hr s3 b3 b2 e2
  have s1 := fma_step hU' hr s2 b2 b1 e1
  refine ⟨s1.trans ?_, b1.trans (by norm_num)⟩
  generalize 2 * η = H at hH hη0 ⊢
  norm_num
  linarith only [hH, hη0]

/-- The last two operations in any mode against `A·(1 + P)`, `P = r·P1`. -/
private theorem e2CPFmaTotal_real {A r P1 h tr y : ℝ} (hA : 0 < A) (hη : η ≤ A / 2 ^ 200)
    (hr : |r| ≤ 1 / 63) (hP1 : |P1| ≤ 705 / 1000) (hP : |r * P1| ≤ 1 / 88)
    (hh : |h - P1| ≤ 1 / 2 ^ 52)
    (etr : |tr - A * r| ≤ 2 * u * |A * r| + 2 * η)
    (ey : |y - (tr * h + A)| ≤ 2 * u * |tr * h + A| + 2 * η) :
    |y - A * (1 + r * P1)| ≤ 1 / 2 ^ 51 * (A * (1 + r * P1)) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at etr ey
  have hη' : 2 * η ≤ A * (1 / 2 ^ 199) := by
    have : A / 2 ^ 200 = A * (1 / 2 ^ 200) := by ring
    linarith only [hη, this, hA]
  have hAr : |A * r| ≤ A * (1 / 63) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hr hA.le
  -- tr against A·r
  have htr : |tr - A * r| ≤ 1 / 2 ^ 52 * (A * (1 / 63)) + A * (1 / 2 ^ 199) := by
    have := mul_le_mul_of_nonneg_left hAr (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [etr, this, hη']
  have htra : |tr| ≤ A * (1 / 62) := by
    have h1 := abs_sub_abs_le_abs_sub tr (A * r)
    have : 1 / 2 ^ 52 * (A * (1 / 63)) + A * (1 / 2 ^ 199) ≤ A * (1 / 62 - 1 / 63) := by
      have : (1 / 2 ^ 52 * (1 / 63) + 1 / 2 ^ 199 : ℝ) ≤ 1 / 62 - 1 / 63 := by norm_num
      nlinarith only [this, hA]
    linarith only [h1, htr, hAr, this]
  have hha : |h| ≤ 706 / 1000 := by
    have := abs_sub_abs_le_abs_sub h P1
    have : (1 : ℝ) / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    linarith
  -- tr·h against A·r·P1
  have hd : |tr * h - A * (r * P1)| ≤ A * (1 / 62) * (1 / 2 ^ 52) +
      (1 / 2 ^ 52 * (A * (1 / 63)) + A * (1 / 2 ^ 199)) * (705 / 1000) := by
    have e : tr * h - A * (r * P1) = tr * (h - P1) + (tr - A * r) * P1 := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul htra hh (abs_nonneg _) (by positivity)
    · rw [abs_mul]; exact mul_le_mul htr hP1 (abs_nonneg _) (by positivity)
  have hthA : |tr * h + A| ≤ A * (1 + 1 / 87) := by
    have : |tr * h| ≤ A * (1 / 62) * (706 / 1000) := by
      rw [abs_mul]; exact mul_le_mul htra hha (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hA]
    have : A * (1 / 62) * (706 / 1000) ≤ A * (1 / 87) := by nlinarith only [hA]
    linarith
  have hP1' : 1 - 1 / 88 ≤ 1 + r * P1 := by have := (abs_le.1 hP).1; linarith only [this]
  have s3 : 1 / 2 ^ 51 * (A * (1 - 1 / 88)) ≤ 1 / 2 ^ 51 * (A * (1 + r * P1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP1' hA.le) (by norm_num)
  have s1 : 1 / 2 ^ 52 * |tr * h + A| ≤ 1 / 2 ^ 52 * (A * (1 + 1 / 87)) :=
    mul_le_mul_of_nonneg_left hthA (by norm_num)
  have hfin : 1 / 2 ^ 52 * (A * (1 + 1 / 87)) + A * (1 / 2 ^ 199) +
      (A * (1 / 62) * (1 / 2 ^ 52) + (1 / 2 ^ 52 * (A * (1 / 63)) + A * (1 / 2 ^ 199)) *
        (705 / 1000)) ≤ 1 / 2 ^ 51 * (A * (1 - 1 / 88)) := by
    have : (1 / 2 ^ 52 * (1 + 1 / 87) + 1 / 2 ^ 199 + ((1 / 62) * (1 / 2 ^ 52) +
        (1 / 2 ^ 52 * (1 / 63) + 1 / 2 ^ 199) * (705 / 1000)) : ℝ) ≤
        1 / 2 ^ 51 * (1 - 1 / 88) := by norm_num
    have h := mul_le_mul_of_nonneg_left this hA.le
    linarith only [h]
  have e : y - A * (1 + r * P1) = (y - (tr * h + A)) + (tr * h - A * (r * P1)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ey, hd, s1, s3, hfin, hη']

set_option maxHeartbeats 4000000 in
/-- **The core with FMA in any mode**, against the real value of its polynomial: from a word `w`
holding `k` and a finite `r` with `|r| ≤ 1/63`, the result is within `2^-51·Q` of `Q`, and equal to
it at `r = 0`. -/
theorem e2CoreCPFma_spec (m : Mode) {W : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hI : CPInst W c1 c2 c3 c4 c5)
    {w : ℕ} (hw : w < 2 ^ 64) {k : ℤ} (hk1 : -10240 ≤ k) (hk2 : k ≤ 8320)
    (hbits : (w : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {r : Binary64} (hrf : Fin64 r) (hra : |val r| ≤ 1 / 63) :
    Fin64 (e2CoreCPFmaM m W (BitVec.ofNat 64 w) r) ∧
      |val (e2CoreCPFmaM m W (BitVec.ofNat 64 w) r) - e2CPQ W c1 c2 c3 c4 c5 k (val r)| ≤
        1 / 2 ^ 51 * e2CPQ W c1 c2 c3 c4 c5 k (val r) ∧
      (val r = 0 → val (e2CoreCPFmaM m W (BitVec.ofNat 64 w) r) =
        e2CPQ W c1 c2 c3 c4 c5 k (val r)) := by
  obtain ⟨e, hke, he1, he2, hsc, hj⟩ := e2_bits w hw k hk1 hk2 hbits
  set j := w % 64 with hjd
  have hj64 : j < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hTl, hT⟩ := e2Tab_spec hI.tab
  obtain ⟨htf, ht1, ht2, -⟩ := hT j hj64
  set t : Binary64 := ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat with htd
  set v := val t with hvd
  have hTab : e2TabF W (BitVec.ofNat 64 w) = t := by
    unfold e2TabF; rw [hTl, hj]
  obtain ⟨hscf, hscv⟩ := e2Scale_spec e he1 he2
  have hScale : e2ScaleF (BitVec.ofNat 64 w) =
      (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) := by
    unfold e2ScaleF; rw [hsc]
  -- te = t·2^e, exactly in any mode
  have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have h2e1 : (2 : ℝ) ^ e ≤ 2 ^ (130 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
  have h2e0 : (2 : ℝ) ^ (-160 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he1
  set sc : Binary64 := ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) with hscd
  have hgr : OnGrid (val t * val sc) := by
    rw [hscv]
    exact onGrid_mul_pow (onGrid_val htf) (by rw [abs_of_pos (by linarith)]; exact ht1) he1
  obtain ⟨htef, htev0⟩ := mulM_exact m htf hscf (by
    rw [hscv, abs_mul, abs_of_pos h2e, abs_of_pos (by linarith)]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num) hgr
  set te := ExecFloat.Binary.mul t sc m with hted
  have htev : val te = v * 2 ^ e := by rw [htev0, hscv]
  set A := v * 2 ^ e with hAd
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 2 ^ (131 : ℤ) := by
    rw [hAd]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ = 2 ^ (131 : ℤ) := by norm_num
  have hA2 : 2 ^ (-160 : ℤ) ≤ A := by
    rw [hAd]; calc (2 : ℝ) ^ (-160 : ℤ) = 1 * 2 ^ (-160 : ℤ) := by ring
      _ ≤ v * 2 ^ e := mul_le_mul ht1 h2e0 (by positivity) (by linarith)
  -- the polynomial
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  have r1 : |(c1 : ℝ)| ≤ 7 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have r5 : |(c5 : ℝ)| ≤ 1 / 512 := by
    have := (Rat.cast_le (K := ℝ)).2 hc5; push_cast at this; exact this
  have b1 : |val (f64w W.wC1)| ≤ 7 / 10 := by rw [v1]; exact r1
  have b2 : |val (f64w W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (f64w W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (f64w W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  have b5 : |val (f64w W.wC5)| ≤ 1 / 512 := by rw [v5]; exact r5
  obtain ⟨g4, e4, a4⟩ := rm_fma m hrf f5 f4 hra b5 b4 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_fma m hrf g4 f3 hra a4 b3 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_fma m hrf g3 f2 hra a3 b2 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rm_fma m hrf g2 f1 hra a2 b1 (by norm_num)
  obtain ⟨hh, hP1⟩ := e2HornerFma_real hra b1 b2 b3 b4 b5 e4 e3 e2 e1
  rw [v1, v2, v3, v4, v5] at hh hP1
  set h := e2HornerFmaM m W r with hhd
  have hhf : Fin64 h := g1
  replace hh : |val h - (c1 + val r * (c2 + val r * (c3 + val r * (c4 + val r * c5))))| ≤
      1 / 2 ^ 52 := hh
  set P := e2PolyR c1 c2 c3 c4 c5 (val r) with hPd
  have hPe : P = val r * (c1 + val r * (c2 + val r * (c3 + val r * (c4 + val r * c5)))) := rfl
  have hP : |P| ≤ 1 / 88 := e2PolyR_small hra r1 r2 r3 r4 r5
  have hha : |val h| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val h)
      (c1 + val r * (c2 + val r * (c3 + val r * (c4 + val r * c5))))
    have : (1 : ℝ) / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    linarith
  -- tr = te·r
  have hAr : |val te * val r| ≤ 2 ^ (1023 : ℤ) := by
    rw [htev, abs_mul, abs_of_pos hA0]
    calc A * |val r| ≤ 2 ^ (131 : ℤ) * 1 := mul_le_mul hA1 (hra.trans (by norm_num))
          (abs_nonneg _) (by positivity)
      _ ≤ _ := by norm_num
  obtain ⟨htrf, etr⟩ := mulM_err m htef hrf hAr
  rw [htev] at etr
  set tr := ExecFloat.Binary.mul te r m with htrd
  have htra : |val tr| ≤ 2 ^ (133 : ℤ) := by
    have := abs_le_of_sub etr
    have hAr' : |A * val r| ≤ 2 ^ (131 : ℤ) := by
      rw [abs_mul, abs_of_pos hA0]
      calc A * |val r| ≤ 2 ^ (131 : ℤ) * 1 := mul_le_mul hA1 (hra.trans (by norm_num))
            (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h1 : 2 * u * |A * val r| ≤ 2 ^ (131 : ℤ) := by
      have hu1 : 2 * u ≤ 1 := by norm_num
      calc 2 * u * |A * val r| ≤ 1 * |A * val r| :=
            mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
        _ ≤ 2 ^ (131 : ℤ) := by rw [one_mul]; exact hAr'
    have h2 : 2 * η ≤ 1 := by norm_num
    have : (2 : ℝ) ^ (131 : ℤ) + 2 ^ (131 : ℤ) + 1 ≤ 2 ^ (133 : ℤ) := by norm_num
    linarith
  -- y = fma(tr, h, te)
  obtain ⟨hyf, ey⟩ := fmaM_err' m htrf hhf htef (by
    rw [htev]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hA0]
    have : |val tr| * |val h| ≤ 2 ^ (133 : ℤ) * 1 :=
      mul_le_mul htra hha (abs_nonneg _) (by positivity)
    have : (2 : ℝ) ^ (133 : ℤ) * 1 + 2 ^ (131 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith)
  rw [htev] at ey
  have hη : η ≤ A / 2 ^ 200 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-160 : ℤ) / 2 ^ 200 := by norm_num
    have h2 : (2 : ℝ) ^ (-160 : ℤ) / 2 ^ 200 ≤ A / 2 ^ 200 := by gcongr
    exact this.trans h2
  have hK : e2CoreCPFmaM m W (BitVec.ofNat 64 w) r = ExecFloat.Binary.fma tr h te m := by
    unfold e2CoreCPFmaM; dsimp only; rw [hTab, hScale]
  -- Q = A·(1 + P)
  have hQ : e2CPQ W c1 c2 c3 c4 c5 k (val r) = A * (1 + P) := by
    have hkj : (k % 64).toNat = j := by omega
    have hke' : k / 64 = e := by omega
    unfold e2CPQ e2TabV
    rw [hkj, hke']
  -- at `r = 0` every step is exact: `tr = 0`, `y = te`
  have hexact : val r = 0 → val (ExecFloat.Binary.fma tr h te m) = A * (1 + P) := by
    intro h0
    have htr0 : val tr = 0 := by
      have ee := (mulM_spec m htef hrf (by rw [h0, mul_zero, abs_zero]; positivity)).2
      rw [ee, h0, mul_zero]; exact roundAtM_of_onGrid m onGrid_zero
    have hP0 : P = 0 := by rw [hPd, h0]; simp [e2PolyR]
    have ee := (fmaM_val m htrf hhf htef (by
      rw [htr0, zero_mul, zero_add, htev, abs_of_pos hA0]
      exact hA1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))).2
    rw [ee, htr0, zero_mul, zero_add, htev, hP0, add_zero, mul_one]
    exact roundAtM_of_onGrid m (by rw [hAd, ← hscv]; exact hgr)
  rw [hK, hQ]
  refine ⟨hyf, ?_, hexact⟩
  rw [hPe]
  rw [hPe] at hP
  exact e2CPFmaTotal_real hA0 hη hra hP1 hP hh etr ey

/-! ## The kernel of `mathri_exp2f_cr` with FMA -/

/-- The kernel with the core of FMA, in the context `[ux, x]`: the reduction of `e2KerIR`. -/
def e2KerCPFmaIR (W : E2Words) : Exp [.u32, .f32] .f64 :=
  -- xd, s, r, sb
  .note (.rem "Reduction: adding the big constant SH rounds x to a multiple") <|
  .note (.rem "of 1/64 (s), whose low word bits are k; r = x - k/64.") <|
  .let_ "xd" (.ext (v# 1))
  (.let_ "s" (.add64 (v# 0) (.f64 wSH))
  (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
  (.let_ "sb" (.bits64 (v# 1)) (e2CoreCPFmaIR W))))

/-- The kernel with the core of FMA in the mode `m`. -/
def e2KerCPFmaM (m : Mode) (W : E2Words) (x : Binary32) : Binary64 :=
  let xd := extM m x
  let s := add64M m xd (f64w wSH)
  let r := sub64M m xd (sub64M m s (f64w wSH))
  e2CoreCPFmaM m W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

theorem e2KerCPFmaIR_evalM (m : Mode) (W : E2Words) (ux : BitVec 32) (x : Binary32) :
    (e2KerCPFmaIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2KerCPFmaM m W x := by
  simp only [e2KerCPFmaIR, Exp.evalM, Env.get, e2CoreCPFmaIR_evalM]
  rfl

theorem e2KerIR_evalM_cp (m : Mode) (W : E2Words) (ux : BitVec 32) (x : Binary32) :
    (e2KerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2KerM m W x := by
  simp only [e2KerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

/-- **The kernel of FMA in any mode**, for `2^-26 ≤ |x|`: as `Mathri.Exp2.e2CPKer_spec`. -/
theorem e2CPKerFma_spec (m : Mode) {W : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hI : CPInst W c1 c2 c3 c4 c5)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 ≤ F32.val x) (hhi : F32.val x < 128)
    (hn : (2 : ℝ) ^ (-26 : ℤ) ≤ |F32.val x|) :
    ∃ k : ℤ, -9600 ≤ k ∧ k ≤ 8192 ∧ (k = ⌊64 * F32.val x⌋ ∨ k = ⌈64 * F32.val x⌉) ∧
      |F32.val x - k / 64| ≤ 1 / 64 ∧ Fin64 (e2KerCPFmaM m W x) ∧
      |val (e2KerCPFmaM m W x) - e2CPQ W c1 c2 c3 c4 c5 k (F32.val x - k / 64)| ≤
        1 / 2 ^ 51 * e2CPQ W c1 c2 c3 c4 c5 k (F32.val x - k / 64) ∧
      (F32.val x = k / 64 → val (e2KerCPFmaM m W x) = e2CPQ W c1 c2 c3 c4 c5 k 0) := by
  obtain ⟨k, hk1, hk2, hrf, hra, _hrd, hbits, hkfc, hkX, hrv⟩ := e2RedM m hx hlo hhi
  rw [roundAtM_of_onGrid m (onGrid_red hx hn hkX)] at hrv
  set s := add64M m (extM m x) (f64w wSH)
  have hw : ExecFloat.Binary.toNatBits s < 2 ^ 64 := (ExecFloat.Binary.toModel s).toNatBits_lt_two_pow
  obtain ⟨hf, he, hz⟩ := e2CoreCPFma_spec m hI hw (by omega) (by omega) hbits hrf hra
  refine ⟨k, hk1, hk2, hkfc, hkX, ?_, ?_, fun h => ?_⟩
  · unfold e2KerCPFmaM; exact hf
  · unfold e2KerCPFmaM; rw [← hrv]; exact he
  · have h0 : F32.val x - k / 64 = 0 := by rw [h]; ring
    unfold e2KerCPFmaM; rw [← h0, ← hrv]; exact hz (by rw [hrv, h0])

end Mathri.Exp2
