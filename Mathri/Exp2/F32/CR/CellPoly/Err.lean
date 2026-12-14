/-
The kernel of `mathri_exp2f_cr_cp` in any rounding mode `m` (`Mathri.Exp2.e2KerM`), against the
real value of its own polynomial: for a finite binary32 `x` with `2^-26 ≤ |x|` and
`-150 < x < 128`, the reduction is exact, `x = k/64 + r` with `k = ⌊64x⌋` or `⌈64x⌉`, and the result is
within `2^-51·Q` of

    Q = T[k mod 64]·2^⌊k/64⌋·(1 + P(r)),     P(r) = r·(c1 + r·(c2 + … + r·c5))

(`e2CPKer_spec`). No accuracy of `P` against `2^r - 1` is assumed: where `Q` lies is the subject
of the certificate (`Mathri.Exp2.F32.CR.CellPoly.Spec`).
-/
module

public import Mathri.Exp2.F32.AnyMode.Red
public import Mathri.Exp2.F32.AnyMode.Err
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The table and the coefficients of a program: `E2Inst` without the polynomial's accuracy. -/
structure CPInst (W : E2Words) (c1 c2 c3 c4 c5 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4 &&
    decodes W.wC5 c5) = true
  bnd : |c1| ≤ 7 / 10 ∧ |c2| ≤ 1 / 4 ∧ |c3| ≤ 1 / 16 ∧ |c4| ≤ 1 / 64 ∧ |c5| ≤ 1 / 512
  tab : e2TabOK W.T = true

/-- The table's entry `j`, as a real. -/
noncomputable def e2TabV (W : E2Words) (j : ℕ) : ℝ :=
  val (ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat : Binary64)

/-- The real result of the program at `x = k/64 + r`: `T[k mod 64]·2^⌊k/64⌋·(1 + P(r))`. -/
noncomputable def e2CPQ (W : E2Words) (c1 c2 c3 c4 c5 : ℚ) (k : ℤ) (r : ℝ) : ℝ :=
  e2TabV W (k % 64).toNat * (2 : ℝ) ^ (k / 64) * (1 + e2PolyR c1 c2 c3 c4 c5 r)

/-- The polynomial is small on `|r| ≤ 1/63`. -/
theorem e2PolyR_small {c1 c2 c3 c4 c5 r : ℝ} (hr : |r| ≤ 1 / 63) (hc1 : |c1| ≤ 7 / 10)
    (hc2 : |c2| ≤ 1 / 4) (hc3 : |c3| ≤ 1 / 16) (hc4 : |c4| ≤ 1 / 64) (hc5 : |c5| ≤ 1 / 512) :
    |e2PolyR c1 c2 c3 c4 c5 r| ≤ 1 / 88 := by
  unfold e2PolyR
  have hr0 := abs_nonneg r
  have b5 : |r * c5| ≤ 1 / 63 * (1 / 512) := by
    rw [abs_mul]; exact mul_le_mul hr hc5 (abs_nonneg _) (by norm_num)
  have b4 : |c4 + r * c5| ≤ 1 / 64 + 1 / 63 * (1 / 512) := (abs_add_le _ _).trans (add_le_add hc4 b5)
  have b4' : |r * (c4 + r * c5)| ≤ 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)) := by
    rw [abs_mul]; exact mul_le_mul hr b4 (abs_nonneg _) (by norm_num)
  have b3 := (abs_add_le c3 _).trans (add_le_add hc3 b4')
  have b3' : |r * (c3 + r * (c4 + r * c5))| ≤
      1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512))) := by
    rw [abs_mul]; exact mul_le_mul hr b3 (abs_nonneg _) (by norm_num)
  have b2 := (abs_add_le c2 _).trans (add_le_add hc2 b3')
  have b2' : |r * (c2 + r * (c3 + r * (c4 + r * c5)))| ≤
      1 / 63 * (1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)))) := by
    rw [abs_mul]; exact mul_le_mul hr b2 (abs_nonneg _) (by norm_num)
  have b1 := (abs_add_le c1 _).trans (add_le_add hc1 b2')
  rw [abs_mul]
  calc |r| * |c1 + r * (c2 + r * (c3 + r * (c4 + r * c5)))|
      ≤ 1 / 63 * (7 / 10 + 1 / 63 * (1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 *
          (1 / 512))))) := mul_le_mul hr b1 (abs_nonneg _) (by norm_num)
    _ ≤ 1 / 88 := by norm_num

/-- The last two operations in any mode against `A·(1 + P)`. -/
private theorem e2CPTotal_real {A P q tq y : ℝ} (hA : 0 < A) (hη : η ≤ A / 2 ^ 200)
    (hP : |P| ≤ 1 / 88) (hq : |q - P| ≤ 1 / 2 ^ 55)
    (etq : |tq - A * q| ≤ 2 * u * |A * q| + 2 * η) (ey : |y - (A + tq)| ≤ 2 * u * |A + tq| + 2 * η) :
    |y - A * (1 + P)| ≤ 1 / 2 ^ 51 * (A * (1 + P)) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at etq ey
  have hq1 : |q| ≤ 1 / 87 := by
    have := abs_le_of_sub hq; linarith only [this, hP]
  have hAq : |A * q| ≤ A * (1 / 87) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq1 hA.le
  have hη' : 2 * η ≤ A * (1 / 2 ^ 199) := by
    have : A / 2 ^ 200 = A * (1 / 2 ^ 200) := by ring
    linarith only [hη, this, hA]
  have htq : |tq| ≤ A * (1 / 86) := by
    have h1 := abs_le_of_sub etq
    have h2 : 1 / 2 ^ 52 * |A * q| ≤ 1 / 2 ^ 52 * (A * (1 / 87)) :=
      mul_le_mul_of_nonneg_left hAq (by norm_num)
    linarith only [h1, h2, hAq, hη', hA]
  have hAt : |A + tq| ≤ A * (1 + 1 / 86) := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hA]; linarith only [htq]
  have hqP : |A * q - A * P| ≤ A * (1 / 2 ^ 55) := by
    rw [← mul_sub, abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq hA.le
  have e : y - A * (1 + P) = (y - (A + tq)) + (tq - A * q) + (A * q - A * P) := by ring
  rw [e]
  have s1 : 1 / 2 ^ 52 * |A + tq| ≤ 1 / 2 ^ 52 * (A * (1 + 1 / 86)) :=
    mul_le_mul_of_nonneg_left hAt (by norm_num)
  have s2 : 1 / 2 ^ 52 * |A * q| ≤ 1 / 2 ^ 52 * (A * (1 / 87)) :=
    mul_le_mul_of_nonneg_left hAq (by norm_num)
  have hP1 : 1 - 1 / 88 ≤ 1 + P := by have := (abs_le.1 hP).1; linarith only [this]
  have s3 : 1 / 2 ^ 51 * (A * (1 - 1 / 88)) ≤ 1 / 2 ^ 51 * (A * (1 + P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP1 hA.le) (by norm_num)
  have hfin : 1 / 2 ^ 52 * (A * (1 + 1 / 86)) + A * (1 / 2 ^ 199) +
      (1 / 2 ^ 52 * (A * (1 / 87)) + A * (1 / 2 ^ 199)) + A * (1 / 2 ^ 55) ≤
      1 / 2 ^ 51 * (A * (1 - 1 / 88)) := by
    have : (1 / 2 ^ 52 * (1 + 1 / 86) + 1 / 2 ^ 199 + (1 / 2 ^ 52 * (1 / 87) + 1 / 2 ^ 199) +
        1 / 2 ^ 55 : ℝ) ≤ 1 / 2 ^ 51 * (1 - 1 / 88) := by norm_num
    have h := mul_le_mul_of_nonneg_left this hA.le
    linarith only [h]
  calc |y - (A + tq) + (tq - A * q) + (A * q - A * P)|
      ≤ |y - (A + tq)| + |tq - A * q| + |A * q - A * P| := by
        refine (abs_add_le _ _).trans ?_
        exact add_le_add_left (abs_add_le _ _) _ |>.trans (le_of_eq (by ring))
    _ ≤ 1 / 2 ^ 51 * (A * (1 + P)) := by linarith only [ey, etq, hqP, s1, s2, s3, hfin, hη']

set_option maxHeartbeats 4000000 in
/-- **The core in any mode**, against the real value of its polynomial: from a word `w` holding
`k` and a finite `r` with `|r| ≤ 1/63`, the result is within `2^-51·Q` of `Q`. -/
theorem e2CoreCP_spec (m : Mode) {W : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hI : CPInst W c1 c2 c3 c4 c5)
    {w : ℕ} (hw : w < 2 ^ 64) {k : ℤ} (hk1 : -10240 ≤ k) (hk2 : k ≤ 8320)
    (hbits : (w : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {r : Binary64} (hrf : Fin64 r) (hra : |val r| ≤ 1 / 63) :
    Fin64 (e2CoreM m W (BitVec.ofNat 64 w) r) ∧
      |val (e2CoreM m W (BitVec.ofNat 64 w) r) - e2CPQ W c1 c2 c3 c4 c5 k (val r)| ≤
        1 / 2 ^ 51 * e2CPQ W c1 c2 c3 c4 c5 k (val r) ∧
      (val r = 0 → val (e2CoreM m W (BitVec.ofNat 64 w) r) = e2CPQ W c1 c2 c3 c4 c5 k (val r)) := by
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
  obtain ⟨g1, e1, a1⟩ := rm_mul m hrf f5 hra b5 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_add m f4 g1 b4 a1 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_mul m hrf g2 hra a2 (by norm_num)
  obtain ⟨g4, e4, a4⟩ := rm_add m f3 g3 b3 a3 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rm_mul m hrf g4 hra a4 (by norm_num)
  obtain ⟨g6, e6, a6⟩ := rm_add m f2 g5 b2 a5 (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rm_mul m hrf g6 hra a6 (by norm_num)
  obtain ⟨g8, e8, a8⟩ := rm_add m f1 g7 b1 a7 (by norm_num)
  obtain ⟨g9, e9, -⟩ := rm_mul m hrf g8 hra a8 (by norm_num)
  have hpoly := e2PolyM_real hra b1 b2 b3 b4 b5 e1 e2 e3 e4 e5 e6 e7 e8 e9
  rw [v1, v2, v3, v4, v5] at hpoly
  set q := e2PolyM m W r with hqd
  have hqf : Fin64 q := g9
  set P := e2PolyR c1 c2 c3 c4 c5 (val r) with hPd
  have hP : |P| ≤ 1 / 88 := e2PolyR_small hra r1 r2 r3 r4 r5
  have hpoly' : |val q - P| ≤ 1 / 2 ^ 55 := hpoly
  have hqa : |val q| ≤ 1 / 87 := by
    have := abs_le_of_sub hpoly'; linarith only [this, hP]
  -- tq = te·q, y = te + tq
  have hAq : |A * val q| ≤ 2 ^ (131 : ℤ) := by
    rw [abs_mul, abs_of_pos hA0]
    calc A * |val q| ≤ 2 ^ (131 : ℤ) * 1 := mul_le_mul hA1 (hqa.trans (by norm_num))
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hAq' : |val te * val q| ≤ 2 ^ (1023 : ℤ) := by
    rw [htev]; exact hAq.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨htqf, etq⟩ := mulM_err m htef hqf hAq'
  rw [htev] at etq
  set tq := ExecFloat.Binary.mul te q m with htqd
  have htqa : |val tq| ≤ 2 ^ (133 : ℤ) := by
    have := abs_le_of_sub etq
    have h1 : 2 * u * |A * val q| ≤ 2 ^ (131 : ℤ) := by
      have hu1 : 2 * u ≤ 1 := by norm_num
      calc 2 * u * |A * val q| ≤ 1 * |A * val q| :=
            mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
        _ ≤ 2 ^ (131 : ℤ) := by rw [one_mul]; exact hAq
    have h2 : 2 * η ≤ 1 := by norm_num
    have : (2 : ℝ) ^ (131 : ℤ) + 2 ^ (131 : ℤ) + 1 ≤ 2 ^ (133 : ℤ) := by norm_num
    linarith
  obtain ⟨hyf, ey⟩ := addM_err m htef htqf (by
    rw [htev]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hA0]
    have : (2 : ℝ) ^ (131 : ℤ) + 2 ^ (133 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith)
  rw [htev] at ey
  have hη : η ≤ A / 2 ^ 200 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-160 : ℤ) / 2 ^ 200 := by norm_num
    have h2 : (2 : ℝ) ^ (-160 : ℤ) / 2 ^ 200 ≤ A / 2 ^ 200 := by gcongr
    exact this.trans h2
  have hK : e2CoreM m W (BitVec.ofNat 64 w) r = ExecFloat.Binary.add te tq m := by
    unfold e2CoreM; dsimp only; rw [hTab, hScale]
  -- Q = A·(1 + P)
  have hQ : e2CPQ W c1 c2 c3 c4 c5 k (val r) = A * (1 + P) := by
    have hkj : (k % 64).toNat = j := by omega
    have hke' : k / 64 = e := by omega
    unfold e2CPQ e2TabV
    rw [hkj, hke']
  -- at `r = 0` every step is exact: `q = 0`, `te·q = 0`, `y = te`
  have hexact : val r = 0 → val (ExecFloat.Binary.add te tq m) = A * (1 + P) := by
    intro h0
    have hq0 : val q = 0 := by
      have ee := (mulM_spec m hrf g8 (by rw [h0, zero_mul, abs_zero]; positivity)).2
      have hqe : q = ExecFloat.Binary.mul r _ m := rfl
      rw [hqe, ee, h0, zero_mul]; exact roundAtM_of_onGrid m onGrid_zero
    have htq0 : val tq = 0 := by
      have ee := (mulM_spec m htef hqf (by rw [hq0, mul_zero, abs_zero]; positivity)).2
      rw [ee, hq0, mul_zero]; exact roundAtM_of_onGrid m onGrid_zero
    have hP0 : P = 0 := by rw [hPd, h0]; simp [e2PolyR]
    have ee := (addM_spec m htef htqf (by
      rw [htq0, add_zero, htev, abs_of_pos hA0]
      exact hA1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))).2
    rw [ee, htq0, add_zero, htev, hP0, add_zero, mul_one]
    exact roundAtM_of_onGrid m (by rw [hAd, ← hscv]; exact hgr)
  rw [hK, hQ]
  exact ⟨hyf, e2CPTotal_real hA0 hη hP hpoly' etq ey, hexact⟩

/-- A binary32 at or above `2^-26` in magnitude, less a multiple of `1/64`, small: a binary64. -/
private theorem onGrid_red {x : Binary32} (hx : F32.Fin32 x) (hn : (2 : ℝ) ^ (-26 : ℤ) ≤ |F32.val x|)
    {k : ℤ} (hk : |F32.val x - k / 64| ≤ 1 / 64) : OnGrid (F32.val x - k / 64) := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-26) hn
  rw [show (-26 : ℤ) - 23 = -49 by norm_num] at hn
  have h49 : (2 : ℝ) ^ (-49 : ℤ) = 1 / 2 ^ 49 := by norm_num
  have e : F32.val x - k / 64 = ((n - k * 2 ^ 43 : ℤ) : ℝ) * 2 ^ (-49 : ℤ) := by
    rw [hn, h49]; push_cast; ring
  refine ⟨n - k * 2 ^ 43, -49, e, ?_, by norm_num⟩
  rw [e, h49, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 49)] at hk
  have : |((n - k * 2 ^ 43 : ℤ) : ℝ)| ≤ 2 ^ 43 := by
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 ^ 49)).2 hk
    rwa [show (1 / 64 : ℝ) / (1 / 2 ^ 49) = 2 ^ 43 by norm_num] at this
  have : |n - k * 2 ^ 43| ≤ 2 ^ 43 := by exact_mod_cast this
  omega

/-- **The kernel in any mode**, for `2^-26 ≤ |x|`: `x = k/64 + r` exactly with `|r| ≤ 1/64`, and
the result within `2^-51·Q` of `Q`, and equal to it at `r = 0`. -/
theorem e2CPKer_spec (m : Mode) {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : CPInst W c1 c2 c3 c4 c5)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 ≤ F32.val x) (hhi : F32.val x < 128)
    (hn : (2 : ℝ) ^ (-26 : ℤ) ≤ |F32.val x|) :
    ∃ k : ℤ, -9600 ≤ k ∧ k ≤ 8192 ∧ (k = ⌊64 * F32.val x⌋ ∨ k = ⌈64 * F32.val x⌉) ∧
      |F32.val x - k / 64| ≤ 1 / 64 ∧ Fin64 (e2KerM m W x) ∧
      |val (e2KerM m W x) - e2CPQ W c1 c2 c3 c4 c5 k (F32.val x - k / 64)| ≤
        1 / 2 ^ 51 * e2CPQ W c1 c2 c3 c4 c5 k (F32.val x - k / 64) ∧
      (F32.val x = k / 64 → val (e2KerM m W x) = e2CPQ W c1 c2 c3 c4 c5 k 0) := by
  obtain ⟨k, hk1, hk2, hrf, hra, _hrd, hbits, hkfc, hkX, hrv⟩ := e2RedM m hx hlo hhi
  rw [roundAtM_of_onGrid m (onGrid_red hx hn hkX)] at hrv
  set s := add64M m (extM m x) (f64w wSH)
  have hw : ExecFloat.Binary.toNatBits s < 2 ^ 64 := (ExecFloat.Binary.toModel s).toNatBits_lt_two_pow
  obtain ⟨hf, he, hz⟩ := e2CoreCP_spec m hI hw (by omega) (by omega) hbits hrf hra
  refine ⟨k, hk1, hk2, hkfc, hkX, ?_, ?_, fun h => ?_⟩
  · unfold e2KerM; exact hf
  · unfold e2KerM; rw [← hrv]; exact he
  · have h0 : F32.val x - k / 64 = 0 := by rw [h]; ring
    unfold e2KerM; rw [← h0, ← hrv]; exact hz (by rw [hrv, h0])

end Mathri.Exp2
