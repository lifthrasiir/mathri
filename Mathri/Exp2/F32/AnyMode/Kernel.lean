/-
The core of the binary32 `exp2` kernel in any rounding mode `m` (`e2CoreM`): from a word holding
`k` and a finite `r` with `|r| ≤ 1/63`, the result is within `2^-46·2^(k/64 + r)` of
`2^(k/64 + r)` (`e2CoreM_spec`), under the instance's obligations and `e2PolyOK63` for the wider
range of `r`.
-/
module

public import Mathri.Exp2.F32.AnyMode.Err
public import Mathri.Exp2.F32.AnyMode.Fn

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The last two operations in any mode, and the table's error, against `G·(1 + Q)`. -/
private theorem e2TotalM_real {A G Q q tq y ε : ℝ} (hA : 0 < A) (hη : η ≤ A / 2 ^ 200)
    (hAG : |A - G| ≤ A / 2 ^ 53) (hQ : |Q| ≤ 1 / 45) (hq : |q - Q| ≤ ε) (hε : ε ≤ 1 / 2 ^ 47)
    (etq : |tq - A * q| ≤ 2 * u * |A * q| + 2 * η) (ey : |y - (A + tq)| ≤ 2 * u * |A + tq| + 2 * η) :
    |y - G * (1 + Q)| ≤ 1 / 2 ^ 46 * (G * (1 + Q)) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at etq ey
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hq
  obtain ⟨hQ1, hQ2⟩ := abs_le.1 hQ
  have hq1 : |q| ≤ 1 / 44 := by have := abs_le_of_sub hq; linarith only [this, hQ, hε]
  have hAq : |A * q| ≤ A * (1 / 44) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq1 hA.le
  have hAε : A * ε ≤ A * (1 / 2 ^ 47) := mul_le_mul_of_nonneg_left hε hA.le
  have htq : |tq - A * Q| ≤ 1 / 2 ^ 52 * (A * (1 / 44)) + 2 * η + A * ε := by
    have h1 : |A * q - A * Q| ≤ A * ε := by
      rw [← mul_sub, abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq hA.le
    have e : tq - A * Q = (tq - A * q) + (A * q - A * Q) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 2 ^ 52 * |A * q| ≤ 1 / 2 ^ 52 * (A * (1 / 44)) :=
      mul_le_mul_of_nonneg_left hAq (by norm_num)
    linarith only [etq, h1, this]
  have hAQ : |A * Q| ≤ A * (1 / 45) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hQ hA.le
  have htqa : |tq| ≤ A * (1 / 44) := by
    have := abs_le_of_sub htq
    linarith only [this, hAQ, hη, hAε, hA]
  have hAt : |A + tq| ≤ A * (1 + 1 / 44) := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hA]; linarith only [htqa]
  have hy1 : |y - A * (1 + Q)| ≤ 1 / 2 ^ 52 * (A * (1 + 1 / 44)) + 2 * η +
      (1 / 2 ^ 52 * (A * (1 / 44)) + 2 * η + A * ε) := by
    have e : y - A * (1 + Q) = (y - (A + tq)) + (tq - A * Q) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 2 ^ 52 * |A + tq| ≤ 1 / 2 ^ 52 * (A * (1 + 1 / 44)) :=
      mul_le_mul_of_nonneg_left hAt (by norm_num)
    linarith only [ey, htq, this]
  have h1Q : |(A - G) * (1 + Q)| ≤ A / 2 ^ 53 * (1 + 1 / 45) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + Q)]
    exact mul_le_mul hAG (by linarith) (by linarith) (by positivity)
  have hG : A * (1 - 1 / 2 ^ 53) ≤ G := by have := (abs_le.1 hAG).2; linarith only [this]
  have hGQ : A * (1 - 1 / 2 ^ 53) * (1 - 1 / 45) ≤ G * (1 + Q) :=
    mul_le_mul hG (by linarith only [hQ1]) (by norm_num) (le_trans (by positivity) hG)
  have e : y - G * (1 + Q) = (y - A * (1 + Q)) + (A - G) * (1 + Q) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have hη' : 2 * η ≤ A * (1 / 2 ^ 199) := by
    have : A / 2 ^ 200 = A * (1 / 2 ^ 200) := by ring
    linarith only [hη, this, hA]
  have hGQ' : 1 / 2 ^ 46 * (A * (1 - 1 / 2 ^ 53) * (1 - 1 / 45)) ≤ 1 / 2 ^ 46 * (G * (1 + Q)) :=
    mul_le_mul_of_nonneg_left hGQ (by norm_num)
  have hfin : 1 / 2 ^ 52 * (A * (1 + 1 / 44)) + A * (1 / 2 ^ 199) +
      (1 / 2 ^ 52 * (A * (1 / 44)) + A * (1 / 2 ^ 199) + A * (1 / 2 ^ 47)) +
      A / 2 ^ 53 * (1 + 1 / 45) ≤ 1 / 2 ^ 46 * (A * (1 - 1 / 2 ^ 53) * (1 - 1 / 45)) := by
    have : (1 / 2 ^ 52 * (1 + 1 / 44) + 1 / 2 ^ 199 + (1 / 2 ^ 52 * (1 / 44) + 1 / 2 ^ 199 +
        1 / 2 ^ 47) + 1 / 2 ^ 53 * (1 + 1 / 45) : ℝ) ≤
        1 / 2 ^ 46 * ((1 - 1 / 2 ^ 53) * (1 - 1 / 45)) := by norm_num
    have h := mul_le_mul_of_nonneg_left this hA.le
    linarith only [h]
  linarith only [hy1, h1Q, hη', hAε, hfin, hGQ']

set_option maxHeartbeats 4000000 in
/-- **The core in any mode**: from a word `w` holding `k` and a finite `r` with `|r| ≤ 1/63`, the
result is within `2^-46·2^(k/64 + r)` of `2^(k/64 + r)`. -/
theorem e2CoreM_spec (m : Mode) {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    {w : ℕ} (hw : w < 2 ^ 64) {k : ℤ} (hk1 : -10240 ≤ k) (hk2 : k ≤ 8320)
    (hbits : (w : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {r : Binary64} (hrf : Fin64 r) (hra : |val r| ≤ 1 / 63) :
    Fin64 (e2CoreM m W (BitVec.ofNat 64 w) r) ∧
      |val (e2CoreM m W (BitVec.ofNat 64 w) r) - (2 : ℝ) ^ ((k : ℝ) / 64 + val r)| ≤
        1 / 2 ^ 46 * (2 : ℝ) ^ ((k : ℝ) / 64 + val r) := by
  obtain ⟨e, hke, he1, he2, hsc, hj⟩ := e2_bits w hw k hk1 hk2 hbits
  set j := w % 64 with hjd
  have hj64 : j < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hTl, hT⟩ := e2Tab_spec hI.tab
  obtain ⟨htf, ht1, ht2, htv⟩ := hT j hj64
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
  have happrox := e2Approx63 hP hra
  rw [v1, v2, v3, v4, v5] at hpoly
  set q := e2PolyM m W r with hqd
  have hqf : Fin64 q := g9
  have hQ := two_rpow_sub_one_le63 hra
  have hq : |val q - ((2 : ℝ) ^ val r - 1)| ≤ 1 / 2 ^ 55 + (((1 / 2 ^ 50 : ℚ) : ℝ) + 1 / 2 ^ 48) := by
    have e : val q - ((2 : ℝ) ^ val r - 1) =
        (val q - e2PolyR c1 c2 c3 c4 c5 (val r)) +
          (e2PolyR c1 c2 c3 c4 c5 (val r) - ((2 : ℝ) ^ val r - 1)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add hpoly happrox)
  have hε : 1 / 2 ^ 55 + (((1 / 2 ^ 50 : ℚ) : ℝ) + 1 / 2 ^ 48) ≤ 1 / 2 ^ 47 := by norm_num
  have hqa : |val q| ≤ 1 / 44 := by
    have := abs_le_of_sub hq; linarith only [this, hQ, hε]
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
  -- against 2^x
  have hK : e2CoreM m W (BitVec.ofNat 64 w) r = ExecFloat.Binary.add te tq m := by
    unfold e2CoreM; dsimp only; rw [hTab, hScale]
  rw [hK]
  refine ⟨hyf, ?_⟩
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
  exact e2TotalM_real hA0 hη hAG hQ hq hε etq ey

end Mathri.Exp2
