/-
The core of the short FMA-free binary32 `exp2` (`e2nCoreM`) in any rounding mode `m`: from a
word holding `k` and a finite `r` with `|r| ≤ 1/127`, the result is within
`240·2^-33·2^(k/128 + r)` of `2^(k/128 + r)` (`e2nCoreM_spec`), under the obligations of an
instance (`E2nInst`): the coefficient words, the table against 128th powers (`e2nTabOK`) and the
polynomial (`e2nPolyOK`).
-/
module

public import Mathri.Exp2.F32.P0.NoFma.Poly
public import Mathri.Exp2.F32.P0.NoFma.Red
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Each of the 128 entries is a binary64 `v` in `[1, 2)` with `(v·(1 ∓ 2^-53))^128` around
`2^j`. -/
def e2nTabOK (T : List (BitVec 64)) : Bool :=
  T.length == 128 && (List.range 128).all fun j =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) with
    | some v => decide (1 ≤ v) && decide (v < 2) && decide ((v * (1 - 1 / 2 ^ 53)) ^ 128 ≤ 2 ^ j) &&
        decide ((2 : ℚ) ^ j ≤ (v * (1 + 1 / 2 ^ 53)) ^ 128)
    | none => false

set_option maxRecDepth 10000 in
theorem e2nTab_spec {T : List (BitVec 64)} (h : e2nTabOK T = true) :
    T.length = 128 ∧ ∀ j < 128,
      Fin64 (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) ∧
      1 ≤ val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) < 2 ∧
      |val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) - (2 : ℝ) ^ ((j : ℝ) / 128)| ≤
        val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) / 2 ^ 53 := by
  unfold e2nTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have hj' := h.2 j hj
  generalize hv : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64)
    = o at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hj'
    have hf : Fin64 (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some
        (value := ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64)) hv
    have hval : val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64) = v :=
      ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    rw [hval]
    have h1' : (1 : ℝ) ≤ v := by exact_mod_cast h1
    refine ⟨hf, h1', by exact_mod_cast h2, ?_⟩
    have h3' : ((v : ℝ) * (1 - 1 / 2 ^ 53)) ^ 128 ≤ 2 ^ j := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    have h4' : (2 : ℝ) ^ j ≤ ((v : ℝ) * (1 + 1 / 2 ^ 53)) ^ 128 := by
      have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := 128) (by norm_num)
      (by positivity) h3' h4'
    push_cast at l r
    rw [abs_le]; constructor <;> linarith

/-- The obligations of an instance, with the values `c1`, `c2` of the coefficient words. -/
structure E2nInst (W : E2nWords) (c1 c2 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2) = true
  bnd : |c1| ≤ 7 / 10 ∧ |c2| ≤ 1 / 4
  tab : e2nTabOK W.T = true
  poly : e2nPolyOK c1 c2 (1 / 2 ^ 60) = true

/-- The last two operations in any mode, and the table's error, against `G·(1 + Q)`. -/
private theorem e2nTotalM_real {A G Q q tq y ε : ℝ} (hA : 0 < A) (hη : η ≤ A / 2 ^ 200)
    (hAG : |A - G| ≤ A / 2 ^ 53) (hQ : |Q| ≤ 1 / 182) (hq : |q - Q| ≤ ε)
    (hε : ε ≤ 236 / 2 ^ 33)
    (etq : |tq - A * q| ≤ 2 * u * |A * q| + 2 * η) (ey : |y - (A + tq)| ≤ 2 * u * |A + tq| + 2 * η) :
    |y - G * (1 + Q)| ≤ 240 / 2 ^ 33 * (G * (1 + Q)) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at etq ey
  obtain ⟨hQ1, hQ2⟩ := abs_le.1 hQ
  have hq1 : |q| ≤ 1 / 181 := by have := abs_le_of_sub hq; linarith only [this, hQ, hε]
  have hAq : |A * q| ≤ A * (1 / 181) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq1 hA.le
  have hAε : A * ε ≤ A * (236 / 2 ^ 33) := mul_le_mul_of_nonneg_left hε hA.le
  have htq : |tq - A * Q| ≤ 1 / 2 ^ 52 * (A * (1 / 181)) + 2 * η + A * ε := by
    have h1 : |A * q - A * Q| ≤ A * ε := by
      rw [← mul_sub, abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq hA.le
    have e : tq - A * Q = (tq - A * q) + (A * q - A * Q) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 2 ^ 52 * |A * q| ≤ 1 / 2 ^ 52 * (A * (1 / 181)) :=
      mul_le_mul_of_nonneg_left hAq (by norm_num)
    linarith only [etq, h1, this]
  have hAQ : |A * Q| ≤ A * (1 / 182) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hQ hA.le
  have htqa : |tq| ≤ A * (1 / 181) := by
    have := abs_le_of_sub htq
    have h2 : (1 : ℝ) / 2 ^ 52 * (A * (1 / 181)) + A / 2 ^ 199 + A * (236 / 2 ^ 33) ≤
        A * (1 / 181 - 1 / 182) := by
      have : (1 : ℝ) / 2 ^ 52 * (1 / 181) + 1 / 2 ^ 199 + 236 / 2 ^ 33 ≤ 1 / 181 - 1 / 182 := by
        norm_num
      have := mul_le_mul_of_nonneg_left this hA.le
      linarith only [this]
    linarith only [this, hAQ, hη, hAε, h2]
  have hAt : |A + tq| ≤ A * (1 + 1 / 181) := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hA]; linarith only [htqa]
  have hy1 : |y - A * (1 + Q)| ≤ 1 / 2 ^ 52 * (A * (1 + 1 / 181)) + 2 * η +
      (1 / 2 ^ 52 * (A * (1 / 181)) + 2 * η + A * ε) := by
    have e : y - A * (1 + Q) = (y - (A + tq)) + (tq - A * Q) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 2 ^ 52 * |A + tq| ≤ 1 / 2 ^ 52 * (A * (1 + 1 / 181)) :=
      mul_le_mul_of_nonneg_left hAt (by norm_num)
    linarith only [ey, htq, this]
  have h1Q : |(A - G) * (1 + Q)| ≤ A / 2 ^ 53 * (1 + 1 / 182) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + Q)]
    exact mul_le_mul hAG (by linarith) (by linarith) (by positivity)
  have hG : A * (1 - 1 / 2 ^ 53) ≤ G := by have := (abs_le.1 hAG).2; linarith only [this]
  have hGQ : A * (1 - 1 / 2 ^ 53) * (1 - 1 / 182) ≤ G * (1 + Q) :=
    mul_le_mul hG (by linarith only [hQ1]) (by norm_num) (le_trans (by positivity) hG)
  have e : y - G * (1 + Q) = (y - A * (1 + Q)) + (A - G) * (1 + Q) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have hη' : 2 * η ≤ A * (1 / 2 ^ 199) := by
    have : A / 2 ^ 200 = A * (1 / 2 ^ 200) := by ring
    linarith only [hη, this, hA]
  have hGQ' : 240 / 2 ^ 33 * (A * (1 - 1 / 2 ^ 53) * (1 - 1 / 182)) ≤
      240 / 2 ^ 33 * (G * (1 + Q)) :=
    mul_le_mul_of_nonneg_left hGQ (by norm_num)
  have hfin : 1 / 2 ^ 52 * (A * (1 + 1 / 181)) + A * (1 / 2 ^ 199) +
      (1 / 2 ^ 52 * (A * (1 / 181)) + A * (1 / 2 ^ 199) + A * (236 / 2 ^ 33)) +
      A / 2 ^ 53 * (1 + 1 / 182) ≤ 240 / 2 ^ 33 * (A * (1 - 1 / 2 ^ 53) * (1 - 1 / 182)) := by
    have : (1 / 2 ^ 52 * (1 + 1 / 181) + 1 / 2 ^ 199 + (1 / 2 ^ 52 * (1 / 181) + 1 / 2 ^ 199 +
        236 / 2 ^ 33) + 1 / 2 ^ 53 * (1 + 1 / 182) : ℝ) ≤
        240 / 2 ^ 33 * ((1 - 1 / 2 ^ 53) * (1 - 1 / 182)) := by norm_num
    have h := mul_le_mul_of_nonneg_left this hA.le
    linarith only [h]
  linarith only [hy1, h1Q, hη', hAε, hfin, hGQ']

set_option maxHeartbeats 4000000 in
/-- **The core in any mode**: from a word `w` holding `k` and a finite `r` with `|r| ≤ 1/127`, the
result is within `240·2^-33·2^(k/128 + r)` of `2^(k/128 + r)`. -/
theorem e2nCoreM_spec (m : Mode) {W : E2nWords} {c1 c2 : ℚ} (hI : E2nInst W c1 c2)
    {w : ℕ} (hw : w < 2 ^ 64) {k : ℤ} (hk1 : -20480 ≤ k) (hk2 : k ≤ 16640)
    (hbits : (w : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {r : Binary64} (hrf : Fin64 r) (hra : |val r| ≤ 1 / 127) :
    Fin64 (e2nCoreM m W (BitVec.ofNat 64 w) r) ∧
      |val (e2nCoreM m W (BitVec.ofNat 64 w) r) - (2 : ℝ) ^ ((k : ℝ) / 128 + val r)| ≤
        240 / 2 ^ 33 * (2 : ℝ) ^ ((k : ℝ) / 128 + val r) := by
  obtain ⟨e, hke, he1, he2, hsc, hj⟩ := e2n_bits w hw k hk1 hk2 hbits
  set j := w % 128 with hjd
  have hj128 : j < 128 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hTl, hT⟩ := e2nTab_spec hI.tab
  obtain ⟨htf, ht1, ht2, htv⟩ := hT j hj128
  set t : Binary64 := ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat with htd
  set v := val t with hvd
  have hTab : e2nTabF W (BitVec.ofNat 64 w) = t := by
    unfold e2nTabF; rw [hTl, hj]
  obtain ⟨hscf, hscv⟩ := e2Scale_spec e he1 he2
  have hScale : e2nScaleF (BitVec.ofNat 64 w) =
      (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) := by
    unfold e2nScaleF; rw [hsc]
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
  obtain ⟨hc1, hc2⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨d1, d2⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  have r1 : |(c1 : ℝ)| ≤ 7 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have b1 : |val (f64w W.wC1)| ≤ 7 / 10 := by rw [v1]; exact r1
  have b2 : |val (f64w W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  obtain ⟨g1, e1, a1⟩ := rm_mul m hrf f2 hra b2 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_add m f1 g1 b1 a1 (by norm_num)
  obtain ⟨g3, e3, -⟩ := rm_mul m hrf g2 hra a2 (by norm_num)
  have hpoly := e2nPolyM_real hra b1 b2 e1 e2 e3
  have happrox := e2nApprox hI.poly hra
  rw [v1, v2] at hpoly
  set q := e2nPolyM m W r with hqd
  have hqf : Fin64 q := g3
  have hQ := two_rpow_sub_one_le127 hra
  have hq : |val q - ((2 : ℝ) ^ val r - 1)| ≤
      1 / 2 ^ 58 + (((1 / 2 ^ 60 : ℚ) : ℝ) + 235 / 2 ^ 33) := by
    have e : val q - ((2 : ℝ) ^ val r - 1) =
        (val q - (val r * c1 + val r ^ 2 * c2)) +
          (val r * c1 + val r ^ 2 * c2 - ((2 : ℝ) ^ val r - 1)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add hpoly happrox)
  have hε : 1 / 2 ^ 58 + (((1 / 2 ^ 60 : ℚ) : ℝ) + 235 / 2 ^ 33) ≤ 236 / 2 ^ 33 := by norm_num
  have hqa : |val q| ≤ 1 / 181 := by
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
  have hK : e2nCoreM m W (BitVec.ofNat 64 w) r = ExecFloat.Binary.add te tq m := by
    unfold e2nCoreM; dsimp only; rw [hTab, hScale]
  rw [hK]
  refine ⟨hyf, ?_⟩
  set X := (k : ℝ) / 128 + val r with hXd
  have hX : X = (e : ℝ) + (j : ℝ) / 128 + val r := by
    have : (k : ℝ) = 128 * e + j := by rw [hke]; push_cast; ring
    rw [hXd, this]; ring
  set G := (2 : ℝ) ^ e * (2 : ℝ) ^ ((j : ℝ) / 128) with hGd
  have h2X : (2 : ℝ) ^ X = G * (1 + ((2 : ℝ) ^ val r - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hGd]; ring
  have hAG : |A - G| ≤ A / 2 ^ 53 := by
    rw [hAd, hGd, show v * 2 ^ e - 2 ^ e * (2 : ℝ) ^ ((j : ℝ) / 128) =
      (v - (2 : ℝ) ^ ((j : ℝ) / 128)) * 2 ^ e by ring, abs_mul, abs_of_pos h2e]
    calc |v - (2 : ℝ) ^ ((j : ℝ) / 128)| * 2 ^ e ≤ v / 2 ^ 53 * 2 ^ e :=
          mul_le_mul_of_nonneg_right htv h2e.le
      _ = v * 2 ^ e / 2 ^ 53 := by ring
  rw [h2X]
  exact e2nTotalM_real hA0 hη hAG hQ hq hε etq ey

end Mathri.Exp2
