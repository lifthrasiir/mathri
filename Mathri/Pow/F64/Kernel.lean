/-
The kernel of the binary64 powers: `2^(th + tl)` for a double-double `th + tl`. It runs the kernel
of the binary64 `exp2` on `th` (`Mathri.Exp2.e64Ker`), which returns `(th', fl, sb)` with `th' + fl`
near `2^(th - ie)`, and corrects `fl` for `tl` to first order (`pdFl`):

    c = tl·C1,  k = th' + fl,  fl' = fma(k, c, fl)        C1 ≈ log 2

so that `th' + fl' ≈ (th' + fl)·(1 + tl·log 2)`. With `|tl| ≤ 2^-40`, `th' + fl'` is within `55·2^-69`
of `2^(th + tl - ie)`, relatively (`pdKer_spec`): `37·2^-69` from the kernel, `2^-65` from the `fma`,
and less than `2^-80` from the rest (`pd_real`).

(A definition returning the triple `(th', fl', sb)` made the kernel's check of `pdKer_spec` time out:
it compared projections of the triple with those of `e64Ker` by evaluating `e64Ker`.)
-/
module

public import Mathri.Pow.F64.Ops
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-- The corrected low part `fl'` of the kernel on `th + tl`; `th'` and `sb` are the kernel's. -/
def pdFl (nf : Bool) (W : E64Words) (th tl : Binary64) : Binary64 :=
  pdMA nf ((pdEK nf W th).1 + (pdEK nf W th).2.1) (tl * d64 W.wC1) (pdEK nf W th).2.1

set_option maxRecDepth 10000 in
/-- `C1` is within `7·2^-58` of `log 2`. -/
private theorem e64_c1 {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) :
    Fin64 (d64 W.wC1) ∧ val (d64 W.wC1) = c1 ∧ |(c1 : ℝ) - Real.log 2| ≤ 7 / 2 ^ 58 := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, -⟩, -⟩, -⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  refine ⟨f1, v1, ?_⟩
  have hq := of_decide_eq_true hI.poly
  have n2 : 0 ≤ (1 / 8192 : ℚ) ^ 2 * e64D c2 2 2 :=
    mul_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))
  have n3 : 0 ≤ (1 / 8192 : ℚ) ^ 3 * e64D c3 3 6 :=
    mul_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))
  have n4 : 0 ≤ (1 / 8192 : ℚ) ^ 4 * e64D c4 4 24 :=
    mul_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))
  have hD : e64D c1 1 1 ≤ 7 / 2 ^ 58 := by linarith only [hq, n2, n3, n4]
  have hDr : (e64D c1 1 1 : ℝ) ≤ 7 / 2 ^ 58 := by
    have := (Rat.cast_le (K := ℝ)).2 hD; push_cast at this; exact this
  have hs := e64D_spec c1 1 1 (by norm_num) ⟨Mathri.Real.ln2_mem.1, Mathri.Real.ln2_mem.2⟩
  simp only [pow_one, Nat.cast_one, div_one] at hs
  exact hs.trans hDr

private theorem pd_abs_add {x a X A : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ A) : |x + a| ≤ X + A :=
  (abs_add_le x a).trans (add_le_add hx ha)

/-- `2^a` to first order, for small `a`. -/
theorem two_rpow_small {a : ℝ} (ha : |a| ≤ 1 / 2 ^ 40) :
    |(2 : ℝ) ^ a - (1 + a * Real.log 2)| ≤ (a * Real.log 2) ^ 2 := by
  rw [Mathri.Real.two_rpow_eq]
  have hL : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h1 : |a * Real.log 2| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))]
    have := mul_le_mul ha hL.le (Real.log_pos (by norm_num)).le (by norm_num)
    linarith only [this]
  have := Real.abs_exp_sub_one_sub_id_le h1
  rwa [show Real.exp (a * Real.log 2) - 1 - a * Real.log 2 =
    Real.exp (a * Real.log 2) - (1 + a * Real.log 2) by ring] at this

/-- **The correction, on real numbers**: `T0` the target of the kernel, `E = 2^tl·T0`, and one
hypothesis per rounded operation. -/
private theorem pd_real {Th fl k c f tl C1 T0 E L : ℝ} (hT1 : 1 / 2 ≤ T0) (hT2 : T0 ≤ 2)
    (hK : |Th + fl - T0| ≤ 37 / 2 ^ 69 * T0) (hfl : |fl| ≤ T0 / 2 ^ 12)
    (htl : |tl| ≤ 1 / 2 ^ 40) (hC1 : |C1 - L| ≤ 7 / 2 ^ 58) (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 7 / 10)
    (ec : |c - tl * C1| ≤ 1 / 9007199254740992 * |tl * C1| + 1 / 2 ^ 200)
    (ek : |k - (Th + fl)| ≤ 1 / 9007199254740992 * |Th + fl| + 1 / 2 ^ 200)
    (ef : |f - (k * c + fl)| ≤ 1 / 9007199254740992 * |k * c + fl| +
      2 / 9007199254740992 * |k * c| + 1 / 2 ^ 199)
    (hE : |E - T0 * (1 + tl * L)| ≤ T0 * (tl * L) ^ 2) :
    |Th + f - E| ≤ 54 / 2 ^ 69 * T0 := by
  have hC1a : |C1| ≤ 1 := by
    have := abs_le_of_sub hC1; rw [abs_of_pos (by linarith only [hL1] : 0 < L)] at this
    linarith only [this, hL2]
  have hA : |tl * C1| ≤ 1 / 2 ^ 40 := by have := pm htl hC1a; linarith only [this]
  have hc : |c| ≤ 2 / 2 ^ 40 := by
    have := abs_le_of_sub ec; linarith only [this, hA]
  have hKa : |Th + fl| ≤ 3 := by
    have := abs_le_of_sub hK; rw [abs_of_pos (by linarith only [hT1] : 0 < T0)] at this
    have h37 : 37 / 2 ^ 69 * T0 ≤ 37 / 2 ^ 69 * 2 := mul_le_mul_of_nonneg_left hT2 (by norm_num)
    linarith only [this, hT2, h37]
  have hk : |k| ≤ 4 := by have := abs_le_of_sub ek; linarith only [this, hKa]
  -- the pieces
  have hkc : |k * c| ≤ 4 * (2 / 2 ^ 40) := pm hk hc
  have hS : |k * c + fl| ≤ 8 / 2 ^ 40 + T0 / 2 ^ 12 := by
    have := pd_abs_add hkc hfl; linarith only [this]
  have e1 : |f - (k * c + fl)| ≤ T0 * (1 / 2 ^ 65 + 1 / 2 ^ 87) := by
    have h := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have h2 := mul_le_mul_of_nonneg_left hkc (by norm_num : (0 : ℝ) ≤ 2 / 9007199254740992)
    linarith only [ef, h, h2, hT1]
  have e2 : |(k - (Th + fl)) * c| ≤ T0 / 2 ^ 89 := by
    have h1 : |k - (Th + fl)| ≤ 1 / 2 ^ 51 := by linarith only [ek, hKa]
    have := pm h1 hc; linarith only [this, hT1]
  have e3 : |(Th + fl - T0) * (1 + c)| ≤ 37 / 2 ^ 69 * T0 * (1 + 2 / 2 ^ 40) := by
    have h1 : |1 + c| ≤ 1 + 2 / 2 ^ 40 := by
      have := pd_abs_add (show |(1 : ℝ)| ≤ 1 by norm_num) hc; linarith only [this]
    exact pm hK h1
  have e4 : |T0 * (c - tl * L)| ≤ T0 / 2 ^ 90 := by
    have h1 : |c - tl * L| ≤ 1 / 2 ^ 91 := by
      have h2 : |tl * (C1 - L)| ≤ 1 / 2 ^ 40 * (7 / 2 ^ 58) := pm htl hC1
      have e : c - tl * L = (c - tl * C1) + tl * (C1 - L) := by ring
      rw [e]; have := pd_abs_add ec h2; linarith only [this, hA]
    rw [abs_mul, abs_of_pos (by linarith only [hT1] : 0 < T0)]
    have := mul_le_mul_of_nonneg_left h1 (by linarith only [hT1] : (0 : ℝ) ≤ T0)
    linarith only [this, hT1]
  have e5 : T0 * (tl * L) ^ 2 ≤ T0 / 2 ^ 80 := by
    have h1 : |tl * L| ≤ 1 / 2 ^ 40 := by
      have := pm htl (show |L| ≤ 1 by rw [abs_of_pos (by linarith only [hL1])]; linarith only [hL2])
      linarith only [this]
    have h2 : (tl * L) ^ 2 ≤ 1 / 2 ^ 80 := by
      rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) h1 2; norm_num at this ⊢; linarith only [this]
    have := mul_le_mul_of_nonneg_left h2 (by linarith only [hT1] : (0 : ℝ) ≤ T0)
    linarith only [this]
  have e : Th + f - E = (f - (k * c + fl)) + (k - (Th + fl)) * c + (Th + fl - T0) * (1 + c) +
      T0 * (c - tl * L) + (T0 * (1 + tl * L) - E) := by ring
  rw [e]
  have s1 := abs_add_le ((f - (k * c + fl)) + (k - (Th + fl)) * c + (Th + fl - T0) * (1 + c) +
    T0 * (c - tl * L)) (T0 * (1 + tl * L) - E)
  have s2 := abs_add4 (f - (k * c + fl)) ((k - (Th + fl)) * c) ((Th + fl - T0) * (1 + c))
    (T0 * (c - tl * L))
  rw [abs_sub_comm] at hE
  linarith only [s1, s2, e1, e2, e3, e4, e5, hE, hT1]

/-- **The correction, on words**: `a + b` within `37·2^-69` of `T0`, `C` near `log 2`. -/
private theorem pd_words {a b tl C : Binary64} {c1 : ℚ} {T0 : ℝ} (fth : Fin64 a) (ffl : Fin64 b)
    (htf : Fin64 tl) (fC : Fin64 C) (vC : val C = c1) (hC : |(c1 : ℝ) - Real.log 2| ≤ 7 / 2 ^ 58)
    (hT1 : 1 / 2 ≤ T0) (hT2 : T0 ≤ 2) (hK : |val a + val b - T0| ≤ 37 / 2 ^ 69 * T0)
    (hfl : |val b| ≤ T0 / 2 ^ 12) (htl : |val tl| ≤ 1 / 2 ^ 40) :
    Fin64 (pdMA nf (a + b) (tl * C) b) ∧
      |val a + val (pdMA nf (a + b) (tl * C) b) - T0 * 2 ^ val tl| ≤
        55 / 2 ^ 69 * (T0 * 2 ^ val tl) ∧
      |val (pdMA nf (a + b) (tl * C) b)| ≤ 3 * (T0 * 2 ^ val tl) / 2 ^ 13 := by
  have hL := Mathri.Real.ln2_mem
  have hL1 : 69 / 100 ≤ Real.log 2 := by
    have : (69 / 100 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
    linarith only [this, hL.1]
  have hL2 : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, hL.2]
  have hCa : |val C| ≤ 1 := by
    rw [vC]; have := abs_le_of_sub hC
    rw [abs_of_pos (by linarith only [hL1] : 0 < Real.log 2)] at this; linarith only [this, hL2]
  have hfla : |val b| ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hT2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 12)
    linarith only [hfl, this]
  have hTha : |val a| ≤ 4 := by
    have := abs_le_of_sub hK
    have h37 : 37 / 2 ^ 69 * T0 ≤ 37 / 2 ^ 69 * 2 := mul_le_mul_of_nonneg_left hT2 (by norm_num)
    have hs := abs_sub (val a + val b) (val b)
    rw [add_sub_cancel_right] at hs
    rw [abs_of_pos (by linarith only [hT1] : 0 < T0)] at this
    linarith only [this, hs, hfla, h37, hT2]
  obtain ⟨gc, ec, -⟩ := rn_mul htf fC htl hCa (by norm_num)
  obtain ⟨gk, ek, -⟩ := rn_add fth ffl hTha hfla (by norm_num)
  have hka : |val (a + b)| ≤ 8 := by
    have := abs_le_of_sub (weaken_η ek)
    have h2 := pd_abs_add hTha hfla
    linarith only [this, h2]
  have hca : |val (tl * C)| ≤ 1 := by
    have := abs_le_of_sub (weaken_η ec)
    have h2 := pm htl hCa
    linarith only [this, h2]
  obtain ⟨gf, ef⟩ := pdMA_spec nf gk gc ffl (hka.trans (by norm_num)) hca hfla
  have h40 : |val tl * Real.log 2| ≤ 1 / 2 ^ 40 := by
    have := pm htl (show |Real.log 2| ≤ 1 by
      rw [abs_of_pos (by linarith only [hL1])]; linarith only [hL2])
    linarith only [this]
  have hE' : |T0 * 2 ^ val tl - T0 * (1 + val tl * Real.log 2)| ≤
      T0 * (val tl * Real.log 2) ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith only [hT1] : 0 < T0)]
    exact mul_le_mul_of_nonneg_left (two_rpow_small htl) (by linarith only [hT1])
  rw [vC] at ec
  have key := pd_real hT1 hT2 hK hfl htl hC hL1 hL2 (weaken_η ec) (weaken_η ek) ef hE'
  refine ⟨gf, ?_, ?_⟩
  -- relative to `T0·2^tl ≥ T0·(1 - 2^-39)`
  have hq : T0 * (val tl * Real.log 2) ^ 2 ≤ T0 / 2 ^ 80 := by
    have h2 : (val tl * Real.log 2) ^ 2 ≤ 1 / 2 ^ 80 := by
      rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) h40 2; norm_num at this ⊢
      linarith only [this]
    have := mul_le_mul_of_nonneg_left h2 (by linarith only [hT1] : (0 : ℝ) ≤ T0)
    linarith only [this]
  have hlin : |T0 * (val tl * Real.log 2)| ≤ T0 / 2 ^ 40 := by
    rw [abs_mul, abs_of_pos (by linarith only [hT1] : 0 < T0)]
    have := mul_le_mul_of_nonneg_left h40 (by linarith only [hT1] : (0 : ℝ) ≤ T0)
    linarith only [this]
  have e : T0 * (1 + val tl * Real.log 2) = T0 + T0 * (val tl * Real.log 2) := by ring
  have hEl : T0 * (1 - 1 / 2 ^ 39) ≤ T0 * 2 ^ val tl := by
    linarith only [(abs_le.1 hlin).1, hq, (abs_le.1 hE').1, e, hT1]
  have hfin : 54 / 2 ^ 69 * T0 ≤ 55 / 2 ^ 69 * (T0 * 2 ^ val tl) := by
    have := mul_le_mul_of_nonneg_left hEl (by norm_num : (0 : ℝ) ≤ 55 / 2 ^ 69)
    linarith only [this, hT1]
  · exact key.trans hfin
  -- `|f| ≤ |b| + 2^-35 ≤ T0/2^12 + 2^-35`, and `T0·2^tl ≥ T0·(1 - 2^-39)`
  · have hp1 := pm hka hca
    have hfb := abs_le_of_sub ef
    have h2 := pd_abs_add hp1 hfla
    have hca' : |val (tl * C)| ≤ 2 / 2 ^ 40 + 1 / 2 ^ 200 := by
      have hc1 : |(c1 : ℝ)| ≤ 1 := vC ▸ hCa
      have h3 := pm htl hc1
      have h4 := abs_le_of_sub (weaken_η ec)
      linarith only [h3, h4, abs_nonneg (val tl * (c1 : ℝ))]
    have hp2 := pm hka hca'
    have hfa : |val (pdMA nf (a + b) (tl * C) b)| ≤ T0 / 2 ^ 12 + 1 / 2 ^ 34 := by
      have := abs_add_le (val (a + b) * val (tl * C)) (val b)
      linarith only [hfb, this, hp2, hfl, hT2, abs_nonneg (val (a + b) * val (tl * C) + val b)]
    have hlin : |T0 * (val tl * Real.log 2)| ≤ T0 / 2 ^ 40 := by
      rw [abs_mul, abs_of_pos (by linarith only [hT1] : 0 < T0)]
      have := mul_le_mul_of_nonneg_left h40 (by linarith only [hT1] : (0 : ℝ) ≤ T0)
      linarith only [this]
    have hq : T0 * (val tl * Real.log 2) ^ 2 ≤ T0 / 2 ^ 80 := by
      have h2 : (val tl * Real.log 2) ^ 2 ≤ 1 / 2 ^ 80 := by
        rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) h40 2; norm_num at this ⊢
        linarith only [this]
      have := mul_le_mul_of_nonneg_left h2 (by linarith only [hT1] : (0 : ℝ) ≤ T0)
      linarith only [this]
    have e : T0 * (1 + val tl * Real.log 2) = T0 + T0 * (val tl * Real.log 2) := by ring
    have hEl : T0 * (1 - 1 / 2 ^ 39) ≤ T0 * 2 ^ val tl := by
      linarith only [(abs_le.1 hlin).1, hq, (abs_le.1 hE').1, e, hT1]
    linarith only [hfa, hEl, hT1]

/-- **The kernel on `th + tl`** is within `55·2^-69` of `2^(th + tl - ie)`, relatively. -/
theorem pdKer_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) {th tl : Binary64}
    (hth : Fin64 th) (hlo : -1075 < val th) (hhi : val th < 1024 + 1 / 8192) (htf : Fin64 tl)
    (htl : |val tl| ≤ 1 / 2 ^ 40) :
    ∃ ie : ℤ, val th - 1 + 1 / 8192 ≤ ie ∧ ie ≤ val th + 1 / 8192 ∧
      ((pdEK nf W th).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (pdEK nf W th).1 ∧ Fin64 (pdFl nf W th tl) ∧
      |val (pdEK nf W th).1 + val (pdFl nf W th tl) - (2 : ℝ) ^ (val th + val tl - ie)| ≤
        55 / 2 ^ 69 * (2 : ℝ) ^ (val th + val tl - ie) ∧
      |val (pdFl nf W th tl)| ≤ 3 * (2 : ℝ) ^ (val th + val tl - ie) / 2 ^ 13 := by
  obtain ⟨ie, h1, h2, hsc, fth, ffl, hK, hfl⟩ := pdEK_spec nf hI hth hlo hhi
  obtain ⟨fC, vC, hC⟩ := e64_c1 hI
  obtain ⟨hT1, hT2, -⟩ := e64T (X := val th) (ie := ie) (by linarith only [h1]) (by linarith only [h2])
  obtain ⟨gf, hf, hfb⟩ := pd_words fth ffl htf fC vC hC hT1 (by linarith only [hT2]) hK hfl htl
  have hE : (2 : ℝ) ^ (val th + val tl - ie) = 2 ^ (val th - ie) * 2 ^ val tl := by
    rw [← Mathri.Real.two_rpow_add]; congr 1; ring
  refine ⟨ie, h1, h2, hsc, fth, gf, ?_, ?_⟩
  · rw [hE]; exact hf
  · rw [hE]; exact hfb

end Mathri.Pow
