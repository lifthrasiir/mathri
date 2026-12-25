/-
The binary64 quotient of the binary32 `cot`, `csc` and `sec` (`Mathri.Special.Cot.Kind`) in
round-to-nearest, for `|x| ≥ 2^-12`: the reductions of `mathri_sinf_cr` (`Mathri.Sin.crRedF` below
`2^20`, `crPHF` on `|x|` from there on) and its kernel at the table entries `i` (`sin x`) and `i + 64`
(`cos x = sin(x + π/2)`), one division:

    cot   crKerF(t, i + 64) / crKerF(t, i)
    csc   1 / crKerF(t, i)
    sec   1 / crKerF(t, i + 64)

It is within `Mathri.TMD.ndB` of the function (`ndMain_spec`), by the bound of a quotient behind
`mathri_tanf_cr` (`Mathri.Tan.tf_div`).
-/
module

public import Mathri.Special.Cot.F32.CR.Cells
public import Mathri.Tan.F32.Core
import Mathri.Tan.F32.Err
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Cot

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient at the table index `i`. -/
def ndQ (k : Kind) (W : CRWords) (t : Binary64) (i : BitVec 32) : Binary64 :=
  match k with
  | .cot => crKerF W t (i + 64#32) / crKerF W t i
  | .csc => ExecFloat.Binary.ofNatBits 0x3ff0000000000000 / crKerF W t i
  | .sec => ExecFloat.Binary.ofNatBits 0x3ff0000000000000 / crKerF W t (i + 64#32)

/-- The two reductions and the quotient. -/
def ndMain (k : Kind) (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    ndQ k W (crRedF x).1 ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32)
  else if k.odd = true ∧ x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
    -ndQ k W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2
  else ndQ k W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2

set_option maxHeartbeats 1000000 in
/-- **The quotient at a reduction**. -/
private theorem ndQ_spec (k : Kind) {P : CRTab} {W : CRWords} (hI : CRInst P W) {x : ℝ} {K : ℤ}
    {i : BitVec 32}
    (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2 ^ 40) (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ u * |x * (128 / Real.pi) - K| + δ)
    {η : ℝ} (hη : 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 190 ≤ η)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|)
    (hηS : η ≤ 1 / 2 ^ 20 * |Real.sin x|) (hηC : η ≤ 1 / 2 ^ 20 * |Real.cos x|) :
    Fin64 (ndQ k W t i) ∧ |val (ndQ k W t i) - k.F x| ≤
      1 / 2 ^ 48 * |k.F x| + 2 * (η * (1 + |k.F x|) / |k.D x|) := by
  obtain ⟨hP, ⟨hard, hW⟩, hencl, hoc, hos⟩ := hI
  obtain ⟨fs, es⟩ := crKer_spec hP hW hencl hoc hos (x := x) hi ht hδ0 hδ hT htT
  have hi' : (i + 64#32).toNat % 256 = ((K + 64) % 256).toNat := by
    rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]
    have := i.isLt
    have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have h2 := Int.emod_nonneg (K + 64) (by norm_num : (256 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (K + 64) (by norm_num : (0 : ℤ) < 256)
    omega
  have eT : (x + Real.pi / 2) * (128 / Real.pi) - ((K + 64 : ℤ) : ℝ) = x * (128 / Real.pi) - K := by
    have := Real.pi_pos.ne'
    push_cast; field_simp; ring
  obtain ⟨fc, ec⟩ := crKer_spec hP hW hencl hoc hos (x := x + Real.pi / 2) hi' ht hδ0 hδ
    (by rw [eT]; exact hT) (by rw [eT]; exact htT)
  rw [Real.sin_add_pi_div_two] at ec
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hs1 := Real.abs_sin_le_one x
  have hc1 := Real.abs_cos_le_one x
  have es' : |val (crKerF W t i) - Real.sin x| ≤ 25 / 2 ^ 54 * |Real.sin x| + η :=
    es.trans (by linarith only [hη])
  have ec' : |val (crKerF W t (i + 64#32)) - Real.cos x| ≤ 25 / 2 ^ 54 * |Real.cos x| + η :=
    ec.trans (by linarith only [hη])
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at v1
  have e1 : |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) - 1| ≤
      25 / 2 ^ 54 * |(1 : ℝ)| + η := by
    rw [v1, sub_self, abs_zero]; positivity
  have h1 : (1 : ℝ) / 2 ^ 61 ≤ |(1 : ℝ)| := by rw [abs_one]; norm_num
  cases k
  · exact tf_div fc fs hC hc1 hS hs1 hη0 hηS ec' es'
  · exact tf_div f1 fs h1 abs_one.le hS hs1 hη0 hηS e1 es'
  · exact tf_div f1 fc h1 abs_one.le hC hc1 hη0 hηC e1 ec'

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- **The two reductions and the quotient** are within `ndB(|x|)` of the function. -/
theorem ndMain_spec (k : Kind) {P : CRTab} {W : CRWords} (hI : CRInst P W) (x : Binary32)
    (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (ndMain k W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (ndMain k W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - k.F (F32.val x)| ≤
        Mathri.TMD.ndB k.F k.D |F32.val x| := by
  rw [ndB_abs]
  have hI' := hI
  obtain ⟨-, ⟨hard, hW⟩, -, -, -⟩ := hI'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  have hlo12 : 1 / 2 ^ 12 ≤ |F32.val x| := by norm_num at hlo ⊢; exact hlo
  unfold ndMain
  by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
  · -- the fast path
    simp only [hf, ite_true]
    have hxs : |F32.val x| < 2 ^ 20 := by
      have := (F32.lt_iff (F32.abs_fin hx) h20f).1 hf
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crRed_spec hx hlo hxs
    have hi : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32).toNat % 256 =
        (K % 256).toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have h1 : ExecFloat.Binary.toNatBits (crRedF x).2 % 2 ^ 64 % 2 ^ 32 % 256 =
          ExecFloat.Binary.toNatBits (crRedF x).2 % 256 := by omega
      rw [h1]; omega
    have hδ : 1 / 2 ^ 77 * |F32.val x| ≤ 1 / 2 ^ 40 := by
      have : 1 / 2 ^ 77 * |F32.val x| ≤ 1 / 2 ^ 77 * 2 ^ 20 :=
        mul_le_mul_of_nonneg_left hxs.le (by positivity)
      linarith only [this, show (1 : ℝ) / 2 ^ 77 * 2 ^ 20 ≤ 1 / 2 ^ 40 by norm_num]
    have hH : Mathri.TMD.tanfH |F32.val x| = |F32.val x| / 2 ^ 80 := by
      unfold Mathri.TMD.tanfH; simp only [hxs, ↓reduceIte]
    obtain ⟨hS, hC, -⟩ := f32_sincos_lower (F32.onGrid_val hx) hlo12 hxs
    have hη : 3 * (Real.pi / 128 * (1 / 2 ^ 77 * |F32.val x|)) + 1 / 2 ^ 190 ≤ |F32.val x| / 2 ^ 80 := by
      have : (1 : ℝ) / 2 ^ 190 ≤ (1 / 4096) / 2 ^ 82 := by norm_num
      have : (1 / 4096) / 2 ^ 82 ≤ |F32.val x| / 2 ^ 82 := by gcongr
      nlinarith
    have h60 : |F32.val x| / 2 ^ 80 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 40) := by
      have h1 : |F32.val x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
      have h2 : (2 : ℝ) ^ 20 / 2 ^ 80 = 1 / 2 ^ 20 * (1 / 2 ^ 40) := by norm_num
      linarith only [h1, h2]
    rw [hH]
    exact ndQ_spec k hI hi hfin (by positivity) hδ hT htT hη (le_trans (by norm_num) hS)
      (le_trans (by norm_num) hC) (by linarith only [h60, hS]) (by linarith only [h60, hC])
  · -- the Payne–Hanek path
    simp only [hf, ite_false]
    have hbig : 2 ^ 20 ≤ |F32.val x| := by
      have := not_lt.1 (fun h => hf ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crPH_spec Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270 l0 l1 l2
      l3 hrows x hx hbig
    set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
    have hi : (crPHF W.T0 W.T1 W.T2 W.T3 ux).2.toNat % 256 = (K % 256).toNat := by
      have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
      omega
    have hH : Mathri.TMD.tanfH |F32.val x| = 1 / 2 ^ 90 := by
      unfold Mathri.TMD.tanfH; simp only [not_lt.2 hbig, ↓reduceIte]
    obtain ⟨hS, hC, -⟩ := f32_sincos_lower61 hx (le_trans (by norm_num) hbig)
    have hSa : |Real.sin (|F32.val x|)| = |Real.sin (F32.val x)| := Kind.abs_D_abs .cot _
    have hCa : Real.cos (|F32.val x|) = Real.cos (F32.val x) := Real.cos_abs _
    obtain ⟨fq, eq⟩ := ndQ_spec k hI hi hfin (by positivity) (by norm_num) (hT.trans (by norm_num)) htT
      (η := 1 / 2 ^ 90) (by nlinarith) (by rw [hSa]; exact hS) (by rw [hCa]; exact hC)
      (by rw [hSa]; linarith only [hS]) (by rw [hCa]; linarith only [hC])
    rw [k.abs_D_abs, k.abs_F_abs] at eq
    rw [hH]
    obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    have hlt : x < (ExecFloat.Binary.ofNatBits 0 : Binary32) ↔ F32.val x < 0 := by
      rw [F32.lt_iff hx h0f, h0v]; push_cast; rfl
    generalize ndQ k W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2 = q at fq eq ⊢
    by_cases hn : F32.val x < 0
    · rw [abs_of_neg hn, k.F_neg] at eq
      by_cases ho : k.odd = true
      · rw [ite_eq_left ⟨ho, hlt.2 hn⟩]
        rw [ite_eq_left ho] at eq
        refine ⟨neg_fin fq, ?_⟩
        rw [val_neg fq, show -val q - k.F (F32.val x) = -(val q - -k.F (F32.val x)) by ring, abs_neg]
        exact eq
      · rw [ite_eq_right (fun h => ho h.1)]
        rw [ite_eq_right ho] at eq
        exact ⟨fq, eq⟩
    · rw [ite_eq_right (fun h => hn (hlt.1 h.2))]
      rw [abs_of_nonneg (not_lt.1 hn)] at eq
      exact ⟨fq, eq⟩

end Mathri.Special.Cot
