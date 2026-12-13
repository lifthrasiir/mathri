/-
The binary32 `tan` before its final rounding: the reductions of the correctly rounded `sinf`
(`Mathri.Sin.crRedF` below `2^20`, `crPHF` on `|x|` from `2^20` on), its kernel at the table entries
`k` and `k + 64` (`sin x` and `cos x = sin(x + π/2)`), and their quotient in binary64:

    q = crKerF(t, k) / crKerF(t, k + 64)

`q` is within `tanfB(|x|) = 2^-48·|tan x| + 2·h(|x|)·(1 + |tan x|)/|cos x|` of `tan x`
(`tfMainQ_spec`), with `h` the reduction's error bound of `sinf` (`Mathri.TMD.tanfH`); that is
within `2^-26·|tan x|`, as `|sin x|·|cos x|` is never small at binary32 inputs
(`Mathri.Tan.F32.Lower`), so `rnd(q)` is faithful (`tfMainQ_faithful`).
-/
module

public import Mathri.Tan.F32.Err
public import Mathri.Tan.F32.Lower
public import Mathri.Tan.F32.CR.TMD
public import Mathri.Sin.F32.CR.Spec
public import Mathri.Cos.F64.Fn

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient of the kernel at the entries `i` and `i + 64`. -/
def tfQ (W : CRWords) (t : Binary64) (i : BitVec 32) : Binary64 :=
  crKerF W t i / crKerF W t (i + 64#32)

/-- The two reductions and the quotient: `q ≈ tan x`. -/
def tfMainQ (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    tfQ W (crRedF x).1 ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32)
  else if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
    -tfQ W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2
  else tfQ W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2

/-- The `sinf` instance's obligations, as `Mathri.Sin.crMain_spec` takes them. -/
structure CRInst (P : CRTab) (W : CRWords) : Prop where
  hP : P.ok = true
  hW : ∃ hard, W.ok P hard = true
  hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
    Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ)
  hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
    |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
      S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
        1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2)
  hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
    |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
      S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
        1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6)

set_option maxHeartbeats 1000000 in
/-- **The quotient at a reduction**: the kernel's promise at `x` and at `x + π/2`, and `tf_div`. -/
private theorem tfQ_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) {x : ℝ} {K : ℤ} {i : BitVec 32}
    (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2 ^ 40) (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ u * |x * (128 / Real.pi) - K| + δ)
    {η : ℝ} (hη : 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 190 ≤ η)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|)
    (hηC : η ≤ 1 / 2 ^ 20 * |Real.cos x|) :
    Fin64 (tfQ W t i) ∧ |val (tfQ W t i) - Real.tan x| ≤
      1 / 2 ^ 48 * |Real.tan x| + 2 * (η * (1 + |Real.tan x|) / |Real.cos x|) := by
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
  unfold tfQ
  rw [Real.tan_eq_sin_div_cos]
  exact tf_div fs fc hS (Real.abs_sin_le_one x) hC (Real.abs_cos_le_one x) hη0 hηC
    (es.trans (by linarith)) (ec.trans (by linarith))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- **The two reductions and the quotient** are within `tanfB(|x|)` of `tan x`. -/
theorem tfMainQ_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) (x : Binary32) (hx : F32.Fin32 x)
    (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - Real.tan (F32.val x)| ≤
        1 / 2 ^ 48 * |Real.tan (F32.val x)| +
          2 * (Mathri.TMD.tanfH |F32.val x| * (1 + |Real.tan (F32.val x)|) / |Real.cos (F32.val x)|) := by
  have hI' := hI
  obtain ⟨-, ⟨hard, hW⟩, -, -, -⟩ := hI'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  have hlo12 : 1 / 2 ^ 12 ≤ |F32.val x| := by norm_num at hlo ⊢; exact hlo
  unfold tfMainQ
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
      linarith [show (1 : ℝ) / 2 ^ 77 * 2 ^ 20 ≤ 1 / 2 ^ 40 by norm_num]
    have hH : Mathri.TMD.tanfH |F32.val x| = |F32.val x| / 2 ^ 80 := by
      unfold Mathri.TMD.tanfH; simp only [hxs, ↓reduceIte]
    obtain ⟨hS, hC, -⟩ := f32_sincos_lower (F32.onGrid_val hx) hlo12 hxs
    have hη : 3 * (Real.pi / 128 * (1 / 2 ^ 77 * |F32.val x|)) + 1 / 2 ^ 190 ≤ |F32.val x| / 2 ^ 80 := by
      have : (1 : ℝ) / 2 ^ 190 ≤ (1 / 4096) / 2 ^ 82 := by norm_num
      have : (1 / 4096) / 2 ^ 82 ≤ |F32.val x| / 2 ^ 82 := by gcongr
      nlinarith
    have hηC : |F32.val x| / 2 ^ 80 ≤ 1 / 2 ^ 20 * |Real.cos (F32.val x)| := by
      have : |F32.val x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
      have : (2 : ℝ) ^ 20 / 2 ^ 80 = 1 / 2 ^ 20 * (1 / 2 ^ 40) := by norm_num
      nlinarith
    rw [hH]
    exact tfQ_spec hI hi hfin (by positivity) hδ hT htT hη (le_trans (by norm_num) hS)
      (le_trans (by norm_num) hC) hηC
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
    have hSa : |Real.sin (|F32.val x|)| = |Real.sin (F32.val x)| := by
      rcases le_or_gt 0 (F32.val x) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, abs_neg]
    have hCa : Real.cos (|F32.val x|) = Real.cos (F32.val x) := Real.cos_abs _
    obtain ⟨fq, eq⟩ := tfQ_spec hI hi hfin (by positivity) (by norm_num) (hT.trans (by norm_num)) htT
      (η := 1 / 2 ^ 90) (by nlinarith) (by rw [hSa]; exact hS) (by rw [hCa]; exact hC)
      (by rw [hCa]; nlinarith)
    rw [hCa] at eq
    rw [hH]
    obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    by_cases hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary32)
    · simp only [hn, ite_true]
      have hneg : F32.val x < 0 := by
        have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
      rw [abs_of_neg hneg, Real.tan_neg, abs_neg] at eq
      refine ⟨neg_fin fq, ?_⟩
      rw [val_neg fq, show -val (tfQ W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2) -
        Real.tan (F32.val x) = -(val (tfQ W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1
          (crPHF W.T0 W.T1 W.T2 W.T3 ux).2) - -Real.tan (F32.val x)) by ring, abs_neg]
      exact eq
    · simp only [hn, ite_false]
      have hpos : 0 ≤ F32.val x :=
        not_lt.1 (fun h => hn ((F32.lt_iff hx h0f).2 (by rw [h0v]; push_cast; exact h)))
      rw [abs_of_nonneg hpos] at eq
      exact ⟨fq, eq⟩

end Mathri.Tan
