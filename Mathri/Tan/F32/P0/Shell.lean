/-
The shell of `mathri_tanf_p0` around any kernel `qM` with the bound of `TanKer` (`tfFKM`): the
reductions `tfRedM` below `2^20` and Payne–Hanek above (`Mathri.Tan.fastIRK`, `slowIRK`), the last
rounding `Mathri.F32.rndBF`, `x` below `2^-12`. With a kernel within
`2^-26·|tan x| + 2·η·(1 + |tan x|)/|cos x|` of `tan x` at a reduction, the shell is faithful in
every rounding mode, with no axiom (`tfFKM_faithful`): the reduction's error `η` is
`h = Mathri.TMD.tanfH` (`tfMainKM_spec`), so the result is within `2^-25·|tan x|` (`tf_bound`),
half an ulp, and the last rounding is at least as close as rounding to nearest
(`Mathri.F32.rndBF_spec`, `Mathri.F32.faithful_of_le`).

The table kernel of `mathri_tanf_p0` (`Mathri.Tan.tfQGM`) and the FMA-free kernel without tables
(`Mathri.Tan.nfQM`) are its two instances.
-/
module

public import Mathri.Tan.F32.AnyMode.Red
public import Mathri.Sin.F32.AnyMode.Slow
public import Mathri.Sin.F32.CR.Fn
public import Mathri.Tan.F32.Core
public import Mathri.Tan.Spec
public import Mathri.F32.RndB
public import Mathri.Tan.F32.CR.TMD
import Mathri.Tan.F32.Fn
import Mathri.Sin.F32.CR.Spec
import Mathri.Tan.F32.Lower
import Mathri.Sin.F32.P0.Faithful
import Mathri.Tan.F32.Tiny

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat)

/-- What the shell asks of a kernel `qM`: at a reduction `x·128/π = K + T` (`t` within
`4u·|T| + δ` of `T`, `i ≡ K mod 256`), with the reduction's error within `η`, its quotient is within
`2^-26·|tan x| + 2·η·(1 + |tan x|)/|cos x|` of `tan x`. -/
def TanKer (qM : Mode → Binary64 → BitVec 32 → Binary64) : Prop :=
  ∀ (m : Mode) {x : ℝ} {K : ℤ} {i : BitVec 32}, i.toNat % 256 = (K % 256).toNat →
    ∀ {t : Binary64}, Fin64 t → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 ^ 40 →
    |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 →
    |val t - (x * (128 / Real.pi) - K)| ≤ 4 * u * |x * (128 / Real.pi) - K| + δ →
    ∀ {η : ℝ}, 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ η →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    η ≤ 1 / 2 ^ 20 * |Real.cos x| → η ≤ |Real.sin x| / 4 →
    Fin64 (qM m t i) ∧ |val (qM m t i) - Real.tan x| ≤
      1 / 2 ^ 26 * |Real.tan x| + 2 * (η * (1 + |Real.tan x|) / |Real.cos x|)

/-- The two reductions and the kernel's quotient in the mode `m`: `q ≈ tan x`. -/
def tfMainKM (m : Mode) (qM : Mode → Binary64 → BitVec 32 → Binary64) (W : CRWords)
    (x : Binary32) (ux : BitVec 32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    qM m (tfRedM m x).1 (tfRedM m x).2
  else if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
    -qM m (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
  else qM m (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2

/-- The whole function in the mode `m`. -/
def tfFKM (m : Mode) (qM : Mode → Binary64 → BitVec 32 → Binary64) (W : CRWords)
    (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else F32.rndBF m (tfMainKM m qM W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
set_option maxHeartbeats 1000000 in
/-- The fast path's reduction error is within `tanfH`. -/
private theorem tk_fast_eta {X : ℝ} (hlo : 1 / 2 ^ 12 ≤ |X|) :
    3 * (Real.pi / 128 * (3 / 2 ^ 78 * |X|)) + 1 / 2 ^ 189 ≤ |X| / 2 ^ 80 := by
  have hp4 := Real.pi_lt_d2
  have h1 : (1 : ℝ) / 2 ^ 189 ≤ |X| / 2 ^ 84 := by
    have : (1 / 2 ^ 12) / 2 ^ 84 ≤ |X| / 2 ^ 84 := by gcongr
    have h2 : (1 : ℝ) / 2 ^ 189 ≤ (1 / 2 ^ 12) / 2 ^ 84 := by norm_num
    linarith only [this, h2]
  have h3 : Real.pi * |X| ≤ 3.15 * |X| := mul_le_mul_of_nonneg_right hp4.le (abs_nonneg X)
  have e : 3 * (Real.pi / 128 * (3 / 2 ^ 78 * |X|)) = 9 / 128 / 2 ^ 78 * (Real.pi * |X|) := by ring
  rw [e]
  have h4 : 9 / 128 / 2 ^ 78 * (Real.pi * |X|) ≤ 9 / 128 / 2 ^ 78 * (3.15 * |X|) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have := abs_nonneg X
  linarith only [h1, h4, this]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- **The two reductions and the quotient in the mode `m`** are within
`2^-26·|tan x| + 2·tanfH(|x|)·(1 + |tan x|)/|cos x|` of `tan x`. -/
private theorem tfMainKM_spec (m : Mode) {qM : Mode → Binary64 → BitVec 32 → Binary64} (hq : TanKer qM)
    {Q : CRTab} {W : CRWords} (hI : CRInst Q W) (x : Binary32)
    (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (tfMainKM m qM W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (tfMainKM m qM W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        Real.tan (F32.val x)| ≤ 1 / 2 ^ 26 * |Real.tan (F32.val x)| +
          2 * (Mathri.TMD.tanfH |F32.val x| * (1 + |Real.tan (F32.val x)|) /
            |Real.cos (F32.val x)|) := by
  have hI' := hI
  obtain ⟨-, ⟨hard, hW⟩, -, -, -⟩ := hI'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hlo12 : 1 / 2 ^ 12 ≤ |F32.val x| := by norm_num at hlo ⊢; exact hlo
  have hu0 : (0 : ℝ) ≤ u := by unfold u; positivity
  unfold tfMainKM
  by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
  · -- the fast path
    simp only [hf, ite_true]
    have hxs : |F32.val x| < 2 ^ 20 := by
      have := (F32.lt_iff (F32.abs_fin hx) h20f).1 hf
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hi, hfin, hT, htT⟩ := tfRedM_spec m hx hlo hxs
    have htT4 : |val (tfRedM m x).1 - (F32.val x * (128 / Real.pi) - K)| ≤
        4 * u * |F32.val x * (128 / Real.pi) - K| + 3 / 2 ^ 78 * |F32.val x| := by
      have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 4 * u by linarith only [hu0])
        (abs_nonneg (F32.val x * (128 / Real.pi) - K))
      linarith only [this, htT]
    have hδ : 3 / 2 ^ 78 * |F32.val x| ≤ 1 / 2 ^ 40 := by
      have : 3 / 2 ^ 78 * |F32.val x| ≤ 3 / 2 ^ 78 * 2 ^ 20 :=
        mul_le_mul_of_nonneg_left hxs.le (by positivity)
      linarith only [this, show (3 : ℝ) / 2 ^ 78 * 2 ^ 20 ≤ 1 / 2 ^ 40 by norm_num]
    have hH : Mathri.TMD.tanfH |F32.val x| = |F32.val x| / 2 ^ 80 := by
      unfold Mathri.TMD.tanfH; simp only [hxs, ↓reduceIte]
    obtain ⟨hS, hC, -⟩ := f32_sincos_lower (F32.onGrid_val hx) hlo12 hxs
    have hx60 : |F32.val x| / 2 ^ 80 ≤ 1 / 2 ^ 60 := by
      have : |F32.val x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
      linarith only [this, show (2 : ℝ) ^ 20 / 2 ^ 80 = 1 / 2 ^ 60 by norm_num]
    have hηC : |F32.val x| / 2 ^ 80 ≤ 1 / 2 ^ 20 * |Real.cos (F32.val x)| := by
      have := mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 20)
      linarith only [this, hx60]
    have hηS : |F32.val x| / 2 ^ 80 ≤ |Real.sin (F32.val x)| / 4 := by linarith only [hS, hx60]
    rw [hH]
    exact hq m hi hfin (by positivity) hδ hT htT4 (tk_fast_eta hlo12)
      (le_trans (by norm_num) hS) (le_trans (by norm_num) hC) hηC hηS
  · -- the Payne–Hanek path
    simp only [hf, ite_false]
    have hbig : 2 ^ 20 ≤ |F32.val x| := by
      have := not_lt.1 (fun h => hf ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crPHM_spec m Mathri.Real.piLo270_lt
      Mathri.Real.lt_piHi270 l0 l1 l2 l3 hrows x hx hbig
    set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
    have hi : (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2.toNat % 256 = (K % 256).toNat := by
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
    have htT4 : |val (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 - (|F32.val x| * (128 / Real.pi) - K)| ≤
        4 * u * |(|F32.val x| * (128 / Real.pi) - K)| + 1 / 2 ^ 94 := by
      have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 4 * u by linarith only [hu0])
        (abs_nonneg (|F32.val x| * (128 / Real.pi) - K))
      linarith only [this, htT]
    have hp4 := Real.pi_lt_d2
    obtain ⟨fq, eq⟩ := hq m hi hfin (by positivity) (by norm_num)
      (hT.trans (by norm_num)) htT4 (η := 1 / 2 ^ 90) (by nlinarith) (by rw [hSa]; exact hS)
      (by rw [hCa]; exact hC) (by rw [hCa]; nlinarith) (by rw [hSa]; linarith only [hS])
    rw [hCa] at eq
    rw [hH]
    obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    by_cases hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary32)
    · simp only [hn, ite_true]
      have hneg : F32.val x < 0 := by
        have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
      rw [abs_of_neg hneg, Real.tan_neg, abs_neg] at eq
      refine ⟨neg_fin fq, ?_⟩
      rw [val_neg fq]
      generalize val (qM m (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1
        (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2) = q at eq ⊢
      rw [show -q - Real.tan (F32.val x) = -(q - -Real.tan (F32.val x)) by ring, abs_neg]
      exact eq
    · simp only [hn, ite_false]
      have hpos : 0 ≤ F32.val x :=
        not_lt.1 (fun h => hn ((F32.lt_iff hx h0f).2 (by rw [h0v]; push_cast; exact h)))
      rw [abs_of_nonneg hpos] at eq
      exact ⟨fq, eq⟩

set_option maxHeartbeats 1000000 in
/-- **Faithful** in the mode `m`: the word rounding of `q` is within one ulp of `tan x`. -/
private theorem tfMainKM_faithful (m : Mode) {qM : Mode → Binary64 → BitVec 32 → Binary64} (hq : TanKer qM)
    {Q : CRTab} {W : CRWords} (hI : CRInst Q W) (x : Binary32)
    (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    F32.Fin32 (F32.rndBF m (tfMainKM m qM W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |F32.val (F32.rndBF m (tfMainKM m qM W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) -
        Real.tan (F32.val x)| ≤ F32.ulp (Real.tan (F32.val x)) := by
  obtain ⟨fq, eq⟩ := tfMainKM_spec m hq hI x hx hlo
  obtain ⟨hC, hb⟩ := tf_bound hx hlo
  set t := Real.tan (F32.val x) with ht
  generalize tfMainKM m qM W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = q at fq eq ⊢
  have hT : |t| ≤ 2 ^ 61 := by
    rw [ht, Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one (F32.val x)
    nlinarith
  have hq : |val q - t| ≤ 2 ^ (-25 : ℤ) * |t| := by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    have := abs_nonneg t
    linarith only [eq, hb, this]
  have hr2 : |val q| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    have h1 := abs_sub_abs_le_abs_sub (val q) t
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hq
    have : (2 : ℝ) ^ 62 ≤ 2 ^ (127 : ℤ) := by
      rw [show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := F32.big_le_posMax
    nlinarith
  obtain ⟨f, hw⟩ := F32.rndBF_spec m fq hr2
  exact ⟨f, F32.faithful_of_le hw (hq.trans (F32.half_ulp_rel t))⟩

/-- The non-finite inputs and the signed zeros, in every mode. -/
private theorem tfFKM_special (m : Mode) (qM : Mode → Binary64 → BitVec 32 → Binary64) (W : CRWords) :
    (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (tfFKM m qM W x) = true) ∧
    (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → tfFKM m qM W x = x) := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((F32.fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold tfFKM
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide
  · intro x hx h0
    have hfw := (F32.fin_iff_word x).1 hx
    have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold tfFKM
    rw [word_abs_toNat _ (hw x), hinf]
    have ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) := by
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, h0, abs_zero, htv]; norm_num
    simp only [hfinlt, ht, ite_true]

/-- **Faithful in every rounding mode**, with no axiom. -/
theorem tfFKM_faithful {qM : Mode → Binary64 → BitVec 32 → Binary64} (hq : TanKer qM)
    {Q : CRTab} {W : CRWords} (hI : CRInst Q W) (m : Mode) : TanSpecFull (tfFKM m qM W) 0 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  refine ⟨?_, (tfFKM_special m qM W).1, (tfFKM_special m qM W).2⟩
  intro x hx
  rw [zpow_zero, one_mul]
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
  unfold tfFKM
  rw [word_abs_toNat _ (hw x), hinf]
  simp only [hfinlt, ↓reduceIte]
  by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
  · -- tiny inputs
    simp only [ht, ite_true]
    refine ⟨hx, ?_⟩
    by_cases h0 : F32.val x = 0
    · rw [h0, Real.tan_zero, sub_zero, abs_zero]; exact ulp_nonneg32 0
    · have : |F32.val x| < 1 / 4096 := by
        have := (F32.lt_iff (F32.abs_fin hx) htf).1 ht
        rw [F32.val_abs hx, htv] at this; push_cast at this; exact this
      have e := roundAt_tan_tiny32 (F32.onGrid_val hx) h0 this
      nth_rewrite 1 [← e]
      exact F32.faithful (by rw [sub_self, abs_zero]; linarith [ulp_nonneg32 (Real.tan (F32.val x))])
  have hlo : 1 / 4096 ≤ |F32.val x| := by
    by_contra hc
    push Not at hc
    apply ht
    rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv]; push_cast; exact hc
  simp only [ht, ↓reduceIte]
  exact tfMainKM_faithful m hq hI x hx hlo

end Mathri.Tan
