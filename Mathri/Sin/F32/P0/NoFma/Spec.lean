/-
The FMA-free SPMD `sinf` (`nsFn`) is faithful in every rounding mode, with no axiom, for any kernel
instance `P` (`Mathri.Tan.NFInst`; `nsFn_faithful`); the bound of its two paths serves `cosf` too
(`ncMain_bound`).

In the mode `m` the kernel is within `15·2^-31·|sin x| + η` of `sin x` (`nsKM_spec`), with `η` the
reduction's error: `|x|/2^80` below `2^20` (`tfRedM_spec`), `2^-90` above (`crPHM_spec`). Every
binary32 `x` with `|x| ≥ 2^-12` has `|sin x|, |cos x| ≥ 2^-32` below `2^20` and `≥ 2^-61` above
(`Mathri.Tan.f32_sincos_lower`, `f32_sincos_lower61`), so the binary64 result is within `2^-25`
relative (`nsMain_bound`), and its last rounding is within one ulp (`Mathri.Sin.rndB_faithful`).
At the index `i + 64` the kernel computes `sin(x + π/2) = cos x` from the same reduction
(`ns_shift`). Below `2^-12` `sinf` returns `x`, `RN(sin x)`.
-/
module

public import Mathri.Sin.F32.P0.NoFma.Fn
public import Mathri.Sin.Spec
public import Mathri.Sin.F32.CR.Faithful
import Mathri.Sin.F32.P0.NoFma.Err
import Mathri.Sin.F32.P0.AnySpec
import Mathri.Sin.F32.CR.Tiny
import Mathri.Tan.F32.Lower
public import Mathri.Tan.F32.Core
import Mathri.Tan.F32.AnyMode.Red

@[expose] public section

namespace Mathri.Sin

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Tan
open Mathri.F32 (word_abs_toNat)

/-- The fast path's reduction error, as in `Mathri.Tan.F32.P0.NoFma.Spec`. -/
private theorem ns_fast_eta {X : ℝ} (hlo : 1 / 2 ^ 12 ≤ |X|) :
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

/-- **The shift by a quadrant**: a reduction of `x` at `K` with the index `i` is one of `x + π/2`
at `K + 64` with the index `i + 64`. -/
theorem ns_shift {x : ℝ} {K : ℤ} {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) :
    (i + 64#32).toNat % 256 = ((K + 64) % 256).toNat ∧
      (x + Real.pi / 2) * (128 / Real.pi) - ((K + 64 : ℤ) : ℝ) = x * (128 / Real.pi) - K := by
  constructor
  · have hK0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    have hK1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have hlt := i.isLt
    rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]
    omega
  · have := Real.pi_pos.ne'
    push_cast
    field_simp
    ring

/-- A kernel bound with `|s| ≥ D`, `η ≤ D/2^28`, is within `2^-25·|s|`. -/
private theorem ns_rel {r s η D : ℝ} (hs : D ≤ |s|) (hηD : η ≤ D / 2 ^ 28)
    (h : |r - s| ≤ 15 / 2 ^ 31 * |s| + η) : |r - s| ≤ 2 ^ (-25 : ℤ) * |s| := by
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
  have : D / 2 ^ 28 ≤ |s| / 2 ^ 28 := by gcongr
  linarith only [h, hηD, this, abs_nonneg s]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- **The two reductions and the kernel in the mode `m`**, at the index `i + o` for the function
`f` (`sin` at `o = 0`, `cos` at `o = 64`): `sin(x + o/64·π/2) = f x`, given for each reduction. -/
private theorem nsMain_gen (m : Mode) {P : NFPoly} (hP : NFInst P)
    {Q : CRTab} {W : CRWords} (hI : CRInst Q W) (x : Binary32)
    (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) (o : BitVec 32) (f : ℝ → ℝ)
    (hf : ∀ (y : ℝ) (K : ℤ) (i : BitVec 32), i.toNat % 256 = (K % 256).toNat →
      ∃ (y' : ℝ) (K' : ℤ), (i + o).toNat % 256 = (K' % 256).toNat ∧
        y' * (128 / Real.pi) - K' = y * (128 / Real.pi) - K ∧ Real.sin y' = f y)
    (hfS : 1 / 2 ^ 32 ≤ |F32.val x| → |F32.val x| < 2 ^ 20 → 1 / 2 ^ 32 ≤ |f (F32.val x)|)
    (hfS61 : 2 ^ 20 ≤ |F32.val x| → 1 / 2 ^ 61 ≤ |f (|F32.val x|)|) :
    -- the fast path
    (ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) →
      Fin64 (nsKM m P (tfRedM m x).1 ((tfRedM m x).2 + o)) ∧
      |val (nsKM m P (tfRedM m x).1 ((tfRedM m x).2 + o)) - f (F32.val x)| ≤
        2 ^ (-25 : ℤ) * |f (F32.val x)|) ∧
    -- the Payne–Hanek path, before the sign
    (¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) →
      Fin64 (nsKM m P (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        ((crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2 + o)) ∧
      |val (nsKM m P (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        ((crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2 + o)) -
          f (|F32.val x|)| ≤ 2 ^ (-25 : ℤ) * |f (|F32.val x|)|) := by
  have hI' := hI
  obtain ⟨-, ⟨hard, hW⟩, -, -, -⟩ := hI'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hlo12 : 1 / 2 ^ 12 ≤ |F32.val x| := by norm_num at hlo ⊢; exact hlo
  have hu0 : (0 : ℝ) ≤ u := by unfold u; positivity
  constructor
  · intro hf20
    have hxs : |F32.val x| < 2 ^ 20 := by
      have := (F32.lt_iff (F32.abs_fin hx) h20f).1 hf20
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hi, hfin, hT, htT⟩ := tfRedM_spec m hx hlo hxs
    obtain ⟨y', K', hi', hyK, hfy⟩ := hf (F32.val x) K _ hi
    have htT4 : |val (tfRedM m x).1 - (y' * (128 / Real.pi) - K')| ≤
        4 * u * |y' * (128 / Real.pi) - K'| + 3 / 2 ^ 78 * |F32.val x| := by
      rw [hyK]
      have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 4 * u by linarith only [hu0])
        (abs_nonneg (F32.val x * (128 / Real.pi) - K))
      linarith only [this, htT]
    have hδ : 3 / 2 ^ 78 * |F32.val x| ≤ 1 / 2 ^ 40 := by
      have : 3 / 2 ^ 78 * |F32.val x| ≤ 3 / 2 ^ 78 * 2 ^ 20 :=
        mul_le_mul_of_nonneg_left hxs.le (by positivity)
      linarith only [this, show (3 : ℝ) / 2 ^ 78 * 2 ^ 20 ≤ 1 / 2 ^ 40 by norm_num]
    obtain ⟨fq, eq⟩ := nsKM_spec m hP hi' hfin (by positivity) hδ (by rw [hyK]; exact hT) htT4
      (ns_fast_eta hlo12)
    rw [hfy] at eq
    have hS := hfS (le_trans (by norm_num) hlo12) hxs
    have hx60 : |F32.val x| / 2 ^ 80 ≤ (1 / 2 ^ 32) / 2 ^ 28 := by
      have : |F32.val x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
      linarith only [this, show (2 : ℝ) ^ 20 / 2 ^ 80 = (1 / 2 ^ 32) / 2 ^ 28 by norm_num]
    exact ⟨fq, ns_rel hS hx60 eq⟩
  · intro hf20
    have hbig : 2 ^ 20 ≤ |F32.val x| := by
      have := not_lt.1 (fun h => hf20 ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crPHM_spec m Mathri.Real.piLo270_lt
      Mathri.Real.lt_piHi270 l0 l1 l2 l3 hrows x hx hbig
    set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
    have hi : (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2.toNat % 256 = (K % 256).toNat := by
      have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
      omega
    obtain ⟨y', K', hi', hyK, hfy⟩ := hf (|F32.val x|) K _ hi
    have htT4 : |val (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 - (y' * (128 / Real.pi) - K')| ≤
        4 * u * |y' * (128 / Real.pi) - K'| + 1 / 2 ^ 94 := by
      rw [hyK]
      have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 4 * u by linarith only [hu0])
        (abs_nonneg (|F32.val x| * (128 / Real.pi) - K))
      linarith only [this, htT]
    have hp4 := Real.pi_lt_d2
    obtain ⟨fq, eq⟩ := nsKM_spec m hP hi' hfin (by positivity) (by norm_num)
      (by rw [hyK]; exact hT.trans (by norm_num)) htT4 (η := 1 / 2 ^ 90) (by nlinarith)
    rw [hfy] at eq
    exact ⟨fq, ns_rel (hfS61 hbig) (by norm_num) eq⟩

/-- `sin` at the index `i`. -/
private theorem hf_sin (y : ℝ) (K : ℤ) (i : BitVec 32) (hi : i.toNat % 256 = (K % 256).toNat) :
    ∃ (y' : ℝ) (K' : ℤ), (i + 0#32).toNat % 256 = (K' % 256).toNat ∧
      y' * (128 / Real.pi) - K' = y * (128 / Real.pi) - K ∧ Real.sin y' = Real.sin y :=
  ⟨y, K, by rw [BitVec.add_zero]; exact hi, rfl, rfl⟩

/-- `cos` at the index `i + 64`. -/
theorem hf_cos (y : ℝ) (K : ℤ) (i : BitVec 32) (hi : i.toNat % 256 = (K % 256).toNat) :
    ∃ (y' : ℝ) (K' : ℤ), (i + 64#32).toNat % 256 = (K' % 256).toNat ∧
      y' * (128 / Real.pi) - K' = y * (128 / Real.pi) - K ∧ Real.sin y' = Real.cos y := by
  obtain ⟨h1, h2⟩ := ns_shift (x := y) hi
  exact ⟨y + Real.pi / 2, K + 64, h1, by exact_mod_cast h2, Real.sin_add_pi_div_two y⟩

/-- **`sinf`'s binary64 result** is within `2^-25·|sin x|` of `sin x`. -/
theorem nsMain_bound (m : Mode) {P : NFPoly} (hP : NFInst P)
    {Q : CRTab} {W : CRWords} (hI : CRInst Q W) (x : Binary32)
    (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (nsMainM m P W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (nsMainM m P W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        Real.sin (F32.val x)| ≤ 2 ^ (-25 : ℤ) * |Real.sin (F32.val x)| := by
  have hlo12 : 1 / 2 ^ 12 ≤ |F32.val x| := by norm_num at hlo ⊢; exact hlo
  obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have hg := nsMain_gen m hP hI x hx hlo 0#32 Real.sin hf_sin
    (fun h1 h2 => (f32_sincos_lower (F32.onGrid_val hx) hlo12 h2).1)
    (fun hb => by
      have := (f32_sincos_lower61 hx (le_trans (by norm_num) hb)).1
      rcases le_or_gt 0 (F32.val x) with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_neg h, Real.sin_neg, abs_neg])
  simp only [BitVec.add_zero] at hg
  unfold nsMainM
  by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
  · simp only [hf, ite_true]
    exact hg.1 hf
  · simp only [hf, ite_false]
    obtain ⟨fq, eq⟩ := hg.2 hf
    by_cases hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary32)
    · simp only [hn, ite_true]
      have hneg : F32.val x < 0 := by
        have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
      rw [abs_of_neg hneg, Real.sin_neg, abs_neg] at eq
      refine ⟨neg_fin fq, ?_⟩
      rw [val_neg fq]
      generalize val (nsKM m P _ _) = q at eq ⊢
      rw [show -q - Real.sin (F32.val x) = -(q - -Real.sin (F32.val x)) by ring, abs_neg]
      exact eq
    · simp only [hn, ite_false]
      have hpos : 0 ≤ F32.val x :=
        not_lt.1 (fun h => hn ((F32.lt_iff hx h0f).2 (by rw [h0v]; push_cast; exact h)))
      rw [abs_of_nonneg hpos] at eq
      exact ⟨fq, eq⟩

/-- **`cosf`'s binary64 result** is within `2^-25·|cos x|` of `cos x`. -/
theorem ncMain_bound (m : Mode) {P : NFPoly} (hP : NFInst P)
    {Q : CRTab} {W : CRWords} (hI : CRInst Q W) (x : Binary32)
    (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (ncMainM m P W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (ncMainM m P W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        Real.cos (F32.val x)| ≤ 2 ^ (-25 : ℤ) * |Real.cos (F32.val x)| := by
  have hlo12 : 1 / 2 ^ 12 ≤ |F32.val x| := by norm_num at hlo ⊢; exact hlo
  have hg := nsMain_gen m hP hI x hx hlo 64#32 Real.cos hf_cos
    (fun h1 h2 => (f32_sincos_lower (F32.onGrid_val hx) hlo12 h2).2.1)
    (fun hb => by
      rw [Real.cos_abs]
      exact (f32_sincos_lower61 hx (le_trans (by norm_num) hb)).2.1)
  unfold ncMainM
  by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
  · simp only [hf, ite_true]
    exact hg.1 hf
  · simp only [hf, ite_false]
    obtain ⟨fq, eq⟩ := hg.2 hf
    rw [Real.cos_abs] at eq
    exact ⟨fq, eq⟩

/-- The non-finite inputs and the signed zeros of `sinf`, in every mode. -/
private theorem nsFM_special (m : Mode) (P : NFPoly) (W : CRWords) :
    (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (nsFM m P W x) = true) ∧
    (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → nsFM m P W x = x) := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((F32.fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold nsFM
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide
  · intro x hx h0
    have hfw := (F32.fin_iff_word x).1 hx
    have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold nsFM
    rw [word_abs_toNat _ (hw x), hinf]
    have ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) := by
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, h0, abs_zero, htv]; norm_num
    simp only [hfinlt, ht, ite_true]

/-- **`sinf` is faithful in every rounding mode**, with no axiom. -/
theorem nsFn_faithful {P : NFPoly} (hP : NFInst P) {Q : CRTab} {W : CRWords} (hI : CRInst Q W)
    (name : String) (m : Mode) : SinSpecFull ((nsFn P W name).runM m) 0 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  have hrun : (nsFn P W name).runM m = nsFM m P W := funext (nsFn_runM m P W name)
  rw [hrun]
  refine ⟨?_, (nsFM_special m P W).1, (nsFM_special m P W).2⟩
  intro x hx
  rw [zpow_zero, one_mul]
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
  unfold nsFM
  rw [word_abs_toNat _ (hw x), hinf]
  simp only [hfinlt, ↓reduceIte]
  by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
  · -- tiny inputs: `x` is `RN(sin x)`
    simp only [ht, ite_true]
    refine ⟨hx, ?_⟩
    by_cases h0 : F32.val x = 0
    · rw [h0, Real.sin_zero, sub_zero, abs_zero]; exact ulp_nonneg32 0
    · have : |F32.val x| < 1 / 4096 := by
        have := (F32.lt_iff (F32.abs_fin hx) htf).1 ht
        rw [F32.val_abs hx, htv] at this; push_cast at this; exact this
      have e := roundAt_sin_tiny (F32.onGrid_val hx) h0 this
      nth_rewrite 1 [← e]
      exact F32.faithful (by rw [sub_self, abs_zero]; linarith [ulp_nonneg32 (Real.sin (F32.val x))])
  have hlo : 1 / 4096 ≤ |F32.val x| := by
    by_contra hc
    push Not at hc
    apply ht
    rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv]; push_cast; exact hc
  simp only [ht, ↓reduceIte]
  obtain ⟨fq, eq⟩ := nsMain_bound m hP hI x hx hlo
  exact rndB_faithful m fq (Real.abs_sin_le_one _) eq

/-- The same in round-to-nearest. -/
theorem nsFn_faithful_rn {P : NFPoly} (hP : NFInst P) {Q : CRTab} {W : CRWords}
    (hI : CRInst Q W) (name : String) : SinSpecFull (nsFn P W name).run 0 := by
  have h := nsFn_faithful hP hI name .nearest
  rwa [show (nsFn P W name).runM .nearest = (nsFn P W name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Sin
