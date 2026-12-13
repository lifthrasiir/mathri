/-
`asinhf_in`, `acoshf_in` and `atanhf_in` (`Mathri.Asinh.F32.IN.Fn`) enclose their functions strictly
(`F32.EnclX`), given the strict axioms of `Mathri.Asinh.F32.IN.TMD`, for any kernels within
`16·2^-53` of the functions (`KerOK`, which `asinhKer_ok` and the like prove of the kernels of
`mathri_<f>f_cr`).

* The kernels' values lie below `2^7`; the axioms' `2^-150` keeps `+0` away from `F`
  (`Mathri.Sinh.kerMain`).
* `asinh` and `atanh` are odd: their ends come from `F32.absTail_enclX` with the axiom at
  `|x|`, and below `2^-12` from the tiny paths (`Mathri.Real.arsinh_tiny`, `artanh_tiny`).
* `acosh` has its own domain: its ends come directly from `F32.tail_enclX`, or from the listed
  cases, checked by running the program (`Mathri.Atan.acosInHardOK`); `acosh 1 = 0` exactly.
-/
module

public import Mathri.Asinh.F32.IN.Fn
import Mathri.Asinh.F32.IN.TMD
public import Mathri.Asinh.F32.Spec
public import Mathri.Sinh.F32.IN.Spec
import Mathri.F32.Decode
import Mathri.F32.Hard
import Mathri.Real.HypTiny

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Log2 Mathri.Sin FloatLib.Floats
open Mathri.F32 (absExF absInShell absInShell_zero absTailF absTail_enclX endsIs endsIs_eq hardWords
  inHardOK tinyAboveF tinyAbove_enclX tinyBelowF tinyBelow_enclX tiny_test word_lt_fin)
open Mathri.F32 (endsW endsW_eq exNone exWordF exWordF_look word_and_abs)
open Mathri.F32 (lookup_mem)
open Mathri.F32 (ax_toNat fin_ax nan_ax word32_toNat wordOf wordOf_toNat)
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (signedKerF signedKer_close dom_ax acosInHardOK val_one_iff)
open Mathri.Sinh (kerMain signedKer_abs)

set_option maxRecDepth 8000

/-! ## Kernels -/

/-- The facts the shells need, from `KerOK`'s bound against `F ≥ 0`, `F ≠ 0`. -/
private theorem kerOK_main {v : Binary64} {F : ℝ} (kf : Fin64 v) (hF0 : 0 ≤ F)
    (kb : |val v - F| ≤ 16 / 2 ^ 53 * F) (kh : val v ≤ 2 ^ 7) (hF : F ≠ 0)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - F| ≤ Mathri.TMD.hypInB 16 F → F32.val y = F) :
    Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (val v) ∧
      |val v - F| ≤ Mathri.TMD.hypInB 16 F ∧ (val v = 0 ∨ F32.val (rndF v) ≠ 0) := by
  have hv0 : 0 ≤ val v := by
    have := (abs_le.1 kb).1
    have : 16 / 2 ^ 53 * F ≤ F := mul_le_of_le_one_left hF0 (by norm_num)
    linarith
  refine kerMain kf (by rwa [abs_of_nonneg hF0]) ?_ hF hp
  rw [abs_of_nonneg hv0]; linarith only [kh]

/-- A signed kernel against an odd `g` with `|g x| = g |x|`, from `KerOK` at `|x|`. -/
private theorem signed_main {ker : BitVec 32 → Binary64} {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t)
    (habs : ∀ t, |g t| = g (|t|)) {x : Binary32} (hx : F32.Fin32 x)
    (kf : Fin64 (ker (wordOf x &&& 0x7fffffff#32))) (hF0 : 0 ≤ g (|F32.val x|))
    (kb : |val (ker (wordOf x &&& 0x7fffffff#32)) - g (|F32.val x|)| ≤ 16 / 2 ^ 53 * g (|F32.val x|))
    (kh : val (ker (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 7) (hF : g (F32.val x) ≠ 0)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - g (F32.val x)| ≤
      Mathri.TMD.hypInB 16 (g (F32.val x)) → F32.val y = g (F32.val x)) :
    Fin64 (signedKerF ker x) ∧ F32.Fin32 (rndF (signedKerF ker x)) ∧
      F32.val (rndF (signedKerF ker x)) = Model.roundAt F32.fmt (val (signedKerF ker x)) ∧
      |val (signedKerF ker x) - g (F32.val x)| ≤ Mathri.TMD.hypInB 16 (g (F32.val x)) ∧
      (val (signedKerF ker x) = 0 ∨ F32.val (rndF (signedKerF ker x)) ≠ 0) := by
  obtain ⟨sf, sb⟩ := signedKer_close hodd hx ⟨kf, kb⟩
  rw [← habs] at sb
  have hv0 : 0 ≤ val (ker (wordOf x &&& 0x7fffffff#32)) := by
    have := (abs_le.1 kb).1
    have : 16 / 2 ^ 53 * g (|F32.val x|) ≤ g (|F32.val x|) := mul_le_of_le_one_left hF0 (by norm_num)
    linarith
  refine kerMain sf sb ?_ hF hp
  rw [signedKer_abs kf, abs_of_nonneg hv0]; linarith only [kh]

private theorem arsinh_abs (t : ℝ) : |Real.arsinh t| = Real.arsinh (|t|) := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arsinh_nonneg_iff.2 h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.arsinh_nonpos_iff.2 h), Real.arsinh_neg]

private theorem artanh_nonneg' {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 ≤ Real.artanh t := by
  have := Real.artanh_lt_artanh (x := 0) (y := t) (by norm_num) h1
  rcases eq_or_lt_of_le h0 with e | e
  · rw [← e, Real.artanh_zero]
  · have := this e; rw [Real.artanh_zero] at this; exact this.le

private theorem artanh_abs {t : ℝ} (h1 : |t| < 1) : |Real.artanh t| = Real.artanh (|t|) := by
  obtain ⟨l, r⟩ := abs_lt.1 h1
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (artanh_nonneg' h r)]
  · have := artanh_nonneg' (neg_nonneg.2 h) (by linarith only [l])
    rw [artanh_odd] at this
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith only [this]), artanh_odd]

/-! ## `asinhf_in` -/

private theorem asinhInG_fin (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) : asinhInG ker ex x = absInShell true tinyBelowF (signedKerF ker) ex x := by
  unfold asinhInG; rw [ite_eq_left (fin_ax hx)]

/-- **The strict enclosure of `arsinh x`** on finite inputs. -/
private theorem asinhIn_enclX {ker : BitVec 32 → Binary64}
    (hk : KerOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.arsinh (|F32.val x|))
      (fun x => F32.val x ≠ 0))
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 16 Real.arsinh (1 / 4096 ≤ ·) hard)
    (hhard : inHardOK true (asinhInG ker ex) hard = true) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (asinhInG ker ex x).1 (asinhInG ker ex x).2.1 (Real.arsinh (F32.val x)) := by
  have hf := word_lt_fin hx
  have hG := asinhInG_fin ker ex hx
  by_cases ht : |F32.val x| < 1 / 4096
  · have ht' := (tiny_test hx).2 ht
    rw [hG]
    unfold absInShell
    simp only [hf, ht', ite_true]
    exact tinyBelow_enclX Real.arsinh_neg (fun t h0 h1 => Mathri.Real.arsinh_tiny h0 h1) hx ht
  have hlo : 1 / 4096 ≤ |F32.val x| := not_lt.1 ht
  have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
  have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs hx
  refine absTail_enclX (F := Real.arsinh) (B := fun t => Mathri.TMD.hypInB 16 (Real.arsinh t))
    (fun t => by simp [Real.arsinh_neg]) (fun t => by
      simp [Mathri.TMD.hypInB, Real.arsinh_neg, abs_neg])
    hx (v := signedKerF ker x)
    (by rw [hG]; unfold absInShell; simp only [hf, ht', ite_true, ite_false])
    (htmd _ (F32.abs_fin hx) (by rw [va]; exact hlo)) (fun hp => ?_) hw hex hhard
  have hx0 : F32.val x ≠ 0 := by intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  obtain ⟨kf, hF0, kb, kh⟩ := hk x hx hx0
  beta_reduce at kf hF0 kb kh
  have hne : Real.arsinh (F32.val x) ≠ 0 := fun e => hx0 (Real.arsinh_eq_zero_iff.1 e)
  exact signed_main Real.arsinh_neg arsinh_abs hx kf hF0 kb kh hne hp

/-- **`asinhf_in`**, given the strict axiom, with its hard cases as exceptions. -/
theorem asinhInFn_spec {W : L64Words} {ker : BitVec 32 → Binary64} (hker : ker = asinhKerF W)
    (hk : KerOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.arsinh (|F32.val x|))
      (fun x => F32.val x ≠ 0))
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 16 Real.arsinh (1 / 4096 ≤ ·) hard)
    (hhard : inHardOK true (asinhInF W ex) hard = true) :
    AsinhSpec32In (asinhInFn W ex name H).run := by
  subst hker
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [asinhInFn_run]; exact asinhIn_enclX hk hw hex htmd hhard hx
  · rw [asinhInFn_run]; unfold asinhInF asinhInG poleF; simp +decide only [ite_true, ite_false, endsW]
  · rw [asinhInFn_run]; unfold asinhInF asinhInG poleF; simp +decide only [ite_true, ite_false, endsW]
  · have h1 := nan_ax hx
    rw [asinhInFn_run]; unfold asinhInF asinhInG poleF
    rw [ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun e => by rw [e] at h1; exact h1 (by decide))]
    decide
  · rw [asinhInFn_run, asinhInF, asinhInG_fin _ _ hx]
    have := absInShell_zero true (signedKerF (asinhKerF W)) ex (tiny := tinyBelowF)
      (fun x hx h0 => ?_) hx h0
    · simp only [Prod.mk.injEq] at this ⊢; exact this
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold tinyBelowF
    rw [word_and_abs _ hw, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## `atanhf_in` -/

/-- `|x| < 1` below the word of `1`. -/
private theorem lt_one_of_ax {x : Binary32} (hx : F32.Fin32 x)
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat) : |F32.val x| < 1 := by
  rw [ax_toNat] at h
  have := F32.word_lt_le32 hx (c := 0x3f800000) (by norm_num) h
  have hw : F32.wordAbs32 (0x3f800000 - 1) = 1 - 1 / 2 ^ 24 := by
    unfold F32.wordAbs32; norm_num
  rw [hw] at this
  linarith only [this]

private theorem atanhInG_dom (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : |F32.val x| < 1) :
    atanhInG ker ex x = absInShell true tinyAboveF (signedKerF ker) ex x := by
  unfold atanhInG; rw [ite_eq_left (lt_one_ax hx h1)]

/-- **The strict enclosure of `artanh x`** on finite inputs of `(-1, 1)`. -/
private theorem atanhIn_enclX {ker : BitVec 32 → Binary64}
    (hk : KerOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.artanh (|F32.val x|))
      (fun x => F32.val x ≠ 0 ∧ |F32.val x| < 1))
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 16 Real.artanh (fun t => 1 / 4096 ≤ t ∧ t < 1) hard)
    (hhard : inHardOK true (atanhInG ker ex) hard = true) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| < 1) :
    F32.EnclX (atanhInG ker ex x).1 (atanhInG ker ex x).2.1 (Real.artanh (F32.val x)) := by
  have hf := word_lt_fin hx
  have hG := atanhInG_dom ker ex hx h1
  by_cases ht : |F32.val x| < 1 / 4096
  · have ht' := (tiny_test hx).2 ht
    rw [hG]
    unfold absInShell
    simp only [hf, ht', ite_true]
    exact tinyAbove_enclX artanh_odd (fun t h0 h1 => Mathri.Real.artanh_tiny h0 h1) hx ht
  have hlo : 1 / 4096 ≤ |F32.val x| := not_lt.1 ht
  have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
  have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs hx
  refine absTail_enclX (F := Real.artanh) (B := fun t => Mathri.TMD.hypInB 16 (Real.artanh t))
    (fun t => by simp [artanh_odd]) (fun t => by simp [Mathri.TMD.hypInB, artanh_odd, abs_neg])
    hx (v := signedKerF ker x)
    (by rw [hG]; unfold absInShell; simp only [hf, ht', ite_true, ite_false])
    (htmd _ (F32.abs_fin hx) (by rw [va]; exact ⟨hlo, h1⟩)) (fun hp => ?_) hw hex hhard
  have hx0 : F32.val x ≠ 0 := by intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  obtain ⟨kf, hF0, kb, kh⟩ := hk x hx ⟨hx0, h1⟩
  beta_reduce at kf hF0 kb kh
  have hne : Real.artanh (F32.val x) ≠ 0 := by
    intro e
    have := artanh_abs h1
    rw [e, abs_zero] at this
    have hp := Real.artanh_lt_artanh (x := 0) (y := |F32.val x|) (by norm_num) h1 (abs_pos.2 hx0)
    rw [Real.artanh_zero] at hp
    linarith only [this, hp]
  obtain ⟨sf, sb⟩ := signedKer_close artanh_odd hx ⟨kf, kb⟩
  rw [← artanh_abs h1] at sb
  have hv0 : 0 ≤ val (ker (wordOf x &&& 0x7fffffff#32)) := by
    have := (abs_le.1 kb).1
    have : 16 / 2 ^ 53 * Real.artanh (|F32.val x|) ≤ Real.artanh (|F32.val x|) :=
      mul_le_of_le_one_left hF0 (by norm_num)
    linarith
  refine kerMain sf sb ?_ hne hp
  rw [signedKer_abs kf, abs_of_nonneg hv0]; linarith only [kh]

/-- **`atanhf_in`**, given the strict axiom, with its hard cases as exceptions. -/
theorem atanhInFn_spec {W : L64Words} {ker : BitVec 32 → Binary64} (hker : ker = atanhKerF W)
    (hk : KerOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.artanh (|F32.val x|))
      (fun x => F32.val x ≠ 0 ∧ |F32.val x| < 1))
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 16 Real.artanh (fun t => 1 / 4096 ≤ t ∧ t < 1) hard)
    (hhard : inHardOK true (atanhInF W ex) hard = true) :
    AtanhSpec32In (atanhInFn W ex name H).run := by
  subst hker
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [atanhInFn_run]; exact atanhIn_enclX hk hw hex htmd hhard hx h1
  · rw [atanhInFn_run]; unfold atanhInF atanhInG poleF; simp +decide only [ite_true, ite_false, endsW]
  · rw [atanhInFn_run]; unfold atanhInF atanhInG poleF; simp +decide only [ite_true, ite_false, endsW]
  · have h : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat :=
      fun h => hx (dom_ax.1 h)
    have h' : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat :=
      fun h' => h (lt_trans h' (by decide))
    have hne : (wordOf x &&& 0x7fffffff#32) ≠ 0x3f800000#32 := by
      intro e; rw [e] at h; exact h (by decide)
    rw [atanhInFn_run]; unfold atanhInF atanhInG poleF
    rw [ite_eq_right h', ite_eq_right hne]
    decide
  · have h1 : |F32.val x| < 1 := by rw [h0, abs_zero]; norm_num
    rw [atanhInFn_run, atanhInF, atanhInG_dom _ _ hx h1]
    have := absInShell_zero true (signedKerF (atanhKerF W)) ex (tiny := tinyAboveF)
      (fun x hx h0 => ?_) hx h0
    · simp only [Prod.mk.injEq] at this ⊢; exact this
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold tinyAboveF
    rw [word_and_abs _ hw, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## `acoshf_in` -/

/-- **The strict enclosure of `arcosh x`** on finite inputs at least `1`. -/
private theorem acoshIn_enclX {ker : BitVec 32 → Binary64}
    (hk : KerOK ker wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x))
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 16 Real.arcosh (1 < ·) hard)
    (hhard : acosInHardOK (acoshInG ker ex) hard = true) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : 1 ≤ F32.val x) :
    F32.EnclX (acoshInG ker ex x).1 (acoshInG ker ex x).2.1 (Real.arcosh (F32.val x)) := by
  have hd := acosh_dom.2 ⟨hx, h1⟩
  by_cases hone : wordOf x = 0x3f800000#32
  · unfold acoshInG
    rw [ite_eq_left hd, ite_eq_left hone, (val_one_iff hx).2 hone,
      (Real.arcosh_eq_zero_iff (le_refl 1)).2 rfl]
    obtain ⟨z0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    have := F32.enclX_self z0
    rw [v0, Rat.cast_zero] at this
    exact this
  have hn1 : F32.val x ≠ 1 := fun h => hone ((val_one_iff hx).1 h)
  have hgt : 1 < F32.val x := lt_of_le_of_ne h1 (Ne.symm hn1)
  have hT := htmd x hx hgt
  have hS : acoshInG ker ex x = absTailF false ex (wordOf x) (wordOf x) (ker (wordOf x)) := by
    unfold acoshInG; rw [ite_eq_left hd, ite_eq_right hone]
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits x) with
  | some y =>
    obtain ⟨l, h⟩ := y
    rw [hl] at hT
    obtain ⟨hE, hN⟩ := hT
    have hmem := lookup_mem hl
    have hm := List.all_eq_true.1 hhard _ hmem
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hm
    obtain ⟨⟨he, n1⟩, n2⟩ := hm
    have e := endsIs_eq he
    rw [e] at he
    simp only [endsIs, Bool.and_eq_true, beq_iff_eq] at he
    have w1 : l < 2 ^ 32 := he.1 ▸ (ExecFloat.Binary.toModel _).toNatBits_lt_two_pow
    have w2 : h < 2 ^ 32 := he.2 ▸ (ExecFloat.Binary.toModel _).toNatBits_lt_two_pow
    rw [e]
    exact ⟨hE, fun hne => hN (fun c => hne (by rw [c])),
      fun _ f e0 => absurd e0 (F32.val_ne_zero_of_nat w1 n1 f),
      fun _ f e0 => absurd e0 (F32.val_ne_zero_of_nat w2 n2 f)⟩
  | none =>
    rw [hl] at hT
    obtain ⟨kf, hF0, kb, kh⟩ := hk x hx h1
    beta_reduce at kf hF0 kb kh
    have hc0 : Real.arcosh (F32.val x) ≠ 0 := by
      intro e0
      have := Real.arcosh_pos hgt
      linarith only [this, e0]
    obtain ⟨kf, rf, rv, kb', kz⟩ :=
      kerOK_main kf hF0 kb kh hc0 (fun y fy hy => absurd hy (not_le.2 (hT y fy)))
    have hc := F32.tail_enclX kf rf rv kz kb' hT
    rw [hS]
    unfold absTailF
    split_ifs
    · exact hc
    have hskip : exWordF ex (wordOf x) = exNone := by
      rw [exWordF_look, exLook_none]
      · rfl
      · intro p hp he
        have := List.all_eq_true.1 hex p hp
        rw [he, wordOf_toNat, hl] at this
        simp at this
    unfold absExF
    simp only [hskip, ↓reduceIte]
    exact hc

/-- **`acoshf_in`**, given the strict axiom, with its hard cases as exceptions. -/
theorem acoshInFn_spec {W : L64Words} {ker : BitVec 32 → Binary64} (hker : ker = acoshKerF W)
    (hk : KerOK ker wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x))
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 16 Real.arcosh (1 < ·) hard)
    (hhard : acosInHardOK (acoshInF W ex) hard = true) :
    AcoshSpec32In (acoshInFn W ex name H).run := by
  subst hker
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · rw [acoshInFn_run]; exact acoshIn_enclX hk hex htmd hhard hx h1
  · rw [acoshInFn_run]; unfold acoshInF acoshInG; simp +decide only [ite_true, ite_false, endsW]
  · have h1 : ¬ (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat :=
      fun h => hx (acosh_dom.1 h)
    have h2 : (wordOf x - 0x3f800000#32) ≠ 0x40000000#32 := by
      intro e
      have ew : ExecFloat.Binary.toNatBits x = 0x7f800000 := by
        have e' := congrArg BitVec.toNat e
        rw [BitVec.toNat_sub, wordOf_toNat] at e'
        have hb := F32.bits32_lt x
        simp only [BitVec.toNat_ofNat] at e'
        omega
      apply hi
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ew]; rfl
    rw [acoshInFn_run]; unfold acoshInF acoshInG
    rw [ite_eq_right h1, ite_eq_right h2]
    decide

end Mathri.Asinh
