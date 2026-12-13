/-
`atanf_in`, `asinf_in` and `acosf_in` (`Mathri.Atan.F32.IN.Fn`) enclose their functions strictly
(`F32.EnclX`), given the strict axioms of `Mathri.Atan.F32.IN.TMD`.

* The kernels of `mathri_<f>f_cr` are within `12·2^-53·|F|` of `F` (`atanKer_spec`, `asinKer_spec`,
  `acosKer_spec`); the axioms' `2^-150` beyond that keeps `+0` away from `F`, so `|v| > 2^-150`
  (`F32.inMainV`).
* `atan` and `asin` are odd: their ends come from `F32.absTail_enclX` with the axiom at `|x|`,
  and below `2^-12` from the tiny paths of `Mathri.Sin.F32.IN.Tiny` (`Mathri.Real.arctan_tiny`,
  `Mathri.Real.arcsin_tiny`).
* `acos` is neither: its axiom lists both signs, and its ends come directly from
  `F32.tail_enclX`, or from the listed cases, checked by running the program (`acosInHardOK`).
-/
module

public import Mathri.Atan.F32.IN.Fn
public import Mathri.Atan.F32.IN.TMD
public import Mathri.Atan.F32.Spec
public import Mathri.Atan.F32.AsinKer
public import Mathri.F32.InTiny
import Mathri.Real.ArcTiny
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (absExF absInShell absInShell_nan absInShell_zero absTailF absTail_enclX endsIs
  endsIs_eq hardWords inHardOK inMainV tinyAboveF tinyAbove_enclX tinyBelowF tinyBelow_enclX
  tiny_test word_lt_fin)
open Mathri.F32 (Ends32 endsW endsW_eq exNone exWordF exWordF_look word_and_abs)
open Mathri.F32 (lookup_mem)
open Mathri.F32 (fin_ax nan_ax word32_toNat wordOf wordOf_toNat)
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-! ## Kernels -/

/-- A kernel on `|x|` within `e` of `g(|x|)`, signed, is within `e` of `g(x)` for an odd `g`. -/
theorem signedKer_close {ker : BitVec 32 → Binary64} {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t)
    {x : Binary32} (hx : F32.Fin32 x) {e : ℝ}
    (hK : Fin64 (ker (wordOf x &&& 0x7fffffff#32)) ∧
      |val (ker (wordOf x &&& 0x7fffffff#32)) - g (|F32.val x|)| ≤ e) :
    Fin64 (signedKerF ker x) ∧ |val (signedKerF ker x) - g (F32.val x)| ≤ e := by
  obtain ⟨kf, kb⟩ := hK
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  unfold signedKerF
  rw [wordOf_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  split_ifs with hs
  · rw [abs_of_nonneg (s1 hs)] at kb; exact ⟨kf, kb⟩
  · have hn := s2 (by omega)
    rw [abs_of_nonpos hn] at kb
    rw [hodd] at kb
    refine ⟨F64.neg_fin kf, ?_⟩
    rw [F64.val_neg kf, show -val (ker (wordOf x &&& 0x7fffffff#32)) - g (F32.val x) =
      -(val (ker (wordOf x &&& 0x7fffffff#32)) - -g (F32.val x)) by ring, abs_neg]
    exact kb

/-- The facts on a kernel value that the shells need, from its bound `12·2^-53·|F|`. -/
theorem kerMain {v : Binary64} {F : ℝ} (kf : Fin64 v) (kb : |val v - F| ≤ 12 / 2 ^ 53 * |F|)
    (hF2 : |F| ≤ 4) (hF0 : F ≠ 0)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - F| ≤ Mathri.TMD.arcInB F → F32.val y = F) :
    Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (val v) ∧
      |val v - F| ≤ Mathri.TMD.arcInB F ∧ (val v = 0 ∨ F32.val (rndF v) ≠ 0) := by
  have hb : 12 / 2 ^ 53 * |F| ≤ 1 := by
    have : (12 : ℝ) / 2 ^ 53 * 4 ≤ 1 := by norm_num
    nlinarith only [this, hF2, abs_nonneg F]
  have hv2 : |val v| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val v) F
    have : (8 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, kb, hb, hF2, abs_sub_abs_le_abs_sub (val v) F]
  obtain ⟨kf, rf, rv, kb', kz⟩ := inMainV kf kb hv2 hF0 hp
  exact ⟨kf, rf, rv, kb', .inr (rv ▸ F32.rn_ne_zero kz)⟩

/-- The strict axiom at `x` in the form `absTail_enclX` takes. -/
private theorem arcInB_eq (F : ℝ) : Mathri.TMD.arcInB F = 12 / 2 ^ 53 * |F| + 1 / 2 ^ 150 := rfl

private theorem atB_abs {F : ℝ} (h : 0 ≤ F) : atB F = 12 / 2 ^ 53 * |F| := by
  rw [abs_of_nonneg h]; rfl

/-! ## `atanf_in` -/

private theorem atanInG_fin (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) : atanInG ker ex x = absInShell true tinyBelowF (signedKerF ker) ex x := by
  have h := fin_ax hx
  unfold atanInG
  rw [ite_eq_right]
  intro e; rw [e] at h; exact absurd h (by decide)

private theorem arctan_ne_zero {t : ℝ} (h : t ≠ 0) : Real.arctan t ≠ 0 := by
  intro e
  rcases lt_or_gt_of_ne h with h | h
  · have := Real.arctan_strictMono h; rw [Real.arctan_zero, e] at this; exact lt_irrefl _ this
  · have := Real.arctan_strictMono h; rw [Real.arctan_zero, e] at this; exact lt_irrefl _ this

/-- **The strict enclosure of `arctan x`** on finite inputs. -/
private theorem atanIn_enclX {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.ArcInTMD Real.arctan (1 / 4096 ≤ ·) hard)
    (hhard : inHardOK true (atanInF W ex) hard = true) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (atanInF W ex x).1 (atanInF W ex x).2.1 (Real.arctan (F32.val x)) := by
  have hf := word_lt_fin hx
  have hG := atanInG_fin (atanKerF W) ex hx
  by_cases ht : |F32.val x| < 1 / 4096
  · have ht' := (tiny_test hx).2 ht
    rw [atanInF, hG]
    unfold absInShell
    simp only [hf, ht', ite_true]
    exact tinyBelow_enclX Real.arctan_neg (fun t h0 h1 => ⟨(Mathri.Real.arctan_tiny h0 h1).1.le, (Mathri.Real.arctan_tiny h0 h1).2⟩) hx ht
  have hlo : 1 / 4096 ≤ |F32.val x| := not_lt.1 ht
  have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
  have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs hx
  refine absTail_enclX (F := Real.arctan) (B := fun t => Mathri.TMD.arcInB (Real.arctan t))
    (fun t => by simp [Real.arctan_neg]) (fun t => by simp [Mathri.TMD.arcInB, Mathri.TMD.atanfB,
      Real.arctan_neg, abs_neg])
    hx (v := signedKerF (atanKerF W) x)
    (by rw [atanInF, hG]; unfold absInShell; simp only [hf, ht', ite_true, ite_false])
    (htmd _ (F32.abs_fin hx) (by rw [va]; exact hlo)) (fun hp => ?_) hw hex hhard
  obtain ⟨kf, kb⟩ := signedKer_close Real.arctan_neg hx (atanKer_spec hI hx)
  have h0 : 0 ≤ Real.arctan |F32.val x| := Real.arctan_nonneg.2 (abs_nonneg _)
  rw [atB_abs h0, show |Real.arctan (|F32.val x|)| = |Real.arctan (F32.val x)| by
    rcases le_total 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.arctan_neg, abs_neg]] at kb
  have hx0 : F32.val x ≠ 0 := by intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  refine kerMain kf kb ?_ (arctan_ne_zero hx0) hp
  have h1 := Real.arctan_lt_pi_div_two (F32.val x)
  have h2 := Real.neg_pi_div_two_lt_arctan (F32.val x)
  rw [abs_le]; constructor <;> linarith only [h1, h2, Real.pi_lt_four]

private theorem atanInG_nan (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (atanInG ker ex x).1 = true ∧
      ExecFloat.Binary.isNaN (atanInG ker ex x).2.1 = true := by
  have h1 := nan_ax hx
  unfold atanInG
  rw [ite_eq_right]
  · exact absInShell_nan _ _ _ _ (F32.nan_not_fin hx)
  · intro e; rw [e] at h1; exact h1 (by decide)

/-- **`atanf_in`**, given the strict axiom, with its hard cases as exceptions. -/
theorem atanInFn_spec {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.ArcInTMD Real.arctan (1 / 4096 ≤ ·) hard)
    (hhard : inHardOK true (atanInF W ex) hard = true) :
    AtanSpec32In (atanInFn W ex name H).run := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [atanInFn_run]; exact atanIn_enclX hI hw hex htmd hhard hx
  · rw [atanInFn_run]; unfold atanInF atanInG atanInfF; simp +decide only [ite_true, endsW]
  · rw [atanInFn_run]; unfold atanInF atanInG atanInfF; simp +decide only [ite_true, ite_false, endsW]
  · rw [atanInFn_run]; exact atanInG_nan _ _ hx
  · rw [atanInFn_run, atanInF, atanInG_fin _ _ hx]
    have := absInShell_zero true (signedKerF (atanKerF W)) ex (tiny := tinyBelowF)
      (fun x hx h0 => ?_) hx h0
    · simp only [Prod.mk.injEq] at this ⊢; exact this
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold tinyBelowF
    rw [word_and_abs _ hw, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## `asinf_in` -/

private theorem asinInG_dom (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    asinInG ker ex x = absInShell true tinyAboveF (signedKerF ker) ex x := by
  unfold asinInG; rw [ite_eq_left (dom_ax.2 ⟨hx, h1⟩)]

private theorem arcsin_abs (t : ℝ) : |Real.arcsin t| = Real.arcsin |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.2 h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.arcsin_nonpos.2 h), Real.arcsin_neg]

/-- **The strict enclosure of `arcsin x`** on finite inputs of `[-1, 1]`. -/
private theorem asinIn_enclX {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.ArcInTMD Real.arcsin (fun t => 1 / 4096 ≤ t ∧ t ≤ 1) hard)
    (hhard : inHardOK true (asinInF W ex) hard = true) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| ≤ 1) :
    F32.EnclX (asinInF W ex x).1 (asinInF W ex x).2.1 (Real.arcsin (F32.val x)) := by
  have hf := word_lt_fin hx
  have hG := asinInG_dom (asinKerF W) ex hx h1
  by_cases ht : |F32.val x| < 1 / 4096
  · have ht' := (tiny_test hx).2 ht
    rw [asinInF, hG]
    unfold absInShell
    simp only [hf, ht', ite_true]
    exact tinyAbove_enclX Real.arcsin_neg (fun t h0 h1 => ⟨(Mathri.Real.arcsin_tiny h0 h1).1, (Mathri.Real.arcsin_tiny h0 h1).2.le⟩) hx ht
  have hlo : 1 / 4096 ≤ |F32.val x| := not_lt.1 ht
  have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
  have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs hx
  refine absTail_enclX (F := Real.arcsin) (B := fun t => Mathri.TMD.arcInB (Real.arcsin t))
    (fun t => by simp [Real.arcsin_neg]) (fun t => by simp [Mathri.TMD.arcInB, Mathri.TMD.atanfB,
      Real.arcsin_neg, abs_neg])
    hx (v := signedKerF (asinKerF W) x)
    (by rw [asinInF, hG]; unfold absInShell; simp only [hf, ht', ite_true, ite_false])
    (htmd _ (F32.abs_fin hx) (by rw [va]; exact ⟨hlo, h1⟩)) (fun hp => ?_) hw hex hhard
  obtain ⟨kf, kb⟩ := signedKer_close Real.arcsin_neg hx (asinKer_spec hI hx h1)
  rw [atB_abs (Real.arcsin_nonneg.2 (abs_nonneg _)), ← arcsin_abs, abs_abs] at kb
  have hx0 : F32.val x ≠ 0 := by intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  have hs0 : Real.arcsin (F32.val x) ≠ 0 := by
    intro e
    have := arcsin_abs (F32.val x)
    rw [e, abs_zero] at this
    have h' := Real.arcsin_pos.2 (abs_pos.2 hx0)
    linarith only [this, h']
  refine kerMain kf kb ?_ hs0 hp
  rw [arcsin_abs]
  have := Real.arcsin_le_pi_div_two |F32.val x|
  linarith only [this, Real.pi_lt_four]

/-- **`asinf_in`**, given the strict axiom, with its hard cases as exceptions. -/
theorem asinInFn_spec {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.ArcInTMD Real.arcsin (fun t => 1 / 4096 ≤ t ∧ t ≤ 1) hard)
    (hhard : inHardOK true (asinInF W ex) hard = true) :
    AsinSpec32In (asinInFn W ex name H).run := by
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [asinInFn_run]; exact asinIn_enclX hI hw hex htmd hhard hx h1
  · rw [asinInFn_run]
    unfold asinInF asinInG
    rw [ite_eq_right (fun h => hx (dom_ax.1 h))]
    decide
  · have h1 : |F32.val x| ≤ 1 := by rw [h0, abs_zero]; norm_num
    rw [asinInFn_run, asinInF, asinInG_dom _ _ hx h1]
    have := absInShell_zero true (signedKerF (asinKerF W)) ex (tiny := tinyAboveF)
      (fun x hx h0 => ?_) hx h0
    · simp only [Prod.mk.injEq] at this ⊢; exact this
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold tinyAboveF
    rw [word_and_abs _ hw, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## `acosf_in` -/

/-- A program on the listed cases of `acos` (keys of both signs): the listed ends, neither a zero. -/
def acosInHardOK (S : Binary32 → Ends32) (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    endsIs (S (ExecFloat.Binary.ofNatBits p.1)) p.2.1 p.2.2 && p.2.1 % 2 ^ 31 != 0 &&
      p.2.2 % 2 ^ 31 != 0

/-- `x = 1` exactly at the word of `1`. -/
theorem val_one_iff {x : Binary32} (hx : F32.Fin32 x) :
    F32.val x = 1 ↔ wordOf x = 0x3f800000#32 := by
  obtain ⟨o1, o2⟩ := F32.one32_spec
  have hw1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) =
      0x3f800000 := F32.bits_lt32 _ (by norm_num)
  constructor
  · intro h
    obtain ⟨-, hlt⟩ := F32.word_pos hx (by rw [h]; norm_num)
    have e := F32.val_eq_wordVal hx (by omega)
    have e1 := F32.val_eq_wordVal o1 (by rw [hw1]; norm_num)
    rw [hw1, o2] at e1
    have hwx : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) 0x3f800000 with c | c | c
      · have := F32.wordVal_lt c; linarith only [this, e, e1, h]
      · exact c
      · have := F32.wordVal_lt c; linarith only [this, e, e1, h]
    apply BitVec.eq_of_toNat_eq
    rw [wordOf_toNat, hwx]; rfl
  · intro h
    have hwx : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
      rw [← wordOf_toNat, h]; rfl
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hwx, o2]

/-- **The strict enclosure of `arccos x`** on finite inputs of `[-1, 1]`. -/
private theorem acosIn_enclX {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.ArcInTMD Real.arccos (fun t => |t| ≤ 1 ∧ t ≠ 1) hard)
    (hhard : acosInHardOK (acosInF W ex) hard = true) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| ≤ 1) :
    F32.EnclX (acosInF W ex x).1 (acosInF W ex x).2.1 (Real.arccos (F32.val x)) := by
  have hd := dom_ax.2 ⟨hx, h1⟩
  by_cases hone : wordOf x = 0x3f800000#32
  · unfold acosInF acosInG
    rw [ite_eq_left hd, ite_eq_left hone, (val_one_iff hx).2 hone, Real.arccos_one]
    obtain ⟨z0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    have := F32.enclX_self z0
    rw [v0, Rat.cast_zero] at this
    exact this
  have hn1 : F32.val x ≠ 1 := fun h => hone ((val_one_iff hx).1 h)
  have hT := htmd x hx ⟨h1, hn1⟩
  have hS : acosInF W ex x = absTailF false ex (wordOf x) (wordOf x) (acosKerF W (wordOf x)) := by
    unfold acosInF acosInG; rw [ite_eq_left hd, ite_eq_right hone]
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
    obtain ⟨kf, kb⟩ := acosKer_spec hI hx h1
    have hF0 := Real.arccos_nonneg (F32.val x)
    rw [atB_abs hF0] at kb
    have hF2 : |Real.arccos (F32.val x)| ≤ 4 := by
      rw [abs_of_nonneg hF0]; linarith only [Real.arccos_le_pi (F32.val x), Real.pi_lt_four]
    have hc0 : Real.arccos (F32.val x) ≠ 0 := by
      intro e0
      have := Real.arccos_eq_zero.1 e0
      have h1' := (abs_le.1 h1).2
      exact hn1 (le_antisymm h1' this)
    obtain ⟨kf, rf, rv, kb', kz⟩ :=
      kerMain kf kb hF2 hc0 (fun y fy hy => absurd hy (not_le.2 (hT y fy)))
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

/-- **`acosf_in`**, given the strict axiom, with its hard cases as exceptions. -/
theorem acosInFn_spec {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.ArcInTMD Real.arccos (fun t => |t| ≤ 1 ∧ t ≠ 1) hard)
    (hhard : acosInHardOK (acosInF W ex) hard = true) :
    AcosSpec32In (acosInFn W ex name H).run := by
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · rw [acosInFn_run]; exact acosIn_enclX hI hex htmd hhard hx h1
  · rw [acosInFn_run]
    unfold acosInF acosInG
    rw [ite_eq_right (fun h => hx (dom_ax.1 h))]
    decide

end Mathri.Atan
