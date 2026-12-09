/-
The binary32 `asinh`, `acosh` and `atanh` of `Mathri.Asinh.F32.Fn` against their promises, for any
kernel within `16·2^-53` of the function, relatively (`KerOK`; the kernels of `Fn` are, by
`Mathri.Asinh.asinhKer_ok` and the like).

Without exceptions the programs are faithful with no axiom (`asinhfG_faithful`, …): the bound is
below half an ulp. With the hard cases of `Mathri.TMD.asinhf_tmd` (and `acoshf_tmd`, `atanhf_tmd`)
as exceptions they are correctly rounded (`asinhfG_cr`, …).
-/
import Mathri.Asinh.Spec
import Mathri.Asinh.F32.Fn
import Mathri.Sinh.F32.Spec

namespace Mathri.Asinh

set_option maxRecDepth 10000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (wordOf sgnOr atExF exOf HardOK fin_ax nan_ax nan32_isNaN ZeroOK zeros_of_ok
  bits32_lt ax_toNat wordOf_toNat dom_ax nan32)
open Mathri.Sinh (sgnInf odd_faithful2 odd_cr2 rnd_faithful2 rnd_cr2 nan_ge ulp_nonneg rn_zero)
open Mathri.Exp2 (inf32 ninf32)

/-- A kernel `ker` on the word `wd x`, within `16·2^-53` of `F x ≥ 0` on the inputs `dom`, and
far below the overflow threshold. -/
def KerOK (ker : BitVec 32 → Binary64) (wd : Binary32 → BitVec 32) (F : Binary32 → ℝ)
    (dom : Binary32 → Prop) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → dom x →
    Fin64 (ker (wd x)) ∧ 0 ≤ F x ∧ |val (ker (wd x)) - F x| ≤ 16 / 2 ^ 53 * F x ∧
      val (ker (wd x)) ≤ 2 ^ 7

theorem hi_ok {v : ℝ} (h : v ≤ 2 ^ 7) : v ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  linarith only [h]

theorem b_ok {F : ℝ} (h : 0 ≤ F) : 16 / 2 ^ 53 * F ≤ F / 2 ^ 26 := by linarith only [h]

/-- The words of the finite `x` with `|x| < 1`. -/
theorem lt_one_ax {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| < 1) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat := by
  have h := dom_ax.2 ⟨hx, h1.le⟩
  rw [ax_toNat, show (0x3f800001#32).toNat = 0x3f800001 from rfl] at h
  rw [ax_toNat, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
  by_contra hc
  have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.1 (by omega)
  rw [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at this
  linarith only [this, h1]

/-! ## asinhf -/

theorem asinhfG_ends (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    (hz : ZeroOK (asinhfG ker ex) = true) : AsinhEnds32 (asinhfG ker ex) := by
  refine ⟨?_, ?_, fun x hx => ?_, zeros_of_ok hz⟩
  · unfold asinhfG; simp +decide only [ite_true, ite_false]
  · unfold asinhfG; simp +decide only [ite_true, ite_false]
  · unfold asinhfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN

theorem asinhfG_fin (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    {x : Binary32} (hx : F32.Fin32 x) :
    asinhfG ker ex x = sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32)
      (rndF (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
  unfold asinhfG; rw [ite_eq_left_of_eq_true _ _ (eq_true (fin_ax hx))]

/-- **`asinhf`, faithful** without exceptions, with no axiom. -/
theorem asinhfG_faithful {ker : BitVec 32 → Binary64}
    (hk : KerOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.arsinh |F32.val x|)
      (fun x => F32.val x ≠ 0))
    (hz : ZeroOK (asinhfG ker []) = true) : AsinhSpec32 (asinhfG ker []) 0 := by
  refine ⟨fun x hx => ?_, asinhfG_ends ker [] hz⟩
  by_cases h0 : F32.val x = 0
  · rw [zeros_of_ok hz x hx h0, h0, Real.arsinh_zero, sub_zero, abs_zero]
    exact ⟨hx, mul_nonneg (by positivity) (ulp_nonneg 0)⟩
  rw [asinhfG_fin _ _ hx]
  obtain ⟨fK, hF0, eK, hK⟩ := hk x hx h0
  exact odd_faithful2 Real.arsinh_neg hx fK hF0 eK (b_ok hF0) (hi_ok hK)

/-- **`asinhf`, correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem asinhfG_cr {ker : BitVec 32 → Binary64}
    (hk : KerOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.arsinh |F32.val x|)
      (fun x => F32.val x ≠ 0))
    {hard : List (ℕ × ℕ)} (hok : HardOK hard = true)
    (htmd : Mathri.TMD.HypTMD 16 Real.arsinh (· < 0x7f800000) hard)
    (hz : ZeroOK (asinhfG ker (exOf hard)) = true) : AsinhSpec32CR (asinhfG ker (exOf hard)) := by
  refine ⟨fun x hx => ?_, asinhfG_ends ker _ hz⟩
  by_cases h0 : F32.val x = 0
  · rw [zeros_of_ok hz x hx h0, h0, Real.arsinh_zero, rn_zero]; exact ⟨hx, rfl⟩
  rw [asinhfG_fin _ _ hx]
  obtain ⟨fK, hF0, eK, hK⟩ := hk x hx h0
  exact odd_cr2 Real.arsinh_neg hx fK hF0 (by norm_num) eK (b_ok hF0) (hi_ok hK) hok htmd
    (fin_ax hx)

/-! ## atanhf -/

/-- `artanh` is odd, on all of `ℝ`. -/
theorem artanh_odd (t : ℝ) : Real.artanh (-t) = -Real.artanh t := by
  unfold Real.artanh
  rw [show (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ by rw [inv_div]; ring_nf, Real.sqrt_inv,
    Real.log_inv]

theorem atanhfG_ends (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    (hz : ZeroOK (atanhfG ker ex) = true) : AtanhEnds32 (atanhfG ker ex) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_, zeros_of_ok hz⟩
  · unfold atanhfG; simp +decide only [ite_true, ite_false]
  · unfold atanhfG; simp +decide only [ite_true, ite_false]
  · have h : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat :=
      fun h => hx (dom_ax.1 h)
    have h' : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat :=
      fun h' => h (lt_trans h' (by decide))
    unfold atanhfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact nan32_isNaN
  · unfold atanhfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN

theorem atanhfG_fin (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| < 1) :
    atanhfG ker ex x = sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32)
      (rndF (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
  unfold atanhfG; rw [ite_eq_left_of_eq_true _ _ (eq_true (lt_one_ax hx h1))]

/-- **`atanhf`, faithful** without exceptions, with no axiom. -/
theorem atanhfG_faithful {ker : BitVec 32 → Binary64}
    (hk : KerOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.artanh |F32.val x|)
      (fun x => F32.val x ≠ 0 ∧ |F32.val x| < 1))
    (hz : ZeroOK (atanhfG ker []) = true) : AtanhSpec32 (atanhfG ker []) 0 := by
  refine ⟨fun x hx h1 => ?_, atanhfG_ends ker [] hz⟩
  by_cases h0 : F32.val x = 0
  · rw [zeros_of_ok hz x hx h0, h0, Real.artanh_zero, sub_zero, abs_zero]
    exact ⟨hx, mul_nonneg (by positivity) (ulp_nonneg 0)⟩
  rw [atanhfG_fin _ _ hx h1]
  obtain ⟨fK, hF0, eK, hK⟩ := hk x hx ⟨h0, h1⟩
  exact odd_faithful2 artanh_odd hx fK hF0 eK (b_ok hF0) (hi_ok hK)

/-- **`atanhf`, correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem atanhfG_cr {ker : BitVec 32 → Binary64}
    (hk : KerOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.artanh |F32.val x|)
      (fun x => F32.val x ≠ 0 ∧ |F32.val x| < 1))
    {hard : List (ℕ × ℕ)} (hok : HardOK hard = true)
    (htmd : Mathri.TMD.HypTMD 16 Real.artanh (· < 0x3f800000) hard)
    (hz : ZeroOK (atanhfG ker (exOf hard)) = true) : AtanhSpec32CR (atanhfG ker (exOf hard)) := by
  refine ⟨fun x hx h1 => ?_, atanhfG_ends ker _ hz⟩
  by_cases h0 : F32.val x = 0
  · rw [zeros_of_ok hz x hx h0, h0, Real.artanh_zero, rn_zero]; exact ⟨hx, rfl⟩
  rw [atanhfG_fin _ _ hx h1]
  obtain ⟨fK, hF0, eK, hK⟩ := hk x hx ⟨h0, h1⟩
  exact odd_cr2 artanh_odd hx fK hF0 (by norm_num) eK (b_ok hF0) (hi_ok hK) hok htmd
    (lt_one_ax hx h1)

/-! ## acoshf -/

/-- `acoshf`'s first test: the words `0x3f800000 … 0x7f7fffff`, the finite `x ≥ 1`. -/
theorem acosh_dom {x : Binary32} :
    (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat ↔ F32.Fin32 x ∧ 1 ≤ F32.val x := by
  have hb := bits32_lt x
  have hs : ∀ c : ℕ, c < 2 ^ 32 → ((wordOf x - BitVec.ofNat 32 c).toNat =
      (ExecFloat.Binary.toNatBits x + (2 ^ 32 - c)) % 2 ^ 32) := by
    intro c hc
    rw [BitVec.toNat_sub, wordOf_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; omega
  rw [hs _ (by norm_num), show (0x40000000#32).toNat = 0x40000000 from rfl]
  constructor
  · intro h
    have h1 : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x := by omega
    have h2 : ExecFloat.Binary.toNatBits x < 0x7f800000 := by omega
    have hx : F32.Fin32 x := by apply (F32.fin_iff_word x).2; omega
    refine ⟨hx, ?_⟩
    have hp := (F32.val_word_sign x hx).1 (by omega)
    have hc := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
    rw [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at hc
    rcases Nat.lt_or_ge 0x3f800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h3 | h3
    · have := hc.2.2 h3; rw [abs_of_nonneg hp] at this; exact this.le
    · have := hc.2.1 (by omega); rw [abs_of_nonneg hp] at this; exact this.ge
  · rintro ⟨hx, h1⟩
    have hp : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra hc; have := (F32.val_word_sign x hx).2.1 (by omega); linarith only [this, h1]
    have hf := fin_ax hx
    rw [ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hf
    have hge : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra hc
      have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 (by omega)
      rw [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at this
      have := le_abs_self (F32.val x); linarith
    omega

theorem acoshfG_ends (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) :
    AcoshEnds32 (acoshfG ker ex) := by
  refine ⟨?_, fun x hx hi => ?_⟩
  · unfold acoshfG; simp +decide only [ite_true, ite_false]
  have hb := bits32_lt x
  have h1 : ¬ (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat :=
    fun h => hx (acosh_dom.1 h)
  have h2 : ¬ (wordOf x - 0x3f800000#32).toNat < (0x40000001#32).toNat := by
    intro h
    have e : (wordOf x - 0x3f800000#32).toNat = 0x40000000 := by
      have := h1; simp only [show (0x40000000#32).toNat = 0x40000000 from rfl,
        show (0x40000001#32).toNat = 0x40000001 from rfl] at this h; omega
    have ew : ExecFloat.Binary.toNatBits x = 0x7f800000 := by
      rw [BitVec.toNat_sub, wordOf_toNat] at e; simp only [BitVec.toNat_ofNat] at e; omega
    apply hi
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ew]; rfl
  unfold acoshfG
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  exact nan32_isNaN

theorem acoshfG_fin (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    {x : Binary32} (hx : F32.Fin32 x) (h1 : 1 ≤ F32.val x) :
    acoshfG ker ex x = atExF ex (wordOf x) (rndF (ker (wordOf x))) := by
  unfold acoshfG; rw [ite_eq_left_of_eq_true _ _ (eq_true (acosh_dom.2 ⟨hx, h1⟩))]

/-- **`acoshf`, faithful** without exceptions, with no axiom. -/
theorem acoshfG_faithful {ker : BitVec 32 → Binary64}
    (hk : KerOK ker wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x)) :
    AcoshSpec32 (acoshfG ker []) 0 := by
  refine ⟨fun x hx h1 => ?_, acoshfG_ends ker []⟩
  rw [acoshfG_fin _ _ hx h1, zpow_zero, one_mul]
  obtain ⟨fK, hF0, eK, hK⟩ := hk x hx h1
  exact rnd_faithful2 fK hF0 eK (b_ok hF0) (hi_ok hK)

/-- **`acoshf`, correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem acoshfG_cr {ker : BitVec 32 → Binary64}
    (hk : KerOK ker wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x))
    {hard : List (ℕ × ℕ)} (hok : HardOK hard = true)
    (htmd : Mathri.TMD.HypTMD 16 Real.arcosh (fun w => 0x3f800000 ≤ w ∧ w < 0x7f800000) hard) :
    AcoshSpec32CR (acoshfG ker (exOf hard)) := by
  refine ⟨fun x hx h1 => ?_, acoshfG_ends ker _⟩
  rw [acoshfG_fin _ _ hx h1]
  obtain ⟨fK, hF0, eK, hK⟩ := hk x hx h1
  have hd := acosh_dom.2 ⟨hx, h1⟩
  have hb := bits32_lt x
  have hw : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
    rw [BitVec.toNat_sub, wordOf_toNat] at hd
    simp only [BitVec.toNat_ofNat, show (0x40000000#32).toNat = 0x40000000 from rfl] at hd
    omega
  have h := htmd x hx hw
  rw [← wordOf_toNat] at h
  exact rnd_cr2 fK hF0 (by norm_num) eK (b_ok hF0) (hi_ok hK) hok h

end Mathri.Asinh
