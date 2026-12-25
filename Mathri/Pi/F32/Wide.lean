/-
The binary32 `sinpi`, `cospi` and `tanpi` on a binary64 program `g` of the same function, run on `x` in
binary64: `x` is exact there, so the zeros and the poles of the two are the same, with their signs.

* `wideFn`: `(float)g((double)x)`, faithful for a `g` within `2^26` ulps (`wideFn_spec`);
* `wideInFn`: the ends of `y = g((double)x)` where they pass the neighbour test
  (`Mathri.F32.Nbr`), else a program of enclosures. One range test of `y`'s word sends the zeros, the
  poles and NaN there.

In round-to-nearest only.
-/
module

public import Mathri.Pi.Spec
public import Mathri.F32.NbrIR
public import Mathri.IR.Cold
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.SignBit
import Mathri.F64.EndsZ
import Mathri.F32.EFT
import Mathri.F32.Sign
import Mathri.F32.Cmp
import Mathri.Pi.F32.Red
import Mathri.Pi.F64.Mod1.Red
import Mathri.Pi.F64.Mod1.Shell

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The conversions at the special values -/

/-- `x` in binary64 is finite only if `x` is. -/
private theorem fin_of_ext {x : Binary32} (h : Fin64 (extF x)) : F32.Fin32 x := by
  unfold Fin64 ExecFloat.Binary.isFinite extF at h
  exact Model.isFinite_of_isFinite_cast (by decide)
    ((congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).symm.trans h)

private theorem rnd_nan {y : Binary64} (h : ExecFloat.Binary.isNaN y = true) :
    ExecFloat.Binary.isNaN (rndF y) = true := by
  unfold ExecFloat.Binary.isNaN rndF
  exact (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h _)

private theorem ext_zeros : ∀ s < 2,
    ExecFloat.Binary.toNatBits (extF (ExecFloat.Binary.ofNatBits (s * 2 ^ 31))) = s * 2 ^ 63 := by decide +kernel

private theorem val32_ge {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨z, hz⟩ := grid149 (F32.onGrid_val hx)
  have := ge_of_mul_pow hz h
  rwa [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at this

/-- The sign survives. -/
private theorem ext_sign {x : Binary32} (hx : F32.Fin32 x) :
    ExecFloat.Binary.toNatBits (extF x) / 2 ^ 63 = ExecFloat.Binary.toNatBits x / 2 ^ 31 := by
  obtain ⟨h1, h2, h3, h4⟩ := F32.val_word_sign x hx
  have hw := F32.bits32_lt x
  have hW := toNatBits_lt64 (extF x)
  obtain ⟨fX, vX⟩ := ext_spec hx
  by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · obtain ⟨s, hs, e⟩ : ∃ s < 2, ExecFloat.Binary.toNatBits x = s * 2 ^ 31 :=
      ⟨ExecFloat.Binary.toNatBits x / 2 ^ 31, by omega, by omega⟩
    have := ext_zeros s hs
    rw [← e, ExecFloat.Binary.ofNatBits_toNatBits] at this
    rw [this, e]; omega
  · have hv := h3 h0
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (extF x) % 2 ^ 63 := by
      by_contra hc
      have := abs_val_lt_of_word (x := extF x) (by omega)
      rw [vX] at this
      have h5 := val32_ge hx hv
      have h6 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 149 := by
        rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact absurd (this.trans_le (h6.trans h5)) (lt_irrefl _)
    have hs := sp64_val_sign fX hn
    have ha : 0 ≤ wordAbs (ExecFloat.Binary.toNatBits (extF x) % 2 ^ 63) := by unfold wordAbs; positivity
    rw [vX] at hs
    split_ifs at hs with hlt
    · have : 0 ≤ F32.val x := by rw [hs, one_mul]; exact ha
      have : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
        by_contra hc; exact hv (le_antisymm (h2 (by omega)) this)
      omega
    · have : F32.val x ≤ 0 := by rw [hs, neg_one_mul]; exact neg_nonpos.2 ha
      have : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := fun hc => hv (le_antisymm this (h1 hc))
      omega

/-- The words of the results at the zeros and the poles. -/
private theorem rnd_words : ∀ s < 2,
    ExecFloat.Binary.toNatBits (rndF (ExecFloat.Binary.ofNatBits (s * 2 ^ 63))) = s * 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits (rndF (ExecFloat.Binary.ofNatBits (0x7ff0000000000000 + s * 2 ^ 63))) =
      0x7f800000 + s * 2 ^ 31 := by decide +kernel

private theorem rnd_word0 {y : Binary64} {s : ℕ} (hs : s < 2)
    (h : ExecFloat.Binary.toNatBits y = s * 2 ^ 63) : ExecFloat.Binary.toNatBits (rndF y) = s * 2 ^ 31 := by
  rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h]; exact (rnd_words s hs).1

private theorem rnd_wordI {y : Binary64} {s : ℕ} (hs : s < 2)
    (h : ExecFloat.Binary.toNatBits y = 0x7ff0000000000000 + s * 2 ^ 63) :
    ExecFloat.Binary.toNatBits (rndF y) = 0x7f800000 + s * 2 ^ 31 := by
  rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h]; exact (rnd_words s hs).2

/-! ## One double, rounded -/

/-- `(float)g((double)x)`. -/
def wideFn (g : Fn1D) (gname name : String) : Fn1 :=
  ⟨name, .rnd (.call (ps := [.f64]) gname .hot g.body (.tcons (.ext (v# 0)) .tnil))⟩

theorem wideFn_run (g : Fn1D) (gname name : String) (x : Binary32) :
    (wideFn g gname name).run x = rndF (g.run (extF x)) := (rfl)

/-- A value within `2^26` binary64 ulps, relatively. -/
private theorem acc_near {y : Binary64} {v : ℝ} {p : ℤ} (h : Acc64 (some p) y v)
    (hlo : 1 / 2 ^ 149 ≤ |v|) : |val y - v| ≤ 2 ^ p * (1 / 2 ^ 52 * |v|) := by
  refine h.2.trans (mul_le_mul_of_nonneg_left ?_ (two_zpow_pos p).le)
  obtain ⟨c, hc, hu, -, -⟩ := ulp_spec v
  obtain ⟨E, h1, h2⟩ := exists_mem_Ico_zpow (x := |v|) (y := 2) (lt_of_lt_of_le (by norm_num) hlo) (by norm_num)
  have hE : -150 ≤ E := by
    by_contra hE
    have h3 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-150 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (-150 : ℤ) < 1 / 2 ^ 149 := by norm_num
    exact absurd (h2.trans_le (h3.trans (h4.le.trans hlo))) (lt_irrefl _)
  have h5 := ulp_le_of_lt (v := v) (fun h => by rw [h, abs_zero] at hlo; norm_num at hlo) (E := E + 1) (by omega) h2
  refine h5.trans ?_
  rw [show E + 1 - 53 = E + -52 by ring, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
  linarith only [h1]

/-- Rounded to binary32, it is faithful. -/
private theorem wide_acc {y : Binary64} {v : ℝ} {p : ℤ} (hp : p ≤ 26) (h : Acc64 (some p) y v)
    (hlo : 1 / 2 ^ 149 ≤ |v|) (hhi : |v| ≤ 2 ^ 25) : Acc32 (some 0) (rndF y) v := by
  have e := acc_near h hlo
  have h1 : (2 : ℝ) ^ p ≤ 2 ^ (26 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / 2 ^ 52 * |v|)
  norm_num at h2
  have e' : |val y - v| ≤ 1 / 2 ^ 26 * |v| := by norm_num; linarith only [e, h2]
  have hy : |val y| ≤ 2 ^ (127 : ℤ) := by
    have := abs_le_of_sub e'
    norm_num at this hhi ⊢; linarith only [this, hhi]
  obtain ⟨fr, vr⟩ := rnd_spec h.1 hy
  refine ⟨fr, ?_⟩
  change |F32.val (rndF y) - v| ≤ (2 : ℝ) ^ (0 : ℤ) * F32.ulp v
  rw [vr, zpow_zero, one_mul]
  refine F32.faithful (e'.trans ?_)
  have := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this
  linarith only [this, abs_nonneg v]

/-- What the functions are at a binary32 off their zeros and poles. -/
theorem wide_bounds {A : ℝ} (hg : F32.OnGrid A) :
    ((∀ n : ℤ, A ≠ n) → 1 / 2 ^ 149 ≤ |Real.sin (Real.pi * A)|) ∧
    ((∀ n : ℤ, A ≠ n + 1 / 2) → 1 / 2 ^ 149 ≤ |Real.cos (Real.pi * A)|) ∧
    ((∀ n : ℤ, 2 * A ≠ n) → 1 / 2 ^ 149 ≤ |Real.tan (Real.pi * A)| ∧ |Real.tan (Real.pi * A)| ≤ 2 ^ 25) := by
  have gen : (∀ n : ℤ, 2 * A ≠ n) → 1 / 2 ^ 148 ≤ |Real.sin (Real.pi * A)| ∧ 1 / 2 ^ 24 ≤ |Real.cos (Real.pi * A)| := by
    intro h
    have h1 := sincos_pi_lower hg h
    have hc : |Real.cos (Real.pi * A)| = |Real.cos (Real.pi * |A|)| := by
      rcases abs_choice A with e | e <;> rw [e]
      rw [mul_neg, Real.cos_neg]
    refine ⟨h1.trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)), ?_⟩
    rw [hc]
    refine cos_pi_lower ?_ (abs_nonneg A) ?_
    · rcases abs_choice A with e | e <;> rw [e]
      · exact hg
      · exact F32.onGrid_neg hg
    · intro n hn
      rcases abs_choice A with e | e <;> rw [e] at hn
      · exact h n hn
      · exact h (-n) (by push_cast; linarith only [hn])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases h2 : ∀ n : ℤ, 2 * A ≠ n
    · exact le_trans (by norm_num) (gen h2).1
    · push Not at h2
      obtain ⟨n, hn⟩ := h2
      rcases Int.even_or_odd' n with ⟨m, e | e⟩
      · exact absurd (by rw [e] at hn; push_cast at hn; linarith only [hn]) (h m)
      · have hA : A = m + 1 / 2 := by rw [e] at hn; push_cast at hn; linarith only [hn]
        have : |Real.sin (Real.pi * A)| = 1 := by
          rw [hA, show Real.pi * ((m : ℝ) + 1 / 2) = Real.pi / 2 + m * Real.pi by ring, Real.sin_add_int_mul_pi,
            Real.sin_pi_div_two, mul_one, abs_zpow, abs_neg, abs_one, one_zpow]
        rw [this]; norm_num
  · by_cases h2 : ∀ n : ℤ, 2 * A ≠ n
    · exact le_trans (by norm_num) (gen h2).2
    · push Not at h2
      obtain ⟨n, hn⟩ := h2
      rcases Int.even_or_odd' n with ⟨m, e | e⟩
      · have hA : A = m := by rw [e] at hn; push_cast at hn; linarith only [hn]
        have : |Real.cos (Real.pi * A)| = 1 := by
          rw [hA, show Real.pi * (m : ℝ) = 0 + m * Real.pi by ring, Real.cos_add_int_mul_pi, Real.cos_zero, mul_one,
            abs_zpow, abs_neg, abs_one, one_zpow]
        rw [this]; norm_num
      · exact absurd (by rw [e] at hn; push_cast at hn; linarith only [hn]) (h m)
  · obtain ⟨g1, g2⟩ := gen h
    have hcp : 0 < |Real.cos (Real.pi * A)| := lt_of_lt_of_le (by norm_num) g2
    rw [Real.tan_eq_sin_div_cos, abs_div]
    constructor
    · rw [le_div_iff₀ hcp]
      have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi * A)) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 149)
      refine this.trans (le_trans (by norm_num) g1)
    · rw [div_le_iff₀ hcp]
      have := Real.abs_sin_le_one (Real.pi * A)
      linarith only [this, g2]

/-- **The rounded value of a binary64 program is a faithful binary32 one.** -/
theorem wideFn_spec {w : PiFn} {g : Fn1D} {p : ℤ} (hp : p ≤ 26) (h : PiSpec64 w g.run (some p))
    (gname name : String) : PiSpec32 w (wideFn g gname name).run (some 0) := by
  have nan : ∀ {f : Binary64 → Binary64}, (∀ X, ¬ Fin64 X → ExecFloat.Binary.isNaN (f X) = true) →
      ∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (rndF (f (extF x))) = true :=
    fun hf x hx => rnd_nan (hf _ fun h => hx (fin_of_ext h))
  have one : ∀ {v : ℝ}, |v| ≤ 1 → |v| ≤ 2 ^ 25 := fun h => h.trans (by norm_num)
  cases w
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => by rw [wideFn_run]; exact nan h3 x hx⟩ <;>
      obtain ⟨fX, vX⟩ := ext_spec hx <;> rw [wideFn_run]
    · have := h1 _ fX (by rwa [vX])
      rw [vX] at this
      exact wide_acc hp this ((wide_bounds (F32.onGrid_val hx)).1 hn) (one (Real.abs_sin_le_one _))
    · have := h2 _ fX n (by rw [vX, hn])
      unfold zeroOf64 at this
      have hw := F32.bits32_lt x
      rw [ext_sign hx] at this
      exact rnd_word0 (by omega) this
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => by rw [wideFn_run]; exact nan h3 x hx⟩ <;>
      obtain ⟨fX, vX⟩ := ext_spec hx <;> rw [wideFn_run]
    · have := h1 _ fX (by rwa [vX])
      rw [vX] at this
      exact wide_acc hp this ((wide_bounds (F32.onGrid_val hx)).2.1 hn) (one (Real.abs_cos_le_one _))
    · have := h2 _ fX n (by rw [vX, hn])
      have := rnd_word0 (s := 0) (by norm_num) (this.trans (by norm_num))
      rwa [zero_mul] at this
  · obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_,
      fun x hx => by rw [wideFn_run]; exact nan h4 x hx⟩ <;>
      obtain ⟨fX, vX⟩ := ext_spec hx <;> rw [wideFn_run]
    · have := h1 _ fX (by rwa [vX])
      rw [vX] at this
      obtain ⟨b1, b2⟩ := (wide_bounds (F32.onGrid_val hx)).2.2 hn
      exact wide_acc hp this b1 b2
    · have := h2 _ fX n (by rw [vX, hn])
      rw [ext_sign hx] at this
      exact rnd_word0 (Nat.mod_lt _ (by norm_num)) this
    · have := h3 _ fX n (by rw [vX, hn])
      exact rnd_wordI (Nat.mod_lt _ (by norm_num)) this

/-! ## The ends -/

/-- `24·2^52 + δ·2^53` for `δ = 2^-23`. -/
def wNbrWide : BitVec 64 := 0x0180000040000000#64

/-- `2^-125`, and the span of the words up to `2^127`. -/
def wWideLo : BitVec 64 := 0x3820000000000000#64
def wWideSpan : BitVec 64 := 0x0c60000000000000#64

/-- The ends of `y = g((double)x)`, or `slow` of `x`. -/
def wideInFn (g : Fn1D) (gname : String) (slow : Fn1I) (sname name : String) : Fn1I :=
  ⟨name, .let_ (.call (ps := [.f64]) gname .hot g.body (.tcons (.ext (v# 0)) .tnil))
    (.ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wWideLo)) (.word wWideSpan)) true)
      (F32.nbrF32IR wNbrWide .zero (slow.cold sname (v# 4)))
      (slow.cold sname (v# 1)))⟩

/-- The range test. -/
def wideOK (y : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64) - wWideLo).toNat < wWideSpan.toNat

instance (y : Binary64) : Decidable (wideOK y) := by unfold wideOK; infer_instance

theorem wideInFn_run (g : Fn1D) (gname : String) (slow : Fn1I) (sname name : String) (x : Binary32) :
    (wideInFn g gname slow sname name).run x =
      if wideOK (g.run (extF x)) then F32.nbrSel32 (F32.nbrF32 wNbrWide (g.run (extF x))) (slow.run x)
      else slow.run x := by
  unfold Fn1I.run Exp.eval wideInFn wideOK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [F32.nbrF32IR_eval (z := slow.run x) wNbrWide _ _ (fun a b c => rfl)]
  split_ifs with a b b
  · rfl
  · exact absurd a b
  · exact absurd b a
  · rfl

private theorem wideOK_word {y : Binary64} (h : wideOK y) :
    0x3820000000000000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x47e0000000000000 := by
  have hw := toNatBits_lt64 y
  unfold wideOK at h
  rw [BitVec.toNat_sub, toNat_and_mag64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show wWideLo.toNat = 0x3820000000000000 from rfl, show wWideSpan.toNat = 0x0c60000000000000 from rfl] at h
  omega

/-- **The ends enclose strictly**, on any binary64 program within 8 ulps. -/
theorem wideInFn_spec {w : PiFn} {g : Fn1D} {p : ℤ} (hp : p ≤ 3) (h : PiSpec64 w g.run (some p))
    {slow : Fn1I} (hs : PiSpec32In w slow.run) (gname sname name : String) :
    PiSpec32In w (wideInFn g gname slow sname name).run := by
  -- off the zeros and the poles
  have main : ∀ {x : Binary32} {v : ℝ}, Acc64 (some p) (g.run (extF x)) v → 1 / 2 ^ 149 ≤ |v| → |v| ≤ 2 ^ 25 →
      F32.EnclX (slow.run x).1 (slow.run x).2 v →
      F32.EnclX ((wideInFn g gname slow sname name).run x).1 ((wideInFn g gname slow sname name).run x).2 v := by
    intro x v ha hlo hhi hsl
    rw [wideInFn_run]
    split_ifs with hw
    · refine F32.nbrSel32_enclX (fun ht => ?_) hsl
      obtain ⟨w1, w2⟩ := wideOK_word hw
      have e := acc_near ha hlo
      have h1 : (2 : ℝ) ^ p ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / 2 ^ 52 * |v|)
      norm_num at h2
      have e' : |val (g.run (extF x)) - v| ≤ 1 / 2 ^ 49 * |v| := by norm_num; linarith only [e, h2]
      have hvy : |v| ≤ (1 + 1 / 2 ^ 40) * |val (g.run (extF x))| := by
        have := abs_sub_abs_le_abs_sub v (val (g.run (extF x))); rw [abs_sub_comm] at this
        linarith only [this, e', abs_nonneg v]
      have b1 := (le_abs_of_word ha.1 (T := 898) (by norm_num) (by omega)).1
      have b2 := abs_lt_of_word ha.1 (T := 1150) (by norm_num) (by omega)
      refine F32.nbr_enclX32 (D := 2 ^ 30) (ε := 1 / 2 ^ 48 - 1 / 2 ^ 52) (by decide) (by norm_num) (by norm_num) ha.1
        (le_trans (by norm_num) b1) (b2.le.trans (by norm_num)) ?_ (by norm_num) ht
      linarith only [e', hvy, abs_nonneg (val (g.run (extF x)))]
    · exact hsl
  -- the test fails on the words of the zeros, the infinities and NaN
  have off : ∀ {x : Binary32}, ¬ wideOK (g.run (extF x)) →
      (wideInFn g gname slow sname name).run x = slow.run x := by
    intro x hx; rw [wideInFn_run, ite_eq_right hx]
  have offz : ∀ {x : Binary32} {s : ℕ}, s < 2 → ExecFloat.Binary.toNatBits (g.run (extF x)) = s * 2 ^ 63 →
      (wideInFn g gname slow sname name).run x = slow.run x := fun hs e => off fun hw => by
    obtain ⟨w1, -⟩ := wideOK_word hw
    rw [e] at w1; omega
  have offi : ∀ {x : Binary32} {s : ℕ}, s < 2 →
      ExecFloat.Binary.toNatBits (g.run (extF x)) = 0x7ff0000000000000 + s * 2 ^ 63 →
      (wideInFn g gname slow sname name).run x = slow.run x := fun hs e => off fun hw => by
    obtain ⟨-, w2⟩ := wideOK_word hw
    rw [e] at w2; omega
  have offn : ∀ {x : Binary32}, ExecFloat.Binary.isNaN (g.run (extF x)) = true →
      (wideInFn g gname slow sname name).run x = slow.run x := fun e => off fun hw => by
    obtain ⟨-, w2⟩ := wideOK_word hw
    exact sp64_nan_not_fin e ((fin_iff_word64 _).2 (by omega))
  have one : ∀ {v : ℝ}, |v| ≤ 1 → |v| ≤ 2 ^ 25 := fun h => h.trans (by norm_num)
  cases w
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, s2, s3⟩ := hs
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · obtain ⟨fX, vX⟩ := ext_spec hx
      have := h1 _ fX (by rwa [vX])
      rw [vX] at this
      exact main this ((wide_bounds (F32.onGrid_val hx)).1 hn) (one (Real.abs_sin_le_one _)) (s1 x hx hn)
    · obtain ⟨fX, vX⟩ := ext_spec hx
      have := h2 _ fX n (by rw [vX, hn])
      unfold zeroOf64 at this
      rw [offz (by have := toNatBits_lt64 (extF x); omega) this]; exact s2 x hx n hn
    · rw [offn (h3 _ fun h => hx (fin_of_ext h))]; exact s3 x hx
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, s2, s3⟩ := hs
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · obtain ⟨fX, vX⟩ := ext_spec hx
      have := h1 _ fX (by rwa [vX])
      rw [vX] at this
      exact main this ((wide_bounds (F32.onGrid_val hx)).2.1 hn) (one (Real.abs_cos_le_one _)) (s1 x hx hn)
    · obtain ⟨fX, vX⟩ := ext_spec hx
      have := h2 _ fX n (by rw [vX, hn])
      rw [offz (s := 0) (by norm_num) (this.trans (by norm_num))]; exact s2 x hx n hn
    · rw [offn (h3 _ fun h => hx (fin_of_ext h))]; exact s3 x hx
  · obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨s1, s2, s3, s4⟩ := hs
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · obtain ⟨fX, vX⟩ := ext_spec hx
      have := h1 _ fX (by rwa [vX])
      rw [vX] at this
      obtain ⟨b1, b2⟩ := (wide_bounds (F32.onGrid_val hx)).2.2 hn
      exact main this b1 b2 (s1 x hx hn)
    · obtain ⟨fX, vX⟩ := ext_spec hx
      rw [offz (Nat.mod_lt _ (by norm_num)) (h2 _ fX n (by rw [vX, hn]))]; exact s2 x hx n hn
    · obtain ⟨fX, vX⟩ := ext_spec hx
      rw [offi (Nat.mod_lt _ (by norm_num)) (h3 _ fX n (by rw [vX, hn]))]; exact s3 x hx n hn
    · rw [offn (h4 _ fun h => hx (fin_of_ext h))]; exact s4 x hx

end Mathri.Pi
