/-
The binary32 `sinpi`, `cospi` and `tanpi` on a binary64 program `g` of the same function, run on `x` in
binary64: `x` is exact there, so the zeros and the poles of the two are the same, with their signs.

* `wideFn`: `(float)g((double)x)`, faithful for a `g` within `2^26` ulps (`wideFn_spec`), on the main path of
  `g` alone: no binary32 is too small for it, and from `2^24` on `x` is a zero to it;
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
import Mathri.F32.Class
import Mathri.Pi.F32.Red
import Mathri.Pi.F64.Mod1.Red
import Mathri.Pi.F64.Mod1.Shell
import Mathri.Cos.F32.IN.Spec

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

/-- `x`, or the zero of its sign from `2^24` on, where `x` is an even integer. -/
def wideArg (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat then x
  else ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat

/-- The binary64 program with the main path `m` (`Mod1D.sinMainIR` and so on), on every argument: a
binary32 is never outside the range that `m` covers, but from `2^43` on. -/
def wideD (m : Exp [.u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) m)

/-- `(float)m((double)x)`, with `x` reduced to a zero from `2^24` on; NaN for the infinities and NaN. No
argument takes another program, so that the SPMD versions keep their speed on every input; the test of
`2^24` is a branch in scalar code only, where a select would cost latency. -/
def wideFn (m : Exp [.u64, .u64, .f64] .f64) (gname name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0))
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
      (.note (.rem "\n|x| >= 2^24 is an even integer: the argument becomes the zero of its sign.") <|
      .let_ "sg" (.and (v# 1) (.word 0x80000000#32))
      (.let_ "wa" (.ite (.expect (.ult (v# 1) (.word 0x4b800000#32)) true) (v# 2) (v# 0))
        (.rnd (.call (ps := [.f64]) (params := ["x"]) gname .hot (wideD m) (.tcons (.ext (.ofBits (v# 0))) .tnil)))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))⟩

/-- The main path `m` computes `f`. -/
def WideIR (m : Exp [.u64, .u64, .f64] .f64) (f : Binary64 → Binary64) : Prop :=
  ∀ (ax : BitVec 64) (x : Binary64), m.evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons ax (.cons (bits64 x) (.cons x .nil))) = f x

theorem wideFn_run {m : Exp [.u64, .u64, .f64] .f64} {f : Binary64 → Binary64} (hm : WideIR m f)
    (gname name : String) (x : Binary32) : (wideFn m gname name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
        rndF (f (extF (wideArg x)))
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
  have h32 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x)]
  unfold Fn1.run Exp.eval wideFn wideD
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  split_ifs with h1 h2
  · refine congrArg rndF ((hm _ _).trans ?_)
    unfold wideArg; rw [ite_eq_left h2, h32, ExecFloat.Binary.ofNatBits_toNatBits]; rfl
  · refine congrArg rndF ((hm _ _).trans ?_)
    unfold wideArg; rw [ite_eq_right h2]; rfl
  · rfl

/-- **`wideArg`**: `x` below `2^24`, else a zero of its sign and `x` an even integer. -/
private theorem wideArg_spec {x : Binary32} (hx : F32.Fin32 x) :
    (wideArg x = x ∧ |F32.val x| < 2 ^ 24) ∨
      (∃ m : ℤ, F32.val x = 2 * m) ∧ F32.Fin32 (wideArg x) ∧ F32.val (wideArg x) = 0 ∧
        ExecFloat.Binary.toNatBits (wideArg x) / 2 ^ 31 = ExecFloat.Binary.toNatBits x / 2 ^ 31 := by
  have hw := F32.bits32_lt x
  have h24 : F32.wordAbs32 0x4b800000 = 2 ^ 24 := by unfold F32.wordAbs32; norm_num
  obtain ⟨c1, c2, c3⟩ := F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)
  rw [h24] at c1 c2 c3
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  unfold wideArg
  rw [e1, show (0x4b800000#32).toNat = 0x4b800000 from rfl]
  split_ifs with h
  · exact .inl ⟨rfl, c1 h⟩
  · right
    have hge : (2 : ℝ) ^ (24 : ℤ) ≤ |F32.val x| := by
      rw [show (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 by norm_num]
      rcases Nat.lt_or_ge 0x4b800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact (c3 h').le
      · exact (c2 (by omega)).ge
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 hge
    have z : ∀ s < 2, ExecFloat.Binary.toNatBits x / 2 ^ 31 = s →
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat = s * 2 ^ 31 := by
      intro s hs he
      have hb : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
      have k := Nat.and_two_pow (ExecFloat.Binary.toNatBits x) 31
      rw [BitVec.toNat_and, hb, show (0x80000000#32).toNat = 2 ^ 31 from rfl, k, Nat.testBit_eq_decide_div_mod_eq, he]
      rcases (by omega : s = 0 ∨ s = 1) with e | e <;> rw [e] <;> rfl
    refine ⟨⟨n, by rw [hn]; norm_num; ring⟩, ?_⟩
    have hs : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by omega
    rw [z _ hs rfl]
    obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    obtain ⟨nf, nv⟩ := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
    push_cast at zv nv
    rcases (by omega : ExecFloat.Binary.toNatBits x / 2 ^ 31 = 0 ∨ ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1) with e | e <;>
      rw [e]
    · exact ⟨zf, zv, by decide +kernel⟩
    · exact ⟨nf, nv, by decide +kernel⟩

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

/-- `f` is the function `w` within `2^p` ulps, with its zeros and poles, at a zero and on
`2^-150 ≤ |x| < 2^43`: `Mod1D.sinMain_spec` and so on. -/
def PiOn : PiFn → (Binary64 → Binary64) → ℤ → Prop
  | .sin, f, p => ∀ x, Fin64 x → (val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|) → |val x| < 2 ^ 43 →
      ((∀ n : ℤ, val x ≠ n) → Acc64 (some p) (f x) (Real.sin (Real.pi * val x))) ∧
        ∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (f x) = zeroOf64 x
  | .cos, f, p => ∀ x, Fin64 x → (val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|) → |val x| < 2 ^ 43 →
      ((∀ n : ℤ, val x ≠ n + 1 / 2) → Acc64 (some p) (f x) (Real.cos (Real.pi * val x))) ∧
        ∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (f x) = 0
  | .tan, f, p => ∀ x, Fin64 x → (val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|) → |val x| < 2 ^ 43 →
      ((∀ n : ℤ, 2 * val x ≠ n) → Acc64 (some p) (f x) (Real.tan (Real.pi * val x))) ∧
        (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (f x) =
          (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
        ∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (f x) =
          0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63

/-- **The rounded value of a binary64 program is a faithful binary32 one.** -/
theorem wideFn_spec {w : PiFn} {m : Exp [.u64, .u64, .f64] .f64} {f : Binary64 → Binary64} (hm : WideIR m f)
    {p : ℤ} (hp : p ≤ 26) (h : PiOn w f p) (gname name : String) :
    PiSpec32 w (wideFn m gname name).run (some 0) := by
  have nan : ∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN ((wideFn m gname name).run x) = true := by
    intro x hx
    rw [wideFn_run hm, ite_eq_right]
    · decide
    · have hw := F32.bits32_lt x
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact fun h => hx (F32.fin_of_magword h)
  have run : ∀ x : Binary32, F32.Fin32 x → (wideFn m gname name).run x = rndF (f (extF (wideArg x))) := by
    intro x hx
    rw [wideFn_run hm, ite_eq_left]
    have hw := F32.bits32_lt x
    have h1 := (F32.fin_iff_word x).1 hx
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]
    omega
  -- the argument of `f`: `x`, or a zero of its sign
  have arg : ∀ x : Binary32, F32.Fin32 x → ∃ X, X = extF (wideArg x) ∧ Fin64 X ∧
      (val X = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val X|) ∧ |val X| < 2 ^ 43 ∧
      ExecFloat.Binary.toNatBits X / 2 ^ 63 = ExecFloat.Binary.toNatBits x / 2 ^ 31 ∧
      ∃ j : ℤ, F32.val x = val X + 2 * j := by
    intro x hx
    refine ⟨_, rfl, ?_⟩
    rcases wideArg_spec hx with ⟨e, hs⟩ | ⟨⟨j, hj⟩, fz, vz, sz⟩
    · obtain ⟨fX, vX⟩ := ext_spec hx
      rw [e]
      refine ⟨fX, ?_, by rw [vX]; exact hs.trans (by norm_num), ext_sign hx, 0, by rw [vX]; push_cast; ring⟩
      rw [vX]
      by_cases h0 : F32.val x = 0
      · exact .inl h0
      · exact .inr (le_trans (by norm_num) (val32_ge hx h0))
    · obtain ⟨fX, vX⟩ := ext_spec fz
      rw [vz] at vX
      exact ⟨fX, .inl vX, by rw [vX, abs_zero]; positivity, (ext_sign fz).trans sz, j, by rw [vX, hj]; ring⟩
  have one : ∀ {v : ℝ}, |v| ≤ 1 → |v| ≤ 2 ^ 25 := fun h => h.trans (by norm_num)
  cases w
  · refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, nan⟩ <;>
      obtain ⟨X, eX, fX, hd, hh, sX, j, vj⟩ := arg x hx <;> rw [run x hx, ← eX] <;>
      obtain ⟨h1, h2⟩ := h X fX hd hh
    · have hv : Real.sin (Real.pi * F32.val x) = Real.sin (Real.pi * val X) := by
        rw [vj, show Real.pi * (val X + 2 * j) = Real.pi * val X + j * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]
      have := h1 fun n e => hn (n + 2 * j) (by rw [vj, e]; push_cast; ring)
      rw [← hv] at this
      exact wide_acc hp this ((wide_bounds (F32.onGrid_val hx)).1 hn) (one (Real.abs_sin_le_one _))
    · have := h2 (n - 2 * j) (by push_cast; linarith only [vj, hn])
      unfold zeroOf64 at this
      have hw := F32.bits32_lt x
      rw [sX] at this
      exact rnd_word0 (by omega) this
  · refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, nan⟩ <;>
      obtain ⟨X, eX, fX, hd, hh, sX, j, vj⟩ := arg x hx <;> rw [run x hx, ← eX] <;>
      obtain ⟨h1, h2⟩ := h X fX hd hh
    · have hv : Real.cos (Real.pi * F32.val x) = Real.cos (Real.pi * val X) := by
        rw [vj, show Real.pi * (val X + 2 * j) = Real.pi * val X + j * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      have := h1 fun n e => hn (n + 2 * j) (by rw [vj, e]; push_cast; ring)
      rw [← hv] at this
      exact wide_acc hp this ((wide_bounds (F32.onGrid_val hx)).2.1 hn) (one (Real.abs_cos_le_one _))
    · have := h2 (n - 2 * j) (by push_cast; linarith only [vj, hn])
      have := rnd_word0 (s := 0) (by norm_num) (this.trans (by norm_num))
      rwa [zero_mul] at this
  · have par : ∀ n j : ℤ, (n - 2 * j).natAbs % 2 = n.natAbs % 2 := fun n j => by omega
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, nan⟩ <;>
      obtain ⟨X, eX, fX, hd, hh, sX, j, vj⟩ := arg x hx <;> rw [run x hx, ← eX] <;>
      obtain ⟨h1, h2, h3⟩ := h X fX hd hh
    · have hv : Real.tan (Real.pi * F32.val x) = Real.tan (Real.pi * val X) := by
        rw [vj, show Real.pi * (val X + 2 * j) = Real.pi * val X + ((2 * j : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.tan_add_int_mul_pi]
      have := h1 fun n e => hn (n + 4 * j) (by rw [vj]; push_cast; linarith only [e])
      rw [← hv] at this
      obtain ⟨b1, b2⟩ := (wide_bounds (F32.onGrid_val hx)).2.2 hn
      exact wide_acc hp this b1 b2
    · have := h2 (n - 2 * j) (by push_cast; linarith only [vj, hn])
      rw [sX, Nat.add_mod, par, ← Nat.add_mod] at this
      exact rnd_word0 (Nat.mod_lt _ (by norm_num)) this
    · have := h3 (n - 2 * j) (by push_cast; linarith only [vj, hn])
      rw [par] at this
      exact rnd_wordI (Nat.mod_lt _ (by norm_num)) this

/-! ## The ends -/

/-- `24·2^52 + δ·2^53` for `δ = 2^-23`. -/
def wNbrWide : BitVec 64 := 0x0180000040000000#64

/-- `2^-125`, and the span of the words up to `2^127`. -/
def wWideLo : BitVec 64 := 0x3820000000000000#64
def wWideSpan : BitVec 64 := 0x0c60000000000000#64

/-- `slow` of `x`, called by all lanes at once in the SPMD versions. -/
def wideSlow {Γ : List Ty} (slow : Fn1I) (sname : String) (x : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f32]) (params := ["x"]) sname .dontCare slow.body (.tcons x .tnil)

/-- `|x|` in `[lo, 2^24)`, on the words. -/
def wideInR (lo : BitVec 32) (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - lo).toNat < (0x4b800000#32 - lo).toNat

instance (lo : BitVec 32) (x : Binary32) : Decidable (wideInR lo x) := by unfold wideInR; infer_instance

/-- From where `wideInFn` runs the kernel: `cospi` is in `[1⁻, 1]` below `2^-14`. -/
def wideLo : PiFn → BitVec 32
  | .cos => 0x38800000#32
  | _ => 0#32

/-- The ends out of `[wideLo w, 2^24)`, by selects on the word of `x`, so that the SPMD versions have no
branch on which lanes these are: the zero of the sign of `x`, or for `cospi` 1 and, for `x ≠ 0` below
`2^-14`, `1⁻`. The infinities and NaN go to `slow`. -/
def wideOutIR (w : PiFn) (slow : Fn1I) (sname : String) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Outside the range of the kernel, by the word of x; infinities and NaN take the slow path.") <|
  .let_ "ux" (.bits (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
    (match w with
      | .cos => .tcons (.ofBits (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x387fffff#32)) (.word 0x3f7fffff#32)
          (.word 0x3f800000#32))) (.tcons (.ofBits (.word 0x3f800000#32)) .tnil)
      | _ => .let_ "z" (.ofBits (.and (v# 1) (.word 0x80000000#32))) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
    (wideSlow slow sname (v# 2))

/-- The ends of `y = g((double)x)` for `|x|` in `[lo, 2^24)`, where they fail `slow` of `x`, and out of the
range `out`. -/
def wideInFn (g : Fn1D) (lo : BitVec 32) (gname : String) (out : Exp [.f32] (.tup [.f32, .f32])) (slow : Fn1I)
    (sname name : String) : Fn1I :=
  ⟨name, .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word lo))
      (.word (0x4b800000#32 - lo))) true)
    (.note (.rem "The binary64 value y. If no binary32 number is within its error, the ends are the two") <|
    .note (.rem "neighbours of y in binary32; otherwise the slow path.") <|
    .let_ "y" (.call (ps := [.f64]) (params := ["x"]) gname .hot g.body (.tcons (.ext (v# 0)) .tnil))
      (.ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wWideLo)) (.word wWideSpan)) true)
        (F32.nbrF32IR wNbrWide .zero (wideSlow slow sname (v# 4)))
        (wideSlow slow sname (v# 1))))
    out⟩

/-- The range test. -/
def wideOK (y : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64) - wWideLo).toNat < wWideSpan.toNat

instance (y : Binary64) : Decidable (wideOK y) := by unfold wideOK; infer_instance

theorem wideInFn_run (g : Fn1D) (lo : BitVec 32) (gname : String)
    (out : Exp [.f32] (.tup [.f32, .f32])) (slow : Fn1I) (sname name : String) (x : Binary32) :
    (wideInFn g lo gname out slow sname name).run x =
      if wideInR lo x then
        if wideOK (g.run (extF x)) then F32.nbrSel32 (F32.nbrF32 wNbrWide (g.run (extF x))) (slow.run x)
        else slow.run x
      else (Fn1I.mk name out).run x := by
  unfold Fn1I.run Exp.eval wideInFn wideOK wideInR wideSlow
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [F32.nbrF32IR_eval (z := slow.run x) wNbrWide _ _ (fun a b c => rfl)]
  split_ifs with a b c c
  · rfl
  · exact absurd b c
  · exact absurd c b
  · rfl
  · rfl

/-- The values of `wideOutIR`. -/
theorem wideOut_run (w : PiFn) (slow : Fn1I) (sname name : String) (x : Binary32) :
    (Fn1I.mk name (wideOutIR w slow sname)).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
        match w with
        | .cos => (ExecFloat.Binary.ofNatBits (if ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) -
            1#32).toNat < (0x387fffff#32).toNat then 0x3f7fffff#32 else 0x3f800000#32).toNat,
            ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat)
        | _ => (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat,
            ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat)
      else slow.run x := by
  unfold Fn1I.run Exp.eval wideOutIR wideSlow
  cases w <;> simp only [Exp.evalP, Env.get, decide_eq_true_eq] <;> split_ifs <;> rfl

/-- **Out of the range** the selects keep the promise, given that `slow` does. -/
theorem wideOut_spec {w : PiFn} {slow : Fn1I} (hs : PiSpec32In w slow.run) (sname name : String) :
    PiSpec32In w fun x => if wideInR (wideLo w) x then slow.run x
      else (Fn1I.mk name (wideOutIR w slow sname)).run x := by
  have e1 : ∀ x : Binary32, (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := fun x => by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x),
      show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  -- the value where the range test fails, and what fails
  have cases3 : ∀ {x : Binary32} {P : Binary32 × Binary32 → Prop}, P (slow.run x) →
      (F32.Fin32 x → (ExecFloat.Binary.toNatBits x % 2 ^ 31 < (wideLo w).toNat ∨
        0x4b800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) → P ((Fn1I.mk name (wideOutIR w slow sname)).run x)) →
      P (if wideInR (wideLo w) x then slow.run x else (Fn1I.mk name (wideOutIR w slow sname)).run x) := by
    intro x P h1 h2
    split_ifs with hr
    · exact h1
    · by_cases hx : F32.Fin32 x
      · refine h2 hx ?_
        have hw := F32.bits32_lt x
        have hl : (wideLo w).toNat ≤ 0x38800000 := by cases w <;> decide
        unfold wideInR at hr
        rw [BitVec.toNat_sub, BitVec.toNat_sub, e1, show (0x4b800000#32).toNat = 0x4b800000 from rfl] at hr
        omega
      · rw [wideOut_run, ite_eq_right]
        · exact h1
        · rw [e1, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]
          have := (F32.fin_iff_word x).not.1 hx
          have := F32.bits32_lt x
          omega
  -- from `2^24` on: an even integer, and the zero of the sign of `x`
  have big : ∀ {x : Binary32}, F32.Fin32 x → 0x4b800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      (∃ m : ℤ, F32.val x = 2 * m) ∧ ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat : Binary32) =
          ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31 := by
    intro x hx h
    have hz : wideArg x = ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat := by
      unfold wideArg; rw [ite_eq_right]; rw [e1, show (0x4b800000#32).toNat = 0x4b800000 from rfl]; omega
    have c := F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)
    rw [show F32.wordAbs32 0x4b800000 = 2 ^ 24 by unfold F32.wordAbs32; norm_num] at c
    rcases wideArg_spec hx with ⟨-, h1⟩ | ⟨h1, f, v, sg⟩
    · exfalso
      rcases Nat.lt_or_ge 0x4b800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact absurd (c.2.2 h') (not_lt.2 h1.le)
      · exact absurd (c.2.1 (by omega)) h1.ne
    · refine ⟨h1, ?_⟩
      rw [← hz]
      have h0 : ExecFloat.Binary.toNatBits (wideArg x) % 2 ^ 31 = 0 := by
        by_contra hc; exact (F32.val_word_sign _ f).2.2.1 hc v
      omega
  have fin : ∀ {x : Binary32}, F32.Fin32 x →
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by
    intro x hx
    have := (F32.fin_iff_word x).1 hx
    rw [e1, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]; omega
  cases w
  · obtain ⟨s1, s2, s3⟩ := hs
    have b : ∀ {x : Binary32}, ExecFloat.Binary.toNatBits x % 2 ^ 31 < (wideLo .sin).toNat ∨
        0x4b800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → 0x4b800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
      fun h => h.resolve_left (Nat.not_lt_zero _)
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · refine cases3 (P := fun y => F32.EnclX y.1 y.2 _) (s1 x hx hn) fun _ h => ?_
      obtain ⟨⟨m, hm⟩, -⟩ := big hx (b h)
      exact absurd (by rw [hm]; push_cast; ring) (hn (2 * m))
    · refine cases3 (P := fun y => ExecFloat.Binary.toNatBits y.1 = _ ∧ ExecFloat.Binary.toNatBits y.2 = _)
        (s2 x hx n hn) fun _ h => ?_
      rw [wideOut_run, ite_eq_left (fin hx)]
      exact ⟨(big hx (b h)).2, (big hx (b h)).2⟩
    · exact cases3 (P := fun y => ExecFloat.Binary.isNaN y.1 = true ∧ ExecFloat.Binary.isNaN y.2 = true)
        (s3 x hx) fun h => absurd h hx
  · obtain ⟨s1, s2, s3⟩ := hs
    obtain ⟨fo, vo⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · refine cases3 (P := fun y => F32.EnclX y.1 y.2 _) (s1 x hx hn) fun _ h => ?_
      rw [wideOut_run, ite_eq_left (fin hx)]
      dsimp only
      have hw := F32.bits32_lt x
      rcases h with h | h
      · -- tiny
        rw [show (wideLo .cos).toNat = 0x38800000 from rfl] at h
        have ht : |F32.val x| < 1 / 2 ^ 14 := by
          have := (F32.word_cmp32 hx (c := 0x38800000) (by norm_num)).1 h
          rwa [show F32.wordAbs32 0x38800000 = 1 / 2 ^ 14 by unfold F32.wordAbs32; norm_num] at this
        have key := Mathri.Cos.cosTiny_enclX_at hx (t := Real.pi * F32.val x) (by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          have := mul_lt_mul'' Real.pi_lt_d2 ht Real.pi_pos.le (abs_nonneg _)
          linarith only [this]) (by simp [Real.pi_ne_zero])
        unfold Mathri.Cos.cosTinyF at key
        rw [e1, show (1#32).toNat = 1 from rfl] at key
        rw [BitVec.toNat_sub, e1, show (1#32).toNat = 1 from rfl, show (0x387fffff#32).toNat = 0x387fffff from rfl]
        by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
        · rw [ite_eq_left (by omega)] at key
          rw [ite_eq_right (by omega)]; exact key
        · rw [ite_eq_right (by omega)] at key
          rw [ite_eq_left (by omega)]; exact key
      · obtain ⟨⟨m, hm⟩, -⟩ := big hx h
        have hc : Real.cos (Real.pi * F32.val x) = 1 := by
          rw [hm, show Real.pi * (2 * (m : ℝ)) = m * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]
        rw [BitVec.toNat_sub, e1, show (1#32).toNat = 1 from rfl, show (0x387fffff#32).toNat = 0x387fffff from rfl,
          ite_eq_right (by omega), hc]
        have := F32.enclX_self fo
        rwa [vo, Rat.cast_one] at this
    · refine cases3 (P := fun y => ExecFloat.Binary.toNatBits y.1 = _ ∧ ExecFloat.Binary.toNatBits y.2 = _)
        (s2 x hx n hn) fun _ h => ?_
      exfalso
      rcases h with h | h
      · rw [show (wideLo .cos).toNat = 0x38800000 from rfl] at h
        have ht := (F32.word_cmp32 hx (c := 0x38800000) (by norm_num)).1 h
        rw [show F32.wordAbs32 0x38800000 = 1 / 2 ^ 14 by unfold F32.wordAbs32; norm_num, hn, abs_lt] at ht
        have h1 : (-1 : ℝ) < n := by linarith only [ht.1]
        have h2 : (n : ℝ) < 0 := by linarith only [ht.2]
        have h1 : (-1 : ℤ) < n := by exact_mod_cast h1
        have h2 : n < (0 : ℤ) := by exact_mod_cast h2
        omega
      · obtain ⟨⟨m, hm⟩, -⟩ := big hx h
        have : (4 * m : ℤ) = 2 * n + 1 := by
          have : (4 * m : ℝ) = 2 * n + 1 := by linarith only [hm, hn]
          exact_mod_cast this
        omega
    · exact cases3 (P := fun y => ExecFloat.Binary.isNaN y.1 = true ∧ ExecFloat.Binary.isNaN y.2 = true)
        (s3 x hx) fun h => absurd h hx
  · obtain ⟨s1, s2, s3, s4⟩ := hs
    have b : ∀ {x : Binary32}, ExecFloat.Binary.toNatBits x % 2 ^ 31 < (wideLo .tan).toNat ∨
        0x4b800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → 0x4b800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
      fun h => h.resolve_left (Nat.not_lt_zero _)
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · refine cases3 (P := fun y => F32.EnclX y.1 y.2 _) (s1 x hx hn) fun _ h => ?_
      obtain ⟨⟨m, hm⟩, -⟩ := big hx (b h)
      exact absurd (by rw [hm]; push_cast; ring) (hn (4 * m))
    · refine cases3 (P := fun y => ExecFloat.Binary.toNatBits y.1 = _ ∧ ExecFloat.Binary.toNatBits y.2 = _)
        (s2 x hx n hn) fun _ h => ?_
      obtain ⟨⟨m, hm⟩, hz⟩ := big hx (b h)
      have hnm : n = 2 * m := by rw [hm] at hn; exact_mod_cast hn.symm
      rw [wideOut_run, ite_eq_left (fin hx)]
      have hw := F32.bits32_lt x
      have : (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 = ExecFloat.Binary.toNatBits x / 2 ^ 31 := by omega
      rw [this]; exact ⟨hz, hz⟩
    · refine cases3 (P := fun y => ExecFloat.Binary.toNatBits y.1 = _ ∧ ExecFloat.Binary.toNatBits y.2 = _)
        (s3 x hx n hn) fun _ h => ?_
      obtain ⟨⟨m, hm⟩, -⟩ := big hx (b h)
      exfalso
      have : (4 * m : ℤ) = 2 * n + 1 := by
        have : (4 * m : ℝ) = 2 * n + 1 := by linarith only [hm, hn]
        exact_mod_cast this
      omega
    · exact cases3 (P := fun y => ExecFloat.Binary.isNaN y.1 = true ∧ ExecFloat.Binary.isNaN y.2 = true)
        (s4 x hx) fun h => absurd h hx

private theorem wideOK_word {y : Binary64} (h : wideOK y) :
    0x3820000000000000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x47e0000000000000 := by
  have hw := toNatBits_lt64 y
  unfold wideOK at h
  rw [BitVec.toNat_sub, toNat_and_mag64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show wWideLo.toNat = 0x3820000000000000 from rfl, show wWideSpan.toNat = 0x0c60000000000000 from rfl] at h
  omega

/-- **The ends enclose strictly**, on any binary64 program within 8 ulps. -/
theorem wideInFn_spec {w : PiFn} {g : Fn1D} {p : ℤ} (hp : p ≤ 3) (h : PiOn w g.run p) {lo : BitVec 32} (hlo : lo.toNat ≤ 0x4b800000)
    {slow : Fn1I} {out : Exp [.f32] (.tup [.f32, .f32])} (gname sname name : String)
    (hs : PiSpec32In w fun x => if wideInR lo x then slow.run x else (Fn1I.mk name out).run x) :
    PiSpec32In w (wideInFn g lo gname out slow sname name).run := by
  -- the program where the kernel does not serve
  obtain ⟨S, hi, ho, hs⟩ : ∃ S : Binary32 → Binary32 × Binary32, (∀ x, wideInR lo x → S x = slow.run x) ∧
      (∀ x, ¬ wideInR lo x → S x = (Fn1I.mk name out).run x) ∧ PiSpec32In w S :=
    ⟨_, fun x h => ite_eq_left h, fun x h => ite_eq_right h, hs⟩
  -- off the zeros and the poles
  have main : ∀ {x : Binary32} {v : ℝ}, (wideInR lo x → Acc64 (some p) (g.run (extF x)) v) → 1 / 2 ^ 149 ≤ |v| →
      |v| ≤ 2 ^ 25 → F32.EnclX (S x).1 (S x).2 v →
      F32.EnclX ((wideInFn g lo gname out slow sname name).run x).1 ((wideInFn g lo gname out slow sname name).run x).2 v := by
    intro x v ha hlo hhi hsl
    rw [wideInFn_run]
    split_ifs with hr hw
    · rw [hi x hr] at hsl
      replace ha := ha hr
      refine F32.nbrSel32_enclX (fun ht => ?_) hsl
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
    · rwa [hi x hr] at hsl
    · rwa [ho x hr] at hsl
  -- the argument of `f` in the range
  have arg : ∀ {x : Binary32}, wideInR lo x → F32.Fin32 x ∧ Fin64 (extF x) ∧ val (extF x) = F32.val x ∧
      (val (extF x) = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val (extF x)|) ∧ |val (extF x)| < 2 ^ 43 := by
    intro x hr
    have hw := F32.bits32_lt x
    unfold wideInR at hr
    have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.toNat_sub, BitVec.toNat_sub, e1, show (0x4b800000#32).toNat = 0x4b800000 from rfl] at hr
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := by omega
    have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    obtain ⟨fX, vX⟩ := ext_spec hx
    refine ⟨hx, fX, vX, ?_, ?_⟩
    · rw [vX]
      by_cases h0 : F32.val x = 0
      · exact .inl h0
      · exact .inr (le_trans (by norm_num) (val32_ge hx h0))
    · have := (F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)).1 hlt
      rw [show F32.wordAbs32 0x4b800000 = 2 ^ 24 by unfold F32.wordAbs32; norm_num] at this
      rw [vX]; exact this.trans (by norm_num)
  -- the slow path: out of the range, and on the words of the zeros and the infinities
  have off : ∀ {x : Binary32}, (wideInR lo x → ¬ wideOK (g.run (extF x))) →
      (wideInFn g lo gname out slow sname name).run x = S x := by
    intro x hx; rw [wideInFn_run]
    split_ifs with hr hw
    · exact absurd hw (hx hr)
    · exact (hi x hr).symm
    · exact (ho x hr).symm
  have offz : ∀ {x : Binary32} {s : ℕ}, s < 2 →
      (wideInR lo x → ExecFloat.Binary.toNatBits (g.run (extF x)) = s * 2 ^ 63) →
      (wideInFn g lo gname out slow sname name).run x = S x := fun hs e => off fun hr hw => by
    obtain ⟨w1, -⟩ := wideOK_word hw
    rw [e hr] at w1; omega
  have offi : ∀ {x : Binary32} {s : ℕ}, s < 2 →
      (wideInR lo x → ExecFloat.Binary.toNatBits (g.run (extF x)) = 0x7ff0000000000000 + s * 2 ^ 63) →
      (wideInFn g lo gname out slow sname name).run x = S x := fun hs e => off fun hr hw => by
    obtain ⟨-, w2⟩ := wideOK_word hw
    rw [e hr] at w2; omega
  have offn : ∀ {x : Binary32}, ¬ F32.Fin32 x →
      (wideInFn g lo gname out slow sname name).run x = S x := fun hx => off fun hr => absurd (arg hr).1 hx
  have one : ∀ {v : ℝ}, |v| ≤ 1 → |v| ≤ 2 ^ 25 := fun h => h.trans (by norm_num)
  cases w
  · obtain ⟨s1, s2, s3⟩ := hs
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · refine main (fun hr => ?_) ((wide_bounds (F32.onGrid_val hx)).1 hn) (one (Real.abs_sin_le_one _)) (s1 x hx hn)
      obtain ⟨-, fX, vX, hd, hh⟩ := arg hr
      have := (h _ fX hd hh).1 (by rwa [vX])
      rwa [vX] at this
    · rw [offz (s := ExecFloat.Binary.toNatBits (extF x) / 2 ^ 63) (by have := toNatBits_lt64 (extF x); omega) fun hr => ?_]
      · exact s2 x hx n hn
      · obtain ⟨-, fX, vX, hd, hh⟩ := arg hr
        exact (h _ fX hd hh).2 n (by rw [vX, hn])
    · rw [offn hx]; exact s3 x hx
  · obtain ⟨s1, s2, s3⟩ := hs
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · refine main (fun hr => ?_) ((wide_bounds (F32.onGrid_val hx)).2.1 hn) (one (Real.abs_cos_le_one _)) (s1 x hx hn)
      obtain ⟨-, fX, vX, hd, hh⟩ := arg hr
      have := (h _ fX hd hh).1 (by rwa [vX])
      rwa [vX] at this
    · rw [offz (s := 0) (by norm_num) fun hr => ?_]
      · exact s2 x hx n hn
      · obtain ⟨-, fX, vX, hd, hh⟩ := arg hr
        exact ((h _ fX hd hh).2 n (by rw [vX, hn])).trans (by norm_num)
    · rw [offn hx]; exact s3 x hx
  · obtain ⟨s1, s2, s3, s4⟩ := hs
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · obtain ⟨b1, b2⟩ := (wide_bounds (F32.onGrid_val hx)).2.2 hn
      refine main (fun hr => ?_) b1 b2 (s1 x hx hn)
      obtain ⟨-, fX, vX, hd, hh⟩ := arg hr
      have := (h _ fX hd hh).1 (by rwa [vX])
      rwa [vX] at this
    · rw [offz (s := (ExecFloat.Binary.toNatBits (extF x) / 2 ^ 63 + n.natAbs) % 2) (Nat.mod_lt _ (by norm_num)) fun hr => ?_]
      · exact s2 x hx n hn
      · obtain ⟨-, fX, vX, hd, hh⟩ := arg hr
        exact (h _ fX hd hh).2.1 n (by rw [vX, hn])
    · rw [offi (s := n.natAbs % 2) (Nat.mod_lt _ (by norm_num)) fun hr => ?_]
      · exact s3 x hx n hn
      · obtain ⟨-, fX, vX, hd, hh⟩ := arg hr
        exact (h _ fX hd hh).2.2 n (by rw [vX, hn])
    · rw [offn hx]; exact s4 x hx

end Mathri.Pi
