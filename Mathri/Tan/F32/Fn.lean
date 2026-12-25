/-
The binary32 `tan` as a MathriIR program: NaN on NaN and infinities, `x` itself below `2^-12`
(`roundAt_tan_tiny32`), the listed exceptions, and otherwise `rnd(q)` with `q` the binary64 quotient
of `Mathri.Tan.F32.Core` (`tfMainQ`).

Without exceptions it is faithful with no axiom (`tfFn_faithful`): `q` is within `2^-25·|tan x|` of
`tan x`, as `|sin x|·|cos x|` is never small at binary32 inputs. With the hard cases of
`Mathri.TMD.tanf_tmd` as its exceptions it is correctly rounded (`tfFn_cr`).
-/
module

public import Mathri.Tan.F32.Core
import Mathri.Tan.F32.Tiny
public import Mathri.Tan.Spec
public import Mathri.Sin.F32.CR.Faithful
public import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (toNat_xor_sign)
open Mathri.F32 (lookup_mem round_eq_of_tmd32)
open Mathri.F32 (word_abs_toNat)

/-! ## The Lean model -/

/-- The whole function, with the exceptions `ex` (`(|x|, RN(tan |x|))` as words). -/
def tfF (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else
      crExF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (rndF (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The quotient, with the index at variable 0 and `t` at variable 1. -/
def tfQIR {Γ : List Ty} (W : CRWords) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "tan = sin/cos: the sine kernel at index idx, and at idx + 64 (a quarter period") <|
  .note (.rem "further) for the cosine.") <|
  .div64 (crKerIR W)
    (.let_ "idx" (v# 1)
      (.let_ "ic" (.iadd (v# 1) (.word 64#32)) (crKerIR W)))

theorem tfQIR_eval {Γ : List Ty} (pool : Nat → Binary32) (W : CRWords) (i : BitVec 32)
    (t : Binary64) (ρ : Env Γ) :
    (tfQIR W).evalP pool (.cons i (.cons t ρ)) = tfQ W t i := by
  simp only [tfQIR, Exp.evalP, Env.get, crKerIR_eval, tfQ]

/-- The fast path, in the context `[ax, ux, x]`. -/
def tfFastIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "Fast path (|x| < 2^20): x*128/pi = K + t, K the integer nearest to it. kf =") <|
  .note (.rem "xd*128/pi + 1.5*2^52 holds K in the low bits of its word.") <|
  .let_ "xd" (.ext (v# 2))
  (.let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.note (.rem "t = xd*128/pi - K, with 128/pi split into a 28-bit head and a tail.") <|
   .let_ "t" (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC)))
    (.mul64 (v# 1) (.f64 wMLO)))
  (.let_ "idx" (.trunc (.bits64 (v# 1)))
    (tfQIR W))))

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]` (as `Mathri.Sin.crSlowIR`). -/
def tfSlowIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "Payne-Hanek reduction of |x| = m*2^(b-150): m is the 24-bit significand, b the") <|
  .note (.rem "biased exponent. The table row b holds 128 bits of 2^(b-23)/pi in four 32-bit") <|
  .note (.rem "limbs.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem "F = m * row mod 2^128, exact in 64-bit integer arithmetic, limb by limb from") <|
   .note (.rem "the lowest. F*2^-120 is |x|*128/pi modulo 256, up to 2^-96.") <|
   .let_ "p3" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "p2" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ "p1" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ "p0" (.iadd (.imul (v# 4)
      (.table "" W.T0 (v# 3)))
    (.shr (v# 0) 32))
  (.let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  (.note (.rem "The table index is the top byte of fhi rounded (r >> 56); rem is what the") <|
   .note (.rem "rounding left, in [-2^55, 2^55).") <|
   .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.note (.rem "t = |x|*128/pi - K. The low byte lb of rem is moved to the second term, so both") <|
   .note (.rem "conversions are exact and the sum rounds only once.") <|
   .let_ "t" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.let_ "idx" (.trunc (.shr (v# 3) 56))
  -- q: context [i, t, lb, rem, r, flo, fhi, P0, P1, P2, P3, b, m, ax, ux, x]
  (.note (.rem "Quotient at |x|; tan is odd, so negate for negative x.") <|
   .let_ "q" (tfQIR W)
    (.ite (.lt (v# 16)
        (.f32 0))
      (.neg64 (v# 0)) (v# 0)))))))))))))))

/-- The whole program, with the exceptions `ex` (by the hash `H` where it serves). -/
def tfIR (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Binary32 tan: NaN for NaN and infinities, x itself below 2^-12, the listed") <|
  .note (.rem "exceptions, otherwise the binary64 quotient sin/cos rounded to binary32.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (.note (.rem "\nExceptions: inputs where rounding the quotient is not correct. Below") <|
         .note (.rem "2^20 the fast reduction, above it Payne-Hanek.") <|
         crExIR ex H (.rnd (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (tfFastIR W) (tfSlowIR W)))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

theorem tfFastIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (tfFastIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      tfQ W (crRedF x).1 ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32) := by
  simp only [tfFastIR, Exp.evalP, Env.get, tfQIR_eval]
  rfl

theorem tfSlowIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (tfSlowIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -tfQ W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2
      else tfQ W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2 := by
  simp only [tfSlowIR, Exp.evalP, Env.get, tfQIR_eval, decide_eq_true_eq]
  rfl

/-- The function an instance names. -/
def tfFn (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash := .empty) :
    Fn1 := ⟨name, tfIR W ex H⟩

private theorem tfFn_run (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (tfFn W ex name H).run x = tfF W ex x := by
  unfold tfFn Fn1.run Exp.eval tfIR
  simp only [Exp.evalP, Env.get, crExIR_eval, decide_eq_true_eq, tfFastIR_eval, tfSlowIR_eval]
  unfold tfF tfMainQ
  rfl

/-! ## The main path -/

private theorem tanfH_nonneg (v : ℝ) (hv : 0 ≤ v) : 0 ≤ Mathri.TMD.tanfH v := by
  unfold Mathri.TMD.tanfH; split_ifs <;> positivity

set_option maxHeartbeats 1000000 in
/-- `|cos x| ≥ 2^-61`, and the reduction's term of `tanfB` is within `2^-26·|tan x|`. -/
theorem tf_bound {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    1 / 2 ^ 61 ≤ |Real.cos (F32.val x)| ∧
      2 * (Mathri.TMD.tanfH |F32.val x| * (1 + |Real.tan (F32.val x)|) / |Real.cos (F32.val x)|) ≤
        1 / 2 ^ 26 * |Real.tan (F32.val x)| := by
  have hlo12 : 1 / 2 ^ 12 ≤ |F32.val x| := by norm_num at hlo ⊢; exact hlo
  obtain ⟨hC, hSC, hH⟩ : 1 / 2 ^ 61 ≤ |Real.cos (F32.val x)| ∧
      1 / 2 ^ 62 ≤ |Real.sin (F32.val x)| * |Real.cos (F32.val x)| ∧
      4 * Mathri.TMD.tanfH |F32.val x| ≤
        1 / 2 ^ 26 * (|Real.sin (F32.val x)| * |Real.cos (F32.val x)|) := by
    by_cases hs : |F32.val x| < 2 ^ 20
    · obtain ⟨-, hC, hP⟩ := f32_sincos_lower (F32.onGrid_val hx) hlo12 hs
      have e : Mathri.TMD.tanfH |F32.val x| = |F32.val x| / 2 ^ 80 := by
        unfold Mathri.TMD.tanfH; simp only [hs, ↓reduceIte]
      refine ⟨le_trans (by norm_num) hC, le_trans (by norm_num) hP, ?_⟩
      rw [e]
      have : |F32.val x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
      have : (2 : ℝ) ^ 20 / 2 ^ 80 = 1 / 2 ^ 60 := by norm_num
      nlinarith
    · obtain ⟨-, hC, hP⟩ := f32_sincos_lower61 hx (le_trans (by norm_num) hlo)
      have e : Mathri.TMD.tanfH |F32.val x| = 1 / 2 ^ 90 := by
        unfold Mathri.TMD.tanfH; simp only [hs, ↓reduceIte]
      refine ⟨hC, hP, ?_⟩
      rw [e]; nlinarith
  refine ⟨hC, ?_⟩
  set S := |Real.sin (F32.val x)| with hS
  set C := |Real.cos (F32.val x)| with hCd
  set H := Mathri.TMD.tanfH |F32.val x| with hHd
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hH0 : 0 ≤ H := tanfH_nonneg _ (abs_nonneg _)
  have hS1 : S ≤ 1 := Real.abs_sin_le_one _
  have hC1 : C ≤ 1 := Real.abs_cos_le_one _
  have hS0 : 0 ≤ S := abs_nonneg _
  have eT : |Real.tan (F32.val x)| = S / C := by rw [Real.tan_eq_sin_div_cos, abs_div]
  rw [eT]
  have e1 : 2 * (H * (1 + S / C) / C) = 2 * H * (C + S) / C ^ 2 := by field_simp
  have e2 : 1 / 2 ^ 26 * (S / C) = 1 / 2 ^ 26 * (S * C) / C ^ 2 := by field_simp
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Faithful**: `rnd(q)` is within one ulp of `tan x`, for `|x| ≥ 2^-12`. -/
private theorem tfMain_faithful {P : CRTab} {W : CRWords} (hI : CRInst P W) (x : Binary32)
    (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    F32.Fin32 (rndF (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |F32.val (rndF (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) -
        Real.tan (F32.val x)| ≤ F32.ulp (Real.tan (F32.val x)) := by
  obtain ⟨fq, eq⟩ := tfMainQ_spec hI x hx hlo
  obtain ⟨hC, hb⟩ := tf_bound hx hlo
  set t := Real.tan (F32.val x) with ht
  have hT : |t| ≤ 2 ^ 61 := by
    rw [ht, Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one (F32.val x)
    nlinarith
  have hq : |val (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - t| ≤
      2 ^ (-25 : ℤ) * |t| := by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    have := abs_nonneg t
    linarith
  have hr2 : |val (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))| ≤ 2 ^ (127 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (val (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) t
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hq
    have : (2 : ℝ) ^ 62 ≤ 2 ^ (127 : ℤ) := by
      rw [show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    nlinarith
  obtain ⟨f, v⟩ := rnd_spec fq hr2
  exact ⟨f, v ▸ F32.faithful (hq.trans (F32.half_ulp_rel t))⟩

/-- The axiom at `tan x` from the axiom at `tan |x|`. -/
private theorem tanf_tmd_abs {v : ℝ}
    (h : Model.roundAt F32.fmt (Real.tan |v| - Mathri.TMD.tanfB |v|) =
      Model.roundAt F32.fmt (Real.tan |v| + Mathri.TMD.tanfB |v|)) :
    Model.roundAt F32.fmt (Real.tan v - Mathri.TMD.tanfB |v|) =
      Model.roundAt F32.fmt (Real.tan v + Mathri.TMD.tanfB |v|) := by
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hv] at h ⊢; exact h
  · have := tmd_neg h
    rw [abs_of_neg hv, Real.tan_neg, neg_neg] at this
    rw [abs_of_neg hv]; exact this

set_option maxHeartbeats 1000000 in
/-- **Correctly rounded** where the axiom says `tan x ± b` round the same way. -/
private theorem tfMain_cr {P : CRTab} {W : CRWords} (hI : CRInst P W) (x : Binary32)
    (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (htmd : Model.roundAt F32.fmt (Real.tan |F32.val x| - Mathri.TMD.tanfB |F32.val x|) =
      Model.roundAt F32.fmt (Real.tan |F32.val x| + Mathri.TMD.tanfB |F32.val x|)) :
    F32.Fin32 (rndF (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      F32.val (rndF (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) =
        Model.roundAt F32.fmt (Real.tan (F32.val x)) := by
  obtain ⟨fq, eq⟩ := tfMainQ_spec hI x hx hlo
  obtain ⟨hC, hb⟩ := tf_bound hx hlo
  have hTa : |Real.tan (|F32.val x|)| = |Real.tan (F32.val x)| := by
    rcases le_or_gt 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.tan_neg, abs_neg]
  have eB : Mathri.TMD.tanfB |F32.val x| = 1 / 2 ^ 48 * |Real.tan (F32.val x)| +
      2 * (Mathri.TMD.tanfH |F32.val x| * (1 + |Real.tan (F32.val x)|) / |Real.cos (F32.val x)|) := by
    unfold Mathri.TMD.tanfB; rw [hTa, Real.cos_abs]
  have hB0 : 0 ≤ Mathri.TMD.tanfB |F32.val x| := by
    rw [eB]
    have := tanfH_nonneg _ (abs_nonneg (F32.val x))
    positivity
  have h1 := tanf_tmd_abs htmd
  have hT : |Real.tan (F32.val x)| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one (F32.val x)
    nlinarith
  have hr2 : |val (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))| ≤ 2 ^ (127 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (val (tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
      (Real.tan (F32.val x))
    have : (2 : ℝ) ^ 62 ≤ 2 ^ (127 : ℤ) := by
      rw [show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    nlinarith [abs_nonneg (Real.tan (F32.val x))]
  obtain ⟨f', v⟩ := rnd_spec fq hr2
  exact ⟨f', v.trans (round_eq_of_tmd32 hB0 h1 (by rw [eB]; exact eq))⟩

/-! ## The whole function -/

/-- The program on the hard cases, both signs. -/
def tfHardOK (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32) &&
    ExecFloat.Binary.toNatBits (tfF W ex (ExecFloat.Binary.ofNatBits p.1)) == p.2 &&
    ExecFloat.Binary.toNatBits (tfF W ex (-(ExecFloat.Binary.ofNatBits p.1 : Binary32))) ==
      ExecFloat.Binary.toNatBits (-(ExecFloat.Binary.ofNatBits p.2 : Binary32))

/-- The non-finite inputs and the signed zeros, for any exceptions. -/
private theorem tfF_special (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) :
    (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (tfF W ex x) = true) ∧
    (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → tfF W ex x = x) := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((F32.fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold tfF
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide
  · intro x hx h0
    have hfw := (F32.fin_iff_word x).1 hx
    have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold tfF
    rw [word_abs_toNat _ (hw x), hinf]
    have ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) := by
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, h0, abs_zero, htv]; norm_num
    simp only [hfinlt, ht, ite_true]

/-- **Faithful** without exceptions, with no axiom. -/
private theorem tfFn_faithful {P : CRTab} {W : CRWords} (hI : CRInst P W) (name : String) :
    TanSpecFull (tfFn W [] name).run 0 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  have hrun : (tfFn W [] name).run = tfF W [] := funext (tfFn_run W [] name _)
  rw [hrun]
  refine ⟨?_, (tfF_special W []).1, (tfF_special W []).2⟩
  intro x hx
  rw [zpow_zero, one_mul]
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
  unfold tfF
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
  simp only [ht, ↓reduceIte, crExF]
  exact tfMain_faithful hI x hx hlo

/-- **Correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem tfFn_cr {P : CRTab} {W : CRWords} (hI : CRInst P W) (ex : List (BitVec 32 × BitVec 32))
    (name : String) {H : ExHash} {hard : List (ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.TanfTMD hard) (hhard : tfHardOK W ex hard = true) :
    TanSpecCR (tfFn W ex name H).run := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  have hrun : (tfFn W ex name H).run = tfF W ex := funext (tfFn_run W ex name H)
  rw [hrun]
  refine ⟨?_, (tfF_special W ex).1, (tfF_special W ex).2⟩
  intro x hx
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
  by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
  · -- tiny inputs
    unfold tfF
    rw [word_abs_toNat _ (hw x), hinf]
    simp only [hfinlt, ht, ite_true]
    refine ⟨hx, ?_⟩
    by_cases h0 : F32.val x = 0
    · rw [h0, Real.tan_zero, ← h0, F32.roundAt_of_onGrid (F32.onGrid_val hx)]
    · have : |F32.val x| < 1 / 4096 := by
        have := (F32.lt_iff (F32.abs_fin hx) htf).1 ht
        rw [F32.val_abs hx, htv] at this; push_cast at this; exact this
      exact (roundAt_tan_tiny32 (F32.onGrid_val hx) h0 this).symm
  have hlo : 1 / 4096 ≤ |F32.val x| := by
    by_contra hc
    push Not at hc
    apply ht
    rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv]; push_cast; exact hc
  obtain ⟨xa, hxa⟩ : ∃ xa, xa = ExecFloat.Binary.abs x := ⟨_, rfl⟩
  have fa : F32.Fin32 xa := hxa ▸ F32.abs_fin hx
  have va : F32.val xa = |F32.val x| := hxa ▸ F32.val_abs hx
  have hwa : ExecFloat.Binary.toNatBits xa = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    hxa ▸ F32.toNatBits_abs32 x
  have h := htmd xa fa (by rw [va]; exact hlo)
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits xa) with
  | none =>
    rw [hl] at h
    unfold tfF
    rw [word_abs_toNat _ (hw x), hinf]
    simp only [hfinlt, ↓reduceIte]
    simp only [ht, ↓reduceIte]
    rw [crExF_skip]
    · rw [va] at h
      exact tfMain_cr hI x hx hlo h
    · intro p hp he
      have := List.all_eq_true.1 hex p hp
      rw [he, word_abs_toNat _ (hw x), ← hwa, hl] at this
      simp at this
  | some y =>
    rw [hl] at h
    have hm := List.all_eq_true.1 hhard _ (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨hyf, hpos⟩, hneg⟩ := hm
    have hw31 : ExecFloat.Binary.toNatBits xa < 2 ^ 31 := by rw [hwa]; exact Nat.mod_lt _ (by norm_num)
    have hxa' : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits xa) : Binary32) = xa :=
      ExecFloat.Binary.ofNatBits_toNatBits xa
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · -- `x = |x|`
      have hxx : xa = x := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits xa, ← ExecFloat.Binary.ofNatBits_toNatBits x, hwa,
          Nat.mod_eq_of_lt hs]
      rw [hxa', hxx] at hpos
      have e : tfF W ex x = ExecFloat.Binary.ofNatBits y := by
        rw [← hpos, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [e]
      refine ⟨hyf, ?_⟩
      rw [← h, hxx]
    · -- `x = -|x|`
      have hxw : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits xa + 2 ^ 31 := by
        have := hw x; rw [hwa]; omega
      have hxn : x = -xa := by
        rw [← hxa', ← F32.ofNatBits_xor_sign, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by
          change ExecFloat.Binary.toNatBits xa < 2 ^ 32; omega), toNat_xor_sign hw31, ← hxw,
          ExecFloat.Binary.ofNatBits_toNatBits]
      rw [hxa', ← hxn] at hneg
      have e : tfF W ex x = -(ExecFloat.Binary.ofNatBits y : Binary32) := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (tfF W ex x), hneg,
          ExecFloat.Binary.ofNatBits_toNatBits]
      rw [e]
      refine ⟨F32.neg_fin hyf, ?_⟩
      have hvx : F32.val x = -F32.val xa := by rw [hxn]; exact F32.val_neg fa
      rw [F32.val_neg hyf, ← h, hvx, Real.tan_neg, Model.roundAt_neg_nearest]

end Mathri.Tan
