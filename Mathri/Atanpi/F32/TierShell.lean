/-
The shells of the `_pN` tiers of `atanpif`, `asinpif` and `acospif`: the shells of
`Mathri.Atan.Pn` (`atanfGK`, `asinfGK`, `acosfGK`) around any kernel `K` of `atanf`, `asinf` or
`acosf`, with the result times `c = RN(1/π)` (`Mathri.Atanpi.Pn.cInvPi`):

    atanpif x = x·c            below 2^-12,
                ±(K |x|·c)     below 2^24,
                ±1/2           from 2^24 on (and ±∞),
    asinpif x = x·c            below 2^-12,   ±(K |x|·c) on [-1, 1]    (±1: ±1/2, `hone`)
    acospif x = 1/2            below 2^-26,   K x·c on [-1, 1]

`atanpifGK_spec`, `asinpifGK_spec` and `acospifGK_spec`: a kernel within `2^N` ulp of the function
of `|x|` (of `x` for `acos`) makes the shell within `2^M` ulp of `atanpi`, `asinpi`, `acospi`,
`M` with `1.2734·2^N + 1.688 ≤ 2^M` and `3 ≤ M` (`Mathri.Atanpi.Pn.scale_close_pow`). The tiny
and large branches are the constants of the shells of `atanf` (`x` and `RN(π/2)`) times `c`, as
`Mathri.Atan.Pn.atanfGK_spec` bounds them, and `RN(π/2)·c = 1/2`. The programs
(`atanpifIR`, `asinpifIR`, `acospifIR`) are the shells of `Mathri.Atan.P1.atanfIR`, … around the
kernel's IR with one more multiplication (`atanpifFn_run`).
-/
module

public import Mathri.Atanpi.F32.Scale
public import Mathri.Atanpi.Spec
public import Mathri.Atan.F32.Pn.Shell

@[expose] public section

namespace Mathri.Atanpi.Pn

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Atan Mathri.Atan.P1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan.Pn (odd_kerN abs_kerN)
open Mathri.F32 (ax_toNat fin_ax nan32_isNaN nan_ax sgnOr wordOf Fin32 val ulp wordAbs32 word_cmp32)

/-! ## The models -/

/-- `atanpif` around the kernel `K` of `atanf`. -/
noncomputable def atanpifGK (K : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (axOf x).toNat < (0x39800000#32).toNat then x * cInvPi
  else if (axOf x).toNat < (0x4b800000#32).toNat then
    sgnOr (ExecFloat.Binary.abs (K (axOf x) * cInvPi)) (wordOf x)
  else if (axOf x).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits ((0x3f000000#32 ^^^ (wordOf x &&& 0x80000000#32)).toNat)
  else F32.nan32

/-- `asinpif` around the kernel `K` of `asinf`. -/
noncomputable def asinpifGK (K : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (axOf x).toNat < (0x39800000#32).toNat then x * cInvPi
  else if (axOf x).toNat < (0x3f800001#32).toNat then
    sgnOr (ExecFloat.Binary.abs (K (axOf x) * cInvPi)) (wordOf x)
  else F32.nan32

/-- `acospif` around the kernel `K` of `acosf`. -/
noncomputable def acospifGK (K : BitVec 32 → BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (axOf x).toNat < (0x32800000#32).toNat then ExecFloat.Binary.ofNatBits 0x3f000000
  else if (axOf x).toNat < (0x3f800001#32).toNat then
    ExecFloat.Binary.abs (K (axOf x) (wordOf x) * cInvPi)
  else F32.nan32

/-! ## The programs -/

/-- The shell of `atanpif` around a kernel on `[ax, ux, x]`. -/
def atanpifIR (ker : Exp [.u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ "ux" (.note
      (.rem "atan(x)/pi: x/pi below 2^-12, K(|x|)/pi below 2^24, then 1/2; signed; NaN to NaN.")
      (.bits (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32))
    (.flag .underflow (v# 2) (.mul (v# 2) (.f32 wInvPi)))
    (.ite (.ult (v# 0) (.word 0x4b800000#32))
      (.ofBits (.xor (.bits (.abs (.mul ker (.f32 wInvPi)))) (.and (v# 1) (.word 0x80000000#32))))
      (.ite (.ult (v# 0) (.word 0x7f800001#32))
        (.ofBits (.xor (.word 0x3f000000#32) (.and (v# 1) (.word 0x80000000#32))))
        (.ofBits (.word 0x7fc00000#32))))))

/-- The shell of `asinpif`. -/
def asinpifIR (ker : Exp [.u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ "ux" (.note
      (.rem "asin(x)/pi: x/pi below 2^-12, K(|x|)/pi with the sign of x up to 1, else NaN.")
      (.bits (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32))
    (.flag .underflow (v# 2) (.mul (v# 2) (.f32 wInvPi)))
    (.ite (.ult (v# 0) (.word 0x3f800001#32))
      (.ofBits (.xor (.bits (.abs (.mul ker (.f32 wInvPi)))) (.and (v# 1) (.word 0x80000000#32))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

/-- The shell of `acospif`. -/
def acospifIR (ker : Exp [.u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ "ux" (.note
      (.rem "acos(x)/pi: 1/2 below 2^-26, K(x)/pi up to |x| = 1, else NaN.")
      (.bits (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x32800000#32))
    (.ofBits (.word 0x3f000000#32))
    (.ite (.ult (v# 0) (.word 0x3f800001#32))
      (.abs (.mul ker (.f32 wInvPi)))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

def atanpifFn (name : String) (ker : Exp [.u32, .u32, .f32] .f32) : Fn1 := ⟨name, atanpifIR ker⟩
def asinpifFn (name : String) (ker : Exp [.u32, .u32, .f32] .f32) : Fn1 := ⟨name, asinpifIR ker⟩
def acospifFn (name : String) (ker : Exp [.u32, .u32, .f32] .f32) : Fn1 := ⟨name, acospifIR ker⟩

/-- A kernel's program is its model, on `[ax, ux, x]`. -/
def KerIs (ker : Exp [.u32, .u32, .f32] .f32) (K : BitVec 32 → BitVec 32 → Binary32) : Prop :=
  ∀ ax ux x, ker.eval (.cons ax (.cons ux (.cons x .nil))) = K ax ux

theorem atanpifFn_run {ker : Exp [.u32, .u32, .f32] .f32} {K : BitVec 32 → Binary32}
    (hk : KerIs ker fun ax _ => K ax) (name : String) (x : Binary32) :
    (atanpifFn name ker).run x = atanpifGK K x := by
  unfold atanpifFn Fn1.run Exp.eval atanpifIR atanpifGK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  simp only [KerIs, Exp.eval] at hk
  rw [hk]
  rfl

theorem asinpifFn_run {ker : Exp [.u32, .u32, .f32] .f32} {K : BitVec 32 → Binary32}
    (hk : KerIs ker fun ax _ => K ax) (name : String) (x : Binary32) :
    (asinpifFn name ker).run x = asinpifGK K x := by
  unfold asinpifFn Fn1.run Exp.eval asinpifIR asinpifGK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  simp only [KerIs, Exp.eval] at hk
  rw [hk]
  rfl

theorem acospifFn_run {ker : Exp [.u32, .u32, .f32] .f32} {K : BitVec 32 → BitVec 32 → Binary32}
    (hk : ∀ ux x, ker.eval (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) =
      K (ux &&& 0x7fffffff#32) ux) (name : String) (x : Binary32) :
    (acospifFn name ker).run x = acospifGK K x := by
  unfold acospifFn Fn1.run Exp.eval acospifIR acospifGK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  simp only [Exp.eval] at hk
  rw [hk]
  rfl

/-! ## The scaled bounds -/

/-- The kernels' bound `2^N` ulp becomes `2^M` ulp after the multiplication. -/
theorem scaleN {y : Binary32} {F : ℝ} {N : ℕ} {M : ℤ} (hN : N ≤ 20) (fy : Fin32 y)
    (hb : |val y - F| ≤ 2 ^ (N : ℤ) * ulp F)
    (hM : (2 : ℝ) ^ (N : ℤ) * (6367 / 5000) + 211 / 125 ≤ 2 ^ M) :
    Fin32 (y * cInvPi) ∧ |val (y * cInvPi) - F / Real.pi| ≤ 2 ^ M * ulp (F / Real.pi) :=
  scale_close_pow hN fy hb hM

/-- The same for `2` ulp (the tiny and large branches), `3 ≤ M`. -/
theorem scale1 {y : Binary32} {F : ℝ} {M : ℤ} (hM3 : 3 ≤ M) (fy : Fin32 y)
    (hb : |val y - F| ≤ 2 ^ (1 : ℤ) * ulp F) :
    Fin32 (y * cInvPi) ∧ |val (y * cInvPi) - F / Real.pi| ≤ 2 ^ M * ulp (F / Real.pi) :=
  scaleN (N := 1) (by norm_num) fy (by simpa using hb) (by
    have h : (2 : ℝ) ^ (3 : ℤ) ≤ 2 ^ M := zpow_le_zpow_right₀ (by norm_num) hM3
    norm_num at h ⊢; linarith only [h])

/-- `RN(π/2)·c = 1/2`. -/
theorem pi2f_half : (ExecFloat.Binary.ofNatBits wPI2f.toNat : Binary32) * cInvPi =
    ExecFloat.Binary.ofNatBits 0x3f000000 := by decide +kernel

theorem half_sgn (x : Binary32) :
    ExecFloat.Binary.ofNatBits ((0x3f000000#32 ^^^ (wordOf x &&& 0x80000000#32)).toNat) =
      sgnOr (ExecFloat.Binary.abs (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32))
        (wordOf x) := by
  unfold sgnOr
  have : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.abs (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32))) =
        0x3f000000#32 := by
    decide +kernel
  rw [this]

theorem zero_mul_ok :
    (ExecFloat.Binary.ofNatBits 0 : Binary32) * cInvPi = ExecFloat.Binary.ofNatBits 0 ∧
    (ExecFloat.Binary.ofNatBits 0x80000000 : Binary32) * cInvPi =
      ExecFloat.Binary.ofNatBits 0x80000000 := by
  constructor <;> decide +kernel

/-! ## The shells keep the promise -/

theorem atanpiR_odd (t : ℝ) : Real.arctan (-t) / Real.pi = -(Real.arctan t / Real.pi) := by
  rw [Real.arctan_neg, neg_div]

/-- **`atanpifGK`** around a kernel within `2^N` ulp of `arctan |x|` off the tiny inputs. -/
theorem atanpifGK_spec {K : BitVec 32 → Binary32} {N : ℕ} {M : ℤ} (hN : N ≤ 20) (hM3 : 3 ≤ M)
    (hM : (2 : ℝ) ^ (N : ℤ) * (6367 / 5000) + 211 / 125 ≤ 2 ^ M)
    (hk : ∀ x : Binary32, Fin32 x → 1 / 2 ^ 12 ≤ |val x| →
      Fin32 (K (axOf x)) ∧
        |val (K (axOf x)) - Real.arctan (|val x|)| ≤ 2 ^ (N : ℤ) * ulp (Real.arctan (|val x|))) :
    AtanpiSpec32 (atanpifGK K) M := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hA0 := abs_nonneg (val x)
    obtain ⟨h0, -⟩ := atan_bnd _ hA0
    by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
    · have e : atanpifGK K x = x * cInvPi := by
        unfold atanpifGK; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [e]
      exact scale1 hM3 hx (odd_tiny Real.arctan_neg h0 (tiny_atan_real hA0 (tiny_lt hx ht)))
    by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat
    · have e : atanpifGK K x = sgnOr (ExecFloat.Binary.abs (K (axOf x) * cInvPi)) (wordOf x) := by
        unfold atanpifGK
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_left_of_eq_true _ _ (eq_true hb)]
      rw [e]
      obtain ⟨hK, hb⟩ := hk x hx (tiny_ge hx ht)
      obtain ⟨f, e⟩ := scaleN hN hK hb hM
      exact odd_kerN (g := fun t => Real.arctan t / Real.pi) (N := M) atanpiR_odd hx f
        (div_nonneg h0 Real.pi_pos.le) e
    · have hf : (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat :=
        lt_of_lt_of_le (fin_ax hx) (by decide)
      have e : atanpifGK K x =
          sgnOr (ExecFloat.Binary.abs (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32))
            (wordOf x) := by
        unfold atanpifGK
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false hb),
          ite_eq_left_of_eq_true _ _ (eq_true hf), half_sgn]
      rw [e]
      have h24 : 2 ^ 24 ≤ |val x| := by
        rw [ax_toNat, show (0x4b800000#32).toNat = 0x4b800000 from rfl, not_lt] at hb
        have hw : wordAbs32 0x4b800000 = 2 ^ 24 := by unfold wordAbs32; norm_num
        rcases hb.lt_or_eq with hb | hb
        · rw [← hw]; exact ((word_cmp32 hx (by norm_num)).2.2 hb).le
        · rw [← hw]; exact ((word_cmp32 hx (by norm_num)).2.1 hb.symm).ge
      obtain ⟨f, e⟩ := scale1 hM3 pi2f_ok.1 (atan_big h24)
      rw [pi2f_half] at f e
      exact odd_kerN (g := fun t => Real.arctan t / Real.pi) (N := M) atanpiR_odd hx f
        (div_nonneg h0 Real.pi_pos.le) e
  · have h1 := nan_ax hx
    have h0 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    unfold atanpifGK
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h0),
      ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact nan32_isNaN
  · unfold atanpifGK; simp +decide only [ite_false]
  · unfold atanpifGK; simp +decide only [ite_false]
  · refine zeros_of ?_ ?_ x hx h0
    · unfold atanpifGK
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact zero_mul_ok.1
    · unfold atanpifGK
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact zero_mul_ok.2

theorem asinpiR_odd (t : ℝ) : Real.arcsin (-t) / Real.pi = -(Real.arcsin t / Real.pi) := by
  rw [Real.arcsin_neg, neg_div]

/-- **`asinpifGK`** around a kernel within `2^N` ulp of `arcsin |x|` off the tiny inputs, whose
value at `1` times `c` is `1/2` (`hone`). -/
theorem asinpifGK_spec {K : BitVec 32 → Binary32} {N : ℕ} {M : ℤ} (hN : N ≤ 20) (hM3 : 3 ≤ M)
    (hM : (2 : ℝ) ^ (N : ℤ) * (6367 / 5000) + 211 / 125 ≤ 2 ^ M)
    (hk : ∀ x : Binary32, Fin32 x → |val x| ≤ 1 → 1 / 2 ^ 12 ≤ |val x| →
      Fin32 (K (axOf x)) ∧
        |val (K (axOf x)) - Real.arcsin (|val x|)| ≤ 2 ^ (N : ℤ) * ulp (Real.arcsin (|val x|)))
    (hone : K 0x3f800000#32 * cInvPi = ExecFloat.Binary.ofNatBits 0x3f000000) :
    AsinpiSpec32 (asinpifGK K) M := by
  have hnan : ArcNaN32 (asinpifGK K) := arcNaN fun x h => by
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h' =>
      h (lt_of_lt_of_le h' (by decide))
    unfold asinpifGK
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h)]
  have ax1 : axOf (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 0x3f800000#32 := by
    decide +kernel
  have ax2 : axOf (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = 0x3f800000#32 := by
    decide +kernel
  refine ⟨fun x hx h1 => ?_, hnan, zeros_of ?_ ?_, ?_, ?_⟩
  · have hA0 := abs_nonneg (val x)
    obtain ⟨h0, -⟩ := asin_bnd _ hA0
    by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
    · have e : asinpifGK K x = x * cInvPi := by
        unfold asinpifGK; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [e]
      exact scale1 hM3 hx (odd_tiny Real.arcsin_neg h0 (tiny_asin_real hA0 (tiny_lt hx ht)))
    · have e : asinpifGK K x = sgnOr (ExecFloat.Binary.abs (K (axOf x) * cInvPi)) (wordOf x) := by
        unfold asinpifGK
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
          ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]
      rw [e]
      obtain ⟨hK, hb⟩ := hk x hx h1 (tiny_ge hx ht)
      obtain ⟨f, e⟩ := scaleN hN hK hb hM
      exact odd_kerN (g := fun t => Real.arcsin t / Real.pi) (N := M) asinpiR_odd hx f
        (div_nonneg h0 Real.pi_pos.le) e
  · unfold asinpifGK; rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact zero_mul_ok.1
  · unfold asinpifGK; rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact zero_mul_ok.2
  · unfold asinpifGK
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide +kernel)),
      ite_eq_left_of_eq_true _ _ (eq_true (by decide +kernel)), ax1, hone]
    decide +kernel
  · unfold asinpifGK
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide +kernel)),
      ite_eq_left_of_eq_true _ _ (eq_true (by decide +kernel)), ax2, hone]
    decide +kernel

theorem acospiR_nonneg' (t : ℝ) : 0 ≤ Real.arccos t / Real.pi :=
  div_nonneg (Real.arccos_nonneg t) Real.pi_pos.le

/-- **`acospifGK`** around a kernel within `2^N` ulp of `arccos x`. -/
theorem acospifGK_spec {K : BitVec 32 → BitVec 32 → Binary32} {N : ℕ} {M : ℤ} (hN : N ≤ 20)
    (hM3 : 3 ≤ M) (hM : (2 : ℝ) ^ (N : ℤ) * (6367 / 5000) + 211 / 125 ≤ 2 ^ M)
    (hk : ∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
      Fin32 (K (axOf x) (wordOf x)) ∧
        |val (K (axOf x) (wordOf x)) - Real.arccos (val x)| ≤
          2 ^ (N : ℤ) * ulp (Real.arccos (val x))) :
    AcospiSpec32 (acospifGK K) M := by
  refine ⟨fun x hx h1 => ?_, arcNaN fun x h => by
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x32800000#32).toNat := fun h' =>
      h (lt_of_lt_of_le h' (by decide))
    unfold acospifGK
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h)]⟩
  by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x32800000#32).toNat
  · have e : acospifGK K x = ExecFloat.Binary.ofNatBits 0x3f000000 := by
      unfold acospifGK; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    rw [e, ← pi2f_half]
    have hx0 : |val x| ≤ 1 / 2 ^ 26 := by
      rw [ax_toNat] at ht
      have := (word_cmp32 hx (c := 0x32800000) (by norm_num)).1 ht
      rw [show wordAbs32 0x32800000 = 1 / 2 ^ 26 by unfold wordAbs32; norm_num] at this
      exact this.le
    exact scale1 hM3 pi2f_ok.1 (acos_tiny hx0)
  · have e : acospifGK K x = ExecFloat.Binary.abs (K (axOf x) (wordOf x) * cInvPi) := by
      unfold acospifGK
      rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
        ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]
    rw [e]
    obtain ⟨hK, hb⟩ := hk x hx h1
    obtain ⟨f, e⟩ := scaleN hN hK hb hM
    exact abs_kerN f (acospiR_nonneg' _) e

end Mathri.Atanpi.Pn
