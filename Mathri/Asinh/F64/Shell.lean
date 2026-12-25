/-
The shells of the binary64 `asinh`, `acosh` and `atanh` around any kernel `K`, shared by the `pN`
programs (`Mathri.Asinh.F64.P1`, `P26`). They are those of `asinh_p0`, `acosh_p0` and `atanh_p0`
(`Mathri.Asinh.F64.Fn`, `AcoshFn`, `AtanhFn`) with the kernel and the word `tiny` below which `x`
itself is returned as parameters:

    asinh:  |x| < tiny → x,  finite → ±K(|x|),  ∞, NaN → x
    acosh:  x < 1 → NaN,  x = 1 → +0,  1 < x < ∞ → K(x),  +∞ → +∞,  else NaN
    atanh:  |x| < tiny → x,  |x| < 1 → ±K(|x|),  ±1 → ±∞,  else NaN

`asinhS_spec`, `acoshS_spec` and `atanhS_spec`: within `2^p` ulp everywhere, from a kernel within
`2^p` ulp and the tiny inputs within `2^p` ulp. Also the words `off` and `0.5` of the kernels, and
helpers for their proofs (`word_ge`, `word_lt`, `half_exact64`, and `asinh_big64`, `acosh_big64`:
`log 2a` against `arsinh a` and `arcosh a` from `a = 2^25` up).
-/
module

public import Mathri.Asinh.Spec
public import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Special
import Mathri.Atan.F64.SpecWord
import Mathri.Asinh.F64.AcoshSpec
import Mathri.F64.Ovf
import Mathri.F64.Scale
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The words of the kernels -/

/-- The word of `1024`: `off` for `log(th + tl)`. -/
def wOff1024 : Nat := 0x4090000000000000

/-- The word of `1022`: `off` for `log(th) + 2·log 2`. -/
def wOff1022 : Nat := 0x408ff00000000000

/-- The word of `0.5`. -/
def wHalfP1 : Nat := 0x3fe0000000000000

/-! ## The Lean models -/

/-- `asinh` around the kernel `K` of `a = |x|`, `x` itself below the word `tiny`. -/
def asinhS (tiny : Nat) (K : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x7ff0000000000000 then
    if (absW x).toNat < tiny then x
    else a64Sgn (K (d64 (absW x).toNat)) x
  else x

/-- `acosh` around the kernel `K` of `x > 1`. -/
def acoshS (K : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (bits64 x).toNat < 0x7ff0000000000000 then
    if (bits64 x).toNat < 0x3ff0000000000001 then
      if (bits64 x).toNat < 0x3ff0000000000000 then d64 0x7ff8000000000000
      else d64 0
    else K x
  else if (bits64 x).toNat < 0x7ff0000000000001 then x
  else d64 0x7ff8000000000000

/-- `atanh` around the kernel `K` of `a = |x| < 1`, `x` itself below the word `tiny`. -/
def atanhS (tiny : Nat) (K : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3ff0000000000000 then
    if (absW x).toNat < tiny then x
    else a64Sgn (K (d64 (absW x).toNat)) x
  else if (absW x).toNat < 0x3ff0000000000001 then a64Sgn (d64 0x7ff0000000000000) x
  else d64 wNaN64

/-! ## The programs -/

/-- `asinh` around the kernel program `KIR` of `a` on `[a, ax, ux, x]`. -/
def asinhSIR (tiny : Nat) (KIR : Exp [.f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "asinh is odd: the kernel on a = |x|, with the sign of x put back. A tiny x is its
      own result (underflow flag); infinity and NaN return x.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 tiny))) (.flag .underflow (v# 2) (v# 2))
      (.ofBits64 (.xor (.bits64 (.let_ "a" (.ofBits64 (v# 0)) KIR))
        (.and (v# 1) (.word 0x8000000000000000#64)))))
    (v# 2)))

/-- `acosh` around the kernel program `KIR` of `x` on `[x, ux, x]`. -/
def acoshSIR (KIR : Exp [.f64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x]
  .note (.rem "acosh by the bits of x: below 1 it is NaN, x = 1 gives +0, above 1 the kernel.
      +inf returns x; a negative x or a NaN gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
        (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))) (.f64 0))
      (.let_ "x" (v# 1) KIR))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) (v# 1)
      (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- `atanh` around the kernel program `KIR` of `a` on `[a, ax, ux, x]`. -/
def atanhSIR (tiny : Nat) (KIR : Exp [.f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "atanh is odd: for |x| < 1 the kernel on a = |x|, with the sign of x put back (a
      tiny x is its own result). |x| = 1 gives +-inf, anything else NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 tiny))) (.flag .underflow (v# 2) (v# 2))
      (.ofBits64 (.xor (.bits64 (.let_ "a" (.ofBits64 (v# 0)) KIR))
        (.and (v# 1) (.word 0x8000000000000000#64)))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.flag .divByZero (.f64 0)
        (.ofBits64 (.xor (.word 0x7ff0000000000000#64) (.and (v# 1) (.word 0x8000000000000000#64)))))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-! ## The programs compute the models -/

theorem asinhSIR_eval {tiny : Nat} (htiny : tiny < 2 ^ 64) {K : Binary64 → Binary64}
    {KIR : Exp [.f64, .u64, .u64, .f64] .f64}
    (hK : ∀ (pool : Nat → Binary32) a ρ, KIR.evalP pool (.cons a ρ) = K a) (x : Binary64) :
    (asinhSIR tiny KIR).eval (.cons x .nil) = asinhS tiny K x := by
  unfold Exp.eval asinhSIR asinhS
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hK, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt htiny]
  rfl

theorem acoshSIR_eval {K : Binary64 → Binary64} {KIR : Exp [.f64, .u64, .f64] .f64}
    (hK : ∀ (pool : Nat → Binary32) a ρ, KIR.evalP pool (.cons a ρ) = K a) (x : Binary64) :
    (acoshSIR KIR).eval (.cons x .nil) = acoshS K x := by
  unfold Exp.eval acoshSIR acoshS
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hK]
  rfl

theorem atanhSIR_eval {tiny : Nat} (htiny : tiny < 2 ^ 64) {K : Binary64 → Binary64}
    {KIR : Exp [.f64, .u64, .u64, .f64] .f64}
    (hK : ∀ (pool : Nat → Binary32) a ρ, KIR.evalP pool (.cons a ρ) = K a) (x : Binary64) :
    (atanhSIR tiny KIR).eval (.cons x .nil) = atanhS tiny K x := by
  unfold Exp.eval atanhSIR atanhS
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hK, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt htiny]
  rfl

/-! ## The sign -/

/-- **The odd shell** at `2^p` ulp: the sign of `x` put on a result within `2^p` ulp of `g(|x|)`. -/
theorem sp64_oddP {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {p : ℤ} {x r : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (hr : Fin64 r)
    (h : |val r - g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63))| ≤
      2 ^ p * ulp (g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)))) :
    Fin64 (a64Sgn r x) ∧ |val (a64Sgn r x) - g (val x)| ≤ 2 ^ p * ulp (g (val x)) := by
  rw [sp64_sgn, sp64_val_sign hx hn]
  split_ifs
  · simpa using ⟨hr, h⟩
  · refine ⟨neg_fin hr, ?_⟩
    rw [val_neg hr, neg_one_mul, hodd, ulp_neg, show -val r - -g _ = -(val r - g _) by ring, abs_neg]
    exact h

/-! ## The specifications -/

set_option maxRecDepth 8000 in
/-- **`asinh`** within `2^p` ulp, from the tiny inputs and the kernel. -/
theorem asinhS_spec {tiny : Nat} (ht0 : 2 ^ 52 ≤ tiny) (ht1 : tiny ≤ 0x7ff0000000000000)
    {K : Binary64 → Binary64} {p : ℤ}
    (hT : ∀ v : ℝ, |v| ≤ max (wordAbs tiny) (1 / 2 ^ 55) →
      |v - Real.arsinh v| ≤ 2 ^ p * ulp (Real.arsinh v))
    (hK : ∀ a : Binary64, Fin64 a → tiny ≤ ExecFloat.Binary.toNatBits a →
      ExecFloat.Binary.toNatBits a < 0x7ff0000000000000 →
      Fin64 (K a) ∧ |val (K a) - Real.arsinh (val a)| ≤ 2 ^ p * ulp (Real.arsinh (val a))) :
    AsinhSpec64 (asinhS tiny K) p := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have hfl := sp64_fin_lt hx
    unfold asinhS
    rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    split_ifs with h2
    · exact ⟨hx, hT _ (sp64_abs_le_of hx ht0 h2)⟩
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hm := hK _ fa (by rw [ta]; omega) (by rw [ta]; omega)
      rw [va] at hm
      exact sp64_oddP Real.arsinh_neg hx hn hm.1 hm.2
  · refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · unfold asinhS Mathri.F64.inf64
      rw [sp64_absW, sp64_inf_val]; norm_num
    · unfold asinhS Mathri.F64.ninf64
      rw [sp64_absW, sp64_ninf_val]; norm_num
    · have h := sp64_nan_word hx
      unfold asinhS
      rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact hx
    · have h := sp64_zero hx h0
      unfold asinhS
      rw [sp64_absW, h, ite_eq_left_of_eq_true _ _ (eq_true (by norm_num)),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

set_option maxRecDepth 8000 in
/-- **`acosh`** within `2^p` ulp, from the kernel on `1 < x < ∞`. -/
theorem acoshS_spec {K : Binary64 → Binary64} {p : ℤ}
    (hK : ∀ x : Binary64, Fin64 x → 0x3ff0000000000001 ≤ ExecFloat.Binary.toNatBits x →
      ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 →
      Fin64 (K x) ∧ |val (K x) - Real.arcosh (val x)| ≤ 2 ^ p * ulp (Real.arcosh (val x))) :
    AcoshSpec64 (acoshS K) p := by
  refine ⟨fun x hx h1 => ?_, ?_⟩
  · have hw := toNatBits_lt64 x
    have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (val_word_sign x hx).2.1 (by omega); linarith only [this, h1]
    have hfl := sp64_fin_lt hx
    have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
      Nat.mod_eq_of_lt hp
    rw [hm] at hfl
    have hlo : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra hc
      have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
      rw [wa_one, abs_of_nonneg (by linarith only [h1])] at this
      linarith only [this, h1]
    unfold acoshS
    rw [sp64_bits, ite_eq_left (by omega)]
    by_cases h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000001
    · rw [ite_eq_left h2, ite_eq_right (by omega)]
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by omega
      have hv := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2.1 he
      rw [wa_one, abs_of_nonneg (by linarith only [h1])] at hv
      obtain ⟨f0, v0⟩ := sp64_zero64
      refine ⟨f0, ?_⟩
      show |val (d64 Mathri.F64.wZero64) - _| ≤ _
      rw [v0, hv, Real.arcosh_zero, sub_zero, abs_zero]
      have := ulp_ge 0
      rw [abs_zero, mul_zero] at this
      exact mul_nonneg (zpow_nonneg (by norm_num) _) this
    · rw [ite_eq_right h2]
      exact hK x hx (by omega) (by omega)
  · refine ⟨?_, fun x hx hi => ?_⟩
    · unfold acoshS Mathri.F64.inf64
      rw [sp64_bits, sp64_inf_val]; norm_num
    have hw := toNatBits_lt64 x
    unfold acoshS
    rw [sp64_bits]
    by_cases h1 : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000
    · obtain ⟨fx, h0⟩ := acosh_pos_word h1
      have h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
        by_contra h2
        exact hx ⟨fx, acosh_one_le fx h0 (by omega)⟩
      rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h2]; decide
    · rw [ite_eq_right h1]
      have h3 : ¬ ExecFloat.Binary.toNatBits x < 0x7ff0000000000001 := by
        intro h3
        apply hi
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, show ExecFloat.Binary.toNatBits x =
          0x7ff0000000000000 by omega]
        rfl
      rw [ite_eq_right h3]; decide

set_option maxRecDepth 8000 in
/-- **`atanh`** within `2^p` ulp, from the tiny inputs and the kernel on `|x| < 1`. -/
theorem atanhS_spec {tiny : Nat} (ht0 : 2 ^ 52 ≤ tiny) (ht1 : tiny ≤ 0x3ff0000000000000)
    {K : Binary64 → Binary64} {p : ℤ}
    (hT : ∀ v : ℝ, |v| ≤ max (wordAbs tiny) (1 / 2 ^ 55) →
      |v - Real.artanh v| ≤ 2 ^ p * ulp (Real.artanh v))
    (hK : ∀ a : Binary64, Fin64 a → tiny ≤ ExecFloat.Binary.toNatBits a →
      ExecFloat.Binary.toNatBits a < 0x3ff0000000000000 →
      Fin64 (K a) ∧ |val (K a) - Real.artanh (val a)| ≤ 2 ^ p * ulp (Real.artanh (val a))) :
    AtanhSpec64 (atanhS tiny K) p := by
  refine ⟨fun x hx hx1 => ?_, ?_⟩
  · unfold atanhS
    rw [sp64_absW]
    split_ifs with h1 h2 h3
    · exact ⟨hx, hT _ (sp64_abs_le_of hx ht0 h2)⟩
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hm := hK _ fa (by rw [ta]; omega) (by rw [ta]; omega)
      rw [va] at hm
      exact sp64_oddP artanh_odd hx hn hm.1 hm.2
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = F64.wOne64 := by
        unfold F64.wOne64; omega
      rw [he, sp64_wa_one] at hv
      exact absurd hx1 (by rw [hv]; norm_num)
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := F64.wOne64 + 1) (c := ExecFloat.Binary.toNatBits x % 2 ^ 63)
        (by unfold F64.wOne64; norm_num) (by unfold F64.wOne64; omega)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1.le)
  · refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · unfold atanhS; rfl
    · unfold atanhS; rfl
    · unfold atanhS
      rw [sp64_absW]
      have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < F64.wOne64 + 1 :=
        fun h => hx (Mathri.Atan.sp64_dom h)
      unfold F64.wOne64 at h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      exact sp64_isNaN_nan
    · have h := sp64_zero hx h0
      unfold atanhS; rw [sp64_absW, h]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by norm_num)),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

/-! ## Helpers -/

/-- A word at least `c`: a value at least `wordAbs c`. -/
theorem word_ge {a : Binary64} (fa : Fin64 a) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits a) (hp : ExecFloat.Binary.toNatBits a < 2 ^ 63) :
    wordAbs c ≤ val a := by
  have h0 := (val_word_sign a fa).1 hp
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a :=
    Nat.mod_eq_of_lt hp
  have k := word_cmp fa hc
  rw [hm, abs_of_nonneg h0] at k
  rcases h.lt_or_eq with h | h
  · exact (k.2.2 h).le
  · exact (k.2.1 h.symm).ge

/-- A word below `c`: a value below `wordAbs c`. -/
theorem word_lt {a : Binary64} (fa : Fin64 a) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : ExecFloat.Binary.toNatBits a < c) (hp : ExecFloat.Binary.toNatBits a < 2 ^ 63) :
    val a < wordAbs c := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a :=
    Nat.mod_eq_of_lt hp
  have k := (word_cmp fa hc).1 (by rw [hm]; exact h)
  exact (le_abs_self _).trans_lt k

/-- Halving, exact away from the subnormals. -/
theorem half_exact64 {y : Binary64} (fy : Fin64 y) (h1 : 2 ^ (-1021 : ℤ) ≤ |val y|) :
    Fin64 (y * d64 wHalfP1) ∧ val (y * d64 wHalfP1) = val y / 2 := by
  obtain ⟨fh, vh⟩ := F64.of_decodes (w := wHalfP1) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have hM := abs_val_le_max fy
  rw [posMax_eq] at hM
  have fm : Fin64 (y * d64 wHalfP1) := mul_fin fy fh (by
    rw [vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) * (1 / 2) ≤ 2 ^ (1023 : ℤ) := by norm_num
    nlinarith only [hM, this])
  refine ⟨fm, ?_⟩
  have hy1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y| :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1
  have hy2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y * 2 ^ (-1 : ℤ)| := by
    have h2 : (0 : ℝ) < 2 ^ (-1 : ℤ) := zpow_pos (by norm_num) _
    rw [abs_mul, abs_of_pos h2]
    have : (2 : ℝ) ^ (-1021 : ℤ) * 2 ^ (-1 : ℤ) = 2 ^ (-1022 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    rw [← this]; exact mul_le_mul_of_nonneg_right h1 h2.le
  rw [mul_val fm, vh, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num,
    roundAt_mul_two_zpow (-1) hy1 hy2, roundAt_of_onGrid (onGrid_val fy), zpow_neg_one,
    div_eq_mul_inv]

/-- `log(2a)` against `arsinh a`, from `a = 2^25` up: within `|arsinh a|/2^56`. -/
theorem asinh_big64 {A : ℝ} (hA : 2 ^ 25 ≤ A) :
    |Real.log (2 * A) - Real.arsinh A| ≤ |Real.arsinh A| / 2 ^ 56 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  set q := √(1 + A ^ 2) with hqd
  have hqS : q ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqA : A ≤ q := by nlinarith only [hqS, hq0, hA0]
  have hT : 0 < A + q := by linarith only [hA0, hq0]
  have hLT : Real.arsinh A = Real.log (A + q) := rfl
  have d0 : Real.log (2 * A) ≤ Real.log (A + q) :=
    Real.log_le_log (by positivity) (by linarith only [hqA])
  have d1 : Real.log (A + q) - Real.log (2 * A) ≤ 1 / 2 ^ 52 := by
    have k := Real.log_le_sub_one_of_pos (div_pos hT (by positivity : (0 : ℝ) < 2 * A))
    rw [Real.log_div hT.ne' (by positivity)] at k
    have : (A + q) / (2 * A) - 1 ≤ 1 / 2 ^ 52 := by
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      have h1 : (q - A) * (q + A) = 1 := by nlinarith only [hqS]
      have h2 : (q - A) * (2 * A) ≤ 1 := by nlinarith only [h1, hqA, hq0, hA0]
      have h3 : (1 : ℝ) ≤ 1 / 2 ^ 52 * (2 * A) * (2 * A) := by nlinarith only [hA]
      nlinarith only [h2, h3, hA0, hqA]
    linarith only [k, this]
  have hlA : 17 ≤ Real.log A := by
    have := Real.log_le_log (by positivity) hA
    rw [Real.log_pow] at this; push_cast at this
    linarith only [this, Mathri.Real.log2_gt]
  have e2 : Real.log (2 * A) = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hA0.ne'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hLT, abs_of_nonneg (by linarith only [d0, e2, hlA, hl2] : (0 : ℝ) ≤ Real.log (A + q)),
    abs_sub_comm, abs_of_nonneg (by linarith only [d0])]
  have : (1 : ℝ) / 2 ^ 52 ≤ 17 / 2 ^ 56 := by norm_num
  linarith only [d1, d0, e2, hlA, hl2, this]

/-- `log(2a)` against `arcosh a`, from `a = 2^25` up: within `|arcosh a|/2^56`. -/
theorem acosh_big64 {A : ℝ} (hA : 2 ^ 25 ≤ A) :
    |Real.log (2 * A) - Real.arcosh A| ≤ |Real.arcosh A| / 2 ^ 56 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  set q := √(A ^ 2 - 1) with hqd
  have hA1 : 1 ≤ A ^ 2 := by nlinarith only [hA]
  have hqS : q ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by linarith only [hA1])
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqA : q ≤ A := by nlinarith only [hqS, hq0, hA0]
  -- `q ≥ A - 1/A`
  have hqB : A - 1 / 2 ^ 24 ≤ q := by
    by_contra hc
    have hc' : q < A - 1 / 2 ^ 24 := lt_of_not_ge hc
    have h1 : 0 ≤ A - 1 / 2 ^ 24 := by linarith only [hA]
    have : q ^ 2 < (A - 1 / 2 ^ 24) ^ 2 := by nlinarith only [hc', hq0, h1]
    nlinarith only [this, hqS, hA]
  have hT : 0 < A + q := by linarith only [hA0, hq0]
  have hLT : Real.arcosh A = Real.log (A + q) := rfl
  have d0 : Real.log (A + q) ≤ Real.log (2 * A) := Real.log_le_log hT (by linarith only [hqA])
  have d1 : Real.log (2 * A) - Real.log (A + q) ≤ 1001 / 1000 / 2 ^ 52 := by
    have k := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 2 * A) hT)
    rw [Real.log_div (by positivity) hT.ne'] at k
    have : 2 * A / (A + q) - 1 ≤ 1001 / 1000 / 2 ^ 52 := by
      rw [div_sub_one hT.ne', div_le_iff₀ hT]
      -- `(A - q)(A + q) = 1`
      have h1 : (A - q) * (A + q) = 1 := by nlinarith only [hqS]
      have hAq : 2 ^ 26 - 1 ≤ A + q := by linarith only [hA, hqB]
      have h3 := mul_le_mul hAq hAq (by norm_num) hT.le
      have h2 : (1 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 * (A + q) * (A + q) := by
        have : (1 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 * ((2 ^ 26 - 1) * (2 ^ 26 - 1)) := by norm_num
        nlinarith only [this, h3]
      nlinarith only [h1, h2, hT, hqA]
    linarith only [k, this]
  have hlA : 17 ≤ Real.log A := by
    have := Real.log_le_log (by positivity) hA
    rw [Real.log_pow] at this; push_cast at this
    linarith only [this, Mathri.Real.log2_gt]
  have e2 : Real.log (2 * A) = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hA0.ne'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 ≤ Real.log (A + q) := by linarith only [d1, e2, hlA, hl2]
  rw [hLT, abs_of_nonneg hpos, abs_of_nonneg (by linarith only [d0])]
  have : (1001 : ℝ) / 1000 / 2 ^ 52 ≤ (17 - 1001 / 1000 / 2 ^ 52) / 2 ^ 56 := by norm_num
  linarith only [d1, d0, e2, hlA, hl2, this]

end Mathri.Asinh
