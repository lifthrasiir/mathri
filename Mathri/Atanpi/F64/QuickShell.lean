/-
The shell of the binary64 `atanpi` and `asinpi` programs with one test on the way to the core:

    a = |x|
    if lo ≤ word(a) < lo + len:  ±K(a)
    else rest(x)

`rest` is the model of a whole program with the promise; the program holds its few operations off the
range of the core (`atanpiOutIR`: `x/RN(π)` for a tiny `x`, `±1/2` for a huge one, NaN;
`asinpiOutIR`), so that no input needs a call and SPMD code computes every arm in the vector.
There the core's argument is a constant in the lanes off the range: a subnormal square costs x86
a hundred cycles. `quickAtanpi_spec`, `quickAsinpi_spec`: with a core `K` within `2^p` ulp on the
range, the whole is within `2^p` ulp.
-/
module

public import Mathri.Atanpi.F64.Fn
public import Mathri.Atanpi.F64.AsinFn
public import Mathri.Atanpi.Spec64
public import Mathri.Atan.F64.FnEval
import Mathri.Atan.F64.PnShell
import Mathri.Atanpi.F64.P0.Spec
import Mathri.Atanpi.F64.P0.AsinSpec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The model: `±K(|x|)` where the word of `|x|` is in `[lo, lo + len)`, `rest x` elsewhere. -/
def quickOddF (lo len : BitVec 64) (K rest : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - lo).toNat < len.toNat then a64Sgn (K (d64 (absW x).toNat)) x else rest x

/-- The program: the core on `[a, |x|'s word, x's word, x]`, `out` on `[|x|'s word, x's word, x]`. -/
def quickOddIR (lo len : BitVec 64) (K : Exp [.f64, .u64, .u64, .f64] .f64)
    (out : Exp [.u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word len)) true)
    (a64SgnIR (.let_ "a" (.ofBits64 (.ite (.ult (.isub (v# 0) (.word lo)) (.word len)) (v# 0) (.word lo))) K)
      (v# 1))
    out))

private theorem coreArg_eval {lo len : BitVec 64} {K : Exp [.f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64} (pool : Nat → Binary32)
    (hK : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]), K.evalP pool (.cons a ρ) = k a)
    (w : BitVec 64) (ρ : Env [.u64, .f64]) (h : (w - lo).toNat < len.toNat) :
    (Exp.let_ "a" (.ofBits64 (.ite (.ult (.isub (v# 0) (.word lo)) (.word len)) (v# 0) (.word lo))) K).evalP
      pool (.cons w ρ) = k (d64 w.toNat) := by
  rw [a64let_eval, hK]
  refine congrArg (fun v : BitVec 64 => k (d64 v.toNat)) ?_
  refine (a64ite_T _ ?_).trans ?_
  · exact decide_eq_true h
  · rfl

theorem quickOddIR_eval {lo len : BitVec 64} {K : Exp [.f64, .u64, .u64, .f64] .f64}
    {out : Exp [.u64, .u64, .f64] .f64} {k rest : Binary64 → Binary64}
    (hK : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      K.evalP pool (.cons a ρ) = k a)
    (ho : ∀ (pool : Nat → Binary32) (x : Binary64), ¬ (absW x - lo).toNat < len.toNat →
      out.evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = rest x) (name : String) :
    (⟨name, quickOddIR lo len K out⟩ : Fn1D).run = quickOddF lo len k rest := by
  funext x
  show (quickOddIR lo len K out).evalP _ (.cons x .nil) = _
  unfold quickOddIR quickOddF
  rw [a64let_eval, a64let_eval]
  by_cases h : (absW x - lo).toNat < len.toNat
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    exact congrArg (fun r : Binary64 => ExecFloat.Binary.ofNatBits (bits64 r ^^^ (bits64 x &&& wSgn64)).toNat)
      (coreArg_eval _ (hK _) (absW x) _ h)
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans (ho _ _ h)
    exact decide_eq_false h

/-! ## Off the range -/

/-- `atanpi` off `[lo, hi)`, `lo ≤ 2^-28`, `2^54 ≤ hi`, on `[|x|'s word, x's word, x]`. -/
def atanpiOutIR (lo : BitVec 64) : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.note (.rem "Outside the range of the core: x/pi for a tiny x, +-1/2 for a huge one, NaN.")
      (.ult (v# 0) (.word lo))) (.div64 (v# 2) (.f64 wPIh))
    (.ite (.expect (.ult (v# 0) (.word 0x7ff0000000000001#64)) true) (a64SgnIR (.f64 wHalf64) (v# 1))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- `asinpi` off `[2^-26, 1)`, on `[|x|'s word, x's word, x]`. -/
def asinpiOutIR : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.note (.rem "|x| < 2^-26: x/pi. +-1 gives +-1/2; |x| > 1 and NaN give NaN.")
      (.ult (v# 0) (.word 0x3e50000000000000#64))) (.div64 (v# 2) (.f64 wPIh))
    (.ite (.expect (.ult (v# 0) (.word 0x3ff0000000000001#64)) true) (a64SgnIR (.f64 wHalf64) (v# 1))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- Off its core's range `Mathri.Atanpi.atp64F` is the arms of `atanpiOutIR`. -/
theorem atanpiOut_eval (W : A64Words) {lo len : BitVec 64} (h0 : lo.toNat ≤ 0x3e30000000000000)
    (h1 : 0x4350000000000000 ≤ lo.toNat + len.toNat) (pool : Nat → Binary32) (x : Binary64)
    (h : ¬ (absW x - lo).toNat < len.toNat) :
    (atanpiOutIR lo).evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = atp64F true W x := by
  rw [BitVec.toNat_sub] at h
  have hw : (absW x).toNat < 2 ^ 63 := by rw [sp64_absW]; omega
  have hl := len.isLt
  unfold atanpiOutIR atp64F
  by_cases h1 : (absW x).toNat < lo.toNat
  · rw [ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (show (absW x).toNat < 0x3e30000000000000 by omega)]
    exact a64ite_T _ (by exact decide_eq_true h1)
  · refine (a64ite_F _ (by exact decide_eq_false h1)).trans ?_
    by_cases h2 : (absW x).toNat < 0x7ff0000000000001
    · rw [ite_eq_left h2, ite_eq_right (by omega)]
      exact a64ite_T _ (by exact decide_eq_true h2)
    · rw [ite_eq_right h2]
      exact a64ite_F _ (by exact decide_eq_false h2)

/-- `Mathri.Atanpi.asp64F` off `[2^-26, 1)`. -/
theorem asinpiOut_eval (pool : Nat → Binary32) (x : Binary64)
    (h : ¬ (absW x - 0x3e50000000000000#64).toNat < (0x01a0000000000000#64).toNat) :
    asinpiOutIR.evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = asp64F true x := by
  rw [BitVec.toNat_sub] at h
  simp only [BitVec.toNat_ofNat] at h
  have hw : (absW x).toNat < 2 ^ 63 := by rw [sp64_absW]; omega
  unfold asinpiOutIR asp64F wOne64
  by_cases h1 : (absW x).toNat < 0x3e50000000000000
  · rw [ite_eq_left (by omega), ite_eq_left (show (absW x).toNat < 0x3e50000000000000 by omega)]
    exact a64ite_T _ (by exact decide_eq_true h1)
  · rw [ite_eq_right (by omega)]
    refine (a64ite_F _ (by exact decide_eq_false h1)).trans ?_
    by_cases h2 : (absW x).toNat < 0x3ff0000000000001
    · rw [ite_eq_left (by omega)]
      exact a64ite_T _ (by exact decide_eq_true h2)
    · rw [ite_eq_right (by omega)]
      exact a64ite_F _ (by exact decide_eq_false h2)

/-- Outside the range the program is `rest`. -/
private theorem quickOddF_out {lo len : BitVec 64} (K rest : Binary64 → Binary64) {x : Binary64}
    (hl : lo.toNat + len.toNat ≤ 2 ^ 63)
    (h : ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat)) :
    quickOddF lo len K rest x = rest x := by
  unfold quickOddF
  refine ite_eq_right (fun hc => h ?_)
  rw [BitVec.toNat_sub, sp64_absW] at hc
  have := lo.isLt
  omega

/-- The core's promise on the range, for `g`. -/
def QuickCoreOK (g : ℝ → ℝ) (lo len : BitVec 64) (K : Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ (a : Binary64) (w : ℕ), Fin64 a → ExecFloat.Binary.toNatBits a = w → lo.toNat ≤ w →
    w < lo.toNat + len.toNat → val a = wordAbs w →
    Fin64 (K a) ∧ |val (K a) - g (val a)| ≤ 2 ^ p * ulp (g (val a))

/-- Every finite input: the core's bound or `rest`'s. -/
private theorem quickOddF_fin {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {lo len : BitVec 64}
    {K rest : Binary64 → Binary64} {p : ℤ} (h0 : 2 ^ 52 ≤ lo.toNat)
    (hl : lo.toNat + len.toNat ≤ 2 ^ 63) (hK : QuickCoreOK g lo len K p) {x : Binary64}
    (hx : Fin64 x) (hr : Fin64 (rest x) ∧ |val (rest x) - g (val x)| ≤ 2 ^ p * ulp (g (val x))) :
    Fin64 (quickOddF lo len K rest x) ∧
      |val (quickOddF lo len K rest x) - g (val x)| ≤ 2 ^ p * ulp (g (val x)) := by
  by_cases h : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    have hm := hK _ _ fa ta h.1 h.2 va
    unfold quickOddF
    rw [ite_eq_left (by rw [BitVec.toNat_sub, sp64_absW]; have := lo.isLt; omega)]
    rw [va] at hm
    exact pn_odd hodd hx hn hm.1 hm.2
  · rw [quickOddF_out K rest hl h]; exact hr

/-- **`atanpi`**: the core within `2^p` ulp and a program `rest` within `2^p` ulp. -/
theorem quickAtanpi_spec {lo len : BitVec 64} {K rest : Binary64 → Binary64} {p : ℤ}
    (h0 : 2 ^ 52 ≤ lo.toNat) (hl : lo.toNat + len.toNat ≤ 0x7ff0000000000000)
    (hK : QuickCoreOK atanpiR lo len K p) (hr : AtanpiSpec64 rest p) :
    AtanpiSpec64 (quickOddF lo len K rest) p := by
  obtain ⟨h, h1, h2, h3, h4⟩ := hr
  have out : ∀ x : Binary64, ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat) →
      quickOddF lo len K rest x = rest x := fun x hx => quickOddF_out K rest (by omega) hx
  refine ⟨fun x hx => quickOddF_fin atanpiR_neg h0 (by omega) hK hx (h x hx), fun x hx => ?_, ?_, ?_,
    fun x hx hv => ?_⟩
  · rw [out x (by have := sp64_nan_word hx; omega)]; exact h1 x hx
  · rw [out _ (by rw [sp64_inf_val]; omega)]; exact h2
  · rw [out _ (by rw [sp64_ninf_val]; omega)]; exact h3
  · rw [out x (by rw [sp64_zero hx hv]; omega)]; exact h4 x hx hv

/-- **`asinpi`**: the core within `2^p` ulp and a program `rest` within `2^p` ulp. -/
theorem quickAsinpi_spec {lo len : BitVec 64} {K rest : Binary64 → Binary64} {p : ℤ}
    (h0 : 2 ^ 52 ≤ lo.toNat) (hl : lo.toNat + len.toNat ≤ wOne64)
    (hK : QuickCoreOK asinpiR lo len K p) (hr : AsinpiSpec64 rest p) :
    AsinpiSpec64 (quickOddF lo len K rest) p := by
  obtain ⟨h, h1, h2, h3, h4⟩ := hr
  have hl' : lo.toNat + len.toNat ≤ 0x3ff0000000000000 := hl
  have out : ∀ x : Binary64, ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat) →
      quickOddF lo len K rest x = rest x := fun x hx => quickOddF_out K rest (by omega) hx
  refine ⟨fun x hx hx1 => quickOddF_fin asinpiR_neg h0 (by omega) hK hx (h x hx hx1),
    fun x hx => ?_, fun x hx hv => ?_, ?_, ?_⟩
  · rw [out x (fun hc => hx (sp64_dom (by unfold wOne64; omega)))]; exact h1 x hx
  · rw [out x (by rw [sp64_zero hx hv]; omega)]; exact h2 x hx hv
  · rw [out _ (by rw [toNatBits_ofNatBits_lt _ (by norm_num)]; omega)]; exact h3
  · rw [out _ (by rw [toNatBits_ofNatBits_lt _ (by norm_num)]; omega)]; exact h4

/-- Within `1` ulp is within `2^p` ulp. -/
theorem atanpiSpec64_mono {f : Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (h : AtanpiSpec64 f 0) :
    AtanpiSpec64 f p :=
  ⟨fun x hx => ⟨(h.1 x hx).1, pn_ulp_le hp (by simpa using (h.1 x hx).2)⟩, h.2⟩

theorem asinpiSpec64_mono {f : Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (h : AsinpiSpec64 f 0) :
    AsinpiSpec64 f p :=
  ⟨fun x hx hx1 => ⟨(h.1 x hx hx1).1, pn_ulp_le hp (by simpa using (h.1 x hx hx1).2)⟩, h.2⟩

theorem acospiSpec64_mono {f : Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (h : AcospiSpec64 f 0) :
    AcospiSpec64 f p :=
  ⟨fun x hx hx1 => ⟨(h.1 x hx hx1).1, pn_ulp_le hp (by simpa using (h.1 x hx hx1).2)⟩, h.2⟩

end Mathri.Atanpi
