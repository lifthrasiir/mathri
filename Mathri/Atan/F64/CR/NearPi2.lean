/-
`acos x` for `|x| < 2^-27`, rounded to nearest (`acosNear`): `π/2 - x`, of which the high part of `π/2` and the
rounded rest pass the rounding test of the programs on cells of `x²` (`Mathri.Atan.Geo.tryF`) but for about one
`x` in 300 of those from `2^-55` up. In the SPMD versions this arm is before the kernel, which then a lane below
`2^-27` no longer has the others wait for: of the inputs spread over all exponents half of those above `2^-55`.
-/
module

public import Mathri.Atan.F64.CR.TinyFirst
public import Mathri.Atan.F64.CR.GeoFn
public import Mathri.Atan.F64.CR.SqFn
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.CR.GeoSpec
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 FloatLib.Floats
open Formats.BinaryInterchange

/-- `2^-27`. -/
def wNear : BitVec 64 := 0x3e40000000000000#64

/-- `π/2 - x` with its rounding test, before `slow`. -/
def acosNearIR (slow : Fn1D) (cold : String) : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-27: acos x is pi/2 - x but for less than |x|*2^-54.") <|
  .let_ "s" (.f64 wPI2h) (.let_ "l" (.sub64 (.f64 wPI2l) (v# 1)) (tryIR true (.succ .zero) .zero (.succ (.succ .zero)) slow cold))

/-- `c` but below `2^-27`, where `acosNearIR` comes first. -/
def nearFirst (slow : Fn1D) (cold : String) (c : Fn1D) : Fn1D := tinyFirst wNear (acosNearIR slow cold) c

theorem nearFirst_spec {slow c : Fn1D} (cold : String) (hs : AcosSpec64CR slow.run) (hc : AcosSpec64CR c.run) :
    AcosSpec64CR (nearFirst slow cold c).run := by
  obtain ⟨c1, c2⟩ := hc
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩ <;> unfold nearFirst <;> rw [tinyFirst_run] <;> split_ifs with h
  · have e : (acosNearIR slow cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        tryF true (d64 wPI2h) (d64 wPI2l - x) (slow.run x) := by
      unfold acosNearIR
      rw [Exp.evalP, Exp.evalP, Exp.evalP, tryIR_eval]
      simp only [Env.get, Exp.evalP, d64]
    rw [e]
    have hx27 : |val x| ≤ 1 / 2 ^ 27 := by
      have := (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 h
      have ew : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
      rw [ew] at this; exact this.le
    obtain ⟨fh, vh⟩ := sp64_PI2h
    obtain ⟨fl, vl⟩ := sp64_PI2l
    have hl : |val (d64 wPI2l) - val x| ≤ 1 / 2 ^ 26 := by
      rw [vl]
      have := abs_sub (4967757600021511 / 2 ^ 106 : ℝ) (val x)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 4967757600021511 / 2 ^ 106)] at this
      have q : (4967757600021511 : ℝ) / 2 ^ 106 + 1 / 2 ^ 27 ≤ 1 / 2 ^ 26 := by norm_num
      linarith only [this, hx27, q]
    have fL := sub_fin fl hx (hl.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num))))
    have vL := sub_val fL
    have eL := rn_err (val (d64 wPI2l) - val x)
    rw [← vL] at eL
    have bL : |val (d64 wPI2l - x)| ≤ 1 / 2 ^ 25 := by
      have := abs_sub_abs_le_abs_sub (val (d64 wPI2l - x)) (val (d64 wPI2l) - val x)
      linarith only [this, eL, hl, (by norm_num : (1 : ℝ) / 2 ^ 26 / 2 ^ 53 + 1 / 2 ^ 200 + 1 / 2 ^ 26 ≤ 1 / 2 ^ 25),
        div_le_div_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 2 ^ 53)]
    refine try_spec true fh fL (by rw [vh]; norm_num) (bL.trans (by norm_num)) (.inl rfl) ?_ (hs.1 x hx hx1)
    have P := sp64_pi2.1
    have A := fk_asin_small (hx27.trans (by norm_num))
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    have k : val (d64 wPI2h) + val (d64 wPI2l - x) - (Real.pi / 2 - Real.arcsin (val x)) =
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2) +
          (val (d64 wPI2l - x) - (val (d64 wPI2l) - val x)) + (Real.arcsin (val x) - val x) := by ring
    rw [k, ite_eq_left rfl]
    have t := abs_add_three (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2)
      (val (d64 wPI2l - x) - (val (d64 wPI2l) - val x)) (Real.arcsin (val x) - val x)
    have l0 := abs_nonneg (val (d64 wPI2l - x))
    have b1 := div_le_div_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    have b2 := div_le_div_of_nonneg_right hx27 (by positivity : (0 : ℝ) ≤ 2 ^ 54)
    have q : (1 : ℝ) / 2 ^ 90 + (1 / 2 ^ 26 / 2 ^ 53 + 1 / 2 ^ 200) + 3 / 4 * (1 / 2 ^ 27 / 2 ^ 54) ≤
        9 / 10 / 2 ^ 61 := by norm_num
    linarith only [t, P, eL, A, b1, b2, q, l0]
  · exact c1 x hx hx1
  · exact absurd (sp64_dom (by unfold wNear at h; change _ < 0x3e40000000000000 at h; unfold wOne64; omega)) hx
  · exact c2 x hx

/-- `acos64SqCRIR` without its arm for `|x| < 2^-55`. -/
def acosFarIR (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "x = 1 gives 0, x = -1 gives pi, |x| > 1 gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.let_ "ux" (v# 1) (a64SelIR false acc (.let_ "a" (.ofBits64 (v# 1)) (sqAcosCRIR fm))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wPIh))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- Behind the arm of `acosNearIR` the one for `|x| < 2^-55` is not missed. -/
theorem nearFirst_far (slow : Fn1D) (cold name : String) (fm : Bool)
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    (nearFirst slow cold ⟨name, acosFarIR fm acc⟩).run = (nearFirst slow cold ⟨name, acos64SqCRIR fm acc⟩).run := by
  funext x
  unfold nearFirst
  rw [tinyFirst_run, tinyFirst_run]
  split_ifs with h
  · rfl
  · unfold Fn1D.run acosFarIR acos64SqCRIR
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    have h' : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat := by
      rw [show bits64 x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) from rfl, sp64_absW]
      change ¬ _ < 0x3e40000000000000 at h
      change ¬ _ < 0x3c80000000000000
      omega
    rw [ite_eq_right h']

theorem acosFar_spec {slow c : Fn1D} (cold : String) {name : String} {fm : Bool}
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} (e : c = ⟨name, acos64SqCRIR fm acc⟩)
    (hs : AcosSpec64CR slow.run) (hc : AcosSpec64CR c.run) :
    AcosSpec64CR (nearFirst slow cold ⟨name, acosFarIR fm acc⟩).run := by
  rw [nearFirst_far, ← e]; exact nearFirst_spec cold hs hc

/-- `asin64SqCRIR` without its arm for `|x| < 2^-26`. -/
def asinFarIR (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "|x| = 1 gives +-pi/2, |x| > 1 gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.let_ "ux" (v# 1) (a64SelIR true acc (.let_ "a" (.ofBits64 (v# 1)) (sqAsinCRIR fm))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (a64SgnIR (.f64 wPI2h) (v# 1))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- The arm for `|x| < 2^-26` may come first. -/
theorem tinyFirst_far (name : String) (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    (tinyFirst 0x3e50000000000000#64 asinTinyRN ⟨name, asinFarIR fm acc⟩).run =
      (tinyFirst 0x3e50000000000000#64 asinTinyRN ⟨name, asin64SqCRIR fm acc⟩).run := by
  funext x
  rw [tinyFirst_run, tinyFirst_run]
  split_ifs with h
  · rfl
  · unfold Fn1D.run asinFarIR asin64SqCRIR
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    have h' : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e50000000000000#64).toNat := by
      rwa [show bits64 x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) from rfl, sp64_absW]
    rw [ite_eq_right h']

theorem asinFar_spec {c : Fn1D} {name : String} {fm : Bool} {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    (e : c = ⟨name, asin64SqCRIR fm acc⟩) (hc : AsinSpec64CR c.run) :
    AsinSpec64CR (tinyFirst 0x3e50000000000000#64 asinTinyRN ⟨name, asinFarIR fm acc⟩).run := by
  rw [tinyFirst_far, ← e]; exact asinTiny_spec hc

end Mathri.Atan.Geo
