/-
The rest of the inputs of the binary64 `asinh` and `atanh`: `x` itself below a threshold (`tinyFn`), in line,
and another program elsewhere, so that they cost a test and no call, in the SIMD versions too. `coldFn` is a
program called as a cold function.
-/
module

public import Mathri.Asinh.Ite
public import Mathri.Asinh.Spec
public import Mathri.IR.Cold
import Mathri.Asinh.F64.AtanhCore
import Mathri.Asinh.F64.Core
import Mathri.Asinh.F64.P26.Spec
import Mathri.Asinh.F64.Shell
import Mathri.F64.Bits
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `|x| < w`, by the words. -/
def tinyIR (w : BitVec 64) : Exp [.f64] .bool :=
  .ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word w)

/-- `x` for `|x| < w`, else `g`. -/
def tinyFn (w : BitVec 64) (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (tinyIR w) false) (.flag .underflow (v# 0) (v# 0)) g.body⟩

/-- `g` as a cold function alone. -/
def coldFn (g : Fn1D) (cold : String) : Fn1D := ⟨cold, g.cold cold (v# 0)⟩

theorem coldFn_run (g : Fn1D) (cold : String) (x : Binary64) : (coldFn g cold).run x = g.run x := rfl

theorem coldFn_acosh {g : Fn1D} {p : ℤ} (hg : AcoshSpec64 g.run p) (cold : String) :
    AcoshSpec64 (coldFn g cold).run p := hg

theorem coldFn_asinh {g : Fn1D} {p : ℤ} (hg : AsinhSpec64 g.run p) (cold : String) :
    AsinhSpec64 (coldFn g cold).run p := hg

theorem coldFn_atanh {g : Fn1D} {p : ℤ} (hg : AtanhSpec64 g.run p) (cold : String) :
    AtanhSpec64 (coldFn g cold).run p := hg

/-- A program in line. -/
theorem body_eval (g : Fn1D) (x : Binary64) :
    g.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = g.run x := rfl

theorem tinyIR_eval (w : BitVec 64) (x : Binary64) :
    (tinyIR w).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      decide (ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat) := by
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [← ha]
  simp only [tinyIR, Exp.evalP, Env.get]

theorem tinyFn_run (w : BitVec 64) (g : Fn1D) (name : String) (x : Binary64) :
    (tinyFn w g name).run x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat then x else g.run x := by
  unfold tinyFn Fn1D.run Exp.eval
  refine (expect_evalP (tinyIR_eval w x)).trans ?_
  rw [body_eval]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

private theorem below {w : BitVec 64} (hw : 2 ^ 52 ≤ w.toNat) {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat) : |val x| ≤ wordAbs w.toNat :=
  ((word_cmp hx hw).1 h).le

/-- **`asinh` with `x` itself below `w`**, around a program within `2^p` ulp. -/
theorem tinyFn_asinh {w : BitVec 64} {p : ℤ} (hw : 2 ^ 52 ≤ w.toNat) (h1 : w.toNat ≤ 0x7ff0000000000000)
    (hT : ∀ v : ℝ, |v| ≤ wordAbs w.toNat → |v - Real.arsinh v| ≤ 2 ^ p * ulp (Real.arsinh v)) {g : Fn1D}
    (hg : AsinhSpec64 g.run p) (name : String) : AsinhSpec64 (tinyFn w g name).run p := by
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat →
      (tinyFn w g name).run x = g.run x := fun x h => by rw [tinyFn_run, ite_eq_right h]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat
    · rw [tinyFn_run, ite_eq_left h]; exact ⟨hx, hT _ (below hw hx h)⟩
    · rw [off x h]; exact hs x hx
  · rw [off _ (by
      rw [show ExecFloat.Binary.toNatBits F64.inf64 % 2 ^ 63 = 0x7ff0000000000000 by decide +kernel]; omega)]
    exact e1
  · rw [off _ (by
      rw [show ExecFloat.Binary.toNatBits F64.ninf64 % 2 ^ 63 = 0x7ff0000000000000 by decide +kernel]; omega)]
    exact e2
  · rw [off x (fun h => by have := sp64_nan_word hx; omega)]; exact e3 x hx
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat
    · rw [tinyFn_run, ite_eq_left h]
    · rw [off x h]; exact e4 x hx h0

/-- **`atanh` with `x` itself below `w`**, likewise. -/
theorem tinyFn_atanh {w : BitVec 64} {p : ℤ} (hw : 2 ^ 52 ≤ w.toNat) (h1 : w.toNat ≤ 0x3ff0000000000000)
    (hT : ∀ v : ℝ, |v| ≤ wordAbs w.toNat → |v - Real.artanh v| ≤ 2 ^ p * ulp (Real.artanh v)) {g : Fn1D}
    (hg : AtanhSpec64 g.run p) (name : String) : AtanhSpec64 (tinyFn w g name).run p := by
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have wa : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
  have off : ∀ x, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat →
      (tinyFn w g name).run x = g.run x := fun x h => by rw [tinyFn_run, ite_eq_right h]
  refine ⟨fun x hx h2 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat
    · rw [tinyFn_run, ite_eq_left h]; exact ⟨hx, hT _ (below hw hx h)⟩
    · rw [off x h]; exact hs x hx h2
  · rw [off _ (by
      rw [show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) % 2 ^ 63 =
        0x3ff0000000000000 by decide +kernel]; omega)]
    exact e1
  · rw [off _ (by
      rw [show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) % 2 ^ 63 =
        0x3ff0000000000000 by decide +kernel]; omega)]
    exact e2
  · rw [off x (fun h => ?_)]
    · exact e3 x hx
    · have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
      refine hx ⟨hf, ((word_cmp hf (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)).le.trans_eq wa⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat
    · rw [tinyFn_run, ite_eq_left h]
    · rw [off x h]; exact e4 x hx h0

/-- `2^-26`, `2^-27` and `2^-13`. -/
def wT26 : BitVec 64 := 0x3e50000000000000#64
@[inherit_doc wT26]
def wT27 : BitVec 64 := 0x3e40000000000000#64
@[inherit_doc wT26]
def wT13 : BitVec 64 := 0x3f20000000000000#64

private theorem of_rel {v F : ℝ} {p : ℤ} {c : ℝ} (hc : c ≤ 2 ^ p * 2 ^ (-53 : ℤ)) (h : |v - F| ≤ |F| * c) :
    |v - F| ≤ 2 ^ p * ulp F := by
  have h1 := mul_le_mul_of_nonneg_left (ulp_ge F) (two_zpow_pos p).le
  have h2 := mul_le_mul_of_nonneg_left hc (abs_nonneg F)
  linarith only [h, h1, h2]

private theorem unit_le {p : ℤ} (hp : 0 ≤ p) : (1 : ℝ) / 2 ^ 53 ≤ 2 ^ p * 2 ^ (-53 : ℤ) := by
  have h := mul_le_mul_of_nonneg_right (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hp) (two_zpow_pos (-53)).le
  exact le_of_eq_of_le (by norm_num) h

private theorem wa26 : wordAbs wT26.toNat = 1 / 2 ^ 26 := by
  rw [show wT26.toNat = 0x3e50000000000000 from rfl]; unfold wordAbs; norm_num
private theorem wa13 : wordAbs wT13.toNat = 1 / 2 ^ 13 := by
  rw [show wT13.toNat = 0x3f20000000000000 from rfl]; unfold wordAbs; norm_num

/-- `asinh` with `x` itself below `2^-26`: within one ulp there. -/
theorem tiny26_asinh {p : ℤ} (hp : 0 ≤ p) {g : Fn1D} (hg : AsinhSpec64 g.run p) (name : String) :
    AsinhSpec64 (tinyFn wT26 g name).run p :=
  tinyFn_asinh (by decide) (by decide) (fun v hv => of_rel (c := 1 / 2 ^ 53) (unit_le hp)
    ((asinh_tiny_real (hv.trans_eq wa26)).trans_eq (by ring))) hg name

private theorem atanh_tiny_abs {v : ℝ} (hv : |v| ≤ 1 / 2 ^ 26) :
    |v - Real.artanh v| ≤ |Real.artanh v| / 2 ^ 53 := by
  rcases le_total 0 v with h | h
  · exact atanh_tiny_real h ((le_abs_self v).trans hv)
  · have := atanh_tiny_real (v := -v) (by linarith only [h]) (by linarith only [neg_abs_le v, hv])
    rwa [artanh_odd, abs_neg, show -v - -Real.artanh v = -(v - Real.artanh v) by ring, abs_neg] at this

/-- `atanh` with `x` itself below `2^-26`. -/
theorem tiny26_atanh {p : ℤ} (hp : 0 ≤ p) {g : Fn1D} (hg : AtanhSpec64 g.run p) (name : String) :
    AtanhSpec64 (tinyFn wT26 g name).run p :=
  tinyFn_atanh (by decide) (by decide) (fun v hv => of_rel (c := 1 / 2 ^ 53) (unit_le hp)
    ((atanh_tiny_abs (hv.trans_eq wa26)).trans_eq (by ring))) hg name

/-- `atanh` within `2^26` ulp with `x` itself below `2^-13`. -/
theorem tiny13_atanh {g : Fn1D} (hg : AtanhSpec64 g.run 26) (name : String) :
    AtanhSpec64 (tinyFn wT13 g name).run 26 :=
  tinyFn_atanh (by decide) (by decide) (fun v hv => of_rel (c := 1 / 2 ^ 27) (by norm_num)
    ((atanh26_tiny (hv.trans_eq wa13)).trans_eq (by ring))) hg name

end Mathri.Asinh
