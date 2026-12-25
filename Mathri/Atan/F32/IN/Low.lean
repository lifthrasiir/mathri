/-
The binary32 `asinf_in` and `acosf_in` below the fast path of `Mathri.Atan.F32.IN.Row`, so that a vector with
such lanes needs no scalar call:

    |x| < 2^-6     y = x + x³·(1/6 + x²·(3/40 + 15x²/336)) in binary64, within `2^-51·|x|` of arcsin x
                   (`low_spec`), and the neighbour test on y (asinf, from 2^-12 up) or on RN(π/2) - y (acosf)
    |x| < 2^-12    asinf: `x` and its neighbour away from zero, [x, x] at ±0 (`F32.tinyAboveF`)
    otherwise      slow(x)
-/
module

public import Mathri.Atan.F32.IN.Row
public import Mathri.F32.InShell
import Mathri.Real.ArcTiny
import Mathri.Real.ArcsinTaylor
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.F32.Decode
import Mathri.F32.InShellSpec
import Mathri.F32.InTiny
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf nbrF32 nbrSel32 nbrF32IR nbrF32IR_eval nbrSel32_enclX tinyAboveF endsW)

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- The words of `1/6`, `3/40` and `15/336`. -/
def wL3 : Nat := 0x3fc5555555555555
def wL5 : Nat := 0x3fb3333333333333
def wL7 : Nat := 0x3fa6db6db6db6db7

/-- The word of `RN(π/2)`. -/
def wLPi2 : Nat := 0x3ff921fb54442d18

/-- `arcsin x` for `|x| ≤ 2^-6`. -/
def lowK (x : Binary64) : Binary64 :=
  let s := x * x
  ExecFloat.Binary.fma (x * s) (ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (d64 wL7) (d64 wL5)) (d64 wL3)) x

/-- `asinf_in` off the fast path. -/
def asinLowF (slow : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if ((wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x03000000#32).toNat then
    nbrSel32 (nbrF32 wNbrA (lowK (extF x))) (slow x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then
    ((tinyAboveF (wordOf x)).1, (tinyAboveF (wordOf x)).2.1)
  else slow x

/-- `acosf_in` off the fast path. -/
def acosLowF (slow : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3c800000#32).toNat then
    nbrSel32 (nbrF32 wNbrA (d64 wLPi2 - lowK (extF x))) (slow x)
  else slow x

/-! ## The programs -/

/-- `lowK`, on `[x, …]`. -/
def lowKIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "asin(x) for small x: x + x*w*(1/6 + ...), w = x^2.") <|
  .let_ "w" (.mul64 (v# 0) (v# 0))
    (.fma64 (.mul64 (v# 1) (v# 0)) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wL7) (.f64 wL5)) (.f64 wL3)) (v# 1))

/-- `tinyAboveF`, on `[aw, x]`. -/
def tinyLowIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  -- [ux, aw, x], then [ux', ux, aw, x]
  .note (.rem "Tiny x: x and its neighbour away from 0 (x = +-0: both x).") <|
  .let_ "ux" (.bits (v# 1))
  (.let_ "up" (.ite (.ult (v# 1) (.word 1#32)) (v# 0) (.iadd (v# 0) (.word 1#32)))
    (.ite (.ult (v# 1) (.word 0x80000000#32))
      (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 0)) .tnil))
      (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (v# 1)) .tnil))))

/-- `asinLowF`, on `[aw, x]`. -/
def asinLowIR (slow : Fn1I) (cold : String) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (.isub (v# 0) (.word 0x39800000#32)) (.word 0x03000000#32))
    -- [x64, aw, x], then [y, x64, aw, x]
    (.let_ "x64" (.ext (v# 1)) (.let_ "y" lowKIR (nbrF32IR wNbrA .zero (slow.cold cold (v# 6)))))
    (.ite (.expect (.ult (v# 0) (.word 0x39800000#32)) true) tinyLowIR (slow.cold cold (v# 1)))

/-- `acosLowF`, on `[aw, x]`. -/
def acosLowIR (slow : Fn1I) (cold : String) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (v# 0) (.word 0x3c800000#32)) true)
    (.let_ "x64" (.ext (v# 1)) (.let_ "y" (.sub64 (.f64 wLPi2) lowKIR)
      (nbrF32IR wNbrA .zero (slow.cold cold (v# 6)))))
    (slow.cold cold (v# 1))

/-! ## The programs compute the models -/

private theorem tinyLowIR_eval (x : Binary32) :
    tinyLowIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) =
      ((tinyAboveF (wordOf x)).1, (tinyAboveF (wordOf x)).2.1, ()) := by
  simp only [tinyLowIR, tinyAboveF, Exp.evalP, Env.get, decide_eq_true_eq, endsW, wordOf]
  split_ifs <;> rfl

theorem asinLowIR_eval (slow : Fn1I) (cold : String) (x : Binary32) :
    (asinLowIR slow cold).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) =
      ((asinLowF slow.run x).1, (asinLowF slow.run x).2, ()) := by
  unfold asinLowIR asinLowF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, tinyLowIR_eval]
  split_ifs with h1 h2
  · exact nbrF32IR_eval (z := slow.run x) wNbrA _ _ (fun a b c => rfl)
  · rfl
  · rfl

theorem acosLowIR_eval (slow : Fn1I) (cold : String) (x : Binary32) :
    (acosLowIR slow cold).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) =
      ((acosLowF slow.run x).1, (acosLowF slow.run x).2, ()) := by
  unfold acosLowIR acosLowF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs with h1
  · exact nbrF32IR_eval (z := slow.run x) wNbrA _ _ (fun a b c => rfl)
  · rfl

/-! ## The kernel's error -/

/-- **The error of `lowK`**, on real numbers. -/
private theorem low_real {X S T p q r y C3 C5 C7 : ℝ} (hX : |X| ≤ 1 / 64)
    (h3 : |C3 - 1 / 6| ≤ 1 / 2 ^ 55) (h5 : |C5 - 3 / 40| ≤ 1 / 2 ^ 55) (h7 : |C7 - 15 / 336| ≤ 1 / 2 ^ 55)
    (eS : |S - X * X| ≤ 1 / 9007199254740992 * |X * X| + 1 / 2 ^ 200)
    (eq : |q - (S * C7 + C5)| ≤ 1 / 9007199254740992 * |S * C7 + C5| + 1 / 2 ^ 200)
    (ep : |p - (S * q + C3)| ≤ 1 / 9007199254740992 * |S * q + C3| + 1 / 2 ^ 200)
    (eT : |T - X * S| ≤ 1 / 9007199254740992 * |X * S| + 1 / 2 ^ 200)
    (ey : |y - r| ≤ 1 / 9007199254740992 * |r| + 1 / 2 ^ 200) (hr : r = T * p + X) :
    |y - arcsin X| ≤ |X| / 2 ^ 51 + 1 / 2 ^ 190 := by
  have ha0 := abs_nonneg X
  have hXX : X * X = |X| * |X| := (abs_mul_abs_self X).symm
  have hx2 : |X| * |X| ≤ 1 / 64 * |X| := mul_le_mul_of_nonneg_right hX ha0
  have hx2' : |X * X| = |X| * |X| := abs_mul X X
  rw [hx2'] at eS
  have hS1 : |S| ≤ 1 / 4000 := by
    have := abs_le_of_sub eS; rw [hx2'] at this; linarith only [this, hx2, hX]
  have hSd : |S - X * X| ≤ 1 / 2 ^ 64 := by linarith only [eS, hx2, hX]
  -- the inner polynomial
  have hC7 : |C7| ≤ 1 := by
    have := abs_le_of_sub h7; norm_num at this ⊢; linarith only [this]
  have hSC : |S * C7| ≤ 1 / 4000 * 1 := pm hS1 hC7
  have hC5 : |C5| ≤ 1 / 10 := by
    have := abs_le_of_sub h5; norm_num at this ⊢; linarith only [this]
  have hq0 : |q - (X * X * (15 / 336) + 3 / 40)| ≤ 1 / 2 ^ 52 := by
    have e : q - (X * X * (15 / 336) + 3 / 40) =
        (q - (S * C7 + C5)) + S * (C7 - 15 / 336) + (S - X * X) * (15 / 336) + (C5 - 3 / 40) := by ring
    have k1 := abs_add4 (q - (S * C7 + C5)) (S * (C7 - 15 / 336)) ((S - X * X) * (15 / 336)) (C5 - 3 / 40)
    have k2 : |S * (C7 - 15 / 336)| ≤ 1 / 4000 * (1 / 2 ^ 55) := pm hS1 h7
    have k3 : |(S - X * X) * (15 / 336)| ≤ 1 / 2 ^ 64 * 1 := pm hSd (by norm_num [abs_of_pos])
    have k4 := abs_add_le (S * C7) C5
    rw [e]; linarith only [k1, k2, k3, k4, hSC, hC5, eq, h5]
  have hqa : |q| ≤ 1 / 4 := by
    have := abs_le_of_sub hq0
    have k := abs_add_le (X * X * (15 / 336)) (3 / 40)
    have k2 : |X * X * (15 / 336)| ≤ 1 / 64 * 1 :=
      pm (by rw [hx2']; linarith only [hx2, hX]) (by norm_num [abs_of_pos])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)] at k
    linarith only [this, k, k2]
  obtain ⟨w, hw⟩ : ∃ w, w = X * X * (X * X * (15 / 336) + 3 / 40) + 1 / 6 := ⟨_, rfl⟩
  have hSq : |S * q| ≤ 1 / 4000 * (1 / 4) := pm hS1 hqa
  have hC3 : |C3| ≤ 1 / 5 := by
    have := abs_le_of_sub h3; norm_num at this ⊢; linarith only [this]
  have hp0 : |p - w| ≤ 1 / 2 ^ 52 := by
    have e : p - w = (p - (S * q + C3)) + (S - X * X) * q +
        X * X * (q - (X * X * (15 / 336) + 3 / 40)) + (C3 - 1 / 6) := by rw [hw]; ring
    have k1 := abs_add4 (p - (S * q + C3)) ((S - X * X) * q)
      (X * X * (q - (X * X * (15 / 336) + 3 / 40))) (C3 - 1 / 6)
    have k2 : |(S - X * X) * q| ≤ 1 / 2 ^ 64 * (1 / 4) := pm hSd hqa
    have k3 : |X * X * (q - (X * X * (15 / 336) + 3 / 40))| ≤ 1 / 64 * (1 / 2 ^ 52) :=
      pm (by rw [hx2']; linarith only [hx2, hX]) hq0
    have k4 := abs_add_le (S * q) C3
    rw [e]; linarith only [k1, k2, k3, k4, hSq, hC3, ep, h3]
  have hpa : |p| ≤ 1 / 4 := by
    have h := abs_add_le (p - (S * q + C3)) (S * q + C3)
    rw [sub_add_cancel] at h
    have k4 := abs_add_le (S * q) C3
    linarith only [h, k4, hSq, hC3, ep]
  -- the cube
  have hXS : |X * S| ≤ |X| * (1 / 4000) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS1 ha0
  have hTd : |T - X * (X * X)| ≤ |X| / 2 ^ 60 + 1 / 2 ^ 199 := by
    have e : T - X * (X * X) = (T - X * S) + X * (S - X * X) := by ring
    have k := abs_add_le (T - X * S) (X * (S - X * X))
    have k2 : |X * (S - X * X)| ≤ |X| * (1 / 2 ^ 64) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hSd ha0
    rw [e]; linarith only [k, k2, eT, hXS, ha0]
  have hX3 : |X * (X * X)| ≤ |X| * (1 / 4096) := by
    rw [abs_mul, hx2']; exact mul_le_mul_of_nonneg_left (by linarith only [hx2, hX]) ha0
  -- the Taylor polynomial
  have hP := Mathri.Real.arcsin_taylor7 hX
  have h9 : |X| ^ 9 ≤ |X| / 2 ^ 48 := by
    have := pow_le_pow_left₀ ha0 hX 8
    have k := mul_le_mul_of_nonneg_left this ha0
    calc |X| ^ 9 = |X| * |X| ^ 8 := by ring
      _ ≤ |X| * (1 / 64) ^ 8 := k
      _ = |X| / 2 ^ 48 := by ring
  have hE : r - Mathri.Real.arcsinP7 X = (T - X * (X * X)) * p + X * (X * X) * (p - w) := by
    rw [hr, hw]; unfold Mathri.Real.arcsinP7; ring
  have k1 : |(T - X * (X * X)) * p| ≤ (|X| / 2 ^ 60 + 1 / 2 ^ 199) * (1 / 4) := pm hTd hpa
  have k2 : |X * (X * X) * (p - w)| ≤ |X| * (1 / 4096) * (1 / 2 ^ 52) := pm hX3 hp0
  have k3 : |r - Mathri.Real.arcsinP7 X| ≤ |X| / 2 ^ 61 + 1 / 2 ^ 200 := by
    rw [hE]; have := abs_add_le ((T - X * (X * X)) * p) (X * (X * X) * (p - w))
    linarith only [this, k1, k2, ha0]
  have hTa : |T| ≤ |X| * (1 / 2048) + 1 / 2 ^ 199 := by
    have := abs_le_of_sub hTd; linarith only [this, hX3, ha0]
  have hra : |r| ≤ 2 * |X| + 1 / 2 ^ 199 := by
    have a := abs_add_le (T * p) X
    have b : |T * p| ≤ (|X| * (1 / 2048) + 1 / 2 ^ 199) * (1 / 4) := pm hTa hpa
    rw [hr]; linarith only [a, b, ha0]
  have e : y - arcsin X = (y - r) + (r - Mathri.Real.arcsinP7 X) - (arcsin X - Mathri.Real.arcsinP7 X) := by
    ring
  have z1 := abs_sub ((y - r) + (r - Mathri.Real.arcsinP7 X)) (arcsin X - Mathri.Real.arcsinP7 X)
  have z2 := abs_add_le (y - r) (r - Mathri.Real.arcsinP7 X)
  rw [e]; linarith only [z1, z2, ey, hra, k3, hP, h9, ha0]

private theorem wL_spec : (Fin64 (d64 wL3) ∧ |val (d64 wL3) - 1 / 6| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (d64 wL5) ∧ |val (d64 wL5) - 3 / 40| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (d64 wL7) ∧ |val (d64 wL7) - 15 / 336| ≤ 1 / 2 ^ 55) := by
  have a := of_decodes (w := wL3) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  have b := of_decodes (w := wL5) (q := 5404319552844595 / 2 ^ 56) (by decide +kernel)
  have c := of_decodes (w := wL7) (q := 6433713753386423 / 2 ^ 57) (by decide +kernel)
  refine ⟨⟨a.1, ?_⟩, ⟨b.1, ?_⟩, ⟨c.1, ?_⟩⟩
  · rw [a.2, abs_le]; push_cast; constructor <;> norm_num
  · rw [b.2, abs_le]; push_cast; constructor <;> norm_num
  · rw [c.2, abs_le]; push_cast; constructor <;> norm_num

/-- **`lowK`**, for `|x| ≤ 2^-6`. -/
theorem low_spec {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1 / 64) :
    Fin64 (lowK x) ∧ |val (lowK x) - arcsin (val x)| ≤ |val x| / 2 ^ 51 + 1 / 2 ^ 190 := by
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, ⟨f7, h7⟩⟩ := wL_spec
  have c1 : ∀ {c d : ℝ}, |c - d| ≤ 1 / 2 ^ 55 → |d| ≤ 1 / 2 → |c| ≤ 1 := fun h h' => by
    have := abs_le_of_sub h; linarith only [this, h']
  have b3 := c1 h3 (by norm_num [abs_of_pos]); have b5 := c1 h5 (by norm_num [abs_of_pos])
  have b7 := c1 h7 (by norm_num [abs_of_pos])
  obtain ⟨fS, eS, bS⟩ := rn_mul fx fx hx hx (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rn_mul fx fS hx bS (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rn_fma fS f7 f5 bS b7 b5 (by norm_num)
  obtain ⟨fp, ep, bp⟩ := rn_fma fS fq f3 bS bq b3 (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_fma fT fp fx bT bp hx (by norm_num)
  exact ⟨fy, low_real hx h3 h5 h7 (weaken_η eS) (weaken_η eq) (weaken_η ep) (weaken_η eT)
    (weaken_η ey) rfl⟩

/-! ## The enclosures -/

/-- `|x|` of a word below `2^-6`. -/
private theorem low_abs {x : Binary32} (h : (wordOf x &&& 0x7fffffff#32).toNat < 0x3c800000) :
    F32.Fin32 x ∧ |F32.val x| ≤ 1 / 64 := by
  rw [F32.ax_toNat] at h
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  refine ⟨hx, ?_⟩
  obtain ⟨f, v⟩ := F32.of_decodes (w := 0x3c800000) (q := 1 / 64) (by decide +kernel)
  have fa := F32.abs_fin hx
  by_contra hc
  rw [not_le, ← F32.val_abs hx] at hc
  have hc' : F32.val (ExecFloat.Binary.ofNatBits 0x3c800000 : Binary32) < F32.val (ExecFloat.Binary.abs x) := by
    rw [v]; push_cast; exact hc
  have := F32.word_lt_of_val f fa (by rw [F32.bits_lt32 _ (by norm_num)]; norm_num)
    (by rw [F32.toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num)) hc'
  rw [F32.bits_lt32 _ (by norm_num), F32.toNatBits_abs32] at this
  omega

/-- **`asinf_in` off the fast path**, given a slow path that encloses. -/
theorem asinLow_spec {slow : Binary32 → Binary32 × Binary32} (hS : AsinSpec32In slow) :
    AsinSpec32In (asinLowF slow) := by
  obtain ⟨s1, s2, s3⟩ := hS
  have big : ∀ x : Binary32, ¬ (wordOf x &&& 0x7fffffff#32).toNat < 0x3c800000 → asinLowF slow x = slow x :=
    fun x hx => by
      unfold asinLowF
      rw [ite_eq_right (by bv_omega), ite_eq_right (by bv_omega)]
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asinLowF
    split_ifs with h h2
    · obtain ⟨-, hs⟩ := low_abs (x := x) (by bv_omega)
      have hl : 1 / 4096 ≤ |F32.val x| := by
        by_contra hc
        have := (F32.tiny_test hx).2 (not_le.1 hc)
        change (wordOf x &&& 0x7fffffff#32).toNat < _ at this
        bv_omega
      obtain ⟨fe, ve⟩ := ext_spec hx
      obtain ⟨fy, ey⟩ := low_spec fe (by rwa [ve])
      rw [ve] at ey
      have hA : |F32.val x| ≤ |arcsin (F32.val x)| := by
        rw [abs_arcsin]
        have := Real.sin_le (Real.arcsin_nonneg.2 (abs_nonneg (F32.val x)))
        rwa [Real.sin_arcsin (by linarith only [hl]) (by linarith only [hs])] at this
      refine nbrSel32_enclX (ends_encl fy ?_ ?_ ?_) (s1 x hx h1)
      · linarith only [hA, hl]
      · rw [abs_le]
        constructor <;> linarith only [Real.arcsin_le_pi_div_two (F32.val x),
          Real.neg_pi_div_two_le_arcsin (F32.val x), Real.pi_le_four]
      · linarith only [ey, hA, hl]
    · exact F32.tinyAbove_enclX Real.arcsin_neg (fun t h0 h1 => ⟨(Mathri.Real.arcsin_tiny h0 h1).1,
        (Mathri.Real.arcsin_tiny h0 h1).2.le⟩) hx ((F32.tiny_test hx).1 h2)
    · exact s1 x hx h1
  · rw [big x fun h => hx ⟨(low_abs h).1, (low_abs h).2.trans (by norm_num)⟩]; exact s2 x hx
  · have hz : (wordOf x &&& 0x7fffffff#32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [F32.ax_toNat]
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold asinLowF tinyAboveF
    rw [hz]
    have hw : ExecFloat.Binary.toNatBits x < 4294967296 := F32.bits32_lt x
    simp [endsW, Nat.mod_eq_of_lt hw]

private theorem pi2_spec : Fin64 (d64 wLPi2) ∧ |val (d64 wLPi2) - π / 2| ≤ 1 / 2 ^ 53 ∧
    |val (d64 wLPi2)| ≤ 2 := by
  have a := of_decodes (w := wLPi2) (q := 884279719003555 / 2 ^ 49) (by decide +kernel)
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  refine ⟨a.1, ?_, ?_⟩ <;> rw [a.2, abs_le] <;> push_cast
  · norm_num at h1 h2 ⊢; constructor <;> linarith only [h1, h2]
  · constructor <;> norm_num

/-- **`acosf_in` off the fast path**, given a slow path that encloses. -/
theorem acosLow_spec {slow : Binary32 → Binary32 × Binary32} (hS : AcosSpec32In slow) :
    AcosSpec32In (acosLowF slow) := by
  obtain ⟨s1, s2⟩ := hS
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · unfold acosLowF
    split_ifs with h
    · obtain ⟨-, hs⟩ := low_abs (x := x) h
      obtain ⟨fe, ve⟩ := ext_spec hx
      obtain ⟨fy, ey⟩ := low_spec fe (by rwa [ve])
      rw [ve] at ey
      obtain ⟨fp, ep, bp⟩ := pi2_spec
      have hsn : |arcsin (F32.val x)| ≤ 1 / 32 := by
        have := Mathri.Real.arcsin_taylor7 hs
        have k := abs_le_of_sub this
        have a := abs_nonneg (F32.val x)
        have m : |Mathri.Real.arcsinP7 (F32.val x)| ≤ 3 / 2 * |F32.val x| := by
          have e : Mathri.Real.arcsinP7 (F32.val x) = F32.val x * (1 + F32.val x ^ 2 / 6 +
            3 * F32.val x ^ 4 / 40 + 5 * F32.val x ^ 6 / 112) := by
            unfold Mathri.Real.arcsinP7; ring
          have p2 : F32.val x ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ a (by linarith only [hs])
          have p4 : F32.val x ^ 4 ≤ 1 := by
            rw [← (by decide : Even 4).pow_abs]; exact pow_le_one₀ a (by linarith only [hs])
          have p6 : F32.val x ^ 6 ≤ 1 := by
            rw [← (by decide : Even 6).pow_abs]; exact pow_le_one₀ a (by linarith only [hs])
          rw [e, abs_mul, mul_comm (3 / 2 : ℝ)]
          refine mul_le_mul_of_nonneg_left ?_ a
          rw [abs_of_nonneg (by positivity)]
          linarith only [p2, p4, p6]
        have p9 : |F32.val x| ^ 9 ≤ 1 / 64 := by
          refine (pow_le_pow_left₀ a hs 9).trans (by norm_num)
        linarith only [k, m, p9, hs]
      have by' : |val (lowK (extF x))| ≤ 1 := by
        have := abs_le_of_sub ey; linarith only [this, hsn, hs]
      obtain ⟨fr, er, -⟩ := rn_sub fp fy bp by' (by norm_num)
      replace er := weaken_η er
      have hp1 := Real.pi_gt_d2
      have hp2 := Real.pi_lt_d2
      obtain ⟨n1, n2⟩ := abs_le.1 hsn
      have hA : arccos (F32.val x) = π / 2 - arcsin (F32.val x) := Real.arccos_eq_pi_div_two_sub_arcsin _
      have hA0 : 3 / 2 ≤ arccos (F32.val x) := by rw [hA]; linarith only [hp1, n2]
      have hA1 : arccos (F32.val x) ≤ 2 := by rw [hA]; linarith only [hp2, n1]
      refine nbrSel32_enclX (ends_encl fr ?_ ?_ ?_) (s1 x hx h1) <;>
        rw [abs_of_nonneg (by linarith only [hA0] : 0 ≤ arccos (F32.val x))]
      · exact le_trans (by norm_num) hA0
      · linarith only [hA1]
      · have k := abs_sub (val (d64 wLPi2)) (val (lowK (extF x)))
        have e : val (d64 wLPi2 - lowK (extF x)) - arccos (F32.val x) =
            (val (d64 wLPi2 - lowK (extF x)) - (val (d64 wLPi2) - val (lowK (extF x)))) +
              (val (d64 wLPi2) - π / 2) - (val (lowK (extF x)) - arcsin (F32.val x)) := by
          rw [hA]; ring
        have k1 := abs_sub ((val (d64 wLPi2 - lowK (extF x)) -
          (val (d64 wLPi2) - val (lowK (extF x)))) + (val (d64 wLPi2) - π / 2))
          (val (lowK (extF x)) - arcsin (F32.val x))
        have k2 := abs_add_le (val (d64 wLPi2 - lowK (extF x)) -
          (val (d64 wLPi2) - val (lowK (extF x)))) (val (d64 wLPi2) - π / 2)
        rw [e]; linarith only [k, k1, k2, er, ep, ey, bp, by', hs, hA0]
    · exact s1 x hx h1
  · have : acosLowF slow x = slow x := ite_eq_right fun h =>
      hx ⟨(low_abs h).1, (low_abs h).2.trans (by norm_num)⟩
    rw [this]; exact s2 x hx

end Mathri.Atan.ArcRow
