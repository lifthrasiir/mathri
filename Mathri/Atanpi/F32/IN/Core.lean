/-
The binary32 `atanpif_in` with a fast path: the core of the binary64 `atanpi_p0`
(`Mathri.Atanpi.ap64Q`: one division, a table and a polynomial of degree 2 in `z²`) on `2^-27 ≤ |x| < 255`,
and the neighbour test (`Mathri.Atanpi.rowIn32`). The rows of the scalar `atanpif_cr` would take less in
scalar code, but an interval version has one program for scalar and SPMD code, where each lane would
read eight coefficients.
-/
module

public import Mathri.Atanpi.F32.IN.Row
public import Mathri.Atanpi.F64.P0.ZFn
import Mathri.Atan.F32.CR.Row.Spec
import Mathri.Atan.F32.Err
import Mathri.Atan.F64.FnEval
import Mathri.Atan.F64.SpecWord
import Mathri.Atanpi.F64.P0.ZKerF
import Mathri.Atanpi.F32.CR.Spec
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf)

/-- The core on `|x|`, with the sign of `x`. -/
def coreK (Th Tl : List (BitVec 64)) (_ : BitVec 32) (w : BitVec 64) : Binary64 :=
  Atan.Row.withSign w (ap64Q Th Tl (Atan.Row.magn w))

/-- Its program, on `[w, aw, x]`. -/
def coreKIR (Th Tl : List (BitVec 64)) : Exp [.u64, .u32, .f32] .f64 :=
  .let_ (.let_ (.ofBits64 (.and (v# 0) (.word 0x7fffffffffffffff#64))) (ap64QIR Th Tl))
    (.ofBits64 (.or (.bits64 (v# 0)) (.and (v# 1) (.word 0x8000000000000000#64))))

theorem coreKIR_eval (Th Tl : List (BitVec 64)) (aw : BitVec 32) (w : BitVec 64) (x : Binary32) :
    (coreKIR Th Tl).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) =
      coreK Th Tl aw w := by
  simp only [coreKIR, Exp.evalP, Env.get]
  rw [ap64QIR_eval]
  rfl

/-- An ulp of a value from `2^-30` up is at most `2^-52` of it. -/
private theorem ulp_rel {A : ℝ} (h : 1 / 2 ^ 30 ≤ A) : ulp A ≤ 1 / 2 ^ 52 * A := by
  have hA : 0 < A := lt_of_lt_of_le (by positivity) h
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow hA (one_lt_two (α := ℝ))
  have h3 : (2 : ℝ) ^ (-30 : ℤ) < 2 ^ (n + 1) := lt_of_le_of_lt (le_trans (by norm_num) h) h2
  have h4 : -30 < n + 1 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 h3
  refine (ulp_le_of_lt (E := n + 1) hA.ne' (by omega) (by rwa [abs_of_pos hA])).trans ?_
  rw [show n + 1 - 53 = -52 + n by ring, zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The core near `atanpi x`. -/
theorem coreK_near {x : Binary32} (hw0 : 0x32000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x437f0000) :
    ∃ y, coreK F64.CR.ZData.Th F64.CR.ZData.Tl (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)) = y ∧
      Fin64 y ∧ 1 / 2 ^ 30 ≤ |atanpiR (F32.val x)| ∧ |atanpiR (F32.val x)| ≤ 4 ∧
        |val y - atanpiR (F32.val x)| ≤ 1 / 2 ^ 48 * |atanpiR (F32.val x)| := by
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨hv, hm, -⟩ := Atan.Row.word_ext hx rfl (by omega)
  obtain ⟨fe, ve⟩ := ext_spec hx
  have hm0 : 0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits (extF x) % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits (extF x) % 2 ^ 63 < 0x406fe00000000000 := by
    rw [hm]; unfold Atan.Row.mag64; omega
  obtain ⟨fa, ta, va, vb⟩ := sp64_abs fe (by omega)
  obtain ⟨fy, hy⟩ := ap64Q_ok _ _ fa ta hm0.1 hm0.2 va
  rw [va, ← vb, ve, zpow_zero, one_mul] at hy
  have ha : 1 / 2 ^ 27 ≤ |F32.val x| := by
    rw [hv, Atan.Row.abs32]
    have h1 : (2 : ℝ) ^ (-50 : ℤ) ≤ 2 ^ (((ExecFloat.Binary.toNatBits x % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) - 150) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    exact (show (1 : ℝ) / 2 ^ 27 = 2 ^ 23 * 2 ^ (-50 : ℤ) by norm_num).trans_le
      (mul_le_mul h2 h1 (by positivity) (by positivity))
  have hb : 1 / 2 ^ 30 ≤ atanpiR |F32.val x| ∧ atanpiR |F32.val x| ≤ 4 := by
    generalize |F32.val x| = a at ha
    have g1 := (Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 2 ^ 27) (by norm_num)).trans
      (arctan_mono ha)
    have g2 : (1 / 2 ^ 28 : ℝ) ≤ arctan a := le_trans (by norm_num) g1
    have g3 := arctan_lt_pi_div_two a
    have p0 := Real.pi_pos
    have p4 := Real.pi_le_four
    unfold atanpiR
    rw [le_div_iff₀ p0, div_le_iff₀ p0]
    exact ⟨by linarith only [g2, p4], by linarith only [g3, p0]⟩
  have hu := ulp_rel hb.1
  obtain ⟨fz, ez, hz⟩ := withSign_near (g := atanpiR) atanpiR_neg (ε := 1 / 2 ^ 48) (by norm_num) hx (by omega)
    hb.1 fy (hy.trans (hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by norm_num) hb.1))))
  exact ⟨_, rfl, fz, by rw [ez]; exact hb.1, by rw [ez]; exact hb.2, hz⟩

/-- **`atanpif_in` with the fast path**, given a slow path that holds in every mode. -/
theorem coreIn_spec {slow : Fn1I} (hS : ∀ m, AtanpiSpec32In (slow.runM m))
    (cold name : String) (m : Mode) : AtanpiSpec32In
      ((rowIn32 0x32000000#32 0x117f0000#32 (coreKIR F64.CR.ZData.Th F64.CR.ZData.Tl) slow cold name).runM m) := by
  refine rowIn32_spec _ cold name ?_ hS m
  obtain ⟨s1, s2, s3, s4, s5⟩ := slow.runM_nearest ▸ hS .nearest
  rw [show (⟨name, rowIn32RN 0x32000000#32 0x117f0000#32 (coreKIR F64.CR.ZData.Th F64.CR.ZData.Tl) slow cold⟩ : Fn1I).run = _ from
    funext (rowIn32RN_run slow cold name (fun aw w x _ => coreKIR_eval _ _ aw w x))]
  have out : ∀ {x : Binary32}, ¬ (0x32000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x437f0000) →
      rowInF32 0x32000000#32 0x117f0000#32 (coreK F64.CR.ZData.Th F64.CR.ZData.Tl) slow.run x = slow.run x :=
    fun h => rowInF32_slow (by decide) _ _ h
  refine ⟨fun x hx => rowInF32_encl (by decide) (fun w0 w1 => coreK_near w0 w1) (s1 x hx),
    ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [out (by decide)]; exact s2
  · rw [out (by decide)]; exact s3
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [out (by omega)]; exact s4 x hx
  · rw [out (by have := F32.word_zero hx h0; omega)]; exact s5 x hx h0

end Mathri.Atanpi
