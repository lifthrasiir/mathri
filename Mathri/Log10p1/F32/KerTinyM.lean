/-
The binary32 `log10p1` kernel below `2^-13`, its seven roundings in any mode (`l1Tiny_spec`):
within `4·2^-52·|F|` of `|F| = |log10(1 + x)|` (`tiny_real` for the polynomial).
-/
module

public import Mathri.Log10p1.F32.KerTiny
public import Mathri.Asinh.F32.CR.CellPoly.Spec
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F64.Ops
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- A nonzero finite binary32 is at least `2^-149` in magnitude. -/
theorem abs_ge_149 {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨n, e, hv, -, he⟩ := F32.onGrid_val hx
  have hn : n ≠ 0 := by rintro rfl; rw [hv] at h0; simp at h0
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  rw [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  have h2 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
  rw [h2]
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ |(n : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right hn1 (by positivity)

theorem w13 : F32.wordAbs32 0x39000000 = 1 / 2 ^ 13 := by unfold F32.wordAbs32; norm_num

set_option maxHeartbeats 800000 in
/-- **The kernel below `2^-13`** in any mode. -/
theorem l1Tiny_spec (m : Mode) (W : CPWords) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) (ht : |F32.val x| < 1 / 2 ^ 13) :
    Fin64 (l1Ker m W (F32.wordOf x)) ∧
      abs (val (l1Ker m W (F32.wordOf x)) - |l10p1 (F32.val x)|) ≤ 4 / 2 ^ 52 * |l10p1 (F32.val x)| := by
  obtain ⟨af, av, -⟩ := cp_absW hx
  have hc := cp_cmpW hx (c := 0x39000000) (by norm_num)
  rw [w13, ← F32.ax_toNat] at hc
  have hs : (F32.wordOf x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wTiny).toNat := by
    have e : (BitVec.ofNat 32 wTiny).toNat = 0x39000000 := rfl
    rw [e]; by_contra hn; have := hc.2 (not_lt.1 hn); linarith only [this, ht]
  unfold l1Ker l1KerM
  rw [ite_eq_left hs]
  have ex : (ExecFloat.Binary.ofNatBits (F32.wordOf x).toNat : Binary32) = x := by
    rw [F32.wordOf_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [ex]
  obtain ⟨fa, va⟩ := extM_spec m af
  obtain ⟨ft, vt⟩ := extM_spec m hx
  rw [av] at va
  generalize extM m (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat) = ad at fa va
  generalize extM m x = xd at ft vt
  set t := F32.val x with htd
  set A := |t| with hA
  have hA0 : 0 < A := abs_pos.2 h0
  have hA1 := abs_ge_149 hx h0
  rw [← htd, ← hA] at hA1
  obtain ⟨f1, v1⟩ := c1_spec
  obtain ⟨f2, v2⟩ := c2_spec
  obtain ⟨f3, v3⟩ := c3_spec
  obtain ⟨f4, v4⟩ := c4_spec
  have hc1 : (c1Q : ℝ) = 3911776933737095 / 9007199254740992 := by unfold c1Q; push_cast; ring
  have hc2 : (c2Q : ℝ) = -3911776933737095 / 18014398509481984 := by unfold c2Q; push_cast; ring
  have hc3 : (c3Q : ℝ) = 5215702578316127 / 36028797018963968 := by unfold c3Q; push_cast; ring
  have hc4 : (c4Q : ℝ) = -3911776933737095 / 36028797018963968 := by unfold c4Q; push_cast; ring
  have tA : |val xd| = A := by rw [vt]
  -- p4 = x·C4
  have hS4 : |val xd * val (f64w wC4)| ≤ A / 8 := by
    rw [abs_mul, tA, v4, hc4]; norm_num; nlinarith only [hA0]
  obtain ⟨g4, e4, b4⟩ := mulS m ft f4 hS4 (by linarith only [ht, hA])
  set p4 := ExecFloat.Binary.mul xd (f64w wC4) m
  -- s3 = C3 + p4
  have hS3 : |val (f64w wC3) + val p4| ≤ 1 / 4 := by
    have := abs_add_le (val (f64w wC3)) (val p4)
    rw [v3, hc3] at this ⊢; norm_num at this ⊢
    linarith only [this, b4, ht, hA]
  obtain ⟨g3, e3, b3⟩ := addS m f3 g4 hS3 (by norm_num)
  set s3 := ExecFloat.Binary.add (f64w wC3) p4 m
  -- p3 = x·s3
  have hS3' : |val xd * val s3| ≤ 3 / 10 * A := by
    rw [abs_mul, tA]; nlinarith only [b3, hA0]
  obtain ⟨g3', e3', b3'⟩ := mulS m ft g3 hS3' (by linarith only [ht, hA])
  set p3 := ExecFloat.Binary.mul xd s3 m
  -- s2 = C2 + p3
  have hS2 : |val (f64w wC2) + val p3| ≤ 1 / 4 := by
    have := abs_add_le (val (f64w wC2)) (val p3)
    rw [v2, hc2] at this ⊢; norm_num at this ⊢
    linarith only [this, b3', ht, hA]
  obtain ⟨g2, e2, b2⟩ := addS m f2 g3' hS2 (by norm_num)
  set s2 := ExecFloat.Binary.add (f64w wC2) p3 m
  -- p2 = x·s2
  have hS2' : |val xd * val s2| ≤ 3 / 10 * A := by
    rw [abs_mul, tA]; nlinarith only [b2, hA0]
  obtain ⟨g2', e2', b2'⟩ := mulS m ft g2 hS2' (by linarith only [ht, hA])
  set p2 := ExecFloat.Binary.mul xd s2 m
  -- s1 = C1 + p2
  have hS1 : |val (f64w wC1) + val p2| ≤ 4344 / 10 ^ 4 := by
    have := abs_add_le (val (f64w wC1)) (val p2)
    rw [v1, hc1] at this ⊢; norm_num at this ⊢
    linarith only [this, b2', ht, hA]
  obtain ⟨g1, e1, b1⟩ := addS m f1 g2' hS1 (by norm_num)
  set s1 := ExecFloat.Binary.add (f64w wC1) p2 m
  -- y = a·s1
  have hSy : |val ad * val s1| ≤ 4345 / 10 ^ 4 * A := by
    rw [abs_mul, va, abs_of_pos hA0]
    have : |val s1| ≤ 4345 / 10 ^ 4 := by linarith only [b1]
    nlinarith only [this, hA0]
  obtain ⟨gy, ey, -⟩ := mulS m fa g1 hSy (by linarith only [ht, hA])
  refine ⟨gy, ?_⟩
  -- the chain of errors, each scaled by `|x| ≤ 2^-13`
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ A / 2 ^ 800 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hA1]
  rw [vt] at e4 e3' e2'
  rw [va] at ey
  rw [v3] at e3; rw [v2] at e2; rw [v1] at e1
  rw [v4] at e4
  -- `E3 = |s3 - (c3 + t·c4)|`
  have E3 : |val s3 - (c3Q + t * c4Q)| ≤ 26 / 100 / 2 ^ 52 + 2 / 2 ^ 1000 := by
    have := abs_sub_le (val s3) (c3Q + val p4) (c3Q + t * c4Q)
    have e : |(c3Q : ℝ) + val p4 - (c3Q + t * c4Q)| = |val p4 - t * c4Q| := by congr 1; ring
    rw [e] at this
    have : A / 8 / 2 ^ 52 ≤ 1 / 100 / 2 ^ 52 := by linarith only [ht, hA]
    linarith only [‹|val s3 - (↑c3Q + t * ↑c4Q)| ≤ _›, e3, e4, this]
  have hsc : ∀ {e : ℝ} {z : ℝ}, |z| ≤ e → |t * z| ≤ A * e := fun h => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h hA0.le
  have E3' : |val p3 - t * (c3Q + t * c4Q)| ≤ 3 / 10 * A / 2 ^ 52 + 1 / 2 ^ 1000 +
      A * (26 / 100 / 2 ^ 52 + 2 / 2 ^ 1000) := by
    have := abs_sub_le (val p3) (t * val s3) (t * (c3Q + t * c4Q))
    have e : t * val s3 - t * (c3Q + t * c4Q) = t * (val s3 - (c3Q + t * c4Q)) := by ring
    rw [e] at this
    linarith only [this, e3', hsc E3]
  have E2 : |val s2 - (c2Q + t * (c3Q + t * c4Q))| ≤ 1 / 4 / 2 ^ 52 + 1 / 2 ^ 1000 +
      (3 / 10 * A / 2 ^ 52 + 1 / 2 ^ 1000 + A * (26 / 100 / 2 ^ 52 + 2 / 2 ^ 1000)) := by
    have := abs_sub_le (val s2) (c2Q + val p3) (c2Q + t * (c3Q + t * c4Q))
    have e : |(c2Q : ℝ) + val p3 - (c2Q + t * (c3Q + t * c4Q))| =
        |val p3 - t * (c3Q + t * c4Q)| := by congr 1; ring
    rw [e] at this
    linarith only [this, e2, E3']
  have E2c : |val s2 - (c2Q + t * (c3Q + t * c4Q))| ≤ 26 / 100 / 2 ^ 52 + 3 / 2 ^ 1000 := by
    have : 3 / 10 * A / 2 ^ 52 + A * (26 / 100 / 2 ^ 52 + 2 / 2 ^ 1000) ≤ 1 / 100 / 2 ^ 52 +
        1 / 2 ^ 1000 := by nlinarith only [ht, hA, hA0]
    linarith only [E2, this]
  have E2' : |val p2 - t * (c2Q + t * (c3Q + t * c4Q))| ≤ 3 / 10 * A / 2 ^ 52 + 1 / 2 ^ 1000 +
      A * (26 / 100 / 2 ^ 52 + 3 / 2 ^ 1000) := by
    have := abs_sub_le (val p2) (t * val s2) (t * (c2Q + t * (c3Q + t * c4Q)))
    have e : t * val s2 - t * (c2Q + t * (c3Q + t * c4Q)) =
        t * (val s2 - (c2Q + t * (c3Q + t * c4Q))) := by ring
    rw [e] at this
    linarith only [this, e2', hsc E2c]
  set P := (c1Q : ℝ) + t * (c2Q + t * (c3Q + t * c4Q)) with hP
  have E1 : |val s1 - P| ≤ 4344 / 10 ^ 4 / 2 ^ 52 + 1 / 2 ^ 1000 +
      (3 / 10 * A / 2 ^ 52 + 1 / 2 ^ 1000 + A * (26 / 100 / 2 ^ 52 + 3 / 2 ^ 1000)) := by
    have := abs_sub_le (val s1) (c1Q + val p2) P
    have e : |(c1Q : ℝ) + val p2 - P| = |val p2 - t * (c2Q + t * (c3Q + t * c4Q))| := by
      rw [hP]; congr 1; ring
    rw [e] at this
    linarith only [this, e1, E2']
  have E1c : |val s1 - P| ≤ 4345 / 10 ^ 4 / 2 ^ 52 + 3 / 2 ^ 1000 := by
    have : 3 / 10 * A / 2 ^ 52 + A * (26 / 100 / 2 ^ 52 + 3 / 2 ^ 1000) ≤ 1 / 10 ^ 4 / 2 ^ 52 +
        1 / 2 ^ 1000 := by nlinarith only [ht, hA, hA0]
    linarith only [E1, this]
  have Ey : |val (ExecFloat.Binary.mul ad s1 m) - A * P| ≤
      4345 / 10 ^ 4 * A / 2 ^ 52 + 1 / 2 ^ 1000 + A * (4345 / 10 ^ 4 / 2 ^ 52 + 3 / 2 ^ 1000) := by
    have h1 := abs_sub_le (val (ExecFloat.Binary.mul ad s1 m)) (A * val s1) (A * P)
    have k : |A * val s1 - A * P| ≤ A * (4345 / 10 ^ 4 / 2 ^ 52 + 3 / 2 ^ 1000) := by
      rw [← mul_sub, abs_mul, abs_of_pos hA0]; exact mul_le_mul_of_nonneg_left E1c hA0.le
    linarith only [h1, ey, k]
  obtain ⟨R1, R2⟩ := tiny_real h0 (by rw [← hA]; linarith only [ht])
  have t3 := abs_sub_le (val (ExecFloat.Binary.mul ad s1 m)) (A * P) |l10p1 t|
  have h4 : A * (4345 / 10 ^ 4 / 2 ^ 52 + 3 / 2 ^ 1000) ≤ 4345 / 10 ^ 4 * A / 2 ^ 52 +
      2 * (A / 2 ^ 800) := by nlinarith only [hA0, ht, hA]
  have hfin : 4345 / 10 ^ 4 * A / 2 ^ 52 + A / 2 ^ 800 + (4345 / 10 ^ 4 * A / 2 ^ 52 +
      2 * (A / 2 ^ 800)) + 1 / 2 / 2 ^ 52 * A ≤ 4 / 2 ^ 52 * (4342 / 10 ^ 4 * A) := by
    nlinarith only [hA0]
  have hR2' : 4 / 2 ^ 52 * (4342 / 10 ^ 4 * A) ≤ 4 / 2 ^ 52 * |l10p1 t| :=
    mul_le_mul_of_nonneg_left R2 (by norm_num)
  linarith only [t3, Ey, R1, h4, hη, hfin, hR2']

end Mathri.Log10p1
