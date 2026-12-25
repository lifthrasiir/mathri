/-
`x·y + z` in binary64 in any rounding mode, by an FMA or by a product and a sum (`Mathri.F64.maIR`):
the model `maM`, and its error from bounds on the arguments (`maME`), twice that of round-to-nearest.
-/
module

public import Mathri.F64.MulAdd
public import Mathri.F64.Mode
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `x·y + z` in the mode `m`, with FMA or without. -/
def maM (m : Mode) (fma : Bool) (x y z : Binary64) : Binary64 :=
  if fma then ExecFloat.Binary.fma x y z m
  else ExecFloat.Binary.add (ExecFloat.Binary.mul x y m) z m

theorem maIR_evalM {Γ : List Ty} (m : Mode) (b : Bool) (x y z : Exp Γ .f64) (rd : ℕ → Binary32)
    (ρ : Env Γ) : (maIR b x y z).evalM m rd ρ =
      maM m b (x.evalM m rd ρ) (y.evalM m rd ρ) (z.evalM m rd ρ) := by
  cases b <;> rfl

/-- **`maM` from bounds on its arguments**: near `A·B + C`. -/
theorem maME (m : Mode) (fma : Bool) {a b c : Binary64} {A B C MA MB MC ea eb ec : ℝ} (fa : Fin64 a)
    (fb : Fin64 b) (fc : Fin64 c) (ha : |val a - A| ≤ ea) (hb : |val b - B| ≤ eb)
    (hc : |val c - C| ≤ ec) (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hC : |C| ≤ MC)
    (hs : (MA + ea) * (MB + eb) + (MC + ec) ≤ 2 ^ 60) :
    Fin64 (maM m fma a b c) ∧ |val (maM m fma a b c) - (A * B + C)| ≤
      MA * eb + MB * ea + ea * eb + ec + 1 / 2 ^ 52 * (3 * ((MA + ea) * (MB + eb)) + (MC + ec)) +
        1 / 2 ^ 998 := by
  have ha' : |val a| ≤ MA + ea := (abs_le_of_sub ha).trans (by linarith only [hA])
  have hb' : |val b| ≤ MB + eb := (abs_le_of_sub hb).trans (by linarith only [hB])
  have hc' : |val c| ≤ MC + ec := (abs_le_of_sub hc).trans (by linarith only [hC])
  have hq := pm ha' hb'
  have hd : |val a * val b + val c - (A * B + C)| ≤ MA * eb + MB * ea + ea * eb + ec := by
    rw [show val a * val b + val c - (A * B + C) = A * (val b - B) + B * (val a - A) +
      (val a - A) * (val b - B) + (val c - C) by ring]
    refine (abs_add4 _ _ _ _).trans ?_
    exact add_le_add (add_le_add (add_le_add (pm hA hb) (pm hB ha)) (pm ha hb)) hc
  have h0 : 4 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have n0 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  have a0 := (abs_nonneg _).trans ha'
  have b0 := (abs_nonneg _).trans hb'
  generalize MA + ea = X at *
  generalize MB + eb = Y at *
  have q0 := (abs_nonneg _).trans hq
  have c0 := (abs_nonneg _).trans hc'
  generalize MC + ec = K at *
  generalize MA * eb + MB * ea + ea * eb + ec = D at *
  have hz : |val a * val b + val c| ≤ X * Y + K := (abs_add_le _ _).trans (add_le_add hq hc')
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have eta : (1 : ℝ) / 2 ^ 998 = 4 * (1 / 2 ^ 1000) := by norm_num
  have t := fun r : ℝ => abs_sub_le r (val a * val b + val c) (A * B + C)
  rw [eta]
  cases fma with
  | true =>
    obtain ⟨f, e, -⟩ := rm_fma m fa fb fc ha' hb' hc' (hs.trans (by norm_num))
    refine ⟨f, ?_⟩
    rw [u0] at e
    have := t (val (ExecFloat.Binary.fma a b c m))
    change |val (ExecFloat.Binary.fma a b c m) - _| ≤ _
    generalize X * Y = Q at *
    generalize η = n at *
    generalize (1 : ℝ) / 2 ^ 1000 = n' at *
    linarith only [this, e, hz, hd, h0, q0, n0]
  | false =>
    obtain ⟨f1, e1, -⟩ := rm_mul m fa fb ha' hb' (by
      have : (2 : ℝ) ^ 60 ≤ 2 ^ 64 := by norm_num
      linarith only [hs, c0, this])
    rw [u0] at e1
    have k1 := abs_le_of_sub e1
    have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    obtain ⟨f, e, -⟩ := rm_add m f1 fc (A := 2 * (X * Y) + 1) (by
      generalize η = n at *
      generalize (1 : ℝ) / 2 ^ 1000 = n' at *
      linarith only [k1, hq, q0, h0, small]) hc' (by
      have : 2 * (2 : ℝ) ^ 60 + 1 ≤ 2 ^ 64 := by norm_num
      linarith only [hs, c0, this])
    refine ⟨f, ?_⟩
    rw [u0] at e
    have k2 := (abs_add_le (val (ExecFloat.Binary.mul a b m)) (val c)).trans (add_le_add k1 hc')
    have t1 := t (val (ExecFloat.Binary.add (ExecFloat.Binary.mul a b m) c m))
    have t2 := abs_sub_le (val (ExecFloat.Binary.add (ExecFloat.Binary.mul a b m) c m))
      (val (ExecFloat.Binary.mul a b m) + val c) (val a * val b + val c)
    rw [show val (ExecFloat.Binary.mul a b m) + val c - (val a * val b + val c) =
      val (ExecFloat.Binary.mul a b m) - val a * val b by ring] at t2
    change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul a b m) c m) - _| ≤ _
    generalize X * Y = Q at *
    generalize η = n at *
    generalize (1 : ℝ) / 2 ^ 1000 = n' at *
    linarith only [t1, t2, e, e1, k2, hq, hd, h0, q0, n0]

end Mathri.F64
