/-
`x·y + z` in binary64 in round-to-nearest, by an FMA or by a product and a sum: one program text and
one error bound for a function with FMA and its FMA-free variant (`ma`, `maIR`, `maE`).
-/
module

public import Mathri.IR
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `x·y + z`, with FMA or without. -/
def ma (fma : Bool) (x y z : Binary64) : Binary64 := if fma then ExecFloat.Binary.fma x y z else x * y + z

/-- The program. -/
def maIR {Γ : List Ty} (fma : Bool) (x y z : Exp Γ .f64) : Exp Γ .f64 :=
  match fma with
  | true => .fma64 x y z
  | false => .add64 (.mul64 x y) z

/-- **`ma` from bounds on its arguments**: near `A·B + C`, two roundings of the product counted. -/
theorem maE (fma : Bool) {a b c : Binary64} {A B C MA MB MC ea eb ec : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (ha : |val a - A| ≤ ea) (hb : |val b - B| ≤ eb) (hc : |val c - C| ≤ ec)
    (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hC : |C| ≤ MC) (hs : (MA + ea) * (MB + eb) + (MC + ec) ≤ 4) :
    Fin64 (ma fma a b c) ∧ |val (ma fma a b c) - (A * B + C)| ≤
      MA * eb + MB * ea + ea * eb + ec + 1 / 2 ^ 53 * (3 * ((MA + ea) * (MB + eb)) + (MC + ec)) +
        1 / 2 ^ 999 := by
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
  have q0 := (abs_nonneg _).trans hq
  have c0 := (abs_nonneg _).trans hc'
  generalize (MA + ea) * (MB + eb) = Q at *
  generalize MC + ec = K at *
  generalize MA * eb + MB * ea + ea * eb + ec = D at *
  have big : (5 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) two64_le
  have hz : |val a * val b + val c| ≤ Q + K := (abs_add_le _ _).trans (add_le_add hq hc')
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have eta : (1 : ℝ) / 2 ^ 999 = 2 * (1 / 2 ^ 1000) := by norm_num
  have t := fun r : ℝ => abs_sub_le r (val a * val b + val c) (A * B + C)
  rw [eta]
  cases fma with
  | true =>
    have f : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (by linarith only [hz, hs, big])
    refine ⟨f, ?_⟩
    have e := roundAt_err (val a * val b + val c)
    rw [← fma_val f, u0] at e
    have := t (val (ExecFloat.Binary.fma a b c))
    change |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    generalize η = n at *
    generalize (1 : ℝ) / 2 ^ 1000 = n' at *
    linarith only [this, e, hz, hd, h0, q0, n0]
  | false =>
    have f1 : Fin64 (a * b) := mul_fin fa fb (by linarith only [hq, hs, c0, big])
    have e1 := roundAt_err (val a * val b)
    rw [← mul_val f1, u0] at e1
    have k1 := abs_le_of_sub e1
    have k2 := (abs_add_le (val (a * b)) (val c)).trans (add_le_add k1 hc')
    have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
    have f : Fin64 (a * b + c) := add_fin f1 fc (by
      generalize η = n at *
      generalize (1 : ℝ) / 2 ^ 1000 = n' at *
      linarith only [k2, hq, hs, c0, q0, big, h0, small])
    refine ⟨f, ?_⟩
    have e := roundAt_err (val (a * b) + val c)
    rw [← add_val f, u0] at e
    have t1 := t (val (a * b + c))
    have t2 := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (val a * val b + val c)
    rw [show val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b by ring] at t2
    change |val (a * b + c) - _| ≤ _
    generalize η = n at *
    generalize (1 : ℝ) / 2 ^ 1000 = n' at *
    linarith only [t1, t2, e, e1, k2, hq, hd, h0, q0, n0]

end Mathri.F64
