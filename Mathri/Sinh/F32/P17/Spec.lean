/-
`mathri_tanhf_p17` within `2^17` ulp: `±(a + a³·H(a²))` on `a = min(|x|, Xc)`, `Xc ≈ 2.6`
(`Mathri.Kernel.oddPolyF`, `Mathri.Sinh.tcFullF`), `H` of degree 3, and the slow program on
infinities and NaN.

The kernel is within `64·2^-24·R + 2^-148` of its model `R` (`t17_round`), `R` within
`100000·2^-24·tanh` of `tanh` on `[0, Xc]` (`Mathri.Sinh.F32.P17.TCells.approx`), and the clamp
costs less than `100100·2^-24·tanh Xc` (`t17_tail`): `K = 100100·2^-24`, `100102 ≤ 2^17`
(`Mathri.Sinh.to_ulpK`).
-/
module

public import Mathri.Sinh.F32.P17.Round
public import Mathri.Sinh.F32.P17.PolyTanh
public import Mathri.Sinh.F32.Clamp
public import Mathri.Sin.F32.OddPolyIR
import Mathri.Sin.OddPolyApprox
import Mathri.Sinh.F32.P17.TCells

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Kernel FloatLib.Floats Mathri.Sinh.Cell

def t17c : Binary32 := ExecFloat.Binary.ofNatBits t17C
def t17cs : List Binary32 := t17Cs.map ExecFloat.Binary.ofNatBits
def t17xc : Binary32 := ExecFloat.Binary.ofNatBits wT17Xc

/-- The kernel. -/
def t17Ker (a : Binary32) : Binary32 := oddPolyF t17c t17cs a

theorem t17_zero : Mathri.Atan.ZeroOK (tcFastF t17Ker t17xc) = true := by
  float_decide [Mathri.Atan.ZeroOK, tcFastF, t17Ker, oddPolyF, hornerF, t17c, t17cs, t17C, t17Cs,
    t17xc, wT17Xc]

private theorem t17c_val : val t17c = t17h0 := t17C_dec.2
private theorem t17cs_val : t17cs.map val = [t17h1, t17h2, t17h3] := t17Cs_dec.2

/-- The model, from the coefficient lists of the cells. -/
private theorem model (A : ℝ) :
    oddPolyR (val t17c) (t17cs.map val) A = hb F32.P17.TCell.ap A / hb F32.P17.TCell.aq A := by
  have hp : t17cs.map val = [((10301709 / 134217728 : ℚ) : ℝ), ((-11288867 / 1073741824 : ℚ) : ℝ),
      ((4836639 / 8589934592 : ℚ) : ℝ)] := by
    rw [t17cs_val]; norm_num
  have hc : val t17c = ((-10189657 / 33554432 : ℚ) : ℝ) := by rw [t17c_val]; norm_num
  have e1 := hornerR_hb (A ^ 2) (-10189657 / 33554432) [10301709 / 134217728,
    -11288867 / 1073741824, 4836639 / 8589934592]
  simp only [List.map_cons, List.map_nil] at e1
  simp only [oddPolyR, hp, hc, e1, F32.P17.TCell.ap, F32.P17.TCell.aq, F32.P17.TCell.ps,
    F32.P17.TCell.qs, hb_cons, hb_peven, hb_nil]
  push_cast; ring

/-- **`mathri_tanhf_p17`'s promise**, for a slow program with no error bound of its own. -/
theorem t17_tanh {slow : Binary32 → Binary32} (hs : TanhSpec32 slow 0) :
    TanhSpec32 (tcFullF t17Ker t17xc slow) 17 := by
  obtain ⟨hxc, hxv⟩ := t17Xc_dec
  have hc : Fin32 t17c := t17C_dec.1
  have hcs : ∀ d ∈ t17cs, Fin32 d := t17Cs_dec.1
  have hk := polyKer (Xc := t17Xc) (Kr := 64 / 2 ^ 24) hc hcs (by norm_num)
    (fun S hS => by
      rw [t17c_val, t17cs_val]
      refine kSafe_of_small (by norm_num [abs_le]) (by simp; norm_num [abs_le]) (by simp) hS.1 ?_
      have := hS.2; norm_num at this ⊢; linarith only [this])
    (fun S hS => by rw [t17c_val, t17cs_val]; exact t17_round S hS)
  obtain ⟨hk1, hk2⟩ := kerTanh (ker := t17Ker) (R := fun A => oddPolyR (val t17c) (t17cs.map val) A)
    (Xc := t17Xc) (Kr := 64 / 2 ^ 24) (Ka := 100000 / 2 ^ 24) (K := 100100 / 2 ^ 24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
    (fun A hA => by
      have h := (F32.P17.TCells.approx hA.1 (by have := hA.2; norm_num at this ⊢; linarith only [this])).2
      rw [← model, thX_eq] at h
      have e : ((F32.P17.TCell.Ka : ℚ) : ℝ) = 100000 / 2 ^ 24 := by
        simp only [F32.P17.TCell.Ka]; norm_num
      rw [e] at h; exact h)
    (by
      have h := t17_tail
      rw [thX_eq] at h
      simp only [t17c_val, t17cs_val]; exact h)
    hxc hxv (by norm_num)
  exact tcFull_tanh hs hxc (by norm_num) (by norm_num) hk1 hk2 t17_zero

end Mathri.Sinh
