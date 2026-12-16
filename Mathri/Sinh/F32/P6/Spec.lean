/-
`mathri_tanhf_p6` within 64 ulp: `±a·P(a²)/Q(a²)` on `a = min(|x|, 7)` (`Mathri.Sinh.ratF`,
`Mathri.Sinh.tcFullF`), `P`, `Q` of degree 3, and the slow program on infinities and NaN.

The kernel is within `11·2^-24·R + 2^-148` of its model `R` (`t6_round`), `R` within
`21·2^-24·tanh` of `tanh` on `[0, 7]` (`Mathri.Sinh.F32.P6.TCells.approx`), and the clamp costs
less than `33·2^-24·tanh 7` (`t6_tail`): `K = 33·2^-24`, `33 + 2 ≤ 2^6` (`Mathri.Sinh.to_ulpK`).
-/
module

public import Mathri.Sinh.F32.P6.Round
public import Mathri.Sinh.F32.P6.RatIR
import Mathri.Sinh.F32.P6.TCells

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Kernel FloatLib.Floats Mathri.Sinh.Cell

def t6one : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000
def t6Ps : List Binary32 := t6P.map ExecFloat.Binary.ofNatBits
def t6Qs : List Binary32 := t6Q.map ExecFloat.Binary.ofNatBits
def t6xc : Binary32 := ExecFloat.Binary.ofNatBits wT6Xc

/-- The kernel. -/
def t6Ker (a : Binary32) : Binary32 := ratF t6one t6Ps t6Qs a

theorem t6_zero : Mathri.Atan.ZeroOK (tcFastF t6Ker t6xc) = true := by
  float_decide [Mathri.Atan.ZeroOK, tcFastF, t6Ker, ratF, hornerF, t6one, t6Ps, t6Qs, t6P, t6Q,
    t6xc, wT6Xc]

private theorem one_dec : Fin32 t6one ∧ val t6one = 1 := by
  have h := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  push_cast at h; exact h

private theorem t6P_val : t6Ps.map val = [t6p1, t6p2, t6p3] := t6P_dec.2
private theorem t6Q_val : t6Qs.map val = [t6q1, t6q2, t6q3] := t6Q_dec.2

/-- The model, from the coefficient lists of the cells. -/
private theorem model (A : ℝ) :
    A * ratP (t6Ps.map val) (A ^ 2) / ratQ (t6Qs.map val) (A ^ 2) =
      hb F32.P6.TCell.ap A / hb F32.P6.TCell.aq A := by
  have hp : t6Ps.map val = F32.P6.TCell.ps.map (fun q : ℚ => (q : ℝ)) := by
    rw [t6P_val]; simp only [F32.P6.TCell.ps, List.map_cons, List.map_nil]; norm_num
  have hq : t6Qs.map val = F32.P6.TCell.qs.map (fun q : ℚ => (q : ℝ)) := by
    rw [t6Q_val]; simp only [F32.P6.TCell.qs, List.map_cons, List.map_nil]; norm_num
  have e1 := hornerR_hb (A ^ 2) 1 F32.P6.TCell.ps
  have e2 := hornerR_hb (A ^ 2) 1 F32.P6.TCell.qs
  push_cast at e1 e2
  simp only [ratP, ratQ, hp, hq, e1, e2, F32.P6.TCell.ap, F32.P6.TCell.aq, hb_cons, hb_peven]
  push_cast; ring

/-- **`mathri_tanhf_p6`'s promise**, for a slow program with no error bound of its own. -/
theorem t6_tanh {slow : Binary32 → Binary32} (hs : TanhSpec32 slow 0) :
    TanhSpec32 (tcFullF t6Ker t6xc slow) 6 := by
  obtain ⟨hxc, hxv⟩ := t6Xc_dec
  obtain ⟨h1, hv1⟩ := one_dec
  have hps : ∀ d ∈ t6Ps, Fin32 d := t6P_dec.1
  have hqs : ∀ d ∈ t6Qs, Fin32 d := t6Q_dec.1
  have hk := ratKer (Xc := 7) (Kr := 11 / 2 ^ 24) h1 hv1 hps hqs (by norm_num)
    (fun S hS => by rw [t6P_val, t6Q_val]; exact t6_safe S (by norm_num at hS ⊢; exact hS))
    (fun S hS => by rw [t6P_val, t6Q_val]; exact t6_round S (by norm_num at hS ⊢; exact hS))
  obtain ⟨hk1, hk2⟩ := kerTanh (ker := t6Ker)
    (R := fun A => A * ratP (t6Ps.map val) (A ^ 2) / ratQ (t6Qs.map val) (A ^ 2))
    (Xc := 7) (Kr := 11 / 2 ^ 24) (Ka := 21 / 2 ^ 24) (K := 33 / 2 ^ 24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
    (fun A hA => by
      have h := (F32.P6.TCells.approx hA.1 (by linarith only [hA.2])).2
      rw [← model, thX_eq] at h
      have e : ((F32.P6.TCell.Ka : ℚ) : ℝ) = 21 / 2 ^ 24 := by
        simp only [F32.P6.TCell.Ka]; norm_num
      rw [e] at h; exact h)
    (by
      have h := t6_tail
      rw [thX_eq] at h
      simp only [t6P_val, t6Q_val]; exact h)
    hxc hxv (by norm_num)
  exact tcFull_tanh hs hxc (by norm_num) (by norm_num) hk1 hk2 t6_zero

end Mathri.Sinh
