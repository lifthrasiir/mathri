/-
What the parts of the inverse are given and what they give: the pairs of `P` and `1 - P` (`PQ`), points next to the root (`Nx`), the encoded result (`Enc`), and
the promise asked of `invT` (`InvOk`).
-/
module

public import Mathri.Special.BetaincInv.F64.IrC
public import Mathri.Special.BetaincInv.F64.TinyS
public import Mathri.Special.BetaincInv.Near
public import Mathri.Special.BetaincReg.F64.DW
import Mathri.Special.BetaincInv.F64.TinyG
import Mathri.F64.Word
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv

/-- The pairs are `P` and `1 - P`. -/
structure PQ (P : ℝ) (ph pl qh ql : Binary64) : Prop where
  hd : Hd2 P ph qh
  fl : Fin64 pl
  gl : Fin64 ql
  np : Nm (ph, pl)
  nq : Nm (qh, ql)
  ep : val ph + val pl = P
  eq : val qh + val ql = 1 - P
  p0 : 1 / 2 ^ 1075 ≤ P
  q0 : 1 / 2 ^ 1075 ≤ 1 - P

theorem PQ.symm {P : ℝ} {ph pl qh ql : Binary64} (h : PQ P ph pl qh ql) : PQ (1 - P) qh ql ph pl := by
  refine ⟨⟨h.hd.fw, h.hd.fv, fun c => ?_, fun c => ?_⟩, h.gl, h.fl, h.nq, h.np, h.eq, by rw [sub_sub_cancel]; exact h.ep, h.q0, by rw [sub_sub_cancel]; exact h.p0⟩
  · rcases c.lt_or_eq with c | c
    · exact ⟨(h.hd.hi c).1, by linarith only [(h.hd.hi c).2]⟩
    · obtain ⟨h1, h2⟩ := h.hd.lo c.ge
      have np : |val ql| ≤ |val qh| / 2 ^ 53 := h.nq
      have e := h.eq
      have s : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) h.p0
      rw [c, h1, abs_of_pos s] at np
      rw [c, h1] at e
      -- both heads are `P`, so `P` is about `1/2`; the pair of `1 - P` is `P + ql`
      have pl0 : val pl = 0 := by linarith only [h.ep, h1]
      by_cases k : P = 1 / 2
      · exact ⟨by rw [c, h1, k]; norm_num, by rw [k]; norm_num⟩
      · exfalso
        have f1 := h.hd.fv
        have k1 : P < 1 / 2 := lt_of_le_of_ne h2 k
        have g := onGrid_val f1
        rw [h1] at g
        have nb := (abs_le.1 np).2
        have hP : 1 / 4 < P := by linarith only [e, nb, s]
        obtain ⟨i, hi⟩ := grid_ge (k := -2) g (by rw [abs_of_pos s]; norm_num; exact hP.le)
        norm_num at hi
        have l1 : (i : ℝ) < 2 ^ 54 := by norm_num; linarith only [hi, k1]
        have l2 : i + 1 ≤ 2 ^ 54 := by exact_mod_cast l1
        have l3 : (i : ℝ) + 1 ≤ 2 ^ 54 := by exact_mod_cast l2
        norm_num at l3
        linarith only [hi, l3, e, nb, k1, s]
  · obtain ⟨h1, h2⟩ := h.hd.lo c.le
    exact ⟨by rw [h1]; ring, by linarith only [h2]⟩

/-- `y` is next to `x`, against the distance to either end. -/
def Nx (δ x y : ℝ) : Prop := |y - x| ≤ δ * x ∧ |y - x| ≤ δ * (1 - x)

theorem Nx.symm {δ x y : ℝ} (h : Nx δ x y) : Nx δ (1 - x) (1 - y) := by
  have e : 1 - y - (1 - x) = -(y - x) := by ring
  exact ⟨by rw [e, abs_neg]; exact h.2, by rw [e, abs_neg, sub_sub_cancel]; exact h.1⟩

theorem Enc.mono {K L : ℝ} {r : Binary64} {x : ℝ} (h : Enc K r x) (hK : K ≤ L) : Enc L r x := by
  have := mul_le_mul_of_nonneg_right hK ((by positivity : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ)).trans (ulp64_ge_min x))
  obtain ⟨f, ⟨s, a, b⟩ | ⟨s, a, b⟩⟩ := h
  · exact ⟨f, .inl ⟨s, a, b.trans this⟩⟩
  · exact ⟨f, .inr ⟨s, a, b.trans this⟩⟩

/-- The parameters that `invT` takes. -/
structure IDom (a b : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  mx : 1 / 2 ^ 100 ≤ max a b
  mn : (min (max a b) 1) ^ 2 / 2 ^ 122 ≤ min a b
  hi : max a b ≤ 2 ^ 300
  h8 : min a b < 8 → max a b ≤ 2 ^ 91
  hm : min a b < 2 ^ 120

/-- The encoded result with the room left to its user: the scaling adds half an ulp to a small number, unless it is on the grid of `x`, as from `x` on;
`1 + r` rounds by up to one below `1/2`. -/
def EncI (r : Binary64) (x : ℝ) : Prop :=
  Fin64 r ∧ |val r| ≤ 3 / 4 ∧ (signBit r = false ∧ 0 ≤ val r ∧ |val r - x| ≤ 8 * ulp x ∧ (val r < x → |val r - x| ≤ 15 / 2 * ulp x) ∨
    signBit r = true ∧ val r ≤ 0 ∧ |1 + val r - x| ≤ 15 / 2 * ulp x ∧ (x < 1 / 2 → |1 + val r - x| ≤ 7 * ulp x))

/-- The same after the scaling. -/
def EncF (r : Binary64) (x : ℝ) : Prop :=
  Fin64 r ∧ (signBit r = false ∧ 0 ≤ val r ∧ |val r - x| ≤ 8 * ulp x ∨
    signBit r = true ∧ val r ≤ 0 ∧ |1 + val r - x| ≤ 15 / 2 * ulp x ∧ (x < 1 / 2 → |1 + val r - x| ≤ 7 * ulp x))

theorem ulp_pos64 (x : ℝ) : 0 < ulp x := (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ)).trans_le (ulp64_ge_min x)

theorem EncI.toF {r : Binary64} {x : ℝ} (h : EncI r x) : EncF r x := by
  obtain ⟨f, -, ⟨s, a, b, -⟩ | h⟩ := h
  · exact ⟨f, .inl ⟨s, a, b⟩⟩
  · exact ⟨f, .inr h⟩

theorem Enc.toF {r : Binary64} {x : ℝ} (h : Enc 7 r x) : EncF r x := by
  have := ulp_pos64 x
  obtain ⟨f, ⟨s, a, b⟩ | ⟨s, a, b⟩⟩ := h
  · exact ⟨f, .inl ⟨s, a, by linarith only [b, this]⟩⟩
  · exact ⟨f, .inr ⟨s, a, by linarith only [b, this], fun _ => b⟩⟩

/-- What is asked of `invT`, for every number next to the root. -/
def InvOk (f : Bool) : Prop := ∀ (a b ph pl qh ql : Binary64) (P x y : ℝ), Fin64 a → Fin64 b → IDom (val a) (val b) → Root (val a) (val b) P x →
  PQ P ph pl qh ql → Nx (1 / 2 ^ 60) x y → EncI (invT f a b ph pl qh ql) y

end Mathri.Special.BetaincInv.F64
