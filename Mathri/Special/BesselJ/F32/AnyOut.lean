/-
The last steps of the programs of `Mathri.Special.BesselJ.F32.P0.Any` and what they need of the functions: the binary64 value `v` near
`F` (`Nr`) rounded on its words is within an ulp of `F` (`Nr.out`), with an infinity where `|v|` reaches the largest finite binary32
(`outF`, `Nr.outF`).
-/
module

public import Mathri.Special.BesselJ.F32.Spec
public import Mathri.Special.F32.LogNear
public import Mathri.F32.RndW
import Mathri.Special.F32.RndFar
import Mathri.F64.Exact
import Mathri.F64.Abs
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Grid

@[expose] public section

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 Mathri.Poly Mathri.Special.BesselI Mathri.Special.BesselK FloatLib.Floats

/-! ## The functions -/

theorem jR_at_zero : jR 0 0 = 1 := by
  rw [jR_zero, E, ((ic_small 0).summable _).tsum_eq_zero_add]; simp [ic]

theorem jR_one_zero : jR 1 0 = 0 := by rw [jR_one]; ring

/-- `Y_0² + Y_1²` decreases. -/
private theorem yR_anti : AntitoneOn (fun x => yR 0 x ^ 2 + yR 1 x ^ 2) (Set.Ici (1 / 2)) := by
  have d : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => yR 0 x ^ 2 + yR 1 x ^ 2) (-(2 * yR 1 x ^ 2 / x)) x := fun x hx => by
    have a := ((sol_y.1 x hx).pow 2).add ((sol_y.2 x hx).pow 2)
    refine a.congr_deriv ?_
    field_simp; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x hx => (d x ?_).continuousAt.continuousWithinAt)
    (fun x hx => (d x ?_).differentiableAt.differentiableWithinAt) fun x hx => ?_
  · have : (1 / 2 : ℝ) ≤ x := hx
    linarith only [this]
  · rw [interior_Ici, Set.mem_Ioi] at hx; linarith only [hx]
  · rw [interior_Ici, Set.mem_Ioi] at hx
    have x0 : 0 < x := by linarith only [hx]
    rw [(d x x0).deriv, neg_nonpos]; positivity

private theorem y_up {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    |yR 0 x| ≤ 2 * |Real.log x| + 3 ∧ x * |yR 1 x| ≤ |Real.log x| + 3 ∧ yR 1 x ≤ 0 := by
  have h := near_ok h0 h1
  obtain ⟨s0, s1⟩ := h.s
  obtain ⟨b1, -, b2, -, b3, b4⟩ := ser_bnd s0 s1
  have a1 := abs_le_of_sub (n0_ok s0 s1)
  have a2 := abs_le_of_sub (n1_ok s0 s1)
  have a3 := abs_le_of_sub (nt_ok s0 s1)
  have a4 := abs_le_of_sub (nd_ok s0 s1)
  have l0 := abs_nonneg (Real.log x)
  have hl : |Real.log x - gK| ≤ |Real.log x| + 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by linarith only [h.g0] : 0 < gK)]; linarith only [h.g1]
  have κ1 : |2 / Real.pi| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one Real.pi_pos]; linarith only [Real.pi_gt_three]
  have k : x * yR 1 x = 2 / Real.pi * (x ^ 2 * ((Real.log x - gK) * (E (ic 1) (-(x ^ 2 / 4)) / 2)) - E (ic 0) (-(x ^ 2 / 4)) -
      x ^ 2 * (E (der tc) (-(x ^ 2 / 4)) / 2)) := by
    rw [yR_one h0, jR_zero, jR_one]; field_simp
  have neg : yR 1 x ≤ 0 := by
    refine le_of_mul_le_mul_left ?_ h0
    rw [mul_zero, k]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    obtain ⟨-, c1, -, c2, -, c4⟩ := ser_bnd s0 s1
    have J1 : 9 / 10 ≤ E (ic 0) (-(x ^ 2 / 4)) := by have := (abs_le.1 (n0_ok s0 s1)).1; norm_num at this; linarith only [this, c1]
    have A1 : 0 ≤ E (ic 1) (-(x ^ 2 / 4)) := by have := (abs_le.1 (n1_ok s0 s1)).1; norm_num at this; linarith only [this, c2]
    have D1 : -(6 / 5) ≤ E (der tc) (-(x ^ 2 / 4)) := by
      have := (abs_le.1 (nd_ok s0 s1)).1; norm_num at this; linarith only [this, (abs_le.1 c4).1]
    have h1 : 0 ≤ x ^ 2 * ((gK - Real.log x) * (E (ic 1) (-(x ^ 2 / 4)) / 2)) :=
      mul_nonneg s0 (mul_nonneg (by linarith only [h.l, h.g0]) (by linarith only [A1]))
    have h2 := mul_le_mul_of_nonneg_left D1 s0
    linarith only [h1, h2, J1, s1]
  refine ⟨?_, ?_, neg⟩ <;> clear neg <;> [skip; rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, k]] <;> [rw [yR_zero h0, jR_zero, abs_mul]; rw [abs_mul]]
  all_goals
    set l := Real.log x
    set J := E (ic 0) (-(x ^ 2 / 4))
    set A := E (ic 1) (-(x ^ 2 / 4))
    set T := E tc (-(x ^ 2 / 4))
    set D := E (der tc) (-(x ^ 2 / 4))
    have J1 : |J| ≤ 6 / 5 := by norm_num at a1; linarith only [a1, b1]
    have A1 : |A / 2| ≤ 6 / 10 := by rw [abs_div, abs_two]; norm_num at a2 ⊢; linarith only [a2, b2]
    have T1 : |T| ≤ 1 := by norm_num at a3; linarith only [a3, b3]
    have D1 : |D / 2| ≤ 6 / 10 := by rw [abs_div, abs_two]; norm_num at a4 ⊢; linarith only [a4, b4]
    have s2 : |x ^ 2| ≤ 1 / 4 := by rw [abs_of_nonneg s0]; exact s1
  · refine (mul_le_of_le_one_left (abs_nonneg _) κ1).trans ((abs_sub _ _).trans ?_)
    have := mul_le_mul hl J1 (abs_nonneg _) (by linarith only [l0])
    rw [← abs_mul] at this; linarith only [this, T1, l0]
  · refine (mul_le_of_le_one_left (abs_nonneg _) κ1).trans ((abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_))
    have h1 := mul_le_mul hl A1 (abs_nonneg _) (by linarith only [l0])
    rw [← abs_mul] at h1
    have h2 := mul_le_mul s2 h1 (abs_nonneg _) (by norm_num)
    have h3 := mul_le_mul s2 D1 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h2 h3
    linarith only [h2, h3, J1, l0]

private theorem y_mid {x : ℝ} (h : 1 / 2 ≤ x) : |yR 0 x| ≤ 1000 ∧ |yR 1 x| ≤ 1000 := by
  obtain ⟨a, b, -⟩ := y_up (x := 1 / 2) (by norm_num) le_rfl
  have l2 := Real.log_two_lt_d9
  have l0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg l0, ← one_div] at a b
  have a' : |yR 0 (1 / 2)| ≤ 5 := by norm_num at l2 ⊢; norm_num at a; linarith only [a, l2]
  have b' : |yR 1 (1 / 2)| ≤ 10 := by norm_num at l2 ⊢; norm_num at b; linarith only [b, l2]
  have c := yR_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
  simp only [] at c
  have a2 := pow_le_pow_left₀ (abs_nonneg _) a' 2
  have b2 := pow_le_pow_left₀ (abs_nonneg _) b' 2
  rw [sq_abs] at a2 b2
  constructor <;> refine abs_le_of_sq_le_sq ?_ (by norm_num) <;> norm_num at a2 b2 c ⊢ <;>
    linarith only [a2, b2, c, sq_nonneg (yR 1 x), sq_nonneg (yR 0 x)]

/-- `Y_0` at the binary32 numbers. -/
theorem y0_bnd {x : ℝ} (h0 : 1 / 2 ^ 149 ≤ x) : |yR 0 x| ≤ 1000 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h0
  rcases le_total x (1 / 2) with h | h
  · obtain ⟨a, -, -⟩ := y_up x0 h
    have l := Real.log_le_log (by positivity) h0
    rw [one_div, Real.log_inv, Real.log_pow] at l
    have l2 := Real.log_two_lt_d9
    have l3 := Real.log_nonpos x0.le (h.trans (by norm_num))
    rw [abs_of_nonpos l3] at a
    push_cast at l; norm_num at l2; linarith only [a, l, l2]
  · exact (y_mid h).1

/-- `Y_1` is not large above. -/
theorem y1_top {x : ℝ} (x0 : 0 < x) : yR 1 x ≤ 1000 := by
  rcases le_total x (1 / 2) with h | h
  · exact (y_up x0 h).2.2.trans (by norm_num)
  · exact (le_abs_self _).trans (y_mid h).2

/-- The logarithm of a program that is `LogAt`, relatively. -/
theorem log_rel {l : Binary64 → Binary64} (hL : Mathri.Special.F32.LogAt l) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 149 ≤ val a)
    (h1 : val a ≤ 1 / 2) : Fin64 (l a) ∧ |val (l a) - Real.log (val a)| ≤ 1 / 2 ^ 32 * |Real.log (val a)| := by
  obtain ⟨f, e⟩ := hL _ fa h0
  refine ⟨f, e.trans ?_⟩
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have p : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have up : Real.log (val a) ≤ -Real.log 2 := by
    rw [← Real.log_inv]; exact Real.log_le_log p (h1.trans (by norm_num))
  have lo : -(149 * Real.log 2) ≤ Real.log (val a) := by
    have := Real.log_le_log (by positivity) h0
    rw [one_div, Real.log_inv, Real.log_pow] at this
    exact_mod_cast this
  have n0 : Real.log (val a) < 0 := by linarith only [up, l2]
  have U := F64.ulp_le_of_lt (v := Real.log (val a)) (E := 7) n0.ne (by norm_num) (by
    rw [abs_of_neg n0, show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num]; linarith only [lo, l2'])
  rw [show (2 : ℝ) ^ ((7 : ℤ) - 53) = 1 / 2 ^ 46 by norm_num] at U
  rw [abs_of_neg n0]
  norm_num at U ⊢
  linarith only [U, up, l2]

/-! ## The rounding -/

/-- As `Mathri.F64.rnd_far`, on the words. -/
theorem rndW_far {v : Binary64} {F : ℝ} (f : Fin64 v) (h : |val v - F| ≤ 3 / 2 / 2 ^ 26 * |F| + 1 / 2 ^ 152)
    (hv : |val v| ≤ 16777215 * 2 ^ (104 : ℤ)) : F32.Fin32 (F32.rndWF v) ∧ |F32.val (F32.rndWF v) - F| ≤ F32.ulp F := by
  have h1 := F32.ulp_ge F
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec F
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp F := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h2
  have h3 : (1 : ℝ) / 2 ^ 152 ≤ 1 / 8 * (1 / 2 ^ 149) := by norm_num
  obtain ⟨g, hw⟩ := F32.rndWF_spec f (by rw [F32.posMax_eq]; exact hv)
  exact ⟨g, F32.faithful_of_le hw (by linarith only [h, h1, h2, h3])⟩

theorem rndW_far_le {v : Binary64} {F : ℝ} (f : Fin64 v) (h : |val v - F| ≤ 3 / 2 / 2 ^ 26 * |F| + 1 / 2 ^ 152) (hF : |F| ≤ 1000) :
    F32.Fin32 (F32.rndWF v) ∧ |F32.val (F32.rndWF v) - F| ≤ F32.ulp F := by
  refine rndW_far f h ?_
  have h1 := abs_le_of_sub h
  have h2 : (2000 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
  have h3 : (1 : ℝ) / 2 ^ 152 ≤ 1 := by norm_num
  norm_num at h1 h2 h3 ⊢; linarith only [h1, h2, h3, hF]

theorem Nr.near {v : Binary64} {F : ℝ} (h : Nr v F) : |val v - F| ≤ 3 / 2 / 2 ^ 26 * |F| + 1 / 2 ^ 152 := by
  have h4 := abs_nonneg F
  obtain ⟨-, h | ⟨-, h⟩⟩ := h
  · norm_num at h ⊢; linarith only [h, h4]
  · exact h

theorem Nr.out {v : Binary64} {F : ℝ} (h : Nr v F) (hF : |F| ≤ 1000) :
    F32.Fin32 (F32.rndWF v) ∧ |F32.val (F32.rndWF v) - F| ≤ F32.ulp F := rndW_far_le h.1 h.near hF

/-- Minus the largest finite binary32, in binary64. -/
def wMin : ℕ := 0xc7efffffe0000000

/-- `v` rounded to nearest on its words, `-∞` from minus the largest finite binary32 down. -/
def outF (v : Binary64) : Binary32 :=
  if (ExecFloat.Binary.ofNatBits wMin : Binary64) < v then F32.rndWF v else ExecFloat.Binary.ofNatBits (0xff800000#32).toNat

/-- `outF`. -/
def outIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .ite (.expect (.lt64 (.f64 wMin) (v# 0)) true) (F32.rndWIR (v# 0))
    (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0xff800000#32)))

theorem outIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    outIR.evalM m pool (.cons v ρ) = outF v := by
  simp only [outIR, outF, Exp.evalM, Env.get, decide_eq_true_eq, F32.rndWIR_evalM]

theorem Nr.outF {v : Binary64} {F : ℝ} (h : Nr v F) (hF : F ≤ 1000) : Pow.Close32 (outF v) F 0 := by
  obtain ⟨fM, vM⟩ := of_decodes (w := wMin) (q := -(16777215 * 2 ^ 104)) (by decide +kernel)
  push_cast at vM
  have h2 := h.near
  obtain ⟨e1, e2⟩ := abs_le.1 h2
  have h3 : (1 : ℝ) / 2 ^ 152 ≤ 1 := by norm_num
  unfold BesselJ.F32.outF
  by_cases c : (ExecFloat.Binary.ofNatBits wMin : Binary64) < v
  · rw [ite_eq_left c]
    have := (lt_iff fM h.1).1 c
    rw [vM] at this
    obtain ⟨f, e⟩ := rndW_far h.1 h2 (by
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num, abs_le]
      refine ⟨by linarith only [this], ?_⟩
      rcases abs_cases F with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [k] at e2 <;> norm_num at e2 h3 ⊢ <;> linarith only [e2, h3, hF, k'])
    exact .inl ⟨f, by rw [zpow_zero, one_mul]; exact e⟩
  · rw [ite_eq_right c]
    have h1 : val v ≤ -(16777215 * 2 ^ 104) := by rw [← vM]; exact not_lt.1 fun h' => c ((lt_iff fM h.1).2 h')
    have F0 : F < 0 := by
      by_contra hc
      rw [abs_of_nonneg (not_lt.1 hc)] at e1
      norm_num at e1 h1 h3; linarith only [e1, h1, h3, not_lt.1 hc]
    rw [abs_of_neg F0] at e1
    refine .inr ⟨?_, ?_⟩
    · rw [Pow.infOf32, ite_eq_left F0]; rfl
    · rw [Pow.max32, zpow_zero, one_mul]
      have u1 := F32.ulp_ge F
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u1
      rw [abs_of_neg F0] at u1 ⊢
      norm_num at h1 u1 h3 e1 ⊢
      linarith only [h1, u1, h3, e1, F0]

/-! ## The sign and the ends -/

/-- The value of `J_n` with the sign of `x`, from that at `|x|`. -/
theorem j_sign {n : ℕ} (hn : n ≤ 1) {x : Binary32} (hx : F32.Fin32 x) {v : Binary64} (h : Nr v (jR n |F32.val x|)) :
    Nr (if n = 0 then v else sgV (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) v) (jR n (F32.val x)) ∧ |jR n (F32.val x)| ≤ 1000 := by
  have hj : jR n (F32.val x) = (if n = 0 then 1 else if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 1 else -1) * jR n |F32.val x| := by
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (s1 hs), ite_eq_left hs]; split_ifs <;> rw [one_mul]
    · rw [abs_of_nonpos (s2 (not_lt.1 hs)), ite_eq_right hs, jR_neg hn]; split_ifs <;> ring
  have a : |(if n = 0 then (1 : ℝ) else if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 1 else -1)| = 1 := by split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · rw [hj]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, ite_eq_left h0, one_mul]; exact h
    · rw [ite_eq_right h0] at a
      rw [ite_eq_right h0, ite_eq_right h0]
      obtain ⟨f, e⟩ := sgV_ok (x := x) h.1
      refine ⟨f, ?_⟩
      rw [e, ← mul_sub, abs_mul, abs_mul, a, one_mul, one_mul]
      exact h.2
  · rw [hj, abs_mul, a, one_mul]
    exact (jR_bnd hn (abs_nonneg _)).trans (by norm_num)

end Mathri.Special.BesselJ.F32
