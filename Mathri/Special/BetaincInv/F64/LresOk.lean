/-
The residual of the logarithmic form (`lres_ok`), from its parts in `LresG` and `LresF`.
-/
module

public import Mathri.Special.BetaincInv.F64.LresF
import Mathri.Special.BetaincInv.F64.LgpR
import Mathri.Special.BetaincReg.F64.DWAny
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

private theorem log_abs {N : ℝ} (h : -(1 / 2) ≤ N) : |Real.log (1 + N)| ≤ 2 * |N| := by
  have p : 0 < 1 + N := by linarith only [h]
  have l1 := Real.log_le_sub_one_of_pos p
  have l2 := Real.log_le_sub_one_of_pos (inv_pos.2 p)
  rw [Real.log_inv] at l2
  have i : (1 + N)⁻¹ - 1 ≤ 2 * |N| := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ p]
    rcases abs_cases N with ⟨e, c⟩ | ⟨e, c⟩ <;> rw [e]
    · have := mul_nonneg c c; linarith only [this, c]
    · have := mul_nonneg (by linarith only [c] : 0 ≤ -N) (by linarith only [h] : 0 ≤ 1 + 2 * N); linarith only [this, c]
  exact abs_le.2 ⟨by linarith only [l2, i], by linarith only [l1, le_abs_self N, abs_nonneg N]⟩

theorem sE_bd (b : ℝ) : 0 < sE b ∧ sE b ≤ 23 / 10 := by unfold sE; split_ifs <;> norm_num

/-- `log2(1 + g)/a`. -/
theorem q_ok (f tb : Bool) {a b x N : ℝ} {a' z T n0 n1 Th Tl : Binary64} {G : Pair} (fa : Fin64 a') (va : val a' = a) (fz : Fin64 z) (vz : val z = 0)
    (a0 : 1 / 2 ^ 330 ≤ a) (a1 : a ≤ 1) (b0 : 0 < b) (x0 : 0 < x) (x1 : x ≤ 1 / 2)
    (hr : x * (a + b) ≤ 1 + 1 / 2 ^ 30) (hT : SerT a b x T) (hT3 : |val T| ≤ 1 / 3) (dN : Dw 0 (n0, n1) N)
    (hN : |N - a * ((1 - b) * x * (1 / (1 + a) + (2 - b) * x * (1 / (4 + 2 * a) + val T)))| ≤ a * (1 / 2 ^ 80) + 1 / 2 ^ 860)
    (eG : G = ((lgpT f n0 n1 tb Th Tl).1, (lgpT f n0 n1 tb Th Tl).2.1)) :
    Da (((1 + 1 / 2 ^ 30) * (|1 - b| * x * sE b / jr a b x) / 2 ^ 53 + 3 / 5 / 2 ^ 58) / Real.log 2) (pDivN f G (a', z)) (Real.logb 2 (jr a b x) / a) ∧
      |Real.logb 2 (jr a b x) / a| ≤ 10 ∧ |1 + N - jr a b x| ≤ 1 / 2 ^ 50 ∧ |N| ≤ 2 ∧ |1 - b| * x * sE b / jr a b x ≤ 5 := by
  have a00 : 0 < a := lt_of_lt_of_le (by positivity) a0
  have jl := jr_low a00 b0 x0 (by linarith only [x1]) a1 x1 (hr.trans (by norm_num))
  have ju := jr_le2 a00 b0 x0 (x1.trans (by norm_num))
  have jn := jr_near a00 b0 x0 x1 hr hT hN
  obtain ⟨j, hj⟩ : ∃ j, j = jr a b x := ⟨_, rfl⟩
  rw [← hj] at jl ju jn ⊢
  have ax := mul_pos a00 x0
  have bx := mul_pos b0 x0
  have L0 := Mathri.Real.log2_pos
  have L2 := Mathri.Real.log2_gt
  have L1 := Real.log_two_lt_d9
  obtain ⟨e0, e1⟩ := sE_bd b
  have B1 : |(1 - b) * x| ≤ 1 + 1 / 2 ^ 30 := abs_le.2 ⟨by linarith only [hr, ax, x0], by linarith only [bx, x1]⟩
  have B2 : |(2 - b) * x| ≤ 1 + 1 / 2 ^ 30 := abs_le.2 ⟨by linarith only [hr, ax, x0], by linarith only [bx, x1]⟩
  have B1' : |1 - b| * x ≤ 1 + 1 / 2 ^ 30 := by rwa [abs_mul, abs_of_pos x0] at B1
  obtain ⟨u, hu⟩ : ∃ u, u = |1 - b| * x * sE b := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u1 : u ≤ 24 / 10 := by rw [hu]; exact (mul_le_mul B1' e1 e0.le (by norm_num)).trans (by norm_num)
  rw [← hu] at jn ⊢
  have j0 : 0 < j := by linarith only [jl]
  have m0 : (1 : ℝ) / 2 ^ 860 ≤ a * (1 / 2 ^ 500) := le_trans (by norm_num) (mul_le_mul_of_nonneg_right a0 (by positivity))
  have n1' : (1 : ℝ) / 2 ^ 850 ≤ a * (1 / 2 ^ 500) := le_trans (by norm_num) (mul_le_mul_of_nonneg_right a0 (by positivity))
  -- the size of `N`
  have Na : |N| ≤ a * (17 / 10) := by
    have i1 : |1 / (1 + a)| ≤ 1 := by rw [abs_of_pos (by positivity), div_le_one (by linarith only [a00])]; linarith only [a00]
    have i2 : |1 / (4 + 2 * a) + val T| ≤ 7 / 12 := by
      refine (abs_add_le _ _).trans ?_
      have : 1 / (4 + 2 * a) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [a00])
      rw [abs_of_pos (by positivity)]; linarith only [this, hT3]
    have i3 : |(2 - b) * x * (1 / (4 + 2 * a) + val T)| ≤ 6 / 10 := by
      rw [abs_mul]; exact (mul_le_mul B2 i2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have i4 : |(1 - b) * x * (1 / (1 + a) + (2 - b) * x * (1 / (4 + 2 * a) + val T))| ≤ 165 / 100 := by
      rw [abs_mul]
      exact (mul_le_mul B1 ((abs_add_le _ _).trans (add_le_add i1 i3)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have i5 := mul_le_mul_of_nonneg_left i4 a00.le
    have := abs_sub_abs_le_abs_sub N (a * ((1 - b) * x * (1 / (1 + a) + (2 - b) * x * (1 / (4 + 2 * a) + val T))))
    rw [abs_mul a, abs_of_pos a00] at this
    linarith only [this, i5, hN, m0, a00]
  have jn' : |1 + N - j| ≤ a * (u / 2 ^ 53 + 101 / 100 / 2 ^ 60) := jn.trans (by linarith only [m0, a00])
  have dm : a * (u / 2 ^ 53 + 101 / 100 / 2 ^ 60) ≤ 1 / 2 ^ 50 := (mul_le_mul a1 (show _ ≤ 1 / 2 ^ 50 by linarith only [u1]) (by positivity) (by norm_num)).trans (by norm_num)
  have jb := abs_le.1 (jn'.trans dm)
  have N0 : -(48 / 100) ≤ N := by linarith only [jb.1, jl]
  have N2 : |N| ≤ 2 := by linarith only [Na, a1]
  have LN := log_near (by linarith only [jl]) jn' (dm.trans (by norm_num))
  have LA := log_abs (by linarith only [N0] : -(1 / 2) ≤ N)
  -- the pair's logarithm
  have hh : -(1 / 2) < val n0 := by
    have e := dN.err
    rw [zero_div, zero_mul] at e
    have sh := (abs_le.1 dN.sh).2
    have s := (abs_le.1 e).1
    simp only at sh s
    rcases abs_cases (val n0) with ⟨g, c⟩ | ⟨g, c⟩
    · linarith only [c]
    · rw [g] at sh; linarith only [sh, s, N0]
  have G' := lgp_near f tb (Th := Th) (Tl := Tl) dN hh ((abs_le.1 N2).2.trans (by norm_num))
  rw [← eG] at G'
  obtain ⟨g, dG, hG⟩ := Da.ex G'
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 + N) := ⟨_, rfl⟩
  rw [← hL] at LN LA
  rw [Real.logb, ← hL] at hG
  have La : |L| ≤ a * (34 / 10) := by linarith only [LA, Na]
  -- in natural units
  have hG2 : |g * Real.log 2 - L| ≤ a * (1 / 2 ^ 62) := by
    have := mul_le_mul_of_nonneg_right hG L0.le
    rw [← abs_of_pos L0, ← abs_mul, abs_of_pos L0, sub_mul, div_mul_cancel₀ _ L0.ne', add_mul, mul_assoc, ← abs_of_pos L0, ← abs_mul, abs_of_pos L0,
      div_mul_cancel₀ _ L0.ne'] at this
    have t : 1 / 2 ^ 850 * Real.log 2 ≤ 1 / 2 ^ 850 * 1 := mul_le_mul_of_nonneg_left (by linarith only [L1]) (by positivity)
    linarith only [this, La, t, n1', a00]
  have ga : |g| ≤ a * 6 := by
    have t := abs_sub_abs_le_abs_sub (g * Real.log 2) L
    rw [abs_mul, abs_of_pos L0] at t
    have := mul_le_mul_of_nonneg_left (show 6 / 10 ≤ Real.log 2 by linarith only [L2]) (abs_nonneg g)
    linarith only [this, t, hG2, La, a00]
  have ga' : |g / a| ≤ 6 := by rw [abs_div, abs_of_pos a00, div_le_iff₀ a00]; linarith only [ga]
  obtain ⟨dA, -⟩ := Dw.single fa fz vz
  rw [va] at dA
  have big : (1 : ℝ) ≤ 2 ^ 890 ∧ (6 : ℝ) ≤ 2 ^ 890 := ⟨by norm_num, by norm_num⟩
  have Q := pDivN_any f dG dA (M := 8) (by norm_num) (by norm_num) (by rw [abs_of_pos a00]; exact le_trans (by norm_num) a0) (by rw [abs_of_pos a00]; linarith only [a1])
    (ga'.trans (by norm_num)) (by linarith only [ga, a1, big.2])
  rw [abs_of_pos a00] at Q
  have qe : 6 / 2 ^ 100 * |g / a| + 8 / 2 ^ 870 / a ≤ 1 / 2 ^ 90 := by
    have : (8 : ℝ) / 2 ^ 870 / a ≤ 1 / 2 ^ 100 := by rw [div_le_iff₀ a00]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity))
    linarith only [this, ga']
  have dq : |g / a - Real.logb 2 j / a| ≤ (1 / 2 ^ 62 + (u / 2 ^ 53 + 101 / 100 / 2 ^ 60) / j * (1 + 1 / 2 ^ 40)) / Real.log 2 := by
    rw [show g / a - Real.logb 2 j / a = (g * Real.log 2 - Real.log j) / (a * Real.log 2) by unfold Real.logb; field_simp, abs_div, abs_of_pos (mul_pos a00 L0),
      div_le_div_iff₀ (mul_pos a00 L0) L0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ L0.le
    have := abs_sub_le (g * Real.log 2) L (Real.log j)
    rw [mul_div_assoc] at LN
    linarith only [this, hG2, LN]
  have ij : 1 / j ≤ 20 / 11 := by rw [div_le_iff₀ j0]; linarith only [jl]
  have ij0 : 0 < 1 / j := by positivity
  have uj : u / j ≤ 5 := by rw [div_le_iff₀ j0]; linarith only [u1, jl]
  have uj0 : 0 ≤ u / j := by positivity
  have ex : (u / 2 ^ 53 + 101 / 100 / 2 ^ 60) / j = u / j / 2 ^ 53 + 101 / 100 / 2 ^ 60 * (1 / j) := by field_simp
  rw [ex] at dq
  have il : 1 / 2 ^ 90 ≤ 1 / 2 ^ 90 / Real.log 2 := by rw [le_div_iff₀ L0]; linarith only [L1]
  have tot : 1 / 2 ^ 90 / Real.log 2 + (1 / 2 ^ 62 + (u / j / 2 ^ 53 + 101 / 100 / 2 ^ 60 * (1 / j)) * (1 + 1 / 2 ^ 40)) / Real.log 2 ≤
      ((1 + 1 / 2 ^ 30) * (u / j) / 2 ^ 53 + 3 / 5 / 2 ^ 58) / Real.log 2 := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ L0.le
    linarith only [ij, uj0, ij0]
  refine ⟨Da.mono (Da.to Q dq) (by linarith only [tot, qe, il]), ?_, jn'.trans dm, N2, uj⟩
  have fin : ((1 + 1 / 2 ^ 30) * (u / j) / 2 ^ 53 + 3 / 5 / 2 ^ 58) / Real.log 2 ≤ 1 := by rw [div_le_iff₀ L0]; linarith only [uj, L2]
  have := abs_sub_abs_le_abs_sub (Real.logb 2 j / a) (g / a)
  rw [abs_sub_comm] at this
  have p : (0 : ℝ) ≤ 1 / 2 ^ 90 := by positivity
  linarith only [this, ga', dq, tot, fin, il, p]

/-- **The residual.** -/
theorem lres_ok (f : Bool) {a b x R0 R1 l0 l1 : Binary64} {Rt ER l : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (a0 : 1 / 2 ^ 330 ≤ val a) (a1 : val a ≤ 1)
    (b0 : 0 < val b) (b1 : val b ≤ 2 ^ 300) (x0 : 0 < val x) (x1 : val x ≤ 1 / 2) (hr : val x * (val a + val b) ≤ 1 + 1 / 2 ^ 30)
    (hR : Da ER (R0, R1) Rt) (bR : |Rt| ≤ 2 ^ 500) (bE : ER ≤ 2 ^ 500) (hl : Dw 16 (l0, l1) l) (l7 : 7 ≤ l) (l9 : l ≤ 2 ^ 100) :
    LrOk (val a) (val b) (val x) l Rt ER (lresT f a b x R0 R1 l0 l1) := by
  have a00 : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨o1, o2⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨z1, z2⟩ : Fin64 (d64 0x0) ∧ val (d64 0x0) = 0 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨t1, t2⟩ : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨q1, q2⟩ : Fin64 (d64 0x4010000000000000) ∧ val (d64 0x4010000000000000) = 4 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x4010000000000000) (q := 4) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨c1, c2⟩ : Fin64 (d64 0x3fe62e42fefa39ef) ∧ |val (d64 0x3fe62e42fefa39ef) - Real.log 2| ≤ 1 / 2 ^ 53 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3fe62e42fefa39ef) (q := 6243314768165359 / 2 ^ 53) (by decide +kernel)
    refine ⟨f, ?_⟩
    push_cast at v
    rw [v]
    have h1 := Mathri.Real.ln2_mem.1
    have h2 := Mathri.Real.ln2_mem.2
    unfold Mathri.Real.ln2Lo at h1
    unfold Mathri.Real.ln2Hi at h2
    exact abs_le.2 ⟨by norm_num at h2 ⊢; linarith only [h2], by norm_num at h1 ⊢; linarith only [h1]⟩
  have sT := serT_ok f fa fb fx a00 a1 b0 b1 x0 x1 hr
  unfold lresT
  refine sg_bd fun zt hzt => pr_bd fun S0 S1 hS => pr_bd fun e0 e1 he => sg_bd fun z0 hz0 => sg_bd fun Ha hHa => sg_bd fun Hs hHs => sg_bd fun v3 hv3 =>
    sg_bd fun T hT => sg_bd fun aa haa => pr_bd fun u0 u1 hu => pr_bd fun i0 i1 hi => pr_bd fun j0 j1 hj => sg_bd fun nb hnb => pr_bd fun s0 s1 hs =>
    pr_bd fun t0 t1' ht => pr_bd fun h0 h1 hh => pr_bd fun o0 o1' ho => pr_bd fun g0 g1 hg => pr_bd fun p0 p1 hp => pr_bd fun d0 d1 hd => pr_bd fun k0 k1 hk =>
    pr_bd fun m0 m1 hm => pr_bd fun n0 n1 hn => sg_bd fun no hno => sg_bd fun one hone => sg_bd fun nz hnz => tr_bd fun G0 G1 hG => pr_bd fun w0 w1 hw =>
    pr_bd fun F0 F1 hF => sg_bd fun nf hnf => sg_bd fun ng hng => pr_bd fun r0 r1 hr' => ?_
  subst hz0 hHa hHs hv3 haa hnb hno hone hnz hnf hng
  rw [← hT] at sT
  have T3 : |val T| ≤ 1 / 3 := by
    obtain ⟨-, Y, y1, y2, -⟩ := sT
    have := abs_sub_abs_le_abs_sub (val T) Y
    linarith only [this, y1, y2]
  have bx : val b * val x ≤ 1 + 1 / 2 ^ 20 := by linarith only [hr, mul_pos a00 x0]
  rw [← hu] at hi
  rw [← hs] at ht
  rw [← ho] at hg
  rw [← hp] at hd
  obtain ⟨N, dN, eN⟩ := g_ok f (a := a) (b := b) (x := x) (T := T) fa fb fx sT.1 o1 o2 z1 z2 t1 t2 q1 q2 a00 a1 b0 b1 x0 x1 bx T3 (hi.symm.trans (by rw [hu])) hj.symm rfl
    (ht.symm.trans (by rw [hs])) hh.symm rfl (hg.symm.trans (by rw [ho])) (hd.symm.trans (by rw [hp])) hk.symm hm.symm hn.symm
  obtain ⟨Q, V1, J1, N2, U5⟩ := q_ok f false (Th := d64 0x3ff0000000000000) (Tl := d64 0x0) (G := (G0, G1)) fa rfl z1 z2 a0 a1 b0 x0 x1 hr sT T3 dN eN (by rw [hG])
  rw [hw] at Q
  obtain ⟨X, X1⟩ := lx_ok f hl l7 l9 fx x0 x1 zt hzt
  rw [hS, he] at X
  have L0 := Mathri.Real.log2_pos
  have L2 := Mathri.Real.log2_gt
  have L1 := Mathri.Real.log2_lt
  obtain ⟨U, hU⟩ : ∃ U, U = |1 - val b| * val x * sE (val b) / jr (val a) (val b) (val x) := ⟨_, rfl⟩
  obtain ⟨Eq, hEq⟩ : ∃ Eq, Eq = ((1 + 1 / 2 ^ 30) * U / 2 ^ 53 + 3 / 5 / 2 ^ 58) / Real.log 2 := ⟨_, rfl⟩
  have qL : Real.log 2 * Eq = (1 + 1 / 2 ^ 30) * U / 2 ^ 53 + 3 / 5 / 2 ^ 58 := by rw [hEq]; field_simp
  rw [← hU, ← hEq] at Q
  rw [← hU] at U5
  have j0 : 0 < jr (val a) (val b) (val x) := div_pos (betainc_pos a00 b0 x0 (by linarith only [x1])) (tT_pos a00 b0 x0)
  have U0 : 0 ≤ U := by rw [hU]; have := (sE_bd (val b)).1; positivity
  have q1' : Eq ≤ 1 / 2 ^ 40 := by rw [hEq, div_le_iff₀ L0]; linarith only [U5, L2]
  have q0 := Q.E0
  have big : (2000 : ℝ) ≤ 2 ^ 899 := by norm_num
  have FF := (Da.add X Q (by linarith only [X1, big]) (by linarith only [V1, q1', big])).1
  rw [hF] at FF
  obtain ⟨V, hV⟩ : ∃ V, V = Real.logb 2 (l * val x) + Real.logb 2 (jr (val a) (val b) (val x)) / val a := ⟨_, rfl⟩
  rw [← hV] at FF
  have FF' : Da (Eq + 1 / 2 ^ 86) (F0, F1) V := Da.mono FF (by linarith only [X1, V1, q1'])
  have Vb : |V| ≤ 1300 := by rw [hV]; exact (abs_add_le _ _).trans (by linarith only [X1, V1])
  obtain ⟨g1', g2⟩ := last_ok hR FF' bR bE (by linarith only [q1']) Vb hr'.symm c1 c2
  have eD : Rt - V = dR (val a) (val b) (val x) l Rt := by rw [hV]; unfold dR; ring
  rw [eD] at g2
  -- `1 + g`
  have nb1 : |val n0| ≤ 3 := by
    have e := dN.err
    have sh := dN.sh
    rw [zero_div, zero_mul] at e
    simp only at e sh
    have t1 := abs_sub_abs_le_abs_sub (val n0) (N - val n1)
    rw [show val n0 - (N - val n1) = val n0 + val n1 - N by ring] at t1
    have t2 := abs_sub N (val n1)
    linarith only [t1, t2, e, sh, N2]
  obtain ⟨h1', -, h3⟩ := op_add o1 dN.fh (by rw [o2]; exact ((abs_add_le _ _).trans (by rw [abs_one]; linarith only [nb1])).trans (by norm_num : (4 : ℝ) ≤ 2 ^ 1000))
  refine ⟨g1', h1', X1, V1, ?_, ?_⟩
  · rw [o2] at h3
    have e := dN.err
    have sh := dN.sh
    rw [zero_div, zero_mul] at e
    simp only at e sh h3 ⊢
    have t0 := abs_add_le 1 (val n0)
    rw [abs_one] at t0
    have t1 := abs_add_le (val (d64 0x3ff0000000000000 + n0) - (1 + val n0)) (val n0 + val n1 - N)
    have t2 := abs_sub (1 + N - jr (val a) (val b) (val x)) (val n1)
    have t3 := abs_add_le (val (d64 0x3ff0000000000000 + n0) - (1 + val n0) + (val n0 + val n1 - N)) (1 + N - jr (val a) (val b) (val x) - val n1)
    rw [show val (d64 0x3ff0000000000000 + n0) - (1 + val n0) + (val n0 + val n1 - N) + (1 + N - jr (val a) (val b) (val x) - val n1) =
      val (d64 0x3ff0000000000000 + n0) - jr (val a) (val b) (val x) by ring] at t3
    linarith only [t0, t1, t2, t3, e, sh, h3, J1, nb1, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 by norm_num]
  · rw [← hU]
    refine g2.trans ?_
    have E0 := mul_nonneg L0.le hR.E0
    have D0 := abs_nonneg (dR (val a) (val b) (val x) l Rt)
    rw [show Real.log 2 * (ER + (Eq + 1 / 2 ^ 86)) = Real.log 2 * ER + ((1 + 1 / 2 ^ 30) * U / 2 ^ 53 + 3 / 5 / 2 ^ 58) + Real.log 2 / 2 ^ 86 by rw [← qL]; ring]
    linarith only [E0, D0, U0, L1]

end Mathri.Special.BetaincInv.F64
