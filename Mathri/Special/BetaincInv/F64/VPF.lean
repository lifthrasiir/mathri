/-
`v ∏_{i<8} (1 + a/(b+i)) - 1` in pairs (`vp_ok`), with what is asked of it where it is near zero, and the number itself, scaled, for where it is near -1.
-/
module

public import Mathri.Special.BetaincInv.F64.DiffF
public import Mathri.Special.BetaincInv.VpR
public import Mathri.Special.BetaincReg.F64.KerS
public import Mathri.Special.BetaincInv.F64.PosP
import Mathri.Special.BetaincInv.F64.Pow2
import Mathri.Special.BetaincInv.F64.TinyG
import Mathri.Special.BetaincReg.F64.DWAny
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

/-- The heads and the tails of the two pairs. -/
theorem PQ.heads {P : ℝ} {ph pl qh ql : Binary64} (h : PQ P ph pl qh ql) :
    0 ≤ val ph ∧ val ph ≤ 1 ∧ 0 ≤ val qh ∧ val qh ≤ 1 ∧ |val pl| ≤ val ph / 2 ^ 53 ∧ |val ql| ≤ val qh / 2 ^ 53 ∧ (val pl = 0 ∨ val ql = 0) ∧
      |val ph - P| ≤ 1 / 2 ^ 52 * P ∧ |val qh - (1 - P)| ≤ 1 / 2 ^ 52 * (1 - P) := by
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) h.p0
  have Q0 : 0 < 1 - P := lt_of_lt_of_le (by positivity) h.q0
  have one : ∀ {x y : Binary64} {R : ℝ}, Fin64 x → Nm (x, y) → val x + val y = R → 0 < R → R ≤ 1 →
      0 ≤ val x ∧ val x ≤ 1 ∧ |val y| ≤ val x / 2 ^ 53 ∧ |val x - R| ≤ 1 / 2 ^ 52 * R := fun {x y R} fx n e R0 R1 => by
    have n' : |val y| ≤ |val x| / 2 ^ 53 := n
    have x0 : 0 ≤ val x := by
      by_contra c
      rw [not_le] at c
      rw [abs_of_neg c] at n'
      linarith only [n', e, R0, c, le_abs_self (val y)]
    rw [abs_of_nonneg x0] at n'
    have n2 := abs_le.1 n'
    refine ⟨x0, ?_, n', ?_⟩
    · by_contra c
      rw [not_le] at c
      obtain ⟨i, hi⟩ : ∃ i : ℤ, val x = i * (1 / 2 ^ 52) := by
        obtain ⟨m, k, q1, q2, -⟩ := onGrid_val fx
        have m1 : (m : ℝ) < 2 ^ 53 := by exact_mod_cast (le_abs_self m).trans_lt q2
        have k0 : -52 ≤ k := by
          by_contra d
          have : (2 : ℝ) ^ k ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          have z0 : (0 : ℝ) < 2 ^ k := by positivity
          have h1 := mul_lt_mul_of_pos_right m1 z0
          have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 53)
          norm_num at h2
          rw [q1] at c
          norm_num at h1
          linarith only [h1, h2, c]
        obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -52 + n := ⟨(k + 52).toNat, by omega⟩
        refine ⟨m * 2 ^ n, ?_⟩
        rw [q1, hn, zpow_add₀ (by norm_num)]
        push_cast; norm_num; ring
      have l1 : (2 ^ 52 : ℝ) < i := by norm_num; linarith only [hi, c]
      have l2 : (2 ^ 52 : ℤ) < i := by exact_mod_cast l1
      have l3 : (2 ^ 52 : ℝ) + 1 ≤ i := by exact_mod_cast l2
      norm_num at l3
      linarith only [hi, l3, n2.1, e, R1, c]
    · rw [show val x - R = -val y by linarith only [e], abs_neg]
      linarith only [n', e, n2.1, R0]
  obtain ⟨a1, a2, a3, a4⟩ := one h.hd.fv h.np h.ep P0 (by linarith only [Q0])
  obtain ⟨b1, b2, b3, b4⟩ := one h.hd.fw h.nq h.eq Q0 (by linarith only [P0])
  refine ⟨a1, a2, b1, b2, a3, b3, ?_, a4, b4⟩
  rcases le_or_gt (val ph) (val qh) with c | c
  · exact .inl (by linarith only [(h.hd.lo c).1, h.ep])
  · exact .inr (by linarith only [(h.hd.hi c).1, h.eq])

/-- What the logarithm of `X` is taken from: the pairs of `X - 1` and of `X`, the latter scaled by `s`. -/
def VpOk (a κ X s : ℝ) (r : Binary64 × Binary64 × Binary64 × Binary64 × Unit) : Prop :=
  (∃ H, Dw 0 (r.1, r.2.1) H ∧ |H - (X - 1)| ≤ 1 / 2 ^ 60 * (1 + |X - 1|) ∧
    (12 / 25 ≤ X → |H - (X - 1)| ≤ a * X * (1 / 2 ^ 153 * κ + 1 / 2 ^ 60 + 1 / 2 ^ 84 * (|Real.log X| / a)))) ∧
  Dw 60 (r.2.2.1, r.2.2.2.1) (X * s) ∧ Nm (r.2.2.1, r.2.2.2.1) ∧ 0 < X ∧ X ≤ 2 ^ 400 ∧ Rg (X * s)

theorem s300_one (t : Bool) : 1 ≤ s300 t := by unfold s300; split_ifs <;> norm_num

/-- The scaled pair of `v`. -/
theorem sc_ok {P : ℝ} {ph pl qh ql : Binary64} (h : PQ P ph pl qh ql) {tb : Bool} (htb : tb = decide (ph < d64 0x1430000000000000)) {sc : Binary64}
    (hsc : sc = if tb = true then d64 0x52b0000000000000 else d64 0x3ff0000000000000) : PosP 0 (ph * sc, pl * sc) (P * s300 tb) 775 0 := by
  obtain ⟨c1, v1⟩ : Fin64 (d64 0x1430000000000000) ∧ val (d64 0x1430000000000000) = 1 / 2 ^ 700 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x1430000000000000) (q := 1 / 2 ^ 700) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨p0, p1, -, -, n, -, -, e, -⟩ := h.heads
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) h.p0
  have P1 : P ≤ 1 := by have := lt_of_lt_of_le (by positivity) h.q0; linarith only [this]
  have e' := abs_le.1 e
  have key : ∃ j : ℤ, Fin64 sc ∧ val sc = 2 ^ j ∧ 0 ≤ j ∧ s300 tb = 2 ^ j ∧ 1 / 2 ^ 775 ≤ P * 2 ^ j ∧ val ph * 2 ^ j ≤ 1 ∧ P * 2 ^ j ≤ 1 := by
    cases tb with
    | true =>
      have c := of_decide_eq_true htb.symm
      rw [lt_iff h.hd.fv c1, v1] at c
      obtain ⟨f, v⟩ := of_decodes (w := 0x52b0000000000000) (q := 2 ^ 300) (by decide +kernel)
      have z : (2 : ℝ) ^ (300 : ℤ) = 2 ^ 300 := by norm_num
      refine ⟨300, by rw [hsc]; exact f, by rw [hsc, z]; push_cast at v; exact v, by norm_num, by rw [z]; rfl, ?_, ?_, ?_⟩ <;> rw [z]
      · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right h.p0 (by positivity))
      · exact (mul_le_mul_of_nonneg_right c.le (by positivity)).trans (by norm_num)
      · exact (mul_le_mul_of_nonneg_right (show P ≤ 2 / 2 ^ 700 by linarith only [c, e'.1, P0]) (by positivity)).trans (by norm_num)
    | false =>
      have c := of_decide_eq_false htb.symm
      rw [lt_iff h.hd.fv c1, v1, not_lt] at c
      obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      refine ⟨0, by rw [hsc]; exact f, by rw [hsc, zpow_zero]; push_cast at v; exact v, le_rfl, by rw [zpow_zero]; rfl, ?_, ?_, ?_⟩ <;> rw [zpow_zero, mul_one]
      · exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 775 ≤ 1 / 2 ^ 701) (by
          have : (1 : ℝ) / 2 ^ 701 = 1 / 2 ^ 700 / 2 := by norm_num
          rw [this]; linarith only [c, e'.2, P0])
      · exact p1
      · exact P1
  obtain ⟨j, f2, v2, j0, js, lo, hi⟩ := key
  have z0 : (0 : ℝ) < 2 ^ j := by positivity
  have b1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have g : ∀ {x : Binary64}, Fin64 x → |val x * 2 ^ j| ≤ 1 → Fin64 (x * sc) ∧ val (x * sc) = val x * 2 ^ j := fun {x} fx hx => by
    refine mul_p2 fx f2 v2 ?_ (hx.trans b1)
    obtain ⟨m, k, q1, q2, q3⟩ := onGrid_val fx
    exact ⟨m, k + j, by rw [q1, mul_assoc, ← zpow_add₀ (by norm_num)], q2, by omega⟩
  have t0 : |val pl * 2 ^ j| ≤ val ph * 2 ^ j / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos z0]; have := mul_le_mul_of_nonneg_right n z0.le; linarith only [this]
  obtain ⟨g1, g2⟩ := g h.hd.fv (by rw [abs_of_nonneg (mul_nonneg p0 z0.le)]; exact hi.1)
  obtain ⟨g3, g4⟩ := g h.fl (t0.trans (by linarith only [hi.1]))
  have N : |val (pl * sc)| ≤ |val (ph * sc)| / 2 ^ 53 := by rw [g2, g4, abs_of_nonneg (mul_nonneg p0 z0.le)]; exact t0
  rw [js]
  refine ⟨⟨g1, g3, ?_, ?_⟩, N, lo, by rw [pow_zero]; exact hi.2⟩
  · exact N.trans (by have := abs_nonneg (val (ph * sc)); show |val (ph * sc)| / 2 ^ 53 ≤ |val (ph * sc)| / 2 ^ 50; linarith only [this])
  · show |val (ph * sc) + val (pl * sc) - _| ≤ _
    rw [g2, g4, ← add_mul, h.ep, sub_self, abs_zero]; positivity

theorem one_d : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
theorem zero_d : Fin64 (d64 0x0) ∧ val (d64 0x0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩

/-- The scaled number, `s v (a + b)/b (1 + P)`. -/
theorem tt_ok (f : Bool) {a b : Binary64} {Vs Q : ℝ} {S R T U W Z : Pair} {p : Pair} (fa : Fin64 a) (fb : Fin64 b) (a0 : 0 ≤ val a) (a1 : val a ≤ 1) (b0 : 1 / 2 ^ 330 ≤ val b)
    (b8 : val b ≤ 8) (mx : 1 / 2 ^ 100 ≤ val a ∨ 1 / 2 ^ 100 ≤ val b) (hS : PosP 0 S Vs 775 0) (hp : PosP 47 p Q 490 40) (eR : t2s a b = R) (eT : pMul f S R = T)
    (eU : pDivN f T (b, d64 0x0) = U) (eW : pAd2 (d64 0x3ff0000000000000, d64 0x0) p = W) (eZ : pMul f U W = Z) :
    PosP 59 Z (Vs * (val a + val b) / val b * (1 + Q)) 878 375 := by
  obtain ⟨o1, o2⟩ := one_d
  obtain ⟨z1, z2⟩ := zero_d
  have B0 : 0 < val b := lt_of_lt_of_le (by positivity) b0
  have r : PosP 0 (t2s a b) (val a + val b) 100 4 := by
    rcases mx with h | h
    · exact PosP.two fa fb h B0.le (n := 3) (by linarith only [a1]) (by linarith only [b8]) (by norm_num)
    · exact PosP.two' fa fb a0 h (n := 3) (by linarith only [a1]) (by linarith only [b8]) (by norm_num)
  have t := PosP.mul f hS r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have bb : PosP 0 (b, d64 0x0) (val b) 330 3 := PosP.one fb z1 z2 b0 (by linarith only [b8])
  rw [eR, eT] at t
  have u := PosP.div f t bb (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [eU] at u
  have o : PosP 0 (d64 0x3ff0000000000000, d64 0x0) 1 0 0 := by
    have := PosP.one (L := 0) (H := 0) o1 z1 z2 (by rw [o2]; norm_num) (by rw [o2]; norm_num); rwa [o2] at this
  have w := PosP.add o hp 47 40 (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
  rw [eW] at w
  have z := PosP.mul f u w (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [eZ] at z
  exact z.mono (by norm_num) (by norm_num) (by norm_num)

/-- `e = D/b`. -/
theorem ee_ok (f : Bool) {b z : Binary64} {n e : Pair} {D M N : ℝ} (fb : Fin64 b) (fz : Fin64 z) (vz : val z = 0) (b0 : 1 / 2 ^ 330 ≤ val b) (b8 : val b ≤ 8)
    (dN : Dw 0 n N) (hN : |N - D| ≤ 1 / 2 ^ 103 * |D| + 1 / 2 ^ 155 * M + 1 / 2 ^ 490) (Db : |D| ≤ 16) (M0 : 0 ≤ M) (M1 : M ≤ 16) (ee : pDivN f n (b, z) = e) :
    ∃ E, Dw 0 e E ∧ |E - D / val b| ≤ 1 / 2 ^ 96 * |D / val b| + 101 / 100 / 2 ^ 155 * (M / val b) + 1 / 2 ^ 489 / val b := by
  have B0 : 0 < val b := lt_of_lt_of_le (by positivity) b0
  obtain ⟨dB, -⟩ := Dw.single fb fz vz
  have D0 := abs_nonneg D
  have Nb : |N| ≤ 17 := by
    have := abs_sub_abs_le_abs_sub N D
    linarith only [this, hN, Db, M1, show (1 : ℝ) / 2 ^ 490 ≤ 1 / 4 by norm_num]
  have ib : 1 / val b ≤ 2 ^ 330 := by rw [div_le_iff₀ B0]; have := mul_le_mul_of_nonneg_left b0 (by positivity : (0 : ℝ) ≤ 2 ^ 330); refine le_trans (by norm_num) this
  have ib0 : 0 < 1 / val b := by positivity
  have aq : ∀ x : ℝ, |x / val b| = |x| * (1 / val b) := fun x => by rw [abs_div, abs_of_pos B0]; ring
  have q := pDivN_any f dN dB (M := 2 ^ 340) (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by rw [abs_of_pos B0]; exact le_trans (by norm_num) b0)
    (by rw [abs_of_pos B0]; exact b8.trans (by norm_num))
    (by rw [aq]; exact (mul_le_mul Nb ib ib0.le (by norm_num)).trans (by norm_num)) (Nb.trans (by norm_num))
  rw [ee, abs_of_pos B0] at q
  obtain ⟨E, dE, hE⟩ := Da.ex q
  refine ⟨E, dE, ?_⟩
  have h1 := abs_sub_le E (N / val b) (D / val b)
  have h2 : |N / val b - D / val b| ≤ (1 / 2 ^ 103 * |D| + 1 / 2 ^ 155 * M + 1 / 2 ^ 490) * (1 / val b) := by rw [← sub_div, aq]; exact mul_le_mul_of_nonneg_right hN ib0.le
  have h3 : |N / val b| ≤ |D / val b| + (1 / 2 ^ 103 * |D| + 1 / 2 ^ 155 * M + 1 / 2 ^ 490) * (1 / val b) := by
    have := abs_sub_abs_le_abs_sub (N / val b) (D / val b); linarith only [this, h2]
  have e1 : (2 : ℝ) ^ 340 / 2 ^ 870 / val b ≤ 1 / 2 ^ 500 * (1 / val b) := by
    rw [div_eq_mul_one_div _ (val b)]; exact mul_le_mul_of_nonneg_right (by norm_num) ib0.le
  have e2 : 1 / 2 ^ 489 / val b = 1 / 2 ^ 489 * (1 / val b) := div_eq_mul_one_div _ _
  have e3 : M / val b = M * (1 / val b) := div_eq_mul_one_div _ _
  have e4 : (1 / 2 ^ 103 * |D| + 1 / 2 ^ 155 * M + 1 / 2 ^ 490) * (1 / val b) = 1 / 2 ^ 103 * (|D| * (1 / val b)) + 1 / 2 ^ 155 * (M * (1 / val b)) + 1 / 2 ^ 490 * (1 / val b) := by ring
  have e5 : 1 / 2 ^ 490 * (1 / val b) * 2 = 1 / 2 ^ 489 * (1 / val b) := by ring
  have e6 : 1 / 2 ^ 500 * (1 / val b) * 2 ^ 10 = 1 / 2 ^ 490 * (1 / val b) := by ring
  rw [e4, ← aq] at h2 h3
  rw [e2, e3]
  have m0 : 0 ≤ M * (1 / val b) := by positivity
  have d0 := abs_nonneg (D / val b)
  linarith only [h1, h2, h3, hE, e1, e5, e6, m0, d0, ib0, show 0 < 1 / 2 ^ 490 * (1 / val b) by positivity]

/-- `e + P (1 + e)`. -/
theorem hh_ok (f : Bool) {o z : Binary64} {p e u m h : Pair} {P E : ℝ} (fo : Fin64 o) (vo : val o = 1) (fz : Fin64 z) (vz : val z = 0) (P0 : 0 ≤ P) (P7 : P ≤ 7)
    (dP : Dw 47 p P) (dE : Dw 0 e E) (E1 : |E| ≤ 2 ^ 340) (eu : pAd2 (o, z) e = u) (em : pMul f p u = m) (eh : pAd2 e m = h) :
    ∃ H, Dw 0 h H ∧ |H - (E + P * (1 + E))| ≤ 1 / 2 ^ 93 * ((1 + |E|) * P + |E|) + 1 / 2 ^ 510 := by
  obtain ⟨dO, -⟩ := Dw.single fo fz vz
  rw [vo] at dO
  have E0 := abs_nonneg E
  have big : (2 : ℝ) ^ 340 * 2 ^ 10 ≤ 2 ^ 890 ∧ (2 : ℝ) ^ 890 ≤ 2 ^ 899 ∧ (1 : ℝ) ≤ 2 ^ 340 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have su := (Da.add dO dE (by rw [abs_one]; linarith only [big]) (by linarith only [E1, big])).1
  rw [eu, abs_one] at su
  obtain ⟨U, dU, hU⟩ := Da.ex su
  obtain ⟨Q, dQ, hQ⟩ := Da.ex dP
  rw [abs_of_nonneg P0] at hQ
  have U1 : |U| ≤ (1 + 1 / 2 ^ 99) * (1 + |E|) := by
    have h1 := abs_sub_abs_le_abs_sub U (1 + E); have h2 := abs_add_le 1 E; rw [abs_one] at h2; linarith only [h1, h2, hU, E0]
  have Q1 : |Q| ≤ (1 + 1 / 2 ^ 90) * P := by
    have h1 := abs_sub_abs_le_abs_sub Q P; rw [abs_of_nonneg P0] at h1; linarith only [h1, hQ, P0]
  have QU : |Q * U| ≤ (1 + 1 / 2 ^ 80) * ((1 + |E|) * P) := by
    rw [abs_mul]
    refine (mul_le_mul Q1 U1 (abs_nonneg _) (by positivity)).trans ?_
    have := mul_nonneg (show 0 ≤ 1 + |E| by linarith only [E0]) P0
    linarith only [this]
  have PE7 : (1 + |E|) * P ≤ (1 + |E|) * 7 := mul_le_mul_of_nonneg_left P7 (by linarith only [E0])
  have PE0 : 0 ≤ (1 + |E|) * P := by positivity
  have mm := pMul_wide f dQ dU (M := 2 ^ 341) (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by linarith only [Q1, P7, big, show (2 : ℝ) ^ 341 = 2 ^ 340 * 2 by norm_num, show (2 : ℝ) ^ 10 ≤ 2 ^ 340 by norm_num])
    (by linarith only [U1, E1, E0, big, show (2 : ℝ) ^ 341 = 2 ^ 340 * 2 by norm_num, show (2 : ℝ) ^ 10 ≤ 2 ^ 340 by norm_num]) (by linarith only [QU, PE7, E1, big])
  rw [em] at mm
  obtain ⟨W, dW, hW⟩ := Da.ex mm
  have t1 : (2 : ℝ) ^ 341 / 2 ^ 870 ≤ 1 / 2 ^ 520 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 520 ≤ 1 / 4 := by norm_num
  have W1 : |W| ≤ (1 + 1 / 2 ^ 70) * ((1 + |E|) * P) + 1 / 2 ^ 520 := by
    have := abs_sub_abs_le_abs_sub W (Q * U); linarith only [this, hW, QU, t1, PE0]
  have hh := (Da.add dE dW (by linarith only [E1, big]) (by linarith only [W1, PE7, E1, t2, big])).1
  rw [eh] at hh
  obtain ⟨H, dH, hH⟩ := Da.ex hh
  refine ⟨H, dH, ?_⟩
  have s1 : |(Q - P) * U| ≤ 47 / 2 ^ 100 * P * ((1 + 1 / 2 ^ 99) * (1 + |E|)) := by rw [abs_mul]; exact mul_le_mul hQ U1 (abs_nonneg _) (by positivity)
  have s2 : |P * (U - (1 + E))| ≤ P * (1 / 2 ^ 100 * (1 + |E|)) := by
    rw [abs_mul, abs_of_nonneg P0]; exact mul_le_mul_of_nonneg_left (hU.trans (by linarith only [E0])) P0
  have a1 := abs_add_three (H - (E + W)) (W - Q * U) ((Q - P) * U)
  have a2 := abs_add_le (H - (E + W) + (W - Q * U) + (Q - P) * U) (P * (U - (1 + E)))
  rw [show H - (E + W) + (W - Q * U) + (Q - P) * U + P * (U - (1 + E)) = H - (E + P * (1 + E)) by ring] at a2
  linarith only [a1, a2, s1, s2, hH, hW, W1, QU, PE0, E0, t1, show (1 : ℝ) / 2 ^ 520 * 4 ≤ 1 / 2 ^ 510 by norm_num]

end Mathri.Special.BetaincInv.F64
