/-
Positive pairs with their range as powers of two (`PosP`): sums and products of positive numbers, for chains of them; and the product `P` of the
logarithmic form (`prod7_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.IrA
public import Mathri.Special.BetaincInv.LogForm
public import Mathri.Special.BetaincReg.F64.DWDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64
open Mathri.Special.GammaInc.F64 (bnd)

set_option exponentiation.threshold 2000

/-- A pair within `k/2^100` of `X`, `2^-L ≤ X ≤ 2^H`. -/
structure PosP (k : ℝ) (p : Pair) (X : ℝ) (L H : ℕ) : Prop where
  dw : Dw k p X
  nm : Nm p
  lo : 1 / 2 ^ L ≤ X
  hi : X ≤ 2 ^ H

variable {k j m : ℝ} {p q : Pair} {X Y : ℝ} {L H L' H' n : ℕ}

theorem PosP.pos (h : PosP k p X L H) : 0 < X := lt_of_lt_of_le (by positivity) h.lo

theorem PosP.rg (h : PosP k p X L H) (hL : L ≤ 890) (hH : H ≤ 890) : Rg X := by
  have p := h.pos
  refine ⟨?_, ?_⟩ <;> rw [abs_of_pos p]
  · exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hL)) h.lo
  · exact h.hi.trans (pow_le_pow_right₀ (by norm_num) hH)

theorem PosP.up (h : PosP k p X L H) (hH : H ≤ n) : X ≤ 2 ^ n := h.hi.trans (pow_le_pow_right₀ (by norm_num) hH)

/-- The sum; its lower bound is that of the first term. -/
theorem PosP.add (h : PosP k p X L H) (g : PosP j q Y L' H') (m : ℝ) (n : ℕ) (hk : k ≤ m) (hj : j ≤ m) (hm : m ≤ 2 ^ 40) (hH : H ≤ n) (hH' : H' ≤ n)
    (hn : n ≤ 890) : PosP (m + 2) (pAd2 p q) (X + Y) L (n + 1) := by
  have x0 := h.pos
  have y0 := g.pos
  have x1 := h.up hH
  have y1 := g.up hH'
  obtain ⟨d, nm⟩ := Dw.add h.dw g.dw (mul_nonneg x0.le y0.le) hk hj hm (by rw [abs_of_pos x0]; exact h.up (hH.trans hn)) (by rw [abs_of_pos y0]; exact g.up (hH'.trans hn))
  exact ⟨d, nm, by linarith only [h.lo, y0], by rw [pow_succ]; linarith only [x1, y1]⟩

/-- The sum; its lower bound is that of the second term. -/
theorem PosP.add' (h : PosP k p X L H) (g : PosP j q Y L' H') (m : ℝ) (n : ℕ) (hk : k ≤ m) (hj : j ≤ m) (hm : m ≤ 2 ^ 40) (hH : H ≤ n) (hH' : H' ≤ n)
    (hn : n ≤ 890) : PosP (m + 2) (pAd2 p q) (X + Y) L' (n + 1) :=
  let r := h.add g m n hk hj hm hH hH' hn
  ⟨r.dw, r.nm, by linarith only [g.lo, h.pos], r.hi⟩

theorem PosP.mul (b : Bool) (h : PosP k p X L H) (g : PosP j q Y L' H') (hk : k ≤ 2 ^ 40) (hj : j ≤ 2 ^ 40) (hL : L + L' ≤ 890) (hH : H + H' ≤ 890) :
    PosP (k + j + 2) (pMul b p q) (X * Y) (L + L') (H + H') := by
  have x0 := h.pos
  have y0 := g.pos
  have l : 1 / 2 ^ (L + L') ≤ X * Y := by
    rw [pow_add, ← one_div_mul_one_div]; exact mul_le_mul h.lo g.lo (by positivity) x0.le
  have u : X * Y ≤ 2 ^ (H + H') := by rw [pow_add]; exact mul_le_mul h.hi g.hi y0.le (by positivity)
  have r : Rg (X * Y) := by
    refine ⟨?_, ?_⟩ <;> rw [abs_of_pos (mul_pos x0 y0)]
    · exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hL)) l
    · exact u.trans (pow_le_pow_right₀ (by norm_num) hH)
  obtain ⟨d, nm⟩ := Dw.mul b h.dw g.dw hk hj (h.rg (by omega) (by omega)) (g.rg (by omega) (by omega)) r
  exact ⟨d, nm, l, u⟩

theorem PosP.mulD (b : Bool) {z : Binary64} (h : PosP k p X L H) (fz : Fin64 z) (z0 : 1 / 2 ^ L' ≤ val z) (z1 : val z ≤ 2 ^ H') (hk : k ≤ 2 ^ 40)
    (hL : L + L' ≤ 890) (hH : H + H' ≤ 890) : PosP (k + 1) (pMulD b p z) (X * val z) (L + L') (H + H') := by
  have x0 := h.pos
  have y0 : 0 < val z := lt_of_lt_of_le (by positivity) z0
  have l : 1 / 2 ^ (L + L') ≤ X * val z := by
    rw [pow_add, ← one_div_mul_one_div]; exact mul_le_mul h.lo z0 (by positivity) x0.le
  have u : X * val z ≤ 2 ^ (H + H') := by rw [pow_add]; exact mul_le_mul h.hi z1 y0.le (by positivity)
  have hr : ∀ {W : ℝ} {A B : ℕ}, 0 < W → 1 / 2 ^ A ≤ W → W ≤ 2 ^ B → A ≤ 890 → B ≤ 890 → Rg W := fun {W A B} w0 h1 h2 h3 h4 => by
    refine ⟨?_, ?_⟩ <;> rw [abs_of_pos w0]
    · exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h3)) h1
    · exact h2.trans (pow_le_pow_right₀ (by norm_num) h4)
  obtain ⟨d, nm⟩ := Dw.mulD b h.dw fz hk (h.rg (by omega) (by omega)) (hr y0 z0 z1 (by omega) (by omega)) (hr (mul_pos x0 y0) l u hL hH)
  exact ⟨d, nm, l, u⟩

theorem PosP.div (b : Bool) (h : PosP k p X L H) (g : PosP j q Y L' H') (hk : k ≤ 2 ^ 40) (hj : j ≤ 2 ^ 40) (k0 : 0 ≤ k) (j0 : 0 ≤ j) (hL : L + H' ≤ 890)
    (hH : H + L' ≤ 890) : PosP (k + j + 6) (pDivN b p q) (X / Y) (L + H') (H + L') := by
  have x0 := h.pos
  have y0 := g.pos
  have l : 1 / 2 ^ (L + H') ≤ X / Y := by
    rw [pow_add, ← one_div_mul_one_div, div_eq_mul_one_div X]
    exact mul_le_mul h.lo (one_div_le_one_div_of_le y0 g.hi) (by positivity) x0.le
  have u : X / Y ≤ 2 ^ (H + L') := by
    rw [pow_add, div_le_iff₀ y0, mul_assoc]
    have : 1 ≤ 2 ^ L' * Y := by have := g.lo; rwa [div_le_iff₀ (by positivity), mul_comm] at this
    exact h.hi.trans (le_mul_of_one_le_right (by positivity) this)
  have r : Rg (X / Y) := by
    refine ⟨?_, ?_⟩ <;> rw [abs_of_pos (div_pos x0 y0)]
    · exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hL)) l
    · exact u.trans (pow_le_pow_right₀ (by norm_num) hH)
  obtain ⟨d, nm⟩ := Dw.div b h.dw g.dw hk hj k0 j0 (h.rg (by omega) (by omega)) (g.rg (by omega) (by omega)) r
  exact ⟨d, nm, l, u⟩

/-- The sum of two doubles; the lower bound is that of the first. -/
theorem PosP.two {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (a0 : 1 / 2 ^ L ≤ val a) (b0 : 0 ≤ val b) (a1 : val a ≤ 2 ^ n) (b1 : val b ≤ 2 ^ n)
    (hn : n ≤ 890) : PosP 0 (t2s a b) (val a + val b) L (n + 1) := by
  have p0 : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have B : (2 : ℝ) ^ n ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨d, nm⟩ := Dw.two fa fb (by rw [abs_of_pos p0]; exact a1.trans B) (by rw [abs_of_nonneg b0]; exact b1.trans B)
  exact ⟨d, nm, by linarith only [a0, b0], by rw [pow_succ]; linarith only [a1, b1]⟩

/-- The sum of two doubles; the lower bound is that of the second. -/
theorem PosP.two' {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (a0 : 0 ≤ val a) (b0 : 1 / 2 ^ L ≤ val b) (a1 : val a ≤ 2 ^ n) (b1 : val b ≤ 2 ^ n)
    (hn : n ≤ 890) : PosP 0 (t2s a b) (val a + val b) L (n + 1) := by
  have p0 : 0 < val b := lt_of_lt_of_le (by positivity) b0
  have B : (2 : ℝ) ^ n ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨d, nm⟩ := Dw.two fa fb (by rw [abs_of_nonneg a0]; exact a1.trans B) (by rw [abs_of_pos p0]; exact b1.trans B)
  exact ⟨d, nm, by linarith only [a0, b0], by rw [pow_succ]; linarith only [a1, b1]⟩

/-- A larger bound of the error, a wider range. -/
theorem PosP.mono (h : PosP k p X L H) (hk : k ≤ j) (hL : L ≤ L') (hH : H ≤ H') : PosP j p X L' H' :=
  ⟨h.dw.mono hk, h.nm, le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hL)) h.lo, h.up hH⟩

/-- A double. -/
theorem PosP.one {a z : Binary64} (fa : Fin64 a) (fz : Fin64 z) (hz : val z = 0) (a0 : 1 / 2 ^ L ≤ val a) (a1 : val a ≤ 2 ^ H) : PosP 0 (a, z) (val a) L H :=
  let r := Dw.single fa fz hz
  ⟨r.1, r.2, a0, a1⟩

/-- A pair bound by a program, of which only `PosP` is kept. -/
theorem PosP.bd {β : Type} {G : β → Prop} {F : Binary64 → Binary64 → β} (h : PosP k p X L H) (g : ∀ x y, PosP k (x, y) X L H → G (F x y)) :
    G (bnd (tP p).1 fun x => bnd (tP p).2.1 fun y => F x y) := g p.1 p.2 h

/-! ## The product -/

/-- `P - 1` for `P = ∏_{1 ≤ i ≤ 7} (1 + a/(b+i))`. -/
noncomputable def pr7 (a b : ℝ) : ℝ := (1 + a / b)⁻¹ * prS a b 8 - 1

/-- The numerator and the denominator. -/
noncomputable def pr7N (a b : ℝ) : ℝ :=
  let s := (b + 8) * b
  let u := (b + 8 + (a + b)) * a
  let n := u * (s + 12) + (u + (s + 7)) * u
  let D := (s + 7) * (s + 12)
  let n2 := n * (s + 15) + (n + D) * u
  n2 * (b + 4) + (n2 + D * (s + 15)) * a
noncomputable def pr7D (b : ℝ) : ℝ := ((b + 8) * b + 7) * ((b + 8) * b + 12) * ((b + 8) * b + 15) * (b + 4)

theorem pr7_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : pr7N a b / pr7D b = pr7 a b := by
  have h : (1 + a / b)⁻¹ * (1 + a / b) = 1 := inv_mul_cancel₀ (by positivity)
  have e : prS a b 8 = (1 + a / b) * ((1 + a / (b + 1)) * (1 + a / (b + 2)) * (1 + a / (b + 3)) * (1 + a / (b + 4)) * (1 + a / (b + 5)) *
      (1 + a / (b + 6)) * (1 + a / (b + 7))) := by
    simp only [prS]; push_cast; ring
  rw [pr7, e, ← mul_assoc, h, one_mul, eq_sub_iff_add_eq, div_add_one (by unfold pr7D; positivity), div_eq_iff (by unfold pr7D; positivity)]
  unfold pr7N pr7D
  field_simp
  ring

/-- What `prod7T` gives. -/
def P7 (a b : ℝ) (r : Binary64 × Binary64 × Binary64 × Binary64 × Unit) : Prop :=
  PosP 26 (r.1, r.2.1) (pr7N a b) 450 40 ∧ PosP 15 (r.2.2.1, r.2.2.2.1) (pr7D b) 0 40

/-- **The product.** -/
theorem prod7_ok (f : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (a0 : 1 / 2 ^ 450 ≤ val a) (a1 : val a ≤ 1) (b0 : 1 / 2 ^ 450 ≤ val b)
    (b8 : val b ≤ 8) :
    P7 (val a) (val b) (prod7T f a b) := by
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel)
  obtain ⟨f7, v7⟩ := of_decodes (w := 0x401c000000000000) (q := 7) (by decide +kernel)
  obtain ⟨f12, v12⟩ := of_decodes (w := 0x4028000000000000) (q := 12) (by decide +kernel)
  obtain ⟨f15, v15⟩ := of_decodes (w := 0x402e000000000000) (q := 15) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := 0x4010000000000000) (q := 4) (by decide +kernel)
  obtain ⟨fz, vz⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
  push_cast at v8 v7 v12 v15 v4 vz
  have bp : 0 < val b := lt_of_lt_of_le (by positivity) b0
  have b3 : val b ≤ 2 ^ 3 := by norm_num; exact b8
  have a3 : val a ≤ 2 ^ 0 := by rw [pow_zero]; exact a1
  unfold prod7T
  have c7 := PosP.one (L := 0) (H := 4) f7 fz vz (by rw [v7]; norm_num) (by rw [v7]; norm_num)
  rw [v7] at c7
  have c12 := PosP.one (L := 0) (H := 4) f12 fz vz (by rw [v12]; norm_num) (by rw [v12]; norm_num)
  rw [v12] at c12
  have c15 := PosP.one (L := 0) (H := 4) f15 fz vz (by rw [v15]; norm_num) (by rw [v15]; norm_num)
  rw [v15] at c15
  have c := PosP.two' (L := 0) (n := 3) fb f8 bp.le (by rw [v8]; norm_num) b3 (by rw [v8]; norm_num) (by norm_num)
  rw [v8] at c
  refine c.bd (G := P7 _ _) fun c0 c1 c => ?_
  have s := c.mulD f fb b0 b3 (by norm_num) (by norm_num) (by norm_num)
  refine s.bd (G := P7 _ _) fun s0 s1 s => ?_
  have e := PosP.two (n := 3) fa fb a0 bp.le (a3.trans (by norm_num)) b3 (by norm_num)
  refine e.bd (G := P7 _ _) fun e0 e1 e => ?_
  have m := c.add e 0 4 le_rfl le_rfl (by norm_num) le_rfl le_rfl (by norm_num)
  refine m.bd (G := P7 _ _) fun m0 m1 m => ?_
  have u := m.mulD f fa a0 a3 (by norm_num) (by norm_num) (by norm_num)
  refine u.bd (G := P7 _ _) fun u0 u1 u => ?_
  have d := s.add' c7 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine d.bd (G := P7 _ _) fun d0 d1 d => ?_
  have x := s.add' c12 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine x.bd (G := P7 _ _) fun x0 x1 x => ?_
  have p := u.mul f x (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine p.bd (G := P7 _ _) fun p0 p1 p => ?_
  have q := u.add' d 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine q.bd (G := P7 _ _) fun q0 q1 q => ?_
  have q2 := q.mul f u (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine q2.bd (G := P7 _ _) fun q2 q3 q2 => ?_
  have n := p.add q2 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine n.bd (G := P7 _ _) fun n0 n1 n => ?_
  have D := d.mul f x (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine D.bd (G := P7 _ _) fun D0 D1 D => ?_
  have z := s.add' c15 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine z.bd (G := P7 _ _) fun z0 z1 z => ?_
  have p2 := n.mul f z (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine p2.bd (G := P7 _ _) fun p2h p3 p2 => ?_
  have q4 := n.add' D 12 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine q4.bd (G := P7 _ _) fun q4h q5 q4 => ?_
  have q6 := q4.mul f u (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine q6.bd (G := P7 _ _) fun q6h q7 q6 => ?_
  have n2 := p2.add q6 19 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine n2.bd (G := P7 _ _) fun n2h n3 n2 => ?_
  have D2 := D.mul f z (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine D2.bd (G := P7 _ _) fun D2h D3 D2 => ?_
  have y := PosP.two' (L := 0) (n := 3) fb f4 bp.le (by rw [v4]; norm_num) b3 (by rw [v4]; norm_num) (by norm_num)
  rw [v4] at y
  refine y.bd (G := P7 _ _) fun y0 y1 y => ?_
  have p4 := n2.mul f y (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine p4.bd (G := P7 _ _) fun p4h p5 p4 => ?_
  have q8 := n2.add' D2 21 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine q8.bd (G := P7 _ _) fun q8h q9 q8 => ?_
  have r := q8.mulD f fa a0 a3 (by norm_num) (by norm_num) (by norm_num)
  refine r.bd (G := P7 _ _) fun r0 r1 r => ?_
  have n4 := p4.add r 24 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine n4.bd (G := P7 _ _) fun n4h n5 n4 => ?_
  have D4 := D2.mul f y (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine D4.bd (G := P7 _ _) fun D4h D5 D4 => ?_
  exact ⟨n4.mono (by norm_num) (by norm_num) (by norm_num), D4.mono (by norm_num) (by norm_num) (by norm_num)⟩

end Mathri.Special.BetaincInv.F64
