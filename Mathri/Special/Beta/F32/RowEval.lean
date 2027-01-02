/-
The rows of `mathri_betaf_p0` in binary64 (`cellF_ap`): on `0 ≤ y < 63/16` the program's value is within
`2^-40`
of the polynomial of the row `k`, the nearest integer to `8y`, at `y - k/8`.
-/
module

public import Mathri.Special.Beta.F32.Row
public import Mathri.Special.Beta.F32.Cell
public import Mathri.Special.Beta.F32.Err
import Mathri.Special.F64.ShiftIdx
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.Erf.Estrin

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Beta.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Tgamma Mathri.Erf
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The row of `y` -/

private theorem coef_eq {ws : List ℕ} (hl : ws.length = 256) (hw : ∀ w ∈ ws, w < 2 ^ 64) {k j : ℕ}
    (hk : k < 32) (hj : j < 8) :
    coefF ws (BitVec.ofNat 32 (8 * k)) j = f64w (ws.getD (8 * k + j) 0) := by
  have hn : 8 * k + j < ws.length := by omega
  have ei : (BitVec.ofNat 32 (8 * k) + BitVec.ofNat 32 j).toNat % (ws.map (BitVec.ofNat 64)).length =
      8 * k + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, List.length_map, hl]; omega
  unfold coefF
  rw [ei, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hn]
  simp only [Option.map_some, Option.getD_some, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hw _ (List.getElem_mem hn))]

/-- Adding `1.5·2^49` rounds `y` to the nearest `k/8`. -/
private theorem shift_spec {y : Binary64} (fy : Fin64 y) (h0 : 0 ≤ val y) (h1 : val y < 63 / 16) :
    ∃ k : ℕ, k < 32 ∧ y + f64w wShift = f64w (wShift + k) ∧ Fin64 (y + f64w wShift) ∧
      val (y + f64w wShift) = 3 * 2 ^ 48 + k / 8 ∧ |val y - k / 8| ≤ 1 / 16 := by
  have hws : ∀ k < 32, decodes (wShift + k) (3 * 2 ^ 48 + k / 8) = true := by decide +kernel
  have h00 := hws 0 (by norm_num)
  rw [Nat.add_zero, Nat.cast_zero, zero_div, add_zero] at h00
  obtain ⟨fC, vC⟩ := of_decodes h00
  push_cast at vC
  obtain ⟨fz, vz⟩ := add_ok fy fC (by
    rw [vC, abs_of_nonneg (by linarith only [h0])]; norm_num; linarith only [h1])
  rw [vC] at vz
  have hr := abs_sub_round (val y * 8)
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have q0 : 0 ≤ round (val y * 8) := by
    have : (-1 : ℝ) < round (val y * 8) := by linarith only [r2, h0]
    have : (-1 : ℤ) < round (val y * 8) := by exact_mod_cast this
    omega
  have q1 : round (val y * 8) < 32 := by
    have : (round (val y * 8) : ℝ) < 32 := by linarith only [r1, h1]
    exact_mod_cast this
  have e3 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
  have g := onGrid_of_int (3 * 2 ^ 51 + round (val y * 8)) (-3) (by
    rw [abs_of_nonneg (by omega)]; norm_num; omega) (by norm_num)
  have near := round_nearest g (val y + 3 * 2 ^ 48)
  rw [← vz, e3] at near
  have near' : |val (y + f64w wShift) - (val y + 3 * 2 ^ 48)| ≤ 1 / 16 := by
    refine near.trans ?_
    rw [show ((3 * 2 ^ 51 + round (val y * 8) : ℤ) : ℝ) * (1 / 8) - (val y + 3 * 2 ^ 48) =
      -(val y * 8 - round (val y * 8)) / 8 by push_cast; ring, abs_div, abs_neg,
      abs_of_pos (show (0 : ℝ) < 8 by norm_num)]
    linarith only [hr]
  obtain ⟨n1, n2⟩ := abs_le.1 near'
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fz) 49 (by
    rw [show (2 : ℝ) ^ (49 : ℤ) = 2 ^ 49 by norm_num]
    refine le_trans ?_ (le_abs_self _)
    norm_num at n1 ⊢; linarith only [n1, h0])
  rw [show (49 : ℤ) - 52 = -3 by norm_num, e3] at hm
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = m - 3 * 2 ^ 51 := ⟨_, rfl⟩
  have vq : val (y + f64w wShift) = 3 * 2 ^ 48 + (q : ℝ) / 8 := by
    rw [hm, hq]; push_cast; ring
  rw [vq] at n1 n2
  have m0 : 0 ≤ q := by
    have : (-1 : ℝ) < q := by linarith only [n1, h0]
    have : (-1 : ℤ) < q := by exact_mod_cast this
    omega
  have m1 : q < 32 := by
    have : (q : ℝ) < 32 := by linarith only [n2, h1]
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le m0
  have k32 : k < 32 := by omega
  rw [hk] at vq n1 n2
  push_cast at vq n1 n2
  obtain ⟨-, vk⟩ := of_decodes (hws k k32)
  push_cast at vk
  have hv : val (y + f64w wShift) = val (f64w (wShift + k)) := by rw [vk, vq]
  refine ⟨k, k32, Mathri.Special.F64.eq_of_val hv (by rw [vk]; positivity), fz, vq, ?_⟩
  rw [abs_le]; constructor <;> linarith only [n1, n2]

/-! ## Estrin's scheme -/

/-- A node of the scheme: `x` is `h`, `h²` or `h⁴`. -/
private theorem madd_ap (fma : Bool) {X Y Z : Binary64} {x y z f g : ℝ} (hX : Ap X x (1 / 2 ^ 60))
    (hx : |x| ≤ 1 / 16) (hY : Ap Y y f) (hy : |y| ≤ 128) (hf : f ≤ 1 / 2 ^ 40) (hZ : Ap Z z g)
    (hz : |z| ≤ 128) (hg : g ≤ 1 / 2 ^ 40) : Ap (maddF fma X Y Z) (x * y + z) (f / 8 + g + 1 / 2 ^ 44) :=
        by
  have f0 : 0 ≤ f := (abs_nonneg _).trans hY.2
  have g0 : 0 ≤ g := (abs_nonneg _).trans hZ.2
  have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : (2 : ℝ) ^ 10 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hxy : |x * y + z| ≤ 136 := by
    have : |x * y| ≤ 1 / 16 * 128 := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [this, hz])
  have ef : 1 / 2 ^ 60 * f ≤ f / 2 ^ 60 := le_of_eq (by ring)
  have ef0 : 0 ≤ f / 2 ^ 60 := by positivity
  cases fma
  · have m := Ap.mul hX hY hx hy (by
      generalize (2 : ℝ) ^ 1000 = P at big ⊢
      norm_num at hf big ⊢; linarith only [hf, big, f0])
    have a := Ap.add (M := 136) m hZ hxy (by
      generalize (1 : ℝ) / 2 ^ 1000 = β at small ⊢
      generalize (2 : ℝ) ^ 1000 = P at big ⊢
      norm_num at hf hg big small ⊢; linarith only [hf, hg, big, small, f0, g0])
    refine Ap.mono a ?_
    generalize (1 : ℝ) / 2 ^ 1000 = β at small ⊢
    norm_num at hf hg small ⊢
    linarith only [hf, hg, small, f0, g0]
  · have e : |val X * val Y + val Z - (x * y + z)| ≤ 128 / 2 ^ 60 + 1 / 16 * f + f / 2 ^ 60 + g := by
      rw [show val X * val Y + val Z - (x * y + z) = (val X - x) * y + x * (val Y - y) +
        (val X - x) * (val Y - y) + (val Z - z) by ring]
      have k1 : |(val X - x) * y| ≤ 1 / 2 ^ 60 * 128 := by
        rw [abs_mul]; exact mul_le_mul hX.2 hy (abs_nonneg _) (by positivity)
      have k2 : |x * (val Y - y)| ≤ 1 / 16 * f := by
        rw [abs_mul]; exact mul_le_mul hx hY.2 (abs_nonneg _) (by norm_num)
      have k3 : |(val X - x) * (val Y - y)| ≤ 1 / 2 ^ 60 * f := by
        rw [abs_mul]; exact mul_le_mul hX.2 hY.2 (abs_nonneg _) (by positivity)
      have t1 := abs_add_le ((val X - x) * y + x * (val Y - y) + (val X - x) * (val Y - y)) (val Z - z)
      have t2 := abs_add_three ((val X - x) * y) (x * (val Y - y)) ((val X - x) * (val Y - y))
      linarith only [t1, t2, k1, k2, k3, hZ.2, ef]
    have fin := fma_fin hX.1 hY.1 hZ.1 (fin_ap e hxy (by
      have q : f / 2 ^ 60 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hf.trans (by norm_num)
      generalize (2 : ℝ) ^ 1000 = P at big ⊢
      generalize f / 2 ^ 60 = w at ef0 q ⊢
      norm_num at hf hg big ⊢
      linarith only [hf, hg, big, q]))
    refine ⟨fin, ?_⟩
    show |val (ExecFloat.Binary.fma X Y Z) - (x * y + z)| ≤ _
    rw [fma_val fin]
    refine (rn_ap e hxy).trans ?_
    have q : f / 2 ^ 60 ≤ 1 / 2 ^ 100 := by
      rw [div_le_iff₀ (by positivity)]; exact hf.trans (by norm_num)
    generalize f / 2 ^ 60 = w at ef0 q ⊢
    generalize (1 : ℝ) / 2 ^ 1000 = β at small ⊢
    norm_num at hf hg small q ⊢
    linarith only [hf, hg, small, q, f0, g0, ef0]

private theorem est_ap (fma : Bool) {c : ℕ → Binary64} {cs : List ℚ} (hl : cs.length = 8)
    (hc : ∀ j < 8, Fin64 (c j) ∧ val (c j) = (cs.getD j 0 : ℚ) ∧ |((cs.getD j 0 : ℚ) : ℝ)| ≤ 64)
    {h H2 H4 : Binary64} {t : ℝ} (ht : |t| ≤ 1 / 16) (hh : Ap h t (1 / 2 ^ 60))
    (h2 : Ap H2 (t * t) (1 / 2 ^ 60)) (h4 : Ap H4 (t * t * (t * t)) (1 / 2 ^ 60)) :
    Ap (estF fma c h H2 H4) (pv cs t) (1 / 2 ^ 40) := by
  have t2 : |t * t| ≤ 1 / 256 := by
    rw [abs_mul]; exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have t4 : |t * t * (t * t)| ≤ 1 / 16 := by
    rw [abs_mul]; exact (mul_le_mul t2 t2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have node : ∀ {x y z : ℝ} {A B : ℝ}, |x| ≤ A → A ≤ 1 / 16 → |y| ≤ B → |z| ≤ B → B ≤ 68 + 68 / 256 →
      |x * y + z| ≤ B + B / 16 := fun {x y z A B} hx hA hy hz _ => by
    have : |x * y| ≤ 1 / 16 * B := by
      rw [abs_mul]; exact mul_le_mul (hx.trans hA) hy (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [this, hz])
  have leaf : ∀ i < 4, Ap (maddF fma h (c (2 * i + 1)) (c (2 * i)))
      (t * (cs.getD (2 * i + 1) 0 : ℚ) + (cs.getD (2 * i) 0 : ℚ)) (1 / 2 ^ 44) ∧
      |t * (cs.getD (2 * i + 1) 0 : ℚ) + ((cs.getD (2 * i) 0 : ℚ) : ℝ)| ≤ 68 := fun i hi => by
    obtain ⟨f1, v1, b1⟩ := hc (2 * i + 1) (by omega)
    obtain ⟨f0, v0, b0⟩ := hc (2 * i) (by omega)
    have a := madd_ap fma (f := 0) (g := 0) hh ht ⟨f1, by rw [v1, sub_self, abs_zero]⟩
      (b1.trans (by norm_num)) (by positivity) ⟨f0, by rw [v0, sub_self, abs_zero]⟩
      (b0.trans (by norm_num)) (by positivity)
    refine ⟨a.mono (by norm_num), (node (A := 1 / 16) (B := 64) ht le_rfl b1 b0 (by norm_num)).trans
      (by norm_num)⟩
  have l0 := leaf 0 (by norm_num)
  have l1 := leaf 1 (by norm_num)
  have l2 := leaf 2 (by norm_num)
  have l3 := leaf 3 (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd] at l0 l1 l2 l3
  have two : ∀ {P Q : Binary64} {p q : ℝ}, Ap P p (1 / 2 ^ 44) ∧ |p| ≤ 68 → Ap Q q (1 / 2 ^ 44) ∧ |q| ≤
      68 →
      Ap (maddF fma H2 Q P) (t * t * q + p) (1 / 2 ^ 42) ∧ |t * t * q + p| ≤ 68 + 68 / 256 :=
    fun {P Q p q} hp hq => by
    refine ⟨(madd_ap fma h2 (t2.trans (by norm_num)) hq.1 (hq.2.trans (by norm_num)) (by norm_num) hp.1
      (hp.2.trans (by norm_num)) (by norm_num)).mono (by norm_num), ?_⟩
    have : |t * t * q| ≤ 1 / 256 * 68 := by
      rw [abs_mul]; exact mul_le_mul t2 hq.2 (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [this, hp.2])
  have m0 := two l0 l1
  have m1 := two l2 l3
  have top := madd_ap fma h4 t4 m1.1 (m1.2.trans (by norm_num)) (by norm_num) m0.1
    (m0.2.trans (by norm_num)) (by norm_num)
  have e : pv cs t = t * t * (t * t) * (t * t * (t * (cs.getD 7 0 : ℚ) + (cs.getD 6 0 : ℚ)) +
        (t * (cs.getD 5 0 : ℚ) + (cs.getD 4 0 : ℚ))) +
      (t * t * (t * (cs.getD 3 0 : ℚ) + (cs.getD 2 0 : ℚ)) + (t * (cs.getD 1 0 : ℚ) + (cs.getD 0 0 : ℚ)))
          := by
    match cs, hl with
    | [q0, q1, q2, q3, q4, q5, q6, q7], _ =>
      simp only [pv_cons, pv_nil, List.getD_cons_zero, List.getD_cons_succ]
      ring
  rw [e]
  exact top.mono (by norm_num)

/-- **The polynomial of the row of `y`**, `0 ≤ y < 63/16`. -/
theorem cellF_ap (fma : Bool) {ws : List ℕ} (hl : ws.length = 256) (hw : ∀ w ∈ ws, w < 2 ^ 64)
    (hr : ∀ k < 32, rowOK ws k = true) {y : Binary64} (fy : Fin64 y) (h0 : 0 ≤ val y) (h1 : val y < 63 /
        16) :
    ∃ k : ℕ, k < 32 ∧ |val y - k / 8| ≤ 1 / 16 ∧ Ap (cellF fma ws y) (pv (rowQ ws k) (val y - k / 8)) (1
        / 2 ^ 40) := by
  obtain ⟨k, hk, ez, fz, vz, hb⟩ := shift_spec fy h0 h1
  refine ⟨k, hk, hb, ?_⟩
  have h00 : decodes wShift (3 * 2 ^ 48) = true := by decide +kernel
  obtain ⟨fC, vC⟩ := of_decodes h00
  push_cast at vC
  have ei : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y + f64w wShift))).setWidth 32 <<< 3 =
      BitVec.ofNat 32 (8 * k) := by
    rw [ez, toNatBits_ofNatBits64 _ (by unfold wShift; omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    unfold wShift
    omega
  -- the center
  have g8 : OnGrid ((k : ℝ) / 8) := by
    have := onGrid_of_int (k : ℤ) (-3) (by rw [abs_of_nonneg (by omega)]; norm_num; omega) (by norm_num)
    rw [show (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 by norm_num, Int.cast_natCast, mul_one_div] at this
    exact this
  have k8 : (0 : ℝ) ≤ k / 8 := by positivity
  have k4 : (k : ℝ) / 8 ≤ 4 := by
    have : (k : ℝ) ≤ 32 := by exact_mod_cast hk.le
    linarith only [this]
  obtain ⟨fc, vc⟩ := sub_ok fz fC (by
    rw [vz, vC, add_sub_cancel_left, abs_of_nonneg k8]; exact k4.trans (by norm_num))
  rw [vz, vC, add_sub_cancel_left, roundAt_of_onGrid g8] at vc
  have gh : OnGrid (val y - k / 8) := by
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · simpa using onGrid_val fy
    have kr : (1 : ℝ) ≤ k := by exact_mod_cast kp
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    have := sterbenz (onGrid_val fy) g8 (by linarith only [b2, kr]) (by linarith only [b1, kr])
    rw [← this]; exact onGrid_roundAt _
  obtain ⟨fh, vh⟩ := sub_ok fy fc (by
    rw [vc]; exact hb.trans (by norm_num))
  rw [vc, roundAt_of_onGrid gh] at vh
  have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : (2 : ℝ) ^ 10 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  set t : ℝ := val y - k / 8 with et
  have Ah : Ap (y - ((y + f64w wShift) - f64w wShift)) t 0 := ⟨fh, by rw [vh, sub_self, abs_zero]⟩
  have t2 : |t * t| ≤ 1 / 256 := by
    rw [abs_mul]; exact (mul_le_mul hb hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have A2 := Ap.mul Ah Ah hb hb (by
    generalize (2 : ℝ) ^ 1000 = P at big ⊢
    norm_num at big ⊢; linarith only [big])
  have A2' := A2.mono (f := 1 / 2 ^ 60) (by
    generalize (1 : ℝ) / 2 ^ 1000 = β at small ⊢
    norm_num at small ⊢; linarith only [small])
  have A4 := Ap.mul A2' A2' t2 t2 (by
    generalize (2 : ℝ) ^ 1000 = P at big ⊢
    norm_num at big ⊢; linarith only [big])
  have A4' := A4.mono (f := 1 / 2 ^ 60) (by
    generalize (1 : ℝ) / 2 ^ 1000 = β at small ⊢
    norm_num at small ⊢; linarith only [small])
  have hc : ∀ j < 8, Fin64 (coefF ws (BitVec.ofNat 32 (8 * k)) j) ∧
      val (coefF ws (BitVec.ofNat 32 (8 * k)) j) = ((rowQ ws k).getD j 0 : ℚ) ∧
      |(((rowQ ws k).getD j 0 : ℚ) : ℝ)| ≤ 64 := fun j hj => by
    have eq : (rowQ ws k).getD j 0 = dq (ws.getD (8 * k + j) 0) := by
      unfold rowQ
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
    rw [coef_eq hl hw hk hj, eq]
    exact rowOK_spec (hr k hk) hj
  unfold cellF
  simp only [ei]
  exact est_ap fma (by simp [rowQ]) hc hb (Ah.mono (by positivity)) A2' A4'

end Mathri.Special.Beta.F32
