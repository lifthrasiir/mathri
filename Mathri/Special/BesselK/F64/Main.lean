/-
The main paths of the binary64 `K_n` and `e^x·K_n` from the rows, for any table `T` that holds the checked ones (`TabOK`): the
pair of `8·e^x·K_n(x)` (`mainP_spec`), times `e^(-x)` below 745 (`main_spec`, subnormal results included, as `expTimes` rounds
once more where the result is subnormal), and its sum (`rowE_spec`, `farKE_spec`).
-/
module

public import Mathri.Special.BesselK.F64.Fn
public import Mathri.Special.BesselK.F64.Rows
public import Mathri.Special.BesselIn.F64.Scaled
public import Mathri.Special.BesselK.Spec
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Beta.F64
  Mathri.Special.BesselI Mathri.Special.BesselI.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (wOne)
open Mathri.Special.BesselIn.F64 (w58 w500 wm500 k64 kO k0 km500 mul_two sum_scale inv_near val_lt_top)

set_option exponentiation.threshold 2000

/-- What the table of `n` holds. -/
structure TabOK (T : List (BitVec 64)) (n : ℕ) : Prop where
  rows : RowsOK T (bs n) 48 0 (nr n) (kF n)
  far : FarOK T (nr n) (gK' 28 n) qK (1 / 2 ^ 122) (1 / 2 ^ 68)

theorem kc64 : Fin64 (d64 c64) ∧ val (d64 c64) = 2 ^ (64 : ℤ) := k64 _ (q := 2 ^ 64) (by decide +kernel) (by push_cast; norm_num)
theorem km67 : Fin64 (d64 wm67) ∧ val (d64 wm67) = 2 ^ (-67 : ℤ) := k64 _ (q := 1 / 2 ^ 67) (by decide +kernel) (by push_cast; norm_num)
theorem k8th : Fin64 (d64 w8th) ∧ val (d64 w8th) = 2 ^ (-3 : ℤ) := k64 _ (q := 1 / 2 ^ 3) (by decide +kernel) (by push_cast; norm_num)
theorem km253 : Fin64 (d64 wm253) ∧ val (d64 wm253) = 2 ^ (-253 : ℤ) :=
  k64 _ (q := 1 / 2 ^ 253) (by decide +kernel) (by push_cast; norm_num)

/-! ## Sizes -/

/-- `1/(2x) ≤ e^x·K_n(x)`. -/
theorem lapK_ge {n : ℕ} (hn : n ≤ 2) {x : ℝ} (hx : 1 ≤ x) : 1 / (2 * x) ≤ lapK n 0 x := by
  have x0 : 0 < x := by linarith only [hx]
  have h := lapK_rec x0 0
  have h1 := lapK_one x0 0
  have h2 := lapK_two x0 0
  have b := (mul_kR_one_bounds x0).1
  have l1 := lapK_nonneg x0 1
  have l2 := lapK_nonneg x0 2
  have l0 := lapK_nonneg x0 0
  rw [kR_eq_lap, mul_left_comm] at b
  have b' : 1 ≤ x * lapK 1 0 x := le_of_mul_le_mul_left (by rw [mul_one]; exact b) (Real.exp_pos _)
  simp only [zero_add, Nat.cast_zero, mul_zero, one_mul] at h h1 h2
  have k0 : 1 / (2 * x) ≤ lapK 0 0 x := by
    rw [div_le_iff₀ (by linarith only [x0])]
    have a := mul_nonneg x0.le l2
    have c : (2 * x - 1) * lapK 0 1 x ≤ lapK 0 0 x := by linarith only [a, h]
    have d := mul_le_mul_of_nonneg_left c x0.le
    have e := mul_nonneg (by linarith only [hx] : 0 ≤ x - 1) (mul_nonneg x0.le l1)
    rw [h1] at b'
    linarith only [b', d, e]
  interval_cases n
  · exact k0
  · linarith only [k0, h1, l1]
  · linarith only [k0, h2, l1, l2]

theorem base_ok {n : ℕ} (hn : n ≤ 2) : baseOK (bs n) 48 (nr n) = true := by
  interval_cases n <;> decide +kernel

theorem base_hi {n : ℕ} (hn : n ≤ 2) : (dq ((bs n + nr n) * 2 ^ 48) : ℝ) = 32 := by
  have h : dq ((bs n + nr n) * 2 ^ 48) = 32 := by interval_cases n <;> decide +kernel
  exact_mod_cast h

/-- Where the rows start. -/
noncomputable def lo (n : ℕ) : ℝ := if n = 2 then 1 else 1 / 64

theorem base_lo {n : ℕ} (hn : n ≤ 2) : (dq (bs n * 2 ^ 48) : ℝ) = lo n := by
  interval_cases n
  · have h : dq (bs 0 * 2 ^ 48) = 1 / 64 := by decide +kernel
    rw [h]; simp [lo]
  · have h : dq (bs 1 * 2 ^ 48) = 1 / 64 := by decide +kernel
    rw [h]; simp [lo]
  · have h : dq (bs 2 * 2 ^ 48) = 1 := by decide +kernel
    rw [h]; simp [lo]

theorem lo_ge (n : ℕ) : 1 / 64 ≤ lo n := by unfold lo; split_ifs <;> norm_num

variable {T : List (BitVec 64)} {n : ℕ}

/-! ## The pairs -/

/-- Below 32. -/
theorem row_spec (b : Bool) (hn : n ≤ 2) (hT : TabOK T n) {x : Binary64} (fx : Fin64 x) (h0 : lo n ≤ val x) (h1 : val x < 32) :
    let P := dirP b T (ixY 48 (BitVec.ofNat 32 (bs n)) x) x
    Pr P.1 P.2 (2 ^ 3 * lapK n 0 (val x)) (164 / 2 ^ 62) (1 / 2 ^ 9) ∧ 1 / 2 ^ 10 ≤ 2 ^ 3 * lapK n 0 (val x) ∧
      2 ^ 3 * lapK n 0 (val x) ≤ 2 ^ 16 := by
  have x0 : 0 < val x := by linarith only [h0, lo_ge n]
  have h := rowsX b (base_ok hn) hT.rows (fun x _ => kF_pos hn x) fx x0 (by rw [base_lo hn]; exact h0) (by rw [base_hi hn]; exact h1)
  rw [kF_of_pos x0] at h
  exact h

/-- From 32 on, at `A = x·4^(-k)`, `u ≈ 1/x`. -/
theorem farP_spec (b : Bool) (hn : n ≤ 2) (hT : TabOK T n) {A u : Binary64} (fA : Fin64 A) (h0 : 1 ≤ val A) (h1 : val A ≤ 2 ^ 540)
    (fu : Fin64 u) (u0 : val u = 0 ∨ 1 / 2 ^ 59 ≤ val u) (u1 : val u ≤ 1 / 30) {a : ℝ} (ha : 32 ≤ a) (hu : |val u - 1 / a| ≤ 1 / 2 ^ 57) :
    Pr (farV b T (nr n) A (d64 wOne / A) u).1 (farV b T (nr n) A (d64 wOne / A) u).2 (2 ^ 3 * (√a * lapK n 0 a) / √(val A))
        (140 / 2 ^ 62) (1 / 2 ^ 9 + 1 / 2 ^ 44) ∧
      1 / 2 ^ 80 ≤ 2 ^ 3 * (√a * lapK n 0 a) ∧ 2 ^ 3 * (√a * lapK n 0 a) ≤ 2 ^ 20 := by
  have A0 : 0 < val A := by linarith only [h0]
  have a0 : 0 < a := by linarith only [ha]
  have i1 : 1 / val A ≤ 1 := by rw [div_le_one A0]; exact h0
  obtain ⟨fr, vr⟩ := div_ok kO.1 fA A0.ne' (by rw [kO.2, abs_of_pos (by positivity)]; exact i1.trans (by norm_num))
  rw [kO.2] at vr
  exact farV_spec b hT.far κK_ok κK_pos fA h0 h1 fr vr fu u0 u1 (by positivity)
    ((one_div_le_one_div_of_le (by norm_num) ha).trans (by norm_num)) hu (serKF (by linarith only [ha]) hn)
    (mul_pos (by positivity) (mul_pos (Real.sqrt_pos.2 a0) (lapK_pos hn a0)))

/-- What the word of `x` against `32` says. -/
def U32 (u : BitVec 64) (x : ℝ) : Prop := (u.toNat < w32.toNat → x < 32) ∧ (¬ u.toNat < w32.toNat → 32 ≤ x)

/-- **`8·e^x·K_n(x)` below 745.** -/
theorem mainP_spec (b : Bool) (hn : n ≤ 2) (hT : TabOK T n) {x : Binary64} (fx : Fin64 x) (h0 : lo n ≤ val x) (h1 : val x ≤ 745)
    {u : BitVec 64} (hu : U32 u (val x)) :
    Pr (mainP b T n u x).1 (mainP b T n u x).2 (2 ^ 3 * lapK n 0 (val x)) (164 / 2 ^ 62) (1 / 2 ^ 9 + 1 / 2 ^ 44) ∧
      1 / 2 ^ 10 ≤ 2 ^ 3 * lapK n 0 (val x) ∧ 2 ^ 3 * lapK n 0 (val x) ≤ 2 ^ 20 := by
  have x0 : 0 < val x := by linarith only [h0, lo_ge n]
  have P0 := mul_pos (by positivity : (0 : ℝ) < 2 ^ 3) (lapK_pos hn x0)
  unfold mainP
  by_cases h : u.toNat < w32.toNat
  · rw [ite_eq_left h]
    obtain ⟨r, r0, r1⟩ := row_spec b hn hT fx h0 (hu.1 h)
    exact ⟨⟨r.fp, r.fq, r.err, r.lo.trans (mul_le_mul_of_nonneg_right (by norm_num) P0.le)⟩, r0, r1.trans (by norm_num)⟩
  · rw [ite_eq_right h]
    have h2 := hu.2 h
    obtain ⟨fr, r0, r1, r2⟩ := inv_near fx (by linarith only [h2]) (h1.trans (by norm_num))
    obtain ⟨r, w0, w1⟩ := farP_spec b hn hT fx (by linarith only [h2]) (h1.trans (by norm_num)) fr (.inr r0) r1 h2 r2
    have s0 : 0 < √(val x) := Real.sqrt_pos.2 x0
    have s1 : 1 ≤ √(val x) := Real.one_le_sqrt.2 (by linarith only [h2])
    have e : 2 ^ 3 * (√(val x) * lapK n 0 (val x)) / √(val x) = 2 ^ 3 * lapK n 0 (val x) := by field_simp
    have u1 := (div_le_self (le_trans (by positivity) w0) s1).trans w1
    rw [e] at r u1
    refine ⟨⟨r.fp, r.fq, r.err.trans (mul_le_mul_of_nonneg_right (by norm_num) P0.le), r.lo⟩, ?_, u1⟩
    have g := lapK_ge hn (by linarith only [h2] : 1 ≤ val x)
    have g2 : 1 / (2 * 745) ≤ 1 / (2 * val x) := one_div_le_one_div_of_le (by linarith only [x0]) (by linarith only [h1])
    norm_num at g g2 ⊢; linarith only [g, g2]

/-! ## Times `e^(-x)` -/

private theorem scale67 {p : Binary64} (fp : Fin64 p) (h : 1 / 2 ^ 30 ≤ |val p|) :
    Fin64 (p * d64 wm67) ∧ val (p * d64 wm67) = val p * 2 ^ (-67 : ℤ) := by
  have t : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 100 := by
    rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine mul_two fp km67.1 km67.2 (t.trans (le_trans (by norm_num) h)) (t.trans ?_) (by norm_num)
  rw [abs_mul, abs_of_pos (two_zpow_pos _)]
  norm_num at h ⊢; linarith only [h]

/-- **`K_n(x)` below 745**, subnormal results included. -/
theorem main_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) (hn : n ≤ 2) (hT : TabOK T n) {x : Binary64} (fx : Fin64 x) (h0 : lo n ≤ val x)
    (h1 : val x ≤ 745) {u : BitVec 64} (hu : U32 u (val x)) :
    Close64 (expTimes b K (d64 c64) ((mainP b T n u x).1 * d64 wm67) ((mainP b T n u x).2 * d64 wm67) (-x)) (kR n (val x)) 0 := by
  obtain ⟨r, r0, r1⟩ := mainP_spec b hn hT fx h0 h1 hu
  have x0 : 0 < val x := by linarith only [h0, lo_ge n]
  have l1 := Mathri.Real.log2_gt
  have l2 := Mathri.Real.log2_lt
  set p := (mainP b T n u x).1
  set q := (mainP b T n u x).2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = 2 ^ 3 * lapK n 0 (val x) := ⟨_, rfl⟩
  have eK : Φ * 2 ^ (-67 : ℤ) * Real.exp (-val x) * 2 ^ (64 : ℤ) = kR n (val x) := by
    rw [kR_eq_lap, hΦ, show (2 : ℝ) ^ (-67 : ℤ) = 1 / 2 ^ 3 / 2 ^ (64 : ℤ) by norm_num]; field_simp
  rw [← hΦ] at r r0 r1
  clear_value p q
  have e1 := abs_le.1 r.err
  have e2 := abs_le.1 r.lo
  have p1 : Φ / 2 ≤ val p := by norm_num at e1 e2 ⊢; linarith only [e1.1, e2.2, r0]
  obtain ⟨fp, vp⟩ := scale67 r.fp (by rw [abs_of_nonneg (by norm_num at r0; linarith only [p1, r0])]; norm_num at r0 ⊢; linarith only [p1, r0])
  obtain ⟨fq, -, eq⟩ := op_mul r.fq km67.1 (by
    rw [km67.2, abs_mul, abs_of_pos (two_zpow_pos _)]
    have big : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    refine le_trans ?_ big
    have := r.lo
    norm_num at this r1 r0 ⊢; linarith only [this, r1, r0])
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  rw [km67.2, abs_mul, abs_of_pos (two_zpow_pos _)] at eq
  have lq := r.lo
  have eqb := abs_le.1 eq
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  have z67 : (2 : ℝ) ^ (-67 : ℤ) = 1 / 2 ^ 67 := by norm_num
  have g := expTimes_spec b hK kc64.1 kc64.2 (by norm_num) fp fq (neg_fin fx) (Φ := Φ * 2 ^ (-67 : ℤ))
    (by rw [val_neg fx]; linarith only [h1, l1]) (by rw [val_neg fx]; linarith only [x0, l1])
    (by rw [val_neg fx]; push_cast; linarith only [h1, l1]) (by rw [val_neg fx]; push_cast; linarith only [x0, l1, l2])
    (by rw [z67]; norm_num at r0 ⊢; linarith only [r0]) (by rw [z67]; norm_num at r1 ⊢; linarith only [r1])
    (by
      rw [vp, abs_le]
      rw [z67] at eqb ⊢
      norm_num at e1 eqb lq ti r0 ⊢
      constructor <;> linarith only [e1.1, e1.2, eqb.1, eqb.2, lq, ti, r0])
    (by
      have := abs_le_of_sub eq
      rw [abs_mul, abs_of_pos (two_zpow_pos _)] at this
      rw [z67] at this ⊢
      norm_num at this lq ti r0 ⊢
      linarith only [this, lq, ti, r0])
  rwa [val_neg fx, eK] at g

/-! ## `e^x·K_n(x)` -/

/-- Below 32. -/
theorem rowE_spec (b : Bool) (hn : n ≤ 2) (hT : TabOK T n) {x : Binary64} (fx : Fin64 x) (h0 : lo n ≤ val x) (h1 : val x < 32) :
    let P := dirP b T (ixY 48 (BitVec.ofNat 32 (bs n)) x) x
    Close64 ((P.1 + P.2) * d64 w8th) (lapK n 0 (val x)) 0 := by
  intro P
  obtain ⟨r, r0, r1⟩ := row_spec b hn hT fx h0 h1
  have g := sum_scale r (by norm_num) (le_trans (one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)) r0) (r1.trans (by norm_num))
    k8th.1 k8th.2
  rwa [show 2 ^ 3 * lapK n 0 (val x) * 2 ^ (-3 : ℤ) = lapK n 0 (val x) by norm_num; ring] at g

/-- What the words of `x` against `2^58` and `2^500` say. -/
def WordOK (u : BitVec 64) (a : ℝ) : Prop :=
  (u.toNat < w58.toNat → a ≤ 2 ^ 58) ∧ (¬ u.toNat < w58.toNat → 2 ^ 58 ≤ a) ∧ (u.toNat < w500.toNat → a ≤ 2 ^ 500) ∧
    (¬ u.toNat < w500.toNat → 2 ^ 500 ≤ a)

/-- **From 32 on.** -/
theorem farKE_spec (b : Bool) (hn : n ≤ 2) (hT : TabOK T n) {a : Binary64} (fa : Fin64 a) (h0 : 32 ≤ val a) {u : BitVec 64}
    (hu : WordOK u (val a)) : Close64 (farKE b T n u a) (lapK n 0 (val a)) 0 := by
  obtain ⟨u1, u2, u3, u4⟩ := hu
  have a0 : 0 < val a := by linarith only [h0]
  have hc : w58.toNat < w500.toNat := by decide
  unfold farKE
  dsimp only
  have fin : ∀ {A t C : Binary64} {k : ℤ} {m : ℕ}, Fin64 A → 1 ≤ val A → val A ≤ 2 ^ 540 → val a = val A * (2 ^ m) ^ 2 →
      Fin64 t → (val t = 0 ∨ 1 / 2 ^ 59 ≤ val t) → val t ≤ 1 / 30 → |val t - 1 / val a| ≤ 1 / 2 ^ 57 → Fin64 C → val C = 2 ^ k →
      2 ^ 3 * (2 : ℝ) ^ m * 2 ^ k = 1 →
      Close64 (((farV b T (nr n) A (d64 wOne / A) t).1 + (farV b T (nr n) A (d64 wOne / A) t).2) * C) (lapK n 0 (val a)) 0 := by
    intro A t C k m fA A0 A1 hA ft t0 t1 t2 fC vC hk
    obtain ⟨h, w0, w1⟩ := farP_spec b hn hT fA A0 A1 ft t0 t1 h0 t2
    have s0 : 0 < √(val A) := Real.sqrt_pos.2 (by linarith only [A0])
    have s1 : 1 ≤ √(val A) := Real.one_le_sqrt.2 A0
    have s2 : √(val A) ≤ 2 ^ 270 := Real.sqrt_le_iff.2 ⟨by positivity, A1.trans (le_of_eq (by rw [← pow_mul]))⟩
    have e : √(val a) = √(val A) * 2 ^ m := by rw [hA, Real.sqrt_mul (by linarith only [A0]), Real.sqrt_sq (by positivity)]
    have r := sum_scale h (by norm_num) (by
      rw [le_div_iff₀ s0]
      exact (mul_le_mul_of_nonneg_left s2 (by positivity)).trans (le_trans (by norm_num) w0))
      ((div_le_self (le_trans (by positivity) w0) s1).trans w1) fC vC
    have e2 : 2 ^ 3 * (√(val a) * lapK n 0 (val a)) / √(val A) * 2 ^ k = lapK n 0 (val a) := by
      rw [e]
      calc _ = 2 ^ 3 * 2 ^ m * 2 ^ k * lapK n 0 (val a) * (√(val A) / √(val A)) := by ring
        _ = _ := by rw [hk, div_self s0.ne', one_mul, mul_one]
    rwa [e2] at r
  have i0 : 0 < 1 / val a := by positivity
  have zero : ¬ u.toNat < w58.toNat → |val (d64 0) - 1 / val a| ≤ 1 / 2 ^ 57 := fun h => by
    rw [k0.2, zero_sub, abs_neg, abs_of_pos i0]
    exact (one_div_le_one_div_of_le (by positivity) (u2 h)).trans (by norm_num)
  by_cases h5 : u.toNat < w500.toNat
  · rw [ite_eq_left h5, ite_eq_left h5]
    have ha5 : val a ≤ 2 ^ 540 := (u3 h5).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    by_cases h58 : u.toNat < w58.toNat
    · rw [ite_eq_left h58]
      obtain ⟨f, r0, r1, r2⟩ := inv_near fa (by linarith only [h0]) (u1 h58)
      exact fin (m := 0) fa (by linarith only [h0]) ha5 (by rw [pow_zero, one_pow, mul_one]) f (.inr r0) r1 r2 k8th.1 k8th.2 (by norm_num)
    · rw [ite_eq_right h58]
      exact fin (m := 0) fa (by linarith only [h0]) ha5 (by rw [pow_zero, one_pow, mul_one]) k0.1 (.inl k0.2) (by rw [k0.2]; norm_num)
        (zero h58) k8th.1 k8th.2 (by norm_num)
  · have h58 : ¬ u.toNat < w58.toNat := fun h => h5 (h.trans hc)
    rw [ite_eq_right h5, ite_eq_right h5, ite_eq_right h58]
    have hb := u4 h5
    have hm := val_lt_top fa
    rw [abs_of_pos a0] at hm
    have p5 : (0 : ℝ) < 2 ^ 500 := by positivity
    have ez : (2 : ℝ) ^ (-500 : ℤ) = 1 / 2 ^ 500 := by rw [zpow_neg, one_div]; norm_cast
    have l1 : 1 ≤ val a * 2 ^ (-500 : ℤ) := by rw [ez, mul_one_div, le_div_iff₀ p5, one_mul]; exact hb
    have one : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨fA, vA⟩ := mul_two fa km500.1 km500.2 (by rw [abs_of_pos a0]; exact one.trans (by linarith only [h0]))
      (by rw [abs_of_pos (mul_pos a0 (two_zpow_pos _))]; exact one.trans l1) (by norm_num)
    refine fin (m := 250) fA (by rw [vA]; exact l1) ?_ ?_ k0.1 (.inl k0.2) (by rw [k0.2]; norm_num) (zero h58) km253.1 km253.2 ?_
    · rw [vA, ez, mul_one_div, div_le_iff₀ p5, ← pow_add]
      refine hm.le.trans ?_
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · rw [vA, ez, ← pow_mul]; field_simp
    · rw [show (-253 : ℤ) = -((3 + 250 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_add]; field_simp

end Mathri.Special.BesselK.F64
