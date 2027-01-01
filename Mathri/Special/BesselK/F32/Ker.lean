/-
The binary64 value of the binary32 `k0`, `k1`, `k2`, `k0e` and `k1e` (`valF`) is within `2^-26` relatively of `K_n(x)` or
`e^x·K_n(x)` at every finite `x > 0`, but for the plain functions from 128 on, where it is 0 and `K_n(x)` below `2^-152`
(`val_spec`); so is the same in every rounding mode around a logarithm of the mode (`valM`, `val_specM`).
-/
module

public import Mathri.Special.BesselK.F32.Fn
public import Mathri.Special.BesselK.Spec
public import Mathri.Special.BesselI.F32.Rel
public import Mathri.Special.F32.DirRnd
import Mathri.Special.BesselK.F32.Cert
import Mathri.Special.BesselI.Dev
import Mathri.Exp2.F64.AnyMode.Data
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.BesselK.F32

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.BesselI Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)
open Mathri.Special.F32 (dirM dl dir_pos Rl.dir)

set_option exponentiation.threshold 2000

private theorem rows_ok {n : ℕ} (hn : n ≤ 2) : RowsOK (tb n) 8176 0 48 (lapK n 0) := by
  have h : ∀ k, (fun x => 2 ^ 0 * lapK k 0 x) = lapK k 0 := fun k => funext fun x => by rw [pow_zero, one_mul]
  interval_cases n
  · rw [← h]; exact Cert.rows0
  · rw [← h]; exact Cert.rows1
  · rw [← h]; exact Cert.rows2

private theorem far_ok {n : ℕ} (hn : n ≤ 2) : ∃ E, farOK (fw n) 1 kK (gK' 16 n) E = true := by
  interval_cases n
  · exact ⟨_, Cert.far0⟩
  · exact ⟨_, Cert.far1⟩
  · exact ⟨_, Cert.far2⟩

private theorem small_ok' {n : ℕ} (hn : n ≤ 2) : smOK n Data.wG (aw n) (bw n) Const.G = true := by
  interval_cases n
  · exact Cert.small0
  · exact Cert.small1
  · exact Cert.small2

/-- **The kernel of `e^x·K_n(x)` from `1/2` on**, in any mode. -/
theorem ker_specM (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 2) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a ≤ 2 ^ 128)
    {ux : BitVec 32} (hx1 : ux.toNat < (0x42000000#32).toNat → val a < 32)
    (hx2 : ¬ ux.toNat < (0x42000000#32).toNat → 32 ≤ val a) :
    Rl (kerM m fma n a ux) (lapK n 0 (val a)) (1 / 2 ^ 27 + 1 / 2 ^ 35) ∧ 1 / 2 ^ 131 ≤ lapK n 0 (val a) ∧
      lapK n 0 (val a) ≤ 2 ^ 16 := by
  unfold kerM
  by_cases c : ux.toNat < (0x42000000#32).toNat
  · rw [ite_eq_left c]
    obtain ⟨hy, y0, y1⟩ := rowKM m (rows_ok hn) fa h0 (hx1 c) fma
    exact ⟨hy.mono (le_trans (by positivity) y0) (by norm_num), le_trans (by norm_num) y0, y1⟩
  · rw [ite_eq_right c]
    have ha : 31 ≤ val a := by linarith only [hx2 c]
    have a0 : 0 < val a := by linarith only [ha]
    have r0 : √(val a) ≠ 0 := (Real.sqrt_pos.2 a0).ne'
    obtain ⟨E, hE⟩ := far_ok hn
    obtain ⟨t1, t2⟩ := inv_okM m fa ha h1
    obtain ⟨p1, p2, p3⟩ := farOK_specM m hE fma kK_ok (by norm_num) (by positivity)
      (one_div_le_one_div_of_le (by norm_num) ha) t1 t2 (serK ha hn)
    obtain ⟨d1, d2, d3⟩ := far_divM m fa ha h1 p1 p2 p3
    rw [mul_div_cancel_left₀ _ r0] at d1 d2 d3
    exact ⟨d1.mono (le_trans (by positivity) d2) (by norm_num), d2, d3.trans (by norm_num)⟩

theorem keR_eq (n : ℕ) (x : ℝ) : keR n x = lapK n 0 x := by
  rw [keR, kR_eq_lap, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private theorem exp128 : 1 / 2 ^ 192 ≤ Real.exp (-128) ∧ Real.exp (-128) ≤ 1 / 2 ^ 160 := by
  have a1 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 128
  have a2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 128
  rw [← Real.exp_nat_mul, mul_one] at a1 a2
  rw [Real.exp_neg, ← one_div]
  constructor
  · exact one_div_le_one_div_of_le (Real.exp_pos _) (le_trans (le_of_eq (by norm_num)) (a1.trans (by norm_num)))
  · exact one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num) (a2.trans (le_of_eq (by norm_num))))

/-- From `128` on `K_n` is below half the least subnormal. -/
theorem kR_far {n : ℕ} (hn : n ≤ 2) {x : ℝ} (hx : 128 ≤ x) : 0 ≤ kR n x ∧ kR n x ≤ 1 / 2 ^ 152 := by
  have k : 0 ≤ kR n x := MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  rw [kR_eq_lap] at k ⊢
  have e1 : Real.exp (-x) ≤ 1 / 2 ^ 160 := (Real.exp_le_exp.2 (by linarith only [hx])).trans exp128.2
  have kp := (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 k
  have l := (lapK_le hn (by linarith only [hx] : 1 / 8 ≤ x)).2
  exact ⟨k, (mul_le_mul e1 l kp (by positivity)).trans (by norm_num)⟩

/-- `valF` in the mode `m`, around the logarithm `l` of `a`. -/
noncomputable def valM (m : Mode) (fma sc : Bool) (n : ℕ) (l a : Binary64) (ux : BitVec 32) : Binary64 :=
  if ux.toNat < (0x3f000000#32).toNat then
    let v := smVM m fma n Data.wG (aw n) (bw n) l a
    if sc then mul64M m v (Mathri.Exp.expE T512 m a) else v
  else if sc then kerM m fma n a ux
  else if ux.toNat < (0x43000000#32).toNat then mul64M m (kerM m fma n a ux) (Mathri.Exp.expE T512 m (-a))
  else d64 0

/-- **The value**, in any mode. -/
theorem val_specM (m : Mode) (fma sc : Bool) {n : ℕ} (hn : n ≤ 2) {a l : Binary64}
    (hl : 1 / 2 ^ 150 ≤ val a → val a ≤ 1 / 2 → Fin64 l ∧ |val l - Real.log (val a)| ≤ 1 / 2 ^ 32 * |Real.log (val a)|)
    (fa : Fin64 a) (h0 : 1 / 2 ^ 149 ≤ val a)
    (h1 : val a ≤ 2 ^ 128) {ux : BitVec 32}
    (hx1 : ux.toNat < (0x42000000#32).toNat → val a < 32) (hx2 : ¬ ux.toNat < (0x42000000#32).toNat → 32 ≤ val a)
    (hh1 : ux.toNat < (0x3f000000#32).toNat → val a < 1 / 2) (hh2 : ¬ ux.toNat < (0x3f000000#32).toNat → 1 / 2 ≤ val a)
    (he1 : ux.toNat < (0x43000000#32).toNat → val a < 128) (he2 : ¬ ux.toNat < (0x43000000#32).toNat → 128 ≤ val a) :
    0 ≤ (if sc then keR n else kR n) (val a) ∧
      (Rl (valM m fma sc n l a ux) ((if sc then keR n else kR n) (val a)) (1 / 2 ^ 26) ∨
      (valM m fma sc n l a ux = d64 0 ∧ (if sc then keR n else kR n) (val a) ≤ 1 / 2 ^ 152)) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  unfold valM
  by_cases c : ux.toNat < (0x3f000000#32).toNat
  · rw [ite_eq_left c]
    have h2 := (hh1 c).le
    have h0' : 1 / 2 ^ 150 ≤ val a := le_trans (by norm_num) h0
    have hv := sm_specM m (small_ok' hn) Const.G_ok hn fma fa h0' h2 (hl h0' h2).1 (hl h0' h2).2
    obtain ⟨k0, k1⟩ := sm_size (small_ok' hn) Const.G_ok hn h0' h2
    cases sc with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨by linarith only [k0], .inl (hv.mono (by linarith only [k0]) (by norm_num))⟩
    | true =>
      simp only [ite_true]
      have kp : 0 < kR n (val a) := by linarith only [k0]
      obtain ⟨fe, ee, -⟩ := Mathri.Exp.expE_spec tab512OK m fa (by rw [abs_of_pos a0]; linarith only [h2])
      have e0 : 1 ≤ Real.exp (val a) := Real.one_le_exp a0.le
      have e1 : Real.exp (val a) ≤ 3 :=
        (Real.exp_le_exp.2 (h2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      have q := hv.mulM m (show Rl _ _ (5 / 2 ^ 54) from ⟨fe, ee⟩) (by positivity) (by positivity) (by norm_num) (by norm_num) kp
        (Real.exp_pos _) (le_trans (by norm_num) (mul_le_mul k0 e0 (by norm_num) kp.le))
        ((mul_le_mul k1 e1 (Real.exp_pos _).le (by positivity)).trans (by norm_num))
      rw [mul_comm (kR n (val a))] at q
      have kp2 : 0 ≤ keR n (val a) := mul_nonneg (Real.exp_pos _).le kp.le
      exact ⟨kp2, .inl (q.mono kp2 (by norm_num))⟩
  · rw [ite_eq_right c]
    obtain ⟨k, k0, k1⟩ := ker_specM m fma hn fa (hh2 c) h1 hx1 hx2
    have kp : 0 < lapK n 0 (val a) := lt_of_lt_of_le (by positivity) k0
    cases sc with
    | true =>
      simp only [ite_true]
      rw [keR_eq]
      exact ⟨kp.le, .inl (k.mono kp.le (by norm_num))⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [kR_eq_lap]
      refine ⟨mul_nonneg (Real.exp_pos _).le kp.le, ?_⟩
      by_cases d : ux.toNat < (0x43000000#32).toNat
      · left
        rw [ite_eq_left d]
        have h9 := he1 d
        obtain ⟨fe, ee, -⟩ := Mathri.Exp.expE_spec tab512OK m (neg_fin fa)
          (by rw [val_neg fa, abs_neg, abs_of_pos a0]; linarith only [h9])
        rw [val_neg fa] at ee
        have e0 : 1 / 2 ^ 192 ≤ Real.exp (-val a) := exp128.1.trans (Real.exp_le_exp.2 (by linarith only [h9]))
        have e1 : Real.exp (-val a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [a0])
        have q := k.mulM m (show Rl _ _ (5 / 2 ^ 54) from ⟨fe, ee⟩) (by positivity) (by positivity) (by norm_num) (by norm_num) kp
          (Real.exp_pos _) (le_trans (by norm_num) (mul_le_mul k0 e0 (by positivity) kp.le))
          ((mul_le_mul k1 e1 (Real.exp_pos _).le (by positivity)).trans (by norm_num))
        rw [mul_comm (lapK n 0 (val a))] at q
        exact q.mono (mul_nonneg (Real.exp_pos _).le kp.le) (by norm_num)
      · right
        rw [ite_eq_right d]
        refine ⟨rfl, ?_⟩
        have e1 : Real.exp (-val a) ≤ 1 / 2 ^ 160 := (Real.exp_le_exp.2 (by linarith only [he2 d])).trans exp128.2
        have l := (lapK_le hn (by linarith only [he2 d] : 1 / 8 ≤ val a)).2
        exact (mul_le_mul e1 l kp.le (by positivity)).trans (by norm_num)

/-- `valM` times the factor of the mode. -/
noncomputable def valDM (m : Mode) (fma sc : Bool) (n : ℕ) (l a : Binary64) (ux : BitVec 32) : Binary64 :=
  if ux.toNat < (0x3f000000#32).toNat then
    let v := smVM m fma n Data.wG (aw n) (bw n) l a
    if sc then mul64M m v (mul64M m (Mathri.Exp.expE T512 m a) (dirM m)) else mul64M m v (dirM m)
  else if sc then mul64M m (kerM m fma n a ux) (dirM m)
  else if ux.toNat < (0x43000000#32).toNat then
    mul64M m (mul64M m (kerM m fma n a ux) (dirM m)) (Mathri.Exp.expE T512 m (-a))
  else d64 0

/-- **The value times the factor of the mode**, in any mode. -/
theorem valD_spec (m : Mode) (fma sc : Bool) {n : ℕ} (hn : n ≤ 2) {a l : Binary64}
    (hl : 1 / 2 ^ 150 ≤ val a → val a ≤ 1 / 2 → Fin64 l ∧ |val l - Real.log (val a)| ≤ 1 / 2 ^ 32 * |Real.log (val a)|)
    (fa : Fin64 a) (h0 : 1 / 2 ^ 149 ≤ val a)
    (h1 : val a ≤ 2 ^ 128) {ux : BitVec 32}
    (hx1 : ux.toNat < (0x42000000#32).toNat → val a < 32) (hx2 : ¬ ux.toNat < (0x42000000#32).toNat → 32 ≤ val a)
    (hh1 : ux.toNat < (0x3f000000#32).toNat → val a < 1 / 2) (hh2 : ¬ ux.toNat < (0x3f000000#32).toNat → 1 / 2 ≤ val a)
    (he1 : ux.toNat < (0x43000000#32).toNat → val a < 128) (he2 : ¬ ux.toNat < (0x43000000#32).toNat → 128 ≤ val a) :
    0 ≤ (if sc then keR n else kR n) (val a) ∧
      (Rl (valDM m fma sc n l a ux) ((if sc then keR n else kR n) (val a) * (1 + dl m)) (1 / 2 ^ 26 + 1 / 2 ^ 32) ∨
      (valDM m fma sc n l a ux = d64 0 ∧ (if sc then keR n else kR n) (val a) ≤ 1 / 2 ^ 152)) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨d0, d1⟩ := dir_pos m
  have dp : 0 < 1 + dl m := by linarith only [d0]
  unfold valDM
  by_cases c : ux.toNat < (0x3f000000#32).toNat
  · rw [ite_eq_left c]
    have h2 := (hh1 c).le
    have h0' : 1 / 2 ^ 150 ≤ val a := le_trans (by norm_num) h0
    have hv := sm_specM m (small_ok' hn) Const.G_ok hn fma fa h0' h2 (hl h0' h2).1 (hl h0' h2).2
    obtain ⟨k0, k1⟩ := sm_size (small_ok' hn) Const.G_ok hn h0' h2
    have kp : 0 < kR n (val a) := by linarith only [k0]
    cases sc with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨kp.le, .inl ((Rl.dir m hv (by positivity) (by norm_num) (le_trans (by norm_num) k0)
        (k1.trans (by norm_num))).mono (by positivity) (by norm_num))⟩
    | true =>
      simp only [ite_true]
      obtain ⟨fe, ee, -⟩ := Mathri.Exp.expE_spec tab512OK m fa (by rw [abs_of_pos a0]; linarith only [h2])
      have e0 : 1 ≤ Real.exp (val a) := Real.one_le_exp a0.le
      have e1 : Real.exp (val a) ≤ 3 :=
        (Real.exp_le_exp.2 (h2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      have ed := Rl.dir m (show Rl _ _ (5 / 2 ^ 54) from ⟨fe, ee⟩) (by positivity) (by norm_num)
        (le_trans (by norm_num) e0) (e1.trans (by norm_num))
      have g0 : 1 / 2 ≤ Real.exp (val a) * (1 + dl m) :=
        le_trans (by norm_num) (mul_le_mul e0 d0 (by norm_num) (by linarith only [e0]))
      have g1 : Real.exp (val a) * (1 + dl m) ≤ 6 := (mul_le_mul e1 d1 dp.le (by norm_num)).trans (by norm_num)
      have gp : 0 < Real.exp (val a) * (1 + dl m) := by linarith only [g0]
      have q := hv.mulM m ed (by positivity) (by positivity) (by norm_num) (by norm_num) kp gp
        (le_trans (by norm_num) (mul_le_mul k0 g0 (by norm_num) kp.le))
        ((mul_le_mul k1 g1 gp.le (by positivity)).trans (by norm_num))
      have kp2 : 0 ≤ keR n (val a) := mul_nonneg (Real.exp_pos _).le kp.le
      rw [show kR n (val a) * (Real.exp (val a) * (1 + dl m)) = keR n (val a) * (1 + dl m) by rw [keR]; ring] at q
      exact ⟨kp2, .inl (q.mono (mul_nonneg kp2 dp.le) (by norm_num))⟩
  · rw [ite_eq_right c]
    obtain ⟨k, k0, k1⟩ := ker_specM m fma hn fa (hh2 c) h1 hx1 hx2
    have kp : 0 < lapK n 0 (val a) := lt_of_lt_of_le (by positivity) k0
    have kd := Rl.dir m k (by positivity) (by norm_num) (le_trans (by norm_num) k0) (k1.trans (by norm_num))
    have kdp : 0 < lapK n 0 (val a) * (1 + dl m) := mul_pos kp dp
    cases sc with
    | true =>
      simp only [ite_true]
      rw [keR_eq]
      exact ⟨kp.le, .inl (kd.mono kdp.le (by norm_num))⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [kR_eq_lap]
      refine ⟨mul_nonneg (Real.exp_pos _).le kp.le, ?_⟩
      by_cases d : ux.toNat < (0x43000000#32).toNat
      · left
        rw [ite_eq_left d]
        have h9 := he1 d
        obtain ⟨fe, ee, -⟩ := Mathri.Exp.expE_spec tab512OK m (neg_fin fa)
          (by rw [val_neg fa, abs_neg, abs_of_pos a0]; linarith only [h9])
        rw [val_neg fa] at ee
        have e0 : 1 / 2 ^ 192 ≤ Real.exp (-val a) := exp128.1.trans (Real.exp_le_exp.2 (by linarith only [h9]))
        have e1 : Real.exp (-val a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [a0])
        have q := kd.mulM m (show Rl _ _ (5 / 2 ^ 54) from ⟨fe, ee⟩) (by positivity) (by positivity) (by norm_num)
          (by norm_num) kdp (Real.exp_pos _)
          (le_trans (by norm_num) (mul_le_mul (mul_le_mul k0 d0 (by norm_num) kp.le) e0 (by positivity) kdp.le))
          ((mul_le_mul (mul_le_mul k1 d1 dp.le (by positivity)) e1 (Real.exp_pos _).le (by positivity)).trans (by norm_num))
        rw [show lapK n 0 (val a) * (1 + dl m) * Real.exp (-val a) =
          Real.exp (-val a) * lapK n 0 (val a) * (1 + dl m) by ring] at q
        exact q.mono (mul_nonneg (mul_nonneg (Real.exp_pos _).le kp.le) dp.le) (by norm_num)
      · right
        rw [ite_eq_right d]
        refine ⟨rfl, ?_⟩
        have e1 : Real.exp (-val a) ≤ 1 / 2 ^ 160 := (Real.exp_le_exp.2 (by linarith only [he2 d])).trans exp128.2
        have l := (lapK_le hn (by linarith only [he2 d] : 1 / 8 ≤ val a)).2
        exact (mul_le_mul e1 l kp.le (by positivity)).trans (by norm_num)

/-- **The kernel** in round-to-nearest. -/
theorem ker_spec (fma : Bool) {n : ℕ} (hn : n ≤ 2) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a ≤ 2 ^ 128)
    {ux : BitVec 32} (hx1 : ux.toNat < (0x42000000#32).toNat → val a < 32)
    (hx2 : ¬ ux.toNat < (0x42000000#32).toNat → 32 ≤ val a) :
    Rl (ker fma n a ux) (lapK n 0 (val a)) (1 / 2 ^ 27 + 1 / 2 ^ 35) ∧ 1 / 2 ^ 131 ≤ lapK n 0 (val a) ∧
      lapK n 0 (val a) ≤ 2 ^ 16 := by
  rw [← kerM_nearest]
  exact ker_specM .nearest fma hn fa h0 h1 hx1 hx2

theorem valM_nearest (fma sc : Bool) (n : ℕ) (a : Binary64) (ux : BitVec 32) :
    valM .nearest fma sc n (lg fma a) a ux = valF fma sc n a ux := by
  unfold valM valF
  simp only [smVM_nearest, kerM_nearest]
  rfl

/-- **The value** in round-to-nearest. -/
theorem val_spec (fma sc : Bool) {n : ℕ} (hn : n ≤ 2) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 149 ≤ val a)
    (h1 : val a ≤ 2 ^ 128) {ux : BitVec 32}
    (hx1 : ux.toNat < (0x42000000#32).toNat → val a < 32) (hx2 : ¬ ux.toNat < (0x42000000#32).toNat → 32 ≤ val a)
    (hh1 : ux.toNat < (0x3f000000#32).toNat → val a < 1 / 2) (hh2 : ¬ ux.toNat < (0x3f000000#32).toNat → 1 / 2 ≤ val a)
    (he1 : ux.toNat < (0x43000000#32).toNat → val a < 128) (he2 : ¬ ux.toNat < (0x43000000#32).toNat → 128 ≤ val a) :
    0 ≤ (if sc then keR n else kR n) (val a) ∧
      (Rl (valF fma sc n a ux) ((if sc then keR n else kR n) (val a)) (1 / 2 ^ 26) ∨
      (valF fma sc n a ux = d64 0 ∧ (if sc then keR n else kR n) (val a) ≤ 1 / 2 ^ 152)) := by
  rw [← valM_nearest]
  exact val_specM .nearest fma sc hn (fun h h' => lg_spec fma fa h h') fa h0 h1 hx1 hx2 hh1 hh2 he1 he2

end Mathri.Special.BesselK.F32
