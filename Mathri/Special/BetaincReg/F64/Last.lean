/-
The last step of the binary64 `betainc_reg`: `V` or `1 - V` from the kernel's `(h + l)·2^(k - 2048)`, rounded once, or twice for a subnormal result
(`last_spec`), and then divided by `2^300` where one parameter was scaled (`post_spec`): 8 ulp from 7 units of `2^-53` before it.
-/
module

public import Mathri.Special.BetaincReg.F64.KerC
public import Mathri.Special.BetaincReg.F64.KerD
import Mathri.Special.F64.NearU
import Mathri.Special.F64.RootScale
import Mathri.F64.Ovf
import Mathri.Erfc.F64.Fin
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `V`, or `1 - V` for `cm`. -/
def lastF (cm : Bool) (h l : Binary64) (k : BitVec 64) : Binary64 :=
  if cm then
    let o := t2s (d64 0x3ff0000000000000) (-scD k h)
    o.1 + (o.2 - scD k l)
  else scD k (h + l)

/-- What a kernel gives for the result `V`: `V` itself, or `1 - V` for `cm`. -/
def Own (cm : Bool) (r : KR) (V : ℝ) : Prop :=
  ∃ K : ℤ, (r.2.2.1.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1010 ∧ Fin64 r.1 ∧ Fin64 r.2.1 ∧ |val r.2.1| ≤ |val r.1| / 2 ^ 50 ∧ Hb K (val r.1) ∧
    (cm = false → |(val r.1 + val r.2.1) * 2 ^ K - V| ≤ 699 / 100 / 2 ^ 53 * V + 1 / 2 ^ 1480) ∧
    (cm = true → 1 / 2 ^ 42 ≤ V ∧ |(val r.1 + val r.2.1) * 2 ^ K - (1 - V)| ≤ 71 / 10 / 2 ^ 53 * V + 1 / 2 ^ 1480 ∧
      (|(val r.1 + val r.2.1) * 2 ^ K - (1 - V)| ≤ 699 / 100 / 2 ^ 53 * V + 1 / 2 ^ 1480 ∨ 1 / 3 ≤ V ∧ V ≤ 99 / 200))

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem mulE {v s : Binary64} {e : ℤ} (fv : Fin64 v) (fs : Fin64 s) (vs : val s = 2 ^ e) (h : |val v * 2 ^ e| ≤ 2 ^ 1000) :
    Fin64 (v * s) ∧ |val (v * s) - val v * 2 ^ e| ≤ 1 / 2 ^ 1074 ∧ (0 ≤ e ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ e| → val (v * s) = val v * 2 ^ e) := by
  have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have o := op_mul fv fs (by rw [vs]; exact h)
  have ex : 0 ≤ e ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ e| → val (v * s) = val v * 2 ^ e := fun c => by
    rw [o.2.1, vs]
    by_cases z : 0 ≤ e
    · exact roundAt_of_onGrid (Mathri.Special.RootFaithful.onGrid_scale_up (onGrid_val fv) z)
    · have c := c.resolve_left z
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v| := by
        have k : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have := mul_le_mul_of_nonneg_left k (abs_nonneg (val v))
        have a : |val v * 2 ^ e| = |val v| * 2 ^ e := by rw [abs_mul, abs_of_pos p]
        rw [a] at c; linarith only [c, this]
      exact roundAt_of_onGrid (Mathri.Erfc.onGrid_scale (onGrid_val fv) e this c)
  refine ⟨o.1, ?_, ex⟩
  by_cases c : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ e|
  · rw [ex (Or.inr c), sub_self, abs_zero]; positivity
  · rw [o.2.1, vs]
    have r := roundAt_err (val v * 2 ^ e)
    have u' : u = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
    have e' : η = 1 / 2 ^ 1075 := by unfold η; norm_num
    have q : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
    rw [q] at c
    rw [u', e'] at r
    have t : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1022) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 1074 := by norm_num
    linarith only [r, t, not_le.1 c]

/-- **A scaling**: exact for a normal result. -/
theorem scD_ex {k : BitVec 64} {K : ℤ} {v : Binary64} (hk : (k.toNat : ℤ) = K + 2048) (k0 : -1902 ≤ K) (k1 : K ≤ 1010) (fv : Fin64 v) (hv : |val v * 2 ^ K| ≤ 2) :
    Fin64 (scD k v) ∧ |val (scD k v) - val v * 2 ^ K| ≤ 1 / 2 ^ 1073 ∧ ((2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ K| → val (scD k v) = val v * 2 ^ K) := by
  have s1 : (k >>> 1).toNat = k.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have t1 : (((k >>> 1) + 1024#64).toNat : ℤ) = ((k.toNat / 2 : ℕ) : ℤ) - 1024 + 2048 := by
    rw [BitVec.toNat_add, s1, show (1024#64).toNat = 1024 from rfl]; omega
  have t2 : ((k - (k >>> 1) + 1024#64).toNat : ℤ) = ((k.toNat - k.toNat / 2 : ℕ) : ℤ) - 1024 + 2048 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, s1, show (1024#64).toNat = 1024 from rfl]; omega
  obtain ⟨f1, v1⟩ := smP2_ok t1 (by omega) (by omega)
  obtain ⟨f2, v2⟩ := smP2_ok t2 (by omega) (by omega)
  obtain ⟨e1, h1⟩ : ∃ e1 : ℤ, e1 = ((k.toNat / 2 : ℕ) : ℤ) - 1024 := ⟨_, rfl⟩
  obtain ⟨e2, h2⟩ : ∃ e2 : ℤ, e2 = ((k.toNat - k.toNat / 2 : ℕ) : ℤ) - 1024 := ⟨_, rfl⟩
  rw [← h1] at v1
  rw [← h2] at v2
  have es : e1 + e2 = K := by omega
  have e2l : -951 ≤ e2 := by omega
  have q2 : (0 : ℝ) < 2 ^ e2 := zpow_pos (by norm_num) _
  have spl : val v * 2 ^ e1 * 2 ^ e2 = val v * 2 ^ K := by rw [mul_assoc, ← zpow_add₀ (by norm_num), es]
  have a1 : |val v * 2 ^ e1| ≤ 2 ^ 952 := by
    have p : (2 : ℝ) ^ (-951 : ℤ) ≤ 2 ^ e2 := zpow_le_zpow_right₀ (by norm_num) e2l
    rw [← spl, abs_mul, abs_of_pos q2] at hv
    have := mul_le_mul_of_nonneg_left p (abs_nonneg (val v * 2 ^ e1))
    have e : (2 : ℝ) ^ (-951 : ℤ) = 1 / 2 ^ 951 := by norm_num
    rw [e, mul_one_div] at this
    have := (div_le_iff₀ (by positivity)).1 (this.trans hv)
    exact this.trans (by norm_num)
  obtain ⟨g1, w1, x1⟩ := mulE fv f1 v1 (a1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  by_cases c : 0 ≤ e1
  · -- exact all through
    have w := x1 (Or.inl c)
    obtain ⟨g2, w2, x2⟩ := mulE g1 f2 v2 (by rw [w, spl]; exact hv.trans (by norm_num))
    have := x2 (Or.inl (by omega))
    rw [w, spl] at this
    change Fin64 (scD k v) at g2
    change val (scD k v) = _ at this
    exact ⟨g2, by rw [this, sub_self, abs_zero]; positivity, fun _ => this⟩
  · have e20 : (2 : ℝ) ^ e2 ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have w3 : |(val (v * smP2 ((k >>> 1) + 1024#64)) - val v * 2 ^ e1) * 2 ^ e2| ≤ 1 / 2 ^ 1074 := by
      rw [abs_mul, abs_of_pos q2]
      exact (mul_le_mul w1 e20 q2.le (by positivity)).trans (by rw [mul_one])
    rw [sub_mul, spl] at w3
    obtain ⟨g2, w2, x2⟩ := mulE g1 f2 v2 (by
      have := T w3 hv
      rw [sub_add_cancel] at this
      exact this.trans (by norm_num))
    refine ⟨g2, ?_, fun h => ?_⟩
    · have := T w2 w3
      rw [sub_add_sub_cancel] at this
      exact this.trans (by norm_num)
    · have k : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ e1| := by
        rw [← spl, abs_mul, abs_of_pos q2] at h
        exact h.trans (mul_le_of_le_one_right (abs_nonneg _) e20)
      have w := x1 (Or.inr k)
      have := x2 (Or.inr (by rw [w, spl]; exact h))
      rw [w, spl] at this
      exact this

/-! ## The bounds in ulps -/

private theorem uV (V : ℝ) (V0 : 0 ≤ V) : V / 2 ^ 53 ≤ ulp V := by
  have := ulp_ge V
  rw [abs_of_nonneg V0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this]

private theorem u74 (V : ℝ) : 1 / 2 ^ 1074 ≤ ulp V := by
  have := ulp64_ge_min V
  rwa [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at this

private theorem half (z : ℝ) : |Model.roundAt fmt z - z| ≤ ulp z / 2 := Model.abs_roundAt_sub_le fmt z

private theorem rn7 {z V : ℝ} (V0 : 1 / 2 ^ 1030 ≤ V) (h : |z - V| ≤ 6999 / 1000 / 2 ^ 53 * V + 1 / 2 ^ 1480) : |Model.roundAt fmt z - V| ≤ 8 * ulp V := by
  have Vp : 0 < V := lt_of_lt_of_le (by positivity) V0
  have hs : (1 : ℝ) / 2 ^ 1480 ≤ 1 / 1000 * (1 / 2 ^ 1074) := by norm_num
  have hs2 : (1 : ℝ) / 2 ^ 1480 ≤ 1 / 1000 * (1 / 2 ^ 1030) := by norm_num
  have h2 := abs_le.1 h
  have a := ulp_le_two (a := z) (b := V) (by rw [abs_of_pos Vp, abs_le]; constructor <;> linarith only [h2.1, h2.2, Vp, hs2, V0])
  have t := T (half z) h
  rw [sub_add_sub_cancel] at t
  linarith only [t, a, uV V Vp.le, u74 V, hs]

private theorem rn_half {z V : ℝ} (V0 : 1 / 3 ≤ V) (V1 : V ≤ 99 / 200) (h : |z - V| ≤ 72 / 10 / 2 ^ 53 * V) : |Model.roundAt fmt z - V| ≤ 8 * ulp V := by
  have h2 := abs_le.1 h
  have u1 : ulp z ≤ 2 ^ (-1 - 53 : ℤ) := ulp_le_of_lt (by intro c; rw [c] at h2; linarith only [h2.1, V0]) (by norm_num) (by
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_lt]; constructor <;> linarith only [h2.1, h2.2, V0, V1])
  have u2 : (2 : ℝ) ^ (-2 - 52 : ℤ) ≤ ulp V := ulp_ge_pow (by rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num, abs_of_nonneg (by linarith only [V0])]; linarith only [V0])
  have e1 : (2 : ℝ) ^ (-1 - 53 : ℤ) = 1 / 2 / 2 ^ 53 := by norm_num
  have e2 : (2 : ℝ) ^ (-2 - 52 : ℤ) = 1 / 2 / 2 ^ 53 := by norm_num
  rw [e1] at u1
  rw [e2] at u2
  have t := T (half z) h
  rw [sub_add_sub_cancel] at t
  linarith only [t, u1, u2, V1]

/-- What the last step gives, for the result and for what is made of it. -/
def Near8 (o : Binary64) (V : ℝ) : Prop := Fin64 o ∧ |val o - V| ≤ 86 / 10 / 2 ^ 53 * V + 1 / 2 ^ 1072 ∧ |val o - V| ≤ 8 * ulp V

private theorem low8 {z V : ℝ} (V1 : V ≤ (1 + 1 / 2 ^ 40) / 2 ^ 1022) (h : |z - V| ≤ 86 / 10 / 2 ^ 53 * V + 3 / 2 ^ 1074) : |z - V| ≤ 8 * ulp V := by
  have := mul_le_mul_of_nonneg_left V1 (by norm_num : (0 : ℝ) ≤ 86 / 10 / 2 ^ 53)
  linarith only [h, this, u74 V, (by norm_num : (86 : ℝ) / 10 / 2 ^ 53 * ((1 + 1 / 2 ^ 40) / 2 ^ 1022) + 3 / 2 ^ 1074 ≤ 8 * (1 / 2 ^ 1074))]

private theorem last0 {r : KR} {V : ℝ} (h : Own false r V) (V0 : 0 ≤ V) (V1 : V ≤ 3 / 2) : Near8 (lastF false r.1 r.2.1 r.2.2.1) V := by
  obtain ⟨K, hk, k0, k1, fh, fl, sh, ⟨big, -⟩, d, -⟩ := h
  have d := d rfl
  have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have e80 : (1 : ℝ) / 2 ^ 1480 ≤ 1 / 1000 * (1 / 2 ^ 1074) := by norm_num
  have p74 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have e73 : (1 : ℝ) / 2 ^ 1073 = 2 * (1 / 2 ^ 1074) := by norm_num
  have e72 : (1 : ℝ) / 2 ^ 1072 = 4 * (1 / 2 ^ 1074) := by norm_num
  have e22 : (1 : ℝ) / 2 ^ 1022 = 2 ^ 52 * (1 / 2 ^ 1074) := by norm_num
  have am : ∀ x : ℝ, |x| * 2 ^ K = |x * 2 ^ K| := fun x => by rw [abs_mul, abs_of_pos K0]
  obtain ⟨f, vR, -, eR⟩ := add_rel fh fl (by
    have := T big (sh.trans (div_le_div_of_nonneg_right big (by positivity)))
    exact this.trans (by norm_num))
  change Near8 (scD r.2.2.1 (r.1 + r.2.1)) V
  generalize r.1 + r.2.1 = R at *
  obtain ⟨S, hS⟩ : ∃ S, S = val r.1 + val r.2.1 := ⟨_, rfl⟩
  have small : |S| < 2 ^ (-1021 : ℤ) → val R = S := fun c => by
    rw [vR, hS]; rw [hS] at c; exact roundAt_of_onGrid (onGrid_add_small (onGrid_val fh) (onGrid_val fl) c)
  rw [← hS] at vR eR d
  have d2 := abs_le.1 d
  have zz : |S * 2 ^ K| ≤ (1 + 1 / 2 ^ 49) * V + 1 / 2 ^ 1480 := by rw [abs_le]; constructor <;> linarith only [d2.1, d2.2, V0]
  have eR' : |val R * 2 ^ K - S * 2 ^ K| ≤ 9 / 8 / 2 ^ 53 * ((1 + 1 / 2 ^ 49) * V + 1 / 2 ^ 1480) := by
    rw [← sub_mul, abs_mul, abs_of_pos K0]
    have := mul_le_mul_of_nonneg_right eR K0.le
    rw [mul_assoc, am S] at this
    exact this.trans (mul_le_mul_of_nonneg_left zz (by norm_num))
  have t := T eR' d
  rw [sub_add_sub_cancel] at t
  have t2 := abs_le.1 t
  have t' : |val R * 2 ^ K - V| ≤ 85 / 10 / 2 ^ 53 * V + 2 * (1 / 2 ^ 1480) := t.trans (by linarith only [V0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1480)])
  have t3 := abs_le.1 t'
  obtain ⟨g, w, ex⟩ := scD_ex hk k0 k1 f (by rw [abs_le]; constructor <;> linarith only [t3.1, t3.2, V0, V1, (by norm_num : (1 : ℝ) / 2 ^ 1480 ≤ 1 / 100)])
  have B := T w t'
  rw [sub_add_sub_cancel] at B
  refine ⟨g, B.trans (by linarith only [V0, e80, p74, e73, e72]), ?_⟩
  by_cases c : V ≤ (1 + 1 / 2 ^ 40) / 2 ^ 1022
  · exact low8 c (B.trans (by linarith only [V0, e80, p74, e73]))
  · have c := not_le.1 c
    have q : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
    have Vp : 0 < V := lt_trans (by positivity) c
    have c' : 1 / 2 ^ 1022 + 1 / 2 ^ 1062 ≤ V := by
      refine le_trans (le_of_eq ?_) c.le; norm_num
    have e62 : (1 : ℝ) / 2 ^ 1062 = 4096 * (1 / 2 ^ 1074) := by norm_num
    rw [ex (by rw [q]; refine le_trans ?_ (le_abs_self _); linarith only [t3.1, c', e62, e22, e80, p74])]
    by_cases s : |S| < 2 ^ (-1021 : ℤ)
    · rw [small s]
      exact d.trans (by linarith only [uV V V0, u74 V, e80])
    · -- the units scale
      have s := not_lt.1 s
      have q1 : (2 : ℝ) ^ (-1021 : ℤ) = 2 * (1 / 2 ^ 1022) := by norm_num
      rw [q1] at s
      obtain ⟨W, hW⟩ : ∃ W, W = V * 2 ^ (-K) := ⟨_, rfl⟩
      have WK : W * 2 ^ K = V := by rw [hW, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
      have W0 : 0 < W := by rw [hW]; positivity
      have SW : |S| ≤ 2 * W := by
        refine le_of_mul_le_mul_right ?_ K0
        rw [mul_assoc, WK, am]
        linarith only [zz, c', e22, e62, e80, p74]
      have uW : ulp V = ulp W * 2 ^ K := by
        rw [← WK]
        exact ulp_mul_two_zpow K (by rw [abs_of_pos W0, q]; linarith only [s, SW]) (by rw [WK, abs_of_pos Vp, q]; linarith only [c', e62, p74])
      have r1 : |val R - S| ≤ ulp W := by
        rw [vR]; have := ulp_le_two (a := S) (b := W) (by rw [abs_of_pos W0]; exact SW)
        linarith only [half S, this]
      have r2 := mul_le_mul_of_nonneg_right r1 K0.le
      rw [← uW, am, sub_mul] at r2
      have := T r2 d
      rw [sub_add_sub_cancel] at this
      linarith only [this, uV V V0, u74 V, e80]

private theorem last1 {r : KR} {V : ℝ} (h : Own true r V) (V1 : V ≤ 3 / 2) : Near8 (lastF true r.1 r.2.1 r.2.2.1) V := by
  obtain ⟨K, hk, k0, k1, fh, fl, sh, ⟨big, -⟩, -, d⟩ := h
  obtain ⟨V0, d, o⟩ := d rfl
  have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have Vp : 0 < V := lt_of_lt_of_le (by positivity) V0
  have e80 : (1 : ℝ) / 2 ^ 1480 ≤ 1 / 2 ^ 1072 := by norm_num
  have e73 : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 1072 := by norm_num
  have e72 : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 53 * (1 / 2 ^ 42)) := by norm_num
  have p72 : (0 : ℝ) < 1 / 2 ^ 1072 := by positivity
  obtain ⟨H, hH⟩ : ∃ H, H = val r.1 * 2 ^ K := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = val r.2.1 * 2 ^ K := ⟨_, rfl⟩
  have sL : |L| ≤ |H| / 2 ^ 50 := by
    rw [hL, hH, abs_mul, abs_mul, abs_of_pos K0]
    have := mul_le_mul_of_nonneg_right sh K0.le
    linarith only [this]
  rw [add_mul, ← hH, ← hL] at d o
  have d2 := abs_le.1 d
  have aH : |H| ≤ 1 + 1 / 2 ^ 40 := by
    have := abs_le.1 sL
    rw [abs_le]
    rcases le_total 0 H with c | c
    · rw [abs_of_nonneg c] at this
      constructor <;> linarith only [this.1, this.2, d2.1, d2.2, c, Vp, V1, e80, (by norm_num : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 60)]
    · rw [abs_of_nonpos c] at this
      constructor <;> linarith only [this.1, this.2, d2.1, d2.2, c, Vp, V1, e80, (by norm_num : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 60)]
  have aL : |L| ≤ 101 / 100 / 2 ^ 50 := sL.trans (by linarith only [aH])
  obtain ⟨fh', wh, -⟩ := scD_ex hk k0 k1 fh (by rw [← hH]; linarith only [aH])
  obtain ⟨fl', wl, -⟩ := scD_ex hk k0 k1 fl (by rw [← hL]; linarith only [aL])
  rw [← hH] at wh
  rw [← hL] at wl
  obtain ⟨fo, vo⟩ := d64_one
  have fn := neg_fin fh'
  change Near8 ((t2s (d64 0x3ff0000000000000) (-scD r.2.2.1 r.1)).1 + ((t2s (d64 0x3ff0000000000000) (-scD r.2.2.1 r.1)).2 - scD r.2.2.1 r.2.1)) V
  have vn : val (-scD r.2.2.1 r.1) = -val (scD r.2.2.1 r.1) := val_neg fh'
  generalize scD r.2.2.1 r.1 = h' at *
  generalize scD r.2.2.1 r.2.1 = l' at *
  have ah := T wh aH
  rw [sub_add_cancel] at ah
  have al := T wl aL
  rw [sub_add_cancel] at al
  have b72 : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 1000 / 2 ^ 50 := by norm_num
  have b900 : (4 : ℝ) ≤ 2 ^ 899 := le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have p900 : (2 : ℝ) ^ 899 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p1000 : (2 : ℝ) ^ 899 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2, v1, s⟩ := t2s_spec fo fn (by rw [vo, abs_one]; linarith only [b900, p900]) (by rw [vn, abs_neg]; linarith only [b900, p900, ah, e73, b72])
  have r := sum_rel (onGrid_val fo) (onGrid_val fn)
  rw [← v1] at r
  rw [vo, vn] at s r
  generalize (t2s (d64 0x3ff0000000000000) (-h')).1 = o1 at *
  generalize (t2s (d64 0x3ff0000000000000) (-h')).2 = o2 at *
  have eo : val o1 - (1 + -val h') = -val o2 := by linarith only [s]
  rw [eo, abs_neg] at r
  have ao : |val o1| ≤ 3 := by
    have h1 := abs_le.1 ah
    have h2 := abs_le.1 r
    rw [abs_le]
    rcases le_total 0 (val o1) with c | c
    · rw [abs_of_nonneg c] at h2; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, s, c, e73, b72]
    · rw [abs_of_nonpos c] at h2; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, s, c, e73, b72]
  have a2 : |val o2| ≤ 3 / 8 / 2 ^ 50 := r.trans (by linarith only [ao])
  have a3 : |val o2 - val l'| ≤ 3 / 2 / 2 ^ 50 := by
    have := T a2 ((abs_neg (val l')).trans_le al)
    rw [← sub_eq_add_neg] at this
    linarith only [this, e73, b72]
  obtain ⟨g3, -, r3⟩ := op_sub g2 fl' (a3.trans (by linarith only [b900, p1000]))
  generalize o2 - l' = q at *
  have r3' : |val q - (val o2 - val l')| ≤ 4 / 5 / 2 ^ 102 := by
    refine r3.trans ((add_le_add (mul_le_mul_of_nonneg_left a3 (by norm_num)) le_rfl).trans ?_)
    norm_num
  have aq := T r3' a3
  rw [sub_add_cancel] at aq
  obtain ⟨g4, v4, -⟩ := op_add g1 g3 ((T ao aq).trans (by linarith only [b900, p1000, (by norm_num : (4 : ℝ) / 5 / 2 ^ 102 + 3 / 2 / 2 ^ 50 ≤ 1)]))
  -- the exact sum
  have E : ∀ {c : ℝ}, |H + L - (1 - V)| ≤ c / 2 ^ 53 * V + 1 / 2 ^ 1480 → |val o1 + val q - V| ≤ (c + 9 / 1000) / 2 ^ 53 * V := by
    intro c h
    have h1 := T (T (T r3' ((abs_neg _).trans_le wh)) ((abs_neg _).trans_le wl)) ((abs_neg _).trans_le h)
    have e : val q - (val o2 - val l') + -(val h' - H) + -(val l' - L) + -(H + L - (1 - V)) = val o1 + val q - V := by linarith only [s]
    rw [e] at h1
    refine h1.trans ?_
    linarith only [e80, e73, e72, p72, mul_le_mul_of_nonneg_left V0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53 * (8 / 1000)),
      (by norm_num : (4 : ℝ) / 5 / 2 ^ 102 ≤ 1 / 2 ^ 53 * (8 / 1000) * (1 / 2 ^ 42) * (9 / 10)), (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 100000)]
  have A : |val (o1 + q) - V| ≤ 8 * ulp V := by
    rw [v4]
    rcases o with o | ⟨o1, o2⟩
    · exact rn7 (le_trans (by norm_num) V0) ((E o).trans (by linarith only [(by positivity : (0 : ℝ) < 1 / 2 ^ 1480)]))
    · exact rn_half o1 o2 ((E d).trans (by linarith only [Vp]))
  refine ⟨g4, ?_, A⟩
  have r4 := round_err (val o1 + val q)
  rw [← v4] at r4
  have e := E d
  have e2 := abs_le.1 e
  have az : |val o1 + val q| ≤ (1 + 1 / 2 ^ 40) * V := by rw [abs_le]; constructor <;> linarith only [e2.1, e2.2, Vp]
  have u' : u = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  have e' : η ≤ 1 / 2 ^ 1072 := by unfold η; norm_num
  rw [u'] at r4
  have t := T (r4.trans (add_le_add (mul_le_mul_of_nonneg_left az (by norm_num)) e')) e
  rw [sub_add_sub_cancel] at t
  linarith only [t, Vp]

/-- **The last step.** -/
theorem last_spec {cm : Bool} {r : KR} {V : ℝ} (h : Own cm r V) (V0 : 0 ≤ V) (V1 : V ≤ 3 / 2) : Near8 (lastF cm r.1 r.2.1 r.2.2.1) V := by
  cases cm
  · exact last0 h V0 V1
  · exact last1 h V1

/-- **A result divided by `2^300`.** -/
theorem post_spec {o s : Binary64} {V : ℝ} (fs : Fin64 s) (vs : val s = 1 / 2 ^ 300) (V1 : V ≤ 1) (h : Near8 o (2 ^ 300 * V)) :
    Fin64 (o * s) ∧ |val (o * s) - V| ≤ 8 * ulp V := by
  obtain ⟨f, b, a⟩ := h
  have vs' : val s = 2 ^ (-300 : ℤ) := by rw [vs]; norm_num
  have p : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
  have b2 := mul_le_mul_of_nonneg_right b p.le
  rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul] at b2
  have e : 2 ^ 300 * V * (1 / 2 ^ 300) = V := by field_simp
  have b3 : |val o * (1 / 2 ^ 300) - V| ≤ 86 / 10 / 2 ^ 53 * V + 1 / 1000 / 2 ^ 1074 := by
    rw [e] at b2
    refine b2.trans (le_trans (le_of_eq ?_) (add_le_add_right (by norm_num : (1 : ℝ) / 2 ^ 1072 * (1 / 2 ^ 300) ≤ 1 / 1000 / 2 ^ 1074) _))
    rw [add_mul, mul_assoc _ (2 ^ 300 * V), e]
  have e3 : (2 : ℝ) ^ (-300 : ℤ) = 1 / 2 ^ 300 := by norm_num
  have t3 := abs_le.1 b3
  have p74 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  obtain ⟨g, w, ex⟩ := mulE f fs vs' (by
    rw [e3]; refine le_trans (b := 2) ?_ (by norm_num)
    rw [abs_le]; constructor <;> linarith only [t3.1, t3.2, V1, (by norm_num : (1 : ℝ) / 1000 / 2 ^ 1074 ≤ 1 / 100)])
  rw [e3] at w ex
  refine ⟨g, ?_⟩
  by_cases c : V ≤ (1 + 1 / 2 ^ 40) / 2 ^ 1022
  · have := T w b3
    rw [sub_add_sub_cancel] at this
    exact low8 c (this.trans (by linarith only [p74]))
  · have c := not_le.1 c
    have q : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
    have Vp : 0 < V := lt_trans (by positivity) c
    have c' : 1 / 2 ^ 1022 + 1 / 2 ^ 1062 ≤ V := by
      refine le_trans (le_of_eq ?_) c.le; norm_num
    have e62 : (1 : ℝ) / 2 ^ 1062 = 4096 * (1 / 2 ^ 1074) := by norm_num
    have e22 : (1 : ℝ) / 2 ^ 1022 = 2 ^ 52 * (1 / 2 ^ 1074) := by norm_num
    rw [ex (Or.inr (by rw [q]; refine le_trans ?_ (le_abs_self _); linarith only [t3.1, c', e62, e22, p74]))]
    have u1 : ulp V = ulp (2 ^ 300 * V) * (1 / 2 ^ 300) := by
      have e4 : 2 ^ 300 * V * 2 ^ (-300 : ℤ) = V := by rw [e3, e]
      have := ulp_mul_two_zpow (v := 2 ^ 300 * V) (-300) (by
        rw [q, abs_of_pos (by positivity)]
        linarith only [c', e62, p74, Vp, mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 300) Vp.le]) (by
          rw [e4, q, abs_of_pos Vp]; linarith only [c', e62, p74])
      rw [e4, e3] at this
      exact this
    have a2 := mul_le_mul_of_nonneg_right a p.le
    rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, e, mul_assoc, ← u1] at a2
    exact a2

end Mathri.Special.BetaincReg.F64
