/-
**The kernel for a parameter below 8**, for all parameters (`ker1_spec`). `I_y(B, A)` depends on `A·y` only for a large `A`, to `2^-59` (`inc_lim`): such an `A`
is taken `2^-190` times, `y` `2^190` times. Far from the mean the value is below the format (`far_le`).
-/
module

public import Mathri.Special.BetaincReg.F64.Ker0
import Mathri.Special.BetaincReg.F64.KerZ
import Mathri.Special.BetaincReg.F64.Lim
import Mathri.F64.Ovf
import Mathri.Erfc.F64.Fin
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 5000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `A` is scaled. -/
def kbig (a : Binary64) : Bool := decide (d64 0x5170000000000000 < a)

def k190 (t : Bool) : Binary64 := if t then d64 0x4bd0000000000000 else d64 0x3ff0000000000000
def m190 (t : Bool) : Binary64 := if t then d64 0x3410000000000000 else d64 0x3ff0000000000000

/-- `2·y/(1+x)`. -/
def kyx (y x : Pair) : Binary64 := y.1 / (d64 0x3ff0000000000000 + x.1) * d64 0x4000000000000000

/-- **The kernel.** `x + y = 1`; the parameters are `a` (`a + 8` if `bo`) and `B < 8`. -/
noncomputable def ker1 (b bo : Bool) (St : StF) (a B : Binary64) (y x : Pair) : KR :=
  let t := kbig a
  let a' := a * m190 t
  let y' := pSd y (k190 t)
  let ap := t2s a' (if bo then d64 0x4020000000000000 else d64 0)
  ker0 b bo St a' B ap y' (if t then (d64 0x3ff0000000000000, -y'.1) else x) (kyx y' x)

/-- The input. -/
structure KRaw (bo : Bool) (a B : Binary64) (y x : Pair) (X : ℝ) : Prop where
  fa : Fin64 a
  a0 : 0 < val a
  a8 : if bo then val a ≤ 8 else 8 ≤ val a
  fB : Fin64 B
  B0 : 1 / 2 ^ 780 ≤ val B
  B8 : val B < 8
  hy : Dw 0 y (1 - X)
  ny : Nm y
  hx : Dw 0 x X
  nx : Nm x
  X0 : 1 / 2 ^ 1074 ≤ X
  Y0 : 1 / 2 ^ 1074 ≤ 1 - X
  yb : bo = true → 1 / 2 ^ 60 ≤ 1 - X

/-- `KOK` for the parameters not scaled. -/
def KOK1 (co : Bool) (r : KR) (V : ℝ) : Prop :=
  ∃ K : ℤ, (r.2.2.1.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1010 ∧ Fin64 r.1 ∧ Fin64 r.2.1 ∧ |val r.2.1| ≤ |val r.1| / 2 ^ 50 ∧
    Hb K (val r.1) ∧
    |(val r.1 + val r.2.1) * 2 ^ K - V| ≤ 681 / 100 / 2 ^ 53 * V + 1 / 2 ^ 1490 ∧
    (co = true → 1 / 2 ^ 41 ≤ 1 - V ∧ |(val r.1 + val r.2.1) * 2 ^ K - V| ≤ 705 / 100 / 2 ^ 53 * (1 - V) + 1 / 2 ^ 1490 ∧
      (5 / 8 ≤ V → |(val r.1 + val r.2.1) * 2 ^ K - V| ≤ 650 / 100 / 2 ^ 53 * (1 - V) + 1 / 2 ^ 1490))

/-- A value within `2^-59` relative, also from 1. -/
theorem KOK.near {co : Bool} {r : KR} {V V' : ℝ} (h : KOK co r V') (V0 : 0 ≤ V) (V1 : V ≤ 1) (h1 : V' ≤ (1 + 1 / 2 ^ 59) * V + 1 / 2 ^ 1600)
    (h2 : V ≤ (1 + 1 / 2 ^ 59) * V' + 1 / 2 ^ 1600)
    (h3 : 1 - V' ≤ (1 + 1 / 2 ^ 59) * (1 - V) + 1 / 2 ^ 1600) (h4 : 1 - V ≤ (1 + 1 / 2 ^ 59) * (1 - V') + 1 / 2 ^ 1600) : KOK1 co r V := by
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k9, k7, k8⟩ := h
  have e1 : (1 : ℝ) / 2 ^ 1490 = 1024 * (1 / 2 ^ 1500) := by norm_num
  have e2 : (1 : ℝ) / 2 ^ 1600 ≤ 1 / 2 ^ 1500 := by norm_num
  have e3 : (0 : ℝ) < 1 / 2 ^ 1500 := by positivity
  have e4 : (0 : ℝ) < 1 / 2 ^ 1600 := by positivity
  refine ⟨K, k1, k2, k3, k4, k5, k6, k9, ?_, fun c => ?_⟩
  · have d : |V' - V| ≤ 101 / 100 / 2 ^ 59 * V + 2 * (1 / 2 ^ 1600) := abs_le.2 ⟨by linarith only [h2, h1, V0, e4], by linarith only [h1, V0, e4]⟩
    have := T k7 d
    rw [sub_add_sub_cancel] at this
    linarith only [this, h1, V0, e1, e2, e3, e4]
  · have d : |V' - V| ≤ 101 / 100 / 2 ^ 59 * (1 - V) + 2 * (1 / 2 ^ 1600) := abs_le.2 ⟨by linarith only [h3, V1, e4], by linarith only [h4, h3, V1, e4]⟩
    obtain ⟨c0, c1, c2⟩ := k8 c
    refine ⟨by linarith only [c0, h3, V0, V1, e2, (by norm_num : (1 : ℝ) / 2 ^ 1500 ≤ 1 / 2 ^ 60), (by
      norm_num : (1 : ℝ) / 2 ^ 41 + 1 / 2 ^ 60 + 1 / 2 ^ 59 ≤ 1 / 2 ^ 40)], ?_, fun h => ?_⟩
    · have := T c1 d
      rw [sub_add_sub_cancel] at this
      linarith only [this, h3, V1, e1, e2, e3, e4]
    · have := T (c2 (by linarith only [h, h2, V1, V0, (by norm_num : (1 : ℝ) / 2 ^ 1600 ≤ 1 / 1000)])) d
      rw [sub_add_sub_cancel] at this
      linarith only [this, h3, V1, e1, e2, e3, e4]

/-- `2·y/(1+x)`, within `2^-46` or a subnormal's error. -/
private theorem kyx_ok {y x : Pair} {X Y : ℝ} (hy : Dw 0 y Y) (hx : Dw 0 x X) (Y0 : 0 < Y) (Y1 : Y ≤ 2 ^ 190) (X0 : 0 < X) (X1 : X < 1) :
    Fin64 (kyx y x) ∧ |val (kyx y x) - 2 * Y / (1 + X)| ≤ 1 / 2 ^ 46 * (2 * Y / (1 + X)) + 1 / 2 ^ 1073 := by
  have h1 := (Dw.head hy (by norm_num)).2.2
  have h2 := (Dw.head hx (by norm_num)).2.2
  rw [abs_of_pos Y0] at h1
  rw [abs_of_pos X0] at h2
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  obtain ⟨fo, vo⟩ := d64_one
  obtain ⟨f2, v2⟩ := d64_two
  obtain ⟨fs, -, -, es⟩ := add_rel fo hx.fh (by rw [vo, abs_of_pos (by linarith only [h2.1, X0])]; linarith only [h2.2, X1, (by norm_num : (3 : ℝ) ≤ 2 ^ 1000)])
  rw [vo, abs_of_pos (by linarith only [h2.1, X0] : 0 < 1 + val x.1)] at es
  have es := abs_le.1 es
  obtain ⟨s, hs⟩ : ∃ s, s = val (d64 0x3ff0000000000000 + x.1) := ⟨_, rfl⟩
  rw [← hs] at es
  have s1 : (1 + X) * (1 - 1 / 2 ^ 48) ≤ s := by linarith only [es.1, h2.1, X0, X1]
  have s2 : s ≤ (1 + X) * (1 + 1 / 2 ^ 48) := by linarith only [es.2, h2.2, X0, X1]
  have s0 : 0 < s := by linarith only [s1, X0]
  have x1 : 0 < 1 + X := by linarith only [X0]
  obtain ⟨q, hq⟩ : ∃ q, q = Y / (1 + X) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qY : q * (1 + X) = Y := by rw [hq]; field_simp
  have y0 : 0 < val y.1 := by linarith only [h1.1, Y0]
  have d1 : val y.1 / s ≤ q * (1 + 1 / 2 ^ 47) := by
    rw [div_le_iff₀ s0]
    have := mul_le_mul_of_nonneg_left s1 (mul_pos q0 (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 47)).le
    linarith only [this, h1.2, qY, Y0]
  have d2 : q * (1 - 1 / 2 ^ 47) ≤ val y.1 / s := by
    rw [le_div_iff₀ s0]
    have := mul_le_mul_of_nonneg_left s2 (mul_pos q0 (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 47)).le
    linarith only [this, h1.1, qY, Y0]
  have qb : q ≤ 2 ^ 190 := by rw [hq, div_le_iff₀ x1]; linarith only [Y1, mul_pos (by positivity : (0 : ℝ) < 2 ^ 190) X0]
  have p0 : 0 < val y.1 / s := div_pos y0 s0
  have fd : Fin64 (y.1 / (d64 0x3ff0000000000000 + x.1)) := div_fin hy.fh fs (by rw [← hs]; exact s0.ne') (by
    rw [← hs, abs_of_pos p0]
    refine d1.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]
    exact (mul_le_mul_of_nonneg_right qb (by norm_num)).trans (by norm_num))
  have r := roundAt_err (val y.1 / s)
  rw [hs, ← div_val fs fd, ← hs, abs_of_pos p0, show u = 1 / 2 ^ 53 by rw [u_eq]; norm_num] at r
  have r := abs_le.1 r
  have e' : η = 1 / 2 ^ 1075 := by unfold η; norm_num
  rw [e'] at r
  have ee : (1 : ℝ) / 2 ^ 1073 = 4 * (1 / 2 ^ 1075) := by norm_num
  have ep : (0 : ℝ) < 1 / 2 ^ 1075 := by positivity
  have el : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
  obtain ⟨fz, vz⟩ := mul_up fd f2 (by rw [v2]; norm_num : val (d64 0x4000000000000000) = 2 ^ 1) (by
    have a : |val (y.1 / (d64 0x3ff0000000000000 + x.1))| ≤ 2 ^ 200 := abs_le.2 ⟨by
      linarith only [r.1, p0, d1, qb, el, q0, (by norm_num : (2 : ℝ) ^ 190 * 4 + 4 ≤ 2 ^ 200)],
      by linarith only [r.2, d1, qb, el, (by norm_num : (2 : ℝ) ^ 190 * 4 + 4 ≤ 2 ^ 200)]⟩
    refine (mul_le_mul_of_nonneg_right a (by norm_num)).trans (by norm_num))
  refine ⟨fz, ?_⟩
  unfold kyx
  rw [vz, show 2 * Y / (1 + X) = 2 * q by rw [hq]; ring]
  exact abs_le.2 ⟨by linarith only [r.1, d1, d2, q0, ee, ep], by linarith only [r.2, d1, d2, q0, ee, ep]⟩

/-- `2^190` or 1. -/
noncomputable def s190 (t : Bool) : ℝ := if t then 2 ^ 190 else 1

private theorem k190_ok (t : Bool) : Fin64 (k190 t) ∧ val (k190 t) = 2 ^ (if t then 190 else 0) ∧ s190 t = 2 ^ (if t then 190 else 0) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x4bd0000000000000) (q := 2 ^ 190) (by decide +kernel)
  cases t
  · exact ⟨d64_one.1, by change val (d64 0x3ff0000000000000) = _; rw [d64_one.2]; norm_num, by simp [s190]⟩
  · exact ⟨f1, by change val (d64 0x4bd0000000000000) = _; rw [v1]; norm_num, by simp [s190]⟩

private theorem big_iff {a : Binary64} (fa : Fin64 a) : kbig a = true ↔ 2 ^ 280 < val a := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x5170000000000000) (q := 2 ^ 280) (by decide +kernel)
  push_cast at v1
  rw [kbig, decide_eq_true_iff, ← v1]
  exact lt_iff f1 fa

/-- The scaled `a`. -/
private theorem a190 {a : Binary64} (fa : Fin64 a) (a0 : 0 < val a) : Fin64 (a * m190 (kbig a)) ∧ val (a * m190 (kbig a)) * s190 (kbig a) = val a ∧
    val (a * m190 (kbig a)) ≤ 2 ^ 834 ∧ (kbig a = true → 2 ^ 90 ≤ val (a * m190 (kbig a))) ∧ (kbig a = false → val a ≤ 2 ^ 280) := by
  have big := big_iff fa
  have amax := (abs_le.1 (abs_val_le_max fa)).2
  rw [posMax_eq] at amax
  have amax : val a < 2 ^ 1024 := lt_of_le_of_lt amax (by norm_num)
  cases t : kbig a with
  | false =>
    have a1 : val a ≤ 2 ^ 280 := not_lt.1 fun k => by rw [big.2 k] at t; exact absurd t (by decide)
    have o : (2 : ℝ) ^ 280 ≤ 2 ^ 834 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    obtain ⟨f, v⟩ := mul_up (n := 0) fa d64_one.1 (by rw [d64_one.2, pow_zero]) (by
      rw [abs_of_pos a0, pow_zero, mul_one]; exact a1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [pow_zero, mul_one] at v
    change Fin64 (a * d64 0x3ff0000000000000) ∧ val (a * d64 0x3ff0000000000000) * _ = _ ∧ val (a * d64 0x3ff0000000000000) ≤ _ ∧ _
    exact ⟨f, by rw [v]; simp [s190], by rw [v]; exact a1.trans o, fun k => absurd k (by decide), fun _ => a1⟩
  | true =>
    have a1 := big.1 t
    obtain ⟨f1, v1⟩ := of_decodes (w := 0x3410000000000000) (q := 1 / 2 ^ 190) (by decide +kernel)
    push_cast at v1
    have v1' : val (d64 0x3410000000000000) = 2 ^ (-190 : ℤ) := by change val (ExecFloat.Binary.ofNatBits 0x3410000000000000) = _; rw [v1]; norm_num
    have p : (0 : ℝ) < 2 ^ (-190 : ℤ) := by positivity
    have e : (2 : ℝ) ^ (-190 : ℤ) = 1 / 2 ^ 190 := by norm_num
    have b1 := mul_lt_mul_of_pos_right amax p
    have b2 := mul_lt_mul_of_pos_right a1 p
    have c1 : (2 : ℝ) ^ 1024 * 2 ^ (-190 : ℤ) = 2 ^ 834 := by norm_num
    have c2 : (2 : ℝ) ^ 280 * 2 ^ (-190 : ℤ) = 2 ^ 90 := by norm_num
    rw [c1] at b1
    rw [c2] at b2
    have a' : |val a * 2 ^ (-190 : ℤ)| = val a * 2 ^ (-190 : ℤ) := abs_of_pos (mul_pos a0 p)
    have g : OnGrid (val a * val (d64 0x3410000000000000)) := by
      rw [v1']
      refine Mathri.Erfc.onGrid_scale (onGrid_val fa) (-190) (by rw [abs_of_pos a0]; exact le_trans (by norm_num) a1.le) ?_
      rw [a']; exact le_trans (by norm_num) b2.le
    obtain ⟨f, -, -⟩ := op_mul fa f1 (by
      rw [show val (ExecFloat.Binary.ofNatBits 0x3410000000000000) = 2 ^ (-190 : ℤ) from v1', a']; exact b1.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have v : val (a * d64 0x3410000000000000) = val a * 2 ^ (-190 : ℤ) := by rw [← v1']; exact mul_exact f g
    change Fin64 (a * d64 0x3410000000000000) ∧ val (a * d64 0x3410000000000000) * _ = _ ∧ val (a * d64 0x3410000000000000) ≤ _ ∧ _
    refine ⟨f, ?_, by rw [v]; exact b1.le, fun _ => by change _ ≤ val (a * d64 0x3410000000000000); rw [v]; exact b2.le, fun k => absurd k (by decide)⟩
    rw [v, e]; simp only [s190, ite_true]; field_simp

/-- **`R` near its value**, or infinite, when that is large. -/
private theorem R_or {l : Pair} {yx : Binary64} {L q : ℝ} (hl : Dw 8 l L) (L0 : 1 ≤ L) (fy : Fin64 yx) (q0 : 0 < q) (hy : |val yx - q| ≤ 1 / 2 ^ 46 * q + 1 / 2 ^ 1073)
    (h : L ≤ 2 ^ 282 ∨ 1 / 2 ^ 886 ≤ q) : (Fin64 (l.1 * yx) ∧ |val (l.1 * yx) - L * q| ≤ 1 / 2 ^ 43 * (L * q) + 1 / 2 ^ 750) ∨
      (l.1 * yx = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧ 2 ^ 1000 ≤ L * q) := by
  have Lp : 0 < L := by linarith only [L0]
  have lq := mul_pos Lp q0
  have h1 := (Dw.head hl (by norm_num)).2.2
  rw [abs_of_pos Lp] at h1
  -- the subnormal part
  have t1 : (1 : ℝ) / 2 ^ 1073 * L ≤ 1 / 2 ^ 60 * (L * q) + 1 / 2 ^ 780 := by
    rcases h with h | h
    · have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1073)
      linarith only [this, lq, (by norm_num : (1 : ℝ) / 2 ^ 1073 * 2 ^ 282 ≤ 1 / 2 ^ 780)]
    · have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / 2 ^ 60 * L)
      have e : (1 : ℝ) / 2 ^ 1073 * L ≤ 1 / 2 ^ 60 * L * (1 / 2 ^ 886) := by
        rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) Lp.le
      linarith only [this, e, (by positivity : (0 : ℝ) < 1 / 2 ^ 780)]
  have h2 : |L * (val yx - q)| ≤ 1 / 2 ^ 45 * (L * q) + 1 / 2 ^ 780 := by
    rw [abs_mul, abs_of_pos Lp]
    have := mul_le_mul_of_nonneg_left hy Lp.le
    linarith only [this, t1, lq]
  have ay : |val yx| * L ≤ 2 * (L * q) + 1 / 2 ^ 780 := by
    have a := T h2 (abs_of_pos lq).le
    rw [← mul_add, sub_add_cancel, abs_mul, abs_of_pos Lp] at a
    linarith only [a, lq]
  have h3 : |(val l.1 - L) * val yx| ≤ 1 / 2 ^ 48 * (L * q) + 1 / 2 ^ 780 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (val yx))
    linarith only [this, ay, lq, (by positivity : (0 : ℝ) < 1 / 2 ^ 780)]
  have h4 := T h3 h2
  rw [show (val l.1 - L) * val yx + L * (val yx - q) = val l.1 * val yx - L * q by ring] at h4
  have h5 := T h4 (abs_of_pos lq).le
  rw [sub_add_cancel] at h5
  have r := roundAt_err (val l.1 * val yx)
  rw [show u = 1 / 2 ^ 53 by rw [u_eq]; norm_num] at r
  have r := T r h4
  rw [sub_add_sub_cancel] at r
  have r' : |Model.roundAt fmt (val l.1 * val yx) - L * q| ≤ 1 / 2 ^ 43 * (L * q) + 1 / 2 ^ 750 := by
    refine r.trans ?_
    have e' : η ≤ 1 / 2 ^ 780 := by unfold η; norm_num
    linarith only [e', h5, lq, (by norm_num : (16 : ℝ) * (1 / 2 ^ 780) ≤ 1 / 2 ^ 750)]
  by_cases c : |val l.1 * val yx| ≤ 2 ^ 1000
  · obtain ⟨f, v, -⟩ := op_mul hl.fh fy c
    exact .inl ⟨f, by rw [v]; exact r'⟩
  · have c := not_le.1 c
    have big : 2 ^ 1000 ≤ 2 * (L * q) := by linarith only [c, h5, lq, (by norm_num : (1 : ℝ) / 2 ^ 780 * 4 ≤ 1), (by norm_num : (1 : ℝ) ≤ 1 / 4 * 2 ^ 1000)]
    have h4' := abs_le.1 h4
    have p : 0 < val l.1 * val yx := by linarith only [h4'.1, big, (by norm_num : (1 : ℝ) / 2 ^ 780 * 4 ≤ 1), (by norm_num : (8 : ℝ) ≤ 1 / 4 * 2 ^ 1000)]
    rcases mul_ovf hl.fh fy p with ⟨f, v⟩ | ⟨e, v⟩
    · exact .inl ⟨f, by rw [v]; exact r'⟩
    · refine .inr ⟨e, ?_⟩
      rw [posMax_eq] at v
      have o : (4 : ℝ) * 2 ^ 1000 ≤ 9007199254740991 * 2 ^ (971 : ℤ) := by norm_num
      linarith only [v, o, h4'.2, big, (by norm_num : (1 : ℝ) / 2 ^ 780 * 4 ≤ 1), (by norm_num : (8 : ℝ) ≤ 1 / 4 * 2 ^ 1000), lq, c, h5]

/-- What the scaling gives, and `R`. -/
structure KSc (bo : Bool) (a B : Binary64) (y x : Pair) (X : ℝ) (a' : Binary64) (ap y' : Pair) (A' S : ℝ) : Prop where
  fa : Fin64 a'
  a0 : 0 < val a'
  eA : A' = val a' + if bo then 8 else 0
  A8 : 8 ≤ A'
  A1 : A' ≤ 2 ^ 834
  hap : Dw 0 ap A'
  nap : Nm ap
  hy : Dw 0 y' ((1 - X) * S)
  ny : Nm y'
  no : kbig a = false → S = 1 ∧ val a' = val a ∧ A' ≤ 2 ^ 281
  ye : kbig a = true → bo = false ∧ S = 2 ^ 190 ∧ A' * S = val a ∧ 2 ^ 90 ≤ A' ∧ 1 / 2 ^ 885 ≤ (1 - X) * S
  hR : (Fin64 ((lamP ap B).1 * kyx y' x) ∧ |val ((lamP ap B).1 * kyx y' x) - lm A' (val B) * (2 * ((1 - X) * S) / (1 + X))| ≤
      1 / 2 ^ 43 * (lm A' (val B) * (2 * ((1 - X) * S) / (1 + X))) + 1 / 2 ^ 750) ∨
    ((lamP ap B).1 * kyx y' x = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧ 2 ^ 1000 ≤ lm A' (val B) * (2 * ((1 - X) * S) / (1 + X)))
  hq : Fin64 (kyx y' x) ∧ |val (kyx y' x) - 2 * ((1 - X) * S) / (1 + X)| ≤ 1 / 2 ^ 46 * (2 * ((1 - X) * S) / (1 + X)) + 1 / 2 ^ 1073
  hl : Dw 8 (lamP ap B) (lm A' (val B))

private theorem kSc {bo : Bool} {a B : Binary64} {y x : Pair} {X : ℝ} (h : KRaw bo a B y x X) :
    ∃ A' S : ℝ, KSc bo a B y x X (a * m190 (kbig a)) (t2s (a * m190 (kbig a)) (if bo then d64 0x4020000000000000 else d64 0)) (pSd y (k190 (kbig a))) A' S := by
  have p1074 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have X0 : 0 < X := lt_of_lt_of_le p1074 h.X0
  have y0 : 0 < 1 - X := lt_of_lt_of_le p1074 h.Y0
  obtain ⟨fa, ea, a1, a2, a3⟩ := a190 h.fa h.a0
  obtain ⟨fk, vk, ek⟩ := k190_ok (kbig a)
  obtain ⟨a', ea'⟩ : ∃ a', a' = a * m190 (kbig a) := ⟨_, rfl⟩
  obtain ⟨S, eS⟩ : ∃ S, S = s190 (kbig a) := ⟨_, rfl⟩
  rw [← ea'] at fa ea a1 a2 ⊢
  rw [← eS] at ea ek
  have S1 : 1 ≤ S := by rw [ek]; exact one_le_pow₀ (by norm_num)
  have S2 : S ≤ 2 ^ 190 := by rw [ek]; exact pow_le_pow_right₀ (by norm_num) (by split_ifs <;> norm_num)
  have Sf : kbig a = false → S = 1 := fun c => by rw [eS, c]; simp [s190]
  have St' : kbig a = true → S = 2 ^ 190 := fun c => by rw [eS, c]; simp [s190]
  have a0 : 0 < val a' := by
    by_contra c
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) (by linarith only [S1] : 0 ≤ S)
    linarith only [this, ea, h.a0]
  have af : kbig a = false → val a' = val a := fun c => by rw [← ea, Sf c, mul_one]
  have hy1 := (Dw.head h.hy (by norm_num)).2.2
  rw [abs_of_pos y0] at hy1
  have hy1 := abs_le.1 hy1
  obtain ⟨hy, ny⟩ := pSd_up h.hy h.ny fk vk (by
    rw [← ek]
    refine (mul_le_mul (abs_le.2 ⟨by linarith only [hy1.1, y0], by linarith only [hy1.2, X0]⟩ : |val y.1| ≤ 2) S2 (by linarith only [S1]) (by norm_num)).trans
      (by norm_num))
  rw [← ek] at hy
  -- the second summand
  obtain ⟨e8, q8, f8, v8⟩ : ∃ e8 : Binary64, e8 = (if bo then d64 0x4020000000000000 else d64 0) ∧ Fin64 e8 ∧ val e8 = if bo then 8 else 0 := by
    cases bo
    · exact ⟨_, rfl, d64_zero.1, by simp only [Bool.false_eq_true, ite_false]; exact d64_zero.2⟩
    · have := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel)
      push_cast at this
      exact ⟨_, rfl, this.1, by simp only [ite_true]; exact this.2⟩
  rw [← q8]
  have b8 := h.a8
  have bt : kbig a = true → bo = false := fun c => by
    cases bo
    · rfl
    · simp only [ite_true] at b8
      have := (big_iff h.fa).1 c
      linarith only [this, b8, (by norm_num : (8 : ℝ) ≤ 2 ^ 280)]
  have w8 : 0 ≤ val e8 ∧ val e8 ≤ 8 := by rw [v8]; split_ifs <;> norm_num
  have o834 : (2 : ℝ) ^ 834 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hap, nap⟩ := Dw.two fa f8 (by rw [abs_of_pos a0]; exact a1.trans o834) (by rw [abs_of_nonneg w8.1]; linarith only [w8.2, (by norm_num : (8 : ℝ) ≤ 2 ^ 900)])
  obtain ⟨A', eA'⟩ : ∃ A', A' = val a' + val e8 := ⟨_, rfl⟩
  rw [← eA'] at hap
  have A1 : A' ≤ 2 ^ 834 := by
    cases c : kbig a with
    | false => rw [eA', af c]; linarith only [a3 c, w8.2, (by norm_num : (2 : ℝ) ^ 280 + 8 ≤ 2 ^ 834)]
    | true =>
      have : val e8 = 0 := by rw [v8, bt c]; simp
      rw [eA', this, add_zero]; exact a1
  have A8 : 8 ≤ A' := by
    cases c : kbig a with
    | true => linarith only [a2 c, w8.1, eA', (by norm_num : (8 : ℝ) ≤ 2 ^ 90)]
    | false =>
      rw [eA', af c, v8]
      split_ifs at b8 ⊢ with d
      · linarith only [h.a0]
      · linarith only [b8]
  have b0 : 0 < val B := lt_of_lt_of_le (by positivity) h.B0
  obtain ⟨hl, -⟩ := lamP_spec hap nap A8 (A1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h.fB (le_trans (by norm_num) h.B0) h.B8.le
  have Yp : 0 < (1 - X) * S := mul_pos y0 (by linarith only [S1])
  have hq := kyx_ok hy h.hx Yp ((mul_le_mul (by linarith only [X0] : 1 - X ≤ 1) S2 (by linarith only [S1]) (by norm_num)).trans (by norm_num)) X0 (by linarith only [y0])
  have x1 : 0 < 1 + X := by linarith only [X0]
  have q0 : 0 < 2 * ((1 - X) * S) / (1 + X) := by positivity
  have eL : lm A' (val B) = A' + (val B - 1) / 2 := rfl
  have no : kbig a = false → S = 1 ∧ val a' = val a ∧ A' ≤ 2 ^ 281 := fun c =>
    ⟨Sf c, af c, by rw [eA', af c]; linarith only [a3 c, w8.2, (by norm_num : (2 : ℝ) ^ 280 + 8 ≤ 2 ^ 281)]⟩
  have ye : kbig a = true → bo = false ∧ S = 2 ^ 190 ∧ A' * S = val a ∧ 2 ^ 90 ≤ A' ∧ 1 / 2 ^ 885 ≤ (1 - X) * S := fun c => by
    have : val e8 = 0 := by rw [v8, bt c]; simp
    refine ⟨bt c, St' c, by rw [eA', this, add_zero]; exact ea, by rw [eA', this, add_zero]; exact a2 c, ?_⟩
    rw [St' c]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.Y0 (by positivity))
    norm_num
  refine ⟨A', S, fa, a0, by rw [eA', v8], A8, A1, hap, nap, hy, ny, no, ye, ?_, hq, hl⟩
  refine R_or hl (by rw [eL]; linarith only [A8, b0]) hq.1 q0 hq.2 ?_
  cases c : kbig a with
  | false => left; rw [eL]; linarith only [(no c).2.2, h.B8, (by norm_num : (2 : ℝ) ^ 281 + 8 ≤ 2 ^ 282)]
  | true =>
    right
    rw [le_div_iff₀ x1]
    have := (ye c).2.2.2.2
    linarith only [this, y0, Yp, (by norm_num : (1 : ℝ) / 2 ^ 886 * 2 ≤ 1 / 2 ^ 885), (by positivity : (0 : ℝ) < 1 / 2 ^ 886), mul_le_mul_of_nonneg_left (by
      linarith only [y0] : 1 + X ≤ 2) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 886)]

/-- Far out the kernel gives zero. -/
private theorem ker0_far {b bo : Bool} {St : StF} {a B : Binary64} {ap y x : Pair} {yx : Binary64} (h : ¬ (lamP ap B).1 * yx < d64 0x4097700000000000) :
    ker0 b bo St a B ap y x yx = (d64 0, d64 0, 2048#64, false) := by
  unfold ker0
  dsimp only
  rw [ite_eq_right h]

/-- `ggG` is bounded for any `A`. -/
private theorem ggG_le {A : ℝ} {B : Binary64} (hA : 8 ≤ A) (fB : Fin64 B) (B0 : 0 < val B) (B8 : val B < 8) (h : 2 ^ 280 ≤ A ∨ ∃ l : Pair, Dw 8 l (lm A (val B))) :
    ggG (cN B) A (val B) ≤ 4 := by
  obtain ⟨c8, fC, vC, cB, Bc⟩ := cR_spec fB B0 B8
  have eL : lm A (val B) = A + (val B - 1) / 2 := rfl
  rcases h with h | ⟨l, hl⟩
  · obtain ⟨z1, z2⟩ := d64_zero
    have L : 2 ^ 279 ≤ A + (val B - 1) / 2 := by linarith only [h, B0, (by norm_num : (2 : ℝ) ^ 279 + 1 ≤ 2 ^ 280)]
    have q : 1 / (A + (val B - 1) / 2) ^ 2 ≤ 1 / 2 ^ 500 := by
      refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) L 2))
      norm_num
    have q0 : 0 ≤ 1 / (A + (val B - 1) / 2) ^ 2 := by positivity
    exact (ggF_spec true c8 hA fC vC fB B0 cB Bc z1 z1 (by rw [z2, abs_zero]; positivity) (by
      rw [z2, add_zero, zero_sub, abs_neg, abs_of_nonneg q0]; linarith only [q, q0])).2.2
  · obtain ⟨g1, g2, g3, g4, g5, -⟩ := nC_spec true hl (by norm_num) (by norm_num) (by rw [eL]; linarith only [hA, B0])
    exact (ggF_spec true c8 hA fC vC fB B0 cB Bc g1 g2 g4 g5).2.2

/-- The series falls with the second parameter's scaling: `A·y = A'·Y`, `y ≤ Y`. -/
private theorem srS_mono {A A' B y Y : ℝ} (hA : 0 < A) (hA' : 0 < A') (hB : 0 < B) (h0 : 0 < y) (h1 : y ≤ Y) (hY : Y < 1) (e : A * y = A' * Y) :
    srS A B y 0 ≤ srS A' B Y 0 := by
  refine hasSum_le (fun i => ?_) (srS_sum hA hB h0 (h1.trans_lt hY) 0) (srS_sum hA' hB (h0.trans_le h1) hY 0)
  refine Finset.prod_le_prod₀ (fun j _ => (srr_pos hA hB h0 _).le) fun j _ => ?_
  unfold srr
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ B + ((0 + j : ℕ) : ℝ))
  linarith only [this, e]

/-- **The slope for a scaled parameter**, by the values. -/
private theorem dn_big {A A' B y Y : ℝ} (hA : 0 < A) (hA' : 0 < A') (hB : 0 < B) (B8 : B ≤ 8) (h0 : 0 < y) (h1 : y ≤ Y) (hY : Y < 1) (e : A * y = A' * Y)
    (h : betainc B A' Y ≤ (1 + 1 / 2 ^ 59) * betainc B A y + 1 / 2 ^ 1600) : dn B A' Y ≤ (1 + 1 / 2 ^ 59) * dn B A y + 1 / 2 ^ 1590 := by
  have y1 := h1.trans_lt hY
  have Y0 := h0.trans_le h1
  have S := srS_mono hA hA' hB h0 h1 hY e
  have S1 := srS_one hA hB h0 y1 0
  rw [inc_eq hA' hB Y0 hY, inc_eq hA hB h0 y1] at h
  have T0 := srT_pos hA hB h0 y1
  have T0' := srT_pos hA' hB Y0 hY
  have k : srT A' B Y ≤ (1 + 1 / 2 ^ 59) * srT A B y + 1 / 2 ^ 1600 := by
    refine le_of_mul_le_mul_right ?_ (by linarith only [S1] : 0 < srS A B y 0)
    have m := mul_le_mul_of_nonneg_left S T0'.le
    have n := mul_le_mul_of_nonneg_left S1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1600)
    linarith only [m, n, h]
  have e1 : dn B A' Y = srT A' B Y * B := by rw [srT, div_mul_cancel₀ _ hB.ne']
  have e2 : dn B A y = srT A B y * B := by rw [srT, div_mul_cancel₀ _ hB.ne']
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_right k hB.le
  linarith only [this, B8, (by norm_num : (1 : ℝ) / 2 ^ 1590 = 1024 * (1 / 2 ^ 1600)), (by positivity : (0 : ℝ) < 1 / 2 ^ 1600)]

/-- **The kernel**, one parameter below 8, or both. -/
theorem ker1_spec {b bo : Bool} {St : StF} (hSt : StOn St (4998 / 10000) 1505 eSt) {a B : Binary64} {y x : Pair} {X : ℝ} (h : KRaw bo a B y x X) :
    KOK1 (!bo) (ker1 b bo St a B y x) (kV bo (ker1 b bo St a B y x).2.2.2 a B (val a + if bo then 8 else 0) X) ∧
      KE (1 / 2 ^ 1490) (43 / 10) (1 / 2 ^ 29) bo (ker1 b bo St a B y x) a B (val a + if bo then 8 else 0) X := by
  obtain ⟨A', S, q⟩ := kSc h
  have p1074 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have X0 : 0 < X := lt_of_lt_of_le p1074 h.X0
  have y0 : 0 < 1 - X := lt_of_lt_of_le p1074 h.Y0
  have X1 : X < 1 := by linarith only [y0]
  have x1 : 0 < 1 + X := by linarith only [X0]
  have B0 : 0 < val B := lt_of_lt_of_le (by positivity) h.B0
  have B8 := h.B8
  unfold ker1
  dsimp only
  obtain ⟨a', ea'⟩ : ∃ a', a' = a * m190 (kbig a) := ⟨_, rfl⟩
  obtain ⟨ap, eap⟩ : ∃ ap, ap = t2s a' (if bo then d64 0x4020000000000000 else d64 0) := ⟨_, rfl⟩
  obtain ⟨y', ey'⟩ : ∃ y', y' = pSd y (k190 (kbig a)) := ⟨_, rfl⟩
  rw [← ea', ← eap, ← ey'] at q ⊢
  obtain ⟨R, eR⟩ : ∃ R, R = (lamP ap B).1 * kyx y' x := ⟨_, rfl⟩
  obtain ⟨Y, eY⟩ : ∃ Y, Y = (1 - X) * S := ⟨_, rfl⟩
  have hR := q.hR
  have hq := q.hq
  have hy' := q.hy
  rw [← eY] at hR hq hy'
  rw [← eR] at hR
  have A8 := q.A8
  have A1 := q.A1
  obtain ⟨L, eL⟩ : ∃ L, L = lm A' (val B) := ⟨_, rfl⟩
  have eL' : L = A' + (val B - 1) / 2 := eL
  have L7 : 15 / 2 ≤ L := by linarith only [eL', A8, B0]
  rw [← eL] at hR
  have S0 : 1 ≤ S := by
    cases c : kbig a with
    | false => exact (q.no c).1.ge
    | true => rw [(q.ye c).2.1]; exact one_le_pow₀ (by norm_num)
  have Yp : 0 < Y := by rw [eY]; exact mul_pos y0 (by linarith only [S0])
  have q0 : 0 < 2 * Y / (1 + X) := by positivity
  have r0 : 0 < L * (2 * Y / (1 + X)) := mul_pos (by linarith only [L7]) q0
  have qY : Y ≤ 2 * Y / (1 + X) := by rw [le_div_iff₀ x1]; linarith only [mul_pos Yp y0]
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x4097700000000000) (q := 1500) (by decide +kernel)
  push_cast at v1
  by_cases c : R < d64 0x4097700000000000
  · -- the paths
    rcases hR with ⟨fR, hR⟩ | ⟨e, -⟩
    swap
    · rw [e] at c; exact absurd c (by decide +kernel)
    have R1 := (lt_iff fR f1).1 c
    rw [v1] at R1
    have hR' := abs_le.1 hR
    have r1 : L * (2 * Y / (1 + X)) ≤ 1501 := by linarith only [hR'.1, R1, (by norm_num : (1 : ℝ) / 2 ^ 750 ≤ 1 / 100)]
    -- `X'` for the scaled `y`
    have key : ∃ x'', x'' = (if kbig a then (d64 0x3ff0000000000000, -y'.1) else x) ∧ Dw 8 x'' (1 - Y) ∧ Nm x'' ∧ 1 / 2 ^ 1080 ≤ 1 - Y ∧ (kbig a = false → 1 - Y = X) ∧
        (kbig a = true → Y ≤ 1 / 2 ^ 78) := by
      refine ⟨_, rfl, ?_⟩
      cases t : kbig a with
      | false =>
        have e : Y = 1 - X := by rw [eY, (q.no t).1, mul_one]
        simp only [Bool.false_eq_true, ite_false]
        rw [e, sub_sub_cancel]
        exact ⟨h.hx.mono (by norm_num), h.nx, le_trans (by norm_num) h.X0, fun _ => rfl, fun k => absurd k (by decide)⟩
      | true =>
        have A90 := (q.ye t).2.2.2.1
        have L89 : 2 ^ 89 ≤ L := by linarith only [eL', A90, B0, (by norm_num : (2 : ℝ) ^ 89 + 1 ≤ 2 ^ 90)]
        have k := mul_le_mul L89 qY Yp.le (by linarith only [L7])
        have Y78 : Y ≤ 1 / 2 ^ 78 := by
          rw [le_div_iff₀ (by positivity)]
          have : (2 : ℝ) ^ 89 = 2048 * 2 ^ 78 := by norm_num
          rw [this] at k
          linarith only [k, r1]
        simp only [ite_true]
        have hh := (Dw.head hy' (by norm_num)).2.2
        have e2 := hy'.err
        rw [zero_div, zero_mul] at e2
        have e2 := abs_nonpos_iff.1 e2
        rw [abs_of_pos Yp] at hh
        have hh := abs_le.1 hh
        have sn : |val y'.2| ≤ |val y'.1| / 2 ^ 53 := q.ny
        have yp : 0 < val y'.1 := by linarith only [hh.1, Yp]
        rw [abs_of_pos yp] at sn
        have sn := abs_le.1 sn
        have p78 : (1 : ℝ) / 2 ^ 78 ≤ 1 / 2 ^ 60 := by norm_num
        have fy := hy'.fh
        refine ⟨⟨d64_one.1, neg_fin fy, ?_, ?_⟩, ?_, by linarith only [Y78, p78, (by norm_num : (1 : ℝ) / 2 ^ 1080 ≤ 1 / 2)], fun k => absurd k (by decide), fun _ => Y78⟩
        · rw [val_neg fy, d64_one.2, abs_neg, abs_of_pos yp, abs_one]; linarith only [hh.2, Y78, p78, Yp]
        · rw [val_neg fy, d64_one.2, abs_of_pos (by linarith only [Y78, p78] : 0 < 1 - Y), show 1 + -val y'.1 - (1 - Y) = val y'.2 by linarith only [e2]]
          refine abs_le.2 ⟨?_, ?_⟩
          · linarith only [sn.1, hh.2, Y78, Yp, (by norm_num : (2 : ℝ) * (1 / 2 ^ 78) / 2 ^ 53 ≤ 1 / 2 ^ 100)]
          · linarith only [sn.2, hh.2, Y78, Yp, (by norm_num : (2 : ℝ) * (1 / 2 ^ 78) / 2 ^ 53 ≤ 1 / 2 ^ 100)]
        · change |val (-y'.1)| ≤ |val (d64 0x3ff0000000000000)| / 2 ^ 53
          rw [val_neg fy, d64_one.2, abs_neg, abs_of_pos yp, abs_one]; linarith only [hh.2, Y78, p78, Yp, (by norm_num : (1 : ℝ) / 2 ^ 78 * 2 ≤ 1 / 2 ^ 53)]
    obtain ⟨x'', ex'', hx, nx, xlo, kf, kt'⟩ := key
    rw [← ex'']
    -- `2·Y/(1+X)` against `2·Y/(2-Y)`
    have x2 : 0 < 1 + (1 - Y) := by linarith only [xlo, (by positivity : (0 : ℝ) < 1 / 2 ^ 1080)]
    have qq : |2 * Y / (1 + X) - 2 * Y / (1 + (1 - Y))| ≤ 1 / 2 ^ 76 * (2 * Y / (1 + (1 - Y))) := by
      cases t : kbig a with
      | false => rw [kf t, sub_self, abs_zero]; positivity
      | true =>
        have Y78 := kt' t
        have yY : 1 - X ≤ Y := by rw [eY]; have := mul_le_mul_of_nonneg_left S0 y0.le; linarith only [this]
        have e : 2 * Y / (1 + X) - 2 * Y / (1 + (1 - Y)) = 2 * Y / (1 + (1 - Y)) * (((1 - Y) - X) / (1 + X)) := by field_simp; ring
        rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * Y / (1 + (1 - Y))), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [abs_div, abs_of_pos x1, div_le_iff₀ x1]
        have : |1 - Y - X| ≤ 1 / 2 ^ 78 := abs_le.2 ⟨by linarith only [Y78, y0], by linarith only [yY, y0, Yp, Y78, (by positivity : (0 : ℝ) < 1 / 2 ^ 78)]⟩
        linarith only [this, X0, (by norm_num : (1 : ℝ) / 2 ^ 78 ≤ 1 / 2 ^ 76)]
    obtain ⟨Q, eQ⟩ : ∃ Q, Q = 2 * Y / (1 + (1 - Y)) := ⟨_, rfl⟩
    rw [← eQ] at qq
    have Q0 : 0 < Q := by rw [eQ]; positivity
    have LQ : 0 < L * Q := mul_pos (by linarith only [L7]) Q0
    have qq2 : |L * (2 * Y / (1 + X)) - L * Q| ≤ 1 / 2 ^ 76 * (L * Q) := by
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith only [L7] : 0 < L)]
      have := mul_le_mul_of_nonneg_left qq (by linarith only [L7] : 0 ≤ L)
      linarith only [this]
    have qa := abs_le.1 qq
    have qb := abs_le.1 qq2
    have er : rR0 A' (val B) (1 - Y) = L * Q := by rw [rR0, eQ, ← eL, sub_sub_cancel]; ring
    have K : KIn bo a' B ap y' x'' (kyx y' x) A' (1 - Y) := by
      refine ⟨q.fa, q.a0, q.eA, A8, fun k => ?_, fun k => ?_, A1, q.hap, q.nap, h.fB, h.B0, B8, by
        rw [sub_sub_cancel]; exact hy'.mono (by norm_num), q.ny, hx, nx, xlo, ?_, ?_, hq.1, ?_,
        by rw [← eR]; exact fR, ?_, by rw [← eR]; exact R1⟩
      · have t : kbig a = false := by
          cases t : kbig a with
          | false => rfl
          | true => rw [(q.ye t).1] at k; exact absurd k (by decide)
        have := h.a8
        rw [k] at this
        rw [(q.no t).2.1]; simpa using this
      · have := h.yb k
        have m := mul_le_mul_of_nonneg_left S0 y0.le
        rw [sub_sub_cancel, eY]; linarith only [this, m]
      · have m := mul_le_mul_of_nonneg_left S0 y0.le
        rw [sub_sub_cancel, eY]; linarith only [h.Y0, m, (by norm_num : (1 : ℝ) / 2 ^ 1080 ≤ 1 / 2 ^ 1074)]
      · cases t : kbig a with
        | false => exact .inl (q.no t).2.2
        | true => right; rw [sub_sub_cancel, eY]; exact (q.ye t).2.2.2.2
      · rw [sub_sub_cancel, ← eQ]
        have := T hq.2 qq
        rw [sub_add_sub_cancel] at this
        linarith only [this, qa.2, Q0, (by norm_num : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 1000)]
      · rw [← eR, er]
        have := T hR qq2
        rw [sub_add_sub_cancel] at this
        linarith only [this, qb.2, LQ, (by norm_num : (1 : ℝ) / 2 ^ 750 ≤ 1 / 2 ^ 700)]
    obtain ⟨k, k'⟩ := ker0_spec (b := b) hSt K
    generalize ker0 b bo St a' B ap y' x'' (kyx y' x) = r at k k' ⊢
    obtain ⟨A, eA⟩ : ∃ A, A = val a + if bo then 8 else 0 := ⟨_, rfl⟩
    rw [← eA]
    have A0 : 0 < A := by rw [eA]; split_ifs <;> linarith only [h.a0]
    have W : ∀ {α : ℝ}, 0 < α → 0 ≤ betainc α (val B) X ∧ betainc α (val B) X ≤ 1 := fun h => ⟨betainc_nonneg h B0 X0.le X1.le, betainc_le_one h B0 X0.le X1.le⟩
    have I := betainc_nonneg (a := val B) (b := A) B0 A0 y0.le (by linarith only [X0])
    have I' := betainc_le_one (a := val B) (b := A) B0 A0 y0.le (by linarith only [X0])
    have e0 : (0 : ℝ) < 1 / 2 ^ 1600 := by positivity
    have V0 : 0 ≤ kV bo r.2.2.2 a B A X ∧ kV bo r.2.2.2 a B A X ≤ 1 := by
      unfold kV; split_ifs
      · exact W h.a0
      · exact ⟨I, I'⟩
      · exact W A0
    cases t : kbig a with
    | false =>
      have e : kV bo r.2.2.2 a' B A' (1 - Y) = kV bo r.2.2.2 a B A X := by
        have : A' = A := by rw [q.eA, eA, (q.no t).2.1]
        unfold kV
        rw [kf t, this, (q.no t).2.1]
      rw [e] at k
      refine ⟨k.near V0.1 V0.2 (by linarith only [V0.1, e0]) (by linarith only [V0.1, e0]) (by linarith only [V0.2, e0]) (by linarith only [V0.2, e0]), ?_⟩
      have eA2 : A' = A := by rw [q.eA, eA, (q.no t).2.1]
      have t0 : (1 : ℝ) / 2 ^ 1500 ≤ 1 / 2 ^ 1490 := by norm_num
      unfold KE at k' ⊢
      rw [kf t, eA2, (q.no t).2.1] at k'
      refine ⟨fun h1 h2 h3 => ?_, (fun h1 h2 h3 K e => (k'.2.1 h1 h2 h3 K e).trans (by linarith only [t0])), fun h1 h2 h3 => (k'.2.2.1 h1 h2 h3).trans' (by linarith only [B0]), k'.2.2.2⟩
      obtain ⟨m1, m2⟩ := k'.1 h1 h2 h3
      have d0 := dn_pos (a := val B) (b := A) B0 A0 y0 (by linarith only [X0])
      exact ⟨fun K e => (m1 K e).trans (by linarith only [t0, d0]), by linarith only [m2, t0, d0]⟩
    | true =>
      obtain ⟨b1, b2, b3, b4, -⟩ := q.ye t
      subst b1
      simp only [Bool.false_eq_true, ite_false, add_zero] at eA
      have eA' : A' * S = A := by rw [b3, eA]
      obtain ⟨s, es⟩ : ∃ s, s = A' * Y := ⟨_, rfl⟩
      have A'0 : 0 < A' := by linarith only [A8]
      have s1 : Y = s / A' := by rw [es]; field_simp
      have s2 : 1 - X = s / A := by rw [es, eY, eq_div_iff A0.ne', ← eA']; ring
      have o : (2 : ℝ) ^ 88 ≤ 2 ^ 90 := by norm_num
      have h1 : 2 ^ 88 ≤ A' := o.trans b4
      have h2 : 2 ^ 88 ≤ A := by rw [← eA']; exact h1.trans (le_mul_of_one_le_right A'0.le S0)
      have s0 : 0 < s := by rw [es]; positivity
      have hs : s ≤ 2 ^ 12 := by
        have := mul_le_mul_of_nonneg_left qY (by linarith only [L7] : 0 ≤ L)
        have m := mul_le_mul_of_nonneg_right (by linarith only [eL', B0] : A' ≤ L + 1) Yp.le
        rw [es]; linarith only [this, m, r1, kt' t, (by norm_num : (1 : ℝ) / 2 ^ 78 ≤ 1)]
      have l1 := inc_lim h1 h2 B0 B8.le s0 hs
      have l2 := inc_lim h2 h1 B0 B8.le s0 hs
      have l3 := co_lim h1 h2 B0 B8.le s0 hs
      have l4 := co_lim h2 h1 B0 B8.le s0 hs
      rw [← s1, ← s2] at l1 l2 l3 l4
      have r1 := betainc_add_betainc A0 B0 X0.le X1.le
      have r2 := betainc_add_betainc (x := 1 - Y) A'0 B0 (by linarith only [xlo, (by positivity : (0 : ℝ) < 1 / 2 ^ 1080)]) (by linarith only [Yp])
      rw [sub_sub_cancel] at r2
      have e4 : (1 : ℝ) / 2 ^ 4000 ≤ 1 / 2 ^ 1600 := by
        have h : ∀ n : ℕ, 1600 ≤ n → (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ 1600 := fun n h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
        exact h 4000 (by norm_num)
      unfold kV at k V0 ⊢
      simp only [Bool.false_eq_true, ite_false, sub_sub_cancel] at k V0 ⊢
      cases P : r.2.2.2 with
      | false =>
        rw [P] at k V0
        simp only [Bool.false_eq_true, ite_false] at k V0 ⊢
        refine ⟨?_, fun _ q => absurd (P.symm.trans q) (by decide), (fun q => absurd q (by decide)), (fun _ _ B1 => ?_), fun _ q => absurd (P.symm.trans q) (by decide)⟩
        swap
        · have m := k'.2.2.1 rfl P B1
          rw [sub_sub_cancel] at m
          have e1 : A * (1 - X) = A' * Y := by rw [eY, ← eA']; ring
          have m2 := mul_le_mul_of_nonneg_left (kt' t) B0.le
          have m3 := mul_pos B0 y0
          have m4 : 2 ^ 88 * (1 - X) ≤ A * (1 - X) := mul_le_mul_of_nonneg_right h2 y0.le
          have : val B * Y ≤ val B * (1 / 2 ^ 78) := m2
          linarith only [m, e1, this, m3, B0]
        exact k.near V0.1 V0.2 (by linarith only [l3, r1, r2, e4]) (by linarith only [l4, r1, r2, e4]) (by linarith only [l1, r1, r2, e0]) (by
          linarith only [l2, r1, r2, e0])
      | true =>
        rw [P] at k V0
        simp only [ite_true] at k V0 ⊢
        refine ⟨k.near V0.1 V0.2 (by linarith only [l1, e0]) (by linarith only [l2, e0]) (by linarith only [l3, e4]) (by linarith only [l4, e4]), fun _ _ B1 => ?_,
          (fun q => absurd q (by decide)), (fun _ q => absurd (P.symm.trans q) (by decide)), fun _ _ B1 => ?_⟩
        swap
        · have m := k'.2.2.2 rfl P B1
          rw [sub_sub_cancel] at m
          have e1 : A * (1 - X) = A' * Y := by rw [eY, ← eA']; ring
          have yY : 1 - X ≤ Y := by rw [eY]; have := mul_le_mul_of_nonneg_left S0 y0.le; linarith only [this]
          have := mul_le_mul_of_nonneg_left yY B0.le
          linarith only [m, e1, this]
        obtain ⟨m1, m2⟩ := k'.1 rfl P B1
        rw [sub_sub_cancel] at m1 m2
        have dd := dn_big (B := val B) (y := 1 - X) (Y := Y) A0 A'0 B0 B8.le y0 (by
          rw [eY]; have := mul_le_mul_of_nonneg_left S0 y0.le; linarith only [this]) (by linarith only [kt' t, (by norm_num : (1 : ℝ) / 2 ^ 78 < 1)])
          (by rw [eY, ← eA']; ring) (by linarith only [l1, e0])
        have d0 := dn_pos (a := val B) (b := A) B0 A0 y0 (by linarith only [X0])
        have u0 : (1 : ℝ) / 2 ^ 1500 + 1 / 2 ^ 1500 + 100 * (1 / 2 ^ 1590) + 100 * (1 / 2 ^ 1600) ≤ 1 / 2 ^ 1490 := by norm_num
        have u1 : (0 : ℝ) < 1 / 2 ^ 1500 := by positivity
        have u2 : (0 : ℝ) < 1 / 2 ^ 1590 := by positivity
        have near : |betainc (val B) A' Y - betainc (val B) A (1 - X)| ≤ 101 / 100 / 2 ^ 59 * betainc (val B) A' Y + 2 * (1 / 2 ^ 1600) :=
          abs_le.2 ⟨by linarith only [l1, l2, I, e0], by linarith only [l1, l2, I, e0]⟩
        refine ⟨fun K e => ?_, by linarith only [(abs_le.1 near).1, m2, dd, d0, u0, u1, u2, e0]⟩
        have := T (m1 K e) near
        rw [sub_add_sub_cancel] at this
        linarith only [this, m2, dd, d0, u0, u1, u2, e0]
  · -- far out
    rw [ker0_far (by rw [← eR]; exact c)]
    have r9 : 14995 / 10 ≤ L * (2 * Y / (1 + X)) := by
      rcases hR with ⟨fR, hR⟩ | ⟨-, hR⟩
      · have k := not_lt.1 (_root_.mt (lt_iff fR f1).2 c)
        rw [v1] at k
        linarith only [k, (abs_le.1 hR).2, r0, (by norm_num : (1 : ℝ) / 2 ^ 750 ≤ 1 / 100)]
      · linarith only [hR, (by norm_num : (1500 : ℝ) ≤ 2 ^ 1000)]
    have bf : bo = false := by
      cases bo
      · rfl
      · have a8 := h.a8
        simp only [ite_true] at a8
        have t : kbig a = false := by
          cases t : kbig a with
          | false => rfl
          | true => exact absurd (q.ye t).1 (by decide)
        have e := q.eA
        simp only [ite_true] at e
        rw [(q.no t).2.1] at e
        have y2 : 2 * Y / (1 + X) ≤ 2 := by rw [div_le_iff₀ x1, eY, (q.no t).1]; linarith only [X0]
        have := mul_le_mul (by linarith only [eL', e, a8, B8] : L ≤ 20) y2 q0.le (by norm_num)
        linarith only [this, r9]
    subst bf
    have a8 := h.a8
    simp only [Bool.false_eq_true, ite_false] at a8
    simp only [kV, Bool.false_eq_true, ite_false, add_zero]
    have r8 : 1499 ≤ 2 * (val a + (val B - 1) / 2) * (1 - X) / (1 + X) := by
      have e : 2 * (val a + (val B - 1) / 2) * (1 - X) / (1 + X) = (val a + (val B - 1) / 2) * (2 * (1 - X) / (1 + X)) := by ring
      have eA := q.eA
      simp only [Bool.false_eq_true, ite_false, add_zero] at eA
      cases t : kbig a with
      | false =>
        rw [e]
        rw [eL', eA, (q.no t).2.1, eY, (q.no t).1, mul_one] at r9
        linarith only [r9]
      | true =>
        obtain ⟨-, b2, b3, b4, -⟩ := q.ye t
        obtain ⟨g, eg⟩ : ∃ g, g = 2 * (1 - X) / (1 + X) := ⟨_, rfl⟩
        have g0 : 0 < g := by rw [eg]; positivity
        have e2 : 2 * Y / (1 + X) = S * g := by rw [eY, eg]; ring
        rw [e2] at r9
        rw [e, ← eg, ← b3]
        have Sg : 0 < S * g := mul_pos (by linarith only [S0]) g0
        have m := mul_le_mul_of_nonneg_right S0 g0.le
        have n := mul_le_mul_of_nonneg_right b4 Sg.le
        have n2 := mul_le_mul_of_nonneg_right (by linarith only [eL', B8] : L ≤ A' + 4) Sg.le
        have n3 := mul_le_mul_of_nonneg_right (by linarith only [B0] : -1 ≤ (val B - 1) / 2) g0.le
        have n4 := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 20 ≤ 2 ^ 90) Sg.le
        linarith only [r9, m, n, n2, n3, n4]
    obtain ⟨c8, -, -, cB, Bc⟩ := cR_spec h.fB B0 B8
    have hG : ggG (cN B) (val a) (val B) ≤ 4 := by
      refine ggG_le a8 h.fB B0 B8 ?_
      cases t : kbig a with
      | true => exact .inl ((big_iff h.fa).1 t).le
      | false =>
        have e := q.eA
        simp only [Bool.false_eq_true, ite_false, add_zero] at e
        rw [(q.no t).2.1] at e
        exact .inr ⟨_, by rw [← e]; exact q.hl⟩
    have V := far_le c8 cB Bc a8 B0 X0 X1 hG r8
    have V0 := betainc_nonneg (a := val a) (b := val B) (by linarith only [a8]) B0 X0.le X1.le
    have V1 := betainc_le_one (a := val a) (b := val B) (by linarith only [a8]) B0 X0.le X1.le
    have e0 : (0 : ℝ) < 1 / 2 ^ 1600 := by positivity
    refine ⟨?_, (fun _ q => absurd q (by simp)), (fun q => absurd q (by decide)), (fun _ _ B1 => ?_), fun _ q => absurd q (by simp)⟩
    swap
    · rw [le_div_iff₀ x1] at r8
      linarith only [r8, X0, B1, B8, y0, mul_pos B0 y0]
    exact (kZ (co := true) (P := false) V0 (V.trans (by norm_num))).near V0 V1 (by linarith only [V0, e0]) (by linarith only [V0, e0]) (by
      linarith only [V1, e0]) (by linarith only [V1, e0])

end Mathri.Special.BetaincReg.F64
