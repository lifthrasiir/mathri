/-
The parts of `lambertw0f` and `lambertwm1f` against `W₀` and `W₋₁`: each binary64 value within
`2^-26` of the result, relatively (`relOK`), so that its rounding to binary32 is within an ulp
(`relOK.close`).
-/
module

public import Mathri.Special.Lambertw0.F32.Fn
import Mathri.Special.Lambertw0.F32.Cert
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Sqrt
import Mathri.F32.EFT
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Lambertw0

open Mathri.Real Mathri.F64 Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- `z` is close enough to `y`. -/
def relOK (z : Binary64) (y : ℝ) : Prop := Fin64 z ∧ |val z - y| ≤ 1 / 2 ^ 26 * |y| + 1 / 2 ^ 200

theorem relOK.neg {z : Binary64} {y : ℝ} (h : relOK z y) : relOK (-z) (-y) := by
  refine ⟨neg_fin h.1, ?_⟩
  rw [val_neg h.1, abs_neg, show -val z - -y = -(val z - y) by ring, abs_neg]; exact h.2

theorem relOK.close {z : Binary64} {y : ℝ} (h : relOK z y) (hy : |y| ≤ 200) :
    F32.Fin32 (rndF z) ∧ |F32.val (rndF z) - y| ≤ 2 ^ (0 : ℤ) * F32.ulp y := by
  obtain ⟨fz, h1⟩ := h
  obtain ⟨c, hc, hcu, hcs, -⟩ := F32.ulp_spec y
  have g1 : (1 : ℝ) / 2 ^ 149 ≤ F32.ulp y := by
    rw [hcu, show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) hc
  have g2 : |y| ≤ 2 ^ 24 * F32.ulp y := by
    rw [hcu]; refine hcs.le.trans (le_of_eq ?_)
    rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
  have hz : |val z| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val z) y
    have b : (400 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, h1, hy, b]
  obtain ⟨fr, vr⟩ := rnd_spec fz hz
  refine ⟨fr, ?_⟩
  rw [vr, zpow_zero, one_mul]
  refine F32.faithful_of_le le_rfl ?_
  linarith only [h1, g1, g2, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 * (1 / 2 ^ 149))]

/-- An absolute error, for a result not near zero. -/
theorem relOK_of_abs {z : Binary64} {y : ℝ} (fz : Fin64 z) (hy : 1 / 10 ≤ |y|)
    (h : |val z - y| ≤ 3 / 2 ^ 31) : relOK z y :=
  ⟨fz, by linarith only [hy, h, (by norm_num : (3 : ℝ) / 2 ^ 31 ≤ 1 / 2 ^ 26 * (1 / 10)),
    (by positivity : (0 : ℝ) < 1 / 2 ^ 200)]⟩

/-- The product by `16`. -/
theorem mul16 {r : Binary64} {p w : ℝ} (fr : Fin64 r) (hp : |p| ≤ 110) (h1 : |16 * val r - p| ≤ 1 / 2 ^ 32)
    (h2 : |p - w| ≤ 1 / 2 ^ 30) :
    Fin64 (f64w w16 * r) ∧ |val (f64w w16 * r) - w| ≤ 3 / 2 ^ 31 := by
  obtain ⟨f16, v16⟩ := of_decodes (w := w16) (q := 16) (by decide +kernel)
  push_cast at v16
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  obtain ⟨fm, em, -⟩ := rn_mul f16 fr (A := 16) (B := 10) (by rw [v16]; norm_num)
    (by rw [abs_le]; constructor <;> linarith only [a1, a2, p1, p2]) (by norm_num)
  refine ⟨fm, ?_⟩
  rw [v16] at em
  have em' := weaken_η em
  have h3 : |16 * val r| ≤ 111 := by rw [abs_le]; constructor <;> linarith only [a1, a2, p1, p2]
  have em2 : |val (f64w w16 * r) - 16 * val r| ≤ 1 / 2 ^ 45 := by linarith only [em', h3]
  obtain ⟨c1, c2⟩ := abs_le.1 em2
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, c1, c2]

/-! ## The logarithm -/

theorem lg_err {d : Binary64} (fd : Fin64 d) (h0 : 0 < val d) (h : |Real.log (val d)| ≤ 104) :
    Fin64 (lg d) ∧ |val (lg d) - Real.log (val d)| ≤ 1 / 2 ^ 44 := by
  obtain ⟨fL, eL⟩ := Log.F64.Inst.p0NoFma.sound.1 d fd h0
  rw [show Log.F64.Inst.p0NoFma.p = 0 from rfl, zpow_zero, one_mul] at eL
  refine ⟨fL, eL.trans ?_⟩
  by_cases hz : Real.log (val d) = 0
  · have := Formats.BinaryInterchange.Model.ulpAt_mono fmt (x := Real.log (val d)) (y := 1)
      (by rw [hz, abs_zero]; exact abs_nonneg _)
    exact this.trans ((ulp_le_of_lt (v := 1) one_ne_zero (E := 1) (by norm_num) (by norm_num)).trans (by norm_num))
  · refine (ulp_le_of_lt hz (E := 7) (by norm_num) (h.trans_lt (by norm_num))).trans ?_
    norm_num

/-- The words of the ends of the rows. -/
private theorem wa1 : wordAbs 0x3fec000000000000 = 7 / 8 := by unfold wordAbs; norm_num
private theorem wa2 : wordAbs 0x4058000000000000 = 96 := by unfold wordAbs; norm_num
private theorem wa3 : wordAbs 0x3ffa000000000000 = 13 / 8 := by unfold wordAbs; norm_num
private theorem wa4 : wordAbs 0x405a000000000000 = 104 := by unfold wordAbs; norm_num
private theorem wa5 : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
private theorem wa6 : wordAbs 0x3ff4000000000000 = 5 / 4 := by unfold wordAbs; norm_num
private theorem wa7 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

private theorem κ_ge (i : ℕ) : (1 : ℝ) / 4 ≤ rκ i := by
  unfold rκ; push_cast
  have : (1 : ℝ) ≤ 2 ^ (i / 8) := one_le_pow₀ (by norm_num)
  linarith only [this]

private theorem word_of_ge {z : Binary64} (fz : Fin64 z) (h : 1 / 2 ≤ val z) :
    0x3fe0000000000000 ≤ ExecFloat.Binary.toNatBits z := by
  by_contra k
  have h1 := toNatBits_lt64 z
  have := (word_cmp fz (c := 0x3fe0000000000000) (by norm_num)).1 (by omega)
  rw [wa5, abs_of_pos (by linarith only [h])] at this; linarith only [this, h]

private theorem A_log {e : WCell} (h : e.kind = 0) (v : ℝ) : e.A v = -e.σ * (e.κ * (e.C + v) + e.o) := by
  simp only [WCell.A, h, ite_true]
private theorem A_t {e : WCell} (h : e.kind = 1) (v : ℝ) :
    e.A v = 1 - Real.log (1 - (e.κ * (e.C + v)) ^ 2 / 2) := by
  simp only [WCell.A, h, one_ne_zero, ite_false]

/-- `W₀` from `log x + 3`. -/
theorem log_row {d : Binary64} (fd : Fin64 d) (h0 : 1 / 8 ≤ val d) (h1 : Real.log (val d) ≤ 89)
    {w : ℝ} (hw : 0 < w) (hwe : Real.log w + w = Real.log (val d)) :
    Fin64 (ev (rowBody F32.Data.TL 0) (lg d + f64w w3)) ∧
      |val (ev (rowBody F32.Data.TL 0) (lg d + f64w w3)) - w| ≤ 3 / 2 ^ 31 := by
  have hd0 : 0 < val d := by linarith only [h0]
  have l2 := Real.log_two_lt_d9
  have hlow : -(2.08) ≤ Real.log (val d) := by
    have := Real.log_le_log (by norm_num) h0
    rw [show (1 : ℝ) / 8 = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith only [this, l2]
  obtain ⟨fL, eL⟩ := lg_err fd hd0 (by rw [abs_le]; constructor <;> linarith only [hlow, h1])
  obtain ⟨f3, v3⟩ := of_decodes (w := w3) (q := 3) (by decide +kernel)
  push_cast at v3
  obtain ⟨e1, e2⟩ := abs_le.1 eL
  obtain ⟨fz, ez, -⟩ := rn_add fL f3 (A := 90) (B := 3)
    (by rw [abs_le]; constructor <;> linarith only [e1, e2, hlow, h1]) (by rw [v3]; norm_num) (by norm_num)
  have ez' := weaken_η ez
  rw [v3] at ez'
  have hs : |val (lg d) + 3| ≤ 93 := by rw [abs_le]; constructor <;> linarith only [e1, e2, hlow, h1]
  set z := lg d + f64w w3
  have ez2 : |val z - (val (lg d) + 3)| ≤ 1 / 2 ^ 46 := by linarith only [ez', hs]
  obtain ⟨g1, g2⟩ := abs_le.1 ez2
  obtain ⟨i0, i1, hi⟩ := rowI_cell fz (a := 0x3fec000000000000) (b := 0x4058000000000000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [wa1]; linarith only [g1, e1, hlow])
    (by rw [wa2]; linarith only [g2, e2, h1])
  norm_num at i0 i1
  obtain ⟨e, he, hk, hσ, ho⟩ := F32.Cert.rowsL _ i0 i1
  obtain ⟨v, -, hζ, p0, p1, -, hS, fr, er⟩ := rowK_spec he fz
    (by rw [abs_le]; constructor <;> linarith only [g1, g2, e1, e2, hlow, h1]) hi
    (ζ := Real.log (val d) + 3) (by
      have := κ_ge (rowI z)
      rw [abs_le]; constructor <;> linarith only [g1, g2, e1, e2, this])
  rw [A_log hk, hζ, hσ, ho] at hS
  push_cast at hS
  have hn := near_plus p0 hw (S := Real.log (pv e.P v) + pv e.P v - Real.log (val d)) (by rw [hwe]; ring)
  have hn2 : |pv e.P v - w| ≤ 1 / 2 ^ 30 := by
    refine hn.trans (le_trans (le_of_eq ?_) (hS.trans (by norm_num)))
    congr 1; ring
  rw [rowBody_eq (n := 64) (by decide +kernel) (by norm_num)
    (word_of_ge fz (by linarith only [g1, e1, hlow])) (by omega)]
  exact mul16 fr (by rw [abs_of_pos p0]; linarith only [p1]) er hn2

/-- `-W₋₁` from `-log (-x)`. -/
theorem log_row_m {d : Binary64} (fd : Fin64 d) (h0 : 0 < val d) (h1 : 1635 / 1000 ≤ -Real.log (val d))
    (h2 : -Real.log (val d) ≤ 1035 / 10) {w : ℝ} (hw : 1 ≤ w) (hwe : Real.log w - w = Real.log (val d)) :
    Fin64 (ev (rowBody F32.Data.TM 0) (-lg d)) ∧
      |val (ev (rowBody F32.Data.TM 0) (-lg d)) - w| ≤ 3 / 2 ^ 31 := by
  obtain ⟨fL, eL⟩ := lg_err fd h0 (by rw [abs_le]; constructor <;> linarith only [h1, h2])
  obtain ⟨e1, e2⟩ := abs_le.1 eL
  have fz : Fin64 (-lg d) := neg_fin fL
  have vz : val (-lg d) = -val (lg d) := val_neg fL
  set z := -lg d
  obtain ⟨i0, i1, hi⟩ := rowI_cell fz (a := 0x3ffa000000000000) (b := 0x405a000000000000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [wa3, vz]; linarith only [e2, h1])
    (by rw [wa4, vz]; linarith only [e1, h2])
  norm_num at i0 i1
  obtain ⟨e, he, hk, hσ, ho, hc⟩ := F32.Cert.rowsM _ i0 i1
  obtain ⟨v, -, hζ, p0, p1, hside, hS, fr, er⟩ := rowK_spec he fz
    (by rw [vz, abs_le]; constructor <;> linarith only [e1, e2, h1, h2]) hi (ζ := -Real.log (val d)) (by
      have := κ_ge (rowI z)
      rw [vz, abs_le]; constructor <;> linarith only [e1, e2, this])
  rw [A_log hk, hζ, hσ, ho] at hS
  push_cast at hS
  have hp : 1 + 1 / 2 ≤ pv e.P v := by
    rcases hside with k | k | k
    · rw [hσ] at k; norm_num at k
    · linarith only [k.2]
    · exact absurd (hc.trans k.1) (lt_irrefl _)
  have hn := near_above hw (g := 1 / 2) (B := 1 / 2 ^ 34) (S := Real.log (pv e.P v) - pv e.P v - Real.log (val d))
    (by norm_num) (by norm_num) hp (by norm_num) (by
      refine le_trans (le_of_eq ?_) (hS.trans ?_)
      · congr 1; ring
      · norm_num) (by norm_num) (by rw [hwe]; ring)
  rw [rowBody_eq (n := 64) (by decide +kernel) (by norm_num)
    (word_of_ge fz (by rw [vz]; linarith only [e2, h1])) (by omega)]
  exact mul16 fr (by rw [abs_of_pos p0]; linarith only [p1]) er (hn.trans (by norm_num))

/-! ## Around `-1/e` -/

private theorem e_word : |(6121026514868073 / 2251799813685248 : ℝ) - Real.exp 1| ≤ 1 / 2 ^ 52 := by
  obtain ⟨a, b⟩ := abs_le.1 Real.exp_one_near_20
  rw [abs_le]; constructor <;> linarith only [a, b]

/-- `t` within `2^-36` of `τ = √(2(e·d + 1))`, and closer from `1/2` on. -/
theorem tV_err {d : Binary64} (fd : Fin64 d) (h0 : 3 / 2 ^ 26 ≤ Real.exp 1 * val d + 1) (h1 : |val d| ≤ 1 / 2) :
    Fin64 (tV d) ∧ |val (tV d) - √(2 * (Real.exp 1 * val d + 1))| ≤ 1 / 2 ^ 36 ∧
      (1 / 2 ≤ √(2 * (Real.exp 1 * val d + 1)) → |val (tV d) - √(2 * (Real.exp 1 * val d + 1))| ≤ 1 / 2 ^ 46) := by
  have hE1 := Real.exp_one_gt_d9
  have hE2 := Real.exp_one_lt_d9
  obtain ⟨fE, vE⟩ := of_decodes (w := wE) (q := 6121026514868073 / 2251799813685248) (by decide +kernel)
  obtain ⟨fo, vo⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at vE vo
  -- `e` to the last bit
  have hEw : |(6121026514868073 / 2251799813685248 : ℝ) - Real.exp 1| ≤ 1 / 2 ^ 52 := e_word
  obtain ⟨d1, d2⟩ := abs_le.1 h1
  obtain ⟨fm, em, am⟩ := rn_mul fE fd (A := 3) (B := 1 / 2) (by rw [vE]; norm_num) h1 (by norm_num)
  obtain ⟨fa, ea, aa⟩ := rn_add fm fo am (B := 1) (by rw [vo]; norm_num) (by norm_num)
  obtain ⟨fb, eb, -⟩ := rn_add fa fa aa aa (by norm_num)
  have em' := weaken_η em
  have ea' := weaken_η ea
  have eb' := weaken_η eb
  rw [vE] at em'
  rw [vo] at ea'
  have q1 : |(6121026514868073 / 2251799813685248 : ℝ) * val d| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [h1]
  have q2 : |(6121026514868073 / 2251799813685248 : ℝ) * val d - Real.exp 1 * val d| ≤ 1 / 2 ^ 53 := by
    rw [← sub_mul, abs_mul]
    refine (mul_le_mul hEw h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  set A := Real.exp 1 * val d + 1 with hA
  have hA2 : A ≤ 3 := by
    have : Real.exp 1 * val d ≤ Real.exp 1 * (1 / 2) := mul_le_mul_of_nonneg_left d2 (Real.exp_pos _).le
    linarith only [this, hE2, hA]
  set m := f64w wE * d
  set a := m + f64w wOne64
  have em2 : |val m - Real.exp 1 * val d| ≤ 17 / 10 / 2 ^ 52 := by
    have := abs_sub_le (val m) (6121026514868073 / 2251799813685248 * val d) (Real.exp 1 * val d)
    linarith only [this, em', q1, q2]
  obtain ⟨b1, b2⟩ := abs_le.1 em2
  have q3 : |val m + 1| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith only [b1, b2, hA, hA2, h0]
  have ea2 : |val a - A| ≤ 1 / 2 ^ 50 := by
    have t : |val a - (val m + 1)| ≤ 21 / 10 / 2 ^ 52 := by linarith only [ea', q3]
    obtain ⟨c1, c2⟩ := abs_le.1 t
    rw [abs_le]; constructor <;> linarith only [b1, b2, c1, c2, hA]
  obtain ⟨c1, c2⟩ := abs_le.1 ea2
  have q4 : |val a + val a| ≤ 7 := by
    rw [abs_le]; constructor <;> linarith only [c1, c2, hA2, h0]
  have eb2 : |val (a + a) - 2 * A| ≤ 1 / 2 ^ 48 := by
    have t : |val (a + a) - (val a + val a)| ≤ 1 / 2 ^ 50 := by linarith only [eb', q4]
    obtain ⟨g1, g2⟩ := abs_le.1 t
    rw [abs_le]; constructor <;> linarith only [c1, c2, g1, g2]
  obtain ⟨g1, g2⟩ := abs_le.1 eb2
  set b := a + a
  have hb0 : 0 ≤ val b := by linarith only [g1, h0]
  have fs : Fin64 (ExecFloat.Binary.sqrt b) := sqrt_fin fb hb0
  have es : |val (ExecFloat.Binary.sqrt b) - √(val b)| ≤ u * |√(val b)| + η := by
    rw [sqrt_val fb hb0]; exact roundAt_err _
  have es' := weaken_η es
  have hsb : √(val b) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [g2, hA2]⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at es'
  set τ := √(2 * A) with hτ
  have hτ0 : 1 / 3500 ≤ τ := Real.le_sqrt_of_sq_le (by linarith only [h0, (by norm_num : ((1 : ℝ) / 3500) ^ 2 ≤ 2 * (3 / 2 ^ 26))])
  have hτp : 0 < τ := lt_of_lt_of_le (by positivity) hτ0
  have hτ2 : τ * τ = 2 * A := Real.mul_self_sqrt (by linarith only [h0])
  have hb2 : √(val b) * √(val b) = val b := Real.mul_self_sqrt hb0
  have hsb0 := Real.sqrt_nonneg (val b)
  -- `|√b - τ|·τ ≤ |b - 2A|`
  have hdiff : |√(val b) - τ| * τ ≤ 1 / 2 ^ 48 := by
    have k : |√(val b) - τ| * (√(val b) + τ) = |val b - 2 * A| := by
      rw [← abs_of_pos (by linarith only [hsb0, hτp] : 0 < √(val b) + τ), ← abs_mul]
      congr 1; linear_combination hb2 - hτ2
    have k2 : |√(val b) - τ| * τ ≤ |√(val b) - τ| * (√(val b) + τ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsb0]) (abs_nonneg _)
    linarith only [k, k2, eb2]
  have hT : tV d = ExecFloat.Binary.sqrt b := rfl
  rw [hT]
  have tri := abs_sub_le (val (ExecFloat.Binary.sqrt b)) (√(val b)) τ
  refine ⟨fs, ?_, fun hh => ?_⟩
  · have k3 := mul_le_mul_of_nonneg_left hτ0 (abs_nonneg (√(val b) - τ))
    nlinarith only [k3, hdiff, tri, es', hsb]
  · have k3 := mul_le_mul_of_nonneg_left hh (abs_nonneg (√(val b) - τ))
    nlinarith only [k3, hdiff, tri, es', hsb]

/-- What `τ` satisfies. -/
private theorem τ_facts {d : ℝ} (hd : d < 0) (h0 : 0 ≤ Real.exp 1 * d + 1) :
    0 ≤ √(2 * (Real.exp 1 * d + 1)) ∧ √(2 * (Real.exp 1 * d + 1)) ^ 2 = 2 * (Real.exp 1 * d + 1) ∧
      1 - Real.log (1 - √(2 * (Real.exp 1 * d + 1)) ^ 2 / 2) = -Real.log (-d) := by
  have h2 : √(2 * (Real.exp 1 * d + 1)) ^ 2 = 2 * (Real.exp 1 * d + 1) := Real.sq_sqrt (by linarith only [h0])
  refine ⟨Real.sqrt_nonneg _, h2, ?_⟩
  rw [h2, show 1 - 2 * (Real.exp 1 * d + 1) / 2 = Real.exp 1 * -d by ring,
    Real.log_mul (Real.exp_ne_zero 1) (by linarith only [hd]), Real.log_exp]
  ring

/-- `-W₀` from `t`. -/
theorem t_row_p {d : Binary64} (fd : Fin64 d) (h0 : 1 / 8 + 1 / 2 ^ 40 ≤ Real.exp 1 * val d + 1)
    (h1 : val d ≤ -(1 / 8)) (h2 : -(1 / 2) ≤ val d) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hwe : Real.log w - w = Real.log (-val d)) :
    Fin64 (ev (rowBody F32.Data.TT 0) (tV d)) ∧ |val (ev (rowBody F32.Data.TT 0) (tV d)) - w| ≤ 3 / 2 ^ 31 := by
  have hE1 := Real.exp_one_gt_d9
  obtain ⟨t0, t2, tA⟩ := τ_facts (d := val d) (by linarith only [h1])
    (le_trans (by norm_num) h0)
  obtain ⟨fz, -, ez⟩ := tV_err fd (le_trans (by norm_num) h0) (abs_le.2 ⟨h2, by linarith only [h1]⟩)
  set τ := √(2 * (Real.exp 1 * val d + 1)) with hτ
  have hA : Real.exp 1 * val d ≤ -(27 / 80) := by nlinarith only [hE1, h1]
  have t3 : 1 / 2 + 1 / 2 ^ 45 ≤ τ := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by norm_num))); norm_num
  have t4 : τ ≤ 6 / 5 := by nlinarith only [t2, hA, t0]
  have ez := ez (le_trans (by norm_num) t3)
  obtain ⟨g1, g2⟩ := abs_le.1 ez
  set z := tV d
  have z0 : 1 / 2 ≤ val z := by linarith only [g1, t3]
  obtain ⟨i0, i1, hi⟩ := rowI_cell fz (a := 0x3fe0000000000000) (b := 0x3ff4000000000000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [wa5]; exact z0)
    (by rw [wa6]; linarith only [g2, t4])
  norm_num at i1
  obtain ⟨e, he, hk, hσ, ho, hc⟩ := F32.Cert.rowsP _ (Nat.zero_le _) i1
  obtain ⟨v, -, hζ, p0, p1, hside, hS, fr, er⟩ := rowK_spec he fz
    (by rw [abs_le]; constructor <;> linarith only [z0, g2, t4]) hi (ζ := τ) (by
      have := κ_ge (rowI z)
      rw [abs_le]; constructor <;> linarith only [g1, g2, this])
  rw [A_t hk, hζ, tA, hσ] at hS
  push_cast at hS
  have hp : pv e.P v ≤ 1 - 1 / 4 := by
    rcases hside with k | k | k
    · rw [hσ] at k; norm_num at k
    · exact absurd (hc.trans k.1) (lt_irrefl _)
    · linarith only [k.2]
  have hn := near_below p0 hw hw1 (g := 1 / 4) (B := 1 / 2 ^ 34)
    (S := Real.log (pv e.P v) - pv e.P v - Real.log (-val d)) (by norm_num) hp (by norm_num) (by
      refine le_trans (le_of_eq ?_) hS
      congr 1; ring) (by norm_num) (by rw [hwe]; ring)
  rw [rowBody_eq (n := 32) (by decide +kernel) (by norm_num) (word_of_ge fz z0) (by omega)]
  exact mul16 fr (by rw [abs_of_pos p0]; linarith only [p1]) er (hn.trans (by norm_num))

/-- `-W₋₁` from `t`. -/
theorem t_row_n {d : Binary64} (fd : Fin64 d) (h0 : 1 / 8 + 1 / 2 ^ 40 ≤ Real.exp 1 * val d + 1)
    (h1 : val d ≤ -(3 / 16)) (h2 : -(1 / 2) ≤ val d) {w : ℝ} (hw1 : 1 ≤ w)
    (hwe : Real.log w - w = Real.log (-val d)) :
    Fin64 (ev (rowBody F32.Data.TT 16) (tV d)) ∧ |val (ev (rowBody F32.Data.TT 16) (tV d)) - w| ≤ 3 / 2 ^ 31 := by
  have hE1 := Real.exp_one_gt_d9
  obtain ⟨t0, t2, tA⟩ := τ_facts (d := val d) (by linarith only [h1])
    (le_trans (by norm_num) h0)
  obtain ⟨fz, -, ez⟩ := tV_err fd (le_trans (by norm_num) h0) (abs_le.2 ⟨h2, by linarith only [h1]⟩)
  set τ := √(2 * (Real.exp 1 * val d + 1)) with hτ
  have hA : Real.exp 1 * val d ≤ -(509 / 1000) := by nlinarith only [hE1, h1]
  have t3 : 1 / 2 + 1 / 2 ^ 45 ≤ τ := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by norm_num))); norm_num
  have t4 : τ ≤ 995 / 1000 := by nlinarith only [t2, hA, t0]
  have ez := ez (le_trans (by norm_num) t3)
  obtain ⟨g1, g2⟩ := abs_le.1 ez
  set z := tV d
  have z0 : 1 / 2 ≤ val z := by linarith only [g1, t3]
  obtain ⟨i0, i1, hi⟩ := rowI_cell fz (a := 0x3fe0000000000000) (b := 0x3ff0000000000000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [wa5]; exact z0)
    (by rw [wa7]; linarith only [g2, t4])
  norm_num at i1
  obtain ⟨e, he, hk, hσ, ho, hc⟩ := F32.Cert.rowsN _ (Nat.zero_le _) i1
  obtain ⟨v, -, hζ, p0, p1, hside, hS, fr, er⟩ := rowK_spec he fz
    (by rw [abs_le]; constructor <;> linarith only [z0, g2, t4]) hi (ζ := τ) (by
      have := κ_ge (rowI z)
      rw [abs_le]; constructor <;> linarith only [g1, g2, this])
  rw [A_t hk, hζ, tA, hσ] at hS
  push_cast at hS
  have hp : 1 + 1 / 2 ≤ pv e.P v := by
    rcases hside with k | k | k
    · rw [hσ] at k; norm_num at k
    · linarith only [k.2]
    · exact absurd (hc.trans k.1) (lt_irrefl _)
  have hn := near_above hw1 (g := 1 / 2) (B := 1 / 2 ^ 34)
    (S := Real.log (pv e.P v) - pv e.P v - Real.log (-val d)) (by norm_num) (by norm_num) hp (by norm_num) (by
      refine le_trans (le_of_eq ?_) hS
      congr 1; ring) (by norm_num) (by rw [hwe]; ring)
  rw [rowBody_eq (n := 32) (by decide +kernel) (by norm_num) (word_of_ge fz z0) (by omega)]
  exact mul16 fr (by rw [abs_of_pos p0]; linarith only [p1]) er (hn.trans (by norm_num))

/-- `t` near `0`. -/
private theorem small_t {d : Binary64} (fd : Fin64 d) (h0 : 3 / 2 ^ 26 ≤ Real.exp 1 * val d + 1)
    (h1 : Real.exp 1 * val d + 1 ≤ 1 / 8 - 1 / 2 ^ 36) (h2 : |val d| ≤ 1 / 2) :
    Fin64 (tV d) ∧ |val (tV d)| ≤ 1 / 2 ∧ 1 / 3500 ≤ √(2 * (Real.exp 1 * val d + 1)) ∧
      √(2 * (Real.exp 1 * val d + 1)) ≤ 1 / 2 ∧
      |val (tV d) - √(2 * (Real.exp 1 * val d + 1))| ≤ 1 / 2 ^ 36 := by
  obtain ⟨fz, ez, -⟩ := tV_err fd h0 h2
  set τ := √(2 * (Real.exp 1 * val d + 1))
  have a : 1 / 3500 ≤ τ := Real.le_sqrt_of_sq_le
    (by linarith only [h0, (by norm_num : ((1 : ℝ) / 3500) ^ 2 ≤ 2 * (3 / 2 ^ 26))])
  have b : τ ≤ 1 / 2 - 1 / 2 ^ 36 := Real.sqrt_le_iff.2 ⟨by norm_num,
    by linarith only [h1, (by norm_num : 2 * ((1 : ℝ) / 8 - 1 / 2 ^ 36) ≤ (1 / 2 - 1 / 2 ^ 36) ^ 2)]⟩
  obtain ⟨g1, g2⟩ := abs_le.1 ez
  exact ⟨fz, by rw [abs_le]; constructor <;> linarith only [a, b, g1, g2], a, by linarith only [b], ez⟩

/-- `-W₀` near `-1/e`. -/
theorem small_p {d : Binary64} (fd : Fin64 d) (h0 : 3 / 2 ^ 26 ≤ Real.exp 1 * val d + 1)
    (h1 : Real.exp 1 * val d + 1 ≤ 1 / 8 - 1 / 2 ^ 36) (h2 : |val d| ≤ 1 / 2) (hd : val d < 0) {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hwe : Real.log w - w = Real.log (-val d)) :
    Fin64 (smallK F32.Data.S (tV d)) ∧ |val (smallK F32.Data.S (tV d)) - w| ≤ 3 / 2 ^ 31 := by
  obtain ⟨fz, hz, a, b, ez⟩ := small_t fd h0 h1 h2
  obtain ⟨t0, -, tA⟩ := τ_facts hd (le_trans (by norm_num) h0)
  set τ := √(2 * (Real.exp 1 * val d + 1))
  obtain ⟨p, p0, p1, -, hS, fr, er⟩ := smallK_spec F32.Cert.rS fz hz (by rw [abs_of_nonneg t0]; exact b) ez
  rw [tA, abs_of_nonneg t0] at hS
  have hτ : 0 < τ := lt_of_lt_of_le (by norm_num) a
  have e8 : 4 * (1 / 2 ^ 38 * τ) / (τ / 2) = 1 / 2 ^ 35 := by field_simp; norm_num
  have hn := near_below p0 hw hw1 (g := τ / 2) (B := 1 / 2 ^ 38 * τ) (S := Real.log p - p - Real.log (-val d))
    (by linarith only [hτ]) (p1 t0) (by positivity) (by
      refine le_trans (le_of_eq ?_) hS
      congr 1) (by rw [e8]; linarith only [a]) (by rw [hwe]; ring)
  rw [e8] at hn
  exact ⟨fr, by have := abs_sub_le (val (smallK F32.Data.S (tV d))) p w; linarith only [this, er, hn]⟩

/-- `-W₋₁` near `-1/e`. -/
theorem small_n {d : Binary64} (fd : Fin64 d) (h0 : 3 / 2 ^ 26 ≤ Real.exp 1 * val d + 1)
    (h1 : Real.exp 1 * val d + 1 ≤ 1 / 8 - 1 / 2 ^ 36) (h2 : |val d| ≤ 1 / 2) (hd : val d < 0) {w : ℝ}
    (hw1 : 1 ≤ w) (hwe : Real.log w - w = Real.log (-val d)) :
    Fin64 (smallK F32.Data.S (-tV d)) ∧ |val (smallK F32.Data.S (-tV d)) - w| ≤ 3 / 2 ^ 31 := by
  obtain ⟨fz, hz, a, b, ez⟩ := small_t fd h0 h1 h2
  obtain ⟨t0, -, tA⟩ := τ_facts hd (le_trans (by norm_num) h0)
  set τ := √(2 * (Real.exp 1 * val d + 1))
  obtain ⟨p, p0, -, p1, hS, fr, er⟩ := smallK_spec F32.Cert.rS (neg_fin fz) (τ := -τ)
    (by rw [val_neg fz, abs_neg]; exact hz) (by rw [abs_neg, abs_of_nonneg t0]; exact b)
    (by rw [val_neg fz, show -val (tV d) - -τ = -(val (tV d) - τ) by ring, abs_neg]; exact ez)
  rw [neg_sq, tA, abs_neg, abs_of_nonneg t0] at hS
  have hτ : 0 < τ := lt_of_lt_of_le (by norm_num) a
  have e8 : 8 * (1 / 2 ^ 38 * τ) / (τ / 2) = 1 / 2 ^ 34 := by field_simp; norm_num
  have hn := near_above (p := p) hw1 (g := τ / 2) (B := 1 / 2 ^ 38 * τ) (S := Real.log p - p - Real.log (-val d))
    (by linarith only [hτ]) (by linarith only [b]) (by linarith only [p1 (by linarith only [t0])])
    (by positivity) (by
      refine le_trans (le_of_eq ?_) hS
      congr 1) (by rw [e8]; linarith only [a]) (by rw [hwe]; ring)
  rw [e8] at hn
  exact ⟨fr, by have := abs_sub_le (val (smallK F32.Data.S (-tV d))) p w; linarith only [this, er, hn]⟩

/-! ## The equations in logarithms -/

theorem pos_log {x W : ℝ} (hx : 0 < x) (h : W * Real.exp W = x) : 0 < W ∧ Real.log W + W = Real.log x := by
  have hW : 0 < W := by
    by_contra k
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 k) (Real.exp_pos W).le
    linarith only [this, h, hx]
  exact ⟨hW, by rw [← h, Real.log_mul hW.ne' (Real.exp_ne_zero W), Real.log_exp]⟩

theorem neg_log {x W : ℝ} (hx : x < 0) (h : W * Real.exp W = x) :
    -x ≤ -W ∧ Real.log (-W) - -W = Real.log (-x) := by
  have hW : 0 < -W := by
    by_contra k
    have := mul_nonneg (by linarith only [k] : 0 ≤ W) (Real.exp_pos W).le
    linarith only [this, h, hx]
  have e1 : Real.exp W ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hW])
  refine ⟨by rw [← h]; nlinarith only [e1, hW], ?_⟩
  rw [← h, ← neg_mul, Real.log_mul hW.ne' (Real.exp_ne_zero W), Real.log_exp]; ring

/-! ## Words -/

theorem le_of_word {x : Binary32} (fx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ c) : |F32.val x| ≤ F32.wordAbs32 c := by
  obtain ⟨a, b, -⟩ := F32.word_cmp32 fx hc
  rcases lt_or_eq_of_le h with k | k
  · exact (a k).le
  · exact (b k).le

theorem ge_of_word {x : Binary32} (fx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : F32.wordAbs32 c ≤ |F32.val x| := by
  obtain ⟨-, b, a⟩ := F32.word_cmp32 fx hc
  rcases lt_or_eq_of_le h with k | k
  · exact (a k).le
  · exact (b k.symm).ge

theorem wordAbs_in : F32.wordAbs32 0x3ebc5ab1 = 12343985 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
theorem wordAbs_out : F32.wordAbs32 0x3ebc5ab2 = 12343986 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
theorem wordAbs_half0 : F32.wordAbs32 0x3ea4cf5b = 10800987 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
theorem wordAbs_half1 : F32.wordAbs32 0x3ea4cf5c = 10800988 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
theorem wordAbs_8 : F32.wordAbs32 0x3e000000 = 1 / 8 := by unfold F32.wordAbs32; norm_num
theorem wordAbs_316 : F32.wordAbs32 0x3e400000 = 3 / 16 := by unfold F32.wordAbs32; norm_num
theorem wordAbs_top : F32.wordAbs32 0x7f800000 = 2 ^ 128 := by unfold F32.wordAbs32; norm_num

/-- The last word inside the domain. -/
theorem word_dom {x : Binary32} (fx : F32.Fin32 x) :
    -(Real.exp 1)⁻¹ ≤ F32.val x ↔
      ExecFloat.Binary.toNatBits x < 2 ^ 31 ∨ ExecFloat.Binary.toNatBits x < 0xbebc5ab2 := by
  have hE1 := Real.exp_one_gt_d9
  have hE2 := Real.exp_one_lt_d9
  have hE0 := Real.exp_pos 1
  have hE : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ hE0.ne'
  have hi : 0 < (Real.exp 1)⁻¹ := inv_pos.2 hE0
  have hw := F32.bits32_lt x
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x fx
  constructor
  · intro h
    by_contra k
    push Not at k
    have a := ge_of_word fx (c := 0x3ebc5ab2) (by norm_num) (by omega)
    rw [wordAbs_out, abs_of_nonpos (s2 k.1)] at a
    have b := mul_le_mul_of_nonneg_left (a.trans (by linarith only [h] : -F32.val x ≤ (Real.exp 1)⁻¹)) hE0.le
    linarith only [b, hE, hE1]
  · intro h
    by_cases k : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · linarith only [s1 k, hi]
    · have a := le_of_word fx (c := 0x3ebc5ab1) (by norm_num) (by omega)
      rw [wordAbs_in, abs_of_nonpos (s2 (not_lt.1 k))] at a
      have b : 12343985 / 2 ^ 25 ≤ (Real.exp 1)⁻¹ := by
        rw [← one_div, le_div_iff₀ hE0]; linarith only [hE2]
      linarith only [a, b]

theorem ge_least {x : Binary32} (fx : F32.Fin32 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0) :
    2 ^ (-149 : ℤ) ≤ |F32.val x| := by
  have p : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
  by_cases k : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31
  · refine le_trans ?_ (ge_of_word fx (c := 2 ^ 23) le_rfl k)
    have b : F32.wordAbs32 (2 ^ 23) = 2 ^ 23 * 2 ^ (-149 : ℤ) := by unfold F32.wordAbs32; norm_num
    rw [b]; linarith only [p]
  · rw [F32.val_of_word_sub x (by omega), abs_mul, abs_mul, abs_of_pos p, Nat.abs_cast]
    have k2 : (1 : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have := mul_le_mul_of_nonneg_right k2 p.le
    split_ifs <;> simpa using this

theorem word_nonfin {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x ≠ 0x7f800000 := by
  have hf : ¬ F32.Fin32 x := fun hf => by
    have := Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) h
    exact Bool.false_ne_true (this.symm.trans hf)
  have h1 : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 255 := fun k => hf ((F32.fin_iff_word x).2 k)
  refine ⟨by omega, fun k => ?_⟩
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, k] at h
  exact absurd h (by decide)

theorem nanV_nan : ExecFloat.Binary.isNaN nanV = true := by decide

theorem fin_word {x : Binary32} (fx : F32.Fin32 x) : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  have := (F32.fin_iff_word x).1 fx; omega

/-- `x` between the zones around `-1/e`, on the words. -/
theorem branch_words {x : Binary32} (fx : F32.Fin32 x) (h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) :
    (0xbea4cf5c ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x < 0xbebc5ab2 →
      3 / 2 ^ 26 ≤ Real.exp 1 * F32.val x + 1 ∧ Real.exp 1 * F32.val x + 1 ≤ 1 / 8 - 1 / 2 ^ 36 ∧
        |F32.val x| ≤ 1 / 2 ∧ F32.val x ≤ -(1 / 8)) ∧
    (ExecFloat.Binary.toNatBits x < 0xbea4cf5c →
      1 / 8 + 1 / 2 ^ 40 ≤ Real.exp 1 * F32.val x + 1 ∧ -(1 / 2) ≤ F32.val x) := by
  have hE1 := Real.exp_one_gt_d9
  have hE2 := Real.exp_one_lt_d9
  have hs := (F32.val_word_sign x fx).2.1 h
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
  · have a := le_of_word fx (c := 0x3ebc5ab1) (by norm_num) (by omega)
    have b := ge_of_word fx (c := 0x3ea4cf5c) (by norm_num) (by omega)
    rw [wordAbs_in, abs_of_nonpos hs] at a
    rw [wordAbs_half1, abs_of_nonpos hs] at b
    refine ⟨?_, ?_, by rw [abs_of_nonpos hs]; linarith only [a], by linarith only [b]⟩
    · nlinarith only [a, hE1, hE2]
    · nlinarith only [b, hE1, hE2]
  · have a := le_of_word fx (c := 0x3ea4cf5b) (by norm_num) (by omega)
    rw [wordAbs_half0, abs_of_nonpos hs] at a
    exact ⟨by nlinarith only [a, hE1, hE2], by linarith only [a]⟩

/-! ## Around `0` -/

theorem zero_part {d : Binary64} (fd : Fin64 d) (hx : |val d| ≤ 1 / 8) {W : ℝ} (hW : -1 ≤ W)
    (hWe : W * Real.exp W = val d) : relOK (zeroK F32.Data.Z d) W := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have hE2 := Real.exp_one_lt_d9
  set b := Real.exp (-W) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hWb : val d * b = W := by rw [← hWe, hb, mul_assoc, ← Real.exp_add]; simp
  have hWl : -(3 / 8) ≤ W := by
    by_contra k
    push Not at k
    have e1 : Real.exp (-1) ≤ Real.exp W := Real.exp_le_exp.2 hW
    have e2 : 1 / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith only [hE2])
    have e3 : 1 / 3 < Real.exp W := e2.trans_le e1
    nlinarith only [k, e3, hWe, x1]
  have hb2 : b ≤ 2 := by
    have a := Real.add_one_le_exp W
    have c : b * Real.exp W = 1 := by rw [hb, ← Real.exp_add]; simp
    nlinarith only [a, c, hWl, hb0]
  obtain ⟨fz, ez, hbl⟩ := zeroK_spec F32.Cert.rZ fd hx hb0 hb2 (by rw [hWb, hb, Real.log_exp]; ring)
  rw [hWb] at ez
  have hη : η ≤ 1 / 2 ^ 200 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hW2 : |val d| ≤ 2 * |W| := by
    rw [← hWb, abs_mul, abs_of_pos hb0]; nlinarith only [abs_nonneg (val d), hbl]
  exact ⟨fz, by linarith only [ez, hη, hW2, abs_nonneg W]⟩

end Mathri.Special.Lambertw0
