/-
Both parts of `csqrt_pe2` in any rounding mode, as computed: the root `s` of the scaled sum
(`rootF_ok`), the larger part `s·d` and the smaller `q/s` (`parts_ok`), each within 4 ulps.
-/
module

public import Mathri.Complex.Sqrt.F64.PE2.Bias
public import Mathri.Complex.Sqrt.Real
public import Mathri.Complex.Basic
import Mathri.Complex.Err
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDD
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Sqrt.F64.PE2

open Mathri.IR FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.F64 (Fin64 val zero64 OnGrid)

set_option exponentiation.threshold 2000

/-! ## A zero quotient -/

private theorem div_zero_model (m : Mode) {y : Model F64.fmt} (hy : Model.isFinite y = true)
    (h0 : 0 < Model.toReal y) {x : Model F64.fmt} {e : ℤ} (hx : Model.toDyadic? x = some ⟨false, 0, e⟩) :
    Model.div x y (mode := m) = Model.zero F64.fmt false := by
  obtain ⟨dy, hdy⟩ := Model.exists_toDyadic?_of_isFinite hy
  have ey : Model.toReal y = dy.toReal := by rw [Model.toReal_eq, hdy]
  have hz : Model.isZero y = false := by
    cases h : Model.isZero y
    · rfl
    · exact absurd (Model.toReal_eq_zero_of_isZero y h) h0.ne'
  have hd := Model.significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hdy hz
  have hn : dy.negative = false := by
    cases h : dy.negative
    · rfl
    · exfalso
      rw [ey] at h0
      rcases dy with ⟨s, n, j⟩
      cases h
      simp only [Dyadic.toReal, Dyadic.cast_signedSignificand, ite_true] at h0
      have : (0 : ℝ) ≤ (n : ℝ) * 2 ^ j := by positivity
      linarith only [h0, this]
  by_cases hm : m = .nearest
  · subst hm
    rw [Model.Proof.div_eq_spec]
    simp only [Model.Spec.div, hx, hdy, hn]
    simp [hd]
  · rw [Model.div_eq_of_toDyadic?_some m hm hx hdy hz, hn]
    cases m <;> simp [Model.Internal.Directed.roundRatScaled, Model.roundRatNearestAwayScaled,
      Model.rationalIsGridTieScaled, Model.roundRatMagnitudeDirectedScaled, hd]

/-- `0/b` for `b > 0` is `+0` in every mode. -/
theorem zero_divM (m : Mode) {b : Binary64} (hb : Fin64 b) (h0 : 0 < val b) :
    ExecFloat.Binary.div zero64 b m = zero64 := by
  have hx : Model.toDyadic? (ExecFloat.Binary.toModel zero64) = some ⟨false, 0, 0⟩ := by
    decide +kernel
  have e : ExecFloat.Binary.toModel (ExecFloat.Binary.div zero64 b m) = Model.zero F64.fmt false := by
    rw [ExecFloat.Binary.toModel_div]; exact div_zero_model m hb h0 hx
  refine (ExecFloat.Binary.ofModel_toModel _).symm.trans ((congrArg _ e).trans ?_)
  decide +kernel

/-! ## The root -/

/-- `√(a + √(a a' + b b'))`. -/
def rootF (m : Mode) (a a' b b' : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.add a (ExecFloat.Binary.sqrt
    (ExecFloat.Binary.add (ExecFloat.Binary.mul a a' m) (ExecFloat.Binary.mul b b' m) m) m) m) m

/-- Scaling by a power of two keeps a value of the normal range on the grid. -/
theorem scale_grid {v : ℝ} (hv : OnGrid v) (k : ℤ)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k|) : OnGrid (v * 2 ^ k) := by
  obtain ⟨M, e, rfl, hM, he⟩ := hv
  refine ⟨M, e + k, by rw [mul_assoc, ← zpow_add₀ (by norm_num)], hM, ?_⟩
  by_contra c
  have e1 : (M : ℝ) * 2 ^ e * 2 ^ k = M * 2 ^ (e + k) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]
  rw [e1, abs_mul, abs_of_pos (F64.two_zpow_pos _), ← Int.cast_abs] at h
  have hM' : ((|M| : ℤ) : ℝ) < 2 ^ (53 : ℤ) := by exact_mod_cast hM
  have : ((|M| : ℤ) : ℝ) * 2 ^ (e + k) < 2 ^ (-1022 : ℤ) := by
    refine (mul_lt_mul_of_pos_right hM' (F64.two_zpow_pos _)).trans_le ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact absurd h (not_le.2 this)

private theorem bounds {m : Mode} {lo hi k : ℝ} (hb : BiasOk m lo hi k) :
    -(1 / 8) ≤ lo ∧ lo ≤ 0 ∧ 0 ≤ hi ∧ hi ≤ 1 / 8 ∧ 7 / 8 ≤ k ∧ k ≤ 9 / 8 := by
  rcases hb with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ <;> norm_num

private theorem big : (2 : ℝ) ^ (200 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
  zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A product in `m` of values that are not large. -/
private theorem mul_a {m : Mode} {lo hi k : ℝ} (hb : BiasOk m lo hi k) {a b : Binary64}
    (ha : Fin64 a) (fb : Fin64 b) (a0 : 0 ≤ val a) (b0 : 0 ≤ val b)
    (h : val a * val b ≤ 2 ^ (200 : ℤ)) :
    let p := ExecFloat.Binary.mul a b m
    Fin64 p ∧ 0 ≤ val p ∧ (1 + lo) * (val a * val b) - 2 ^ (-1074 : ℤ) ≤ val p ∧
      val p ≤ (1 + hi) * (val a * val b) + 2 ^ (-1074 : ℤ) := by
  intro p
  have z0 := mul_nonneg a0 b0
  obtain ⟨f, e⟩ := F64.mulM_spec m ha fb (by rw [abs_of_nonneg z0]; exact h.trans big)
  have r := round_a hb z0
  rw [← e] at r
  refine ⟨f, ?_, r.1, r.2⟩
  rw [e]
  exact (F64.roundAtM_between m F64.onGrid_zero (F64.onGrid_roundAtM .up _) z0
    (by rw [Model.roundAt_eq_round]; exact Formats.Flocq.le_round_ceil _)).1

/-- A product by a power of two: exact, but for an underflow. -/
private theorem mul_p {m : Mode} {lo hi k : ℝ} (hb : BiasOk m lo hi k) {a c : Binary64} {i : ℤ}
    (ha : Fin64 a) (fc : Fin64 c) (a0 : 0 ≤ val a) (hc : val c = 2 ^ i)
    (h : val a * 2 ^ i ≤ 2 ^ (200 : ℤ)) :
    let p := ExecFloat.Binary.mul a c m
    Fin64 p ∧ 0 ≤ val p ∧ |val p - val a * 2 ^ i| ≤ 2 ^ (-1021 : ℤ) := by
  intro p
  obtain ⟨l1, l0, h0, h1, -⟩ := bounds hb
  have c0 : 0 ≤ val c := by rw [hc]; positivity
  have z0 := mul_nonneg a0 c0
  obtain ⟨f, p0, r1, r2⟩ := mul_a hb ha fc a0 c0 (by rw [hc]; exact h)
  rw [hc] at r1 r2 z0
  refine ⟨f, p0, ?_⟩
  by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a * 2 ^ i
  · obtain ⟨-, e⟩ := F64.mulM_exact m ha fc (by rw [hc, abs_of_nonneg z0]; exact h.trans big)
      (by rw [hc]; exact scale_grid (F64.onGrid_val ha) i (by rw [abs_of_nonneg z0]; exact hn))
    have : val p = val a * 2 ^ i := by rw [← hc]; exact e
    rw [this, sub_self, abs_zero]; positivity
  · have hn := (not_le.1 hn).le
    have e1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-1022 : ℤ) / 8 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_sub₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have e2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 * 2 ^ (-1022 : ℤ) := by
      rw [← zpow_one_add₀ (by norm_num)]; norm_num
    have b1 := mul_le_mul_of_nonneg_right l1 z0
    have b2 := mul_le_mul_of_nonneg_right h1 z0
    rw [abs_le, e2]
    have t0 : (0 : ℝ) ≤ 2 ^ (-1022 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-1022 : ℤ) = t at *
    generalize (2 : ℝ) ^ (-1074 : ℤ) = u at *
    constructor <;> linarith only [r1, r2, e1, b1, b2, hn, t0]

/-- **The root**: `a = X c`, `a' = X c'` for the scale `c = 2^i` and `c' = k c`, and the same for
`Y`. -/
theorem rootF_ok {m : Mode} {lo hi k : ℝ} (hb : BiasOk m lo hi k) {ax ay c c' : Binary64} {i : ℤ}
    {P Q D : ℝ} (fx : Fin64 ax) (fy : Fin64 ay) (fc : Fin64 c) (fc' : Fin64 c') (x0 : 0 ≤ val ax)
    (y0 : 0 ≤ val ay) (hc : val c = 2 ^ i) (hc' : val c' = k * 2 ^ i)
    (hP : P = val ax * 2 ^ i) (hQ : Q = val ay * 2 ^ i) (hD : D = √(P ^ 2 + Q ^ 2))
    (D1 : (2 : ℝ) ^ (-70 : ℤ) ≤ D) (D2 : D ≤ 2 ^ (70 : ℤ)) :
    let s := rootF m (ExecFloat.Binary.mul ax c m) (ExecFloat.Binary.mul ax c' m)
      (ExecFloat.Binary.mul ay c m) (ExecFloat.Binary.mul ay c' m)
    Fin64 s ∧ ∃ L U, RootOk m L U ∧ L * √(P + D) ≤ val s ∧ val s ≤ U * √(P + D) := by
  intro s
  obtain ⟨l1, l0, h0, h1, k1, k2⟩ := bounds hb
  have C0 : (0 : ℝ) < 2 ^ i := by positivity
  have P0 : 0 ≤ P := hP ▸ mul_nonneg x0 C0.le
  have Q0 : 0 ≤ Q := hQ ▸ mul_nonneg y0 C0.le
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) D1
  have sq : D ^ 2 = P ^ 2 + Q ^ 2 := by rw [hD]; exact Real.sq_sqrt (by positivity)
  have PD : P ≤ D := le_of_sq_le_sq (by rw [sq]; exact le_add_of_nonneg_right (sq_nonneg _)) D0.le
  have QD : Q ≤ D := le_of_sq_le_sq (by rw [sq]; exact le_add_of_nonneg_left (sq_nonneg _)) D0.le
  have two : ∀ a b c : ℤ, a + b ≤ c → ∀ {u v : ℝ}, 0 ≤ v → u ≤ 2 ^ a → v ≤ 2 ^ b → u * v ≤ 2 ^ c :=
    fun a b c h u v v0 hu hv => (mul_le_mul hu hv v0 (by positivity)).trans (by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) h)
  have z72 : (2 : ℝ) ^ (72 : ℤ) = 4 * 2 ^ (70 : ℤ) := by norm_num
  have p70 : (0 : ℝ) ≤ 2 ^ (70 : ℤ) := by positivity
  -- what an underflow loses
  have eD : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 / 2 ^ 200 * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left D1 (by positivity))
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-1021 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have D120 : (2 : ℝ) ^ (-140 : ℤ) ≤ D ^ 2 := by
    have := mul_le_mul D1 D1 (by positivity) D0.le
    rw [← zpow_add₀ (by norm_num)] at this
    rw [pow_two]; exact le_trans (by norm_num) this
  have eDD : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 200 * D ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left D120 (by positivity))
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have small : 1 / 2 ^ 200 * D ≤ D := mul_le_of_le_one_left D0.le (by norm_num)
  have c0' : 0 ≤ val c' := by rw [hc']; exact mul_nonneg (by linarith only [k1]) C0.le
  have four : ∀ {u : ℝ}, u ≤ 4 * D → u ≤ 2 ^ (72 : ℤ) := fun h => by
    rw [z72]; linarith only [h, D2]
  -- the factors
  have fac : ∀ w : Binary64, Fin64 w → 0 ≤ val w → val w * 2 ^ i ≤ D →
      let a := ExecFloat.Binary.mul w c m
      let a' := ExecFloat.Binary.mul w c' m
      (Fin64 a ∧ 0 ≤ val a ∧ val w * 2 ^ i - 1 / 2 ^ 200 * D ≤ val a ∧
        val a ≤ val w * 2 ^ i + 1 / 2 ^ 200 * D) ∧
      (Fin64 a' ∧ 0 ≤ val a' ∧ (1 + lo) * (k * (val w * 2 ^ i)) - 1 / 2 ^ 200 * D ≤ val a' ∧
        val a' ≤ (1 + hi) * (k * (val w * 2 ^ i)) + 1 / 2 ^ 200 * D) ∧
      val a * val a' ≤ 2 ^ (150 : ℤ) := by
    intro w fw w0 wD a a'
    have W0 := mul_nonneg w0 C0.le
    have wb : val w * 2 ^ i ≤ 2 ^ (200 : ℤ) :=
      (wD.trans D2).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    obtain ⟨f1, g1, e1⟩ := mul_p hb fw fc w0 hc wb
    have ew : val w * val c' = k * (val w * 2 ^ i) := by rw [hc']; ring
    have kw : k * (val w * 2 ^ i) ≤ 9 / 8 * D := (mul_le_mul_of_nonneg_right k2 W0).trans
      (mul_le_mul_of_nonneg_left wD (by norm_num))
    have kw0 : 0 ≤ k * (val w * 2 ^ i) := mul_nonneg (by linarith only [k1]) W0
    obtain ⟨f2, g2, r1, r2⟩ := mul_a hb fw fc' w0 c0' (by
      rw [ew]
      exact (four (by linarith only [kw, D0])).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    rw [ew] at r1 r2
    rw [abs_le] at e1
    have q1 := e1.1.trans' (neg_le_neg eD)
    have q2 := e1.2.trans eD
    have q3 := t1.trans eD
    have a1 : val a ≤ val w * 2 ^ i + 1 / 2 ^ 200 * D := by linarith only [q2]
    have a2 : val a' ≤ (1 + hi) * (k * (val w * 2 ^ i)) + 1 / 2 ^ 200 * D := r2.trans (by
      linarith only [q3])
    refine ⟨⟨f1, g1, by linarith only [q1], a1⟩, ⟨f2, g2, le_trans (by linarith only [q3]) r1, a2⟩, ?_⟩
    refine two 72 72 150 (by norm_num) g2 (four ?_) (four ?_)
    · linarith only [a1, wD, small, D0]
    · have := mul_le_mul_of_nonneg_right h1 kw0
      linarith only [a2, this, kw, small, D0]
  obtain ⟨⟨fa, a0, al, au⟩, ⟨fa', a0', al', au'⟩, pb⟩ := fac ax fx x0 (by rw [← hP]; exact PD)
  obtain ⟨⟨fb, b0, bl, bu⟩, ⟨fb', b0', bl', bu'⟩, qb⟩ := fac ay fy y0 (by rw [← hQ]; exact QD)
  rw [← hP] at al au al' au'
  rw [← hQ] at bl bu bl' bu'
  have z150 : (2 : ℝ) ^ (150 : ℤ) ≤ 2 ^ (200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fp, p0, pl, pu⟩ := mul_a hb fa fa' a0 a0' (pb.trans z150)
  obtain ⟨fq, q0, ql, qu⟩ := mul_a hb fb fb' b0 b0' (qb.trans z150)
  set a := ExecFloat.Binary.mul ax c m
  set a' := ExecFloat.Binary.mul ax c' m
  set b := ExecFloat.Binary.mul ay c m
  set b' := ExecFloat.Binary.mul ay c' m
  set p := ExecFloat.Binary.mul a a' m
  set q := ExecFloat.Binary.mul b b' m
  have e160 : (2 : ℝ) ^ (160 : ℤ) = 1024 * 2 ^ (150 : ℤ) := by norm_num
  have t1074 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (150 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have pq : val p + val q ≤ 8 * 2 ^ (150 : ℤ) := by
    have pu : val p ≤ (1 + hi) * (val a * val a') + 2 ^ (-1074 : ℤ) := pu
    have qu : val q ≤ (1 + hi) * (val b * val b') + 2 ^ (-1074 : ℤ) := qu
    have pb : val a * val a' ≤ 2 ^ (150 : ℤ) := pb
    have qb : val b * val b' ≤ 2 ^ (150 : ℤ) := qb
    have t0 : (0 : ℝ) ≤ 2 ^ (150 : ℤ) := by positivity
    have g1 := mul_le_mul_of_nonneg_right h1 (mul_nonneg a0 a0')
    have g2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg b0 b0')
    generalize (2 : ℝ) ^ (150 : ℤ) = t at *
    linarith only [g1, g2, pu, qu, pb, qb, t1074, t0]
  have big160 : (2 : ℝ) ^ (160 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have pq0 := add_nonneg p0 q0
  obtain ⟨fS, eS⟩ := F64.addM_spec m fp fq (by
    rw [abs_of_nonneg pq0]; refine pq.trans (le_trans ?_ big160)
    rw [e160]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  set S := ExecFloat.Binary.add p q m
  have rS := round_a hb pq0
  rw [← eS] at rS
  have S0 : 0 ≤ val S := by
    rw [eS]
    exact (F64.roundAtM_between m F64.onGrid_zero (F64.onGrid_roundAtM .up _) pq0
      (by rw [Model.roundAt_eq_round]; exact Formats.Flocq.le_round_ceil _)).1
  have Sb : val S ≤ 2 ^ (160 : ℤ) := by
    have := mul_le_mul_of_nonneg_right h1 pq0
    rw [e160]
    have t0 : (0 : ℝ) ≤ 2 ^ (150 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (150 : ℤ) = t at *
    linarith only [rS.2, this, pq, t1074, t0]
  obtain ⟨fr, er⟩ := F64.sqrtM_spec m fS S0
  set r := ExecFloat.Binary.sqrt S m
  -- a lower bound of `S` comes from the chain with any root: first with the exact ones
  have H0 : ∀ r' w' s' : ℝ, (1 + lo) * √(val S) ≤ r' → r' ≤ (1 + hi) * √(val S) →
      (1 + lo) * (val a + r') ≤ w' → w' ≤ (1 + hi) * (val a + r') →
      (1 + lo) * √w' ≤ s' → s' ≤ (1 + hi) * √w' →
      Steps lo hi k (1 / 2 ^ 200) P Q D (val a) (val a') (val b) (val b') (val p) (val q) (val S)
        r' w' s' := fun r' w' s' h1 h2 h3 h4 h5 h6 =>
    { P0 := P0, Q0 := Q0, D0 := D0, sq := sq, a0 := a0, a0' := a0', b0 := b0, b0' := b0'
      al := al, au := au, bl := bl, bu := bu, al' := al', au' := au', bl' := bl', bu' := bu'
      pl := (sub_le_sub_left eDD _).trans pl, pu := pu.trans (add_le_add_right eDD _)
      ql := (sub_le_sub_left eDD _).trans ql, qu := qu.trans (add_le_add_right eDD _)
      Sl := (sub_le_sub_left eDD _).trans rS.1, Su := rS.2.trans (add_le_add_right eDD _)
      rl := h1, ru := h2, wl := h3, wu := h4, sl := h5, su := h6 }
  have mid : ∀ z : ℝ, 0 ≤ z → (1 + lo) * z ≤ z ∧ z ≤ (1 + hi) * z := fun z z0 => by
    have b1 := mul_nonneg_of_nonpos_of_nonpos l0 (neg_nonpos.2 z0)
    have b2 := mul_nonneg h0 z0
    exact ⟨by linarith only [b1], by linarith only [b2]⟩
  have nrm : ∀ {u v : ℝ}, v ^ 2 / 2 ≤ u → (2 : ℝ) ^ (-1000 : ℤ) ≤ v ^ 2 →
      (2 : ℝ) ^ (-1022 : ℤ) ≤ √u := fun {u v} h1 h2 => by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans ?_ ((div_le_div_of_nonneg_right h2 (by norm_num)).trans h1)
    rw [pow_two, ← zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-1000 : ℤ) / 2 = 2 ^ (-1001 : ℤ) by
      rw [show (-1001 : ℤ) = -1000 - 1 by norm_num, zpow_sub_one₀ (by norm_num), div_eq_mul_inv]]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have rr := mid √(val S) (Real.sqrt_nonneg _)
  have w0 : 0 ≤ val a + √(val S) := add_nonneg a0 (Real.sqrt_nonneg _)
  obtain ⟨-, -, -, -, -, Slo, -⟩ := (H0 _ _ _ rr.1 rr.2 (mid _ w0).1 (mid _ w0).2
    (mid _ (Real.sqrt_nonneg _)).1 (mid _ (Real.sqrt_nonneg _)).2).root hb
  have rn := round_n hb (nrm Slo ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans D120))
  rw [← er] at rn
  have r0 : 0 ≤ val r := le_trans (mul_nonneg (by linarith only [l1]) (Real.sqrt_nonneg _)) rn.1
  have rb : val r ≤ 2 ^ (161 : ℤ) := by
    have : √(val S) ≤ 2 ^ (160 : ℤ) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, Sb.trans ?_⟩
      exact le_self_pow₀ (one_le_zpow₀ (by norm_num) (by norm_num)) (by norm_num)
    have g1 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (val S))
    rw [show (161 : ℤ) = 160 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    have t0 : (0 : ℝ) ≤ 2 ^ (160 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (160 : ℤ) = t at *
    linarith only [rn.2, this, g1, t0]
  have ab : val a ≤ 2 ^ (161 : ℤ) := (four (by linarith only [au, PD, small, D0])).trans
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have w0' : 0 ≤ val a + val r := add_nonneg a0 r0
  obtain ⟨fw, ew⟩ := F64.addM_spec m fa fr (by
    rw [abs_of_nonneg w0']
    refine (add_le_add ab rb).trans ?_
    rw [← two_mul, ← zpow_one_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  set w := ExecFloat.Binary.add a r m
  have rlow : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a + val r := by
    have g1 := mul_le_mul_of_nonneg_right l1 (Real.sqrt_nonneg (val S))
    have g2 : (2 : ℝ) ^ (-71 : ℤ) ≤ √(val S) := by
      refine Real.le_sqrt_of_sq_le ((le_trans ?_ (div_le_div_of_nonneg_right D120 (by norm_num))).trans Slo)
      norm_num
    have g3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-71 : ℤ) / 2 := by
      refine le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -72 by norm_num)) ?_
      norm_num
    have t0 : (0 : ℝ) ≤ 2 ^ (-71 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-71 : ℤ) = t at *
    generalize (2 : ℝ) ^ (-1022 : ℤ) = u at *
    linarith only [rn.1, g1, g2, g3, a0, t0]
  have wn := round_n hb rlow
  rw [← ew] at wn
  have W0 : 0 ≤ val w := le_trans (mul_nonneg (by linarith only [l1]) w0') wn.1
  obtain ⟨-, -, -, -, -, -, wlo⟩ := (H0 _ _ _ rn.1 rn.2 wn.1 wn.2
    (mid _ (Real.sqrt_nonneg _)).1 (mid _ (Real.sqrt_nonneg _)).2).root hb
  obtain ⟨fs, es⟩ := F64.sqrtM_spec m fw W0
  have sn := round_n hb (z := √(val w)) (by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ wlo)
    rw [pow_two, ← zpow_add₀ (by norm_num)]
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 + -1022 : ℤ) ≤ -71 by norm_num)) ?_
    have : (2 : ℝ) ^ (-71 : ℤ) = 2 ^ (-70 : ℤ) / 2 := by norm_num
    rw [this]; exact div_le_div_of_nonneg_right (D1.trans (le_add_of_nonneg_left P0)) (by norm_num))
  rw [← es] at sn
  obtain ⟨L, U, h1, h2, h3, -, -⟩ := (H0 _ _ _ rn.1 rn.2 wn.1 wn.2 sn.1 sn.2).root hb
  exact ⟨fs, L, U, h1, h2, h3⟩

/-! ## The two parts -/

/-- The ulp of a value up to twice another. -/
private theorem ulp_two {z v : ℝ} (zp : 0 < z) (h : z ≤ 2 * v) : F64.ulp z ≤ 2 * F64.ulp v := by
  obtain ⟨c, hc, hu, hv, -⟩ := F64.ulp_spec v
  have e : (2 : ℝ) ^ (c + 54) = 2 * 2 ^ (c + 53) := by
    rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
  have := F64.ulp_le_of_lt zp.ne' (E := c + 54) (by omega) (by
    rw [abs_of_pos zp, e]; linarith only [h, hv, le_abs_self v])
  rw [hu]; refine this.trans (le_of_eq ?_)
  rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring

private theorem ulp_le {z v : ℝ} (z0 : 0 < z) (h : z ≤ v) : F64.ulp z ≤ F64.ulp v := by
  obtain ⟨c, hc, hu, hv, -⟩ := F64.ulp_spec v
  have := F64.ulp_le_of_lt z0.ne' (E := c + 53) (by omega) (by
    rw [abs_of_pos z0]; exact (h.trans (le_abs_self v)).trans_lt hv)
  rw [hu]; refine this.trans (le_of_eq ?_); congr 1; ring

private theorem root_bounds {m : Mode} {L U : ℝ} (h : RootOk m L U) :
    1 - 377 / 100 / 2 ^ 53 ≤ L ∧ U ≤ 1 + 377 / 100 / 2 ^ 53 ∧ 1 ≤ L * (1 + 378 / 100 / 2 ^ 53) ∧
      U * (1 - 378 / 100 / 2 ^ 53) ≤ 1 := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> norm_num

/-- The rounded quotient `z` of `v = g/W`, for a root with the bounds of the mode. -/
private theorem quot_ok {m : Mode} {L U s W g : ℝ} (h : RootOk m L U) (s0 : 0 < s) (W0 : 0 < W)
    (g0 : 0 < g) (h1 : L * W ≤ s) (h2 : s ≤ U * W) :
    |Model.roundAt F64.fmt (g / s) m - g / W| ≤ 4 * F64.ulp (g / W) := by
  obtain ⟨z, hz⟩ : ∃ z, z = g / s := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = g / W := ⟨_, rfl⟩
  have zp : 0 < z := hz ▸ div_pos g0 s0
  have vp : 0 < v := hv ▸ div_pos g0 W0
  have zs : z * s = v * W := by rw [hz, hv, div_mul_cancel₀ _ s0.ne', div_mul_cancel₀ _ W0.ne']
  rw [← hz, ← hv]
  -- z against v
  have up : ∀ {α : ℝ}, 0 ≤ α → 1 ≤ L * α → z ≤ α * v := fun {α} α0 h => by
    have a1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg α0 zp.le)
    have a2 := mul_le_mul_of_nonneg_right h (mul_nonneg zp.le W0.le)
    refine le_of_mul_le_mul_right ?_ W0
    have e : α * (z * s) = α * (v * W) := by rw [zs]
    linarith only [a1, a2, e]
  have dn : ∀ {α : ℝ}, 0 ≤ α → U * α ≤ 1 → α * v ≤ z := fun {α} α0 h => by
    have a1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg α0 zp.le)
    have a2 := mul_le_mul_of_nonneg_right h (mul_nonneg zp.le W0.le)
    refine le_of_mul_le_mul_right ?_ W0
    have e : α * (z * s) = α * (v * W) := by rw [zs]
    linarith only [a1, a2, e]
  have uv : v / 2 ^ 53 ≤ F64.ulp v := by
    have := F64.ulp_ge v
    rw [abs_of_pos vp] at this
    refine le_trans (le_of_eq ?_) this
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; ring
  have rz := round_ulp m z
  rw [abs_le] at rz
  have u0 : 0 ≤ F64.ulp v := ulp64_nonneg v
  have side := round_side m zp.le
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩
  · have a1 := up (α := 1 + 278 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
    have a2 := dn (α := 1 - 278 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
    have a3 := ulp_two zp (v := v) (by linarith only [a1, vp])
    have a4 : |Model.roundAt F64.fmt z - z| ≤ F64.ulp z / 2 := by
      refine (Model.abs_roundAt_sub_le F64.fmt z).trans (le_of_eq ?_)
      unfold Model.halfUlpAt F64.ulp; ring
    rw [abs_le] at a4 ⊢
    constructor
    · linarith only [a2, a3, a4.1, uv, u0]
    · linarith only [a1, a3, a4.2, uv, u0]
  · have a1 := up (α := 1 + 353 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
    have a2 := dn (α := 1 - 203 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
    have a3 := side.2 hm
    rw [abs_le]
    refine ⟨?_, by linarith only [a1, a3, uv, u0]⟩
    rcases le_total z v with c | c
    · have a4 := ulp_le zp c
      linarith only [a2, a4, rz.1, uv, u0]
    · have a4 := Model.roundAt_mono F64.fmt c m
      have a5 := (abs_le.1 (round_ulp m v)).1
      linarith only [a4, a5, u0]
  · have a1 := up (α := 1 + 178 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
    have a2 := dn (α := 1 - 378 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
    have a3 := side.1 hm
    have a4 := ulp_two zp (v := v) (by linarith only [a1, vp])
    rw [abs_le]
    exact ⟨by linarith only [a2, a3, uv, u0], by linarith only [a1, a4, rz.2, uv, u0]⟩

/-- **Both parts** from the root `s` of `W = v/2^j`: `s·2^j` for `v` and `q/s` for `Y/2v`, where `q` is
`Y/2^(j+1)`, or loses to an underflow less than the least subnormal. -/
theorem parts_ok {m : Mode} {L U W v Y : ℝ} {s d q : Binary64} {j : ℤ} (h : RootOk m L U)
    (fs : Fin64 s) (fd : Fin64 d) (fq : Fin64 q) (W0 : 0 < W) (h1 : L * W ≤ val s)
    (h2 : val s ≤ U * W) (hd : val d = 2 ^ j) (hv : W * 2 ^ j = v) (v1 : (2 : ℝ) ^ (-600 : ℤ) ≤ v)
    (v2 : v ≤ 2 ^ (600 : ℤ)) (Y0 : 0 ≤ Y) (Yv : Y / (v + v) ≤ v)
    (hq : val q = Y / (2 * 2 ^ j) ∨ (|val q - Y / (2 * 2 ^ j)| ≤ 2 ^ (-1074 : ℤ) ∧
      Y / (2 * 2 ^ j) ≤ 2 ^ (-1022 : ℤ) ∧ 1 ≤ W)) (hz : Y = 0 → q = zero64) :
    let t := ExecFloat.Binary.mul s d m
    let o := ExecFloat.Binary.div q s m
    (Fin64 t ∧ F64.Close64 t v 2) ∧ (Fin64 o ∧ F64.Close64 o (Y / (v + v)) 2) ∧
      (Y = 0 → o = zero64) := by
  intro t o
  obtain ⟨b1, b2, b3, b4⟩ := root_bounds h
  have J : (0 : ℝ) < 2 ^ j := by positivity
  have g1 := mul_le_mul_of_nonneg_right b1 W0.le
  have g2 := mul_le_mul_of_nonneg_right b2 W0.le
  have s1 : W / 2 ≤ val s := by linarith only [g1, h1, W0]
  have sp : 0 < val s := by linarith only [s1, W0]
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) v1
  constructor
  · -- the larger part, exact
    have e1 : val s * 2 ^ j - v = (val s - W) * 2 ^ j := by rw [← hv]; ring
    have e2 : |val s - W| ≤ 377 / 100 / 2 ^ 53 * W := by
      rw [abs_le]; constructor <;> linarith only [g1, g2, h1, h2]
    have e3 : |val s * 2 ^ j - v| ≤ 377 / 100 / 2 ^ 53 * v := by
      rw [e1, abs_mul, abs_of_pos J, ← hv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right e2 J.le
    have e4 := abs_le.1 e3
    have p0 : 0 ≤ val s * 2 ^ j := by positivity
    obtain ⟨ft, et⟩ := F64.mulM_exact m fs fd (by
        rw [hd, abs_of_nonneg p0]
        refine le_trans (b := 2 * 2 ^ (600 : ℤ)) (by linarith only [e4.2, v2, v0]) ?_
        rw [← zpow_one_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      (by
        rw [hd]; refine scale_grid (F64.onGrid_val fs) j ?_
        rw [abs_of_nonneg p0]
        refine le_trans (b := 2 ^ (-600 : ℤ) / 2) ?_ (by
          have := div_le_div_of_nonneg_right v1 (show (0 : ℝ) ≤ 2 by norm_num)
          linarith only [e4.1, this, v0])
        rw [show (2 : ℝ) ^ (-600 : ℤ) / 2 = 2 ^ (-601 : ℤ) by
          rw [show (-601 : ℤ) = -600 - 1 by norm_num, zpow_sub_one₀ (by norm_num), div_eq_mul_inv]]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    refine ⟨ft, close64_of_rel (k := 377 / 100 / 2 ^ 53) (j := 0) ft (by norm_num) le_rfl ?_
      (by norm_num)⟩
    rw [show val t = val s * 2 ^ j from hd ▸ et, zero_mul, add_zero, abs_of_pos v0]
    exact e3
  have gW : Y / (v + v) = Y / (2 * 2 ^ j) / W := by rw [← hv, div_div]; congr 1; ring
  set g := Y / (2 * 2 ^ j) with hg
  have g0 : 0 ≤ g := div_nonneg Y0 (by positivity)
  refine and_assoc.1 (and_comm.1 ⟨fun h0 => ?_, ?_⟩) |> fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · show ExecFloat.Binary.div q s m = zero64
    rw [hz h0]; exact zero_divM m fs sp
  rw [gW]
  rcases Y0.eq_or_lt with h0 | Yp
  · have : o = zero64 := by
      show ExecFloat.Binary.div q s m = zero64
      rw [hz h0.symm]; exact zero_divM m fs sp
    rw [this, hg, ← h0, zero_div, zero_div]
    exact ⟨F64.zero64_spec.1, close64_of_rel (k := 0) (j := 0) F64.zero64_spec.1 le_rfl le_rfl
      (by rw [F64.zero64_spec.2]; simp) (by norm_num)⟩
  have gp : 0 < g := div_pos Yp (by positivity)
  have vob : g / W ≤ 2 ^ (600 : ℤ) := by rw [← gW]; exact Yv.trans v2
  have vo0 : 0 ≤ g / W := (div_pos gp W0).le
  have four : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  have zg : ∀ x : ℝ, 0 ≤ x → x / val s ≤ 2 * (x / W) := fun x x0 => by
    rw [div_le_iff₀ sp]
    have e : 2 * (x / W) * val s = x / W * (2 * val s) := by ring
    have := mul_le_mul_of_nonneg_left s1 (div_nonneg x0 W0.le)
    have e' : x / W * W = x := div_mul_cancel₀ _ W0.ne'
    rw [e]; linarith only [this, e']
  rcases hq with hq | ⟨hq, hs, W1⟩
  · obtain ⟨fo, eo⟩ := F64.divM_spec m fq fs sp.ne' (by
      rw [hq, abs_of_nonneg (div_nonneg g0 sp.le)]
      refine (zg g g0).trans (le_trans (mul_le_mul_of_nonneg_left vob (by norm_num)) ?_)
      rw [← zpow_one_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    refine ⟨fo, .inl ⟨fo, ?_⟩⟩
    rw [show val o = _ from eo, hq, four]
    exact quot_ok h sp W0 gp h1 h2
  · have qs : val q / val s - g / val s = (val q - g) / val s := by ring
    have s9 : 999 / 1000 ≤ val s := by linarith only [g1, h1, W1]
    have q1 : |val q / val s - g / val s| ≤ 1002 / 1000 * 2 ^ (-1074 : ℤ) := by
      rw [qs, abs_div, abs_of_pos sp, div_le_iff₀ sp]
      have t0 : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by positivity
      have := mul_le_mul_of_nonneg_left s9 t0
      generalize (2 : ℝ) ^ (-1074 : ℤ) = t at *
      linarith only [hq, this, t0]
    have q2 : |g / val s - g / W| ≤ 378 / 100 / 2 ^ 53 * (g / W) := by
      have e1 : g / W * W = g := div_mul_cancel₀ _ W0.ne'
      rw [abs_le]
      have a1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (show (0 : ℝ) ≤ 1 + 378 / 100 / 2 ^ 53 by norm_num) vo0)
      have a2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (show (0 : ℝ) ≤ 1 - 378 / 100 / 2 ^ 53 by norm_num) vo0)
      have a3 := mul_le_mul_of_nonneg_right b3 (mul_nonneg vo0 W0.le)
      have a4 := mul_le_mul_of_nonneg_right b4 (mul_nonneg vo0 W0.le)
      constructor
      · have : (1 - 378 / 100 / 2 ^ 53) * (g / W) ≤ g / val s := by
          rw [le_div_iff₀ sp]; linarith only [a2, a4, e1]
        linarith only [this]
      · have : g / val s ≤ (1 + 378 / 100 / 2 ^ 53) * (g / W) := by
          rw [div_le_iff₀ sp]; linarith only [a1, a3, e1]
        linarith only [this]
    have vs : g / W ≤ 2 ^ (-1022 : ℤ) := (div_le_self g0 W1).trans hs
    have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) := by
      rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have q3 : |val q / val s - g / W| ≤ 29 / 10 * 2 ^ (-1074 : ℤ) := by
      have a := abs_sub_le (val q / val s) (g / val s) (g / W)
      rw [e22] at vs
      have t0 : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by positivity
      generalize (2 : ℝ) ^ (-1074 : ℤ) = t at *
      linarith only [a, q1, q2, vs, t0]
    have z1 : |val q / val s| < 2 ^ (-1021 : ℤ) := by
      have a := abs_sub_abs_le_abs_sub (val q / val s) (g / W)
      rw [abs_of_nonneg vo0] at a
      have e21 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
        rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
      rw [e22] at vs
      rw [e21]
      have t0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
      generalize (2 : ℝ) ^ (-1074 : ℤ) = t at *
      linarith only [a, q3, vs, t0]
    obtain ⟨fo, eo⟩ := F64.divM_spec m fq fs sp.ne'
      (z1.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have r : |val o - val q / val s| ≤ 2 ^ (-1074 : ℤ) := by
      rw [show val o = _ from eo]
      by_cases h0 : val q / val s = 0
      · rw [h0, F64.roundAtM_of_onGrid m F64.onGrid_zero, sub_self, abs_zero]; positivity
      · refine (round_ulp m _).trans ((F64.ulp_le_of_lt h0 (E := -1021) (by norm_num) z1).trans ?_)
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine ⟨fo, close64_of_rel (k := 0) (j := 4) fo le_rfl (by norm_num) ?_ (by norm_num)⟩
    have a := abs_sub_le (val o) (val q / val s) (g / W)
    have t0 : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-1074 : ℤ) = t at *
    linarith only [a, r, q3, t0]

end Mathri.Complex.Sqrt.F64.PE2
