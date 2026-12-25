/-
The program of `Mathri.Complex.Log.F32.Fn` keeps the promise `CLogSpec32` within 1 ulp
(`clogFn_spec`), for any correctly rounded `log`, `log1p` (of the base) and `atan2`.
-/
module

public import Mathri.Complex.Log.F32.Fn
import Mathri.Complex.Log.Real
import Mathri.F32.Step
import Mathri.F32.Sign
import Mathri.F64.Sign
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64 rndF extF)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-! ## NaN, infinities, zeros and signs through the conversions -/

private theorem ext_nan {x : Binary32} (h : NaN32 x) : NaN64 (extF x) :=
  (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h)

private theorem rnd_nan {x : Binary64} (h : NaN64 x) : NaN32 (rndF x) :=
  (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h)

private theorem mul_nan {x y : Binary64} (h : NaN64 x) : NaN64 (x * y) := by
  unfold NaN64 ExecFloat.Binary.isNaN
  rw [ExecFloat.Binary.toModel_hMul]; exact Model.isNaN_mul_of_isNaN (.inl h)

private theorem add_nan {x y : Binary64} (h : NaN64 y) : NaN64 (x + y) := by
  unfold NaN64 ExecFloat.Binary.isNaN
  rw [ExecFloat.Binary.toModel_hAdd]; exact Model.isNaN_add_of_isNaN (.inr h)

private theorem imF_nan (sc : Option Nat) {r : Binary64} (h : NaN64 r) : NaN32 (imF sc r) := by
  unfold imF scF
  cases sc
  · exact rnd_nan h
  · exact rnd_nan (mul_nan h)

private theorem uF_nan (one : Bool) {x : Binary32} (h : NaN32 x) : NaN64 (uF one (extF x)) := by
  unfold uF
  cases one
  · exact ext_nan h
  · exact add_nan (ext_nan h)

/-- The sign bit of a binary64, as `Mathri.Atan2.A2Ends` reads it. -/
def neg64 (x : Binary64) : Bool := decide (0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x)

private theorem ext_inf : extF F32.inf32 = F64.inf64 ∧ extF F32.ninf32 = F64.ninf64 := by decide

private theorem uF_inf (one : Bool) : uF one F64.inf64 = F64.inf64 ∧ uF one F64.ninf64 = F64.ninf64 := by
  cases one <;> decide

private theorem inf_facts : ExecFloat.Binary.isFinite F64.inf64 = false ∧
    ExecFloat.Binary.isFinite F64.ninf64 = false ∧ ExecFloat.Binary.isNaN F64.inf64 = false ∧
    ExecFloat.Binary.isNaN F64.ninf64 = false ∧ neg64 F64.inf64 = false ∧
    neg64 F64.ninf64 = true ∧ neg32 F32.inf32 = false ∧ neg32 F32.ninf32 = true ∧
    ExecFloat.Binary.isFinite F32.inf32 = false ∧ ExecFloat.Binary.isFinite F32.ninf32 = false := by
  decide

/-- A zero is one of two words. -/
private theorem zero_cases {y : Binary32} (hy : F32.Fin32 y) (h0 : F32.val y = 0) :
    y = ExecFloat.Binary.ofNatBits 0 ∨ y = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have h := F32.word_zero hy h0
  have h2 := F32.bits32_lt y
  rcases (by omega : ExecFloat.Binary.toNatBits y = 0 ∨ ExecFloat.Binary.toNatBits y = 0x80000000)
    with h | h
  · left; rw [← h, ExecFloat.Binary.ofNatBits_toNatBits]
  · right; rw [← h, ExecFloat.Binary.ofNatBits_toNatBits]

private theorem zero_facts :
    extF (ExecFloat.Binary.ofNatBits 0) = d64 0 ∧
      extF (ExecFloat.Binary.ofNatBits 0x80000000) = d64 0x8000000000000000 ∧
      neg32 (ExecFloat.Binary.ofNatBits 0) = false ∧
      neg32 (ExecFloat.Binary.ofNatBits 0x80000000) = true ∧
      isNegZero32 (ExecFloat.Binary.ofNatBits 0) = false ∧
      isNegZero32 (ExecFloat.Binary.ofNatBits 0x80000000) = true ∧
      neg64 (d64 0) = false ∧ neg64 (d64 0x8000000000000000) = true := by decide

/-- The sign bit of a nonzero value is its sign. -/
private theorem neg64_iff {x : Binary64} (h : Fin64 x) (h0 : val x ≠ 0) :
    neg64 x = decide (val x < 0) := by
  obtain ⟨h1, h2, -, -⟩ := F64.val_word_sign x h
  unfold neg64
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with h | h
  · have a := h1 h
    rw [decide_eq_false (by omega), decide_eq_false (not_lt.2 a)]
  · have a := lt_of_le_of_ne (h2 h) h0
    rw [decide_eq_true (by omega), decide_eq_true a]

private theorem neg32_iff {x : Binary32} (h : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    neg32 x = decide (F32.val x < 0) := by
  obtain ⟨h1, h2, -, -⟩ := F32.val_word_sign x h
  unfold neg32
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
  · have a := h1 h
    rw [decide_eq_false (by omega), decide_eq_false (not_lt.2 a)]
  · have a := lt_of_le_of_ne (h2 h) h0
    rw [decide_eq_true (by omega), decide_eq_true a]

/-- The extension keeps the sign bit. -/
private theorem neg_ext {x : Binary32} (h : ¬ NaN32 x) : neg64 (extF x) = neg32 x := by
  obtain ⟨z1, z2, z3, z4, -, -, z7, z8⟩ := zero_facts
  obtain ⟨-, -, -, -, i5, i6, i7, i8, -, -⟩ := inf_facts
  rcases class32 x with hx | rfl | rfl | hx
  · obtain ⟨f, v⟩ := F64.ext_spec hx
    by_cases h0 : F32.val x = 0
    · rcases zero_cases hx h0 with rfl | rfl
      · rw [z1, z3, z7]
      · rw [z2, z4, z8]
    · rw [neg64_iff f (by rwa [v]), neg32_iff hx h0, v]
  · rw [ext_inf.1, i5, i7]
  · rw [ext_inf.2, i6, i8]
  · exact absurd hx h

/-! ## The parts of the exact value -/

private theorem clogV_re (L u y : ℝ) (b : Bool) :
    (clogV L u y b).re = Real.log (u ^ 2 + y ^ 2) / L / 2 := by
  unfold clogV
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Complex.conj_re,
    Complex.div_ofReal_re, log_re_eq] <;> ring

private theorem clogV_im (L u y : ℝ) (b : Bool) :
    (clogV L u y b).im = (if b then -1 else 1) * (Complex.arg ⟨u, y⟩ / L) := by
  unfold clogV
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Complex.conj_im,
    Complex.div_ofReal_im, Complex.log_im] <;> ring

private theorem close_self {x : Binary32} (h : F32.Fin32 x) (p : ℤ) : Close32 x (F32.val x) p :=
  .inl ⟨h, by rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) (ulp32_nonneg _)⟩

/-! ## The imaginary part -/

section

variable {one : Bool} {sc : Option Nat} {L : ℝ} {a : Binary64 → Binary64 → Binary64}

/-- The zeros come out with their signs. -/
private theorem imF_zero (hs : ScaleOK sc L) {y : Binary32} (hy : F32.Fin32 y)
    (h0 : F32.val y = 0) : imF sc (extF y) = y := by
  obtain ⟨z1, z2, -⟩ := zero_facts
  rcases zero_cases hy h0 with rfl | rfl
  · rw [z1]; exact hs.zero.1
  · rw [z2]; exact hs.zero.2

private theorem ext_val {y : Binary32} (hy : F32.Fin32 y) :
    Fin64 (extF y) ∧ val (extF y) = F32.val y := F64.ext_spec hy

/-- What is used of `u` in binary64. -/
private theorem u_facts (one : Bool) {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (uF one (extF x)) ∧ |val (uF one (extF x))| ≤ 2 ^ 130 ∧
      |val (uF one (extF x)) - (off one + F32.val x)| ≤ 2 ^ (-53 : ℤ) * |off one + F32.val x| ∧
      (off one + F32.val x ≠ 0 → val (uF one (extF x)) ≠ 0 ∧
        neg64 (uF one (extF x)) = decide (off one + F32.val x < 0)) ∧
      (off one + F32.val x = 0 → val (uF one (extF x)) = 0) := by
  obtain ⟨fX, vX⟩ := ext_val hx
  obtain ⟨f, b, e, -⟩ := uF_spec one fX (by rw [vX]; exact is32 hx)
  rw [vX] at e
  refine ⟨f, b, e, fun h0 => ?_, fun h0 => ?_⟩
  · have hs : val (uF one (extF x)) ≠ 0 ∧
        (val (uF one (extF x)) < 0 ↔ off one + F32.val x < 0) := by
      have hk : (2 : ℝ) ^ (-53 : ℤ) * |off one + F32.val x| < |off one + F32.val x| := by
        have := abs_pos.2 h0; norm_num; linarith only [this]
      obtain ⟨e1, e2⟩ := abs_lt.1 (e.trans_lt hk)
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [abs_of_neg h] at e2
        have : val (uF one (extF x)) < 0 := by linarith only [e2]
        exact ⟨this.ne, by simp only [this, h]⟩
      · rw [abs_of_pos h] at e1
        have : 0 < val (uF one (extF x)) := by linarith only [e1]
        exact ⟨this.ne', by simp only [not_lt.2 this.le, not_lt.2 h.le]⟩
    exact ⟨hs.1, by rw [neg64_iff f hs.1]; simp only [hs.2]⟩
  · rw [h0, abs_zero, mul_zero, sub_zero] at e
    exact abs_nonpos_iff.1 e

/-- Right of the pole a zero stays. -/
private theorem im_zero (hs : ScaleOK sc L) (ha : Atan2.Atan2Spec64CR a) {x y : Binary32}
    (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h0 : F32.val y = 0)
    (hu : neg64 (uF one (extF x)) = false) : imP one sc a x y = y := by
  obtain ⟨fY, vY⟩ := ext_val hy
  obtain ⟨fU, -⟩ := u_facts one hx
  have h := ha.2.2.1 (extF y) (uF one (extF x)) fY (by rw [vY]; exact h0) (F64.not_nan_of_fin fU)
  have h' : a (extF y) (uF one (extF x)) =
      if neg64 (uF one (extF x)) = true then sgW (neg64 (extF y)) Atan2.a2w64.pi else extF y := h
  rw [hu, ite_eq_right (by decide)] at h'
  unfold imP; rw [h']; exact imF_zero hs hy h0

/-- On the cut, `±π/L`. -/
private theorem im_cut (hs : ScaleOK sc L) (ha : Atan2.Atan2Spec64CR a) {x y : Binary32}
    (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h0 : F32.val y = 0)
    (hu : neg64 (uF one (extF x)) = true) :
    Close32 (imP one sc a x y) ((if neg32 y then -1 else 1) * (Real.pi / L)) 0 := by
  obtain ⟨fY, vY⟩ := ext_val hy
  obtain ⟨fU, -⟩ := u_facts one hx
  have h := ha.2.2.1 (extF y) (uF one (extF x)) fY (by rw [vY]; exact h0) (F64.not_nan_of_fin fU)
  have h' : a (extF y) (uF one (extF x)) =
      if neg64 (uF one (extF x)) = true then sgW (neg64 (extF y)) Atan2.a2w64.pi else extF y := h
  rw [hu, ite_eq_left rfl, neg_ext (by rw [NaN32, F32.not_nan_of_fin hy]; decide)] at h'
  unfold imP; rw [h']; exact imF_word hs _ (.inl ⟨rfl, rfl⟩)

/-- **The imaginary part**, off the pole. -/
theorem im_close (hs : ScaleOK sc L) (ha : Atan2.Atan2Spec64CR a) {x y : Binary32}
    (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hw : off one + F32.val x ≠ 0 ∨ F32.val y ≠ 0) :
    Close32 (imP one sc a x y)
      (clogV L (off one + F32.val x) (F32.val y) (isNegZero32 y)).im 0 := by
  obtain ⟨fY, vY⟩ := ext_val hy
  obtain ⟨fU, bU, eU, hU, hU0⟩ := u_facts one hx
  obtain ⟨-, -, z3, z4, z5, z6, -, -⟩ := zero_facts
  rw [clogV_im]
  by_cases h0 : F32.val y = 0
  · have hu := hw.resolve_right (fun h => h h0)
    rcases lt_or_gt_of_ne hu with h | h
    · -- the cut
      have := im_cut (one := one) hs ha hx hy h0 (by rw [(hU hu).2]; exact decide_eq_true h)
      rw [Complex.arg_eq_pi_iff.2 ⟨h, h0⟩]
      rcases zero_cases hy h0 with rfl | rfl
      · rw [z5]; rwa [z3] at this
      · rw [z6]; rwa [z4] at this
    · rw [im_zero (one := one) hs ha hx hy h0
        (by rw [(hU hu).2]; exact decide_eq_false (not_lt.2 h.le)),
        Complex.arg_eq_zero_iff.2 ⟨h.le, h0⟩, zero_div, mul_zero, ← h0]
      exact close_self hy 0
  · have hnz : isNegZero32 y = false := by
      refine decide_eq_false (fun h => F32.word_nonzero hy h0 ?_)
      rw [h]; norm_num
    rw [hnz, ite_eq_right (by decide), one_mul]
    by_cases hu : off one + F32.val x = 0
    · -- above or below the pole
      have h := ha.2.2.2.1 (extF y) (uF one (extF x)) fY (by rw [vY]; exact h0) fU (hU0 hu)
      have h' : a (extF y) (uF one (extF x)) = sgW (neg64 (extF y)) Atan2.a2w64.pi2 := h
      have hc := imF_word hs (neg64 (extF y)) (.inr (.inl ⟨rfl, rfl⟩))
      rw [neg64_iff fY (by rwa [vY]), vY] at hc h'
      unfold imP; rw [h']
      convert hc using 1
      rw [hu]
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, h⟩, decide_eq_true h, ite_eq_left rfl]; ring
      · rw [Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, h⟩, decide_eq_false (not_lt.2 h.le),
          ite_eq_right (by decide)]; ring
    · rw [arg_eq_atan2R hu]
      have hY149 : 1 / 2 ^ 149 ≤ |val (extF y)| := by
        obtain ⟨m, e, hm, -, he⟩ := F32.onGrid_val hy
        rw [vY, hm, abs_mul, abs_of_pos (F64.two_zpow_pos _)]
        have hm0 : m ≠ 0 := by rintro rfl; apply h0; rw [hm]; simp
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
        have h3 := mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
        rw [one_mul] at h3
        refine le_trans (le_of_eq (by norm_num)) h3
      obtain ⟨lo, r⟩ := at_rel ha fY fU (by rwa [vY]) (hU hu).1 hY149 bU
      rw [vY] at lo r
      obtain ⟨-, hp⟩ := atan2R_pert h0 hu (by positivity) (by norm_num) eU
      set θ := atan2R (F32.val y) (off one + F32.val x)
      set θ' := atan2R (F32.val y) (val (uF one (extF x)))
      have h1 := abs_sub_abs_le_abs_sub θ' θ
      have h2 := abs_sub_le (val (a (extF y) (uF one (extF x)))) θ' θ
      have h3 := r.2
      have hθ0 := abs_nonneg θ
      refine imF_close hs ⟨r.1, ?_⟩ ?_ ?_
      · norm_num at h1 h2 h3 hp ⊢; linarith only [h1, h2, h3, hp, hθ0]
      · have h4 : |θ'| ≤ 2 * |θ| := by norm_num at hp; linarith only [h1, hp, hθ0]
        have h5 : (1 : ℝ) / 2 ^ 400 * 2 ≤ 1 / 2 ^ 300 := by norm_num
        linarith only [h4, h5, lo]
      · have h5 : |θ| ≤ Real.pi := by
          have := Complex.abs_arg_le_pi ⟨off one + F32.val x, F32.val y⟩
          rwa [arg_eq_atan2R hu] at this
        exact h5.trans Real.pi_le_four

/-- The imaginary part beside an infinity, without a NaN. -/
theorem im_inf (hs : ScaleOK sc L) (ha : Atan2.Atan2Spec64CR a) {x y : Binary32}
    (hi : Inf32 x ∨ Inf32 y) (nx : ¬ NaN32 x) (ny : ¬ NaN32 y) :
    Close32 (imP one sc a x y) (sgn32 y * (infDir x y / L)) 0 ∧
      (infDir x y = 0 → imP one sc a x y = zeroLike32 y) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := inf_facts
  have hpi := Real.pi_pos
  -- the infinite `x`
  have hX : Inf32 x → ExecFloat.Binary.isFinite x = false ∧
      ExecFloat.Binary.isFinite (uF one (extF x)) = false ∧
      ExecFloat.Binary.isNaN (uF one (extF x)) = false ∧ neg64 (uF one (extF x)) = neg32 x := by
    rintro (rfl | rfl)
    · rw [ext_inf.1, (uF_inf one).1]; exact ⟨i9, i1, i3, by rw [i5, i7]⟩
    · rw [ext_inf.2, (uF_inf one).2]; exact ⟨i10, i2, i4, by rw [i6, i8]⟩
  have hF : ∀ z : Binary32, ¬ NaN32 z → ¬ Inf32 z → F32.Fin32 z := by
    intro z h1 h2
    rcases class32 z with h | h | h | h
    · exact h
    · exact absurd (.inl h) h2
    · exact absurd (.inr h) h2
    · exact absurd h h1
  have hsg := neg_ext ny
  unfold imP
  by_cases hy : Inf32 y
  · -- `y` infinite
    have hY : ExecFloat.Binary.isFinite (extF y) = false ∧ ExecFloat.Binary.isNaN (extF y) = false ∧
        ExecFloat.Binary.isFinite y = false := by
      rcases hy with rfl | rfl
      · rw [ext_inf.1]; exact ⟨i1, i3, i9⟩
      · rw [ext_inf.2]; exact ⟨i2, i4, i10⟩
    have hU : ExecFloat.Binary.isNaN (uF one (extF x)) = false := by
      by_cases hx : Inf32 x
      · exact (hX hx).2.2.1
      · exact F64.not_nan_of_fin (u_facts one (hF x nx hx)).1
    have h := ha.2.2.2.2.2 (extF y) (uF one (extF x)) ⟨hY.1, hY.2.1⟩ hU
    have h' : a (extF y) (uF one (extF x)) =
        if ExecFloat.Binary.isFinite (uF one (extF x)) = true then
          sgW (neg64 (extF y)) Atan2.a2w64.pi2
        else if neg64 (uF one (extF x)) = true then sgW (neg64 (extF y)) Atan2.a2w64.pi34
        else sgW (neg64 (extF y)) Atan2.a2w64.pi4 := h
    rw [hsg] at h'
    by_cases hx : Inf32 x
    · obtain ⟨a1, a2, -, a4⟩ := hX hx
      rw [a2, ite_eq_right (by decide), a4] at h'
      unfold infDir
      rw [a1, hY.2.2, ite_eq_right (by decide), ite_eq_right (by decide), h']
      cases neg32 x
      · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact ⟨imF_word hs _ (.inr (.inr (.inl ⟨rfl, rfl⟩))),
          fun h => absurd h (by linarith only [hpi, h] : False).elim⟩
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨imF_word hs _ (.inr (.inr (.inr ⟨rfl, rfl⟩))),
          fun h => absurd h (by linarith only [hpi, h] : False).elim⟩
    · have fx := hF x nx hx
      rw [ite_eq_left (u_facts one fx).1] at h'
      unfold infDir
      rw [ite_eq_left (show ExecFloat.Binary.isFinite x = true from fx), h']
      exact ⟨imF_word hs _ (.inr (.inl ⟨rfl, rfl⟩)),
        fun h => absurd h (by linarith only [hpi, h] : False).elim⟩
  · -- `y` finite, `x` infinite
    have fy := hF y ny hy
    obtain ⟨fY, vY⟩ := ext_val fy
    obtain ⟨a1, a2, a3, a4⟩ := hX (hi.resolve_right hy)
    have h' : a (extF y) (uF one (extF x)) =
        if neg32 x = true then sgW (neg32 y) Atan2.a2w64.pi else sgW (neg32 y) 0 := by
      by_cases h0 : F32.val y = 0
      · have h := ha.2.2.1 (extF y) (uF one (extF x)) fY (by rw [vY]; exact h0) a3
        have h' : a (extF y) (uF one (extF x)) =
          if neg64 (uF one (extF x)) = true then sgW (neg64 (extF y)) Atan2.a2w64.pi
            else extF y := h
        rw [h', hsg, a4]
        obtain ⟨z1, z2, z3, z4, -⟩ := zero_facts
        have : extF y = sgW (neg32 y) 0 := by
          rcases zero_cases fy h0 with rfl | rfl
          · rw [z1, z3]; rfl
          · rw [z2, z4]; rfl
        rw [this]
      · have h := ha.2.2.2.2.1 (extF y) (uF one (extF x)) fY (by rwa [vY]) ⟨a2, a3⟩
        have h' : a (extF y) (uF one (extF x)) =
          if neg64 (uF one (extF x)) = true then sgW (neg64 (extF y)) Atan2.a2w64.pi
            else sgW (neg64 (extF y)) 0 := h
        rw [h', hsg, a4]
    unfold infDir
    rw [a1, ite_eq_right (by decide),
      ite_eq_left (show ExecFloat.Binary.isFinite y = true from fy), h']
    cases neg32 x
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      have hz : imF sc (sgW (neg32 y) 0) = zeroLike32 y := by
        unfold zeroLike32
        cases neg32 y
        · exact hs.zero.1
        · exact hs.zero.2
      refine ⟨?_, fun _ => hz⟩
      rw [hz, zero_div, mul_zero]
      have h2 : F32.Fin32 (zeroLike32 y) ∧ F32.val (zeroLike32 y) = 0 := by
        unfold zeroLike32
        cases neg32 y
        · exact F32.zero_of_magword (by decide)
        · exact F32.zero_of_magword (by decide)
      rw [← h2.2]; exact close_self h2.1 0
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨imF_word hs _ (.inl ⟨rfl, rfl⟩), fun h => absurd h hpi.ne'⟩

end

/-! ## The promise -/

set_option maxRecDepth 10000 in
/-- **The binary32 complex logarithms within 1 ulp in each part**, for any correctly rounded `log`,
`log1p` of the base and `atan2`. -/
theorem clogFn_spec (name : String) (one : Bool) {sc : Option Nat} {L : ℝ} (hs : ScaleOK sc L)
    {lg lp : Fn1D} (hl : LogsOK L lg.run lp.run) {at2 : Fn2D} (ha : Atan2.Atan2Spec64CR at2.run) :
    CLogSpec32 one L (clogFn name one sc lg lp at2).run 0 := by
  have him := clogFn_im name one sc lg lp at2
  have hre := clogFn_re name one sc lg lp at2
  set f := (clogFn name one sc lg lp at2).run
  refine ⟨fun x y hx hy hw => ⟨?_, ?_⟩, fun x y hx hy h0 hu => ?_, fun x y hx hy hu h0 => ⟨?_, ?_⟩,
    fun x y h => (hre x y).2.1 h, fun x y h hx hy => ?_, fun x y h => ⟨?_, fun h1 h2 => ?_⟩,
    fun h1 x y hx hy hx0 hy0 => ?_⟩
  · rw [clogV_re, (hre x y).1 hx hy]
    obtain ⟨fX, vX⟩ := ext_val hx
    obtain ⟨fY, vY⟩ := ext_val hy
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h
      have : Real.log ((off one + F32.val x) ^ 2 + F32.val y ^ 2) / L / 2 = F32.val x := by
        rw [h1, h2, h3]; simp [off]
      rw [this]; exact close_self hx 0
    · have := reF_rel (one := one) hl hs.lo hs.hi fX fY (by rw [vX]; exact is32 hx)
        (by rw [vY]; exact is32 hy) (by rwa [vX, vY])
      rw [vX, vY] at this
      exact this.close32 (by norm_num)
  · rw [him]; exact im_close hs ha hx hy hw
  · rw [him]
    refine im_zero hs ha hx hy h0 ?_
    rw [((u_facts one hx).2.2.2.1 hu.ne').2]; exact decide_eq_false (not_lt.2 hu.le)
  · rw [(hre x y).1 hx hy, ite_eq_right (by
      rintro ⟨h1, h2, -⟩; rw [h1, h2] at hu; norm_num [off] at hu)]
    obtain ⟨fX, vX⟩ := ext_val hx
    obtain ⟨fY, vY⟩ := ext_val hy
    exact reF_pole hl fX fY (by rw [vX]; exact is32 hx) (by rw [vY]; exact is32 hy)
      (by rwa [vX]) (by rwa [vY])
  · rw [him]
    have nx : ¬ NaN32 x := by rw [NaN32, F32.not_nan_of_fin hx]; decide
    cases one
    · -- `z = ±0 ± i0`
      by_cases hn : neg32 x = true
      · rw [ite_eq_left ⟨rfl, hn⟩]
        exact im_cut hs ha hx hy h0 (by
          change neg64 (extF x) = true; rw [neg_ext nx]; exact hn)
      · rw [ite_eq_right (fun h => hn h.2)]
        exact im_zero hs ha hx hy h0 (by
          change neg64 (extF x) = false; rw [neg_ext nx]; simpa using hn)
    · -- `z = -1 ± i0`
      rw [ite_eq_right (by simp)]
      have hx1 : x = ExecFloat.Binary.ofNatBits 0xbf800000 := by
        have h1 : F32.val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = -1 := by
          have e := (ext_val (y := ExecFloat.Binary.ofNatBits 0xbf800000) (by decide)).2
          rw [← e, show extF (ExecFloat.Binary.ofNatBits 0xbf800000) = d64 wMOne by decide]
          exact wMOne_spec.2
        have h2 : F32.val x = F32.val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) := by
          rw [h1]; simp only [off, ite_true] at hu; linarith only [hu]
        have h3 := F32.bits_eq_of_val h2 (by rw [h1]; norm_num)
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h3]; decide
      refine im_zero hs ha hx hy h0 ?_
      rw [hx1]; decide
  · rw [him]; exact im_inf hs ha h hx hy
  · rw [him]
    exact imF_nan sc (ha.2.1 _ _ (h.symm.imp ext_nan (uF_nan one)))
  · rw [(hre x y).2.2 h h1 h2]
    exact imF_nan sc (ha.2.1 _ _ (h.symm.imp ext_nan (uF_nan one)))
  · refine Prod.ext ?_ ?_
    · rw [(hre x y).1 hx hy, ite_eq_left ⟨h1, hx0, hy0⟩]
    · rw [him]
      refine im_zero hs ha hx hy hy0 ?_
      have hu : off one + F32.val x = 1 := by rw [h1, hx0]; simp [off]
      rw [((u_facts one hx).2.2.2.1 (by rw [hu]; norm_num)).2, hu]
      exact decide_eq_false (by norm_num)

end Mathri.Complex.Log
