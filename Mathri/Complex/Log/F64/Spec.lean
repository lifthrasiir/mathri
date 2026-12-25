/-
The program of `Mathri.Complex.Log.F64.Fn` keeps the promise `CLogSpec64` within 8 ulp
(`clogFn64_spec`), for any correctly rounded `log`, `log1p` (of the base) and `atan2`.
-/
module

public import Mathri.Complex.Log.F64.Fn
import Mathri.Complex.Log.F64.Mid
import Mathri.Complex.Log.F64.ReErr
import Mathri.Complex.Log.Real
import Mathri.F64.Sign
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-! ## NaN, infinities, zeros and signs -/

private theorem mul_nan {x y : Binary64} (h : NaN64 x) : NaN64 (x * y) := by
  unfold NaN64 ExecFloat.Binary.isNaN
  rw [ExecFloat.Binary.toModel_hMul]; exact Model.isNaN_mul_of_isNaN (.inl h)

private theorem add_nan {x y : Binary64} (h : NaN64 y) : NaN64 (x + y) := by
  unfold NaN64 ExecFloat.Binary.isNaN
  rw [ExecFloat.Binary.toModel_hAdd]; exact Model.isNaN_add_of_isNaN (.inr h)

private theorem scF_nan (sc : Option Nat) {r : Binary64} (h : NaN64 r) : NaN64 (scF sc r) := by
  unfold scF
  cases sc
  · exact h
  · exact mul_nan h

private theorem uF64_nan (one : Bool) {x : Binary64} (h : NaN64 x) : NaN64 (uF64 one x) := by
  cases one
  · exact h
  · unfold uF64
    rw [ite_eq_left rfl]
    split_ifs
    · exact h
    · exact add_nan h

private theorem uF64_inf (one : Bool) :
    uF64 one F64.inf64 = F64.inf64 ∧ uF64 one F64.ninf64 = F64.ninf64 := by
  cases one <;> decide +kernel

private theorem inf_facts : ExecFloat.Binary.isFinite F64.inf64 = false ∧
    ExecFloat.Binary.isFinite F64.ninf64 = false ∧ ExecFloat.Binary.isNaN F64.inf64 = false ∧
    ExecFloat.Binary.isNaN F64.ninf64 = false := by
  decide

/-- A zero is one of two words. -/
private theorem zero_cases {y : Binary64} (hy : Fin64 y) (h0 : val y = 0) :
    y = d64 0 ∨ y = d64 0x8000000000000000 := by
  have h := F64.word_zero hy h0
  have h2 : ExecFloat.Binary.toNatBits y < 2 ^ 64 :=
    (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow
  rcases (by omega : ExecFloat.Binary.toNatBits y = 0 ∨
    ExecFloat.Binary.toNatBits y = 0x8000000000000000) with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h]

private theorem zero_facts : neg64 (d64 0) = false ∧ neg64 (d64 0x8000000000000000) = true ∧
    isNegZero64 (d64 0) = false ∧ isNegZero64 (d64 0x8000000000000000) = true := by decide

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

/-! ## The parts of the exact value -/

private theorem clogV_re64 (L u y : ℝ) (b : Bool) :
    (clogV L u y b).re = Real.log (u ^ 2 + y ^ 2) / L / 2 := by
  unfold clogV
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Complex.conj_re,
    Complex.div_ofReal_re, log_re_eq] <;> ring

private theorem clogV_im64 (L u y : ℝ) (b : Bool) :
    (clogV L u y b).im = (if b then -1 else 1) * (Complex.arg ⟨u, y⟩ / L) := by
  unfold clogV
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Complex.conj_im,
    Complex.div_ofReal_im, Complex.log_im] <;> ring

private theorem close_self {x : Binary64} (h : Fin64 x) (p : ℤ) : F64.Close64 x (val x) p :=
  .inl ⟨h, by rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) (ulp64_nonneg _)⟩

/-! ## The imaginary part -/

section

variable {one : Bool} {sc : Option Nat} {kw : ℕ} {L : ℝ} {a : Binary64 → Binary64 → Binary64}

/-- The zeros come out with their signs. -/
private theorem scF_zero (hs : ScaleOK64 sc kw L) {y : Binary64} (hy : Fin64 y)
    (h0 : val y = 0) : scF sc y = y := by
  rcases zero_cases hy h0 with rfl | rfl
  · exact hs.zero.1
  · exact hs.zero.2

/-- What is used of `u` in binary64. -/
private theorem u_facts (one : Bool) {x : Binary64} (hx : Fin64 x) :
    Fin64 (uF64 one x) ∧
      |val (uF64 one x) - (off one + val x)| ≤ 1 / 2 ^ 53 * |off one + val x| ∧
      (off one + val x ≠ 0 → val (uF64 one x) ≠ 0 ∧
        neg64 (uF64 one x) = decide (off one + val x < 0)) ∧
      (off one + val x = 0 → val (uF64 one x) = 0) := by
  obtain ⟨f, e⟩ := uF64_near one hx
  refine ⟨f, e, fun h0 => ?_, fun h0 => ?_⟩
  · have hs : val (uF64 one x) ≠ 0 ∧ (val (uF64 one x) < 0 ↔ off one + val x < 0) := by
      have hk : (1 : ℝ) / 2 ^ 53 * |off one + val x| < |off one + val x| := by
        have := abs_pos.2 h0; norm_num; linarith only [this]
      obtain ⟨e1, e2⟩ := abs_lt.1 (e.trans_lt hk)
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [abs_of_neg h] at e2
        have : val (uF64 one x) < 0 := by linarith only [e2]
        exact ⟨this.ne, by simp only [this, h]⟩
      · rw [abs_of_pos h] at e1
        have : 0 < val (uF64 one x) := by linarith only [e1]
        exact ⟨this.ne', by simp only [not_lt.2 this.le, not_lt.2 h.le]⟩
    exact ⟨hs.1, by rw [neg64_iff f hs.1]; simp only [hs.2]⟩
  · rw [h0, abs_zero, mul_zero, sub_zero] at e
    exact abs_nonpos_iff.1 e

private theorem at_axis (ha : Atan2.Atan2Spec64CR a) {x y : Binary64} (hx : Fin64 x)
    (hy : Fin64 y) (h0 : val y = 0) : a y (uF64 one x) =
      if neg64 (uF64 one x) = true then sgW (neg64 y) Atan2.a2w64.pi else y :=
  ha.2.2.1 y (uF64 one x) hy h0 (F64.not_nan_of_fin (u_facts one hx).1)

/-- Right of the pole a zero stays. -/
private theorem im_zero (hs : ScaleOK64 sc kw L) (ha : Atan2.Atan2Spec64CR a) {x y : Binary64}
    (hx : Fin64 x) (hy : Fin64 y) (h0 : val y = 0)
    (hu : neg64 (uF64 one x) = false) : imP64 one sc a x y = y := by
  unfold imP64
  rw [at_axis ha hx hy h0, hu, ite_eq_right (by decide)]; exact scF_zero hs hy h0

/-- On the cut, `±π/L`. -/
private theorem im_cut (hs : ScaleOK64 sc kw L) (ha : Atan2.Atan2Spec64CR a) {x y : Binary64}
    (hx : Fin64 x) (hy : Fin64 y) (h0 : val y = 0)
    (hu : neg64 (uF64 one x) = true) :
    F64.Close64 (imP64 one sc a x y) ((if neg64 y then -1 else 1) * (Real.pi / L)) 3 := by
  unfold imP64
  rw [at_axis ha hx hy h0, hu, ite_eq_left rfl]; exact scF_word hs _ (.inl ⟨rfl, rfl⟩)

/-- **The imaginary part**, off the pole. -/
theorem im_close64 (hs : ScaleOK64 sc kw L) (ha : Atan2.Atan2Spec64CR a) {x y : Binary64}
    (hx : Fin64 x) (hy : Fin64 y) (hw : off one + val x ≠ 0 ∨ val y ≠ 0) :
    F64.Close64 (imP64 one sc a x y)
      (clogV L (off one + val x) (val y) (isNegZero64 y)).im 3 := by
  obtain ⟨fU, eU, hU, hU0⟩ := u_facts one hx
  obtain ⟨z3, z4, z5, z6⟩ := zero_facts
  rw [clogV_im64]
  by_cases h0 : val y = 0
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
      exact close_self hy 3
  · have hnz : isNegZero64 y = false := by
      refine decide_eq_false (fun h => F64.word_nonzero hy h0 ?_)
      rw [h]; norm_num
    rw [hnz, ite_eq_right (by decide), one_mul]
    by_cases hu : off one + val x = 0
    · -- above or below the pole
      have h' : a y (uF64 one x) = sgW (neg64 y) Atan2.a2w64.pi2 :=
        ha.2.2.2.1 y (uF64 one x) hy h0 fU (hU0 hu)
      have hc := scF_word hs (neg64 y) (.inr (.inl ⟨rfl, rfl⟩))
      rw [neg64_iff hy h0] at hc h'
      unfold imP64; rw [h']
      convert hc using 1
      rw [hu]
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, h⟩, decide_eq_true h, ite_eq_left rfl]; ring
      · rw [Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, h⟩, decide_eq_false (not_lt.2 h.le),
          ite_eq_right (by decide)]; ring
    · rw [arg_eq_atan2R hu]
      obtain ⟨f, e⟩ := at_near64 ha hy fU h0 hu eU
      refine scF_close hs f e ?_
      have := Complex.abs_arg_le_pi ⟨off one + val x, val y⟩
      rw [arg_eq_atan2R hu] at this
      exact this.trans Real.pi_le_four

/-- The imaginary part beside an infinity, without a NaN. -/
theorem im_inf64 (hs : ScaleOK64 sc kw L) (ha : Atan2.Atan2Spec64CR a) {x y : Binary64}
    (hi : Inf64 x ∨ Inf64 y) (nx : ¬ NaN64 x) (ny : ¬ NaN64 y) :
    F64.Close64 (imP64 one sc a x y) (sgn64 y * (infDir64 x y / L)) 3 ∧
      (infDir64 x y = 0 → imP64 one sc a x y = zeroLike64 y) := by
  obtain ⟨i1, i2, i3, i4⟩ := inf_facts
  have hpi := Real.pi_pos
  have hX : Inf64 x → ExecFloat.Binary.isFinite x = false ∧ ExecFloat.Binary.isNaN x = false ∧
      uF64 one x = x := by
    rintro (rfl | rfl)
    · exact ⟨i1, i3, (uF64_inf one).1⟩
    · exact ⟨i2, i4, (uF64_inf one).2⟩
  have hF : ∀ z : Binary64, ¬ NaN64 z → ¬ Inf64 z → Fin64 z := by
    intro z h1 h2
    rcases class64 z with h | h | h | h
    · exact h
    · exact absurd (.inl h) h2
    · exact absurd (.inr h) h2
    · exact absurd h h1
  unfold imP64
  by_cases hy : Inf64 y
  · -- `y` infinite
    have hY : ExecFloat.Binary.isFinite y = false ∧ ExecFloat.Binary.isNaN y = false := by
      rcases hy with rfl | rfl
      · exact ⟨i1, i3⟩
      · exact ⟨i2, i4⟩
    have hU : ExecFloat.Binary.isNaN (uF64 one x) = false := by
      by_cases hx : Inf64 x
      · rw [(hX hx).2.2]; exact (hX hx).2.1
      · exact F64.not_nan_of_fin (u_facts one (hF x nx hx)).1
    have h' : a y (uF64 one x) =
        if ExecFloat.Binary.isFinite (uF64 one x) = true then sgW (neg64 y) Atan2.a2w64.pi2
        else if neg64 (uF64 one x) = true then sgW (neg64 y) Atan2.a2w64.pi34
        else sgW (neg64 y) Atan2.a2w64.pi4 := ha.2.2.2.2.2 y (uF64 one x) hY hU
    by_cases hx : Inf64 x
    · obtain ⟨a1, -, a4⟩ := hX hx
      rw [a4, a1, ite_eq_right (by decide)] at h'
      unfold infDir64
      rw [a1, hY.1, ite_eq_right (by decide), ite_eq_right (by decide), a4, h']
      cases neg64 x
      · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact ⟨scF_word hs _ (.inr (.inr (.inl ⟨rfl, rfl⟩))),
          fun h => absurd h (by linarith only [hpi, h] : False).elim⟩
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨scF_word hs _ (.inr (.inr (.inr ⟨rfl, rfl⟩))),
          fun h => absurd h (by linarith only [hpi, h] : False).elim⟩
    · have fx := hF x nx hx
      rw [ite_eq_left (u_facts one fx).1] at h'
      unfold infDir64
      rw [ite_eq_left (show ExecFloat.Binary.isFinite x = true from fx), h']
      exact ⟨scF_word hs _ (.inr (.inl ⟨rfl, rfl⟩)),
        fun h => absurd h (by linarith only [hpi, h] : False).elim⟩
  · -- `y` finite, `x` infinite
    have fy := hF y ny hy
    obtain ⟨a1, a3, a4⟩ := hX (hi.resolve_right hy)
    have h' : a y (uF64 one x) =
        if neg64 x = true then sgW (neg64 y) Atan2.a2w64.pi else sgW (neg64 y) 0 := by
      rw [a4]
      by_cases h0 : val y = 0
      · have h' : a y x = if neg64 x = true then sgW (neg64 y) Atan2.a2w64.pi else y :=
          ha.2.2.1 y x fy h0 a3
        have : y = sgW (neg64 y) 0 := by
          obtain ⟨z1, z2, -⟩ := zero_facts
          rcases zero_cases fy h0 with rfl | rfl
          · rw [z1]; rfl
          · rw [z2]; rfl
        rw [h', ← this]
      · exact ha.2.2.2.2.1 y x fy h0 ⟨a1, a3⟩
    unfold infDir64
    rw [a1, ite_eq_right (by decide),
      ite_eq_left (show ExecFloat.Binary.isFinite y = true from fy), h']
    cases neg64 x
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      have hz : scF sc (sgW (neg64 y) 0) = zeroLike64 y := by
        unfold zeroLike64
        cases neg64 y
        · exact hs.zero.1
        · exact hs.zero.2
      refine ⟨?_, fun _ => hz⟩
      rw [hz, zero_div, mul_zero]
      have h2 : Fin64 (zeroLike64 y) ∧ val (zeroLike64 y) = 0 := by
        unfold zeroLike64
        cases neg64 y
        · exact F64.zero_of_magword (by decide)
        · exact F64.zero_of_magword (by decide)
      rw [← h2.2]; exact close_self h2.1 3
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨scF_word hs _ (.inl ⟨rfl, rfl⟩), fun h => absurd h hpi.ne'⟩

end

/-! ## The promise -/

private theorem eq_mone {x : Binary64} (h : val x = -1) : x = d64 wMOne := by
  have h0 := wMOne_spec.2
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel (d64 wMOne)) (h.trans h0.symm)
    (fun h' => by have h' : val x = 0 := h'; rw [h] at h'; norm_num at h')
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits (d64 wMOne)]
  change ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel x).bits.toNat = _
  rw [this]; rfl

set_option maxRecDepth 10000 in
/-- **The binary64 complex logarithms within 8 ulp in each part**, for any correctly rounded `log`,
`log1p` of the base and `atan2`. -/
theorem clogFn64_spec (name : String) (one : Bool) {sc : Option Nat} {kw : ℕ} {L : ℝ}
    (hs : ScaleOK64 sc kw L) {lg lp : Fn1D} (hl : LogsOK L lg.run lp.run) {at2 : Fn2D}
    (ha : Atan2.Atan2Spec64CR at2.run) :
    CLogSpec64 one L (clogFn64 name one sc kw lg lp at2).run 3 := by
  have him := clogFn64_im name one sc kw lg lp at2
  have hre := clogFn64_re name one sc kw lg lp at2
  set f := (clogFn64 name one sc kw lg lp at2).run
  refine ⟨fun x y hx hy hw => ⟨?_, ?_⟩, fun x y hx hy h0 hu => ?_, fun x y hx hy hu h0 => ⟨?_, ?_⟩,
    fun x y h => (hre x y).2.1 h, fun x y h hx hy => ?_, fun x y h => ⟨?_, fun h1 h2 => ?_⟩,
    fun h1 x y hx hy hx0 hy0 => ?_⟩
  · rw [clogV_re64, (hre x y).1 hx hy]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h
      have : Real.log ((off one + val x) ^ 2 + val y ^ 2) / L / 2 = val x := by
        rw [h1, h2, h3]; simp [off]
      rw [this]; exact close_self hx 3
    · exact reF64_close hs hl hx hy hw
  · rw [him]; exact im_close64 hs ha hx hy hw
  · rw [him]
    refine im_zero hs ha hx hy h0 ?_
    rw [((u_facts one hx).2.2.1 hu.ne').2]; exact decide_eq_false (not_lt.2 hu.le)
  · rw [(hre x y).1 hx hy, ite_eq_right (by
      rintro ⟨h1, h2, -⟩; rw [h1, h2] at hu; norm_num [off] at hu)]
    exact reF64_pole hs hl hx hy hu h0
  · rw [him]
    cases one
    · -- `z = ±0 ± i0`
      by_cases hn : neg64 x = true
      · rw [ite_eq_left ⟨rfl, hn⟩]
        exact im_cut hs ha hx hy h0 hn
      · rw [ite_eq_right (fun h => hn h.2)]
        exact im_zero (one := false) hs ha hx hy h0
          (show neg64 x = false by simpa using hn)
    · -- `z = -1 ± i0`
      rw [ite_eq_right (by simp)]
      have hx1 : x = d64 wMOne := eq_mone (by
        simp only [off, ite_true] at hu; linarith only [hu])
      refine im_zero hs ha hx hy h0 ?_
      rw [hx1]; decide +kernel
  · rw [him]; exact im_inf64 hs ha h hx hy
  · rw [him]
    exact scF_nan sc (ha.2.1 _ _ (h.symm.imp id (uF64_nan one)))
  · rw [(hre x y).2.2 h h1 h2]
    exact scF_nan sc (ha.2.1 _ _ (h.symm.imp id (uF64_nan one)))
  · refine Prod.ext ?_ ?_
    · rw [(hre x y).1 hx hy, ite_eq_left ⟨h1, hx0, hy0⟩]
    · rw [him]
      refine im_zero hs ha hx hy hy0 ?_
      have hu : off one + val x = 1 := by rw [h1, hx0]; simp [off]
      rw [((u_facts one hx).2.2.1 (by rw [hu]; norm_num)).2, hu]
      exact decide_eq_false (by norm_num)

end Mathri.Complex.Log
