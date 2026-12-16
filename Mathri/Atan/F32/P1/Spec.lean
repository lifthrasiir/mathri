/-
The kernels of `Mathri.Atan.F32.P1.Fn` are within 2 ulp of their functions (`asinK_spec`,
`acosK_spec`, `atanK_spec`), branch by branch, from the checked pieces (`Mathri.Atan.F32.P1.PcsA`,
`PcsB`, `PcsC`, through `lo_core` and `hi_core`) and the identities that turn each function into
the branch's ideal sum:
* `asin a` below `1/2`, `acos ±a = π/2 ∓ asin a`;
* above, `asin a = π/2 - 2·asin √w`, `acos a = 2·asin √w`, `acos (-a) = π - 2·asin √w`
  (`w = (1 - a)/2`), and `acos 1 = 0` on its own;
* `atan a` up to `1`, `atan a = π/2 - atan (1/a)` above.
-/
module

public import Mathri.Atan.F32.P1.Err
public import Mathri.Atan.F32.P1.Shell
public import Mathri.Atan.F32.P1.PcsA
public import Mathri.Atan.F32.P1.PcsB
public import Mathri.Atan.F32.P1.PcsC
public import Mathri.F32.Cmp
import Mathri.Atan.F64.P0.SqCore

@[expose] public section

namespace Mathri.Atan.P1

set_option exponentiation.threshold 2000

open Mathri.Atan Mathri.Atan.F32.P1.Data Mathri.Atan.F32.P1 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Fin32 val ulp wordOf ax_toNat wordAbs32 word_cmp32 word_lt_le32)
open Mathri.Sinh (hb)

/-! ## The word tests -/

theorem wa_half : wordAbs32 0x3f000000 = 1 / 2 := by unfold wordAbs32; norm_num
theorem wa_one : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num
theorem wa_below : wordAbs32 (0x3f800000 - 1) = 1 - 1 / 2 ^ 24 := by unfold wordAbs32; norm_num

theorem lo_true {x : Binary32} (hx : Fin32 x) (h : loOf (axOf x) = true) : |val x| < 1 / 2 := by
  simp only [loOf, decide_eq_true_eq, ax_toNat] at h
  rw [← wa_half]; exact (word_cmp32 hx (by norm_num)).1 h

theorem lo_false {x : Binary32} (hx : Fin32 x) (h : loOf (axOf x) = false) : 1 / 2 ≤ |val x| := by
  simp only [loOf, decide_eq_false_iff_not, not_lt, ax_toNat] at h
  rw [← wa_half]
  rcases h.lt_or_eq with h | h
  · exact ((word_cmp32 hx (by norm_num)).2.2 h).le
  · exact ((word_cmp32 hx (by norm_num)).2.1 h.symm).ge

theorem hi_true {x : Binary32} (hx : Fin32 x) (h : hiOf (axOf x) = true) : 1 < |val x| := by
  simp only [hiOf, decide_eq_true_eq, ax_toNat] at h
  rw [← wa_one]; exact (word_cmp32 hx (by norm_num)).2.2 h

theorem hi_false {x : Binary32} (hx : Fin32 x) (h : hiOf (axOf x) = false) : |val x| ≤ 1 := by
  simp only [hiOf, decide_eq_false_iff_not, not_lt, ax_toNat] at h
  rw [← wa_one]
  rcases h.lt_or_eq with h | h
  · exact ((word_cmp32 hx (by norm_num)).1 h).le
  · exact ((word_cmp32 hx (by norm_num)).2.1 h).le

theorem neg_false {x : Binary32} (hx : Fin32 x) (h : negOf (wordOf x) = false) :
    val x = |val x| := by
  simp only [negOf, decide_eq_false_iff_not, not_lt, F32.wordOf_toNat,
    show (0x7fffffff#32).toNat = 2147483647 from rfl] at h
  rw [abs_of_nonneg ((F32.val_word_sign x hx).1 (by omega))]

theorem neg_true {x : Binary32} (hx : Fin32 x) (h : negOf (wordOf x) = true) :
    val x = -|val x| := by
  simp only [negOf, decide_eq_true_eq, F32.wordOf_toNat,
    show (0x7fffffff#32).toNat = 2147483647 from rfl] at h
  rw [abs_of_nonpos ((F32.val_word_sign x hx).2.1 (by omega)), neg_neg]

/-! ## `u = RN(√w)` above `1/2` -/

/-- The error of `arcsin √w` against `u·T(w)` on a piece of a branch above `1/2`. -/
theorem hiT {k : Kind} {p : Piece} (hk : k.hi = true) (hp : k.pOK p = true) {a : Binary32}
    (fa : Fin32 a) (h0 : (1 / 2 : ℝ) ≤ val a) (h1 : val a ≤ 1) (hp1 : (p.lo : ℝ) ≤ val a) :
    |Real.arcsin √((1 - val a) / 2) -
        val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)) * hb asA ((1 - val a) / 2)| ≤
      (eA : ℝ) * p.uhi + (rb p.uhi : ℝ) * (1 + ((1 - p.lo) / 2 : ℚ) * (pM : ℝ)) := by
  obtain ⟨g1, -, g3, -, g5, -, -, -, g9⟩ := Kind.pOK_hi hk hp
  obtain ⟨fw, vw, -⟩ := w_exact fa h0 h1
  have hw0 : (0 : ℝ) ≤ (1 - val a) / 2 := by linarith only [h1]
  have hW : (1 - val a) / 2 ≤ (((1 - p.lo) / 2 : ℚ) : ℝ) := by push_cast; linarith only [hp1]
  have hU : √((1 - val a) / 2) ≤ p.uhi := by
    have hu2 : (((1 - p.lo) / 2 : ℚ) : ℝ) ≤ (p.uhi : ℝ) ^ 2 := by rw [sq]; exact_mod_cast g5
    have := Real.sqrt_le_sqrt (hW.trans hu2)
    rwa [Real.sqrt_sq (by exact_mod_cast g3.trans g9)] at this
  have hr : |val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)) - √((1 - val a) / 2)| ≤
      (rb p.uhi : ℝ) := by
    rw [F32.sqrt_val fw (by rw [vw]; exact hw0), vw]
    exact rb_sound (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hU)
  have hW4 : (((1 - p.lo) / 2 : ℚ) : ℝ) ≤ 1 / 4 := by
    have : ((1 / 2 : ℚ) : ℝ) ≤ p.lo := by exact_mod_cast g1
    push_cast at this ⊢; linarith only [this]
  exact hi_err hw0 hW hW4 hU hr

/-- The sum above `1/2`, `σ` on `u = RN(√w)` and `w`. -/
abbrev hiSum (k : Kind) (a : Binary32) : Binary32 :=
  cT.evF (env5 (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32))
    ((d32 wOne32 - a) * d32 wHalf32) k.kF k.cF k.dF) +
  k.d.evF (env5 (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32))
    ((d32 wOne32 - a) * d32 wHalf32) k.kF k.cF k.dF)

/-- The sum below `1/2` (and for `atan`), `σ` on `u`. -/
abbrev loSum (k : Kind) (u : Binary32) : Binary32 :=
  cT.evF (env5 u (d32 wZero32) k.kF k.cF k.dF) + k.d.evF (env5 u (d32 wZero32) k.kF k.cF k.dF)

/-! ## asinf -/

theorem asinK_spec {x : Binary32} (hx : Fin32 x) (h1 : |val x| ≤ 1) (h12 : 1 / 2 ^ 12 ≤ |val x|) :
    Fin32 (asinK (axOf x)) ∧
      |val (asinK (axOf x)) - Real.arcsin (|val x|)| ≤
        2 ^ (1 : ℤ) * ulp (Real.arcsin (|val x|)) := by
  obtain ⟨fa, va⟩ := aOf_ax hx
  cases hlo : loOf (axOf x)
  · have h05 := lo_false hx hlo
    rw [← va] at h1 h05 ⊢
    have e : asinK (axOf x) = hiSum .asinHi (aOf (axOf x)) := by
      simp only [asinK, hlo]; rfl
    rw [e]
    refine hi_core rfl rfl rfl PcsB.asinHi_ok fa h05
      (by simp only [Kind.dom]; push_cast; linarith only [h1]) h1 ?_
    intro p hp hp1 _ _ _
    rw [show Kind.asinHi.d = dHi from rfl, ev_hi]
    have hT := hiT rfl hp fa h05 h1 hp1
    rw [sq_halve h05 h1]
    simp only [Kind.kcd, cMTwo, cCK, cDK, qMTwo32, Kind.A]
    have hc := ck_err
    push_cast at hT hc ⊢
    rw [abs_le] at hT hc ⊢
    constructor <;> linarith only [hT.1, hT.2, hc.1, hc.2]
  · have hlt := lo_true hx hlo
    rw [← va] at h12 hlt ⊢
    have e : asinK (axOf x) = loSum .asinLo (aOf (axOf x)) := by
      simp only [asinK, hlo]; rfl
    rw [e]
    refine lo_core rfl rfl PcsA.asinLo_ok fa
      (by simp only [Kind.dom]; push_cast; linarith only [h12])
      (by simp only [Kind.dom]; push_cast; linarith only [hlt]) ?_
    intro p _ hp2
    rw [show Kind.asinLo.d = dLo from rfl, ev_lo]
    have h0 : (0 : ℝ) ≤ val (aOf (axOf x)) := by linarith only [h12]
    have ha := as_approx h0 hlt.le
    simp only [Kind.kcd, cOne, cZero, qOne32, qZero32, Kind.A, eA]
    push_cast
    rw [zero_add, zero_add, one_mul]
    refine ha.trans ?_
    linarith only [hp2]

/-! ## acosf -/

theorem acos_one_bits (ux : BitVec 32) (h : negOf ux = false) :
    acosK 0x3f800000#32 ux = d32 wZero32 := by
  have e : acosK 0x3f800000#32 ux =
      sqKerF (aOf 0x3f800000#32) (d32 wTwo32) (d32 wZero32) (d32 wZero32) false := by
    unfold acosK; rw [h]; rfl
  have : ExecFloat.Binary.toNatBits (sqKerF (aOf 0x3f800000#32) (d32 wTwo32) (d32 wZero32)
      (d32 wZero32) false) = wZero32 := by decide +kernel
  rw [e, ← ExecFloat.Binary.ofNatBits_toNatBits (sqKerF _ _ _ _ _), this]

theorem acosK_spec {x : Binary32} (hx : Fin32 x) (h1 : |val x| ≤ 1) :
    Fin32 (acosK (axOf x) (wordOf x)) ∧
      |val (acosK (axOf x) (wordOf x)) - Real.arccos (val x)| ≤
        2 ^ (1 : ℤ) * ulp (Real.arccos (val x)) := by
  obtain ⟨fa, va⟩ := aOf_ax hx
  have hdom := (Mathri.Atan.dom_ax (x := x)).2 ⟨hx, h1⟩
  cases hlo : loOf (axOf x) <;> cases hng : negOf (wordOf x)
  · -- above `1/2`, `x > 0`
    have h05 := lo_false hx hlo
    have hxv := neg_false hx hng
    by_cases hone : (axOf x).toNat = 0x3f800000
    · have hv1 : |val x| = 1 := by
        rw [ax_toNat] at hone
        rw [(word_cmp32 hx (by norm_num)).2.1 hone, wa_one]
      have eax : axOf x = 0x3f800000#32 := BitVec.eq_of_toNat_eq (by rw [hone]; rfl)
      rw [eax, acos_one_bits _ hng, hxv, hv1, Real.arccos_one]
      obtain ⟨f0, v0⟩ := F32.of_decodes (w := wZero32) (q := 0) (by decide +kernel)
      refine ⟨f0, ?_⟩
      rw [v0]; simp only [Rat.cast_zero, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (ulp_nonneg32 _)
    have hlt1 : (axOf x).toNat < 0x3f800000 := by
      have : (axOf x).toNat < 0x3f800001 := hdom
      omega
    have hH : |val x| ≤ 1 - 1 / 2 ^ 24 := by
      rw [ax_toNat] at hlt1
      rw [← wa_below]; exact word_lt_le32 hx (by norm_num) hlt1
    rw [hxv, ← va]; rw [← va] at h1 h05 hH
    have e : acosK (axOf x) (wordOf x) = hiSum .acosHiPos (aOf (axOf x)) := by
      simp only [acosK, hlo, hng]; rfl
    rw [e]
    refine hi_core rfl rfl rfl PcsB.acosHiPos_ok fa h05
      (by simp only [Kind.dom]; push_cast; linarith only [hH]) h1 ?_
    intro p hp hp1 _ _ _
    rw [show Kind.acosHiPos.d = dHi from rfl, ev_hi]
    have hT := hiT rfl hp fa h05 h1 hp1
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h05 h1]
    simp only [Kind.kcd, cTwo, cZero, qTwo32, qZero32, Kind.A]
    push_cast at hT ⊢
    rw [abs_le] at hT ⊢
    constructor <;> linarith only [hT.1, hT.2]
  · -- above `1/2`, `x < 0`
    have h05 := lo_false hx hlo
    have hxv := neg_true hx hng
    rw [hxv, ← va]; rw [← va] at h1 h05
    have e : acosK (axOf x) (wordOf x) = hiSum .acosHiNeg (aOf (axOf x)) := by
      simp only [acosK, hlo, hng]; rfl
    rw [e]
    refine hi_core rfl rfl rfl PcsB.acosHiNeg_ok fa h05
      (by simp only [Kind.dom]; push_cast; linarith only [h1]) h1 ?_
    intro p hp hp1 _ _ _
    rw [show Kind.acosHiNeg.d = dHi from rfl, ev_hi]
    have hT := hiT rfl hp fa h05 h1 hp1
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h05 h1]
    simp only [Kind.kcd, cMTwo, cPIh, cPIl, qMTwo32, Kind.A]
    have hc := pi_err
    push_cast at hT hc ⊢
    rw [abs_le] at hT hc ⊢
    constructor <;> linarith only [hT.1, hT.2, hc.1, hc.2]
  · -- below `1/2`, `x ≥ 0`
    have hlt := lo_true hx hlo
    have hxv := neg_false hx hng
    rw [hxv, ← va]; rw [← va] at hlt
    have h0 : (0 : ℝ) ≤ val (aOf (axOf x)) := by rw [va]; exact abs_nonneg _
    have e : acosK (axOf x) (wordOf x) = loSum .acosLoPos (aOf (axOf x)) := by
      simp only [acosK, hlo, hng]; rfl
    rw [e]
    refine lo_core rfl rfl PcsA.acosLoPos_ok fa (by simp only [Kind.dom]; push_cast; exact h0)
      (by simp only [Kind.dom]; push_cast; linarith only [hlt]) ?_
    intro p _ hp2
    rw [show Kind.acosLoPos.d = dLo from rfl, ev_lo]
    have ha := as_approx h0 hlt.le
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    simp only [Kind.kcd, cMOne, cPI2h, cPI2l, qMOne32, Kind.A, eA]
    have hc := pi2_err
    push_cast at ha hc ⊢
    rw [abs_le] at ha hc ⊢
    constructor <;> linarith only [ha.1, ha.2, hc.1, hc.2, hp2]
  · -- below `1/2`, `x < 0`
    have hlt := lo_true hx hlo
    have hxv := neg_true hx hng
    rw [hxv, ← va]; rw [← va] at hlt
    have h0 : (0 : ℝ) ≤ val (aOf (axOf x)) := by rw [va]; exact abs_nonneg _
    have e : acosK (axOf x) (wordOf x) = loSum .acosLoNeg (aOf (axOf x)) := by
      simp only [acosK, hlo, hng]; rfl
    rw [e]
    refine lo_core rfl rfl PcsA.acosLoNeg_ok fa (by simp only [Kind.dom]; push_cast; exact h0)
      (by simp only [Kind.dom]; push_cast; linarith only [hlt]) ?_
    intro p _ hp2
    rw [show Kind.acosLoNeg.d = dLo from rfl, ev_lo]
    have ha := as_approx h0 hlt.le
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin]
    simp only [Kind.kcd, cOne, cPI2h, cPI2l, qOne32, Kind.A, eA]
    have hc := pi2_err
    push_cast at ha hc ⊢
    rw [abs_le] at ha hc ⊢
    constructor <;> linarith only [ha.1, ha.2, hc.1, hc.2, hp2]

end Mathri.Atan.P1
