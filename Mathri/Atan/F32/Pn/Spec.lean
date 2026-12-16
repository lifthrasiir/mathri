/-
The kernels of a tier (`Mathri.Atan.Pn.Tier`) are within `2^N` ulp of their functions
(`asinK_spec`, `acosK_spec`, `atanK_spec`), as `Mathri.Atan.P1.asinK_spec`, `acosK_spec` and
`atanK_spec`: branch by branch from the checked pieces (`lo_core`, `hi_core`) and the identities
that turn each function into the branch's ideal sum. A kernel `K` enters through what it computes on
each branch (`hlo`, `hhi`, …: `Tier.loSum`, `Tier.hiSum`), its polynomials through their errors
(`AsApprox`, `AtApprox`).
-/
module

public import Mathri.Atan.F32.Pn.Err
public import Mathri.Atan.F32.P1.Spec
public import Mathri.Atan.F32.P1.AtanSpec
import Mathri.Atan.F64.P0.SqCore

@[expose] public section

namespace Mathri.Atan.Pn

set_option exponentiation.threshold 2000

open Mathri.Atan Mathri.Atan.P1 Mathri.Atan.F32.P1.Data FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Fin32 val ulp wordOf ax_toNat wordAbs32 word_cmp32 word_lt_le32)
open Mathri.Sinh (hb)

/-- The polynomial of `asin` within `eA` of `arcsin` and its tail within `pM`. -/
def AsApprox (T : Tier) : Prop :=
  (∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → |Real.arcsin z - z * hb (1 :: T.qA) (z ^ 2)| ≤ (T.eA : ℝ) * z) ∧
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 4 → |hb T.qA v| ≤ (T.pM : ℝ)

/-- The polynomial of `atan` within `eT` of `arctan`. -/
def AtApprox (T : Tier) : Prop :=
  ∀ q : ℝ, 0 ≤ q → q ≤ 1 → |Real.arctan q - q * hb (1 :: T.qT) (q ^ 2)| ≤ (T.eT : ℝ) * q

variable {T : Tier}

/-- The error of `arcsin √w` against `u·T(w)` on a piece of a branch above `1/2`. -/
theorem hiT (hA : AsApprox T) {k : Kind} {p : Piece} (hk : k.hi = true) (hp : k.pOK p = true)
    {a : Binary32} (fa : Fin32 a) (h0 : (1 / 2 : ℝ) ≤ val a) (h1 : val a ≤ 1)
    (hp1 : (p.lo : ℝ) ≤ val a) :
    |Real.arcsin √((1 - val a) / 2) - val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)) *
        hb (1 :: T.qA) ((1 - val a) / 2)| ≤
      (T.eA : ℝ) * p.uhi + (rb p.uhi : ℝ) * (1 + ((1 - p.lo) / 2 : ℚ) * (T.pM : ℝ)) := by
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
  exact hi_errT hA.1 hA.2 hw0 hW hW4 hU hr

/-! ## asinf -/

theorem asinK_spec (hA : AsApprox T) {K : BitVec 32 → Binary32}
    (hlo : ∀ ax, loOf ax = true → K ax = T.loSum .asinLo (aOf ax))
    (hhi : ∀ ax, loOf ax = false → K ax = T.hiSum .asinHi (aOf ax))
    {psLo psHi : List Piece} (cLo : T.allOK .asinLo psLo = true)
    (cHi : T.allOK .asinHi psHi = true)
    {x : Binary32} (hx : Fin32 x) (h1 : |val x| ≤ 1) (h12 : 1 / 2 ^ 12 ≤ |val x|) :
    Fin32 (K (axOf x)) ∧
      |val (K (axOf x)) - Real.arcsin (|val x|)| ≤ 2 ^ (T.N : ℤ) * ulp (Real.arcsin (|val x|)) := by
  obtain ⟨fa, va⟩ := aOf_ax hx
  cases hl : loOf (axOf x)
  · have h05 := lo_false hx hl
    rw [← va] at h1 h05 ⊢
    rw [hhi _ hl]
    refine Tier.hi_core rfl rfl rfl cHi fa h05
      (by simp only [Kind.dom]; push_cast; linarith only [h1]) h1 ?_
    intro p hp hp1 _ _ _
    rw [show T.d .asinHi = T.dHi from rfl, T.ev_hi]
    have hT := hiT hA rfl hp fa h05 h1 hp1
    rw [sq_halve h05 h1]
    simp only [Kind.kcd, cMTwo, cCK, cDK, qMTwo32, Tier.err]
    have hc := ck_err
    push_cast at hT hc ⊢
    rw [abs_le] at hT hc ⊢
    constructor <;> linarith only [hT.1, hT.2, hc.1, hc.2]
  · have hlt := lo_true hx hl
    rw [← va] at h12 hlt ⊢
    rw [hlo _ hl]
    refine Tier.lo_core rfl rfl cLo fa
      (by simp only [Kind.dom]; push_cast; linarith only [h12])
      (by simp only [Kind.dom]; push_cast; linarith only [hlt]) ?_
    intro p _ hp2
    rw [show T.d .asinLo = T.dLo from rfl, T.ev_lo]
    have h0 : (0 : ℝ) ≤ val (aOf (axOf x)) := by linarith only [h12]
    have ha := hA.1 _ h0 hlt.le
    have he : (0 : ℝ) ≤ T.eA := by
      have := (abs_nonneg _).trans (hA.1 (1 / 2) (by norm_num) le_rfl)
      nlinarith only [this]
    simp only [Kind.kcd, cOne, cZero, qOne32, qZero32, Tier.err]
    push_cast
    rw [zero_add, zero_add, one_mul]
    refine ha.trans ?_
    exact mul_le_mul_of_nonneg_left hp2 he

/-! ## acosf -/

theorem acosK_spec (hA : AsApprox T) {K : BitVec 32 → BitVec 32 → Binary32}
    (hone : ∀ ux, negOf ux = false → K 0x3f800000#32 ux = d32 wZero32)
    (hlp : ∀ ax ux, loOf ax = true → negOf ux = false → K ax ux = T.loSum .acosLoPos (aOf ax))
    (hln : ∀ ax ux, loOf ax = true → negOf ux = true → K ax ux = T.loSum .acosLoNeg (aOf ax))
    (hhp : ∀ ax ux, loOf ax = false → negOf ux = false → K ax ux = T.hiSum .acosHiPos (aOf ax))
    (hhn : ∀ ax ux, loOf ax = false → negOf ux = true → K ax ux = T.hiSum .acosHiNeg (aOf ax))
    {ps1 ps2 ps3 ps4 : List Piece} (c1 : T.allOK .acosLoPos ps1 = true)
    (c2 : T.allOK .acosLoNeg ps2 = true) (c3 : T.allOK .acosHiPos ps3 = true)
    (c4 : T.allOK .acosHiNeg ps4 = true)
    {x : Binary32} (hx : Fin32 x) (h1 : |val x| ≤ 1) :
    Fin32 (K (axOf x) (wordOf x)) ∧
      |val (K (axOf x) (wordOf x)) - Real.arccos (val x)| ≤
        2 ^ (T.N : ℤ) * ulp (Real.arccos (val x)) := by
  obtain ⟨fa, va⟩ := aOf_ax hx
  have hdom := (Mathri.Atan.dom_ax (x := x)).2 ⟨hx, h1⟩
  have he : (0 : ℝ) ≤ T.eA := by
    have := (abs_nonneg _).trans (hA.1 (1 / 2) (by norm_num) le_rfl)
    nlinarith only [this]
  cases hl : loOf (axOf x) <;> cases hng : negOf (wordOf x)
  · -- above `1/2`, `x > 0`
    have h05 := lo_false hx hl
    have hxv := neg_false hx hng
    by_cases hone' : (axOf x).toNat = 0x3f800000
    · have hv1 : |val x| = 1 := by
        rw [ax_toNat] at hone'
        rw [(word_cmp32 hx (by norm_num)).2.1 hone', wa_one]
      have eax : axOf x = 0x3f800000#32 := BitVec.eq_of_toNat_eq (by rw [hone']; rfl)
      rw [eax, hone _ hng, hxv, hv1, Real.arccos_one]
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
    rw [hhp _ _ hl hng]
    refine Tier.hi_core rfl rfl rfl c3 fa h05
      (by simp only [Kind.dom]; push_cast; linarith only [hH]) h1 ?_
    intro p hp hp1 _ _ _
    rw [show T.d .acosHiPos = T.dHi from rfl, T.ev_hi]
    have hT := hiT hA rfl hp fa h05 h1 hp1
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h05 h1]
    simp only [Kind.kcd, cTwo, cZero, qTwo32, qZero32, Tier.err]
    push_cast at hT ⊢
    rw [abs_le] at hT ⊢
    constructor <;> linarith only [hT.1, hT.2]
  · -- above `1/2`, `x < 0`
    have h05 := lo_false hx hl
    have hxv := neg_true hx hng
    rw [hxv, ← va]; rw [← va] at h1 h05
    rw [hhn _ _ hl hng]
    refine Tier.hi_core rfl rfl rfl c4 fa h05
      (by simp only [Kind.dom]; push_cast; linarith only [h1]) h1 ?_
    intro p hp hp1 _ _ _
    rw [show T.d .acosHiNeg = T.dHi from rfl, T.ev_hi]
    have hT := hiT hA rfl hp fa h05 h1 hp1
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h05 h1]
    simp only [Kind.kcd, cMTwo, cPIh, cPIl, qMTwo32, Tier.err]
    have hc := pi_err
    push_cast at hT hc ⊢
    rw [abs_le] at hT hc ⊢
    constructor <;> linarith only [hT.1, hT.2, hc.1, hc.2]
  · -- below `1/2`, `x ≥ 0`
    have hlt := lo_true hx hl
    have hxv := neg_false hx hng
    rw [hxv, ← va]; rw [← va] at hlt
    have h0 : (0 : ℝ) ≤ val (aOf (axOf x)) := by rw [va]; exact abs_nonneg _
    rw [hlp _ _ hl hng]
    refine Tier.lo_core rfl rfl c1 fa (by simp only [Kind.dom]; push_cast; exact h0)
      (by simp only [Kind.dom]; push_cast; linarith only [hlt]) ?_
    intro p _ hp2
    rw [show T.d .acosLoPos = T.dLo from rfl, T.ev_lo]
    have ha := hA.1 _ h0 hlt.le
    have hm := mul_le_mul_of_nonneg_left hp2 he
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    simp only [Kind.kcd, cMOne, cPI2h, cPI2l, qMOne32, Tier.err]
    have hc := pi2_err
    push_cast at ha hc hm ⊢
    rw [abs_le] at ha hc ⊢
    constructor <;> linarith only [ha.1, ha.2, hc.1, hc.2, hm]
  · -- below `1/2`, `x < 0`
    have hlt := lo_true hx hl
    have hxv := neg_true hx hng
    rw [hxv, ← va]; rw [← va] at hlt
    have h0 : (0 : ℝ) ≤ val (aOf (axOf x)) := by rw [va]; exact abs_nonneg _
    rw [hln _ _ hl hng]
    refine Tier.lo_core rfl rfl c2 fa (by simp only [Kind.dom]; push_cast; exact h0)
      (by simp only [Kind.dom]; push_cast; linarith only [hlt]) ?_
    intro p _ hp2
    rw [show T.d .acosLoNeg = T.dLo from rfl, T.ev_lo]
    have ha := hA.1 _ h0 hlt.le
    have hm := mul_le_mul_of_nonneg_left hp2 he
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin]
    simp only [Kind.kcd, cOne, cPI2h, cPI2l, qOne32, Tier.err]
    have hc := pi2_err
    push_cast at ha hc hm ⊢
    rw [abs_le] at ha hc ⊢
    constructor <;> linarith only [ha.1, ha.2, hc.1, hc.2, hm]

/-! ## atanf -/

/-- `arctan a` against the ideal sum on `q = RN(1/a)`, on a piece of `atanHi` holding `q`. -/
theorem atanHi_err (hT : AtApprox T) {a : Binary32} (fa : Fin32 a) (h1 : 1 < val a) {p : Piece}
    (hp1 : (p.lo : ℝ) ≤ val (d32 wOne32 / a)) (hp2 : val (d32 wOne32 / a) ≤ p.hi) :
    |Real.arctan (val a) - ((qPI2h : ℝ) + qPI2l +
        (qMOne32 : ℝ) * (val (d32 wOne32 / a) * hb (1 :: T.qT) (val (d32 wOne32 / a) ^ 2)))| ≤
      (T.err .atanHi p : ℝ) := by
  obtain ⟨-, vq, hq0, hq1⟩ := q_ok fa h1
  set q := val (d32 wOne32 / a)
  set y := (val a)⁻¹
  have ha0 : 0 < val a := by linarith only [h1]
  have hy0 : 0 < y := inv_pos.2 ha0
  have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ h1.le
  have hA := hT q hq0 hq1
  have he : (0 : ℝ) ≤ T.eT := by
    have := (abs_nonneg _).trans (hT 1 (by norm_num) le_rfl)
    nlinarith only [this]
  have hyq : |y - q| ≤ (eQ p : ℝ) := by
    have hM : |y| ≤ ((min 1 ((p.hi + 1 / 2 ^ 150) * (1 + 1 / 2 ^ 23)) : ℚ) : ℝ) := by
      rw [abs_of_pos hy0]; push_cast
      refine le_min hy1 ((inv_le hy0.le).trans ?_)
      rw [← vq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hp2]) (by norm_num)
    have := rb_sound hM
    rw [← vq, abs_sub_comm] at this
    exact this
  set m := ((max (p.lo - eQ p) 0 : ℚ) : ℝ) with hm
  have hm0 : 0 ≤ m := by rw [hm]; exact_mod_cast le_max_right _ _
  have hmq : m ≤ q := by
    rw [hm]; push_cast
    have : (0 : ℝ) ≤ eQ p := (abs_nonneg _).trans hyq
    exact max_le (by linarith only [hp1, this]) hq0
  have hmy : m ≤ y := by
    rw [hm]; push_cast
    exact max_le (by linarith only [hp1, (abs_le.1 hyq).1]) hy0.le
  have hL := atan_lip hm0 hmy hmq
  have hL' : |Real.arctan y - Real.arctan q| ≤ (eQ p : ℝ) / (1 + m * m) := by
    refine hL.trans ?_
    rw [← sq]; exact div_le_div_of_nonneg_right hyq (by positivity)
  have hc := pi2_err
  have e : Real.arctan (val a) = Real.pi / 2 - Real.arctan y := by
    rw [Real.arctan_inv_of_pos ha0]; ring
  rw [e]
  have hqh : (q : ℝ) ≤ p.hi := hp2
  have hmul := mul_le_mul_of_nonneg_left hqh he
  simp only [Tier.err, qMOne32]
  have hm' : max ((p.lo : ℝ) - (eQ p : ℝ)) 0 = m := by rw [hm]; push_cast; rfl
  push_cast at hA hc ⊢
  rw [hm']
  rw [abs_le] at hA hc hL' ⊢
  constructor <;> linarith only [hA.1, hA.2, hc.1, hc.2, hL'.1, hL'.2, hmul]

theorem atanK_spec (hT : AtApprox T) {K : BitVec 32 → Binary32}
    (hlo : ∀ ax, hiOf ax = false → K ax = T.loSum .atanLo (aOf ax))
    (hhi : ∀ ax, hiOf ax = true → K ax = T.loSum .atanHi (d32 wOne32 / aOf ax))
    {psLo psHi : List Piece} (cLo : T.allOK .atanLo psLo = true)
    (cHi : T.allOK .atanHi psHi = true)
    {x : Binary32} (hx : Fin32 x) (h12 : 1 / 2 ^ 12 ≤ |val x|) :
    Fin32 (K (axOf x)) ∧
      |val (K (axOf x)) - Real.arctan (|val x|)| ≤ 2 ^ (T.N : ℤ) * ulp (Real.arctan (|val x|)) := by
  obtain ⟨fa, va⟩ := aOf_ax hx
  cases hh : hiOf (axOf x)
  · have h1 := hi_false hx hh
    rw [← va] at h1 h12 ⊢
    rw [hlo _ hh]
    refine Tier.lo_core rfl rfl cLo fa
      (by simp only [Kind.dom]; push_cast; linarith only [h12])
      (by simp only [Kind.dom]; push_cast; linarith only [h1]) ?_
    intro p _ hp2
    rw [show T.d .atanLo = T.dAt from rfl, T.ev_at]
    have h0 : (0 : ℝ) ≤ val (aOf (axOf x)) := by linarith only [h12]
    have ha := hT _ h0 h1
    have he : (0 : ℝ) ≤ T.eT := by
      have := (abs_nonneg _).trans (hT 1 (by norm_num) le_rfl)
      nlinarith only [this]
    simp only [Kind.kcd, cOne, cZero, qOne32, qZero32, Tier.err]
    push_cast
    rw [zero_add, zero_add, one_mul]
    refine ha.trans ?_
    exact mul_le_mul_of_nonneg_left hp2 he
  · have h1 := hi_true hx hh
    rw [← va] at h1 ⊢
    obtain ⟨fq, -, hq0, hq1⟩ := q_ok fa h1
    rw [hhi _ hh]
    refine Tier.lo_core rfl rfl cHi fq (by simp only [Kind.dom]; push_cast; exact hq0)
      (by simp only [Kind.dom]; push_cast; exact hq1) ?_
    intro p hp1 hp2
    rw [show T.d .atanHi = T.dAt from rfl, T.ev_at]
    exact atanHi_err hT fa h1 hp1 hp2

end Mathri.Atan.Pn
