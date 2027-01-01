/-
**The specification of `Mathri.Atan.amWF` and `amWCR`**, the binary64 `atan` in a directed mode: within an
ulp on every finite input (`amWF_spec`), and rounded in the mode or NaN from `2^-1020` on (`amWCR_spec`).
-/
module

public import Mathri.Atan.F64.AnyMode.Wide
public import Mathri.Atan.F64.AnyMode.Spec
public import Mathri.Atan.F64.AnyMode.NoFma.Spec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.ScaledStep
import Mathri.F64.NudgeOut
import Mathri.Real.Atan
import Mathri.F64.Class
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The middle range on the words. -/
private theorem amMid_iff (x : Binary64) :
    amMid x = true ↔ ¬ alt64Cond wAmLo x ∧
      (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x4350000000000000 := by
  unfold amMid alt64Cond wAmLo
  rw [decide_eq_true_eq]
  change _ ↔ ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < _ ∧ _
  have hw : (bits64 x &&& 0x7fffffffffffffff#64).toNat < 2 ^ 63 := by
    rw [show (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
      word64_abs_toNat x]
    exact Nat.mod_lt _ (by norm_num)
  generalize bits64 x &&& 0x7fffffffffffffff#64 = w at *
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem amLow_iff (x : Binary64) : amLow x = true ↔ alt64Cond wAmLo x := by
  unfold amLow alt64Cond wAmLo
  exact decide_eq_true_iff

private theorem amMid_hi {x : Binary64} (h : amMid x = true) : alt64Cond wAmHi x := by
  have := ((amMid_iff x).1 h).2
  unfold alt64Cond wAmHi
  exact this.trans (by decide)

/-- Outside the middle range and not below it: from `2^54` on. -/
private theorem am_huge {x : Binary64} (hx : Fin64 x) (h : ¬ amMid x = true) (hl : ¬ amLow x = true) :
    2 ^ 54 ≤ |val x| := by
  rw [amLow_iff] at hl
  rw [amMid_iff, not_and] at h
  have h2 := not_lt.1 (h hl)
  rw [show (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
    word64_abs_toNat x] at h2
  have w := word_cmp hx (c := 0x4350000000000000) (by norm_num)
  rw [← sp64_wa_huge]
  rcases h2.lt_or_eq with h' | h'
  · exact (w.2.2 h').le
  · exact (w.2.1 h'.symm).ge

/-- From `2^54` up, `arctan` is strictly above `RN(π/2)`, by less than `2^-53`. -/
private theorem am_pos_big {t : ℝ} (h : 2 ^ 54 ≤ t) :
    0 < arctan t - val (d64 wPI2h) ∧ arctan t - val (d64 wPI2h) ≤ 65 / 100 / 2 ^ 53 := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) h
  have e := arctan_inv_of_pos ht
  have hi : 0 < t⁻¹ := inv_pos.2 ht
  have h1 := arctan_lt_self hi
  have h2 : t⁻¹ ≤ 1 / 2 ^ 54 := by rw [one_div]; exact inv_anti₀ (by norm_num) h
  have h3 : 0 < arctan t⁻¹ := arctan_pos.2 hi
  have p := (abs_le.1 sp64_pi2.1)
  rw [sp64_PI2l.2] at p
  constructor <;> linarith only [e, h1, h2, h3, p.1, p.2]

/-- The same for both signs: `v = ±RN(π/2)` and `arctan x` beyond it. -/
private theorem am_big {x : Binary64} (hx : Fin64 x) (h : 2 ^ 54 ≤ |val x|) :
    Fin64 (a64Sgn (d64 wPI2h) x) ∧ |val (a64Sgn (d64 wPI2h) x)| = 884279719003555 / 2 ^ 49 ∧
      0 < (arctan (val x) - val (a64Sgn (d64 wPI2h) x)) * val (a64Sgn (d64 wPI2h) x) ∧
      |arctan (val x) - val (a64Sgn (d64 wPI2h) x)| ≤ 65 / 100 / 2 ^ 53 := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h2 := abs_val_lt_of_word (x := x) (by omega)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) < 2 ^ 54 := by norm_num
    exact absurd (h2.trans h3) (not_lt.2 h)
  obtain ⟨f, v⟩ := sp64_PI2h
  obtain ⟨b1, b2⟩ := am_pos_big h
  have vx := sp64_val_sign hx hn
  rw [← (sp64_abs hx hn).2.2.2] at vx
  rw [v] at b1 b2
  rw [sp64_sgn]
  split_ifs at vx ⊢ with hs
  · rw [one_mul] at vx
    rw [vx, v]
    exact ⟨f, abs_of_pos (by norm_num), mul_pos b1 (by norm_num), by rw [abs_of_pos b1]; exact b2⟩
  · rw [neg_one_mul] at vx
    have A : arctan (val x) = -arctan |val x| := by rw [← arctan_neg, ← vx]
    rw [A, val_neg f, v]
    refine ⟨neg_fin f, by rw [abs_neg]; exact abs_of_pos (by norm_num), ?_, ?_⟩
    · rw [show ∀ a b : ℝ, (-a - -b) * -b = (a - b) * b by intro a b; ring]
      exact mul_pos b1 (by norm_num)
    · rw [show ∀ a b : ℝ, -a - -b = -(a - b) by intro a b; ring, abs_neg, abs_of_pos b1]; exact b2

private theorem am_arctan_low {z : ℝ} (h : 1 / 2 ^ 27 ≤ |z|) : 1 / 2 ^ 28 ≤ |arctan z| := by
  have e : |arctan z| = arctan |z| := by
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (arctan_nonneg.2 h0)]
    · rw [abs_of_nonpos h0, arctan_neg, abs_of_nonpos]
      rw [← arctan_zero]; exact arctan_strictMono.monotone h0
  rw [e]
  refine le_trans ?_ (arctan_strictMono.monotone h)
  refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by positivity))
  norm_num

/-- **`atan` in a directed mode**, within an ulp, on every finite input. -/
theorem amWF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) :
    Fin64 (amWF m x) ∧ |val (amWF m x) - arctan (val x)| ≤ ulp (arctan (val x)) ∧
      (val x = 0 → amWF m x = x) := by
  unfold amWF amEnd
  by_cases h : amMid x = true
  · rw [ite_eq_left h]
    obtain ⟨l, l2⟩ := (amMid_iff x).1 h
    have hlo := (am_lo_cond hx).2 l
    obtain ⟨f1, f2, er, el⟩ := amHL_spec m hx hlo (am_hi_cond (amMid_hi h)).2
    have A0 := am_arctan_low hlo
    have A1 : |arctan (val x)| ≤ 2 := by
      have h1 := arctan_lt_pi_div_two (val x)
      have h2 := neg_pi_div_two_lt_arctan (val x)
      rw [abs_le]; constructor <;> linarith only [h1, h2, pi_lt_d2]
    have sz := abs_add_three (val (amHL m x).1 + val (amHL m x).2 - arctan (val x)) (arctan (val x))
      (-val (amHL m x).2)
    rw [abs_neg, show val (amHL m x).1 + val (amHL m x).2 - arctan (val x) + arctan (val x) +
      -val (amHL m x).2 = val (amHL m x).1 by ring] at sz
    have sz2 := abs_sub_abs_le_abs_sub (arctan (val x)) (arctan (val x) - val (amHL m x).1)
    rw [sub_sub_cancel] at sz2
    have sz3 := abs_add_le (-(val (amHL m x).1 + val (amHL m x).2 - arctan (val x))) (val (amHL m x).2)
    rw [abs_neg, show -(val (amHL m x).1 + val (amHL m x).2 - arctan (val x)) + val (amHL m x).2 =
      arctan (val x) - val (amHL m x).1 by ring] at sz3
    have r := nudgeDD_faithful hm f1 f2 (v := arctan (val x))
      (le_trans (by norm_num : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 29) (by linarith only [A0, sz2, sz3, er, el]))
      (le_trans (by linarith only [A1, sz, er, el] : _ ≤ (3 : ℝ)) (by norm_num))
      (el.trans (by linarith only [A0])) (er.trans (by linarith only [A0]))
    refine ⟨r.1, r.2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo
  rw [ite_eq_right h]
  by_cases l : amLow x = true
  · rw [ite_eq_left l]
    have l' := (amLow_iff x).1 l
    have e : amF m x = x := by unfold alt64Cond at l'; exact ite_eq_left l'
    have hc : alt64Cond wAmHi x := by
      unfold alt64Cond at l' ⊢; exact l'.trans (by decide)
    have s := amF_spec hm hc
    rwa [e] at s
  · rw [ite_eq_right l]
    have hb := am_huge hx h l
    obtain ⟨f, a, -, d⟩ := am_big hx hb
    refine ⟨f, ?_, fun h0 => ?_⟩
    · refine le_trans ?_ (ulp_ge _)
      have t := abs_sub_abs_le_abs_sub (val (a64Sgn (d64 wPI2h) x)) (arctan (val x))
      rw [abs_sub_comm] at d
      rw [a] at t
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
      linarith only [t, d]
    · rw [h0, abs_zero] at hb; norm_num at hb

/-- Below `2^-27` the arctangent is strictly inside `x`, by less than `|x|/2^54`. -/
private theorem am_low_side {z : ℝ} (hz : |z| < 1 / 2 ^ 27) (h0 : z ≠ 0) :
    0 < (arctan z - z) * -z ∧ |arctan z - z| ≤ |z| / 2 ^ 54 := by
  have key : ∀ t : ℝ, 0 < t → t < 1 / 2 ^ 27 → 0 < t - arctan t ∧ t - arctan t ≤ t / 2 ^ 54 := by
    intro t t0 t1
    have l := arctan_lt_self t0
    refine ⟨by linarith only [l], ?_⟩
    have h := Mathri.Real.div_one_add_sq_le_arctan t0.le
    have t2 : t ^ 2 ≤ 1 / 2 ^ 54 := by
      have := mul_le_mul t1.le t1.le t0.le (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 27)
      rw [sq]; exact this.trans (by norm_num)
    have e : t - t / (1 + t ^ 2) = t * (t ^ 2 / (1 + t ^ 2)) := by
      have : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have d : t ^ 2 / (1 + t ^ 2) ≤ t ^ 2 := div_le_self (sq_nonneg t) (by linarith only [sq_nonneg t])
    have := mul_le_mul_of_nonneg_left (d.trans t2) t0.le
    linarith only [h, e, this]
  rcases lt_or_gt_of_ne h0 with h | h
  · obtain ⟨k1, k2⟩ := key (-z) (neg_pos.2 h) (by rwa [abs_of_neg h] at hz)
    rw [arctan_neg, show -z - -arctan z = arctan z - z by ring] at k1 k2
    exact ⟨mul_pos k1 (neg_pos.2 h), by rw [abs_of_pos k1, abs_of_neg h]; exact k2⟩
  · obtain ⟨k1, k2⟩ := key z h (by rwa [abs_of_pos h] at hz)
    exact ⟨mul_pos_of_neg_of_neg (by linarith only [k1]) (neg_lt_zero.2 h), by
      rw [abs_sub_comm, abs_of_pos k1, abs_of_pos h]; exact k2⟩

/-- **`atan` rounded in a directed mode**, or NaN, from `2^-1020` on. -/
theorem amWCR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hl : ¬ alt64Cond wAnfLo x) :
    amWCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (arctan (val x)) (amWCR m x) := by
  unfold amWCR
  by_cases h : amMid x = true
  · rw [ite_eq_left h]
    exact amCR_spec m ((amMid_iff x).1 h).1 (amMid_hi h)
  rw [ite_eq_right h]
  right
  unfold amStep amEnd
  by_cases l : amLow x = true
  · rw [ite_eq_left l, ite_eq_left l]
    have small := (am_lo_cond hx).1 ((amLow_iff x).1 l)
    have lo : 2 ^ (-1020 : ℤ) ≤ |val x| := by
      unfold alt64Cond at hl
      rw [word64_abs_toNat, show wAnfLo.toNat = 3 * 2 ^ 52 from rfl] at hl
      have w := word_cmp hx (c := 3 * 2 ^ 52) (by norm_num)
      have ew : wordAbs (3 * 2 ^ 52) = 2 ^ (-1020 : ℤ) := by unfold wordAbs; norm_num
      rcases (not_lt.1 hl).lt_or_eq with h' | h'
      · rw [← ew]; exact (w.2.2 h').le
      · rw [← ew]; exact (w.2.1 h'.symm).ge
    obtain ⟨fc, vc⟩ : Fin64 (d64 wAmDn) ∧ val (d64 wAmDn) = -(1 / 2 ^ 60) := by
      have := of_decodes (w := wAmDn) (q := -(1 / 2 ^ 60)) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
    obtain ⟨s, d⟩ := am_low_side small (abs_pos.1 ((two_zpow_pos (-1020)).trans_le lo))
    refine fmaStep_isRound hm hx fc lo ?_ (by rw [vc]; norm_num) ?_ d
    · exact small.le.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num)))
    · rw [vc]; linarith only [s]
  · rw [ite_eq_right l, ite_eq_right l]
    obtain ⟨f, a, s, d⟩ := am_big hx (am_huge hx h l)
    obtain ⟨fc, vc⟩ : Fin64 (d64 wAmUp) ∧ val (d64 wAmUp) = 1 / 2 ^ 60 := by
      have := of_decodes (w := wAmUp) (q := 1 / 2 ^ 60) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
    refine fmaStep_isRound hm f fc ?_ ?_ (by rw [vc]; norm_num) ?_ ?_
    · rw [a]; exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans (by norm_num)
    · rw [a]; exact le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (1 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    · rw [vc]; linarith only [s]
    · rw [a]; exact d.trans (by norm_num)

/-- A program of `atan` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest on every finite input as a
program `g` with the values of `amWF`, or any other as good (`Mathri.AltMode64`). -/
theorem atan_altFin_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AtanSpec64 f.run p) {m : Mode}
    (hm : m.InC) (hg : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ x, Fin64 x →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - arctan (val x)| ≤ ulp (arctan (val x)) ∧
        (val x = 0 → g.runM m x = x)) : AtanSpec64 (f.runAlt64 g wAnfInf m) p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have key : ∀ x, f.runAlt64 g wAnfInf m x = f.run x ∨
      (Fin64 x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 g wAnfInf m x = g.runM m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨anf_inf_cond.1 h.2, hm.resolve_left h.1, rfl⟩
    · exact .inl rfl
  have out : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g wAnfInf m x = f.run x :=
    fun x hn => (key x).resolve_right fun h => hn h.1
  refine ⟨fun x hx => ?_, ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨g1, g2, -⟩ := hg hd x hx
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rw [out x (nan_not_fin hx)]
    exact h2 x hx
  · rw [out _ (by unfold Fin64; decide +kernel)]; exact h3
  · rw [out _ (by unfold Fin64; decide +kernel)]; exact h4
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h5 x hx h0
    · exact (hg hd x hx).2.2 h0

/-- `atan_altFin_spec` for `amWFn`. -/
theorem atan_altW_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AtanSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) : AtanSpec64 (f.runAlt64 (amWFn name) wAnfInf m) p :=
  atan_altFin_spec hp hf hm fun hd x hx => by rw [amWFn_runM]; exact amWF_spec hd hx

end Mathri.Atan
