/-
**`acospi` in the directed modes by `Mathri.Atanpi.F64.AnyMode.QuickFn` is faithful** for `|x| < 1`
(`acqF_spec`): the arms of the reduction (`Mathri.Atanpi.F64.AnyMode.QuickRed`) around the faithful kernel
(`qkKer_faithful`), and `1/2` below `2^-55`. `acqAlt` puts the program behind a `pN` with FMA.
-/
module

public import Mathri.Atanpi.F64.AnyMode.QuickFn
public import Mathri.Atanpi.Promise
public import Mathri.Promise.Alt64
public import Mathri.Atan.F64.AnyMode.ArcSpec
public import Mathri.Atanpi.F64.AnyMode.Cell
import Mathri.Atanpi.F64.AnyMode.QuickKer
import Mathri.Atanpi.F64.AnyMode.QuickRed
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.MulReal
import Mathri.Atanpi.F64.P0.AcosSpec
import Mathri.Atan.F64.PnShell
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F64.P0.SqRed
import Mathri.F64.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem mul_S {z c : ℝ} (hz : 0 < z) : c * z * arcS z = c * (Real.arcsin z / Real.pi) := by
  unfold arcS; field_simp

/-- The core, on `2^-55 ≤ |x| < 1`. -/
private theorem acq_core {m : Mode} (hm : IvDir m) {a x : Binary64} (fa : Fin64 a) (hx : Fin64 x)
    (hxa : val a = |val x|) (a0 : 1 / 2 ^ 55 ≤ val a) (a1 : val a < 1) :
    Fin64 (acqArc m (qkKer m) a x) ∧
      |val (acqArc m (qkKer m) a x) - acospiR (val x)| ≤ F64.ulp (acospiR (val x)) := by
  have hap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := sq_half
  obtain ⟨fo, vo⟩ := wOne64_spec
  have hh : val (d64 wHalf64) = 1 / 2 := vh
  replace fh : Fin64 (d64 wHalf64) := fh
  unfold acqArc
  dsimp only
  by_cases hlo : val a < 1 / 2
  · rw [(arc_lo_iff fa).2 hlo]
    simp only [↓reduceIte]
    obtain ⟨hw, wp⟩ := qkW_lo m fa a0 hlo
    have em : |val (-x)| = val a := by rw [val_neg hx, abs_neg, hxa]
    have t := arc_third hlo.le
    have t0 := arc_nonneg hap.le
    have hodd : val (-x) * arcS (val a) = -(Real.arcsin (val x) / Real.pi) := by
      rw [val_neg hx]
      rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hxa
        rw [← hxa, show -val a = -1 * val a by ring, mul_S hap]; ring
      · rw [h] at hxa
        rw [show val x = -val a by linarith only [hxa], neg_neg, Real.arcsin_neg]
        have := mul_S (c := 1) hap
        rw [one_mul, one_mul] at this
        rw [this]; ring
    have e : val (d64 wHalf64) + val (-x) * arcS (val a) = acospiR (val x) := by
      rw [hodd, hh]; unfold acospiR
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp; ring
    have hb : |Real.arcsin (val x) / Real.pi| ≤ 1 / 6 := by
      rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hxa; rw [← hxa, abs_of_nonneg t0]; exact t
      · rw [h] at hxa
        rw [show val x = -val a by linarith only [hxa], Real.arcsin_neg, neg_div, abs_neg,
          abs_of_nonneg t0]; exact t
    have hb' := abs_le.1 hb
    have lo : 1 / 3 ≤ val (d64 wHalf64) + val (-x) * arcS (val a) := by rw [hodd, hh]; linarith only [hb'.2]
    have key := qkKer_faithful hm hw wp (neg_fin hx) fz fh (M := val (-x)) (by rw [em]; exact a1.le)
      (by rw [vz, add_zero, sub_self, abs_zero]; positivity)
      (by rw [vz, abs_zero]; positivity) (by linarith only [lo])
      (.inr ⟨by rw [hh], by rw [hh]; norm_num, by linarith only [lo, hh], by
        rw [em]; linarith only [lo, hlo]⟩)
    rw [e] at key
    exact key
  have h12 := not_lt.1 hlo
  have hf' : rkLo a = false := Bool.eq_false_iff.2 fun h => hlo ((arc_lo_iff fa).1 h)
  rw [hf']
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hw, wp⟩ := qkW_hi m fa h12 a1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := qk_sqrt m fa h12 a1
  obtain ⟨z0, z1, zz, z2⟩ := arc_hi_z h12 a1
  rw [z2] at g3 g4 g5 g6
  have t := arc_third z1
  have t0 := arc_nonneg z0.le
  have hl := arc_le_arc z0.le (by linarith only [z1])
  have hneg : decide (x < d64 wZero64) = true ↔ val x < 0 := by
    rw [decide_eq_true_iff, lt_iff hx fz, vz]
  have ab : |2 * √((1 - val a) / 2)| = 2 * √((1 - val a) / 2) := abs_of_pos (by linarith only [z0])
  by_cases hs : val x < 0
  · rw [hneg.2 hs]
    simp only [↓reduceIte]
    have hxv : val x = -val a := by rw [abs_of_neg hs] at hxa; linarith only [hxa]
    have ef : acospiR (val x) = 1 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold acospiR
      rw [hxv, Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h12 a1.le]
      field_simp; ring
    have e : val (d64 wOne64) + -2 * √((1 - val a) / 2) * arcS √((1 - val a) / 2) = acospiR (val x) := by
      rw [mul_S z0, vo, ef]; ring
    have ab' : |-2 * √((1 - val a) / 2)| = 2 * √((1 - val a) / 2) := by
      rw [show -2 * √((1 - val a) / 2) = -(2 * √((1 - val a) / 2)) by ring, abs_neg, ab]
    have lo : 2 / 3 ≤ acospiR (val x) := by rw [ef]; linarith only [t]
    have key := qkKer_faithful hm hw wp (neg_fin g1) (neg_fin g2) fo (M := -2 * √((1 - val a) / 2))
      (by rw [ab']; exact g6)
      (by
        rw [ab', val_neg g1, val_neg g2, show -val (qkM m a) + -val (qkMl m a) - -2 * √((1 - val a) / 2) =
          -(val (qkM m a) + val (qkMl m a) - 2 * √((1 - val a) / 2)) by ring, abs_neg]
        linarith only [g3, z0])
      (by rw [ab', val_neg g2, abs_neg]; exact g4) (by rw [e]; linarith only [lo])
      (.inr ⟨by rw [vo]; norm_num, by rw [vo], by rw [e, vo]; linarith only [lo], by
        rw [ab', e]; linarith only [lo, g6]⟩)
    rw [e] at key
    exact key
  · rw [Bool.eq_false_iff.2 fun h => hs (hneg.1 h)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hxv : val x = val a := by rw [abs_of_nonneg (not_lt.1 hs)] at hxa; exact hxa.symm
    have ef : acospiR (val x) = 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold acospiR
      rw [hxv, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h12 a1.le]
      field_simp; ring
    have e : val (d64 wZero64) + 2 * √((1 - val a) / 2) * arcS √((1 - val a) / 2) = acospiR (val x) := by
      rw [mul_S z0, vz, ef]; ring
    have key := qkKer_faithful hm hw wp g1 g2 fz (M := 2 * √((1 - val a) / 2)) (by rw [ab]; exact g6)
      (by rw [ab]; linarith only [g3, z0]) (by rw [ab]; exact g4)
      (by rw [e, ef]; linarith only [hl, g5])
      (.inl ⟨vz, rfl, by rw [ab, e, ef]; linarith only [hl]⟩)
    rw [e] at key
    exact key

/-- **`acqF` is faithful** for `|x| < 1`. -/
theorem acqF_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    Fin64 (acqF m x) ∧ |val (acqF m x) - acospiR (val x)| ≤ F64.ulp (acospiR (val x)) := by
  have h1' : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
    by_contra c
    obtain ⟨-, k2, k3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
    rw [show (0x3ff0000000000000 : ℕ) = wOne64 from rfl, sp64_wa_one] at k2 k3
    rcases lt_or_eq_of_le (not_lt.1 c) with c | c
    · exact absurd h1 (not_lt.2 (k3 c).le)
    · exact absurd h1 (not_lt.2 (k2 c.symm).ge)
  unfold acqF
  rw [BitVec.toNat_sub, sp64_absW]
  simp only [BitVec.toNat_ofNat]
  split_ifs with h
  · obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by omega)
    rw [sp64_absW] at fa va
    rw [← va] at hxa
    refine acq_core hm fa hx hxa.symm ?_ (by rw [← hxa]; exact h1)
    rw [va, ← sp64_wa_ac]
    exact sp64_le (by norm_num) (by omega)
  · have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) (by omega)
    rw [sp64_wa_ac, max_self] at this
    have k := acospiR_tiny this
    rw [zpow_zero, one_mul] at k
    exact ⟨(of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)).1, k⟩

/-- A program of `acospi` within `2^p` ulp, `p ≥ 0`, with one that computes `acqF` in the directed modes below
`1`. -/
theorem acq_alt {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AcospiSpec64 f.run p)
    (hg : ∀ (m : Mode) {x : Binary64}, (absW x).toNat < 0x3ff0000000000000 → g.runM m x = acqF m x)
    (m : Mode) (hm : m.InC) : AcospiSpec64 (f.runAlt64 g wArHi m) p := by
  obtain ⟨h1, h2⟩ := hf
  have key : ∀ x, f.runAlt64 g wArHi m x = f.run x ∨
      (alt64Cond wArHi x ∧ IvDir m ∧ f.runAlt64 g wArHi m x = acqF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, hg m h.2⟩
    · exact .inl rfl
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx hx1
    · obtain ⟨g1, g2⟩ := acqF_spec hd hx (ar_hi_cond hc).2
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans g2
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd ⟨(ar_hi_cond hc).1, (ar_hi_cond hc).2.le⟩ hx

/-- `c` with `acqFn`, printed as `name`, outside round-to-nearest. -/
def acqAlt (c : CertifiedAcospi) (hp : 0 ≤ c.p) (name poly thm : String) : AltMode64 :=
  ⟨acospi, fun g => fun | .cr => AcospiSpec64CR g | .p n => AcospiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcospi c, acqFn name poly, wArHi,
    fun m hm => acq_alt hp c.sound (acqFn_runM name poly) m hm, thm⟩

/-- The same with the program for scalar code. -/
def acqSAlt (c : CertifiedAcospi) (hp : 0 ≤ c.p) (name poly thm : String) : AltMode64 :=
  ⟨acospi, fun g => fun | .cr => AcospiSpec64CR g | .p n => AcospiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcospi c, acqSFn name poly, wArHi,
    fun m hm => acq_alt hp c.sound (acqSFn_runM name poly) m hm, thm⟩

end Mathri.Atanpi.F64.AnyMode
