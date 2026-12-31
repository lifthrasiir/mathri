/-
The binary64 `atan2` of every rounding mode without FMA (`Mathri.Atan2.F64.AnyMode.NoFma.Fn`):
`nfF` is within an ulp of `atan2(y, x)` in the directed modes, `nfCR` is it rounded in the mode, and
both are NaN where the program does not decide.
-/
module

public import Mathri.Atan2.F64.AnyMode.NoFma.Quot
import Mathri.Atan2.F64.AnyMode.NoFma.Deep
public import Mathri.Real.Atan2
public import Mathri.F64.Directed
public import Mathri.F64.ModeEnds
import all Mathri.Atan2.F64.AnyMode.Spec
import Mathri.Atan.F64.AnyMode.ArcSpec
import Mathri.Atan.F64.AnyMode.NoFma.KernelSpec
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.Special
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Atan
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (atan2R)
open _root_.Real

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The double-double -/

/-- `(h, l)` of the magnitude: within `11/2^66` of `R·2^-K`. -/
private def nfGood (R : ℝ) (p : Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - R| ≤ 11 / 2 ^ 66 * R ∧ |val p.2| ≤ R / 2 ^ 14

/-- The sign of `y` applied to both words. -/
private theorem nf_sign {y : Binary64} (fy : Fin64 y) (y0 : val y ≠ 0) {r : Binary64} (fr : Fin64 r) :
    Fin64 (a64Sgn r y) ∧ val (a64Sgn r y) = (if 0 < val y then 1 else -1) * val r := by
  have hs := val_word_sign y fy
  rw [sp64_sgn]
  by_cases h : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · have p : 0 < val y := lt_of_le_of_ne (hs.1 h) (Ne.symm y0)
    rw [ite_eq_left h, ite_eq_left p, one_mul]; exact ⟨fr, rfl⟩
  · have p : ¬ 0 < val y := not_lt.2 (hs.2.1 (by omega))
    rw [ite_eq_right h, ite_eq_right p, neg_one_mul]; exact ⟨neg_fin fr, val_neg fr⟩

/-- What the program has where it decides: `(h, l)` near `atan2(y, x)·2^-K`, and `sc = 2^K`. -/
theorem nf_hl (m : Mode) {y x : Binary64} (hb : (nfBad y x).toNat < (1#64).toNat) :
    Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
      ∃ K : ℤ, -1019 ≤ K ∧ K ≤ 0 ∧ Fin64 (nfSc y x) ∧ val (nfSc y x) = 2 ^ K ∧
        ∃ v : ℝ, atan2R (val y) (val x) = v * 2 ^ K ∧ (K ≠ 0 → 1 / 4 ≤ |v|) ∧ |v| ≤ 4 ∧ 1 / 2 ^ 892 ≤ |v| ∧ |val (nfHL m y x).2| ≤ |v| / 2 ^ 14 ∧
          NearDD (ExecFloat.Binary.ofNatBits wAoE) (nfHL m y x).1 (nfHL m y x).2 v (1 / 2 ^ 62)
            (11 / 2 ^ 66) := by
  -- the words
  have hb' := hb
  unfold nfBad at hb'
  have wn0 : (0x0010000000000000#64).toNat ≤ (aoWn y x).toNat := by
    by_contra c
    rw [ite_eq_left (by omega)] at hb'
    exact absurd hb' (lt_irrefl _)
  rw [ite_eq_right (by omega)] at hb'
  have wd1 : (aoWd y x).toNat < (0x7ff0000000000000#64).toNat := by
    by_contra c
    rw [ite_eq_right c] at hb'
    exact absurd hb' (lt_irrefl _)
  rw [ite_eq_left wd1] at hb'
  have deep : nfFarX y x = true → nfDeep y x = false := by
    intro h
    rw [ite_eq_left h] at hb'
    cases hd : nfDeep y x
    · rfl
    · rw [ite_eq_left hd] at hb'; exact absurd hb' (lt_irrefl _)
  rw [show (0x0010000000000000#64).toNat = 2 ^ 52 by decide] at wn0
  rw [show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 by decide] at wd1
  have ord : (aoWn y x).toNat ≤ (aoWd y x).toNat := by
    unfold aoWn aoWd aoSw
    by_cases h : (absW x).toNat < (absW y).toNat
    · simp only [h, decide_true, ↓reduceIte]; exact h.le
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact not_lt.1 h
  have words : ∀ z : Binary64, z = x ∨ z = y → 2 ^ 52 ≤ (absW z).toNat ∧
      (absW z).toNat < 2047 * 2 ^ 52 := by
    intro z hz
    simp only [aoWn, aoWd] at wn0 wd1 ord
    rcases hz with rfl | rfl <;> split_ifs at wn0 wd1 ord <;> constructor <;> omega
  have ok : ∀ z : Binary64, z = x ∨ z = y → aoOk z = true := by
    intro z hz
    obtain ⟨a, b⟩ := words z hz
    unfold aoOk
    rw [decide_eq_true_eq, BitVec.toNat_sub, show (1#64).toNat = 1 from rfl,
      show (0x7fefffffffffffff#64).toNat = 2047 * 2 ^ 52 - 1 by decide]
    omega
  obtain ⟨fx, x0, -, -, vx⟩ := ao_ok (ok x (.inl rfl))
  obtain ⟨fy, y0, -, -, vy⟩ := ao_ok (ok y (.inr rfl))
  refine ⟨fy, fx, y0, x0, ?_⟩
  have wn1 : (aoWn y x).toNat < 2047 * 2 ^ 52 := lt_of_le_of_lt ord wd1
  have wd0 : 2 ^ 52 ≤ (aoWd y x).toNat := wn0.trans ord
  -- the exponents
  have en := nf_expm (aoWn y x) (by omega)
  have ed := nf_expm (aoWd y x) (by omega)
  generalize hEn : (aoWn y x).toNat / 2 ^ 52 = En at en
  generalize hEd : (aoWd y x).toNat / 2 ^ 52 = Ed at ed
  have En0 : 1 ≤ En := by omega
  have Ed1 : Ed ≤ 2046 := by omega
  have EnEd : En ≤ Ed := by
    rw [← hEn, ← hEd]; exact Nat.div_le_div_right ord
  generalize he : Ed - En = e
  have ew : (nfEw y x).toNat = e * 2 ^ 52 := by
    unfold nfEw
    rw [BitVec.toNat_sub, en, ed]
    omega
  have far : nfFar y x = true ↔ 64 < e := by
    unfold nfFar
    rw [decide_eq_true_eq, ew, show (0x0400000000000000#64).toNat = 64 * 2 ^ 52 by decide]
    omega
  have deepi : nfDeep y x = true ↔ 1019 < e := by
    unfold nfDeep
    rw [decide_eq_true_eq, ew, show (0x3fb0000000000000#64).toNat = 1019 * 2 ^ 52 by decide]
    omega
  -- the operands of the quotient
  have mono := wordVal_le ord
  have wnp : 0 < wordVal (aoWn y x).toNat := by
    have := wordVal_le (show 1 ≤ (aoWn y x).toNat by omega)
    rw [wv_min] at this
    exact lt_of_lt_of_le (by positivity) this
  have wdp : 0 < wordVal (aoWd y x).toNat := lt_of_lt_of_le wnp mono
  obtain ⟨fd, vd, d0, d1⟩ := nf_sig wd0 (k := 0) (by norm_num) (s := 0#64) (by simp)
  rw [BitVec.sub_zero] at fd vd d0 d1
  rw [pow_zero, mul_one] at d0 d1
  rw [hEd, Nat.cast_zero, sub_zero] at vd
  -- the angle
  have neg : aoNeg x = true ↔ ¬ 0 < val x := by
    have hs := val_word_sign x fx
    have hw := toNatBits_lt64 x
    unfold aoNeg
    rw [decide_eq_true_eq, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, sp64_bits]
    constructor
    · intro h; exact not_lt.2 (hs.2.1 (by omega))
    · intro h
      by_contra c
      exact h (lt_of_le_of_ne (hs.1 (by omega)) (Ne.symm x0))
  generalize hT : wordVal (aoWn y x).toNat / wordVal (aoWd y x).toNat = T
  have Tp : 0 < T := by rw [← hT]; exact div_pos wnp wdp
  have T1 : T ≤ 1 := by rw [← hT]; exact (div_le_one₀ wdp).2 mono
  obtain ⟨A1, A2, A3, A4⟩ := ao_atan Tp.le T1
  have A0 : 0 ≤ arctan T := arctan_nonneg.2 Tp.le
  have angle : aoC (aoSw y x) (aoNeg x) + aoS (aoSw y x) (aoNeg x) * arctan T =
      if 0 < val x then arctan (|val y| / |val x|) else π - arctan (|val y| / |val x|) := by
    have X : 0 < |val x| := abs_pos.2 x0
    have Y : 0 < |val y| := abs_pos.2 y0
    have q : T = if aoSw y x = true then |val x| / |val y| else |val y| / |val x| := by
      rw [← hT, vx, vy]
      unfold aoWn aoWd
      split_ifs <;> rfl
    have c : aoC (aoSw y x) (aoNeg x) + aoS (aoSw y x) (aoNeg x) * arctan T =
        if aoNeg x = true then π - arctan (|val y| / |val x|)
        else arctan (|val y| / |val x|) := by
      rw [q]
      unfold aoC aoS
      cases aoSw y x
      · cases aoNeg x
        · simp
        · simp [sub_eq_add_neg]
      · have inv : arctan (|val y| / |val x|) = π / 2 - arctan (|val x| / |val y|) := by
          rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos Y X), one_div_div]
        cases aoNeg x
        · simp only [↓reduceIte, Bool.false_eq_true]; rw [inv]; ring
        · simp only [↓reduceIte]; rw [inv]; ring
    rw [c]
    by_cases h : 0 < val x
    · rw [ite_eq_left h, ite_eq_right (fun n => neg.1 n h)]
    · rw [ite_eq_right h, ite_eq_left (neg.2 h)]
  have at2 := Mathri.Real.atan2R_abs y0 x0
  rw [← angle] at at2
  -- from the magnitude to `(h, l)`
  have finish : ∀ (K : ℤ), -1019 ≤ K → K ≤ 0 → Fin64 (nfSc y x) → val (nfSc y x) = 2 ^ K →
      ∀ R : ℝ, aoC (aoSw y x) (aoNeg x) + aoS (aoSw y x) (aoNeg x) * arctan T = R * 2 ^ K →
      (K ≠ 0 → 1 / 4 ≤ R) → 1 / 2 ^ 892 ≤ R → R ≤ 4 → nfGood R (nfMag m y x) →
      ∃ K : ℤ, -1019 ≤ K ∧ K ≤ 0 ∧ Fin64 (nfSc y x) ∧ val (nfSc y x) = 2 ^ K ∧
        ∃ v : ℝ, atan2R (val y) (val x) = v * 2 ^ K ∧ (K ≠ 0 → 1 / 4 ≤ |v|) ∧ |v| ≤ 4 ∧ 1 / 2 ^ 892 ≤ |v| ∧ |val (nfHL m y x).2| ≤ |v| / 2 ^ 14 ∧
          NearDD (ExecFloat.Binary.ofNatBits wAoE) (nfHL m y x).1 (nfHL m y x).2 v (1 / 2 ^ 62)
            (11 / 2 ^ 66) := by
    intro K K0 K1 fs vs R eR big lo up ⟨g1, g2, es, el⟩
    have R0 : 0 < R := lt_of_lt_of_le (by positivity) lo
    refine ⟨K, K0, K1, fs, vs, (if 0 < val y then 1 else -1) * R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [at2, eR, mul_assoc]
    all_goals
      have as : |(if 0 < val y then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
      have aR : |(if 0 < val y then (1 : ℝ) else -1) * R| = R := by
        rw [abs_mul, as, one_mul, abs_of_pos R0]
    · rw [aR]; exact big
    · rw [aR]; exact up
    · rw [aR]; exact lo
    · obtain ⟨-, v2⟩ := nf_sign fy y0 g2
      have e2 : val (nfHL m y x).2 = (if 0 < val y then 1 else -1) * val (nfMag m y x).2 := by
        unfold nfHL; exact v2
      rw [e2, abs_mul, as, one_mul, aR]; exact el
    obtain ⟨h1, v1⟩ := nf_sign fy y0 g1
    obtain ⟨h2, v2⟩ := nf_sign fy y0 g2
    obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wAoE : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits wAoE : Binary64) = 1 / 2 ^ 62 := by
      have := of_decodes (w := wAoE) (q := 1 / 2 ^ 62) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; norm_num⟩
    unfold nfHL
    refine ⟨h1, h2, fE, vE, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [v1, v2, ← mul_add, ← mul_sub, abs_mul, as, one_mul, aR]; exact es
    · dsimp only
      rw [v2, abs_mul, as, one_mul, aR]; exact el.trans (by linarith only [R0])
    · rw [aR]; exact le_trans (by norm_num) lo
    · rw [aR]; exact up.trans (le_trans (by norm_num) (show (4 : ℝ) ≤ 2 ^ (900 : ℤ) by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have pi3 := pi_gt_d2
  have pi4 := pi_lt_d2
  have nc : nfC y x = true ↔ aoSw y x = true ∨ aoNeg x = true := by
    unfold nfC; rw [Bool.or_eq_true]
  have C078 : nfC y x = true → 78 / 100 ≤ aoC (aoSw y x) (aoNeg x) +
      aoS (aoSw y x) (aoNeg x) * arctan T ∧
      aoC (aoSw y x) (aoNeg x) + aoS (aoSw y x) (aoNeg x) * arctan T ≤ 4 := by
    intro h
    have T79 : arctan T ≤ 79 / 100 := A3.trans (by linarith only [pi4])
    rw [nc] at h
    unfold aoC aoS
    cases hs : aoSw y x <;> cases hn : aoNeg x <;> simp [hs, hn] at h ⊢ <;>
      constructor <;> linarith only [pi3, pi4, A0, T79]
  have one : nfSc y x = d64 (0x3ff0000000000000#64).toNat → Fin64 (nfSc y x) ∧
      val (nfSc y x) = 2 ^ (0 : ℤ) := by
    intro h
    obtain ⟨f, v⟩ := nf_one
    rw [h, zpow_zero]; exact ⟨f, v⟩
  -- near and far
  by_cases hf : nfFar y x = true
  swap
  · -- near: the kernel
    have e210 : e ≤ 210 := (not_lt.1 (fun h => hf (far.2 h)) : e ≤ 64).trans (by decide)
    have sh : (nfShift y x).toNat = e * 2 ^ 52 := by
      unfold nfShift; rw [ite_eq_right hf, ew]
    obtain ⟨fnm, vnm, n0, n1⟩ := nf_sig wn0 (k := e) (by omega) sh
    rw [hEn] at vnm
    have pe : (0 : ℝ) < 2 ^ e := by positivity
    have eQ : val (d64 (nfSigW (aoWn y x) - nfShift y x).toNat) /
        val (d64 (nfSigW (aoWd y x)).toNat) = T := by
      rw [vnm, vd, ← hT, show (1023 : ℤ) - (En : ℤ) - (e : ℤ) = 1023 - (Ed : ℤ) by omega,
        mul_div_mul_right _ _ (two_zpow_pos _).ne']
    have nm300 : 1 / 2 ^ 300 ≤ val (d64 (nfSigW (aoWn y x) - nfShift y x).toNat) := by
      have h1 : (2 : ℝ) ^ e ≤ 2 ^ 210 := pow_le_pow_right₀ (by norm_num) e210
      have h2 : (1 : ℝ) / 2 ^ 300 * 2 ^ e ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by norm_num)
      exact le_of_mul_le_mul_right (h2.trans n0) pe
    have nm2 : val (d64 (nfSigW (aoWn y x) - nfShift y x).toNat) ≤ 2 := by
      have : (0 : ℝ) < val (d64 (nfSigW (aoWn y x) - nfShift y x).toNat) :=
        lt_of_lt_of_le (by positivity) nm300
      exact (le_mul_of_one_le_right this.le (one_le_pow₀ (by norm_num))).trans n1.le
    obtain ⟨fq, fql, es, el, eq⟩ := nf_quot m fnm fd nm300 nm2 d0 d1.le
    rw [eQ] at es el eq
    have eqq : nfQQ m y x = nfQ m (d64 (nfSigW (aoWn y x) - nfShift y x).toNat)
        (d64 (nfSigW (aoWd y x)).toNat) := rfl
    rw [← eqq] at fq fql es el eq
    have Tlo : 1 / 2 ^ 211 ≤ T := by
      have h1 : (2 : ℝ) ^ e ≤ 2 ^ 210 := pow_le_pow_right₀ (by norm_num) e210
      have h2 : 1 / 2 ≤ T * 2 ^ e := by
        have : T * 2 ^ e = val (d64 (nfSigW (aoWn y x) - nfShift y x).toNat) * 2 ^ e /
            val (d64 (nfSigW (aoWd y x)).toNat) := by rw [← eQ]; ring
        rw [this, le_div_iff₀ (lt_of_lt_of_le one_pos d0)]
        linarith only [n0, d1]
      have h3 := mul_le_mul_of_nonneg_left h1 Tp.le
      have h4 : (1 : ℝ) / 2 ^ 211 = 1 / 2 / 2 ^ 210 := by norm_num
      rw [h4, div_le_iff₀ (by positivity)]
      exact h2.trans h3
    generalize hqq : nfQQ m y x = p at fq fql es el eq
    have c := abs_le.1 eq
    have q500 : 1 / 2 ^ 500 ≤ val p.1 := by
      have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 211 / 2 := by norm_num
      linarith only [this, c.1, Tlo, Tp]
    have ql48 : |val p.2| ≤ val p.1 / 2 ^ 48 := by linarith only [el, c.1, Tp]
    obtain ⟨k1, k2, e1, e2⟩ := anfK_spec m fq fql q500
      (lt_of_le_of_lt (show val p.1 ≤ 2 by linarith only [c.2, T1, Tp]) (by norm_num)) ql48
    have eT : nfT m y x = anfK m p.1 p.2 := by unfold nfT; rw [ite_eq_right hf, hqq]
    generalize anfK m p.1 p.2 = tt at k1 k2 e1 e2 eT
    generalize val p.1 + val p.2 = S at es e1 e2
    have S0 : 0 ≤ S := by
      have a := (abs_le.1 es).1; linarith only [a, Tp]
    have dA : |arctan S - arctan T| ≤ T / 2 ^ 71 := by
      have h := Mathri.Real.abs_arctan_sub_le (a := S) (b := T)
        (by have := mul_nonneg S0 Tp.le; linarith only [this])
      exact h.trans ((div_le_self (abs_nonneg _)
        (by have := mul_nonneg S0 Tp.le; linarith only [this])).trans es)
    have a := abs_le.1 dA
    have b := abs_le.1 e1
    have T79 : arctan T ≤ 79 / 100 := A3.trans (by linarith only [pi4])
    have et : |val tt.1 + val tt.2 - arctan T| ≤ arctan T * (65 / 64) / 2 ^ 63 := by
      rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, A1, Tp]
    have etl : |val tt.2| ≤ arctan T * (65 / 64) / 2 ^ 16 := by
      linarith only [e2, a.2, A1, Tp]
    have eth : |val tt.1| ≤ 1 := by
      have g := abs_le.1 et
      have h := abs_le.1 (etl.trans (show arctan T * (65 / 64) / 2 ^ 16 ≤ 1 / 2 ^ 16 by
        linarith only [T79]))
      rw [abs_le]; constructor <;> linarith only [g.1, g.2, h.1, h.2, A0, T79]
    have T892 : 1 / 2 ^ 892 ≤ arctan T := by
      have : (1 : ℝ) / 2 ^ 892 ≤ 1 / 2 ^ 211 / 2 := by norm_num
      linarith only [this, Tlo, A1]
    obtain ⟨f1, f2, es2, el2, lo, up⟩ := ao_comb m (aoSw y x) (aoNeg x) k1 k2 A0 A3 eth etl et
      (.inl ⟨rfl, T892⟩)
    have eK : nfMag m y x = aoComb m (aoSw y x) (aoNeg x) tt.1 tt.2 := by
      unfold nfMag nfK2; rw [ite_eq_right hf, eT]
    have hx : nfFarX y x = false := by unfold nfFarX; simp [hf]
    have hsc : nfSc y x = d64 (0x3ff0000000000000#64).toNat := by
      unfold nfSc; rw [hx]; rfl
    obtain ⟨fs, vs⟩ := one hsc
    exact finish 0 (by norm_num) le_rfl fs vs _ (by rw [zpow_zero, mul_one]) (fun h => absurd rfl h)
      lo up (by rw [eK]; exact ⟨f1, f2, es2, el2⟩)
  · have e64 : 64 < e := far.1 hf
    have sh : (nfShift y x).toNat = 0 * 2 ^ 52 := by unfold nfShift; rw [ite_eq_left hf]; simp
    obtain ⟨fnm, vnm, n0, n1⟩ := nf_sig wn0 (k := 0) (by norm_num) sh
    rw [hEn, Nat.cast_zero, sub_zero] at vnm
    rw [pow_zero, mul_one] at n0 n1
    generalize hQ : val (d64 (nfSigW (aoWn y x) - nfShift y x).toNat) /
        val (d64 (nfSigW (aoWd y x)).toNat) = Q
    have dp : 0 < val (d64 (nfSigW (aoWd y x)).toNat) := lt_of_lt_of_le one_pos d0
    have Qlo : 1 / 2 ≤ Q := by
      rw [← hQ, le_div_iff₀ dp]; linarith only [n0, d1]
    have Qup : Q ≤ 2 := by
      rw [← hQ, div_le_iff₀ dp]; linarith only [n1, d0]
    have TQ : T = Q * 2 ^ (-(e : ℤ)) := by
      rw [← hQ, vnm, vd, ← hT, show (1023 : ℤ) - (En : ℤ) = 1023 - (Ed : ℤ) + (e : ℤ) by omega,
        zpow_add₀ (by norm_num), zpow_neg]
      have h1 := (two_zpow_pos (1023 - (Ed : ℤ))).ne'
      have h2 := (two_zpow_pos (e : ℤ)).ne'
      field_simp
    have Ts : T ≤ 1 / 2 ^ 64 := by
      have h1 : (2 : ℝ) ^ (-(e : ℤ)) ≤ 2 ^ (-65 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [TQ]
      exact (mul_le_mul Qup h1 (two_zpow_pos _).le (by norm_num)).trans (by norm_num)
    by_cases hc : nfC y x = true
    · -- `C ± T` next to `C`
      obtain ⟨lo, up⟩ := C078 hc
      have hx : nfFarX y x = false := by unfold nfFarX; simp [hc]
      have hsc : nfSc y x = d64 (0x3ff0000000000000#64).toNat := by
        unfold nfSc; rw [hx]; rfl
      obtain ⟨fs, vs⟩ := one hsc
      have key : Fin64 (aoCh (aoSw y x) (aoNeg x)) ∧ Fin64 (aoCl (aoSw y x) (aoNeg x)) ∧
          |val (aoCl (aoSw y x) (aoNeg x))| ≤ 1 / 2 ^ 50 ∧
          |val (aoCh (aoSw y x) (aoNeg x)) + val (aoCl (aoSw y x) (aoNeg x)) -
            aoC (aoSw y x) (aoNeg x)| ≤ 1 / 2 ^ 90 := by
        rw [nc] at hc
        unfold aoCh aoCl aoC
        cases hs : aoSw y x
        · cases hn : aoNeg x
          · simp [hs, hn] at hc
          · obtain ⟨a, b, -, -, c, d⟩ := ar_pi; exact ⟨a, b, c, d⟩
        · obtain ⟨a, b, -, -, c, d⟩ := ar_pi2; exact ⟨a, b, c, d⟩
      obtain ⟨f1, f2, cl, ec⟩ := key
      have aS : |aoS (aoSw y x) (aoNeg x) * arctan T| ≤ 1 / 2 ^ 64 := by
        have : |aoS (aoSw y x) (aoNeg x)| = 1 := by
          unfold aoS; cases aoSw y x <;> cases aoNeg x <;> simp
        rw [abs_mul, this, one_mul, abs_of_nonneg A0]; exact A2.trans Ts
      have eK : nfMag m y x = (aoCh (aoSw y x) (aoNeg x), aoCl (aoSw y x) (aoNeg x)) := by
        unfold nfMag; rw [ite_eq_left hf, ite_eq_left hc]
      generalize hR : aoC (aoSw y x) (aoNeg x) + aoS (aoSw y x) (aoNeg x) * arctan T = R at lo up
      refine finish 0 (by norm_num) le_rfl fs vs R (by rw [zpow_zero, mul_one, hR])
        (fun h => absurd rfl h) (le_trans (by norm_num) lo) up ?_
      rw [eK]
      refine ⟨f1, f2, ?_, cl.trans ((by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 78 / 100 / 2 ^ 14).trans
        (by gcongr))⟩
      dsimp only
      have a := abs_le.1 ec
      have b := abs_le.1 aS
      have t : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 64 ≤ 11 / 2 ^ 66 * (78 / 100) := by norm_num
      rw [abs_le]
      constructor <;> linarith only [a.1, a.2, b.1, b.2, hR, t, lo]
    · -- `2^-e (q + ql)`
      have hc' : nfC y x = false := Bool.eq_false_iff.2 hc
      have hx : nfFarX y x = true := by unfold nfFarX; simp [hf, hc']
      have hd := deep hx
      have e1019 : e ≤ 1019 := not_lt.1 fun h => by rw [deepi.2 h] at hd; cases hd
      have hsc : nfSc y x = d64 (0x3ff0000000000000#64 - nfEw y x).toNat := by
        unfold nfSc; rw [hx, hd]; rfl
      have wsc : (0x3ff0000000000000#64 - nfEw y x).toNat = (1023 - e) * 2 ^ 52 + 0 := by
        rw [BitVec.toNat_sub, ew, show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 by decide]
        omega
      obtain ⟨fs, vs⟩ := nf_normal wsc (by norm_num) (by omega) (by omega)
      rw [← hsc] at fs vs
      have vs' : val (nfSc y x) = 2 ^ (-(e : ℤ)) := by
        have key : ∀ a b : ℤ, 52 + b = a → ((2 : ℝ) ^ (52 : ℕ) + ((0 : ℕ) : ℝ)) * 2 ^ b = 2 ^ a := by
          intro a b h
          rw [Nat.cast_zero, add_zero, ← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (two_ne_zero)]
          exact congrArg _ h
        exact vs.trans (key _ _ (by omega))
      have nm300 : 1 / 2 ^ 300 ≤ val (d64 (nfSigW (aoWn y x) - nfShift y x).toNat) :=
        le_trans (by norm_num) n0
      obtain ⟨fq, fql, es, el, eq⟩ := nf_quot m fnm fd nm300 n1.le d0 d1.le
      rw [hQ] at es el eq
      have eqq : nfQQ m y x = nfQ m (d64 (nfSigW (aoWn y x) - nfShift y x).toNat)
          (d64 (nfSigW (aoWd y x)).toNat) := rfl
      rw [← eqq] at fq fql es el eq
      have eK : nfMag m y x = nfQQ m y x := by
        unfold nfMag; rw [ite_eq_left hf, ite_eq_right (by rw [hc']; simp)]
      have s0 : aoSw y x = false ∧ aoNeg x = false := by
        unfold nfC at hc'
        rwa [Bool.or_eq_false_iff] at hc'
      have eA : aoC (aoSw y x) (aoNeg x) + aoS (aoSw y x) (aoNeg x) * arctan T = arctan T := by
        rw [s0.1, s0.2]; simp [aoC, aoS]
      have pe : (0 : ℝ) < 2 ^ (e : ℤ) := two_zpow_pos _
      have vT : arctan T = arctan T * 2 ^ (e : ℤ) * 2 ^ (-(e : ℤ)) := by
        rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
      have diff : |arctan T * 2 ^ (e : ℤ) - Q| ≤ Q / 2 ^ 128 := by
        have eQ : Q = T * 2 ^ (e : ℤ) := by
          rw [TQ, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
        have h1 : |arctan T - T| ≤ T ^ 3 := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith only [A2])]; exact A4
        have h2 : T ^ 2 ≤ 1 / 2 ^ 128 :=
          (pow_le_pow_left₀ Tp.le Ts 2).trans (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Q by linarith only [Qlo])
        have h4 : T ^ 3 * 2 ^ (e : ℤ) = Q * T ^ 2 := by rw [eQ]; ring
        have h5 : |arctan T * 2 ^ (e : ℤ) - Q| = |arctan T - T| * 2 ^ (e : ℤ) := by
          rw [eQ, ← sub_mul, abs_mul, abs_of_pos pe]
        rw [h5]
        refine (mul_le_mul_of_nonneg_right h1 pe.le).trans ?_
        rw [h4]
        exact h3.trans (le_of_eq (by ring))
      generalize hR : arctan T * 2 ^ (e : ℤ) = R at vT diff
      have d := abs_le.1 diff
      have R4 : 1 / 4 ≤ R := by linarith only [d.1, Qlo]
      have R3 : R ≤ 4 := by linarith only [d.2, Qup, Qlo]
      refine finish (-(e : ℤ)) (by omega) (by omega) fs vs' R (by rw [eA, ← vT])
        (fun _ => R4) (le_trans (by norm_num) R4) R3 ?_
      rw [eK]
      generalize nfQQ m y x = p at fq fql es el eq
      have Qp : 0 < Q := by linarith only [Qlo]
      refine ⟨fq, fql, ?_, el.trans ?_⟩
      · have a := abs_le.1 es
        rw [abs_le]
        constructor <;> linarith only [a.1, a.2, d.1, d.2, Qp]
      · linarith only [d.1, Qp]

/-! ## The endings -/

private theorem nf_mul_nan (a b : Binary64) (h : ExecFloat.Binary.isNaN a = true) (m : Mode) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.mul a b m) = true := by
  unfold ExecFloat.Binary.isNaN at h ⊢
  rw [ExecFloat.Binary.toModel_mul]
  exact Model.isNaN_mul_of_isNaN (Or.inl h) _

/-- A value in `[1/8, 8]` times `2^K`, `K ≥ -1019`, is exact. -/
private theorem nf_scale (m : Mode) {r s : Binary64} (fr : Fin64 r) (fs : Fin64 s) {K : ℤ}
    (K0 : -1019 ≤ K) (K1 : K ≤ 0) (vs : val s = 2 ^ K) (r0 : K ≠ 0 → 1 / 8 ≤ |val r|)
    (r1 : |val r| ≤ 8) :
    Fin64 (ExecFloat.Binary.mul r s m) ∧ val (ExecFloat.Binary.mul r s m) = val r * 2 ^ K := by
  have le1 : (2 : ℝ) ^ K ≤ 1 := by
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) K1
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [← vs]
  refine mulM_exact m fr fs ?_ ?_
  · rw [vs, abs_mul, abs_of_pos (two_zpow_pos K)]
    exact (mul_le_of_le_one_right (abs_nonneg _) le1).trans (r1.trans big)
  · rw [vs]
    by_cases hK : K = 0
    · rw [hK, zpow_zero, mul_one]; exact onGrid_val fr
    obtain ⟨k, j, ea, hk, -⟩ := onGrid_val fr
    have j0 : -56 < j := by
      have h1 : (2 : ℝ) ^ (-3 : ℤ) < 2 ^ (j + 53) := by
        calc (2 : ℝ) ^ (-3 : ℤ) ≤ |(k : ℝ) * 2 ^ j| := by
              rw [← ea]; exact le_trans (by norm_num) (r0 hK)
          _ = |(k : ℝ)| * 2 ^ j := by rw [abs_mul, abs_of_pos (two_zpow_pos j)]
          _ < 2 ^ 53 * 2 ^ j := by
              apply mul_lt_mul_of_pos_right _ (two_zpow_pos j)
              exact_mod_cast hk
          _ = 2 ^ (j + 53) := by rw [zpow_add₀ (by norm_num)]; ring
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
      omega
    have := onGrid_of_int k (j + K) hk (by omega)
    rwa [zpow_add₀ (by norm_num), ← mul_assoc, ← ea] at this

private theorem nf_normal_range {v : ℝ} {K : ℤ} (K0 : -1019 ≤ K)
    (h : 1 / 2 ^ 900 ≤ |v|) (h4 : K ≠ 0 → 1 / 4 ≤ |v|) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ K| := by
  have a : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 900 := by norm_num
  refine ⟨a.trans h, ?_⟩
  rw [abs_mul, abs_of_pos (two_zpow_pos K)]
  by_cases hK : K = 0
  · rw [hK, zpow_zero, mul_one]; exact a.trans h
  have b : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 * 2 ^ (-1019 : ℤ) := by norm_num
  exact b.trans (mul_le_mul (h4 hK) (zpow_le_zpow_right₀ (by norm_num) K0) (two_zpow_pos _).le
    (abs_nonneg _))

private theorem nf_nan :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) =
      true := by decide

/-- **`atan2` in a directed mode**: NaN, or within an ulp on finite nonzero `y`, `x`. -/
theorem nfF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (y x : Binary64) :
    ExecFloat.Binary.isNaN (nfF m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (nfF m y x) ∧
        |val (nfF m y x) - atan2R (val y) (val x)| ≤ ulp (atan2R (val y) (val x))) := by
  unfold nfF nfG
  by_cases ht : nfTny y x = true
  · rw [ite_eq_left ht]
    obtain ⟨fy, fx, y0, x0, -⟩ := nfTny_spec ht
    obtain ⟨a, b, c⟩ := nfTny_angle ht
    exact .inr ⟨fy, fx, y0, x0.ne', nfTnyR_faithful m fy y0 a b c⟩
  rw [ite_eq_right ht]
  by_cases hb : (nfBad y x).toNat < (1#64).toNat
  swap
  · rw [ite_eq_right hb]; exact .inl nf_nan
  rw [ite_eq_left hb]
  obtain ⟨fy, fx, y0, x0, K, K0, K1, fs, vs, v, ev, v4, v4', -, -, H⟩ := nf_hl m hb
  refine .inr ⟨fy, fx, y0, x0, ?_⟩
  obtain ⟨fr, er⟩ := H.faithful (by norm_num) hm
  have v900 : 1 / 2 ^ 900 ≤ |v| := le_trans (by norm_num) H.h1
  obtain ⟨n1, n2⟩ := nf_normal_range K0 v900 v4
  generalize fixDD m (nfHL m y x).1 (nfHL m y x).2 = r at fr er ⊢
  have v0 : v ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) v900)
  have u1 : ulp v ≤ 1 / 2 ^ 50 := by
    have h := ulp_le_of_lt v0 (E := 3) (by norm_num) (v4'.trans_lt (by norm_num))
    exact h.trans (by norm_num)
  have r0 : K ≠ 0 → 1 / 8 ≤ |val r| := by
    intro hK
    have h := abs_sub_abs_le_abs_sub v (val r)
    rw [abs_sub_comm] at h
    linarith only [h, er, u1, v4 hK]
  have r1 : |val r| ≤ 8 := by
    have h := abs_sub_abs_le_abs_sub (val r) v
    linarith only [h, er, u1, v4']
  obtain ⟨f, w⟩ := nf_scale m fr fs K0 K1 vs r0 r1
  refine ⟨f, ?_⟩
  rw [w, ev, ← sub_mul, abs_mul, abs_of_pos (two_zpow_pos K), ulp_mul_two_zpow K n1 n2]
  exact mul_le_mul_of_nonneg_right er (two_zpow_pos K).le

/-- **`atan2` rounded in the mode**, or NaN. -/
theorem nfCR_spec (m : Mode) (y x : Binary64) :
    ExecFloat.Binary.isNaN (nfCR m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ IsRound m (atan2R (val y) (val x)) (nfCR m y x)) := by
  unfold nfCR nfG
  dsimp only
  by_cases ht : nfTny y x = true
  · rw [ite_eq_left ht]
    obtain ⟨fy, fx, y0, -⟩ := nfTny_spec ht
    obtain ⟨a, b, c⟩ := nfTny_angle ht
    exact .inr ⟨fy, fx, nfTnyR_isRound m fy y0 a b c⟩
  rw [ite_eq_right ht]
  by_cases hb : (nfBad y x).toNat < (1#64).toNat
  swap
  · rw [ite_eq_right hb]; exact .inl nf_nan
  rw [ite_eq_left hb]
  obtain ⟨fy, fx, -, -, K, K0, K1, fs, vs, v, ev, v4, v4', -, -, H⟩ := nf_hl m hb
  rcases zivDDN_spec m H with h | h
  · exact .inl (nf_mul_nan _ _ (by rw [h]; exact nf_nan) m)
  refine .inr ⟨fy, fx, ?_⟩
  have v900 : 1 / 2 ^ 900 ≤ |v| := le_trans (by norm_num) H.h1
  obtain ⟨n1, n2⟩ := nf_normal_range K0 v900 v4
  generalize zivDDN m (ExecFloat.Binary.ofNatBits wAoE) (nfHL m y x).1 (nfHL m y x).2 = r at h ⊢
  have big : (8 : ℝ) ≤ maxR := by
    rw [show maxR = (Model.posMaxFinite fmt).toReal from rfl, posMax_eq]
    exact le_trans (by norm_num : (8 : ℝ) ≤ 9007199254740991 * 1)
      (mul_le_mul_of_nonneg_left (one_le_zpow₀ (by norm_num) (by norm_num)) (by norm_num))
  have rv : |Model.roundAt fmt v m - v| ≤ |v| / 2 ^ 51 := by
    have h := roundAtM_relErr m n1
    rw [show 2 * u = 1 / 2 ^ 52 by rw [u_eq]; norm_num] at h
    linarith only [h, abs_nonneg v]
  have rsize : |Model.roundAt fmt v m| ≤ maxR := by
    have h := abs_sub_abs_le_abs_sub (Model.roundAt fmt v m) v
    linarith only [h, rv, v4', big]
  unfold IsRound at h
  rw [ite_eq_left rsize] at h
  obtain ⟨fr, vr, -⟩ := h
  have r0 : K ≠ 0 → 1 / 8 ≤ |val r| := by
    intro hK
    have h := abs_sub_abs_le_abs_sub v (val r)
    rw [abs_sub_comm, vr] at h
    rw [vr]
    linarith only [h, rv, v4 hK]
  have r1 : |val r| ≤ 8 := by
    have h := abs_sub_abs_le_abs_sub (Model.roundAt fmt v m) v
    rw [vr]; linarith only [h, rv, v4']
  obtain ⟨f, w⟩ := nf_scale m fr fs K0 K1 vs r0 r1
  have eR : Model.roundAt fmt (atan2R (val y) (val x)) m = Model.roundAt fmt v m * 2 ^ K := by
    rw [ev, roundAtM_mul_two_zpow m K n1 n2]
  have ev' : val (ExecFloat.Binary.mul r (nfSc y x) m) =
      Model.roundAt fmt (atan2R (val y) (val x)) m := by rw [w, vr, eR]
  have size : |Model.roundAt fmt (atan2R (val y) (val x)) m| ≤ maxR := by
    rw [eR, abs_mul, abs_of_pos (two_zpow_pos K)]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans rsize
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) K1
  unfold IsRound
  rw [ite_eq_left size]
  refine ⟨f, ev', fun z => absurd z ?_⟩
  rw [eR]
  refine mul_ne_zero ?_ (two_zpow_pos K).ne'
  intro c
  rw [c, zero_sub, abs_neg] at rv
  have : 0 < |v| := lt_of_lt_of_le (by positivity) v900
  linarith only [rv, this]

end Mathri.Atan2.F64.AnyMode
