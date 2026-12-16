/-
The polynomials of the FMA-free `mathri_tanf_p0` in binary64, in any rounding mode `m`, without
FMA: Horner's rule with a product and a sum per step (`hornM`), and a polynomial in `S` split into
its even and odd parts, `P(S) = E(S²) + S·O(S²)`, each by Horner in `S²` (`splitM`), so that the
two parts run in parallel.

The rounding error is stated as an explicit real function of `S` (`hornE`, `splitE`): an instance
checks the whole budget with `interval` in the single variable `S`, as `Mathri.Kernel.oddPoly_rel`
does for binary32. Each operation in `m` errs by up to `2u·|z| + 2η` (`Mathri.F64.addM_err`,
`mulM_err`).
-/
module

public import Mathri.F64.Mode
public import Mathri.Sin.F32.OddPoly
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Tan

open Mathri.F64 FloatLib.Floats Mathri.Kernel
open Mathri.IR (Mode)

/-- `u` and `η` as rationals, for `interval`. -/
theorem nf_u_eq : u = 1 / 2 ^ 53 := by norm_num

theorem nf_η_eq : η = 1 / 2 ^ 1075 := by norm_num

/-! ## Horner's rule without FMA -/

/-- `c + w·(d + w·(…))` in the mode `m`, one product and one sum per step. -/
def hornM (m : Mode) (w : Binary64) : Binary64 → List Binary64 → Binary64
  | c, [] => c
  | c, d :: ds => ExecFloat.Binary.add c (ExecFloat.Binary.mul w (hornM m w d ds) m) m

/-- A bound on the error of `hornM` against `hornerR W`, when `|w - W| ≤ ew`. -/
noncomputable def hornE (W ew : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | c, d :: ds =>
    ((|W| + ew) * hornE W ew d ds + ew * |hornerR W d ds|) +
      (2 * u * (|W * hornerR W d ds| +
        ((|W| + ew) * hornE W ew d ds + ew * |hornerR W d ds|)) + 2 * η) +
    (2 * u * (|c + W * hornerR W d ds| +
      (((|W| + ew) * hornE W ew d ds + ew * |hornerR W d ds|) +
        (2 * u * (|W * hornerR W d ds| +
          ((|W| + ew) * hornE W ew d ds + ew * |hornerR W d ds|)) + 2 * η))) + 2 * η)

/-- No step of `hornM` overflows. -/
def hornSafe (W ew : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | c, d :: ds => hornSafe W ew d ds ∧
      |W * hornerR W d ds| + ((|W| + ew) * hornE W ew d ds + ew * |hornerR W d ds|) ≤ 2 ^ 60 ∧
      |c + W * hornerR W d ds| +
        (((|W| + ew) * hornE W ew d ds + ew * |hornerR W d ds|) +
          (2 * u * (|W * hornerR W d ds| +
            ((|W| + ew) * hornE W ew d ds + ew * |hornerR W d ds|)) + 2 * η)) ≤ 2 ^ 60

private theorem two60 : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 60 = 2 ^ (60 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem hornE_nonneg (W ew : ℝ) (hew : 0 ≤ ew) :
    ∀ (c : ℝ) (cs : List ℝ), 0 ≤ hornE W ew c cs
  | _, [] => le_refl _
  | c, d :: ds => by
    have := hornE_nonneg W ew hew d ds
    unfold hornE
    have : (0 : ℝ) ≤ η := by positivity
    have : (0 : ℝ) ≤ u := by positivity
    positivity

/-- One step `c + w·h` with `h` within `E` of `Q`: within the step of `hornE` of `c + W·Q`. -/
private theorem horn_step (m : Mode) {w h c : Binary64} {W ew Q E : ℝ} (hw : Fin64 w)
    (hh : Fin64 h) (hc : Fin64 c) (hew : |val w - W| ≤ ew) (he : |val h - Q| ≤ E)
    (hs1 : |W * Q| + ((|W| + ew) * E + ew * |Q|) ≤ 2 ^ 60)
    (hs2 : |val c + W * Q| + (((|W| + ew) * E + ew * |Q|) +
      (2 * u * (|W * Q| + ((|W| + ew) * E + ew * |Q|)) + 2 * η)) ≤ 2 ^ 60) :
    Fin64 (ExecFloat.Binary.add c (ExecFloat.Binary.mul w h m) m) ∧
      |val (ExecFloat.Binary.add c (ExecFloat.Binary.mul w h m) m) - (W * Q + val c)| ≤
        ((|W| + ew) * E + ew * |Q|) + (2 * u * (|W * Q| + ((|W| + ew) * E + ew * |Q|)) + 2 * η) +
          (2 * u * (|val c + W * Q| + (((|W| + ew) * E + ew * |Q|) +
            (2 * u * (|W * Q| + ((|W| + ew) * E + ew * |Q|)) + 2 * η))) + 2 * η) := by
  set D := (|W| + ew) * E + ew * |Q| with hD
  have hew0 : 0 ≤ ew := (abs_nonneg _).trans hew
  have hwW : |val w| ≤ |W| + ew := by have := abs_sub_abs_le_abs_sub (val w) W; linarith
  have hd : |val w * val h - W * Q| ≤ D := by
    have e : val w * val h - W * Q = val w * (val h - Q) + (val w - W) * Q := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hwW he (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hew (abs_nonneg _))
  have hwh : |val w * val h| ≤ |W * Q| + D := by
    have := abs_sub_abs_le_abs_sub (val w * val h) (W * Q); linarith
  obtain ⟨fp, ep⟩ := mulM_err m hw hh (hwh.trans (hs1.trans two60))
  generalize ExecFloat.Binary.mul w h m = p at fp ep
  have u0 : (0 : ℝ) ≤ u := by positivity
  have hpe : |val p - W * Q| ≤ D + (2 * u * (|W * Q| + D) + 2 * η) := by
    have h1 : 2 * u * |val w * val h| ≤ 2 * u * (|W * Q| + D) :=
      mul_le_mul_of_nonneg_left hwh (by positivity)
    have := abs_sub_le (val p) (val w * val h) (W * Q)
    linarith
  set A := D + (2 * u * (|W * Q| + D) + 2 * η) with hA
  have hcp : |val c + val p| ≤ |val c + W * Q| + A := by
    have := abs_sub_abs_le_abs_sub (val c + val p) (val c + W * Q)
    have e : val c + val p - (val c + W * Q) = val p - W * Q := by ring
    rw [e] at this; linarith
  obtain ⟨fa, ea⟩ := addM_err m hc fp (hcp.trans (hs2.trans two60))
  refine ⟨fa, ?_⟩
  have h2 : 2 * u * |val c + val p| ≤ 2 * u * (|val c + W * Q| + A) :=
    mul_le_mul_of_nonneg_left hcp (by positivity)
  have e : W * Q + val c = val c + W * Q := by ring
  rw [e]
  have := abs_sub_le (val (ExecFloat.Binary.add c p m)) (val c + val p) (val c + W * Q)
  have e2 : |val c + val p - (val c + W * Q)| = |val p - W * Q| := by congr 1; ring
  linarith

/-- **Horner without FMA**, in the mode `m`: within `hornE` of the exact polynomial. -/
theorem hornM_spec (m : Mode) (w : Binary64) (W ew : ℝ) (hw : Fin64 w) (hew : |val w - W| ≤ ew) :
    ∀ (c : Binary64) (cs : List Binary64), Fin64 c → (∀ d ∈ cs, Fin64 d) →
      hornSafe W ew (val c) (cs.map val) →
      Fin64 (hornM m w c cs) ∧
        |val (hornM m w c cs) - hornerR W (val c) (cs.map val)| ≤ hornE W ew (val c) (cs.map val)
  | c, [], hc, _, _ => ⟨hc, by simp [hornM, hornerR, hornE]⟩
  | c, d :: ds, hc, hcs, hsafe => by
    obtain ⟨hsafe', hs1, hs2⟩ := hsafe
    obtain ⟨hq, he⟩ := hornM_spec m w W ew hw hew d ds (hcs d (by simp))
      (fun e he => hcs e (by simp [he])) hsafe'
    simp only [List.map_cons, hornM, hornerR, hornE]
    exact horn_step m hw hq hc hew he hs1 hs2

/-! ## The even and odd parts -/

/-- `E(S²) + S·O(S²)` in the mode `m`, from `z ≈ S` and `z2 ≈ S²`. -/
def splitM (m : Mode) (z z2 ce : Binary64) (ces : List Binary64) (co : Binary64)
    (cos : List Binary64) : Binary64 :=
  ExecFloat.Binary.add (hornM m z2 ce ces) (ExecFloat.Binary.mul z (hornM m z2 co cos) m) m

/-- The same polynomial in exact arithmetic. -/
noncomputable def splitR (S ce : ℝ) (ces : List ℝ) (co : ℝ) (cos : List ℝ) : ℝ :=
  hornerR (S ^ 2) ce ces + S * hornerR (S ^ 2) co cos

/-- The error of `splitM`'s product `z·O`: of the factors, then of its rounding. -/
noncomputable def splitD (S ez ez2 co : ℝ) (cos : List ℝ) : ℝ :=
  ((S + ez) * hornE (S ^ 2) ez2 co cos + ez * |hornerR (S ^ 2) co cos|) +
    (2 * u * (S * |hornerR (S ^ 2) co cos| +
      ((S + ez) * hornE (S ^ 2) ez2 co cos + ez * |hornerR (S ^ 2) co cos|)) + 2 * η)

/-- A bound on the error of `splitM` when `|z - S| ≤ ez` and `|z2 - S²| ≤ ez2`. -/
noncomputable def splitE (S ez ez2 ce : ℝ) (ces : List ℝ) (co : ℝ) (cos : List ℝ) : ℝ :=
  (hornE (S ^ 2) ez2 ce ces + splitD S ez ez2 co cos) +
    (2 * u * (|splitR S ce ces co cos| + (hornE (S ^ 2) ez2 ce ces + splitD S ez ez2 co cos)) +
      2 * η)

/-- No step of `splitM` overflows. -/
def splitSafe (S ez ez2 ce : ℝ) (ces : List ℝ) (co : ℝ) (cos : List ℝ) : Prop :=
  hornSafe (S ^ 2) ez2 ce ces ∧ hornSafe (S ^ 2) ez2 co cos ∧
    S * |hornerR (S ^ 2) co cos| +
      ((S + ez) * hornE (S ^ 2) ez2 co cos + ez * |hornerR (S ^ 2) co cos|) ≤ 2 ^ 60 ∧
    |splitR S ce ces co cos| + (hornE (S ^ 2) ez2 ce ces + splitD S ez ez2 co cos) ≤ 2 ^ 60

/-- **The split polynomial** in the mode `m`: within `splitE` of `splitR`. -/
theorem splitM_spec (m : Mode) {z z2 : Binary64} {S ez ez2 : ℝ} (hS : 0 ≤ S) (hz : Fin64 z)
    (hz2 : Fin64 z2) (hez : |val z - S| ≤ ez) (hez2 : |val z2 - S ^ 2| ≤ ez2)
    (ce : Binary64) (ces : List Binary64) (co : Binary64) (cos : List Binary64)
    (hce : Fin64 ce) (hces : ∀ d ∈ ces, Fin64 d) (hco : Fin64 co) (hcos : ∀ d ∈ cos, Fin64 d)
    (hsafe : splitSafe S ez ez2 (val ce) (ces.map val) (val co) (cos.map val)) :
    Fin64 (splitM m z z2 ce ces co cos) ∧
      |val (splitM m z z2 ce ces co cos) - splitR S (val ce) (ces.map val) (val co) (cos.map val)| ≤
        splitE S ez ez2 (val ce) (ces.map val) (val co) (cos.map val) := by
  obtain ⟨hse, hso, hs1, hs2⟩ := hsafe
  obtain ⟨fe, ee⟩ := hornM_spec m z2 (S ^ 2) ez2 hz2 hez2 ce ces hce hces hse
  obtain ⟨fo, eo⟩ := hornM_spec m z2 (S ^ 2) ez2 hz2 hez2 co cos hco hcos hso
  unfold splitM splitE splitR splitD at *
  generalize hornM m z2 ce ces = he at fe ee
  generalize hornM m z2 co cos = ho at fo eo
  generalize hornerR (S ^ 2) (val ce) (ces.map val) = Qe at ee hs2 ⊢
  generalize hornerR (S ^ 2) (val co) (cos.map val) = Qo at eo hs1 hs2 ⊢
  generalize hornE (S ^ 2) ez2 (val ce) (ces.map val) = Ee at ee hs2 ⊢
  generalize hornE (S ^ 2) ez2 (val co) (cos.map val) = Eo at eo hs1 hs2 ⊢
  have u0 : (0 : ℝ) ≤ u := by positivity
  have ez0 : 0 ≤ ez := (abs_nonneg _).trans hez
  have hzS : |val z| ≤ S + ez := by
    have := abs_sub_abs_le_abs_sub (val z) S; rw [abs_of_nonneg hS] at this; linarith
  set D := (S + ez) * Eo + ez * |Qo| with hD
  have hd : |val z * val ho - S * Qo| ≤ D := by
    have e : val z * val ho - S * Qo = val z * (val ho - Qo) + (val z - S) * Qo := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hzS eo (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hez (abs_nonneg _))
  have hzo : |val z * val ho| ≤ S * |Qo| + D := by
    have := abs_sub_abs_le_abs_sub (val z * val ho) (S * Qo)
    rw [abs_mul S, abs_of_nonneg hS] at this; linarith
  obtain ⟨fp, ep⟩ := mulM_err m hz fo (hzo.trans (hs1.trans two60))
  generalize ExecFloat.Binary.mul z ho m = p at fp ep
  have hpe : |val p - S * Qo| ≤ D + (2 * u * (S * |Qo| + D) + 2 * η) := by
    have h1 : 2 * u * |val z * val ho| ≤ 2 * u * (S * |Qo| + D) :=
      mul_le_mul_of_nonneg_left hzo (by positivity)
    have := abs_sub_le (val p) (val z * val ho) (S * Qo)
    linarith
  set A := Ee + (D + (2 * u * (S * |Qo| + D) + 2 * η)) with hA
  have hsum : |val he + val p - (Qe + S * Qo)| ≤ A := by
    have e : val he + val p - (Qe + S * Qo) = (val he - Qe) + (val p - S * Qo) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith)
  have hsa : |val he + val p| ≤ |Qe + S * Qo| + A := by
    have := abs_sub_abs_le_abs_sub (val he + val p) (Qe + S * Qo); linarith
  obtain ⟨fa, ea⟩ := addM_err m fe fp (hsa.trans (hs2.trans two60))
  refine ⟨fa, ?_⟩
  have h2 : 2 * u * |val he + val p| ≤ 2 * u * (|Qe + S * Qo| + A) :=
    mul_le_mul_of_nonneg_left hsa (by positivity)
  have := abs_sub_le (val (ExecFloat.Binary.add he p m)) (val he + val p) (Qe + S * Qo)
  linarith

/-! ## The Taylor polynomials of `sin` and `cos` -/

/-- `sin(k·y)/y` to degree 11 in `k·y`, as a polynomial in `S = y²`. -/
noncomputable def tayS (k S : ℝ) : ℝ :=
  k - k ^ 3 * S / 6 + k ^ 5 * S ^ 2 / 120 - k ^ 7 * S ^ 3 / 5040 + k ^ 9 * S ^ 4 / 362880 -
    k ^ 11 * S ^ 5 / 39916800

/-- Its remainder's bound, over `|y|`. -/
noncomputable def remS (k S : ℝ) : ℝ := k ^ 13 * S ^ 6 / 6227020800

/-- `cos(k·y)` to degree 12 in `k·y`, as a polynomial in `S = y²`. -/
noncomputable def tayC (k S : ℝ) : ℝ :=
  1 - k ^ 2 * S / 2 + k ^ 4 * S ^ 2 / 24 - k ^ 6 * S ^ 3 / 720 + k ^ 8 * S ^ 4 / 40320 -
    k ^ 10 * S ^ 5 / 3628800 + k ^ 12 * S ^ 6 / 479001600

/-- Its remainder's bound. -/
noncomputable def remC (k S : ℝ) : ℝ := k ^ 14 * S ^ 7 / 87178291200

private theorem sin_taylor11 (v : ℝ) :
    |Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 + v ^ 9 / 362880 -
      v ^ 11 / 39916800)| ≤ |v| ^ 13 / 6227020800 := by
  have h := Mathri.Real.abs_sin_sub_taylor_le v 12
  rw [Finset.sum_range_succ, show 12 = 2 * 5 + 2 by norm_num, Mathri.Kernel.sin_taylor_odd] at h
  have h12 : iteratedDeriv (2 * 5 + 2) Real.sin 0 = 0 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [FloatLib.Numerics.Enclosure.sinCoefficient]
  rw [h12] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

private theorem cos_taylor12 (v : ℝ) :
    |Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320 - v ^ 10 / 3628800 +
      v ^ 12 / 479001600)| ≤ |v| ^ 14 / 87178291200 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le v 13
  rw [show 13 + 1 = 2 * 6 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- `y·tayS` is the Taylor polynomial of `sin(k·y)`. -/
theorem nf_sin_tay (k y : ℝ) (hk : 0 ≤ k) :
    |Real.sin (k * y) - y * tayS k (y ^ 2)| ≤ |y| * remS k (y ^ 2) := by
  have h := sin_taylor11 (k * y)
  have e : y * tayS k (y ^ 2) = k * y - (k * y) ^ 3 / 6 + (k * y) ^ 5 / 120 - (k * y) ^ 7 / 5040 +
      (k * y) ^ 9 / 362880 - (k * y) ^ 11 / 39916800 := by unfold tayS; ring
  have e2 : |y| * remS k (y ^ 2) = |k * y| ^ 13 / 6227020800 := by
    unfold remS
    rw [abs_mul, abs_of_nonneg hk, mul_pow, ← sq_abs y]
    ring
  rw [e, e2]; exact h

/-- `tayC` is the Taylor polynomial of `cos(k·y)`. -/
theorem nf_cos_tay (k y : ℝ) : |Real.cos (k * y) - tayC k (y ^ 2)| ≤ remC k (y ^ 2) := by
  have h := cos_taylor12 (k * y)
  have e : tayC k (y ^ 2) = 1 - (k * y) ^ 2 / 2 + (k * y) ^ 4 / 24 - (k * y) ^ 6 / 720 +
      (k * y) ^ 8 / 40320 - (k * y) ^ 10 / 3628800 + (k * y) ^ 12 / 479001600 := by
    unfold tayC; ring
  have e2 : remC k (y ^ 2) = |k * y| ^ 14 / 87178291200 := by
    unfold remC
    rw [show |k * y| ^ 14 = (k * y) ^ 14 by rw [show 14 = 2 * 7 by norm_num, pow_mul, sq_abs,
      ← pow_mul]]
    ring
  rw [e, e2]; exact h

/-- `|sin v| ≥ |v|·(1 - v²/6)` for `v² ≤ 1`. -/
theorem nf_sin_lower {v : ℝ} (hv : v ^ 2 ≤ 1) : |v| * (1 - v ^ 2 / 6) ≤ |Real.sin v| := by
  have h := Mathri.Real.abs_sin_ge v
  have h0 : 0 ≤ v ^ 2 := sq_nonneg v
  have : (v ^ 2) ^ 2 / 120 - (v ^ 2) ^ 3 / 5040 ≥ 0 := by
    have : (v ^ 2) ^ 3 ≤ (v ^ 2) ^ 2 := by
      have := pow_le_pow_of_le_one h0 hv (show 2 ≤ 3 by norm_num); exact this
    nlinarith [sq_nonneg (v ^ 2)]
  have ha := abs_nonneg v
  nlinarith

end Mathri.Tan
