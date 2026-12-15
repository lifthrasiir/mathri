/-
Estrin's scheme in binary64 in any rounding mode `m`, against the real polynomial, for the CellPoly
programs of `sinf` and `cosf` (docs/cellpoly.md): for `P(S) = c0 + c1·S + … + c7·S^7`,

    S2 = S·S, S4 = S2·S2, a_i = c_2i + S·c_2i+1, b0 = a0 + S2·a1, b1 = a2 + S2·a3, q = b0 + S4·b1,

each product and sum rounded in `m` (no FMA), at a binary64 `S̃` within `eS` of a real `S ∈ [s0, s1]`.
After `S` the chain has 4 dependent operations where Horner's scheme has 14.

The analysis runs on triples `⟨lo, hi, E⟩` (`ScpAV`): a computed `t` and a real `T ∈ [lo, hi]` with
`|t - T| ≤ E`. A product or sum of two such values is again one (`scpAV_mul`, `scpAV_add`): its
interval from the operands', its error

    D = E_a·(M_b + E_b) + M_a·E_b   (product; M = max(|lo|, |hi|)),   D = E_a + E_b   (sum),
    E = D + 2u·(M + D) + 2·2^-200,

since every rounding in any mode is within `2u·|z| + 2η` of its argument `z`
(`Mathri.F64.roundAtM_err`), `η ≤ 2^-200`. `scpEstChk` composes them as the scheme does, in
rational arithmetic, and `scpEst_spec` proves it sound.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Ker
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- Estrin's scheme in `S` in the mode `m` on 8 coefficients (see the header); `0` otherwise. -/
def scpEstM (m : Mode) (S : Binary64) : List Binary64 → Binary64
  | [c0, c1, c2, c3, c4, c5, c6, c7] =>
    let S2 := ExecFloat.Binary.mul S S m
    let S4 := ExecFloat.Binary.mul S2 S2 m
    let a0 := ExecFloat.Binary.add c0 (ExecFloat.Binary.mul S c1 m) m
    let a1 := ExecFloat.Binary.add c2 (ExecFloat.Binary.mul S c3 m) m
    let a2 := ExecFloat.Binary.add c4 (ExecFloat.Binary.mul S c5 m) m
    let a3 := ExecFloat.Binary.add c6 (ExecFloat.Binary.mul S c7 m) m
    let b0 := ExecFloat.Binary.add a0 (ExecFloat.Binary.mul S2 a1 m) m
    let b1 := ExecFloat.Binary.add a2 (ExecFloat.Binary.mul S2 a3 m) m
    ExecFloat.Binary.add b0 (ExecFloat.Binary.mul S4 b1 m) m
  | _ => ExecFloat.Binary.ofNatBits 0

/-- An interval `[lo, hi]` of a real value and a bound `E` on the error of its computed value. -/
structure ScpAV where
  lo : ℚ
  hi : ℚ
  E : ℚ

/-- `max(|lo|, |hi|)`. -/
def ScpAV.M (a : ScpAV) : ℚ := max |a.lo| |a.hi|

/-- A constant, exact. -/
def scpAVc (c : ℚ) : ScpAV := ⟨c, c, 0⟩

/-- The interval of a product: the extremes of the products of the ends. -/
def scpLo (a b : ScpAV) : ℚ := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))

def scpHi (a b : ScpAV) : ℚ := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))

/-- The error of the exact product of the computed values. -/
def scpMulD (a b : ScpAV) : ℚ := a.E * (b.M + b.E) + a.M * b.E

/-- The rounded product. -/
def scpAVmul (a b : ScpAV) : ScpAV :=
  ⟨scpLo a b, scpHi a b,
    scpMulD a b + scpE * (max |scpLo a b| |scpHi a b| + scpMulD a b) + scpEta2⟩

/-- The product stays below `2^60`. -/
def scpAVmulOK (a b : ScpAV) : Bool := decide (max |scpLo a b| |scpHi a b| + scpMulD a b ≤ 2 ^ 60)

/-- The rounded sum. -/
def scpAVadd (a b : ScpAV) : ScpAV :=
  ⟨a.lo + b.lo, a.hi + b.hi,
    (a.E + b.E) + scpE * (max |a.lo + b.lo| |a.hi + b.hi| + (a.E + b.E)) + scpEta2⟩

/-- The sum stays below `2^60`. -/
def scpAVaddOK (a b : ScpAV) : Bool := decide (max |a.lo + b.lo| |a.hi + b.hi| + (a.E + b.E) ≤ 2 ^ 60)

/-- The computed `t` and the real `T` as `a` says. -/
def ScpAVR (a : ScpAV) (t : Binary64) (T : ℝ) : Prop :=
  Fin64 t ∧ (a.lo : ℝ) ≤ T ∧ T ≤ a.hi ∧ |val t - T| ≤ a.E

private theorem le60 {x : ℝ} (h : x ≤ 2 ^ 60) : x ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    rw [show (2 : ℝ) ^ 60 = 2 ^ (60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem abs_le_M {a : ScpAV} {T : ℝ} (h1 : (a.lo : ℝ) ≤ T) (h2 : T ≤ a.hi) :
    |T| ≤ ((a.M : ℚ) : ℝ) := by
  rw [ScpAV.M]; push_cast
  rw [abs_le]
  constructor
  · have := neg_abs_le (a.lo : ℝ); have := le_max_left |(a.lo : ℝ)| |(a.hi : ℝ)|
    linarith only [this, h1, neg_abs_le (a.lo : ℝ)]
  · have := le_abs_self (a.hi : ℝ); have := le_max_right |(a.lo : ℝ)| |(a.hi : ℝ)|
    linarith only [this, h2, le_abs_self (a.hi : ℝ)]

/-- `x·k` for `x ∈ [a, b]` lies between `a·k` and `b·k`. -/
private theorem mul_btw {a b x k : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a * k) (b * k) ≤ x * k ∧ x * k ≤ max (a * k) (b * k) := by
  rcases le_total 0 k with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb h),
      (mul_le_mul_of_nonpos_right ha h).trans (le_max_left _ _)⟩

private theorem mul_mem4 {a b : ScpAV} {T S : ℝ} (h1 : (a.lo : ℝ) ≤ T) (h2 : T ≤ a.hi)
    (h3 : (b.lo : ℝ) ≤ S) (h4 : S ≤ b.hi) :
    ((scpLo a b : ℚ) : ℝ) ≤ T * S ∧ T * S ≤ ((scpHi a b : ℚ) : ℝ) := by
  obtain ⟨k1, k2⟩ := mul_btw (k := S) h1 h2
  obtain ⟨l1, l2⟩ := mul_btw (k := (a.lo : ℝ)) h3 h4
  obtain ⟨m1, m2⟩ := mul_btw (k := (a.hi : ℝ)) h3 h4
  rw [mul_comm (b.lo : ℝ) (a.lo : ℝ), mul_comm (b.hi : ℝ) (a.lo : ℝ), mul_comm S] at l1 l2
  rw [mul_comm (b.lo : ℝ) (a.hi : ℝ), mul_comm (b.hi : ℝ) (a.hi : ℝ), mul_comm S] at m1 m2
  simp only [scpLo, scpHi]; push_cast
  constructor
  · refine le_trans ?_ k1
    rcases min_choice ((a.lo : ℝ) * S) ((a.hi : ℝ) * S) with h | h <;> rw [h]
    · exact (min_le_left _ _).trans l1
    · exact (min_le_right _ _).trans m1
  · refine k2.trans ?_
    rcases max_choice ((a.lo : ℝ) * S) ((a.hi : ℝ) * S) with h | h <;> rw [h]
    · exact l2.trans (le_max_left _ _)
    · exact m2.trans (le_max_right _ _)

private theorem M_nonneg (a : ScpAV) : (0 : ℝ) ≤ ((a.M : ℚ) : ℝ) := by
  rw [ScpAV.M]; push_cast; exact (abs_nonneg _).trans (le_max_left _ _)

/-- `|z| ≤ max |lo| |hi|` for `z ∈ [lo, hi]`. -/
private theorem abs_le_max' {lo hi z : ℝ} (h1 : lo ≤ z) (h2 : z ≤ hi) : |z| ≤ max |lo| |hi| := by
  rw [abs_le]
  constructor
  · linarith only [h1, neg_abs_le lo, le_max_left |lo| |hi|]
  · linarith only [h2, le_abs_self hi, le_max_right |lo| |hi|]

/-- One rounding: from `|z̃ - Z| ≤ D`, `Z ∈ [lo, hi]`, to the rounded `z̃`. -/
private theorem round_step {r z Z D lo hi : ℝ} (hr : |r - z| ≤ 2 * u * |z| + 2 * η)
    (hz : |z - Z| ≤ D) (h1 : lo ≤ Z) (h2 : Z ≤ hi) :
    |r - Z| ≤ D + ((scpE : ℚ) : ℝ) * (max |lo| |hi| + D) + ((scpEta2 : ℚ) : ℝ) := by
  have hu := two_u
  have hη := two_eta
  have hZ := abs_le_max' h1 h2
  have hzb : |z| ≤ max |lo| |hi| + D := by
    have := abs_le_of_sub hz; linarith only [this, hZ]
  have he : 2 * u * |z| ≤ ((scpE : ℚ) : ℝ) * (max |lo| |hi| + D) := by
    rw [hu]; exact mul_le_mul_of_nonneg_left hzb (by rw [scpE]; positivity)
  have e : r - Z = (r - z) + (z - Z) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith only [hr, hz, he, hη])

theorem scpAV_c {w : Binary64} {c : ℚ} (hw : Fin64 w) (hv : val w = c) :
    ScpAVR (scpAVc c) w c :=
  ⟨hw, le_rfl, le_rfl, by simp [scpAVc, hv]⟩

theorem scpAV_mul (m : Mode) {a b : ScpAV} {t s : Binary64} {T S : ℝ} (ha : ScpAVR a t T)
    (hb : ScpAVR b s S) (hok : scpAVmulOK a b = true) :
    ScpAVR (scpAVmul a b) (ExecFloat.Binary.mul t s m) (T * S) := by
  obtain ⟨hat, ha1, ha2, haE⟩ := ha
  obtain ⟨hbt, hb1, hb2, hbE⟩ := hb
  obtain ⟨hl, hh⟩ := mul_mem4 ha1 ha2 hb1 hb2
  have hTM := abs_le_M ha1 ha2
  have hSM := abs_le_M hb1 hb2
  have hsb : |val s| ≤ ((b.M : ℚ) : ℝ) + b.E := by
    have := abs_le_of_sub hbE; linarith only [this, hSM]
  have haE0 : (0 : ℝ) ≤ a.E := (abs_nonneg _).trans haE
  have hD : |val t * val s - T * S| ≤ ((scpMulD a b : ℚ) : ℝ) := by
    have e : val t * val s - T * S = (val t - T) * val s + T * (val s - S) := by ring
    rw [e, scpMulD]; push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul haE hsb (abs_nonneg _) haE0
    · rw [abs_mul]; exact mul_le_mul hTM hbE (abs_nonneg _) (M_nonneg a)
  have hP : |val t * val s| ≤ 2 ^ 60 := by
    have h60 : max |((scpLo a b : ℚ) : ℝ)| |((scpHi a b : ℚ) : ℝ)| + ((scpMulD a b : ℚ) : ℝ) ≤
        2 ^ 60 := by
      have := of_decide_eq_true hok; exact_mod_cast this
    have := abs_le_of_sub hD
    have := abs_le_max' hl hh
    linarith
  obtain ⟨hf, he⟩ := mulM_err m hat hbt (le60 hP)
  refine ⟨hf, hl, hh, ?_⟩
  have := round_step he hD hl hh
  simp only [scpAVmul]; push_cast at this ⊢; exact this

theorem scpAV_add (m : Mode) {a b : ScpAV} {t s : Binary64} {T S : ℝ} (ha : ScpAVR a t T)
    (hb : ScpAVR b s S) (hok : scpAVaddOK a b = true) :
    ScpAVR (scpAVadd a b) (ExecFloat.Binary.add t s m) (T + S) := by
  obtain ⟨hat, ha1, ha2, haE⟩ := ha
  obtain ⟨hbt, hb1, hb2, hbE⟩ := hb
  have hl : (((a.lo + b.lo : ℚ)) : ℝ) ≤ T + S := by push_cast; linarith only [ha1, hb1]
  have hh : T + S ≤ (((a.hi + b.hi : ℚ)) : ℝ) := by push_cast; linarith only [ha2, hb2]
  have hD : |val t + val s - (T + S)| ≤ (((a.E + b.E : ℚ)) : ℝ) := by
    have e : val t + val s - (T + S) = (val t - T) + (val s - S) := by ring
    rw [e]; push_cast; exact (abs_add_le _ _).trans (add_le_add haE hbE)
  have hP : |val t + val s| ≤ 2 ^ 60 := by
    have h60 : max |(((a.lo + b.lo : ℚ)) : ℝ)| |(((a.hi + b.hi : ℚ)) : ℝ)| +
        (((a.E + b.E : ℚ)) : ℝ) ≤ 2 ^ 60 := by
      have := of_decide_eq_true hok; exact_mod_cast this
    have := abs_le_of_sub hD
    have := abs_le_max' hl hh
    linarith
  obtain ⟨hf, he⟩ := addM_err m hat hbt (le60 hP)
  refine ⟨hf, hl, hh, ?_⟩
  have := round_step he hD hl hh
  simp only [scpAVadd]; push_cast at this ⊢; exact this

/-- The analysis of Estrin's scheme on `S ∈ [s0, s1]`: the triple of `q` and `ok`, when every
intermediate value stays below `2^60`. -/
def scpEstChk (s0 s1 : ℚ) : List ℚ → ℚ × ℚ × ℚ × Bool
  | [c0, c1, c2, c3, c4, c5, c6, c7] =>
    let S : ScpAV := ⟨s0, s1, scpES s1⟩
    let S2 := scpAVmul S S
    let S4 := scpAVmul S2 S2
    let p0 := scpAVmul S (scpAVc c1)
    let p1 := scpAVmul S (scpAVc c3)
    let p2 := scpAVmul S (scpAVc c5)
    let p3 := scpAVmul S (scpAVc c7)
    let a0 := scpAVadd (scpAVc c0) p0
    let a1 := scpAVadd (scpAVc c2) p1
    let a2 := scpAVadd (scpAVc c4) p2
    let a3 := scpAVadd (scpAVc c6) p3
    let r0 := scpAVmul S2 a1
    let r1 := scpAVmul S2 a3
    let b0 := scpAVadd a0 r0
    let b1 := scpAVadd a2 r1
    let r2 := scpAVmul S4 b1
    let q := scpAVadd b0 r2
    (q.lo, q.hi, q.E,
      scpAVmulOK S S && scpAVmulOK S2 S2 && scpAVmulOK S (scpAVc c1) &&
      scpAVmulOK S (scpAVc c3) && scpAVmulOK S (scpAVc c5) && scpAVmulOK S (scpAVc c7) &&
      scpAVaddOK (scpAVc c0) p0 && scpAVaddOK (scpAVc c2) p1 && scpAVaddOK (scpAVc c4) p2 &&
      scpAVaddOK (scpAVc c6) p3 && scpAVmulOK S2 a1 && scpAVmulOK S2 a3 && scpAVaddOK a0 r0 &&
      scpAVaddOK a2 r1 && scpAVmulOK S4 b1 && scpAVaddOK b0 r2)
  | _ => (0, 0, 0, false)

private theorem scpEstChk_len {s0 s1 : ℚ} {cs : List ℚ} (h : (scpEstChk s0 s1 cs).2.2.2 = true) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7, cs = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, cs⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [scpEstChk] at h ⊢

/-- **Estrin's scheme in any mode**: the analysis `scpEstChk` is sound. -/
theorem scpEst_spec (m : Mode) {s0 s1 : ℚ} {S : ℝ} (hS0 : (s0 : ℝ) ≤ S)
    (hS1 : S ≤ s1) {St : Binary64} (hSt : Fin64 St)
    (hSe : |val St - S| ≤ ((scpES s1 : ℚ) : ℝ)) (ws : List Binary64) (cs : List ℚ)
    (hf : List.Forall₂ (fun (w : Binary64) (c : ℚ) => Fin64 w ∧ val w = (c : ℝ)) ws cs)
    (hok : (scpEstChk s0 s1 cs).2.2.2 = true) :
    Fin64 (scpEstM m St ws) ∧
      (((scpEstChk s0 s1 cs).1 : ℚ) : ℝ) ≤ scpHornR S (cs.map (fun c : ℚ => (c : ℝ))) ∧
      scpHornR S (cs.map (fun c : ℚ => (c : ℝ))) ≤ (((scpEstChk s0 s1 cs).2.1 : ℚ) : ℝ) ∧
      |val (scpEstM m St ws) - scpHornR S (cs.map (fun c : ℚ => (c : ℝ)))| ≤
        (((scpEstChk s0 s1 cs).2.2.1 : ℚ) : ℝ) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := scpEstChk_len hok
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, ws⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, List.forall₂_nil_right_iff,
      reduceCtorEq, and_false] at hf
  · simp only [and_true] at hf
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hf
    simp only [scpEstChk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩,
      k14⟩, k15⟩, k16⟩ := hok
    have hS : ScpAVR ⟨s0, s1, scpES s1⟩ St S := ⟨hSt, hS0, hS1, hSe⟩
    have hS2 := scpAV_mul m hS hS k1
    have hS4 := scpAV_mul m hS2 hS2 k2
    have a0 := scpAV_add m (scpAV_c h0.1 h0.2) (scpAV_mul m hS (scpAV_c h1.1 h1.2) k3) k7
    have a1 := scpAV_add m (scpAV_c h2.1 h2.2) (scpAV_mul m hS (scpAV_c h3.1 h3.2) k4) k8
    have a2 := scpAV_add m (scpAV_c h4.1 h4.2) (scpAV_mul m hS (scpAV_c h5.1 h5.2) k5) k9
    have a3 := scpAV_add m (scpAV_c h6.1 h6.2) (scpAV_mul m hS (scpAV_c h7.1 h7.2) k6) k10
    have b0 := scpAV_add m a0 (scpAV_mul m hS2 a1 k11) k13
    have b1 := scpAV_add m a2 (scpAV_mul m hS2 a3 k12) k14
    have q := scpAV_add m b0 (scpAV_mul m hS4 b1 k15) k16
    have e : scpHornR S ([c0, c1, c2, c3, c4, c5, c6, c7].map (fun c : ℚ => (c : ℝ))) =
        ((c0 : ℝ) + S * c1 + S * S * ((c2 : ℝ) + S * c3)) +
          S * S * (S * S) * (((c4 : ℝ) + S * c5) + S * S * ((c6 : ℝ) + S * c7)) := by
      simp only [List.map_cons, List.map_nil, scpHornR]; ring
    rw [e]
    exact q
