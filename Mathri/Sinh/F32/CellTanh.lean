/-
The parts of `Mathri.Sinh.Cell` that know `tanh`: Taylor's bounds of `e^(-2t)` for the cells with
`e^(-2A)` (`tay_bound`), and the cells of `S = A²` below `A = 1/8`, against `tanh_poly`
(`sCells_tanh`).
-/
module

public import Mathri.Sinh.F32.Cell

@[expose] public section

namespace Mathri.Sinh.Cell

open Mathri.Sinh

/-! ## `e^(-2t)` for `|t| ≤ 1/16` -/

/-- Taylor's polynomial of `e^(-2t)` to degree 9. -/
def tay : List ℚ := [1, -2, 2, -4/3, 2/3, -4/15, 4/45, -8/315, 2/315, -4/2835]
def tayL : List ℚ := padd tay [-1 / 2 ^ 50]
def tayU : List ℚ := padd tay [1 / 2 ^ 50]

theorem tay_bound {h : ℚ} (hh : (h : ℝ) ≤ 1 / 16) (t : ℝ) (ht : |t| ≤ h) :
    hb tayL t ≤ Real.exp (-2 * t) ∧ Real.exp (-2 * t) ≤ hb tayU t := by
  have hx : |(-2 * t)| ≤ 1 / 8 := by
    rw [abs_mul]; norm_num; linarith only [ht, hh]
  have hb' := Real.exp_bound (x := -2 * t) (by linarith only [hx]) (n := 10) (by norm_num)
  have e : ∑ i ∈ Finset.range 10, (-2 * t) ^ i / (Nat.factorial i) = hb tay t := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, tay, hb, Nat.factorial]
    push_cast; ring
  rw [e] at hb'
  have hp : |(-2 * t)| ^ 10 ≤ (1 / 8) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hx 10
  have hr : |(-2 * t)| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ 1 / 2 ^ 50 := by
    have : ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) = 11 / 36288000 := by
      simp [Nat.factorial]; norm_num
    rw [this]
    calc |(-2 * t)| ^ 10 * (11 / 36288000) ≤ (1 / 8) ^ 10 * (11 / 36288000) :=
          mul_le_mul_of_nonneg_right hp (by norm_num)
      _ ≤ 1 / 2 ^ 50 := by norm_num
  have k := abs_le.1 (hb'.trans hr)
  simp only [tayL, tayU, hb_padd, hb_cons, hb_nil]
  push_cast
  constructor <;> linarith only [k.1, k.2]

/-! ## Cells of `S = A²` -/

/-- The check `|P - Q·T| ≤ Kp·Q` on `|S - sc| ≤ h`. -/
def sCellOK (P Q T : List ℚ) (Kp sc h : ℚ) : Bool :=
  let G := pshift sc (padd P (pscale (-1) (pmul Q T)))
  let Qc := pshift sc Q
  decide (0 < loB Qc h) && decide (upB (padd G (pscale (-Kp) Qc)) h ≤ 0) &&
    decide (0 ≤ loB (padd G (pscale Kp Qc)) h)

def sCellsOK (P Q T : List ℚ) (Kp h : ℚ) : ℕ → ℚ → Bool
  | 0, _ => true
  | n + 1, sc => sCellOK P Q T Kp sc h && sCellsOK P Q T Kp h n (sc + 2 * h)

theorem sCell_sound {P Q T : List ℚ} {Kp sc h : ℚ} (hok : sCellOK P Q T Kp sc h = true)
    {S : ℝ} (hS : |S - sc| ≤ h) :
    0 < hb Q S ∧ |hb P S - hb Q S * hb T S| ≤ Kp * hb Q S := by
  simp only [sCellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hQ, hu⟩, hl⟩ := hok
  have sh : ∀ p : List ℚ, hb (pshift sc p) (S - sc) = hb p S := fun p => by
    rw [hb_pshift]; ring_nf
  have q := loB_le (pshift sc Q) hS
  have u := le_upB (padd (pshift sc (padd P (pscale (-1) (pmul Q T))))
    (pscale (-Kp) (pshift sc Q))) hS
  have l := loB_le (padd (pshift sc (padd P (pscale (-1) (pmul Q T))))
    (pscale Kp (pshift sc Q))) hS
  simp only [hb_padd, hb_pscale, hb_pmul, sh] at q u l
  push_cast at q u l
  have hQr : (0 : ℝ) < loB (pshift sc Q) h := by exact_mod_cast hQ
  have hur : (upB (padd (pshift sc (padd P (pscale (-1) (pmul Q T))))
    (pscale (-Kp) (pshift sc Q))) h : ℝ) ≤ 0 := by exact_mod_cast hu
  have hlr : (0 : ℝ) ≤ loB (padd (pshift sc (padd P (pscale (-1) (pmul Q T))))
    (pscale Kp (pshift sc Q))) h := by exact_mod_cast hl
  refine ⟨by linarith only [q, hQr], ?_⟩
  rw [abs_le]; constructor <;> linarith only [u, l, hur, hlr]

theorem sCells_sound {P Q T : List ℚ} {Kp h : ℚ} :
    ∀ (n : ℕ) (sc : ℚ), sCellsOK P Q T Kp h (n + 1) sc = true →
      ∀ S : ℝ, sc - h ≤ S → S ≤ sc + h + 2 * h * n →
        0 < hb Q S ∧ |hb P S - hb Q S * hb T S| ≤ Kp * hb Q S := by
  intro n
  induction n with
  | zero =>
    intro sc hok S h1 h2
    rw [sCellsOK, Bool.and_eq_true] at hok
    push_cast at h2
    exact sCell_sound hok.1 (by rw [abs_le]; constructor <;> linarith only [h1, h2])
  | succ n ih =>
    intro sc hok S h1 h2
    rw [sCellsOK, Bool.and_eq_true] at hok
    rcases le_or_gt S (sc + h) with hle | hgt
    · exact sCell_sound hok.1 (by rw [abs_le]; constructor <;> linarith only [h1, hle])
    · refine ih (sc + 2 * h) hok.2 S ?_ ?_
      · push_cast; linarith only [hgt]
      · push_cast at h2 ⊢; linarith only [h2]

/-- The coefficients of `Mathri.Sinh.thP`. -/
def thPL : List ℚ :=
  [-6004799503160661 / 2 ^ 54, 4803839602528529 / 2 ^ 55, -1944411267690119 / 2 ^ 55,
    3151725453510781 / 2 ^ 57, -5109307421409853 / 2 ^ 59, 258840103791599 / 2 ^ 56,
    -6713851087910371 / 2 ^ 62]

theorem hb_thPL (s : ℝ) : hb (1 :: thPL) s = 1 + s * thP s := by
  simp only [thPL, hb, thP]; push_cast; ring

/-- **Below `1/8`**: `A·P(A²)/Q(A²)` within `Ka·tanh A` of `tanh A`. -/
theorem sCells_tanh {ps qs : List ℚ} {Kp Ka h sc : ℚ} (n : ℕ)
    (hok : sCellsOK (1 :: ps) (1 :: qs) (1 :: thPL) Kp h (n + 1) sc = true)
    (hlo : (sc : ℝ) - h ≤ 0) (hhi : (1 : ℝ) / 64 ≤ sc + h + 2 * h * n)
    (hK : (Kp : ℝ) + 1 / 2 ^ 58 ≤ Ka * (127 / 128)) {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1 / 8) :
    0 < hb (peven (1 :: qs)) A ∧
      |hb (0 :: peven (1 :: ps)) A / hb (peven (1 :: qs)) A - thX A| ≤ Ka * thX A := by
  have hS1 : A ^ 2 ≤ 1 / 64 := by nlinarith only [h0, h1]
  obtain ⟨hQ, hPQ⟩ := sCells_sound n sc hok (A ^ 2) (by linarith only [hlo, sq_nonneg A])
    (by linarith only [hhi, hS1])
  rw [hb_thPL] at hPQ
  rw [hb_cons, hb_peven, hb_peven]
  push_cast
  refine ⟨hQ, ?_⟩
  rw [thX_eq, zero_add]
  set P := hb (1 :: ps) (A ^ 2)
  set Q := hb (1 :: qs) (A ^ 2)
  have hT := tanh_poly h0 h1
  have ht := tanh_tiny (x := A) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at ht
  have hA3 : A ^ 3 / 2 ≤ A * (1 / 128) := by
    have : A ^ 3 = A * A ^ 2 := by ring
    rw [this]; nlinarith only [mul_le_mul_of_nonneg_left hS1 h0]
  have hTlo : A * (127 / 128) ≤ Real.tanh A := by
    have := abs_le.1 ht; linarith only [this.1, hA3]
  have hd : |P / Q - (1 + A ^ 2 * thP (A ^ 2))| ≤ (Kp : ℝ) := by
    rw [show P / Q - (1 + A ^ 2 * thP (A ^ 2)) = (P - Q * (1 + A ^ 2 * thP (A ^ 2))) / Q by
      field_simp, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    exact hPQ
  have hd' : |A * P / Q - A * (1 + A ^ 2 * thP (A ^ 2))| ≤ A * (Kp : ℝ) := by
    rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hd h0
  have k := abs_sub_le (A * P / Q) (A * (1 + A ^ 2 * thP (A ^ 2))) (Real.tanh A)
  rw [abs_sub_comm (A * (1 + A ^ 2 * thP (A ^ 2)))] at k
  have hKa : (0 : ℝ) ≤ Ka := by
    have : (0 : ℝ) ≤ Kp := (abs_nonneg _).trans hd
    linarith only [hK, this]
  have k2 : A * (Kp + 1 / 2 ^ 58) ≤ A * (Ka * (127 / 128)) := mul_le_mul_of_nonneg_left hK h0
  have k3 : Ka * (A * (127 / 128)) ≤ Ka * Real.tanh A := mul_le_mul_of_nonneg_left hTlo hKa
  linarith only [k, hd', hT, k2, k3]

end Mathri.Sinh.Cell
