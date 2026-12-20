/-
The cells of the binary64 `lgamma` around the zeros of `log |Γ|` (`1`, `2` and the negative ones),
as certificates checked on rationals (`ZCert.ok`):

    |log |Γ(c + h)| - log |Γ(c)| - P(S·h)| ≤ E1·|h|,   |P(S·h)| ≥ M·|h|,   |log |Γ(c)|| ≤ Kb

on `|h| ≤ R`, where `c = ch + cl` (two binary64 words) lies next to the zero, `S = 2^s`, and
`P(u) = a1·u + u²·Q(u)` is the program's polynomial (`a1 = a1h + a1l`, `Q` of binary64
coefficients). The Taylor model is `Mathri.Real.zTM` (relative to `h`); `log |Γ(c)|` comes from
FloatLib's enclosure at the rational `c`.
-/
module

public import Mathri.Real.LogGammaTM1
public import Mathri.Lgamma.Spec
public import Mathri.Tgamma.F64.Cell
public import FloatLib.Numerics.Enclosure.Special.Gamma

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real FloatLib.Numerics
open Mathri.Erf (dq isFinW)
open Mathri.Tgamma (pscale pv_pscale)

/-- A zero cell: the words of `c`, the radius `R`, the scale `2^s`, the parameters of the Taylor
model (`m`, `N`, `n`, `K`, `N'`) and of the enclosure of `log |Γ(c)|` (`p`), and the program's
words `a1h, a1l, q₀, …`. -/
structure ZCert where
  ch : ℕ
  cl : ℕ
  R : ℚ
  s : ℕ
  m : ℕ
  N : ℕ
  n : ℕ
  K : ℕ
  N' : ℕ
  p : ℕ
  ws : List ℕ
  /-- The words of the radius `ρ` of the cell (`|x - ch| ≤ ρ`) and of `≈ log |Γ(c)|`. -/
  rw : ℕ
  kw : ℕ
  /-- The binade `2^e ≤ |ch| < 2^(e+1)` and the least `|x - c|` for a binary64 `x ≠ c`. -/
  e : ℤ
  dm : ℚ
  /-- The bounds the certificate checks: `E1 ≤ e1b`, `Kb ≤ kbb`, `mb ≤ M`, `|kw - lo|, |kw - hi| ≤ ekb`. -/
  e1b : ℚ
  kbb : ℚ
  mb : ℚ
  ekb : ℚ

namespace ZCert

def c (z : ZCert) : ℚ := dq z.ch + dq z.cl
def S (z : ZCert) : ℚ := 2 ^ z.s
def a1 (z : ZCert) : ℚ := dq (z.ws.getD 0 0) + dq (z.ws.getD 1 0)
def qs (z : ZCert) : List ℚ := (z.ws.drop 2).map dq
/-- `P(u) = a1·u + u²·Q(u)`. -/
def P (z : ZCert) : List ℚ := 0 :: z.a1 :: z.qs
/-- The Taylor model in `h`. -/
def T (z : ZCert) : TMod :=
  if h : 0 < z.c + z.m then zTM z.c z.R z.m h z.N z.n z.K z.N' else ⟨[], 0⟩
/-- `T - P(S·)`, whose constant term must vanish. -/
def D (z : ZCert) : List ℚ := padd z.T.p (psmul (-1) (pscale z.P z.S))
def E1 (z : ZCert) : ℚ := z.T.e + pabs z.D.tail z.R
/-- The lower bound of `|P(S·h)|/|h|`. -/
def M (z : ZCert) : ℚ := z.S * (|z.a1| - z.S * z.R * pabs z.qs (z.S * z.R))
def I (z : ZCert) : RationalInterval := Enclosure.lgamma z.c z.p
def Kb (z : ZCert) : ℚ := max |z.I.lo| |z.I.hi|

def ok (z : ZCert) : Bool :=
  z.ws.all isFinW && isFinW z.ch && isFinW z.cl && decide (2 ≤ z.ws.length) &&
    decide (0 ≤ z.R) && decide (0 < z.c + z.m) && decide (z.R < z.c + z.m) &&
    (List.range z.m).all (fun j => decide (z.R < |z.c + j|)) &&
    decide (z.D.headI = 0) && decide (0 < z.c ∨ z.c.den ≠ 1)

/-- The check of the certificate: `ok` and the bounds. -/
def cok (z : ZCert) : Bool :=
  z.ok && decide (z.E1 ≤ z.e1b) && decide (z.Kb ≤ z.kbb) && decide (z.mb ≤ z.M) &&
    decide (|dq z.kw - z.I.lo| ≤ z.ekb) && decide (|dq z.kw - z.I.hi| ≤ z.ekb)

/-- The value: `|log |Γ(c)|| ≤ Kb`. -/
theorem kb_spec (z : ZCert) (hok : z.ok = true) : |lgam z.c| ≤ z.Kb := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hpole : ∀ m : ℕ, z.c ≠ -(m : ℚ) := by
    intro m e
    rcases hok.2 with h | h
    · have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith
    · apply h; rw [e]; simp
  obtain ⟨h1, h2⟩ := (Enclosure.lgamma_spec hpole z.p).1
  rw [lgamma_eq_log_abs] at h1 h2
  have a := le_max_left |(Enclosure.lgamma z.c z.p).lo| |(Enclosure.lgamma z.c z.p).hi|
  have b := le_max_right |(Enclosure.lgamma z.c z.p).lo| |(Enclosure.lgamma z.c z.p).hi|
  have a' := neg_abs_le (Enclosure.lgamma z.c z.p).lo
  have b' := le_abs_self (Enclosure.lgamma z.c z.p).hi
  have r1 : -z.Kb ≤ (Enclosure.lgamma z.c z.p).lo := by unfold Kb I; linarith
  have r2 : (Enclosure.lgamma z.c z.p).hi ≤ z.Kb := by unfold Kb I; linarith
  have r1' : -(z.Kb : ℝ) ≤ ((Enclosure.lgamma z.c z.p).lo : ℝ) := by exact_mod_cast r1
  have r2' : ((Enclosure.lgamma z.c z.p).hi : ℝ) ≤ z.Kb := by exact_mod_cast r2
  unfold lgam
  rw [abs_le]; constructor <;> linarith

/-- **The Taylor model of a zero cell.** -/
theorem tm_spec (z : ZCert) (hok : z.ok = true) {h : ℝ} (hh : |h| ≤ z.R) :
    |lgam (z.c + h) - lgam z.c - pv z.P (z.S * h)| ≤ z.E1 * |h| := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hR0⟩, hcm⟩, hRm⟩, hj⟩, hD⟩, -⟩ := hok
  have hT := tm1_zTM hcm hR0 hRm (fun j hj' => of_decide_eq_true (hj j hj')) z.N z.n z.K z.N' h hh
  have hTd : z.T = zTM z.c z.R z.m hcm z.N z.n z.K z.N' := by simp [T, hcm]
  rw [← hTd] at hT
  have hpv : pv z.D h = pv z.T.p h - pv z.P (z.S * h) := by
    rw [D, pv_padd, pv_psmul, pv_pscale]; push_cast; ring
  have hD0 : pv z.D h = h * pv z.D.tail h := by
    cases hd : z.D with
    | nil => simp
    | cons a t => rw [hd] at hD; simp only [List.headI] at hD; simp [hD]
  have hb := abs_pv_le hh z.D.tail
  have e : lgam (z.c + h) - lgam z.c - pv z.P (z.S * h) =
      (Real.log |Real.Gamma (z.c + h)| - Real.log |Real.Gamma z.c| - pv z.T.p h) + pv z.D h := by
    rw [hpv]; unfold lgam; ring
  rw [e, hD0]
  have a1 := abs_add_le (Real.log |Real.Gamma (z.c + h)| - Real.log |Real.Gamma z.c| - pv z.T.p h)
    (h * pv z.D.tail h)
  rw [abs_mul] at a1
  have := mul_le_mul_of_nonneg_left hb (abs_nonneg h)
  unfold E1; push_cast
  simp only at hT
  linarith

/-- **The lower bound** `|P(S·h)| ≥ M·|h|`. -/
theorem m_spec (z : ZCert) {h : ℝ} (hh : |h| ≤ z.R) : z.M * |h| ≤ |pv z.P (z.S * h)| := by
  have hS : (0 : ℝ) < z.S := by unfold S; push_cast; positivity
  have hSR : |(z.S : ℝ) * h| ≤ ((z.S * z.R : ℚ) : ℝ) := by
    rw [abs_mul, abs_of_pos hS]; push_cast; exact mul_le_mul_of_nonneg_left hh hS.le
  have hq := abs_pv_le hSR z.qs
  have e : pv z.P (z.S * h) = z.S * h * (z.a1 + z.S * h * pv z.qs (z.S * h)) := by
    simp [P, pv_cons]
  rw [e, abs_mul]
  have h1 : |(z.a1 : ℝ)| - (z.S * z.R : ℚ) * (pabs z.qs (z.S * z.R) : ℚ) ≤
      |(z.a1 : ℝ) + z.S * h * pv z.qs (z.S * h)| := by
    have := abs_sub_abs_le_abs_sub (z.a1 : ℝ) (-(z.S * h * pv z.qs (z.S * h)))
    rw [sub_neg_eq_add, abs_neg, abs_mul] at this
    have hR0 : (0 : ℝ) ≤ ((z.S * z.R : ℚ) : ℝ) := (abs_nonneg _).trans hSR
    have h2 : |(z.S : ℝ) * h| * |pv z.qs (z.S * h)| ≤ (z.S * z.R : ℚ) * (pabs z.qs (z.S * z.R) : ℚ) :=
      mul_le_mul hSR hq (abs_nonneg _) hR0
    linarith
  rw [abs_mul, abs_of_pos hS]
  unfold M
  push_cast at h1 ⊢
  rcases le_or_gt 0 (|(z.a1 : ℝ)| - z.S * z.R * pabs z.qs (z.S * z.R)) with hm | hm
  · calc (z.S : ℝ) * (|(z.a1 : ℝ)| - z.S * z.R * pabs z.qs (z.S * z.R)) * |h|
        = z.S * |h| * (|(z.a1 : ℝ)| - z.S * z.R * pabs z.qs (z.S * z.R)) := by ring
      _ ≤ z.S * |h| * |(z.a1 : ℝ) + z.S * h * pv z.qs (z.S * h)| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  · have : (z.S : ℝ) * (|(z.a1 : ℝ)| - z.S * z.R * pabs z.qs (z.S * z.R)) * |h| ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hS.le hm.le) (abs_nonneg h)
    exact this.trans (by positivity)

/-- **The constant**: `|kw - log |Γ(c)|| ≤ ekb`. -/
theorem ek_spec (z : ZCert) (hok : z.ok = true) (h1 : |dq z.kw - z.I.lo| ≤ z.ekb)
    (h2 : |dq z.kw - z.I.hi| ≤ z.ekb) : |(dq z.kw : ℝ) - lgam z.c| ≤ z.ekb := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hpole : ∀ m : ℕ, z.c ≠ -(m : ℚ) := by
    intro m e
    rcases hok.2 with h | h
    · have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith
    · apply h; rw [e]; simp
  obtain ⟨i1, i2⟩ := (Enclosure.lgamma_spec hpole z.p).1
  rw [lgamma_eq_log_abs] at i1 i2
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have b1 : ((dq z.kw - z.I.lo : ℚ) : ℝ) ≤ z.ekb := by exact_mod_cast a1.2
  have b2 : ((-z.ekb : ℚ) : ℝ) ≤ dq z.kw - z.I.hi := by exact_mod_cast a2.1
  push_cast at b1 b2
  unfold I at b1 b2
  unfold lgam
  rw [abs_le]; constructor <;> linarith

theorem cok_spec (z : ZCert) (h : z.cok = true) :
    z.ok = true ∧ z.E1 ≤ z.e1b ∧ z.Kb ≤ z.kbb ∧ z.mb ≤ z.M ∧
      |(dq z.kw : ℝ) - lgam z.c| ≤ z.ekb := by
  simp only [cok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h0, h1, h2, h3, ek_spec z h0 h4 h5⟩

end ZCert

end Mathri.Lgamma
