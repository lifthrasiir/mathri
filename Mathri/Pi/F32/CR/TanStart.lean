/-
Where the regions of `Mathri.Pi.F32.CR.TanCert` start: the lanes of `Mathri.LaneGeo.RegionTn` run
along `x = π·(n0 + J)·2^-s`, from an enclosure of `2^S·tan(π·n0·2^-s)` (`tnStartQ`, through
`trigPiOK`) or of `2^S·π·n0·2^-s` (`tnStartL`), with the step `U = 2^L·π·2^-s` enclosed by
`piLoN`, `piHiN` (`geoOK`), or `U = 0` (a region of one lane).
-/
module

public import Mathri.F32.TanRegion
public import Mathri.Pi.F32.CR.PiEncReal

@[expose] public section

namespace Mathri.Pi.F32.CR

open Mathri.LaneGeo

/-- `t` encloses `2^S·tan(π·n·2^-s)`, from the enclosures `q` of `trigPiOK`. -/
def tnStartQ (C : TCfg) (G : TnCfg) (s n : ℕ) (q : RQ) (t : ℕ × ℕ) : Bool :=
  trigPiQ C.P s n q && Nat.blt 0 q.cLo && Nat.ble (t.1 * q.cHi) (q.sLo * 2 ^ tnS C G) &&
    Nat.ble (q.sHi * 2 ^ tnS C G) (t.2 * q.cLo)

/-- `t` encloses `2^S·π·n·2^-s`. -/
def tnStartL (C : TCfg) (G : TnCfg) (s n : ℕ) (t : ℕ × ℕ) : Bool :=
  Nat.ble (t.1 * 2 ^ (s + 230)) (n * piLoN * 2 ^ tnS C G) &&
    Nat.ble (n * piHiN * 2 ^ tnS C G) (t.2 * 2 ^ (s + 230))

/-- The step `2^L·π·2^-s`. -/
def geoOK (G : TnCfg) (s : ℕ) : Bool :=
  G.ul == piLoN && G.uh == piHiN && G.G + G.L == s + 230

private theorem pi_lo_hi : (piLoN : ℝ) / 2 ^ 230 ≤ Real.pi ∧ Real.pi ≤ piHiN / 2 ^ 230 := by
  rw [← piLo_eq, ← piHi_eq]
  exact ⟨Mathri.Real.piLo_lt.le, Mathri.Real.lt_piHi.le⟩

theorem uenc_of_geo {G : TnCfg} {s : ℕ} (h : geoOK G s = true) :
    UEnc G (2 ^ G.L * (Real.pi / 2 ^ s)) := by
  simp only [geoOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨p1, p2⟩ := pi_lo_hi
  have e : (2 : ℝ) ^ (s + 230) = 2 ^ G.G * 2 ^ G.L := by rw [← pow_add, h3]
  have e' : ∀ X : ℝ, X / 2 ^ G.G = 2 ^ G.L * (X / 2 ^ 230 / 2 ^ s) := by
    intro X; rw [div_div, ← pow_add, add_comm 230, e]; field_simp
  constructor
  · rw [h1, e']; gcongr
  · rw [h2, e']; gcongr

theorem uenc_zero {G : TnCfg} (h1 : G.ul = 0) : UEnc G (2 ^ G.L * 0) := by
  constructor
  · rw [h1]; simp
  · rw [mul_zero]; positivity

/-- **The start of a region of `tan`.** -/
theorem tnEnc_of_q {C : TCfg} {G : TnCfg} {s n : ℕ} {q : RQ} {t : ℕ × ℕ} (hlin : G.lin = false)
    (he : G.e0 ≤ C.P + (150 - C.E)) (h : tnStartQ C G s n q t = true) :
    TnEnc C G (Real.pi * (n / 2 ^ s)) t := by
  simp only [tnStartQ, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨hq, hc0⟩, h1⟩, h2⟩ := h
  obtain ⟨c1, c2, s1, s2, hθ⟩ := trigPiOK_sound hq
  simp only [pow_zero, mul_one, div_one] at c1 c2 s1 s2
  set θ := Real.pi * ((n : ℝ) / 2 ^ s)
  have hθ0 : 0 ≤ θ := by positivity
  have hP : (0 : ℝ) < 2 ^ C.P := by positivity
  have hcpos : 0 < Real.cos θ := by
    have : (0 : ℝ) < q.cLo := by exact_mod_cast hc0
    have := lt_of_lt_of_le this c1
    exact pos_of_mul_pos_right this hP.le
  have hθ2 : θ < Real.pi / 2 := by
    rcases lt_or_eq_of_le hθ with h | h
    · exact h
    · rw [h, Real.cos_pi_div_two] at hcpos; exact absurd hcpos (lt_irrefl 0)
  refine ⟨hθ0, fun _ => hθ2, ?_, ?_⟩ <;> rw [hlin]
  all_goals
    have hS := two_pow_tnS (C := C) (G := G) he
    simp only [fTn, Bool.false_eq_true, ↓reduceIte]
    rw [← mul_assoc, ← hS, Real.tan_eq_sin_div_cos]
  · have a : (t.1 : ℝ) * q.cHi ≤ q.sLo * 2 ^ tnS C G := by exact_mod_cast h1
    have hcH : (0 : ℝ) < q.cHi := lt_of_lt_of_le (mul_pos hP hcpos) c2
    rw [mul_div_assoc', le_div_iff₀ hcpos]
    have b1 : (t.1 : ℝ) * (2 ^ C.P * Real.cos θ) ≤ t.1 * q.cHi :=
      mul_le_mul_of_nonneg_left c2 (by positivity)
    have b2 : (q.sLo : ℝ) * 2 ^ tnS C G ≤ 2 ^ C.P * Real.sin θ * 2 ^ tnS C G :=
      mul_le_mul_of_nonneg_right s1 (by positivity)
    have : (t.1 : ℝ) * Real.cos θ * 2 ^ C.P ≤ 2 ^ tnS C G * Real.sin θ * 2 ^ C.P := by
      nlinarith only [b1, b2, a]
    exact le_of_mul_le_mul_right this hP
  · have a : (q.sHi : ℝ) * 2 ^ tnS C G ≤ t.2 * q.cLo := by exact_mod_cast h2
    rw [mul_div_assoc', div_le_iff₀ hcpos]
    have b1 : (t.2 : ℝ) * q.cLo ≤ t.2 * (2 ^ C.P * Real.cos θ) :=
      mul_le_mul_of_nonneg_left c1 (by positivity)
    have b2 : 2 ^ C.P * Real.sin θ * 2 ^ tnS C G ≤ (q.sHi : ℝ) * 2 ^ tnS C G :=
      mul_le_mul_of_nonneg_right s2 (by positivity)
    have : 2 ^ tnS C G * Real.sin θ * 2 ^ C.P ≤ (t.2 : ℝ) * Real.cos θ * 2 ^ C.P := by
      nlinarith only [b1, b2, a]
    exact le_of_mul_le_mul_right this hP

/-- **The start of a region of the identity.** -/
theorem tnEnc_of_l {C : TCfg} {G : TnCfg} {s n : ℕ} {t : ℕ × ℕ} (hlin : G.lin = true)
    (he : G.e0 ≤ C.P + (150 - C.E)) (h : tnStartL C G s n t = true) :
    TnEnc C G (Real.pi * (n / 2 ^ s)) t := by
  simp only [tnStartL, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨p1, p2⟩ := pi_lo_hi
  have hS := two_pow_tnS (C := C) (G := G) he
  refine ⟨by positivity, by simp [hlin], ?_, ?_⟩ <;>
    simp only [hlin, fTn, ↓reduceIte] <;> rw [← mul_assoc, ← hS]
  · have a : (t.1 : ℝ) * 2 ^ (s + 230) ≤ n * piLoN * 2 ^ tnS C G := by exact_mod_cast h1
    have e : (t.1 : ℝ) = t.1 * 2 ^ (s + 230) / (2 ^ s * 2 ^ 230) := by
      rw [pow_add]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : (n : ℝ) * piLoN * 2 ^ tnS C G ≤ 2 ^ tnS C G * (Real.pi * (n / 2 ^ s)) * (2 ^ s * 2 ^ 230) := by
      have := mul_le_mul_of_nonneg_left p1 (by positivity : (0 : ℝ) ≤ n * 2 ^ tnS C G)
      field_simp at this ⊢; linarith only [this]
    linarith only [a, this]
  · have a : (n : ℝ) * piHiN * 2 ^ tnS C G ≤ t.2 * 2 ^ (s + 230) := by exact_mod_cast h2
    have e : (t.2 : ℝ) = t.2 * 2 ^ (s + 230) / (2 ^ s * 2 ^ 230) := by
      rw [pow_add]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have : 2 ^ tnS C G * (Real.pi * (n / 2 ^ s)) * (2 ^ s * 2 ^ 230) ≤ (n : ℝ) * piHiN * 2 ^ tnS C G := by
      have := mul_le_mul_of_nonneg_left p2 (by positivity : (0 : ℝ) ≤ n * 2 ^ tnS C G)
      field_simp at this ⊢; linarith only [this]
    linarith only [a, this]

/-- The start of a region: `tnStartL` for `x`, `tnStartQ` from `q` for `tan`. -/
def startOK (R : RegionTn) (s n0 : ℕ) (q : RQ) : Bool :=
  if R.G.lin then tnStartL R.C R.G s n0 (R.parts.getD 0 (0, 0, (0, 0))).2.2
  else tnStartQ R.C R.G s n0 q (R.parts.getD 0 (0, 0, (0, 0))).2.2

/-- **A region of `Mathri.Pi.F32.CR.TanCert`**: `cnt` lanes `f(π·(n0 + J)·2^-s)/2^e0`, `f = tan`
or the identity (`lin`), checked against the binades of `E` with the margin `K·2^-60`, as points
(`pt`) or midpoints; its hard lanes are inputs `n·2^-s` of `H`. A region of one lane may have no
step. -/
structure TanOK (H : List (ℕ × ℕ)) (R : RegionTn) (s n0 cnt e0 E K : ℕ) (lin pt : Bool) : Prop where
  ok : R.OK
  hP : R.C.P = 96
  hM : R.C.M = 60
  hK : R.C.K = K
  hKx : R.Kx = K
  hMx : R.Mx = 60
  hpt : R.C.pt = pt
  hlin : R.G.lin = lin
  he0 : R.G.e0 = e0
  hE : R.C.E = E
  lanes : R.nb * 2 ^ R.G.L = cnt
  start : ∃ q, startOK R s n0 q = true
  geo : geoOK R.G s = true ∨ (R.G.ul = 0 ∧ cnt = 1)
  hard : R.hard.all (fun J => H.contains (n0 + J, s)) = true

end Mathri.Pi.F32.CR
