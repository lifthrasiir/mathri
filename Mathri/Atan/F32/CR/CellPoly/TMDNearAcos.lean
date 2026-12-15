/-
The cells of the binary32 `acos`, from the output side: what one region of
`Mathri.Atan.F32.CR.CellPoly.CertAcos` says about `F ± 2^-49·F`, `F = arccos x`.

A region from `μ_Jst` has the lanes `sin φ`, `φ = φ0 + l·d`: `φ0 = π/2 - μ_Jst` and `μ_J = π/2 - φ`
for `x > 0`, `φ0 = μ_Jst - π/2` and `μ_J = π/2 + φ` for `x < 0`; so `|cos μ_J| = sin φ` and
`sin μ_J = cos φ`.

* `margin_cos`: `|cos F - cos μ| ≤ |F - μ|·(sin μ + |F - μ|/2)`.
* `acos_margin`: if `F` lies within `b = 2^-49·F` of `μ ≤ μm`, `x = cos F` lies within
  `2^-49·μm·(1 + 2^-48)·(S + 2^-40)` of `cos μ`, `S ≥ sin μ`; `marginN` is that bound.
* `acos_region`: so the word of `x` is checked directly, or a contradiction.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.AcosLane
public import Mathri.F32.RotReal
public import Mathri.F32.Grid
import Mathri.F32.TrigEncReal
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.F32.CR.CellPoly

open _root_.Real Mathri.F32 Mathri.LaneGeo FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The margin -/

private theorem arg_eq (k j : ℕ) (hj : j ≤ 48) :
    ((2 ^ (k + j) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ (48 - j) := by
  push_cast
  rw [pow_add, show (2 : ℝ) ^ 48 = 2 ^ j * 2 ^ (48 - j) by rw [← pow_add]; congr 1; omega]
  field_simp


/-- `|cos F - cos μ| ≤ |F - μ|·(sin μ + |F - μ|/2)`, for `sin μ ≥ 0`. -/
private theorem margin_cos {F μ : ℝ} (hs : 0 ≤ sin μ) :
    |cos F - cos μ| ≤ |F - μ| * (sin μ + |F - μ| / 2) := by
  rw [cos_sub_cos]
  have h1 : |sin ((F - μ) / 2)| ≤ |F - μ| / 2 := by
    have := abs_sin_sub_sin_le ((F - μ) / 2) 0
    rw [sin_zero, sub_zero, sub_zero, abs_div, abs_two] at this; exact this
  have h2 : |sin ((F + μ) / 2)| ≤ sin μ + |F - μ| / 2 := by
    have := abs_sin_sub_sin_le ((F + μ) / 2) μ
    have e : (F + μ) / 2 - μ = (F - μ) / 2 := by ring
    rw [e, abs_div, abs_two] at this
    have := (abs_sub_abs_le_abs_sub _ _).trans this
    rw [abs_of_nonneg hs] at this; linarith only [this]
  rw [abs_mul, abs_mul, abs_neg, abs_two]
  have h0 : 0 ≤ |F - μ| / 2 := by positivity
  calc 2 * |sin ((F + μ) / 2)| * |sin ((F - μ) / 2)| ≤ 2 * (sin μ + |F - μ| / 2) * (|F - μ| / 2) := by
        gcongr
    _ = _ := by ring

/-- **The margin of a lane**: if `F` lies within `2^-49·F` of `μ ∈ [0, π]`, `μ ≤ μm` and
`sin μ ≤ S`, then `|cos F - cos μ| ≤ 12·2^-53·μm·(1 + 2^-48)·(S + 2^-40)`. -/
private theorem acos_margin {F μ μm S : ℝ} (hμ0 : 0 ≤ μ) (hμπ : μ ≤ π)
    (hd : |F - μ| ≤ 1 / 2 ^ 49 * F) (hS : sin μ ≤ S) (hμm : μ ≤ μm) :
    |cos F - cos μ| ≤ 1 / 2 ^ 49 * μm * ((2 ^ 48 + 1) / 2 ^ 48) * (S + 1 / 2 ^ 40) := by
  have hs0 : 0 ≤ sin μ := sin_nonneg_of_nonneg_of_le_pi hμ0 hμπ
  have hm := margin_cos (F := F) hs0
  have d2 := (abs_le.1 hd).2
  have hpi := pi_lt_d2
  have hFμ : F ≤ μ * ((2 ^ 48 + 1) / 2 ^ 48) := by nlinarith only [d2, hμ0]
  have hb : 1 / 2 ^ 49 * F ≤ 1 / 2 ^ 49 * μm * ((2 ^ 48 + 1) / 2 ^ 48) := by
    have : F ≤ μm * ((2 ^ 48 + 1) / 2 ^ 48) :=
      hFμ.trans (mul_le_mul_of_nonneg_right hμm (by norm_num))
    nlinarith only [this]
  have hb40 : |F - μ| / 2 ≤ 1 / 2 ^ 40 := by
    have : F ≤ 4 := by nlinarith only [hFμ, hμπ, hpi]
    have := hd.trans (by nlinarith only [this] : 1 / 2 ^ 49 * F ≤ 2 / 2 ^ 40)
    linarith only [this]
  have hS0 : 0 ≤ S := hs0.trans hS
  calc |cos F - cos μ| ≤ |F - μ| * (sin μ + |F - μ| / 2) := hm
    _ ≤ (1 / 2 ^ 49 * μm * ((2 ^ 48 + 1) / 2 ^ 48)) * (S + 1 / 2 ^ 40) := by
      apply mul_le_mul (hd.trans hb) (by linarith only [hS, hb40]) (by positivity)
      have : 0 ≤ μm := hμ0.trans hμm
      positivity

/-- `marginN` is the bound of `acos_margin` at `μ_J`, `S = bHi·2^kp/2^(96+kn)`, times
`2^(177+96+kn)`. -/
private theorem marginN_eq (k J kp kn bHi : ℕ) :
    (marginN k J kp kn bHi : ℝ) / (2 ^ 177 * 2 ^ (96 + kn)) =
      1 / 2 ^ 49 * (((2 ^ 24 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36) * ((2 ^ 48 + 1) / 2 ^ 48) *
        (bHi * 2 ^ kp / 2 ^ (96 + kn) + 1 / 2 ^ 40) := by
  unfold marginN; push_cast
  rw [pow_add (2 : ℝ) kp 40]
  field_simp
  ring

/-! ## The regions -/

/-- The point `μ_J = (2^24 + J)·2^(k-36)`. -/
noncomputable def muR (k J : ℕ) : ℝ := ((2 ^ 24 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36

private theorem mun_val (k J : ℕ) : ((mun k J : ℕ) : ℝ) / 2 ^ 48 = muR k J := by
  unfold mun muR; push_cast; rw [pow_add]; field_simp

/-- The angle of a region's first lane. -/
noncomputable def phi0 (neg : Bool) (k Jst : ℕ) : ℝ :=
  if neg then muR k Jst - π / 2 else π / 2 - muR k Jst

/-- The constants of a region enclose the steps `2^i·d`, `d = 2^(k-36)`, and `A·sin φ0`,
`A·cos φ0`, `A = 2^kn/2^kp`. -/
private theorem constEncA {R : RegionR} {listed : Bool → ℕ → Bool} {neg : Bool} {k Jst Jmax kp kn : ℕ}
    (h : AcosCellOK R listed neg k Jst Jmax kp kn) (hφ : 0 ≤ phi0 neg k Jst) :
    ConstEncR 96 R.cs R.st0 R.c (2 ^ kn / 2 ^ kp) (phi0 neg k Jst) (2 ^ k / 2 ^ 36) := by
  have hl := trigListOK_sound h.cs
  obtain ⟨c1, c2, c3, c4⟩ := trigOK_sound h.c
  have e12 := arg_eq k 12 (by norm_num)
  simp only [pow_zero, mul_one, div_one] at c1 c2 c3 c4
  have ec : ((2 ^ (k + 12) * 2 ^ R.cs.length : ℕ) : ℝ) / 2 ^ 48 = 2 ^ R.cs.length * (2 ^ k / 2 ^ 36) := by
    push_cast; rw [pow_add]; field_simp
  rw [ec] at c1 c2 c3 c4
  have hst := h.st0
  have hs : (R.st0.aLo : ℝ) ≤ 2 ^ 96 * (2 ^ kn / 2 ^ kp * sin (phi0 neg k Jst)) ∧
      2 ^ 96 * (2 ^ kn / 2 ^ kp * sin (phi0 neg k Jst)) ≤ R.st0.aHi ∧
      (R.st0.bLo : ℝ) ≤ 2 ^ 96 * (2 ^ kn / 2 ^ kp * cos (phi0 neg k Jst)) ∧
      2 ^ 96 * (2 ^ kn / 2 ^ kp * cos (phi0 neg k Jst)) ≤ R.st0.bHi := by
    unfold phi0
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at ⊢
      obtain ⟨s1, s2, s3, s4⟩ :=
        trigOK_sound (P := 96) (n := mun k Jst) (kp := kp) (kn := kn) (clo := R.st0.aLo) (chi := R.st0.aHi)
          (slo := R.st0.bLo) (shi := R.st0.bHi) hst
      rw [mun_val] at s1 s2 s3 s4
      rw [sin_pi_div_two_sub, cos_pi_div_two_sub]
      exact ⟨s1.trans_eq (by ring), Eq.trans_le (by ring) s2, s3.trans_eq (by ring),
        Eq.trans_le (by ring) s4⟩
    · simp only [↓reduceIte] at ⊢
      obtain ⟨s1, s2, s3, s4⟩ :=
        trigNOK_sound (P := 96) (n := mun k Jst) (kp := kp) (kn := kn) (clo := R.st0.aLo) (chi := R.st0.aHi)
          (slo := R.st0.bLo) (shi := R.st0.bHi) hst
      rw [mun_val] at s1 s2 s3 s4
      rw [sin_sub_pi_div_two, cos_sub_pi_div_two]
      exact ⟨s1.trans_eq (by ring), Eq.trans_le (by ring) s2, s3.trans_eq (by ring),
        Eq.trans_le (by ring) s4⟩
  refine ⟨by positivity, hφ, by positivity, fun i hi => ?_, ⟨c1, c2, c3, c4⟩, hs.1, hs.2.1, hs.2.2.1,
    hs.2.2.2⟩
  have := hl i hi
  simp only at this
  rw [e12] at this
  exact this

/-- The angle of lane `l`: `π/2 ∓ μ_J`. -/
theorem lane_phi (neg : Bool) (k Jst l : ℕ) (hl : neg = false → l ≤ Jst) :
    phi0 neg k Jst + l * (2 ^ k / 2 ^ 36) =
      if neg then muR k (laneJ neg Jst l) - π / 2 else π / 2 - muR k (laneJ neg Jst l) := by
  unfold phi0 laneJ muR
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, rfl⟩ : ∃ t, Jst = l + t := ⟨Jst - l, by have := hl rfl; omega⟩
    rw [Nat.add_sub_cancel_left]
    push_cast; ring
  · simp only [↓reduceIte]; push_cast; ring

/-- **A lane of a region**: if `F` lies within `b` of its midpoint `μ_J`, `y = |cos F|` on the grid
is checked directly, or a contradiction. -/
theorem acos_region {R : RegionR} {listed : Bool → ℕ → Bool} {neg : Bool} {k Jst Jmax kp kn : ℕ}
    (h : AcosCellOK R listed neg k Jst Jmax kp kn) (hφ : 0 ≤ phi0 neg k Jst)
    {l : ℕ} (hl : l < R.nb * 2 ^ R.cs.length) (hlJ : neg = false → l ≤ Jst)
    (hJm : laneJ neg Jst l ≤ Jmax) (hle : phi0 neg k Jst + l * (2 ^ k / 2 ^ 36) ≤ π / 2)
    (htop : neg = true → k = 13 → Jst + l < topJ)
    {F y : ℝ} (hd : |F - muR k (laneJ neg Jst l)| ≤ 1 / 2 ^ 49 * F)
    (hy : y = (if neg then -1 else 1) * cos F) (hg : OnGrid y) (hy0 : 0 < y)
    (hnl : ∀ N E dd : ℕ, y = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) → N < 2 ^ 24 →
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) → listed neg (nearWord E dd N) = false) : False := by
  set A : ℝ := 2 ^ kn / 2 ^ kp with hA
  set d : ℝ := 2 ^ k / 2 ^ 36
  set φ := phi0 neg k Jst + l * d with hφdef
  set J := laneJ neg Jst l
  set μ := muR k J with hμdef
  have hc := constEncA h hφ
  rw [show (96 : ℕ) = R.C.P from h.P.symm] at hc
  have hpi := pi_pos
  have hlφ := lane_phi neg k Jst l hlJ
  have hld : 0 ≤ (l : ℝ) * d := by positivity
  have hφ0 : 0 ≤ φ := add_nonneg hφ hld
  have hμ0 : 0 ≤ μ := by simp only [μ, muR]; positivity
  -- `|cos μ| = sin φ`, `sin μ = cos φ`, `0 ≤ μ ≤ π`
  have hcs : (if neg then -1 else 1) * cos μ = sin φ ∧ sin μ = cos φ ∧ μ ≤ π := by
    rw [← hφdef] at hlφ
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hlφ ⊢
      have e : μ = π / 2 - φ := by linarith only [hlφ]
      rw [e, cos_pi_div_two_sub, sin_pi_div_two_sub]
      exact ⟨by ring, rfl, by linarith only [hφ0, hpi]⟩
    · simp only [↓reduceIte] at hlφ ⊢
      have e : μ = φ + π / 2 := by linarith only [hlφ]
      rw [e, cos_add_pi_div_two, sin_add_pi_div_two]
      exact ⟨by ring, rfl, by linarith only [hle, e]⟩
  obtain ⟨hcμ, hsμ, hμπ⟩ := hcs
  -- the lane value
  set V := sin φ with hVdef
  have hE : A * 2 ^ ((R.st0.E : ℤ) - 150) = 1 := by
    rw [hA, ← zpow_natCast, ← zpow_natCast, div_mul_eq_mul_div, ← zpow_add₀ (by norm_num),
      ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.st0.E : ℤ) - 150) - kp = 0 := by have := h.E0; omega
    rw [this]; norm_num
  have hV : V = A * sin (phi0 neg k Jst + l * d) * 2 ^ ((R.st0.E : ℤ) - 150) := by
    rw [mul_comm A, mul_assoc, hE, mul_one]
  have hyV : |y - V| = |cos F - cos μ| := by
    rw [hy, ← hcμ]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · simp only [↓reduceIte, neg_mul, one_mul]; rw [← abs_neg]; ring_nf
  -- `sin μ ≤ S`, `V ≥ sin φ0`
  have hcφ : cos φ ≤ cos (phi0 neg k Jst) := cos_le_cos_of_nonneg_of_le_pi hφ (by linarith) (by linarith)
  have hA0 : 0 < A := by positivity
  have hS : sin μ ≤ R.st0.bHi * 2 ^ kp / 2 ^ (96 + kn) := by
    rw [hsμ]
    have := hc.bh
    rw [h.P] at this
    have e : (R.st0.bHi : ℝ) * 2 ^ kp / 2 ^ (96 + kn) = R.st0.bHi / (2 ^ 96 * A) := by
      rw [hA, pow_add]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith only [this, hcφ, hA0]
  have hVl : (R.st0.aLo : ℝ) * 2 ^ kp / 2 ^ (96 + kn) ≤ V := by
    have := hc.al
    rw [h.P] at this
    have hsφ : sin (phi0 neg k Jst) ≤ V :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith only [hld])
    have e : (R.st0.aLo : ℝ) * 2 ^ kp / 2 ^ (96 + kn) = R.st0.aLo / (2 ^ 96 * A) := by
      rw [hA, pow_add]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith only [this, hsφ, hA0]
  -- the margin at `μ_J'`, `J ≤ J'`
  have hmar : ∀ J' : ℕ, J ≤ J' → |y - V| ≤
      (marginN k J' kp kn R.st0.bHi : ℝ) / (2 ^ 177 * 2 ^ (96 + kn)) := fun J' hJ' => by
    rw [hyV, marginN_eq]
    refine acos_margin hμ0 hμπ hd hS ?_
    simp only [μ, muR]; gcongr
  -- the grid point
  obtain ⟨m, e, hym, hm, he⟩ := hg
  have hm0 : 0 < m := by
    by_contra hc'
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 hc') (zpow_pos (by norm_num) _).le
    linarith only [this, hym, hy0]
  have hn : y = ((m.toNat : ℕ) : ℝ) * 2 ^ e := by
    rw [hym, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  have hn24 : m.toNat < 2 ^ 24 := by have := (abs_lt.1 hm).2; omega
  rw [hn] at hyV hmar
  -- the region's margin
  have hreg : (marginN k Jmax kp kn R.st0.bHi : ℝ) / (2 ^ 177 * 2 ^ (96 + kn)) ≤
      R.C.K / 2 ^ R.C.M * V := by
    have hk := h.margin
    unfold marginOK at hk
    rw [Nat.ble_eq] at hk
    have hk' : (marginN k Jmax kp kn R.st0.bHi : ℝ) * 2 ^ 60 ≤ R.C.K * R.st0.aLo * 2 ^ kp * 2 ^ 177 := by
      exact_mod_cast hk
    rw [h.M]
    calc (marginN k Jmax kp kn R.st0.bHi : ℝ) / (2 ^ 177 * 2 ^ (96 + kn))
        ≤ R.C.K / 2 ^ 60 * (R.st0.aLo * 2 ^ kp / 2 ^ (96 + kn)) := by
          rw [div_le_iff₀ (by positivity)]
          have e : (R.C.K : ℝ) / 2 ^ 60 * (R.st0.aLo * 2 ^ kp / 2 ^ (96 + kn)) *
              (2 ^ 177 * 2 ^ (96 + kn)) = R.C.K * R.st0.aLo * 2 ^ kp * 2 ^ 177 / 2 ^ 60 := by
            field_simp
          rw [e, le_div_iff₀ (by positivity)]; exact hk'
      _ ≤ R.C.K / 2 ^ 60 * V := by gcongr
  have hmx := hmar Jmax hJm
  have hJh_far : R.Kx / 2 ^ R.Mx * V = R.C.K / 2 ^ R.C.M * V := by rw [h.Kx, h.Mx, h.M]
  have hμ' : phi0 neg k Jst + l * d ≤ π / 2 := hle
  by_cases hJh : l ∈ R.hard
  · rcases h.near l hJh with ⟨dd, N, E, hnear, hlst⟩ | ⟨K, hal⟩ | ⟨hng, hk13, hT⟩
    · obtain ⟨hv', hN2, hN1⟩ := RegionR.near h.ok h.parts hc hnear hμ' hV hreg he hn24 hmx
      rw [hnl N E dd (hn.trans hv') hN2 hN1] at hlst
      exact absurd hlst (by decide)
    · unfold aloneOK at hal
      rw [Bool.and_eq_true, Nat.ble_eq] at hal
      obtain ⟨hlr, hk⟩ := hal
      obtain ⟨e1, go⟩ := RegionR.alone h.ok h.pt h.parts hc hμ' hV
      apply go hlr ?_ he hn24 (hmar J le_rfl)
      set st := chainR R.C.P R.c (l / 2 ^ R.cs.length) R.st0
      set lo := lnLoR R.C.P R.cs st (l % 2 ^ R.cs.length)
      have hk' : (marginN k J kp kn R.st0.bHi : ℝ) * 2 ^ 60 * 2 ^ 150 * 2 ^ 96 ≤
          K * lo * 2 ^ st.E * 2 ^ 177 * 2 ^ (96 + kn) := by exact_mod_cast hk
      rw [h.P] at e1
      have hz : (2 : ℝ) ^ ((st.E : ℤ) - 150) = 2 ^ st.E / 2 ^ 150 := by
        rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
      rw [hz] at e1
      have hlo : (lo : ℝ) * 2 ^ st.E / (2 ^ 150 * 2 ^ 96) ≤ V := by
        rw [div_le_iff₀ (by positivity)]
        have e : 2 ^ 96 * (V / (2 ^ st.E / 2 ^ 150)) = V * (2 ^ 150 * 2 ^ 96) / 2 ^ st.E := by
          field_simp
        rw [e, le_div_iff₀ (by positivity)] at e1; linarith only [e1]
      calc (marginN k J kp kn R.st0.bHi : ℝ) / (2 ^ 177 * 2 ^ (96 + kn))
          ≤ K / 2 ^ 60 * (lo * 2 ^ st.E / (2 ^ 150 * 2 ^ 96)) := by
            rw [div_le_iff₀ (by positivity)]
            have e : (K : ℝ) / 2 ^ 60 * (lo * 2 ^ st.E / (2 ^ 150 * 2 ^ 96)) *
                (2 ^ 177 * 2 ^ (96 + kn)) =
                K * lo * 2 ^ st.E * 2 ^ 177 * 2 ^ (96 + kn) / (2 ^ 60 * 2 ^ 150 * 2 ^ 96) := by
              field_simp
            rw [e, le_div_iff₀ (by positivity)]; linarith only [hk']
        _ ≤ K / 2 ^ 60 * V := by gcongr
    · exact absurd hT (by have := htop hng hk13; omega)
  · exact RegionR.far h.ok h.pt h.parts hc hl hJh hμ' hV hreg
      (hreg.trans_eq hJh_far.symm) he hn24 hmx

end Mathri.Atan.F32.CR.CellPoly
