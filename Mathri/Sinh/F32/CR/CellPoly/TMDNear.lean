/-
The axioms `Mathri.TMD.sinhf_cell`, `coshf_cell` and `tanhf_cell`, input by input: what each pair of
twin regions of `Mathri.Sinh.F32.CR.CellPoly.Cert` (`TanhCert`) says about the cell of the 25-bit
grid that holds `F(x)`.

* `CellGood V`: `V ± 2^-48·V` lie in one cell (the claim of `Mathri.TMD.HypCell` for an input that
  is not listed).
* `cell_region`: `x = (2^23 + J)·2^(k-36)`, `1 ≤ k`, a lane of a region of `sinh` or `cosh` outside
  its listed lanes; `cell_tanh_region`, the same for `tanh`. The region of midpoints keeps the
  roundings of `F(x) ± b'` together and its twin keeps every binary32 number `b'` away,
  `b' = 4097·2^-60·F(x)` (`cell_of_good_far`).
-/
module

public import Mathri.F32.HypReal
public import Mathri.F32.HypPt
public import Mathri.F32.TanhReal
public import Mathri.F32.ExpEncReal
public import Mathri.Sinh.F32.CR.CellPoly.CellOf
public import Mathri.Sinh.F32.CR.CellPoly.Cert
public import Mathri.Sinh.F32.CR.CellPoly.TanhCert

@[expose] public section

namespace Mathri.Sinh.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.HypCell` for a value `V` of an input that is not listed. -/
def CellGood (V : ℝ) : Prop :=
  ∃ n : ℕ, g25 n < V - 1 / 2 ^ 48 * V ∧ V + 1 / 2 ^ 48 * V < g25 (n + 1)

/-- `sinh` (`sg = false`) or `cosh`. -/
noncomputable def hyp (sg : Bool) (v : ℝ) : ℝ := if sg then Real.cosh v else Real.sinh v

/-- `A = e^(2^(k-13))·2^kn/2^kp`. -/
noncomputable def cA (k kp kn : ℕ) : ℝ := Real.exp (2 ^ k / 2 ^ 13) * 2 ^ kn / 2 ^ kp

/-- `B = e^(-2^(k-13))·2^kn/2^kp`. -/
noncomputable def cB (k kp kn : ℕ) : ℝ := Real.exp (-(2 ^ k / 2 ^ 13)) * 2 ^ kn / 2 ^ kp

/-- `ρ = e^(2^(k-36))`. -/
noncomputable def cρ (k : ℕ) : ℝ := Real.exp (2 ^ k / 2 ^ 36)

/-- `τ = e^(-2^(k-36))`. -/
noncomputable def cτ (k : ℕ) : ℝ := Real.exp (-(2 ^ k / 2 ^ 36))

private theorem arg_eq (k i : ℕ) (hi : i ≤ 48) :
    ((2 ^ (k + i) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ (48 - i) := by
  push_cast
  rw [pow_add, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
    Nat.add_sub_cancel' hi]

/-- The constants of a region enclose `A`, `B`, `ρ` and `τ`. -/
private theorem constEnc {R : RegionH} {excP : List (ℕ × ℕ)} {sg : Bool} {k kp kn : ℕ}
    (h : Cert.HypOK R excP sg k kp kn) :
    ConstEncH 96 R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi
      (cA k kp kn) (cB k kp kn) (cρ k) (cτ k) := by
  obtain ⟨hl, hc⟩ := expListOK_sound _ _ _ h.cs
  obtain ⟨hl', hd⟩ := expNListOK_sound _ _ _ h.ds
  have hr := expOK_sound h.r
  have hs := expOK_sound h.s
  have ha := expOK_sound h.a
  have hb := expOK_sound h.b
  have e12 : ((2 ^ (k + 12) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 36 := arg_eq k 12 (by norm_num)
  have e35 : ((2 ^ (k + 35) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 13 := arg_eq k 35 (by norm_num)
  have e28 : ((2 ^ (k + 28) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 20 := arg_eq k 28 (by norm_num)
  have er : Real.exp (expArg false (2 ^ (k + 28))) = cρ k ^ 2 ^ 16 := by
    have : expArg false (2 ^ (k + 28)) = ((2 ^ 16 : ℕ) : ℝ) * (2 ^ k / 2 ^ 36) := by
      unfold expArg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [e28]; push_cast; ring
    rw [this, Real.exp_nat_mul, cρ]
  have es : Real.exp (expArg true (2 ^ (k + 28))) = cτ k ^ 2 ^ 16 := by
    have : expArg true (2 ^ (k + 28)) = ((2 ^ 16 : ℕ) : ℝ) * (-(2 ^ k / 2 ^ 36)) := by
      unfold expArg; simp only [↓reduceIte]; rw [e28]; push_cast; ring
    rw [this, Real.exp_nat_mul, cτ]
  have ea : Real.exp (expArg false (2 ^ (k + 35))) = Real.exp (2 ^ k / 2 ^ 13) := by
    have : expArg false (2 ^ (k + 35)) = 2 ^ k / 2 ^ 13 := by
      unfold expArg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [e35]; ring
    rw [this]
  have eb : Real.exp (expArg true (2 ^ (k + 35))) = Real.exp (-(2 ^ k / 2 ^ 13)) := by
    have : expArg true (2 ^ (k + 35)) = -(2 ^ k / 2 ^ 13) := by
      unfold expArg; simp only [↓reduceIte]; rw [e35]; ring
    rw [this]
  simp only [pow_zero, mul_one, div_one, er, es] at hr hs
  rw [ea] at ha
  rw [eb] at hb
  rw [e12] at hc hd
  refine ⟨(Real.exp_pos _).le, (Real.exp_pos _).le, by unfold cA; positivity,
    by unfold cB; positivity, fun i hi => (hc i hi (hl ▸ hi)).1, fun i hi => (hc i (hl ▸ hi) hi).2,
    fun i hi => (hd i hi (hl' ▸ hi)).1, fun i hi => (hd i (hl' ▸ hi) hi).2, ?_, ?_, ?_, ?_,
    by rw [h.len]; exact hr.1, by rw [h.len]; exact hr.2, by rw [h.len]; exact hs.1,
    by rw [h.len]; exact hs.2⟩
  · calc _ ≤ _ := ha.1
      _ = _ := by unfold cA; ring
  · calc _ = _ := by unfold cA; ring
      _ ≤ _ := ha.2
  · calc _ ≤ _ := hb.1
      _ = _ := by unfold cB; ring
  · calc _ = _ := by unfold cB; ring
      _ ≤ _ := hb.2

/-- The lane `J` of a region holds `F((2^23 + J)·2^(k-36))`. -/
private theorem region_val {R : RegionH} {excP : List (ℕ × ℕ)} {sg : Bool} {k kp kn : ℕ}
    (h : Cert.HypOK R excP sg k kp kn) (J : ℕ) :
    hyp sg (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36) =
      hval R.C.sg (cA k kp kn) (cB k kp kn) (cρ k) (cτ k) J * 2 ^ ((R.st0.E : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp = 1 / 2 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.st0.E : ℤ) - 150) - kp = -1 := by have := h.E0; omega
    rw [this]; norm_num
  set x := ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36
  have hx : x = 2 ^ k / 2 ^ 13 + J * (2 ^ k / 2 ^ 36) := by
    simp only [x]; push_cast; ring
  have e1 : Real.exp x = Real.exp (2 ^ k / 2 ^ 13) * cρ k ^ J := by
    rw [cρ, ← Real.exp_nat_mul, ← Real.exp_add, hx]
  have e2 : Real.exp (-x) = Real.exp (-(2 ^ k / 2 ^ 13)) * cτ k ^ J := by
    rw [cτ, ← Real.exp_nat_mul, ← Real.exp_add, hx]; congr 1; ring
  rw [h.sg]
  unfold hyp hval cA cB
  cases sg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Real.sinh_eq, e1, e2]
    calc _ = (Real.exp (2 ^ k / 2 ^ 13) * cρ k ^ J - Real.exp (-(2 ^ k / 2 ^ 13)) * cτ k ^ J) *
          (2 ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp) := by rw [hE]; ring
      _ = _ := by ring
  · simp only [↓reduceIte]
    rw [Real.cosh_eq, e1, e2]
    calc _ = (Real.exp (2 ^ k / 2 ^ 13) * cρ k ^ J + Real.exp (-(2 ^ k / 2 ^ 13)) * cτ k ^ J) *
          (2 ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp) := by rw [hE]; ring
      _ = _ := by ring

/-- `x = (2^23 + J)·2^(k-36) ≥ 2^-12` for `k ≥ 1`. -/
private theorem arg_ge {k : ℕ} (hk : 1 ≤ k) (J : ℕ) :
    1 / 2 ^ 12 ≤ ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 := by
  rw [le_div_iff₀ (by norm_num)]
  have h1 : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + J : ℕ) : ℝ) := by push_cast; linarith only [J.cast_nonneg (α := ℝ)]
  have h2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  calc 1 / 2 ^ 12 * (2 : ℝ) ^ 36 = 2 ^ 23 * 2 := by norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)

/-- `F(x) ≥ x` for `x ≥ 0`. -/
private theorem hyp_ge (sg : Bool) {v : ℝ} (hv : 0 ≤ v) : v ≤ hyp sg v := by
  have h := Real.self_le_sinh_iff.2 hv
  unfold hyp; cases sg
  · simpa using h
  · simpa using h.trans (Real.sinh_lt_cosh v).le

/-- Two regions with a margin just above `2^-48` put a value `V ≥ 2^-126` in one cell. -/
private theorem cell_of_margin {V : ℝ} (hV : (2 : ℝ) ^ (-126 : ℤ) ≤ V)
    (hgood : ∀ b : ℝ, 0 ≤ b → b ≤ 4097 / 2 ^ 60 * V → b ≤ V / 2 ^ 30 →
      Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b))
    (hfar : ∀ m : ℝ, m ≤ 4097 / 2 ^ 60 * V → ∀ (n : ℕ) (e : ℤ), -149 ≤ e → n < 2 ^ 24 →
      |(n : ℝ) * 2 ^ e - V| ≤ m → False) :
    CellGood V := by
  have hV0 : 0 < V := lt_of_lt_of_le (zpow_pos (by norm_num) _) hV
  have hb2 : 4097 / 2 ^ 60 * V ≤ V / 2 ^ 30 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hV0]
  exact cell_of_good_far hV (by nlinarith only [hV0]) hb2
    (hgood _ (by positivity) le_rfl hb2) (hfar _ le_rfl)

/-- **A lane of a pair of twin regions** of `sinh` or `cosh`, outside the listed lanes, lies in one
cell. -/
theorem cell_region {R : RegionH} {excP : List (ℕ × ℕ)} {sg : Bool} {k kp kn : ℕ}
    (h : Cert.HypOK R excP sg k kp kn) (hk : 1 ≤ k) {J : ℕ} (hJ : J < R.nb * 2 ^ 16)
    (hJh : J ∉ R.hard) : CellGood (hyp sg (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36)) := by
  have he := constEnc h
  rw [show (96 : ℕ) = R.C.P by rw [h.P]] at he
  have hval := region_val h J
  have hJ' : J < R.nb * 2 ^ R.cLo.length := by rwa [h.len]
  have hx := arg_ge hk J
  refine cell_of_margin ?_ (fun b hb0 hbK hbV => ?_) (fun m hm n e he' hn hx' => ?_)
  · have : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 2 ^ 12 := by norm_num
    exact this.trans (hx.trans (hyp_ge sg (by linarith only [hx])))
  · exact RegionH.good h.ok h.pt h.parts he hJ' hJh hval hb0 (by rw [h.K, h.M]; exact hbK)
      (by rw [h.Kx, h.Mx]; exact hbK) hbV
  · exact RegionH.far (R := twinH R excP) h.okP rfl h.parts he hJ' hJh hval
      (by rw [show (twinH R excP).C.K = 4097 from h.K, show (twinH R excP).C.M = 60 from h.M]; exact hm)
      (by rw [show (twinH R excP).Kx = 4097 from h.Kx, show (twinH R excP).Mx = 60 from h.Mx]; exact hm)
      he' hn hx'

/-! ## `tanh` -/

/-- The constants of a region enclose `e^(2h·2^i)`, `e^(2h·2^L)` and `e^(2·z0)`, with
`z0 = 2^(k-13)` and `h = 2^(k-36)`. -/
private theorem constEncT {R : RegionT} {excP : List (ℕ × ℕ)} {k : ℕ}
    (h : TanhCert.TanhOK R excP k) :
    ConstEncT 96 R.cs R.e0 R.r (2 ^ k / 2 ^ 13) (2 ^ k / 2 ^ 36) := by
  have := constEncT_of h.cs h.r h.e0
  rwa [arg_eq k 36 (by norm_num), show (2 : ℝ) ^ k / 2 ^ (48 - 36) / 2 = 2 ^ k / 2 ^ 13 by
    norm_num; ring] at this

private theorem tanh_val (k J : ℕ) :
    ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 = 2 ^ k / 2 ^ 13 + J * (2 ^ k / 2 ^ 36) := by
  push_cast; ring

/-- `tanh x ≥ 2^-126` for `2^-12 ≤ x ≤ 16`. -/
private theorem tanh_ge {x : ℝ} (h1 : 1 / 2 ^ 12 ≤ x) (h2 : x ≤ 16) : (2 : ℝ) ^ (-126 : ℤ) ≤ Real.tanh x := by
  have hx0 : 0 ≤ x := by linarith only [h1]
  have hs : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx0
  have hc0 := Real.cosh_pos x
  -- `cosh x ≤ e^x ≤ e^16 < 3^16`
  have hc : Real.cosh x ≤ 3 ^ 16 := by
    rw [Real.cosh_eq]
    have hn : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith only [hx0])
    have h16 : Real.exp x ≤ Real.exp 1 ^ 16 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith only [h2])
    have he : Real.exp 1 ^ 16 ≤ 3 ^ 16 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith only [this]) 16
    linarith only [hn, h16, he]
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ hc0]
  calc (2 : ℝ) ^ (-126 : ℤ) * Real.cosh x ≤ 2 ^ (-126 : ℤ) * 3 ^ 16 :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ 1 / 2 ^ 12 := by norm_num
    _ ≤ _ := h1.trans hs

/-- **A lane of a pair of twin regions** of `tanh`, outside the listed lanes, lies in one cell. -/
theorem cell_tanh_region {R : RegionT} {excP : List (ℕ × ℕ)} {k : ℕ} (h : TanhCert.TanhOK R excP k)
    (hk : 1 ≤ k) (hk16 : k ≤ 16) {J : ℕ} (hJ : J < R.nb * 2 ^ R.cs.length) (hJ23 : J < 2 ^ 23)
    (hJh : J ∉ R.hard) : CellGood (Real.tanh (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36)) := by
  have he := constEncT h
  rw [show (96 : ℕ) = R.C.P by rw [h.P]] at he
  have hx := arg_ge hk J
  have hx2 : ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 ≤ 16 := by
    rw [div_le_iff₀ (by norm_num)]
    have h1 : ((2 ^ 23 + J : ℕ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast (by omega : 2 ^ 23 + J ≤ 2 ^ 24)
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) hk16
    calc _ ≤ (2 : ℝ) ^ 24 * 2 ^ 16 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by norm_num
  have hV := tanh_ge hx hx2
  rw [tanh_val] at hV ⊢
  refine cell_of_margin hV (fun b hb0 hbK hbV => ?_) (fun m hm n e he' hn hx' => ?_)
  · exact RegionT.good h.ok h.pt h.parts he hJ hJh hb0
      (le_of_le_of_eq hbK (by rw [h.K, h.M]; push_cast; ring))
      (le_of_le_of_eq hbK (by rw [h.Kx, h.Mx]; push_cast; ring)) hbV
  · exact RegionT.far (R := twinT R excP) h.okP rfl h.parts he hJ hJh
      (le_of_le_of_eq hm (by rw [show (twinT R excP).C.K = 4097 from h.K,
        show (twinT R excP).C.M = 60 from h.M]; push_cast; ring))
      (le_of_le_of_eq hm (by rw [show (twinT R excP).Kx = 4097 from h.Kx,
        show (twinT R excP).Mx = 60 from h.Mx]; push_cast; ring))
      he' hn hx'

end Mathri.Sinh.F32.CR.CellPoly
