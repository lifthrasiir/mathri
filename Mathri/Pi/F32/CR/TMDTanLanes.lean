/-
What a region of `Mathri.Pi.F32.CR.TanCert` (`TanOK`) says about real numbers: lane `J` stands for
`V = f(π·(n0 + J)·2^-s)/2^e0`, `f = tan` or the identity.

* `TanOK.good`: a lane of a check of midpoints decides `V ± b`, `b ≤ K·2^-60·V`.
* `TanOK.far`: a lane of a check of points has no binary32 number within `K·2^-60·V`.
* `TanOK.round_word`: a hard lane, as the words of its input and of `RN(tan(πa))`.
-/
module

public import Mathri.Pi.F32.CR.TanStart
public import Mathri.F32.RoundScale
public import Mathri.Sin.F32.CWFn

@[expose] public section

namespace Mathri.Pi.F32.CR

open Mathri.LaneGeo Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {H : List (ℕ × ℕ)} {R : RegionTn} {s n0 cnt e0 E K : ℕ} {lin pt : Bool}

/-- The value of a lane. -/
noncomputable def tanV (lin : Bool) (e0 s n : ℕ) : ℝ := fTn lin (Real.pi * (n / 2 ^ s)) / 2 ^ e0

/-- The start and the step of a region, and the value of its lanes. -/
private theorem TanOK.setup (h : TanOK H R s n0 cnt e0 E K lin pt) :
    ∃ d : ℝ, UEnc R.G (2 ^ R.G.L * d) ∧
      TnEnc R.C R.G (Real.pi * (n0 / 2 ^ s)) (R.parts.getD 0 (0, 0, (0, 0))).2.2 ∧
      ∀ J < cnt, R.val (Real.pi * (n0 / 2 ^ s)) d J = tanV lin e0 s (n0 + J) := by
  have he := (tncfgOK_facts (RegionTn.cfg h.ok)).2.2.2.2.2.2
  have h0 : TnEnc R.C R.G (Real.pi * (n0 / 2 ^ s)) (R.parts.getD 0 (0, 0, (0, 0))).2.2 := by
    obtain ⟨q, hq⟩ := h.start
    unfold startOK at hq
    cases hl : R.G.lin
    · rw [hl] at hq
      exact tnEnc_of_q (C := R.C) (G := R.G) (s := s) (n := n0) hl he hq
    · rw [hl] at hq
      exact tnEnc_of_l (C := R.C) (G := R.G) (s := s) (n := n0) hl he hq
  have hv : ∀ d : ℝ, ∀ J : ℕ, (J : ℝ) * d = Real.pi * (J / 2 ^ s) →
      R.val (Real.pi * (n0 / 2 ^ s)) d J = tanV lin e0 s (n0 + J) := by
    intro d J hJ
    unfold RegionTn.val tanV
    rw [h.hlin, h.he0, hJ]; push_cast; ring_nf
  rcases h.geo with hg | ⟨hu, hc⟩
  · exact ⟨Real.pi / 2 ^ s, uenc_of_geo hg, h0, fun J _ => hv _ J (by ring)⟩
  · refine ⟨0, uenc_zero hu, h0, fun J hJ => hv _ J ?_⟩
    obtain rfl : J = 0 := by omega
    simp

/-- **A lane of a check of midpoints decides its value** `V`. -/
theorem TanOK.good (h : TanOK H R s n0 cnt e0 E K lin false) {J : ℕ} (hJ : J < cnt)
    (hJh : J ∉ R.hard) {b : ℝ} (hb0 : 0 ≤ b) (hbK : b ≤ K / 2 ^ 60 * tanV lin e0 s (n0 + J))
    (hbV : b ≤ tanV lin e0 s (n0 + J) / 2 ^ 30) :
    Model.roundAt fmt (tanV lin e0 s (n0 + J) - b) = Model.roundAt fmt (tanV lin e0 s (n0 + J) + b) := by
  obtain ⟨d, hU, h0, hv⟩ := h.setup
  have := RegionTn.good (d := d) h.ok h.hpt hU h0 (by rw [h.lanes]; exact hJ) hJh hb0
    (by rw [hv J hJ, h.hK, h.hM]; exact hbK) (by rw [hv J hJ, h.hKx, h.hMx]; exact hbK)
    (by rw [hv J hJ]; exact hbV)
  rwa [hv J hJ] at this

/-- **A lane of a check of points** has no binary32 number within `K·2^-60·V`. -/
theorem TanOK.far (h : TanOK H R s n0 cnt e0 E K lin true) {J : ℕ} (hJ : J < cnt)
    (hJh : J ∉ R.hard) {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |(n : ℝ) * 2 ^ e - tanV lin e0 s (n0 + J)| ≤ K / 2 ^ 60 * tanV lin e0 s (n0 + J)) :
    False := by
  obtain ⟨d, hU, h0, hv⟩ := h.setup
  rw [← hv J hJ] at hx
  exact RegionTn.far (d := d) h.ok h.hpt hU h0 (by rw [h.lanes]; exact hJ) hJh
    (by rw [h.hK, h.hM]) (by rw [h.hKx, h.hMx]) he hn hx

/-- **A hard lane**: the input `w` is `(n0 + J)·2^-s`, and `RN(tan(πa))` is the word `y`. -/
theorem TanOK.round_word (h : TanOK H R s n0 cnt e0 E K false false) {J dd N w y : ℕ}
    (hJ : J < cnt) (hh : R.hardOK J dd N = true)
    (hw : Mathri.F32.decodes w (((n0 + J : ℕ) : ℚ) / 2 ^ s) = true)
    (hy : Mathri.F32.decodes y ((N : ℚ) * 2 ^ ulpE ((E : ℤ) - 151 + dd) * 2 ^ e0) = true)
    (hE : 30 ≤ E) :
    Model.roundAt fmt (Real.tan (Real.pi * val (ExecFloat.Binary.ofNatBits w : Binary32))) =
      val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  obtain ⟨d, hU, h0, hv⟩ := h.setup
  obtain ⟨r1, r2⟩ := RegionTn.round (d := d) h.ok hU h0 (by rw [h.lanes]; exact hJ) hh
  rw [hv J hJ, h.hE] at r1 r2
  rw [(Mathri.F32.of_decodes hw).2, (Mathri.F32.of_decodes hy).2]
  have hq : ((((n0 + J : ℕ) : ℚ) / 2 ^ s : ℚ) : ℝ) = ((n0 + J : ℕ) : ℝ) / 2 ^ s := by push_cast; ring
  rw [hq]
  unfold tanV fTn at r1 r2
  simp only [Bool.false_eq_true, ↓reduceIte] at r1 r2
  generalize Real.tan (Real.pi * (((n0 + J : ℕ) : ℝ) / 2 ^ s)) = T at r1 r2 ⊢
  have h126 : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ ((E : ℤ) - 151 + dd) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hV : (2 : ℝ) ^ (-126 : ℤ) ≤ |T / 2 ^ e0| :=
    le_trans (h126.trans r2) (le_abs_self _)
  have hTe : T / 2 ^ e0 * 2 ^ (e0 : ℤ) = T := by rw [zpow_natCast]; field_simp
  have hT0 : 0 ≤ T / 2 ^ e0 := le_trans (zpow_pos (by norm_num) _).le (h126.trans r2)
  have hV' : (2 : ℝ) ^ (-126 : ℤ) ≤ |T / 2 ^ e0 * 2 ^ (e0 : ℤ)| := by
    rw [abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg hT0] at hV
    exact hV.trans (le_mul_of_one_le_right hT0 (one_le_zpow₀ (by norm_num) (by omega)))
  have := roundAt_mul_two_zpow (e0 : ℤ) hV hV'
  rw [hTe] at this
  rw [this, r1]
  push_cast
  rw [zpow_natCast]

end Mathri.Pi.F32.CR
