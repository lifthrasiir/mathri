/-
What a passing `Mathri.LaneGeo.blockSin` says: each lane `j` of the block, not listed, encloses
`2^P·(F(μ + j·d) + 16)` in a band (`blockSin_sound`), so `F(μ + j·d) ± b` round alike for every
`b` within the band's margin (`band_good`).
-/
module

public import Mathri.F32.SinRows
public import Mathri.F32.SinRound

@[expose] public section

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- The function of a check: `cos` or `sin`. -/
noncomputable def _root_.Mathri.LaneGeo.SinCfg.fn (C : SinCfg) (t : ℝ) : ℝ := if C.cos then Real.cos t else Real.sin t

/-- The scalars of `F(μ + u) = A·cos u + B·sin u`. -/
noncomputable def _root_.Mathri.LaneGeo.SinCfg.A (C : SinCfg) (μ : ℝ) : ℝ := if C.cos then Real.cos μ else Real.sin μ

noncomputable def _root_.Mathri.LaneGeo.SinCfg.B (C : SinCfg) (μ : ℝ) : ℝ := if C.cos then -Real.sin μ else Real.cos μ

private theorem _root_.Mathri.LaneGeo.SinCfg.fn_add (C : SinCfg) (μ u : ℝ) :
    C.fn (μ + u) = C.A μ * Real.cos u + C.B μ * Real.sin u := by
  unfold SinCfg.fn SinCfg.A SinCfg.B
  split
  · rw [Real.cos_add]; ring
  · rw [Real.sin_add]

private theorem _root_.Mathri.LaneGeo.SinCfg.abs_fn_le (C : SinCfg) (t : ℝ) : |C.fn t| ≤ 1 := by
  unfold SinCfg.fn; split
  · exact Real.abs_cos_le_one t
  · exact Real.abs_sin_le_one t

/-- `ab` encloses `2^P·A` and `2^P·B`. -/
private theorem _root_.Mathri.LaneGeo.SinCfg.ab_enc (C : SinCfg) {x : SQ} {μ : ℝ} (hx : SEnc C.P x μ) :
    ((C.ab x).cLo : ℝ) ≤ 2 ^ C.P * C.A μ ∧ 2 ^ C.P * C.A μ ≤ (C.ab x).cHi ∧
      ((C.ab x).sLo : ℝ) ≤ 2 ^ C.P * C.B μ ∧ 2 ^ C.P * C.B μ ≤ (C.ab x).sHi := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  unfold SinCfg.ab SinCfg.A SinCfg.B
  split
  · simp only [Int.cast_neg]; exact ⟨x1, x2, by linarith, by linarith⟩
  · exact ⟨x3, x4, x1, x2⟩

/-- The constant of a block is below `2^(P+5)`. -/
private theorem k0_lt {P : ℕ} {a b : ℤ} (ha : |a| < 2 ^ (P + 1)) (hb : |b| < 2 ^ (P + 1)) :
    ((16 * pow2 P : ℕ) - 2 * a - 2 * b : ℤ).natAbs < 2 ^ (P + 5) := by
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have e1 : ((16 * pow2 P : ℕ) : ℤ) = 16 * 2 ^ P := by rw [pow2_eq]; push_cast; rfl
  have e2 : (2 : ℤ) ^ (P + 1) = 2 * 2 ^ P := by rw [pow_succ]; ring
  have e5 : (2 : ℤ) ^ (P + 5) = 32 * 2 ^ P := by rw [pow_add]; norm_num; ring
  have hp : (0 : ℤ) < 2 ^ P := by positivity
  rw [e2] at a1 a2 b1 b2
  exact natAbs_of_abs (abs_lt.2 ⟨by rw [e5, e1]; linarith, by rw [e5, e1]; linarith⟩)

/-- The margin of a lane holds `2^P·(M·2^-54·|F| + h)`, `2^P·|F| ≤ hi`. -/
theorem hiMg_ge {P M H hi : ℕ} {F h : ℝ} (hF : 2 ^ P * |F| ≤ hi) (hH : 2 ^ P * h ≤ H) :
    2 ^ P * ((M : ℝ) / 2 ^ 54 * |F| + h) ≤ hiMg M H hi := by
  unfold hiMg
  rw [pow2_eq]
  have hd : (0 : ℝ) < 2 ^ 54 := by positivity
  have hfl : ((M : ℝ) * hi) / 2 ^ 54 < ((M * hi / 2 ^ 54 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd]
    have := Nat.lt_div_mul_add (a := M * hi) (Nat.two_pow_pos 54)
    have : ((M * hi : ℕ) : ℝ) < ((M * hi / 2 ^ 54 : ℕ) : ℝ) * 2 ^ 54 + 2 ^ 54 := by
      exact_mod_cast this
    push_cast at this; linarith
  push_cast
  have hM := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (α := ℝ) M)
  have : 2 ^ P * ((M : ℝ) / 2 ^ 54 * |F|) ≤ ((M : ℝ) * hi) / 2 ^ 54 := by
    rw [le_div_iff₀ hd]
    have e : 2 ^ P * ((M : ℝ) / 2 ^ 54 * |F|) * 2 ^ 54 = M * (2 ^ P * |F|) := by field_simp
    rw [e]; exact hM
  linarith

/-- The margin of a band holds `2^P·(M·2^-54·|F| + h)`, `2^P·|F| < 2^q'`. -/
private theorem bandMg_ge {P M H q' : ℕ} {F h : ℝ} (hF : 2 ^ P * |F| < 2 ^ q') (hH : 2 ^ P * h ≤ H) :
    2 ^ P * ((M : ℝ) / 2 ^ 54 * |F| + h) ≤ bandMg M H q' := by
  have := hiMg_ge (M := M) (H := H) (hi := 2 ^ q') (h := h) (by exact_mod_cast hF.le) hH
  unfold hiMg at this; unfold bandMg; rw [pow2_eq] at this ⊢; exact this

/-- **A block**: each lane `j < n` not listed encloses `2^P·(F(μ + j·d) + 16)` in a band. -/
theorem blockSin_sound {C : SinCfg} (hL : LinOK C.W C.P) {n : ℕ} {r : RQ} {f : ℕ → RQ} {d : ℝ}
    (hr : RowQ C.W n f r) (he : ∀ j < n, EncOff C.P (f j) (j * d))
    (hb : ∀ j < n, BndQ (C.P + 2) (f j)) {x : SQ} {μ : ℝ} (hx : SEnc C.P x μ) {qs ks : List ℕ}
    (h : blockSin C n r qs ks x = true) :
    ∀ j < n, j ∉ ks → ∃ q q' lo hi : ℕ, q' ≤ C.P + 4 ∧ BandOK C.M C.K0 C.H q q' lo hi ∧
      (lo : ℝ) ≤ 2 ^ C.P * (C.fn (μ + j * d) + 16) ∧ 2 ^ C.P * (C.fn (μ + j * d) + 16) ≤ hi := by
  intro j hj hks
  unfold blockSin at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hab, hg1⟩, hg2⟩, htop⟩, hbands⟩ := h
  set ab := C.ab x
  obtain ⟨n1, -, n3, -⟩ := SQ.bnd_natAbs hab
  obtain ⟨-, n2, -, n4⟩ := SQ.bnd_natAbs hab
  obtain ⟨a1, a2, a3, a4⟩ := SQ.bnd_abs hab
  have hk0l := k0_lt (P := C.P) a2 a4
  have hk0h := k0_lt (P := C.P) a1 a3
  have bc := fun j (hj : j < n) => And.intro (hb j hj).cLo (hb j hj).cHi
  have bs := fun j (hj : j < n) => And.intro (hb j hj).sLo (hb j hj).sHi
  obtain ⟨rl1, rl2, ll⟩ := linLo_row hL hr.cLo hr.cHi hr.sLo hr.sHi bc bs n1 n3 hk0l
  obtain ⟨rh1, rh2, lh⟩ := linHi_row hL hr.cLo hr.cHi hr.sLo hr.sHi bc bs n2 n4 hk0h
  have hG : C.P + 7 + 4 ≤ C.W := by have := hL.hPW; have := hL.hP; omega
  have ge1 := rowGe_sound hL.hW hG rl1 rl2 (fun j hj => (ll j hj).1) (fun j hj => (ll j hj).2) hg1
  have ge2 := rowGe_sound hL.hW hG rh1 rh2 (fun j hj => (lh j hj).1) (fun j hj => (lh j hj).2) hg2
  have hK0 : C.K0 = 16 * 2 ^ C.P := by unfold SinCfg.K0; rw [pow2_eq]
  obtain ⟨q, q', hq', hok⟩ := bandsOK_sound hL.hW (by omega) (row_sub hL.hW rl1 rl2 ge1)
    (row_sub hL.hW rh1 rh2 ge2) (fun k hk => by have := (ll k hk).1; omega)
    (fun k hk => by have := (lh k hk).1; omega)
    (fun q' hq' => by
      rw [hK0]
      have : 2 ^ q' ≤ 2 ^ (C.P + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have e : 2 ^ (C.P + 7) = 2 ^ C.P * 128 := by rw [pow_add]; rfl
      have e' : 2 ^ (C.P + 4) = 2 ^ C.P * 16 := by rw [pow_add]; rfl
      omega)
    hG qs.tail (qs.headD 0) 0 (by omega) (fun j => by rw [lane_zero']; omega)
    (fun k _ _ h1 => by rw [lane_zero'] at h1; exact absurd h1 (by decide)) hbands j hj hks
  refine ⟨q, q', _, _, by omega, hok, ?_, ?_⟩
  all_goals
    obtain ⟨e1, e2, e3, e4⟩ := he j hj
    obtain ⟨b1, b2, b3, b4⟩ := C.ab_enc hx
    have hP : (0 : ℝ) < 2 ^ C.P := by positivity
    have h16 : (((16 * pow2 C.P : ℕ) : ℤ) : ℝ) = 16 * 2 ^ C.P := by rw [pow2_eq]; push_cast; ring
    have e : 2 ^ C.P * (Real.cos (j * d) + 2) * (2 ^ C.P * C.A μ) / 2 ^ C.P +
        2 ^ C.P * (Real.sin (j * d) + 2) * (2 ^ C.P * C.B μ) / 2 ^ C.P +
        2 ^ C.P * (16 - 2 * C.A μ - 2 * C.B μ) = 2 ^ C.P * (C.fn (μ + j * d) + 16) := by
      rw [C.fn_add]; field_simp; ring
  · rw [sub_real (ge1 j hj), ← e]
    refine linLoN_le e1 e2 e3 e4 b1 b3 ?_
    rw [Int.cast_sub, Int.cast_sub, h16]; push_cast; linarith
  · rw [sub_real (ge2 j hj), ← e]
    refine le_linHiN e1 e2 e3 e4 b2 b4 ?_
    rw [Int.cast_sub, Int.cast_sub, h16]; push_cast; linarith

/-- The margin of a band holds `2^P·b` for `b ≤ M·2^-54·|F| + h`. -/
theorem band_mg {P K0 M H q q' lo hi : ℕ} (hK0 : K0 = 16 * 2 ^ P)
    (hq' : q' ≤ P + 4) (hok : BandOK M K0 H q q' lo hi) {F h b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (F + 16)) (hhi : 2 ^ P * (F + 16) ≤ hi) (hH : 2 ^ P * h ≤ H)
    (hb : b ≤ (M : ℝ) / 2 ^ 54 * |F| + h) : 2 ^ P * b ≤ bandMg M H q' := by
  have hP0 : (0 : ℝ) < 2 ^ P := by positivity
  have hF : 2 ^ P * |F| < 2 ^ q' := by
    have hq0 : 2 ^ q' ≤ K0 := by
      rw [hK0]; calc 2 ^ q' ≤ 2 ^ (P + 4) := Nat.pow_le_pow_right (by decide) hq'
        _ = 16 * 2 ^ P := by rw [pow_add]; ring
    obtain ⟨-, hqq, -, hband, -⟩ := hok
    rcases hband with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · have c1 : ((K0 + 2 ^ q : ℕ) : ℝ) ≤ lo := by exact_mod_cast b1
      have c2 : (hi : ℝ) < ((K0 + 2 ^ q' : ℕ) : ℝ) := by exact_mod_cast b2
      rw [hK0] at c1 c2; push_cast at c1 c2
      have : 0 ≤ F := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) q]
      rw [abs_of_nonneg this]; linarith
    · have hq1 : 2 ^ q ≤ 2 ^ q' := Nat.pow_le_pow_right (by decide) (by omega)
      have n1 : K0 + 1 ≤ lo + 2 ^ q' := by omega
      have n2 : hi + 2 ^ q < K0 + 1 := by omega
      have c1 : ((K0 + 1 : ℕ) : ℝ) ≤ ((lo + 2 ^ q' : ℕ) : ℝ) := by exact_mod_cast n1
      have c2 : ((hi + 2 ^ q : ℕ) : ℝ) < ((K0 + 1 : ℕ) : ℝ) := by exact_mod_cast n2
      rw [hK0] at c1 c2; push_cast at c1 c2
      have hq1' : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      have : F ≤ 0 := by
        by_contra hc; have := mul_pos hP0 (lt_of_not_ge hc); linarith
      rw [abs_of_nonpos this]; linarith
  calc 2 ^ P * b ≤ 2 ^ P * ((M : ℝ) / 2 ^ 54 * |F| + h) := by gcongr
    _ ≤ bandMg M H q' := bandMg_ge hF hH

/-- **A lane in a band decides its input**: `F ± b` round alike for `b ≤ M·2^-54·|F| + h`. -/
theorem band_good {P K0 M H q q' lo hi : ℕ} (hK0 : K0 = 16 * 2 ^ P) (hP : P ≤ 140)
    (hq' : q' ≤ P + 4) (hok : BandOK M K0 H q q' lo hi) {F h b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (F + 16)) (hhi : 2 ^ P * (F + 16) ≤ hi) (hH : 2 ^ P * h ≤ H)
    (hb0 : 0 ≤ b) (hb : b ≤ (M : ℝ) / 2 ^ 54 * |F| + h) :
    Model.roundAt fmt (F - b) = Model.roundAt fmt (F + b) :=
  band_round hK0 hP hq' hok hlo hhi hb0 (band_mg hK0 hq' hok hlo hhi hH hb)

end Mathri.F32
