/-
What a passing `Mathri.LaneGeo.checkSin` and `Mathri.LaneGeo.laneSin` say about their lanes: the
function `F` (`sin` or `cos`) at lane `J`, `μ + J·d`, rounds alike at both ends of
`F ± (M·2^-54·|F| + h)`, for every `h` with `2^P·h ≤ H` (`RoundOKM`; `RoundOK` for the axioms'
`M = 25`). `checkSin_band` is the band of each lane, which `Mathri.F32.SinCell` turns into a cell
of the 25-bit grid.
-/
module

public import Mathri.F32.SinBlock

@[expose] public section

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- Both ends of `F ± (25·2^-54·|F| + h)` round alike. -/
def RoundOK (F h : ℝ) : Prop :=
  Model.roundAt fmt (F - (25 / 2 ^ 54 * |F| + h)) = Model.roundAt fmt (F + (25 / 2 ^ 54 * |F| + h))

/-- Both ends of `F ± (M·2^-54·|F| + h)` round alike. -/
def RoundOKM (M : ℕ) (F h : ℝ) : Prop :=
  Model.roundAt fmt (F - ((M : ℝ) / 2 ^ 54 * |F| + h)) =
    Model.roundAt fmt (F + ((M : ℝ) / 2 ^ 54 * |F| + h))

theorem roundOKM_25 {F h : ℝ} : RoundOKM 25 F h ↔ RoundOK F h := by
  unfold RoundOKM RoundOK; norm_num

private theorem RoundOKM.neg {M : ℕ} {F h : ℝ} (hF : RoundOKM M (-F) h) : RoundOKM M F h := by
  unfold RoundOKM at *
  rw [abs_neg] at hF
  rw [show F - ((M : ℝ) / 2 ^ 54 * |F| + h) = -(-F + ((M : ℝ) / 2 ^ 54 * |F| + h)) by ring,
    show F + ((M : ℝ) / 2 ^ 54 * |F| + h) = -(-F - ((M : ℝ) / 2 ^ 54 * |F| + h)) by ring,
    Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, hF]

/-! ## One lane -/

/-- A lane of positive `F`, checked alone. -/
private theorem sepOne_ok {P M H q lo hi : ℕ} (hP : P ≤ 140) (h : sepOne M H q lo hi = true)
    {F h' : ℝ} (hlo : (lo : ℝ) ≤ 2 ^ P * F) (hhi : 2 ^ P * F ≤ hi) (hH : 2 ^ P * h' ≤ H)
    (h0 : 0 ≤ h') : RoundOKM M F h' := by
  have hF : 0 ≤ F := by
    have : (0 : ℝ) ≤ lo := Nat.cast_nonneg _
    have hP0 : (0 : ℝ) < 2 ^ P := by positivity
    by_contra hc; have := mul_pos hP0 (neg_pos.2 (lt_of_not_ge hc)); linarith
  refine sep_round hP h hlo hhi (by positivity) (hiMg_ge ?_ hH)
  rw [abs_of_nonneg hF]; exact hhi

/-- `C.val` encloses `2^P·F`. -/
theorem _root_.Mathri.LaneGeo.SinCfg.val_enc (C : SinCfg) {x : SQ} {t : ℝ} (hx : SEnc C.P x t) :
    ((C.val x).1 : ℝ) ≤ 2 ^ C.P * C.fn t ∧ 2 ^ C.P * C.fn t ≤ (C.val x).2 := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  unfold SinCfg.val SinCfg.fn
  split
  · exact ⟨x1, x2⟩
  · exact ⟨x3, x4⟩

/-- `laneAt` encloses lane `j`. -/
theorem laneAt_enc {P : ℕ} {cs ds : List SQ} {x0 : SQ} {μ d : ℝ} (hcs : SEncList P cs d)
    (hds : SEncList P ds (2 ^ cs.length * d)) (hx0 : SEnc P x0 μ) {j : ℕ}
    (hj : j / 2 ^ cs.length < 2 ^ ds.length) : SEnc P (laneAt P cs ds x0 j) (μ + j * d) := by
  unfold laneAt
  have h1 := rgeoS_enc ds x0 μ _ _ hx0 hds hj
  have h2 := rgeoS_enc cs _ _ d (j % 2 ^ cs.length) h1 hcs (Nat.mod_lt _ (Nat.two_pow_pos _))
  have e : μ + ((j / 2 ^ cs.length : ℕ) : ℝ) * (2 ^ cs.length * d) +
      ((j % 2 ^ cs.length : ℕ) : ℝ) * d = μ + j * d := by
    have := Nat.div_add_mod j (2 ^ cs.length)
    have : (j : ℝ) = (2 ^ cs.length : ℕ) * ((j / 2 ^ cs.length : ℕ) : ℝ) + (j % 2 ^ cs.length : ℕ) := by
      exact_mod_cast this.symm
    rw [this]; push_cast; ring
  rw [← e]; exact h2

/-- **A lane checked alone** (`laneSin`). -/
theorem laneSin_sound {C : SinCfg} (hP : C.P ≤ 140) {cs ds : List SQ} {x0 : SQ} {μ d : ℝ}
    (hcs : SEncList C.P cs d) (hds : SEncList C.P ds (2 ^ cs.length * d)) (hx0 : SEnc C.P x0 μ)
    {j q : ℕ} (hj : j / 2 ^ cs.length < 2 ^ ds.length) (h : laneSin C cs ds x0 j q = true) {h' : ℝ}
    (hH : 2 ^ C.P * h' ≤ C.H) (h0 : 0 ≤ h') : RoundOKM C.M (C.fn (μ + j * d)) h' := by
  obtain ⟨v1, v2⟩ := C.val_enc (laneAt_enc hcs hds hx0 hj)
  unfold laneSin at h
  dsimp only at h
  generalize C.val (laneAt C.P cs ds x0 j) = v at h v1 v2
  split at h
  · rename_i hpos
    have hp2 : (0 : ℝ) < v.2 := by
      have : (0 : ℝ) < v.1 := by exact_mod_cast hpos
      linarith
    refine sepOne_ok hP h ?_ ?_ hH h0
    · rw [toNat_real hpos.le]; exact v1
    · rw [toNat_real (by exact_mod_cast hp2.le)]; exact v2
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hneg, h⟩ := h
    have hn2 : v.2 < 0 := by omega
    have hn1 : v.1 < 0 := by
      have : (v.2 : ℝ) < 0 := by exact_mod_cast hn2
      have : (v.1 : ℝ) < 0 := by linarith
      exact_mod_cast this
    refine RoundOKM.neg (sepOne_ok hP h ?_ ?_ hH h0)
    · rw [toNat_real (by omega)]; push_cast; linarith
    · rw [toNat_real (by omega)]; push_cast; linarith

/-! ## A region -/

private theorem row_one {W : ℕ} {v : ℕ} (hv : v < 2 ^ W) : Row W 1 (fun _ => v) v := by
  refine ⟨by simpa using hv, fun k hk => ?_⟩
  have : k = 0 := by omega
  subst this
  rw [lane_eq]; simp [Nat.mod_eq_of_lt hv]

private theorem blocksSin_at {C : SinCfg} {n : ℕ} {r : RQ} {x0 : SQ} {ds : List SQ}
    {exc : List (ℕ × ℕ)} : ∀ (qss : List (List ℕ)) (b : ℕ), blocksSin C n r x0 ds exc b qss = true →
      ∀ b', b ≤ b' → b' < b + qss.length →
        ∃ qs, blockSin C n r qs (excAt exc b') (rgeoS C.P x0 ds b') = true
  | [], b, _, b', h1, h2 => by simp at h2; omega
  | qs :: qss, b, h, b', h1, h2 => by
    simp only [blocksSin, Bool.and_eq_true] at h
    by_cases e : b' = b
    · subst e; exact ⟨qs, h.1⟩
    · exact blocksSin_at qss (b + 1) h.2 b' (by omega) (by simp at h2; omega)

/-- **A region, by bands**: every lane `J = b·2^L + j` of the blocks `b0 ≤ b < b0 + |qss|`, not
listed in `exc`, lies in a band at `μ + J·d`. -/
theorem checkSin_band {C : SinCfg} (hP : C.P ≤ 140) {cs ds : List SQ} {x0 : SQ}
    {exc : List (ℕ × ℕ)} {b0 : ℕ} {qss : List (List ℕ)} {μ d : ℝ} (hcs : SEncList C.P cs d)
    (hds : SEncList C.P ds (2 ^ cs.length * d)) (hx0 : SEnc C.P x0 μ)
    (hb : b0 + qss.length ≤ 2 ^ ds.length) (h : checkSin C cs ds x0 exc b0 qss = true)
    {b j : ℕ} (hb0 : b0 ≤ b) (hb1 : b < b0 + qss.length) (hj : j < 2 ^ cs.length)
    (hx : (b, j) ∉ exc) :
    ∃ q q' lo hi : ℕ, q' ≤ C.P + 4 ∧ BandOK C.M C.K0 C.H q q' lo hi ∧
      (lo : ℝ) ≤ 2 ^ C.P * (C.fn (μ + (b * 2 ^ cs.length + j : ℕ) * d) + 16) ∧
      2 ^ C.P * (C.fn (μ + (b * 2 ^ cs.length + j : ℕ) * d) + 16) ≤ hi := by
  unfold checkSin at h
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hrows, hW⟩, h30⟩, -⟩, -⟩, hblocks⟩ := h
  have hL : LinOK C.W C.P := ⟨by omega, hW, by omega⟩
  have b3 : 3 * 2 ^ C.P < 2 ^ C.W := by
    calc 3 * 2 ^ C.P < 2 ^ 2 * 2 ^ C.P := by have := Nat.two_pow_pos C.P; omega
      _ = 2 ^ (C.P + 2) := by rw [← pow_add, Nat.add_comm]
      _ ≤ 2 ^ C.W := Nat.pow_le_pow_right (by decide) (by omega)
  have b2 : 2 * 2 ^ C.P < 2 ^ C.W := by omega
  have hr : RowQ C.W 1 (fun _ => RQ.base C.P) (RQ.base C.P) := by
    unfold RQ.base; rw [pow2_eq]
    exact ⟨row_one b3, row_one b3, row_one b2, row_one b2⟩
  have he0 : ∀ j : ℕ, j < 1 → EncOff C.P (RQ.base C.P) ((j : ℝ) * d) := by
    intro j hj
    have : j = 0 := by omega
    subst this
    unfold EncOff RQ.base; rw [pow2_eq]; push_cast; simp only [zero_mul, Real.cos_zero,
      Real.sin_zero]
    refine ⟨le_of_eq ?_, le_of_eq ?_, le_of_eq ?_, le_of_eq ?_⟩ <;> ring
  obtain ⟨g, hg, hge, hgb⟩ := sinRows_spec hL cs 1 _ true _ d one_pos hr he0
    (by rw [Nat.cast_one, one_mul]; exact hcs) hrows
  rw [Nat.one_mul] at hg hge hgb
  obtain ⟨qs, hq⟩ := blocksSin_at qss b0 hblocks b hb0 hb1
  rw [← pow2_eq] at hg
  have hge' : ∀ j < pow2 cs.length, EncOff C.P (g j) (j * d) := by rw [pow2_eq]; exact hge
  have hgb' : ∀ j < pow2 cs.length, BndQ (C.P + 2) (g j) := by rw [pow2_eq]; exact hgb
  have hxb := rgeoS_enc ds x0 μ _ b hx0 hds (by omega)
  have hjx : j ∉ excAt exc b := fun hm => hx (mem_excAt.1 hm)
  obtain ⟨q, q', lo, hi, hq', hok, hlo, hhi⟩ := blockSin_sound hL hg hge' hgb' hxb hq j (by rw [pow2_eq]; exact hj) hjx
  have e : μ + (b : ℝ) * (2 ^ cs.length * d) + j * d = μ + (b * 2 ^ cs.length + j : ℕ) * d := by
    push_cast; ring
  rw [e] at hlo hhi
  exact ⟨q, q', lo, hi, hq', hok, hlo, hhi⟩

/-- **A region**: every lane `J = b·2^L + j` of the blocks `b0 ≤ b < b0 + |qss|`, not listed in
`exc`, at `μ + J·d`. -/
theorem checkSin_sound {C : SinCfg} (hP : C.P ≤ 140) {cs ds : List SQ} {x0 : SQ}
    {exc : List (ℕ × ℕ)} {b0 : ℕ} {qss : List (List ℕ)} {μ d : ℝ} (hcs : SEncList C.P cs d)
    (hds : SEncList C.P ds (2 ^ cs.length * d)) (hx0 : SEnc C.P x0 μ)
    (hb : b0 + qss.length ≤ 2 ^ ds.length) (h : checkSin C cs ds x0 exc b0 qss = true)
    {b j : ℕ} (hb0 : b0 ≤ b) (hb1 : b < b0 + qss.length) (hj : j < 2 ^ cs.length)
    (hx : (b, j) ∉ exc) {h' : ℝ} (hH : 2 ^ C.P * h' ≤ C.H) (h0 : 0 ≤ h') :
    RoundOKM C.M (C.fn (μ + (b * 2 ^ cs.length + j : ℕ) * d)) h' := by
  obtain ⟨q, q', lo, hi, hq', hok, hlo, hhi⟩ :=
    checkSin_band hP hcs hds hx0 hb h hb0 hb1 hj hx
  have hK0 : C.K0 = 16 * 2 ^ C.P := by unfold SinCfg.K0; rw [pow2_eq]
  unfold RoundOKM
  exact band_good hK0 hP hq' hok hlo hhi hH (by positivity) le_rfl

end Mathri.F32
