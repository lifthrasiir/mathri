/-
The table-maker's dilemma of the binary32 `log`, from the output side: what the regions of
`Mathri.Log.F32.CR.Cert` say about `RN(log v ± b(v))`.

* `mid_of_ne`: if `V - b` and `V + b` round apart, a midpoint of the grid of `V`'s binade lies
  within `b` of `V`.
* `exp_near`, `margin_bound`: then `v = e^(±V)` lies within the margin of the lane `e^(±μ)` of that
  midpoint.
* `good_lanes`: so `v` is `Good` unless an excepted lane is near it, and then `v` is listed.
-/
import Mathri.F32.ScalePt
import Mathri.Log.F32.CR.TMDCell
import Mathri.Log.F32.CR.Cert

namespace Mathri.Log.F32.CR

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The midpoint near `|log v|` -/

/-- **If `V - b` and `V + b` round apart**, a midpoint `(2^24 + 2i + 1)·2^(KB-24)` of the binade
`2^KB` of `V` lies within `b` of `V`. -/
theorem mid_of_ne {V b : ℝ} {KB : ℤ} (hKB : -125 ≤ KB) (h1 : (2 : ℝ) ^ KB ≤ V)
    (h2 : V < 2 ^ (KB + 1)) (hb0 : 0 ≤ b) (hb : b ≤ V / 2 ^ 30)
    (hne : Model.roundAt fmt (V - b) ≠ Model.roundAt fmt (V + b)) :
    ∃ i : ℕ, i < 2 ^ 23 ∧ |V - (2 ^ 24 + 2 * i + 1) * 2 ^ (KB - 24)| ≤ b := by
  by_contra hno
  push Not at hno
  apply hne
  set u : ℝ := 2 ^ (KB - 23) with hu
  have hu0 : 0 < u := two_zpow_pos' _
  have hU : ulpE KB = KB - 23 := by unfold ulpE; omega
  have hKB : (2 : ℝ) ^ KB = 2 ^ 23 * u := by
    rw [hu, show KB = 23 + (KB - 23) by ring, zpow_add₀ (by norm_num)]; norm_num
  have hKB1 : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * u := by rw [zpow_add_one₀ (by norm_num), hKB]; ring
  have hmid : ∀ i : ℕ, (2 ^ 24 + 2 * (i : ℝ) + 1) * 2 ^ (KB - 24) = (2 ^ 23 + i + 1 / 2) * u := by
    intro i
    rw [hu, show KB - 23 = KB - 24 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  -- `b` is far below an ulp
  have hbu : 64 * b < u := by
    have : V < 2 ^ 30 * (u / 64) := by rw [hKB1] at h2; linarith only [h2]
    have : b < u / 64 := by
      rw [le_div_iff₀ (by norm_num)] at hb; nlinarith only [hb, this]
    linarith only [this]
  set t := V / u + 1 / 2
  set N := ⌊t⌋₊
  have ht0 : 0 ≤ t := add_nonneg (div_nonneg (le_trans (two_zpow_pos' _).le h1) hu0.le) (by norm_num)
  have hN1 : (N : ℝ) ≤ t := Nat.floor_le ht0
  have hN2 : t < N + 1 := Nat.lt_floor_add_one t
  have hVu : V = (t - 1 / 2) * u := by simp only [t]; field_simp; ring
  have hVlo : (N - 1 / 2) * u ≤ V := by rw [hVu]; nlinarith only [hN1, hu0]
  have hVhi : V < (N + 1 / 2) * u := by rw [hVu]; nlinarith only [hN2, hu0]
  have hNlo : 2 ^ 23 ≤ N := by
    have : (2 : ℝ) ^ 23 < N + 1 := by
      have : (2 ^ 23 * u : ℝ) < (N + 1 / 2) * u + u / 2 := by linarith only [hKB, h1, hVhi, hu0]
      nlinarith only [this, hu0]
    have : 2 ^ 23 < N + 1 := by exact_mod_cast this
    omega
  have hNhi : N ≤ 2 ^ 24 := by
    have : (N : ℝ) < 2 ^ 24 + 1 := by
      have : (N - 1 / 2) * u < 2 ^ 24 * u := by linarith only [hVlo, h2, hKB1]
      nlinarith only [this, hu0]
    have : N < 2 ^ 24 + 1 := by exact_mod_cast this
    omega
  -- `V + b` stays below the midpoint above
  have hup : V + b < (N + 1 / 2) * u := by
    rcases Nat.lt_or_ge N (2 ^ 24) with h | h
    · have := hno (N - 2 ^ 23) (by omega)
      rw [hmid, show ((N - 2 ^ 23 : ℕ) : ℝ) = N - 2 ^ 23 by rw [Nat.cast_sub hNlo]; norm_num,
        abs_sub_comm, abs_of_pos (by linarith only [hVhi])] at this
      linarith only [this]
    · have : (N : ℝ) = 2 ^ 24 := by exact_mod_cast le_antisymm hNhi h
      rw [this]; rw [hKB1] at h2; linarith only [h2, hbu, hu0]
  -- `V - b` stays above the midpoint below
  have hdn : (N - 1 / 2) * u < V - b := by
    rcases Nat.lt_or_ge (2 ^ 23) N with h | h
    · have := hno (N - 1 - 2 ^ 23) (by omega)
      rw [hmid, show ((N - 1 - 2 ^ 23 : ℕ) : ℝ) = N - 1 - 2 ^ 23 by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num] at this
      rw [abs_of_nonneg (by linarith only [hVlo])] at this
      linarith only [this]
    · have : (N : ℝ) = 2 ^ 23 := by exact_mod_cast le_antisymm h hNlo
      rw [this]; linarith only [h1, hKB, hbu, hu0]
  refine good_of_near (by omega) h1 (by rwa [show KB + 1 = KB + 1 by rfl]) hb0 hb (N := N) ?_
  intro z hz
  rw [hU, ← hu, abs_lt]
  rcases hz with rfl | rfl <;> constructor <;> linarith only [hup, hdn, hb0]

/-! ## The margin of a lane -/

/-- `|e^y - e^μ| ≤ e^μ·(b + b²)` for `|y - μ| ≤ b ≤ 1`. -/
theorem exp_near {y μ b : ℝ} (h : |y - μ| ≤ b) (hb : b ≤ 1) :
    |Real.exp y - Real.exp μ| ≤ Real.exp μ * (b + b ^ 2) := by
  have e : Real.exp y - Real.exp μ = Real.exp μ * (Real.exp (y - μ) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos μ)]
  gcongr
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := y - μ) (h.trans hb)
  have h2 : (y - μ) ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc |Real.exp (y - μ) - 1| = |(Real.exp (y - μ) - 1 - (y - μ)) + (y - μ)| := by ring_nf
    _ ≤ |Real.exp (y - μ) - 1 - (y - μ)| + |y - μ| := abs_add_le _ _
    _ ≤ b + b ^ 2 := by linarith only [h1, h2, h]

/-- The relative distance `b + b²` is within the lanes' margin `(64c + 1)·w/2^58` when
`b ≤ c·2^-53·V`, `V ≤ 2w + b`, `c ≤ 9` and `w ≤ 64`. -/
theorem margin_bound {b V c w : ℝ} (hc0 : 0 ≤ c) (hc9 : c ≤ 9) (hw : 0 < w) (hw6 : w ≤ 64)
    (hb0 : 0 ≤ b) (hbV : b ≤ c / 2 ^ 53 * V) (hV : V ≤ 2 * w + b) :
    b + b ^ 2 ≤ (64 * c + 1) * w / 2 ^ 58 := by
  have hB : b * (2 ^ 53 - 9) ≤ 2 * c * w := by
    have : b * 2 ^ 53 ≤ c * V := by
      have := mul_le_mul_of_nonneg_right hbV (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      rwa [show c / 2 ^ 53 * V * 2 ^ 53 = c * V by field_simp] at this
    have : c * V ≤ c * (2 * w + b) := mul_le_mul_of_nonneg_left hV hc0
    have : c * b ≤ 9 * b := mul_le_mul_of_nonneg_right hc9 hb0
    nlinarith only [this, ‹b * 2 ^ 53 ≤ c * V›, ‹c * V ≤ c * (2 * w + b)›]
  have hcw : c * w ≤ 9 * 64 := mul_le_mul hc9 hw6 hw.le (by norm_num)
  have hsmall : b ≤ 1 / 2 ^ 42 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [hB, hcw, hb0]
  have hsq : b ^ 2 ≤ b / 2 ^ 42 := by
    rw [sq]; calc b * b ≤ b * (1 / 2 ^ 42) := mul_le_mul_of_nonneg_left hsmall hb0
      _ = b / 2 ^ 42 := by ring
  rw [le_div_iff₀ (by norm_num)]
  have key : 2 * c * (1 + 1 / 2 ^ 42) * 2 ^ 58 ≤ (64 * c + 1) * (2 ^ 53 - 9) := by
    nlinarith only [hc9, hc0]
  have : (b + b ^ 2) * (2 ^ 53 - 9) ≤ 2 * c * w * (1 + 1 / 2 ^ 42) := by
    have : (b + b ^ 2) * (2 ^ 53 - 9) ≤ b * (2 ^ 53 - 9) * (1 + 1 / 2 ^ 42) := by
      nlinarith only [hsq, hb0]
    nlinarith only [this, hB]
  nlinarith only [this, key, hw]

/-! ## The regions -/

/-- The regions of `log x > 0` start at the first midpoint and reach `128·log 2`. -/
theorem pos_facts : ∀ k, k ≤ 30 → Cert.posq0 k = 2 ^ 24 + 1 ∧
    (if k < 30 then 2 ^ 23 else 3240473) ≤ (Cert.pos k).nb * 2 ^ 16 := by
  decide +kernel

/-- The regions of `log x < 0` start at the odd `q0` at or above `149·log 2` and reach the first
midpoint. -/
theorem neg_facts : ∀ k, k ≤ 30 → Cert.negq0 k % 2 = 1 ∧ 2 ^ 24 + 1 ≤ Cert.negq0 k ∧
    (Cert.negq0 k - 2 ^ 24 - 1) / 2 < (Cert.neg k).nb * 2 ^ 16 ∧
    (if k < 30 then 2 ^ 25 - 1 else 27073951) ≤ Cert.negq0 k := by
  decide +kernel

/-- The constants of a region enclose `A = e^(±q0·2^(k-48))·2^kn/2^kp` and `ρ = e^(2^(k+1-48))`. -/
theorem constEnc {R : RegionS} {neg : Bool} {k q0 kp kn : ℕ} (h : Cert.LogOK R neg k q0 kp kn) :
    ConstEnc 96 R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi
      (Real.exp (expArg neg (q0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp) (Real.exp (2 ^ (k + 1) / 2 ^ 48)) := by
  obtain ⟨hl, hc⟩ := expListOK_sound _ _ _ h.cs
  have hr := expOK_sound h.r
  have ha := expOK_sound h.a
  have hk : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 ^ (k + 1) := by push_cast; ring
  have er : Real.exp (expArg false (2 ^ (k + 17))) = Real.exp (2 ^ (k + 1) / 2 ^ 48) ^ 2 ^ 16 := by
    rw [← Real.exp_nat_mul]; unfold expArg; congr 1; push_cast; ring
  simp only [pow_zero, mul_one, div_one, er] at hr
  refine ⟨(Real.exp_pos _).le, by positivity, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have := (hc i hi (hl ▸ hi)).1; rwa [hk] at this
  · have := (hc i (hl ▸ hi) hi).2; rwa [hk] at this
  · calc _ ≤ _ := ha.1
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := ha.2
  · rw [h.len]; exact hr.1
  · rw [h.len]; exact hr.2

/-- Lane `J` of a region holds `e^((±q0 + 2J)·2^(k-48))`. -/
theorem region_val {R : RegionS} {neg : Bool} {k q0 kp kn : ℕ} (h : Cert.LogOK R neg k q0 kp kn)
    (J : ℕ) :
    Real.exp (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48) =
      Real.exp (expArg neg (q0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp *
        Real.exp (2 ^ (k + 1) / 2 ^ 48) ^ J * 2 ^ ((R.E0 : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn * 2 ^ ((R.E0 : ℤ) - 150) / 2 ^ kp = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.E0 : ℤ) - 150) - kp = 0 := by have := h.E0; omega
    rw [this, zpow_zero]
  have hx : Real.exp (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48) =
      Real.exp (expArg neg (q0 * 2 ^ k)) * Real.exp (2 ^ (k + 1) / 2 ^ 48) ^ J := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; unfold expArg; congr 1; push_cast; ring
  rw [hx]
  calc _ = Real.exp (expArg neg (q0 * 2 ^ k)) * Real.exp (2 ^ (k + 1) / 2 ^ 48) ^ J *
        (2 ^ kn * 2 ^ ((R.E0 : ℤ) - 150) / 2 ^ kp) := by rw [hE, mul_one]
    _ = _ := by ring

/-- **A lane of a region keeps `v` away**: if `v = n·2^e` lies within `e^μ·(b + b²)` of the lane
`J`, `b + b² ≤ (logK k)/2^(82-k)`, then an excepted lane is near `v` and `v` is listed. -/
theorem lane_listed {R : RegionS} {neg : Bool} {k q0 kp kn : ℕ} (h : Cert.LogOK R neg k q0 kp kn)
    {J : ℕ} (hJ : J < R.nb * 2 ^ 16) {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48)| ≤
      Real.exp (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48) * β) :
    ∃ N E dd : ℕ, v = N * 2 ^ ((E : ℤ) - 151 + dd - 23) ∧ -126 ≤ (E : ℤ) - 151 + dd ∧
      2 ^ 23 ≤ N ∧ N < 2 ^ 24 ∧ Cert.listed ((E + dd - 24) * 2 ^ 23 + (N - 2 ^ 23)) = true := by
  have hc := constEnc h
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  have hV := region_val h J
  set V := Real.exp (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48)
  have hm : V * β ≤ R.C.K / 2 ^ R.C.M * V := by
    rw [h.C]; dsimp only
    have hV0 : 0 < V := Real.exp_pos _
    calc V * β ≤ V * ((logK k : ℝ) / 2 ^ (82 - k)) := by gcongr
      _ = _ := by ring
  rw [hv] at hx
  by_cases hexc : (J / 2 ^ R.cLo.length, J % 2 ^ R.cLo.length) ∈ R.exc
  · rw [h.len] at hexc
    obtain ⟨dd, N, E, hok, hl⟩ := h.exc _ hexc
    rw [Nat.div_add_mod'] at hok hl
    obtain ⟨hv', hKB, hN1, hN2, hit⟩ := RegionS.near h.parts h.ok hc hok hV hm he hn hx
    rcases hl with hl | hl
    · rw [hit] at hl; exact absurd hl (by decide)
    · exact ⟨N, E, dd, hv.trans hv', hKB, hN1, hN2, hl⟩
  · exact (RegionS.far h.ok (by rw [h.C]) hc (by rwa [h.len]) hexc hV hm he hn hx).elim

/-- `lane_listed` for the midpoint `μ = (2^24 + 2i + 1)·2^(k-48)` of `log x > 0`. -/
theorem listed_pos {k i : ℕ} (hk : k ≤ 30) (hi : i < (if k < 30 then 2 ^ 23 else 3240473))
    {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp ((2 ^ 24 + 2 * i + 1) * 2 ^ k / 2 ^ 48)| ≤
      Real.exp ((2 ^ 24 + 2 * i + 1) * 2 ^ k / 2 ^ 48) * β) :
    ∃ N E dd : ℕ, v = N * 2 ^ ((E : ℤ) - 151 + dd - 23) ∧ -126 ≤ (E : ℤ) - 151 + dd ∧
      2 ^ 23 ≤ N ∧ N < 2 ^ 24 ∧ Cert.listed ((E + dd - 24) * 2 ^ 23 + (N - 2 ^ 23)) = true := by
  obtain ⟨hq, hnb⟩ := pos_facts k hk
  have hJ : i < (Cert.pos k).nb * 2 ^ 16 := by split_ifs at hi hnb <;> omega
  apply lane_listed (Cert.pos_spec k hk).1 hJ hβ hv he hn
  have e : (if false = true then (-1 : ℝ) else 1) * ((Cert.posq0 k : ℕ) : ℝ) + 2 * (i : ℝ) =
      2 ^ 24 + 2 * i + 1 := by
    rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  rw [e]; exact hx

/-- `lane_listed` for the midpoint `-μ`, `μ = (2^24 + 2i + 1)·2^(k-48)`, of `log x < 0`. -/
theorem listed_neg {k i : ℕ} (hk : k ≤ 30)
    (hi : 2 ^ 24 + 2 * i + 1 ≤ (if k < 30 then 2 ^ 25 - 1 else 27073951))
    {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (-((2 ^ 24 + 2 * i + 1) * 2 ^ k / 2 ^ 48))| ≤
      Real.exp (-((2 ^ 24 + 2 * i + 1) * 2 ^ k / 2 ^ 48)) * β) :
    ∃ N E dd : ℕ, v = N * 2 ^ ((E : ℤ) - 151 + dd - 23) ∧ -126 ≤ (E : ℤ) - 151 + dd ∧
      2 ^ 23 ≤ N ∧ N < 2 ^ 24 ∧ Cert.listed ((E + dd - 24) * 2 ^ 23 + (N - 2 ^ 23)) = true := by
  obtain ⟨hodd, hq1, hnb, hq2⟩ := neg_facts k hk
  have hiq : 2 ^ 24 + 2 * i + 1 ≤ Cert.negq0 k := by split_ifs at hi hq2 <;> omega
  apply lane_listed (Cert.neg_spec k hk).1 (J := (Cert.negq0 k - 2 ^ 24 - 1) / 2 - i) (by omega)
    hβ hv he hn
  have e2 : 2 * ((Cert.negq0 k - 2 ^ 24 - 1) / 2 - i) + 2 ^ 24 + 2 * i + 1 = Cert.negq0 k := by
    omega
  have e3 : ((2 * ((Cert.negq0 k - 2 ^ 24 - 1) / 2 - i) + 2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) =
      Cert.negq0 k := by rw [e2]
  have e : (if true = true then (-1 : ℝ) else 1) * ((Cert.negq0 k : ℕ) : ℝ) +
      2 * (((Cert.negq0 k - 2 ^ 24 - 1) / 2 - i : ℕ) : ℝ) = -(2 ^ 24 + 2 * i + 1) := by
    simp only [↓reduceIte]; push_cast at e3 ⊢; linarith only [e3]
  rw [e, neg_mul, neg_div]; exact hx

/-! ## Every input -/

/-- `m·2^e = (m·2^(e-s))·2^s` for `s ≤ e`. -/
theorem grid_int {m e s : ℤ} (h : s ≤ e) :
    (m : ℝ) * 2 ^ e = ((m * 2 ^ (e - s).toNat : ℤ) : ℝ) * 2 ^ s := by
  push_cast
  rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
  ring_nf

/-- `|log v| ≥ 2^-24` for a binary32 `v ≠ 1`: `v ≥ 1 + 2^-23` or `v ≤ 1 - 2^-24`. -/
theorem abs_log_ge {m e : ℤ} (he : -149 ≤ e) (hm : |m| < 2 ^ 24) {v : ℝ} (hv : v = m * 2 ^ e)
    (hv0 : 0 < v) (h1 : v ≠ 1) : 1 / 2 ^ 24 ≤ |Real.log v| := by
  have hm' := abs_lt.1 hm
  have hmr : (m : ℝ) < 2 ^ 24 := by exact_mod_cast hm'.2
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hle : v ≤ 1 - 1 / 2 ^ 24 := by
      rcases le_or_gt (-24) e with hs | hs
      · rw [hv, grid_int hs] at hlt ⊢
        set M := m * 2 ^ (e - -24).toNat
        have : (M : ℝ) < 2 ^ 24 := by
          norm_num at hlt ⊢; linarith only [hlt]
        have : M ≤ 2 ^ 24 - 1 := by
          have : M < 2 ^ 24 := by exact_mod_cast this
          omega
        have : (M : ℝ) ≤ 2 ^ 24 - 1 := by exact_mod_cast this
        norm_num; linarith only [this]
      · have hq : (2 : ℝ) ^ e ≤ 2 ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have : v ≤ 2 ^ 24 * 2 ^ (-25 : ℤ) := by
          rw [hv]; exact mul_le_mul hmr.le hq (zpow_pos (by norm_num) _).le (by norm_num)
        norm_num at this ⊢; linarith only [this]
    have := Real.log_le_sub_one_of_pos hv0
    rw [abs_of_neg (Real.log_neg hv0 hlt)]; linarith only [this, hle]
  · have hge : 1 + 1 / 2 ^ 23 ≤ v := by
      rcases le_or_gt (-23) e with hs | hs
      · rw [hv, grid_int hs] at hgt ⊢
        set M := m * 2 ^ (e - -23).toNat
        have : (2 : ℝ) ^ 23 < M := by norm_num at hgt ⊢; linarith only [hgt]
        have : 2 ^ 23 + 1 ≤ M := by
          have : 2 ^ 23 < M := by exact_mod_cast this
          omega
        have : (2 : ℝ) ^ 23 + 1 ≤ M := by exact_mod_cast this
        norm_num; linarith only [this]
      · exfalso
        have hq : (2 : ℝ) ^ e ≤ 2 ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have : v < 2 ^ 24 * 2 ^ (-24 : ℤ) := by
          rw [hv]; exact mul_lt_mul_of_pos_right hmr (zpow_pos (by norm_num) _) |>.trans_le
            (mul_le_mul_of_nonneg_left hq (by norm_num))
        norm_num at this; linarith only [this, hgt]
    have := Real.one_sub_inv_le_log_of_pos hv0
    have hi : v⁻¹ ≤ 1 - 1 / 2 ^ 24 := by
      rw [inv_le_comm₀ hv0 (by norm_num)]
      exact le_trans (by norm_num) hge
    rw [abs_of_pos (Real.log_pos hgt)]; linarith only [this, hi]

/-- If `V - b` and `V + b` round apart for `V = |log v|`, the margin of the lane `e^(±μ)` holds `v`:
the midpoint `μ` and the room `b + b²`. -/
theorem margin_of {k : ℕ} {KB : ℤ} (hk : KB = k - 24) (hKB : KB ≤ 6) {V b : ℝ}
    (hK2 : V < 2 ^ (KB + 1)) (hb0 : 0 ≤ b)
    (hb : b ≤ (if k ≤ 19 then 9 else 4) / 2 ^ 53 * V) :
    b + b ^ 2 ≤ (logK k : ℝ) / 2 ^ (82 - k) := by
  have hw : (0 : ℝ) < 2 ^ KB := zpow_pos (by norm_num) _
  have hw6 : (2 : ℝ) ^ KB ≤ 64 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hKB; norm_num at this; exact this
  have hV : V ≤ 2 * 2 ^ KB + b := by
    rw [zpow_add_one₀ (by norm_num)] at hK2; linarith only [hK2, hb0]
  have hc0 : (0 : ℝ) ≤ if k ≤ 19 then 9 else 4 := by split_ifs <;> norm_num
  have hc9 : (if k ≤ 19 then 9 else 4 : ℝ) ≤ 9 := by split_ifs <;> norm_num
  refine (margin_bound hc0 hc9 hw hw6 hb0 hb hV).trans (le_of_eq ?_)
  have e : (2 : ℝ) ^ KB / 2 ^ 58 = 1 / 2 ^ (82 - k) := by
    rw [hk, ← zpow_natCast (2 : ℝ) 58, ← zpow_sub₀ (by norm_num), one_div, ← zpow_natCast,
      ← zpow_neg]
    congr 1; rw [Nat.cast_sub (by omega)]; push_cast; omega
  rw [mul_div_assoc, e]; unfold logK; split_ifs <;> push_cast <;> ring

/-- `log v < n·log 2` below `2^n`. -/
theorem log_lt_two_pow {v : ℝ} {n : ℕ} (h0 : 0 < v) (h : v < 2 ^ n) :
    Real.log v < n * Real.log 2 := by
  have := Real.log_lt_log h0 h; rwa [Real.log_pow] at this

set_option maxRecDepth 4000 in
/-- **Every input whose word is not listed**: `log v ± b(v)` round alike. -/
theorem good_main {v : ℝ} (hg : OnGrid v) (hv0 : 0 < v) (hv1 : v < 2 ^ 128)
    (hnl : ∀ N E dd : ℕ, v = N * 2 ^ ((E : ℤ) - 151 + dd - 23) → -126 ≤ (E : ℤ) - 151 + dd →
      2 ^ 23 ≤ N → N < 2 ^ 24 → Cert.listed ((E + dd - 24) * 2 ^ 23 + (N - 2 ^ 23)) = false) :
    Good v := by
  obtain ⟨m, e, hv, hm, he⟩ := hg
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) (zpow_pos (by norm_num) _).le
    linarith only [this, hv, hv0]
  have hn : v = ((m.toNat : ℕ) : ℝ) * 2 ^ e := by
    rw [hv, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  have hn24 : m.toNat < 2 ^ 24 := by have := (abs_lt.1 hm).2; omega
  by_cases h1 : v = 1
  · subst h1; simp [Good, logfB]
  have l2 := Real.log_two_lt_d9
  have hLhi : Real.log v < 128 * 0.6931471808 := by
    have := log_lt_two_pow (n := 128) hv0 hv1
    push_cast at this; linarith only [this, l2]
  have hLlo : -(149 * 0.6931471808) < Real.log v := by
    have h2e : (2 : ℝ) ^ e ≤ v := by
      rw [hv]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) e
      nlinarith only [this, ‹(1 : ℝ) ≤ m›]
    have := Real.log_le_log (zpow_pos (by norm_num) e) h2e
    rw [Real.log_zpow] at this
    have : (-149 : ℝ) ≤ e := by exact_mod_cast he
    nlinarith only [this, ‹(e : ℝ) * Real.log 2 ≤ Real.log v›, l2, Real.log_pos one_lt_two]
  have hV24 := abs_log_ge he hm hv hv0 h1
  set L := Real.log v with hL
  set b := logfB v with hbdef
  have hb0 : 0 ≤ b := by rw [hbdef]; unfold logfB; positivity
  by_contra hne
  have hne' : Model.roundAt fmt (|L| - b) ≠ Model.roundAt fmt (|L| + b) := by
    intro h; apply hne; unfold Good; rw [← hL, ← hbdef]
    rcases le_or_gt 0 L with hL0 | hL0
    · rw [abs_of_nonneg hL0] at h; exact h
    · rw [abs_of_neg hL0] at h
      rw [show L - b = -(-L + b) by ring, show L + b = -(-L - b) by ring,
        Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, h]
  set V := |L| with hVdef
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV24
  set KB := Int.log 2 V
  have hK1 : (2 : ℝ) ^ KB ≤ V := Int.zpow_log_le_self (by norm_num) hV0
  have hK2 : V < (2 : ℝ) ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) V
  have hVhi : V < 149 * 0.6931471808 := by
    rw [hVdef, abs_lt]; constructor <;> linarith only [hLlo, hLhi]
  have hKlo : -24 ≤ KB := by
    by_contra h
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK2, hV24]
  have hKhi : KB ≤ 6 := by
    by_contra h
    have : (2 : ℝ) ^ (7 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK1, hVhi]
  have hb9 : b ≤ 9 / 2 ^ 53 * V := logfB_le hv0 (Or.inl rfl)
  have hb30 : b ≤ V / 2 ^ 30 := by linarith only [hb9, hV0]
  obtain ⟨i, hi, hμ⟩ := mid_of_ne (by omega) hK1 hK2 hb0 hb30 hne'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, KB = k - 24 := ⟨(KB + 24).toNat, by omega⟩
  have hk30 : k ≤ 30 := by omega
  have hz : (2 : ℝ) ^ (KB - 24) = 2 ^ k / 2 ^ 48 := by
    rw [hk, show (k : ℤ) - 24 - 24 = k - 48 by ring, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  rw [hz, ← mul_div_assoc] at hμ
  have hbc : b ≤ (if k ≤ 19 then 9 else 4) / 2 ^ 53 * V := by
    split_ifs with h19
    · exact hb9
    · refine logfB_le hv0 (Or.inr ⟨rfl, ?_⟩)
      have : (2 : ℝ) ^ (-4 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith only [this, hK1]
  have hβ := margin_of hk hKhi hK2 hb0 hbc
  have hb1 : b ≤ 1 := by linarith only [hb30, hVhi]
  have hμ' := abs_le.1 hμ
  rcases le_or_gt 0 L with hL0 | hL0
  · rw [hVdef, abs_of_nonneg hL0] at hμ hμ' hb30 hVhi
    have hx := exp_near hμ hb1
    rw [hL, Real.exp_log hv0] at hx
    have hi' : i < (if k < 30 then 2 ^ 23 else 3240473) := by
      split_ifs with h30
      · exact hi
      · obtain rfl : k = 30 := by omega
        have : (i : ℝ) < 3240473 := by
          norm_num at hμ'; linarith only [hμ'.1, hb30, hLhi]
        exact_mod_cast this
    obtain ⟨N, E, dd, h1, h2, h3, h4, h5⟩ := listed_pos hk30 hi' hβ hn he hn24 hx
    rw [hnl N E dd h1 h2 h3 h4] at h5; exact absurd h5 (by decide)
  · rw [hVdef, abs_of_neg hL0] at hμ hμ' hb30 hVhi
    have hμn : |L - -((2 ^ 24 + 2 * i + 1) * 2 ^ k / 2 ^ 48)| ≤ b := by
      rw [sub_neg_eq_add, ← abs_neg, neg_add']; exact hμ
    have hx := exp_near hμn hb1
    rw [hL, Real.exp_log hv0] at hx
    have hi' : 2 ^ 24 + 2 * i + 1 ≤ (if k < 30 then 2 ^ 25 - 1 else 27073951) := by
      split_ifs with h30
      · omega
      · obtain rfl : k = 30 := by omega
        have : (i : ℝ) < 5148368 := by
          norm_num at hμ'; linarith only [hμ'.1, hb30, hLlo]
        have : i < 5148368 := by exact_mod_cast this
        omega
    obtain ⟨N, E, dd, h1, h2, h3, h4, h5⟩ := listed_neg hk30 hi' hβ hn he hn24 hx
    rw [hnl N E dd h1 h2 h3 h4] at h5; exact absurd h5 (by decide)

end Mathri.Log.F32.CR
