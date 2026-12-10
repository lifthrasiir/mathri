/-
The table-maker's dilemma of the binary32 `log`, from the output side: what the regions of
`Mathri.Log.F32.CR.Cert` say about `RN(log v ± b(v))`.

* `lane_listed`: an input within the margin of a lane `e^μ` (`Mathri.Log.F32.CR.TMDMid`) is near an
  excepted lane, and listed.
* `good_main`: so `v` is `Good` unless it is listed.
-/
import Mathri.Log.F32.CR.TMDMid
import Mathri.Log.F32.CR.Cert

namespace Mathri.Log.F32.CR

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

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
    ∃ N E dd : ℕ, v = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) ∧ Cert.listed (nearWord E dd N) = true := by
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
    obtain ⟨hv', hN2, hN1, hit⟩ := RegionS.near h.parts h.ok hc hok hV hm he hn hx
    rcases hl with hl | hl
    · rw [hit] at hl; exact absurd hl (by decide)
    · exact ⟨N, E, dd, hv.trans hv', hN2, hN1, hl⟩
  · exact (RegionS.far h.ok (by rw [h.C]) hc (by rwa [h.len]) hexc hV hm he hn hx).elim

/-- `lane_listed` for the midpoint `μ = (2^24 + 2i + 1)·2^(k-48)` of `log x > 0`. -/
theorem listed_pos {k i : ℕ} (hk : k ≤ 30) (hi : i < (if k < 30 then 2 ^ 23 else 3240473))
    {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp ((2 ^ 24 + 2 * i + 1) * 2 ^ k / 2 ^ 48)| ≤
      Real.exp ((2 ^ 24 + 2 * i + 1) * 2 ^ k / 2 ^ 48) * β) :
    ∃ N E dd : ℕ, v = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) ∧ Cert.listed (nearWord E dd N) = true := by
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
    ∃ N E dd : ℕ, v = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) ∧ Cert.listed (nearWord E dd N) = true := by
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

set_option maxRecDepth 4000 in
/-- **Every input whose word is not listed**: `log v ± b(v)` round alike. -/
theorem good_main {v : ℝ} (hg : OnGrid v) (hv0 : 0 < v) (hv1 : v < 2 ^ 128)
    (hnl : ∀ N E dd : ℕ, v = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) → N < 2 ^ 24 →
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) → Cert.listed (nearWord E dd N) = false) :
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
  have hβ := margin_of hk (by omega) hK2 hb0 hbc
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
    obtain ⟨N, E, dd, h1, h2, h3, h4⟩ := listed_pos hk30 hi' hβ hn he hn24 hx
    rw [hnl N E dd h1 h2 h3] at h4; exact absurd h4 (by decide)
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
    obtain ⟨N, E, dd, h1, h2, h3, h4⟩ := listed_neg hk30 hi' hβ hn he hn24 hx
    rw [hnl N E dd h1 h2 h3] at h4; exact absurd h4 (by decide)

end Mathri.Log.F32.CR
