/-
The axiom `Mathri.TMD.log2f_cell` from the output side: what the regions of
`Mathri.Log2.F32.CR.CellPoly.Cert` say about an input whose `|log2 x| ± b(x)` lie in no cell of the
25-bit grid. A point `μ` of the grid then lies within `b(x)` of `|log2 x|`
(`Mathri.Log.F32.CR.CellPoly.pt_of_not_cell`), so `x` lies within the margin of the lane `2^(±μ)`.

* `Near v`: `v` is a power of two, or its word is listed by `Cert.listed`.
* `near_of_not_cell`: an input whose `|log2 x| ± b(x)` lie in no cell is `Near`.
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Cert
public import Mathri.Log.F32.CR.CellPoly.Lanes
public import Mathri.Log.F32.CR.CellPoly.CellReal
import Mathri.Log.F32.CR.TMDMid
import Mathri.Log.F32.IN.TMDPoint

@[expose] public section

namespace Mathri.Log2.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo Mathri.TMD Mathri.Log.F32.CR Mathri.Log.F32.CR.CellPoly
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What a lane says of an input within its margin: a power of two, or an input listed by
`Cert.listed`. -/
def Near (v : ℝ) : Prop :=
  (∃ t : ℤ, v = 2 ^ t) ∨ ∃ N E dd : ℕ, v = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
    (E + dd < 25 ∨ 2 ^ 23 ≤ N) ∧ Cert.listed (nearWord E dd N) = true

/-! ## The lanes -/

/-- **An integer lane**: the only binary32 within its margin is `2^μ`. -/
private theorem int_lane {neg : Bool} {k q0 J : ℕ} (h : intLaneC neg k q0 J = true) (hk : k ≤ 31)
    {β : ℝ} (hβ : β ≤ (logKC k : ℝ) / 2 ^ (82 - k)) {v : ℝ} (hg : OnGrid v)
    (hx : |v - Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k /
        2 ^ 48))| ≤
      Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48)) * β) :
    ∃ t : ℤ, v = 2 ^ t := by
  simp only [intLaneC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h1
  have hc149 : -149 ≤ c := by
    rw [hc, show (-149 : ℤ) * 2 ^ 48 = 2 ^ 48 * (-149) by ring] at h2
    exact Int.le_of_mul_le_mul_left h2 (by norm_num)
  have hy : ((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48 = c := by
    have hc' : (((if neg then -(q0 : ℤ) else q0) + J) * 2 ^ k : ℤ) = (2 ^ 48 * c : ℤ) := hc
    have : ((((if neg then -(q0 : ℤ) else q0) + J) * 2 ^ k : ℤ) : ℝ) = ((2 ^ 48 * c : ℤ) : ℝ) := by
      rw [hc']
    rw [div_eq_iff (by norm_num)]
    split_ifs at this ⊢ <;> push_cast at this ⊢ <;> linarith only [this]
  rw [hy, ← Real.rpow_def_of_pos two_pos, Real.rpow_intCast] at hx
  refine ⟨c, Mathri.Log.F32.IN.eq_of_near hg ⟨1, c, by simp, by norm_num, hc149⟩ ?_⟩
  have hp : (0 : ℝ) < 2 ^ c := zpow_pos (by norm_num) _
  have hK : (logKC k : ℝ) / 2 ^ (82 - k) ≤ 1 / 2 ^ 25 := by
    have e1 : (logKC k : ℝ) ≤ 2049 := by unfold logKC; split_ifs <;> norm_num
    have e2 : (2 : ℝ) ^ 51 ≤ 2 ^ (82 - k) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [e1, e2]
  rw [abs_of_pos hp]
  calc _ ≤ _ := hx
    _ ≤ 2 ^ c * (1 / 2 ^ 25) := by gcongr; exact hβ.trans hK
    _ = _ := by ring

/-- **A lane of a region keeps `v` away**: if `v = n·2^e` lies within `2^μ·β` of the lane `J`,
`β ≤ logKC k/2^(82-k)`, then `v` is `Near`. -/
private theorem lane_near {R : RegionS} {neg : Bool} {k q0 kp kn : ℕ}
    (h : Cert.RegOK R neg k q0 kp kn) (hk : k ≤ 31) {J : ℕ} (hJ : J < R.nb * 2 ^ 16) {β : ℝ}
    (hβ : β ≤ (logKC k : ℝ) / 2 ^ (82 - k)) {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e)
    (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k /
        2 ^ 48))| ≤
      Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48)) * β) :
    Near v := by
  have hc := lanesEnc2 (R := R) (neg := neg) (k := k) (q0 := q0) (kp := kp) (kn := kn)
    h.len h.cs h.r h.a
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  have hV := lanes_val2 (neg := neg) (k := k) (q0 := q0) h.E0 J
  set V := Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + J) * 2 ^ k / 2 ^ 48))
  have hm : V * β ≤ R.C.K / 2 ^ R.C.M * V := by
    rw [h.C]; dsimp only
    have hV0 : 0 < V := Real.exp_pos _
    calc V * β ≤ V * ((logKC k : ℝ) / 2 ^ (82 - k)) := by gcongr
      _ = _ := by ring
  rw [hv] at hx
  by_cases hexc : (J / 2 ^ R.cLo.length, J % 2 ^ R.cLo.length) ∈ R.exc
  · rw [h.len] at hexc
    rcases h.exc _ hexc with hint | ⟨dd, N, E, hok, hl⟩
    · rw [Nat.div_add_mod'] at hint
      rw [hv]
      exact Or.inl (int_lane hint hk hβ ⟨n, e, by push_cast; ring, by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hn, he⟩ hx)
    rw [Nat.div_add_mod'] at hok hl
    obtain ⟨hv', hN2, hN1, hit⟩ := RegionS.near h.parts h.ok hc hok hV hm he hn hx
    rcases hl with hl | hl
    · rw [hit] at hl; exact absurd hl (by decide)
    · exact Or.inr ⟨N, E, dd, hv.trans hv', hN2, hN1, hl⟩
  · exact (RegionS.far h.ok (by rw [h.C]) hc (by rwa [h.len]) hexc hV hm he hn hx).elim

/-- The regions of `log2 x > 0` start at `2^24` and cover the binade (for `k = 31`, one lane). -/
private theorem pos_facts : ∀ k, k ≤ 31 → Cert.posq0 k = 2 ^ 24 ∧
    (if k < 31 then 2 ^ 24 else 1) ≤ (Cert.pos k).nb * 2 ^ 16 := by
  decide +kernel

/-- The regions of `log2 x < 0` start at `2^25 - 1`, or at `149` for `k = 31`, and reach `2^24`. -/
private theorem neg_facts : ∀ k, k ≤ 31 →
    Cert.negq0 k = (if k < 31 then 2 ^ 25 - 1 else 19529728) ∧
    Cert.negq0 k - 2 ^ 24 < (Cert.neg k).nb * 2 ^ 16 := by
  decide +kernel

/-- `lane_near` for the point `μ = (2^24 + i)·2^(k-48)` of `log2 x > 0`. -/
private theorem near_pos {k i : ℕ} (hk : k ≤ 31) (hi : i < (if k < 31 then 2 ^ 24 else 1))
    {β : ℝ} (hβ : β ≤ (logKC k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (Real.log 2 * ((2 ^ 24 + i) * 2 ^ k / 2 ^ 48))| ≤
      Real.exp (Real.log 2 * ((2 ^ 24 + i) * 2 ^ k / 2 ^ 48)) * β) :
    Near v := by
  obtain ⟨hq, hnb⟩ := pos_facts k hk
  have hJ : i < (Cert.pos k).nb * 2 ^ 16 := by split_ifs at hi hnb <;> omega
  apply lane_near (Cert.pos_spec k hk).1 hk hJ hβ hv he hn
  have e : (if false = true then (-1 : ℝ) else 1) * ((Cert.posq0 k : ℕ) : ℝ) + (i : ℝ) =
      2 ^ 24 + i := by
    rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  rw [e]; exact hx

/-- `lane_near` for the point `-μ`, `μ = (2^24 + i)·2^(k-48)`, of `log2 x < 0`. -/
private theorem near_neg {k i : ℕ} (hk : k ≤ 31)
    (hi : 2 ^ 24 + i ≤ (if k < 31 then 2 ^ 25 - 1 else 19529728))
    {β : ℝ} (hβ : β ≤ (logKC k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (Real.log 2 * -((2 ^ 24 + i) * 2 ^ k / 2 ^ 48))| ≤
      Real.exp (Real.log 2 * -((2 ^ 24 + i) * 2 ^ k / 2 ^ 48)) * β) :
    Near v := by
  obtain ⟨hq, hnb⟩ := neg_facts k hk
  have hiq : 2 ^ 24 + i ≤ Cert.negq0 k := by rw [hq]; exact hi
  apply lane_near (Cert.neg_spec k hk).1 hk (J := Cert.negq0 k - (2 ^ 24 + i)) (by omega)
    hβ hv he hn
  have e3 : ((Cert.negq0 k - (2 ^ 24 + i) : ℕ) : ℝ) = Cert.negq0 k - (2 ^ 24 + i) := by
    rw [Nat.cast_sub hiq]; push_cast; ring
  have e : (if true = true then (-1 : ℝ) else 1) * ((Cert.negq0 k : ℕ) : ℝ) +
      ((Cert.negq0 k - (2 ^ 24 + i) : ℕ) : ℝ) = -(2 ^ 24 + i) := by
    rw [e3]; simp only [↓reduceIte]; ring
  rw [e, neg_mul, neg_div]; exact hx

/-! ## Every input -/

/-- `|v - 1| < 1/32` only for `|log2 v| < 1/16`. -/
private theorem abs_logb_lt {v : ℝ} (hv : 0 < v) (h : |v - 1| < 1 / 32) :
    |Real.logb 2 v| < 1 / 16 := by
  have h1 := abs_log_lt hv h
  have l2 := Real.log_two_gt_d9
  rw [Real.logb, abs_div, abs_of_pos (Real.log_pos one_lt_two), div_lt_iff₀ (Real.log_pos one_lt_two)]
  linarith only [h1, l2]

/-- `b(v) ≤ c·2^-53·|log2 v|`, with `c = 32`, or `8` for `|log2 v| ≥ 1/16`. -/
theorem log2fCellB_le {v : ℝ} (hv : 0 < v) {k : ℕ} (hk : 21 ≤ k → 1 / 16 ≤ |Real.logb 2 v|) :
    log2fCellB v ≤ (if k ≤ 20 then 32 else 8) / 2 ^ 53 * |Real.logb 2 v| := by
  unfold log2fCellB
  have ha := abs_nonneg (Real.logb 2 v)
  split_ifs with h1 h2 h2
  · exact mul_le_mul_of_nonneg_right (by norm_num) ha
  · exact absurd (abs_logb_lt hv h1) (not_lt.2 (hk (by omega)))
  · exact mul_le_mul_of_nonneg_right (by norm_num) ha
  · exact mul_le_mul_of_nonneg_right (by norm_num) ha

set_option maxRecDepth 4000 in
/-- **An input whose `|log2 v| ± b(v)` lie in no cell of the 25-bit grid** is `Near`. -/
theorem near_of_not_cell {v : ℝ} (hg : OnGrid v) (hv0 : 0 < v) (hv1 : v < 2 ^ 128) (h1 : v ≠ 1)
    (hno : ¬ ∃ n : ℕ, g25 n < |Real.logb 2 v| - log2fCellB v ∧
      |Real.logb 2 v| + log2fCellB v < g25 (n + 1)) : Near v := by
  obtain ⟨m, e, hv, hm, he⟩ := hg
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) (zpow_pos (by norm_num) _).le
    linarith only [this, hv, hv0]
  have hn : v = ((m.toNat : ℕ) : ℝ) * 2 ^ e := by
    rw [hv, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  have hn24 : m.toNat < 2 ^ 24 := by have := (abs_lt.1 hm).2; omega
  have l20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have l21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have hlog : Real.log v = Real.log 2 * Real.logb 2 v := by
    rw [Real.logb]; field_simp
  have hLhi : Real.logb 2 v < 128 := by
    have := log_lt_two_pow (n := 128) hv0 hv1
    push_cast at this; rw [hlog] at this; nlinarith only [this, l20]
  have hLlo : -149 ≤ Real.logb 2 v := by
    have h2e : (2 : ℝ) ^ e ≤ v := by
      rw [hv]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) e
      nlinarith only [this, ‹(1 : ℝ) ≤ m›]
    have := Real.log_le_log (zpow_pos (by norm_num) e) h2e
    rw [Real.log_zpow, hlog] at this
    have : (-149 : ℝ) ≤ e := by exact_mod_cast he
    nlinarith only [this, ‹(e : ℝ) * Real.log 2 ≤ Real.log 2 * Real.logb 2 v›, l20]
  have hV24 : 1 / 2 ^ 24 ≤ |Real.logb 2 v| := by
    have := abs_log_ge he hm hv hv0 h1
    rw [hlog, abs_mul, abs_of_pos l20] at this
    have : 0 ≤ |Real.logb 2 v| := abs_nonneg _
    nlinarith only [this, ‹1 / 2 ^ 24 ≤ Real.log 2 * |Real.logb 2 v|›, l21]
  set L := Real.logb 2 v with hL
  set b := log2fCellB v with hbdef
  set V := |L| with hVdef
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV24
  have hb0 : 0 ≤ b := by rw [hbdef]; unfold log2fCellB; positivity
  have hb32 : b ≤ 32 / 2 ^ 53 * V := by
    have := log2fCellB_le (k := 0) hv0 (fun h => absurd h (by norm_num))
    simpa only [show (0 : ℕ) ≤ 20 from by norm_num, ↓reduceIte] using this
  have hVhi : V ≤ 149 := by
    rw [hVdef, abs_le]; constructor <;> linarith only [hLlo, hLhi]
  -- the binade `2^(k-24)` of `V`
  set KB := Int.log 2 V
  have hK1 : (2 : ℝ) ^ KB ≤ V := Int.zpow_log_le_self (by norm_num) hV0
  have hK2 : V < (2 : ℝ) ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) V
  have hKlo : -24 ≤ KB := by
    by_contra h
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK2, hV24]
  have hKhi : KB ≤ 7 := by
    by_contra h
    have : (2 : ℝ) ^ (8 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK1, hVhi]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, KB = k - 24 := ⟨(KB + 24).toNat, by omega⟩
  have hk31 : k ≤ 31 := by omega
  have hz : (2 : ℝ) ^ KB = 2 ^ 24 * (2 ^ k / 2 ^ 48) := by
    rw [hk, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num; ring
  have h1' : 2 ^ 24 * (2 ^ k / 2 ^ 48) ≤ V := by rw [← hz]; exact hK1
  have h2' : V < 2 ^ 25 * (2 ^ k / 2 ^ 48) := by
    rw [zpow_add_one₀ (by norm_num), hz] at hK2; linarith only [hK2]
  obtain ⟨q, hq1, hq2, hqV⟩ := pt_of_not_cell h1' h2' hno
  -- the point as `q'·2^(k'-48)`, `2^24 ≤ q' < 2^25`, `k ≤ k' ≤ k + 1`
  obtain ⟨k', q', hkk, hq'1, hq'2, hμ⟩ : ∃ k' q' : ℕ, (k' = k ∨ k' = k + 1) ∧ 2 ^ 24 ≤ q' ∧
      q' < 2 ^ 25 ∧ |V - q' * (2 ^ k' / 2 ^ 48)| ≤ b := by
    rcases Nat.lt_or_ge q (2 ^ 25) with h | h
    · exact ⟨k, q, Or.inl rfl, hq1, h, hqV⟩
    · refine ⟨k + 1, 2 ^ 24, Or.inr rfl, le_rfl, by norm_num, ?_⟩
      have : q = 2 ^ 25 := by omega
      rw [this] at hqV
      have e : ((2 ^ 25 : ℕ) : ℝ) * (2 ^ k / 2 ^ 48) = ((2 ^ 24 : ℕ) : ℝ) * (2 ^ (k + 1) / 2 ^ 48) := by
        push_cast; ring
      rwa [e] at hqV
  have hμ' := abs_le.1 hμ
  have hb30 : b ≤ 1 / 2 ^ 40 := by
    have : V * (32 / 2 ^ 53) ≤ 149 * (32 / 2 ^ 53) := by gcongr
    linarith only [hb32, this]
  have hk'31 : k' ≤ 31 := by
    rcases hkk with rfl | rfl
    · exact hk31
    · by_contra h
      have hk' : k = 31 := by omega
      subst hk'
      have hq : (2 : ℝ) ^ 24 ≤ q' := by exact_mod_cast hq'1
      have : (256 : ℝ) ≤ q' * (2 ^ (31 + 1) / 2 ^ 48) := by norm_num; linarith only [hq]
      linarith only [this, hμ'.1, hVhi, hb30]
  have hVk' : V < 2 ^ 25 * (2 ^ k' / 2 ^ 48) := by
    rcases hkk with rfl | rfl
    · exact h2'
    · have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 2 ^ 25 * ((2 : ℝ) ^ k / 2 ^ 48) ≤ 2 ^ 25 * (2 ^ (k + 1) / 2 ^ 48) := by gcongr
      linarith only [this, h2']
  -- the room `b' = b·log 2` around `log v`
  set b' := Real.log 2 * b with hb'def
  have hb0' : 0 ≤ b' := by positivity
  have hbc : b' ≤ (if k' ≤ 20 then 32 else 8) / 2 ^ 53 * (Real.log 2 * V) := by
    have hc : b ≤ (if k' ≤ 20 then 32 else 8) / 2 ^ 53 * V := by
      refine log2fCellB_le hv0 fun h21 => ?_
      have hk20 : 20 ≤ k := by rcases hkk with rfl | rfl <;> omega
      have : (2 : ℝ) ^ (-4 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith only [this, hK1]
    rw [hb'def]
    calc Real.log 2 * b ≤ Real.log 2 * ((if k' ≤ 20 then 32 else 8) / 2 ^ 53 * V) := by gcongr
      _ = _ := by ring
  have hβ := margin_cell hk'31 (V := Real.log 2 * V) (by nlinarith only [hVk', hV0, l21, l20])
    hb0' hbc
  have hb1 : b' ≤ 1 := by nlinarith only [hb30, hb0, l21, l20]
  rcases le_or_gt 0 L with hL0 | hL0
  · rw [hVdef, abs_of_nonneg hL0] at hμ hμ'
    have hμl : |Real.log v - Real.log 2 * ((2 ^ 24 + (q' - 2 ^ 24 : ℕ)) * 2 ^ k' / 2 ^ 48)| ≤ b' := by
      have e : ((2 : ℝ) ^ 24 + ((q' - 2 ^ 24 : ℕ) : ℝ)) * 2 ^ k' / 2 ^ 48 = q' * (2 ^ k' / 2 ^ 48) := by
        rw [Nat.cast_sub hq'1]; push_cast; ring
      rw [e, hlog, ← mul_sub, abs_mul, abs_of_pos l20, hb'def]
      exact mul_le_mul_of_nonneg_left hμ l20.le
    have hx := exp_near hμl hb1
    rw [Real.exp_log hv0] at hx
    refine near_pos hk'31 ?_ hβ hn he hn24 hx
    split_ifs with h31
    · omega
    · obtain rfl : k' = 31 := by omega
      have e : (q' : ℝ) * (2 ^ 31 / 2 ^ 48) = q' / 131072 := by ring
      rw [e] at hμ'
      have : (q' : ℝ) < 2 ^ 24 + 1 := by linarith only [hμ'.1, hb30, hLhi]
      have : q' < 2 ^ 24 + 1 := by exact_mod_cast this
      omega
  · rw [hVdef, abs_of_neg hL0] at hμ hμ'
    have hμl : |Real.log v - Real.log 2 * -((2 ^ 24 + (q' - 2 ^ 24 : ℕ)) * 2 ^ k' / 2 ^ 48)| ≤ b' := by
      have e : ((2 : ℝ) ^ 24 + ((q' - 2 ^ 24 : ℕ) : ℝ)) * 2 ^ k' / 2 ^ 48 = q' * (2 ^ k' / 2 ^ 48) := by
        rw [Nat.cast_sub hq'1]; push_cast; ring
      rw [e, hlog, ← mul_sub, abs_mul, abs_of_pos l20, sub_neg_eq_add, ← abs_neg, neg_add',
        hb'def]
      exact mul_le_mul_of_nonneg_left hμ l20.le
    have hx := exp_near hμl hb1
    rw [Real.exp_log hv0] at hx
    refine near_neg hk'31 ?_ hβ hn he hn24 hx
    split_ifs with h31
    · omega
    · obtain rfl : k' = 31 := by omega
      have e : (q' : ℝ) * (2 ^ 31 / 2 ^ 48) = q' / 131072 := by ring
      rw [e] at hμ'
      have : (q' : ℝ) < 19529728 + 1 := by linarith only [hμ'.1, hb30, hLlo]
      have : q' < 19529728 + 1 := by exact_mod_cast this
      omega

end Mathri.Log2.F32.CR.CellPoly
