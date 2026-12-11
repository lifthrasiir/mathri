/-
The statement of the axiom `Mathri.TMD.log2f_in_tmd`, proved in the kernel (`log2f_in_tmd_proved`).

If a binary32 `y` lies within `b` of `log2 x`, then `x` lies within the margin of `logf`'s lanes of
`2^y` (`Mathri.Log.F32.CR.exp_near`, `Mathri.Log.F32.CR.margin_of`). The regions of
`Mathri.Log2.F32.IN.Cert` hold `2^y` for every binary32 `y` with `2^-24 ≤ |y| ≤ 149`, checked against
the binary32 grid: an input that close to a lane is `Near` (`lane_near`): a power of two, so `log2 x` is an
integer, a binary32, and the only one within `b` of itself (`eq_of_near`), or an input checked one by
one (`pt_cell_far`). The list of hard cases is empty.

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
import Mathri.Log2.F32.IN.Cert
import Mathri.Log2.F32.IN.TMD
import Mathri.Log2.F32.Lanes
import Mathri.Log.F32.CR.TMDMid
import Mathri.Log2.F32.CR.TMDCell
import Mathri.F32.EFT
import Mathri.F32.Interval

namespace Mathri.Log2.F32.IN

open Mathri.F32 Mathri.LaneGeo Mathri.TMD Mathri.Log.F32.CR Mathri.Log2.F32 Mathri.Log2.F32.CR
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What a lane says of an input within its margin: a power of two, or an input checked one by
one. -/
def Near (v : ℝ) : Prop :=
  (∃ t : ℤ, v = 2 ^ t) ∨ ∃ N E dd : ℕ, v = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
    (E + dd < 25 ∨ 2 ^ 23 ≤ N) ∧ Cert.listed (nearWord E dd N) = true

/-! ## Neighbours -/

/-- Two binary32 numbers within `2^-25·|c|` of each other are equal. -/
theorem eq_of_near_pos {a c : ℝ} (ha : OnGrid a) (hc : OnGrid c) (hc0 : 0 < c)
    (h : |a - c| ≤ c / 2 ^ 25) : a = c := by
  have h' := abs_le.1 h
  have ha0 : 0 < a := by linarith only [h'.1, hc0]
  have z : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rcases lt_trichotomy a c with hlt | heq | hgt
  · have := gap ha hc ha0 hlt
    rw [z] at this; linarith only [this, h'.1, hc0]
  · exact heq
  · have := gap hc ha hc0 hgt
    rw [z] at this; linarith only [this, h'.2, hc0]

theorem eq_of_near {a c : ℝ} (ha : OnGrid a) (hc : OnGrid c) (h : |a - c| ≤ |c| / 2 ^ 25) :
    a = c := by
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · have := eq_of_near_pos (onGrid_neg ha) (onGrid_neg hc) (by linarith only [hc0])
      (by rw [show -a - -c = -(a - c) by ring, abs_neg, ← abs_of_neg hc0]; exact h)
    linarith only [this]
  · simp only [abs_zero, zero_div, sub_zero] at h; exact abs_nonpos_iff.1 h
  · exact eq_of_near_pos ha hc hc0 (by rwa [abs_of_pos hc0] at h)

/-- **An integer lane**: the only binary32 within its margin is `2^y`. -/
theorem int_lane {neg : Bool} {k q0 J : ℕ} (h : intLane neg k q0 J = true) (hk : k ≤ 31) {β : ℝ}
    (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k)) {v : ℝ} (hg : OnGrid v)
    (hx : |v - Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k /
        2 ^ 48))| ≤
      Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48)) * β) :
    ∃ t : ℤ, v = 2 ^ t := by
  simp only [intLane, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h1
  have hc149 : -149 ≤ c := by
    rw [hc, show (-149 : ℤ) * 2 ^ 48 = 2 ^ 48 * (-149) by ring] at h2
    exact Int.le_of_mul_le_mul_left h2 (by norm_num)
  have hy : ((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48 = c := by
    have hc' : (((if neg then -(q0 : ℤ) else q0) + 2 * J) * 2 ^ k : ℤ) = (2 ^ 48 * c : ℤ) := hc
    have : ((((if neg then -(q0 : ℤ) else q0) + 2 * J) * 2 ^ k : ℤ) : ℝ) = ((2 ^ 48 * c : ℤ) : ℝ) := by
      rw [hc']
    rw [div_eq_iff (by norm_num)]
    split_ifs at this ⊢ <;> push_cast at this ⊢ <;> linarith only [this]
  rw [hy, ← Real.rpow_def_of_pos two_pos, Real.rpow_intCast] at hx
  refine ⟨c, eq_of_near hg ⟨1, c, by simp, by norm_num, hc149⟩ ?_⟩
  have hp : (0 : ℝ) < 2 ^ c := zpow_pos (by norm_num) _
  have hK : (logK k : ℝ) / 2 ^ (82 - k) ≤ 1 / 2 ^ 25 := by
    have e1 : (logK k : ℝ) ≤ 577 := by unfold logK; split_ifs <;> norm_num
    have e2 : (2 : ℝ) ^ 51 ≤ 2 ^ (82 - k) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [e1, e2]
  rw [abs_of_pos hp]
  calc _ ≤ _ := hx
    _ ≤ 2 ^ c * (1 / 2 ^ 25) := by gcongr; exact hβ.trans hK
    _ = _ := by ring

/-! ## The regions -/

/-- The regions of `log2 x > 0` start at `2^24` and reach `128` (for `k = 31`, one lane). -/
theorem pos_facts : ∀ k, k ≤ 31 → Cert.posq0 k = 2 ^ 24 ∧
    (if k < 31 then 2 ^ 23 else 1) ≤ (Cert.pos k).nb * 2 ^ 16 := by
  decide +kernel

/-- The regions of `log2 x < 0` start at the even `q0` of the binade's top, or of `149`. -/
theorem neg_facts : ∀ k, k ≤ 31 → Cert.negq0 k % 2 = 0 ∧ 2 ^ 24 ≤ Cert.negq0 k ∧
    (Cert.negq0 k - 2 ^ 24) / 2 < (Cert.neg k).nb * 2 ^ 16 ∧
    Cert.negq0 k = (if k < 31 then 2 ^ 25 - 2 else 19529728) := by
  decide +kernel

/-- **A lane of a region keeps `v` away**: if `v = n·2^e` lies within `2^y·β` of the lane `J`,
`β ≤ (logK k)/2^(82-k)`, then `v` is `Near`: an integer lane leaves only `2^y`, any other excepted
lane only an input checked one by one. -/
theorem lane_near {R : RegionS} {neg : Bool} {k q0 kp kn : ℕ} (h : Cert.Log2OK R neg k q0 kp kn)
    (hk : k ≤ 31) {J : ℕ} (hJ : J < R.nb * 2 ^ 16) {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k /
        2 ^ 48))| ≤
      Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48)) * β) :
    Near v := by
  have hc := lanesEnc (R := R) (neg := neg) (k := k) (q0 := q0) (kp := kp) (kn := kn)
    h.len h.cs h.r h.a
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  have hV := lanes_val (neg := neg) (k := k) (q0 := q0) h.E0 J
  set V := Real.exp (Real.log 2 * (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48))
  have hm : V * β ≤ R.C.K / 2 ^ R.C.M * V := by
    rw [h.C]; dsimp only
    have hV0 : 0 < V := Real.exp_pos _
    calc V * β ≤ V * ((logK k : ℝ) / 2 ^ (82 - k)) := by gcongr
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

/-- `lane_near` for the point `y = (2^24 + 2i)·2^(k-48)` of `log2 x > 0`. -/
theorem near_pos {k i : ℕ} (hk : k ≤ 31) (hi : i < (if k < 31 then 2 ^ 23 else 1))
    {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (Real.log 2 * ((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48))| ≤
      Real.exp (Real.log 2 * ((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48)) * β) :
    Near v := by
  obtain ⟨hq, hnb⟩ := pos_facts k hk
  have hJ : i < (Cert.pos k).nb * 2 ^ 16 := by split_ifs at hi hnb <;> omega
  apply lane_near (Cert.pos_spec k hk).1 hk hJ hβ hv he hn
  have e : (if false = true then (-1 : ℝ) else 1) * ((Cert.posq0 k : ℕ) : ℝ) + 2 * (i : ℝ) =
      2 ^ 24 + 2 * i := by
    rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  rw [e]; exact hx

/-- `lane_near` for the point `-y`, `y = (2^24 + 2i)·2^(k-48)`, of `log2 x < 0`. -/
theorem near_neg {k i : ℕ} (hk : k ≤ 31)
    (hi : 2 ^ 24 + 2 * i ≤ (if k < 31 then 2 ^ 25 - 2 else 19529728))
    {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (Real.log 2 * -((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48))| ≤
      Real.exp (Real.log 2 * -((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48)) * β) :
    Near v := by
  obtain ⟨hev, hq1, hnb, hq2⟩ := neg_facts k hk
  have hiq : 2 ^ 24 + 2 * i ≤ Cert.negq0 k := by rw [hq2]; exact hi
  apply lane_near (Cert.neg_spec k hk).1 hk (J := (Cert.negq0 k - 2 ^ 24) / 2 - i) (by omega)
    hβ hv he hn
  have e2 : 2 * ((Cert.negq0 k - 2 ^ 24) / 2 - i) + 2 ^ 24 + 2 * i = Cert.negq0 k := by omega
  have e3 : ((2 * ((Cert.negq0 k - 2 ^ 24) / 2 - i) + 2 ^ 24 + 2 * i : ℕ) : ℝ) =
      Cert.negq0 k := by rw [e2]
  have e : (if true = true then (-1 : ℝ) else 1) * ((Cert.negq0 k : ℕ) : ℝ) +
      2 * (((Cert.negq0 k - 2 ^ 24) / 2 - i : ℕ) : ℝ) = -(2 ^ 24 + 2 * i) := by
    simp only [↓reduceIte]; push_cast at e3 ⊢; linarith only [e3]
  rw [e, neg_mul, neg_div]; exact hx

/-! ## The output points -/

/-- A binary32 `W ≥ 2^-24·(1 - 2^-29)`, `W < 256`, is a point `(2^24 + 2i)·2^(k-48)` of the binade
`2^(k-24)`. -/
theorem decomp {W : ℝ} (hW : OnGrid W) (hlo : (1 - 1 / 2 ^ 29) / 2 ^ 24 ≤ W) (hhi : W < 256) :
    ∃ k i : ℕ, k ≤ 31 ∧ i < 2 ^ 23 ∧ W = (2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48 ∧
      (2 : ℝ) ^ ((k : ℤ) - 24) ≤ W := by
  have hW0 : 0 < W := lt_of_lt_of_le (by norm_num) hlo
  set KB := Int.log 2 W
  have h1 : (2 : ℝ) ^ KB ≤ W := Int.zpow_log_le_self (by norm_num) hW0
  have h2 : W < (2 : ℝ) ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) W
  obtain ⟨n, hn⟩ := exists_int_of_le hW KB (by rwa [abs_of_pos hW0])
  have hp : (0 : ℝ) < 2 ^ (KB - 23) := zpow_pos (by norm_num) _
  have e1 : (2 : ℝ) ^ KB = 2 ^ 23 * 2 ^ (KB - 23) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
  have e2 : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * 2 ^ (KB - 23) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
  have hn1 : (2 : ℝ) ^ 23 ≤ n := by
    rw [e1, hn] at h1; exact le_of_mul_le_mul_right h1 hp
  have hn2 : (n : ℝ) < 2 ^ 24 := by
    rw [e2, hn] at h2; exact lt_of_mul_lt_mul_right h2 hp.le
  have hn1' : (2 : ℤ) ^ 23 ≤ n := by exact_mod_cast hn1
  have hn2' : n < (2 : ℤ) ^ 24 := by exact_mod_cast hn2
  have hKlo : -24 ≤ KB := by
    by_contra hK
    have hn3 : (n : ℝ) ≤ 2 ^ 24 - 1 := by
      have : n ≤ (2 : ℤ) ^ 24 - 1 := by omega
      exact_mod_cast this
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [e2] at this
    have h3 : W ≤ (2 ^ 24 - 1) * 2 ^ (KB - 23) := by
      rw [hn]; exact mul_le_mul_of_nonneg_right hn3 hp.le
    norm_num at this h3 hlo
    nlinarith only [this, h3, hlo, hp]
  have hKhi : KB ≤ 7 := by
    by_contra hK
    have : (2 : ℝ) ^ (8 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, h1, hhi]
  refine ⟨(KB + 24).toNat, (n - 2 ^ 23).toNat, by omega, by omega, ?_, ?_⟩
  · have ei : (((n - 2 ^ 23).toNat : ℕ) : ℝ) = n - 2 ^ 23 := by
      have : ((n - 2 ^ 23).toNat : ℤ) = n - 2 ^ 23 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have ek : (2 : ℝ) ^ (KB + 24).toNat / 2 ^ 48 = 2 ^ (KB - 23) / 2 := by
      have h1' : (2 : ℝ) ^ (KB + 24).toNat = 2 ^ (KB + 24) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [h1', zpow_add₀ two_ne_zero, zpow_sub₀ two_ne_zero]; norm_num; ring
    rw [ei, mul_div_assoc, ek, hn]; ring
  · rw [Int.toNat_of_nonneg (by omega)]; simpa using h1

/-! ## Every input -/

/-- **An input within reach of a binary32 `Y`** is `Near`. -/
theorem near_of_close {v : ℝ} (hg : OnGrid v) (hv0 : 0 < v) {Y L b : ℝ} (hYg : OnGrid Y)
    (hL : Real.log v = Real.log 2 * L) (hY : |Y - L| ≤ b) (hb0 : 0 ≤ b)
    (hb8 : b ≤ 8 / 2 ^ 53 * |L|) (hb2 : 1 / 20 ≤ |L| → b ≤ 2 / 2 ^ 53 * |L|)
    (hL24 : 1 / 2 ^ 24 ≤ |L|) (hLlo : -149 ≤ L) (hLhi : L < 128) : Near v := by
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
  have l21 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith only [this]
  have hLa0 : 0 < |L| := lt_of_lt_of_le (by norm_num) hL24
  have hb30 : b ≤ |L| / 2 ^ 30 := by linarith only [hb8, hLa0]
  set W := |Y| with hWdef
  have hWL := abs_sub_abs_le_abs_sub Y L
  have hLW := abs_sub_abs_le_abs_sub L Y
  rw [abs_sub_comm] at hLW
  have hW1 : |L| - b ≤ W := by linarith only [hLW, hY]
  have hW2 : W ≤ |L| + b := by linarith only [hWL, hY]
  have hLW2 : |L| ≤ 2 * W := by linarith only [hW1, hb30, hLa0]
  have hLabs : |L| ≤ 149 := abs_le.2 ⟨by linarith only [hLlo], by linarith only [hLhi]⟩
  have hWg : OnGrid W := by
    rcases abs_choice Y with h | h <;> rw [hWdef, h]
    exacts [hYg, onGrid_neg hYg]
  obtain ⟨k, i, hk31, hi, hWk, hKW⟩ := decomp hWg
    (by norm_num at hL24 ⊢; linarith only [hW1, hb30, hL24]) (by linarith only [hW2, hb30, hLabs])
  set KB : ℤ := (k : ℤ) - 24 with hKB
  have hK2 : W < 2 ^ (KB + 1) := by
    have : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * (2 ^ k / 2 ^ 48) * 2 := by
      rw [hKB, show (k : ℤ) - 24 + 1 = k + (-48 + 25) by ring, zpow_add₀ two_ne_zero, zpow_natCast]
      norm_num; ring
    have hi' : (i : ℝ) < 2 ^ 23 := by exact_mod_cast hi
    have hp : (0 : ℝ) < 2 ^ k / 2 ^ 48 := by positivity
    rw [this, hWk, mul_div_assoc]; nlinarith only [hi', hp]
  set b' := Real.log 2 * b with hb'def
  have hb0' : 0 ≤ b' := by positivity
  have hbc : b' ≤ (if k ≤ 19 then 9 else 4) / 2 ^ 53 * (Real.log 2 * |L|) := by
    have hc : b ≤ (if k ≤ 19 then 9 else 4) / 2 ^ 53 * |L| := by
      split_ifs with h19
      · linarith only [hb8, hLa0]
      · have h20 : 1 / 20 ≤ |L| := by
          have : (2 : ℝ) ^ (-4 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
          norm_num at this; linarith only [this, hKW, hW2, hb30, hW1]
        linarith only [hb2 h20, hLa0]
    rw [hb'def]
    calc Real.log 2 * b ≤ Real.log 2 * ((if k ≤ 19 then 9 else 4) / 2 ^ 53 * |L|) := by gcongr
      _ = _ := by ring
  have hK2' : Real.log 2 * |L| < 2 ^ (KB + 1) := by
    have : Real.log 2 * |L| ≤ 7 / 10 * |L| := by nlinarith only [l21, hLa0]
    linarith only [this, hK2, hW1, hb30, hLW2, hLa0]
  have hβ := margin_of hKB (by omega) hK2' hb0' hbc
  have hb1 : b' ≤ 1 := by
    have : b ≤ 1 := by linarith only [hb30, hLabs]
    nlinarith only [this, hb0, l21, l20]
  have hμl0 : |Real.log v - Real.log 2 * Y| ≤ b' := by
    rw [hL, ← mul_sub, abs_mul, abs_of_pos l20, hb'def, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hY l20.le
  have hY0 : Y ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hWdef
    linarith only [hWdef, hW1, hb30, hLa0]
  rcases lt_or_gt_of_ne hY0 with hYn | hYp
  · have hWY : W = -Y := by rw [hWdef, abs_of_neg hYn]
    have hYe : Y = -((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48) := by linarith only [hWk, hWY]
    rw [hYe] at hμl0
    have hx := exp_near hμl0 hb1
    rw [Real.exp_log hv0] at hx
    have hi' : 2 ^ 24 + 2 * i ≤ (if k < 31 then 2 ^ 25 - 2 else 19529728) := by
      split_ifs with h31
      · omega
      · obtain rfl : k = 31 := by omega
        have hWr : W ≤ 149 + 1 / 2 ^ 20 := by linarith only [hW2, hb30, hLabs]
        rw [hWk] at hWr
        have : (i : ℝ) < 1376257 := by norm_num at hWr; linarith only [hWr]
        have : i < 1376257 := by exact_mod_cast this
        omega
    exact near_neg hk31 hi' hβ hn he hn24 hx
  · rw [hWdef, abs_of_pos hYp] at hWk
    rw [hWk] at hμl0
    have hx := exp_near hμl0 hb1
    rw [Real.exp_log hv0] at hx
    have hi' : i < (if k < 31 then 2 ^ 23 else 1) := by
      split_ifs with h31
      · exact hi
      · obtain rfl : k = 31 := by omega
        have hLp : L ≤ |L| := le_abs_self L
        have hYr : Y < 128 + 1 / 2 ^ 20 := by
          have := (abs_le.1 hY).2; linarith only [this, hb30, hLabs, hLhi]
        rw [hWk] at hYr
        have : (i : ℝ) < 1 := by norm_num at hYr; linarith only [hYr]
        exact_mod_cast this
    exact near_pos hk31 hi' hβ hn he hn24 hx

/-- **An input checked one by one**: no binary32 lies within `b` of its `log2`. -/
theorem pt_cell_far {c : ℕ × Bool × ℕ × ℕ × ℕ} (h : ptCellOK c = true) {Y : ℝ} (hY : OnGrid Y)
    (hb : |Y - Real.logb 2 (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))| ≤
      log2fB (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))) : False := by
  obtain ⟨w, neg, Ng, kk, cc⟩ := c
  simp only [ptCellOK, boundsOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq,
    Nat.blt_eq, and_assoc] at h
  obtain ⟨hw, hk31, hk1, hN1, hN2, hcc, hbb, hxd, hlt, hgt⟩ := h
  dsimp only at hb
  rw [(val_wordOK hw).2] at hb
  set x : ℝ := ((wordQ w).1 : ℝ) / (wordQ w).2 with hxdef
  have hx : 0 < x := by
    obtain ⟨a, b⟩ := wordQ_pos hw
    exact div_pos (by exact_mod_cast a) (by exact_mod_cast b)
  set lo := 2 * Ng * 2 ^ kk
  set hi := (2 * Ng + 2) * 2 ^ kk
  have hs := fun {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (((cc * (Ng + 1) : ℕ) : ℝ) / ((2 ^ (100 - kk) : ℕ) : ℝ))) =>
    bounds_sound (two := true) (neg := neg) (lo := if neg then hi else lo)
      (hi := if neg then lo else hi) hbb hxd hlt hgt ht0 ht
  have h0 := hs le_rfl (by positivity)
  simp only [sub_zero, add_zero] at h0
  rw [← logb_eq] at h0
  set L := Real.logb 2 x
  have hp : (0 : ℝ) < 2 ^ kk := by positivity
  have hNg : (2 : ℝ) ^ 23 ≤ Ng := by exact_mod_cast hN1
  -- `|L|` between the two numbers
  have hA : 2 * (Ng : ℝ) * 2 ^ kk / 2 ^ 48 < |L| ∧ |L| < (2 * (Ng : ℝ) + 2) * 2 ^ kk / 2 ^ 48 := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, expArg, one_mul, lo, hi] at h0
      push_cast at h0
      have : 0 < L := lt_trans (by positivity) h0.1
      rw [abs_of_pos this]; exact h0
    · simp only [↓reduceIte, expArg, neg_mul, one_mul, lo, hi] at h0
      push_cast at h0
      have : L < 0 := lt_trans h0.2 (by rw [neg_lt_zero]; positivity)
      rw [abs_of_neg this]; constructor <;> linarith only [h0.1, h0.2]
  have hbB : log2fB x ≤ ((cc * (Ng + 1) : ℕ) : ℝ) / ((2 ^ (100 - kk) : ℕ) : ℝ) := by
    have hc' : (cc : ℝ) = 8 ∨ ((cc : ℝ) = 2 ∧ 1 / 20 ≤ |L|) := by
      rcases hcc with rfl | ⟨rfl, h20⟩
      · left; norm_num
      · right; refine ⟨by norm_num, le_trans ?_ hA.1.le⟩
        have e3 : (2 : ℝ) ^ 20 ≤ 2 ^ kk := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [le_div_iff₀ (by norm_num)]; nlinarith only [e3, hNg]
    refine (log2fB_le hx hc').trans ?_
    have e : ((2 ^ (100 - kk) : ℕ) : ℝ) * 2 ^ kk = 2 ^ 100 := by
      push_cast; rw [← pow_add]; congr 1; omega
    have hcc0 : (0 : ℝ) ≤ cc := Nat.cast_nonneg _
    calc (cc : ℝ) / 2 ^ 53 * |L|
        ≤ cc / 2 ^ 53 * ((2 * (Ng : ℝ) + 2) * 2 ^ kk / 2 ^ 48) := by gcongr; exact hA.2.le
      _ = (cc * ((Ng : ℝ) + 1)) * 2 ^ kk / 2 ^ 100 := by ring
      _ = _ := by rw [← e]; push_cast; field_simp
  have hb0 : 0 ≤ log2fB x := by unfold log2fB; positivity
  have h1 := hs hb0 hbB
  rw [← logb_eq] at h1
  have hY' := abs_le.1 hb
  -- `|Y|` strictly between `Ng·2^(kk-47)` and `(Ng+1)·2^(kk-47)`
  have hB : 2 * (Ng : ℝ) * 2 ^ kk / 2 ^ 48 < |Y| ∧ |Y| < (2 * (Ng : ℝ) + 2) * 2 ^ kk / 2 ^ 48 := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, expArg, one_mul, lo, hi] at h1
      push_cast at h1
      have : 0 < Y := by
        have : (0 : ℝ) < 2 * Ng * 2 ^ kk / 2 ^ 48 := by positivity
        linarith only [this, h1.1, hY'.1]
      rw [abs_of_pos this]; constructor <;> linarith only [h1.1, h1.2, hY'.1, hY'.2]
    · simp only [↓reduceIte, expArg, neg_mul, one_mul, lo, hi] at h1
      push_cast at h1
      have : Y < 0 := by
        have : (0 : ℝ) < 2 * Ng * 2 ^ kk / 2 ^ 48 := by positivity
        linarith only [this, h1.2, hY'.2]
      rw [abs_of_neg this]; constructor <;> linarith only [h1.1, h1.2, hY'.1, hY'.2]
  have hz : (2 : ℝ) ^ kk / 2 ^ 48 = 2 ^ ((kk : ℤ) - 24) / 2 ^ 24 := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast]; norm_num; ring
  have hYg : OnGrid |Y| := by
    rcases abs_choice Y with h | h <;> rw [h]; exacts [hY, onGrid_neg hY]
  have hE : (2 : ℝ) ^ ((kk : ℤ) - 24) ≤ |Y| := by
    have : (2 : ℝ) ^ ((kk : ℤ) - 24) ≤ 2 * Ng * 2 ^ kk / 2 ^ 48 := by
      rw [mul_div_assoc, hz]
      have : (0 : ℝ) < 2 ^ ((kk : ℤ) - 24) := zpow_pos (by norm_num) _
      rw [mul_div_assoc']; rw [le_div_iff₀ (by norm_num)]; nlinarith only [this, hNg]
    linarith only [this, hB.1]
  obtain ⟨n, hn⟩ := exists_int_of_le hYg _ (by rwa [abs_abs])
  have e2 : (2 : ℝ) ^ ((kk : ℤ) - 24 - 23) = 2 * 2 ^ kk / 2 ^ 48 := by
    rw [show (kk : ℤ) - 24 - 23 = kk - 47 by ring, zpow_sub₀ two_ne_zero, zpow_natCast]; norm_num
    ring
  rw [hn, e2] at hB
  have hq : (0 : ℝ) < 2 * 2 ^ kk / 2 ^ 48 := by positivity
  have hB1 : (Ng : ℝ) < n := by
    have : (Ng : ℝ) * (2 * 2 ^ kk / 2 ^ 48) < n * (2 * 2 ^ kk / 2 ^ 48) := by
      linarith only [hB.1]
    exact lt_of_mul_lt_mul_right this hq.le
  have hB2 : (n : ℝ) < Ng + 1 := by
    have : (n : ℝ) * (2 * 2 ^ kk / 2 ^ 48) < (Ng + 1) * (2 * 2 ^ kk / 2 ^ 48) := by
      linarith only [hB.2]
    exact lt_of_mul_lt_mul_right this hq.le
  have : (Ng : ℤ) < n := by exact_mod_cast hB1
  have : n < (Ng : ℤ) + 1 := by exact_mod_cast hB2
  omega

set_option maxRecDepth 4000 in
/-- Every positive input: a binary32 within `b` of `log2 x` is `log2 x`. -/
theorem in_word (x : Binary32) (hx : Fin32 x) (hpos : 0 < val x) (y : Binary32) (hy : Fin32 y)
    (h : |val y - Real.logb 2 (val x)| ≤ log2fB (val x)) : val y = Real.logb 2 (val x) := by
  set v := val x with hvdef
  have hg := onGrid_val hx
  have hv1 : v < 2 ^ 128 := val_lt_128 x hx
  by_cases h1 : v = 1
  · rw [h1] at h ⊢
    simp only [Real.logb_one, log2fB, abs_zero, mul_zero, sub_zero] at h ⊢
    exact abs_nonpos_iff.1 h
  obtain ⟨m, e, hv, hm, he⟩ := hg
  rw [← hvdef] at hv
  have l20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have l21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have hlog : Real.log v = Real.log 2 * Real.logb 2 v := by
    rw [Real.logb]; field_simp
  have hLhi : Real.logb 2 v < 128 := by
    have := log_lt_two_pow (n := 128) hpos hv1
    push_cast at this; rw [hlog] at this; nlinarith only [this, l20]
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) (zpow_pos (by norm_num) _).le
    linarith only [this, hv, hpos]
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
    have := abs_log_ge he hm hv hpos h1
    rw [hlog, abs_mul, abs_of_pos l20] at this
    have : 0 ≤ |Real.logb 2 v| := abs_nonneg _
    nlinarith only [this, ‹1 / 2 ^ 24 ≤ Real.log 2 * |Real.logb 2 v|›, l21]
  have hb0 : 0 ≤ log2fB v := by unfold log2fB; positivity
  have hb8 : log2fB v ≤ 8 / 2 ^ 53 * |Real.logb 2 v| := log2fB_le hpos (Or.inl rfl)
  obtain ⟨t, ht⟩ | ⟨N, E, dd, h1, h2, h3, h4⟩ := near_of_close (onGrid_val hx) hpos (onGrid_val hy)
    hlog h hb0 hb8 (fun h20 => log2fB_le hpos (Or.inr ⟨rfl, h20⟩)) hV24 hLlo hLhi
  swap
  · exfalso
    have hw := word_of_near x hx hpos h1 h2 h3
    simp only [Cert.listed, Bool.or_eq_true, Nat.ble_eq] at h4
    rcases h4 with h4 | h4
    · have := (word_pos hx hpos).2; omega
    obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 h4
    have hcw : c.1 = ExecFloat.Binary.toNatBits x := by
      rw [hw]; simpa using hcw
    have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
      rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [hvdef, hx'] at h
    exact pt_cell_far (List.all_eq_true.1 Cert.cells_ok c hc) (onGrid_val hy) h
  rw [← hvdef] at ht
  have hLt : Real.logb 2 v = t := by
    rw [ht, Real.logb, Real.log_zpow]; field_simp
  rw [hLt] at h hLlo hLhi hb8 ⊢
  have ht1 : |t| ≤ 149 := by
    have : (-149 : ℝ) ≤ t ∧ (t : ℝ) < 128 := ⟨hLlo, hLhi⟩
    have : -149 ≤ t ∧ t < 128 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    exact abs_le.2 ⟨by omega, by omega⟩
  have hgt : OnGrid (t : ℝ) := by
    have := onGrid_of_int t 0 (by omega) (by norm_num)
    simpa using this
  apply eq_of_near (onGrid_val hy) hgt
  have ha : 0 ≤ |(t : ℝ)| := abs_nonneg _
  calc _ ≤ _ := h
    _ ≤ _ := hb8
    _ ≤ _ := by linarith only [ha]

end Mathri.Log2.F32.IN

namespace Mathri.TMD

/-- **The statement of the axiom `log2f_in_tmd`, proved**, with no axiom beyond Lean's. -/
theorem log2f_in_tmd_proved : Log2fInTMD log2fInHard := by
  intro x hx hpos
  simp only [log2fInHard, List.lookup]
  exact fun y hy h => Mathri.Log2.F32.IN.in_word x hx hpos y hy h

end Mathri.TMD
