/-
The statement of the axiom `Mathri.TMD.logf_in_tmd`, proved in the kernel (`logf_in_tmd_proved`).

If a binary32 `y` lies within `b` of `log x`, then `x` lies within the margin of `logf`'s lanes of
`e^y` (`Mathri.Log.F32.CR.exp_near`, `Mathri.Log.F32.CR.margin_of`). The regions of
`Mathri.Log.F32.IN.Cert` hold `e^y` for every binary32 `y` with `2^-24 ≤ |y|` in the range of `log`,
checked against the binary32 grid: an input that close to a lane is listed (`lane_listed`), either a
hard case, or a word past the finite ones, or an input checked one by one (`pt_cell_far`). The hard
cases are checked one by one too: `log x` lies strictly between the two listed ends (`hard_encl`).
The list's one exact entry is `x = 1`, where `log x = 0` (`one_word`).

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Log.F32.IN.Cert
public import Mathri.Log.F32.IN.TMDPoint
public import Mathri.Log.F32.Lanes
import Mathri.Log.F32.CR.TMDMid
import Mathri.F32.EndsX
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Log.F32.IN

open Mathri.F32 Mathri.LaneGeo Mathri.TMD Mathri.Log.F32.CR Mathri.Log.F32
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `b(v) ≤ c·2^-53·|log v|`, with `c = 4` far from 1. -/
private theorem logfB_le {v : ℝ} (hv : 0 < v) {c : ℝ} (hc : c = 9 ∨ (c = 4 ∧ 1 / 31 ≤ |Real.log v|)) :
    logfB v ≤ c / 2 ^ 53 * |Real.log v| := by
  unfold logfB
  have ha := abs_nonneg (Real.log v)
  split_ifs with h1
  · rcases hc with rfl | ⟨rfl, h⟩
    · exact le_rfl
    · exact absurd (abs_log_lt hv h1) (not_lt.2 h)
  · rcases hc with rfl | ⟨rfl, h⟩
    · gcongr; norm_num
    · exact le_rfl

/-- What a lane says of an input within its margin: its word is listed. -/
def Near (v : ℝ) : Prop :=
  ∃ N E dd : ℕ, v = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
    (E + dd < 25 ∨ 2 ^ 23 ≤ N) ∧ Cert.listed (nearWord E dd N) = true

/-! ## The regions -/

/-- The regions of `log x > 0` start at `2^24` and reach `128·log 2`. -/
private theorem pos_facts : ∀ k, k ≤ 30 → Cert.posq0 k = 2 ^ 24 ∧
    (if k < 30 then 2 ^ 23 else 3240473) ≤ (Cert.pos k).nb * 2 ^ 16 := by
  decide +kernel

/-- The regions of `log x < 0` start at the even `q0` of the binade's top, or of `149·log 2`. -/
private theorem neg_facts : ∀ k, k ≤ 30 → Cert.negq0 k % 2 = 0 ∧ 2 ^ 24 ≤ Cert.negq0 k ∧
    (Cert.negq0 k - 2 ^ 24) / 2 < (Cert.neg k).nb * 2 ^ 16 ∧
    Cert.negq0 k = (if k < 30 then 2 ^ 25 - 2 else 27073952) := by
  decide +kernel

/-- **A lane of a region keeps `v` away**: if `v = n·2^e` lies within `e^y·β` of the lane `J`,
`β ≤ (logK k)/2^(82-k)`, then an excepted lane is near `v` and `v` is listed. -/
private theorem lane_listed {R : RegionS} {neg : Bool} {k q0 kp kn : ℕ} (h : Cert.LogOK R neg k q0 kp kn)
    {J : ℕ} (hJ : J < R.nb * 2 ^ 16) {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48)| ≤
      Real.exp (((if neg then -1 else 1) * (q0 : ℝ) + 2 * J) * 2 ^ k / 2 ^ 48) * β) :
    Near v := by
  have hc := lanesEnc (R := R) (neg := neg) (k := k) (q0 := q0) (kp := kp) (kn := kn)
    h.len h.cs h.r h.a
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  have hV := lanes_val (neg := neg) (k := k) (q0 := q0) h.E0 J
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

/-- `lane_listed` for the point `y = (2^24 + 2i)·2^(k-48)` of `log x > 0`. -/
private theorem near_pos {k i : ℕ} (hk : k ≤ 30) (hi : i < (if k < 30 then 2 ^ 23 else 3240473))
    {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp ((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48)| ≤
      Real.exp ((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48) * β) :
    Near v := by
  obtain ⟨hq, hnb⟩ := pos_facts k hk
  have hJ : i < (Cert.pos k).nb * 2 ^ 16 := by split_ifs at hi hnb <;> omega
  apply lane_listed (Cert.pos_spec k hk).1 hJ hβ hv he hn
  have e : (if false = true then (-1 : ℝ) else 1) * ((Cert.posq0 k : ℕ) : ℝ) + 2 * (i : ℝ) =
      2 ^ 24 + 2 * i := by
    rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  rw [e]; exact hx

/-- `lane_listed` for the point `-y`, `y = (2^24 + 2i)·2^(k-48)`, of `log x < 0`. -/
private theorem near_neg {k i : ℕ} (hk : k ≤ 30)
    (hi : 2 ^ 24 + 2 * i ≤ (if k < 30 then 2 ^ 25 - 2 else 27073952))
    {β : ℝ} (hβ : β ≤ (logK k : ℝ) / 2 ^ (82 - k))
    {v : ℝ} {n : ℕ} {e : ℤ} (hv : v = n * 2 ^ e) (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |v - Real.exp (-((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48))| ≤
      Real.exp (-((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48)) * β) :
    Near v := by
  obtain ⟨hev, hq1, hnb, hq2⟩ := neg_facts k hk
  have hiq : 2 ^ 24 + 2 * i ≤ Cert.negq0 k := by rw [hq2]; exact hi
  apply lane_listed (Cert.neg_spec k hk).1 (J := (Cert.negq0 k - 2 ^ 24) / 2 - i) (by omega)
    hβ hv he hn
  have e2 : 2 * ((Cert.negq0 k - 2 ^ 24) / 2 - i) + 2 ^ 24 + 2 * i = Cert.negq0 k := by omega
  have e3 : ((2 * ((Cert.negq0 k - 2 ^ 24) / 2 - i) + 2 ^ 24 + 2 * i : ℕ) : ℝ) =
      Cert.negq0 k := by rw [e2]
  have e : (if true = true then (-1 : ℝ) else 1) * ((Cert.negq0 k : ℕ) : ℝ) +
      2 * (((Cert.negq0 k - 2 ^ 24) / 2 - i : ℕ) : ℝ) = -(2 ^ 24 + 2 * i) := by
    simp only [↓reduceIte]; push_cast at e3 ⊢; linarith only [e3]
  rw [e, neg_mul, neg_div]; exact hx

/-! ## Every input -/

/-- **An input within reach of a binary32 `Y`** is `Near`. -/
private theorem near_of_close {v : ℝ} (hg : OnGrid v) (hv0 : 0 < v) {Y b : ℝ} (hYg : OnGrid Y)
    (hY : |Y - Real.log v| ≤ b) (hb0 : 0 ≤ b) (hb9 : b ≤ 9 / 2 ^ 53 * |Real.log v|)
    (hb4 : 1 / 31 ≤ |Real.log v| → b ≤ 4 / 2 ^ 53 * |Real.log v|)
    (hL24 : 1 / 2 ^ 24 ≤ |Real.log v|) (hLlo : -(149 * 0.6931471808) < Real.log v)
    (hLhi : Real.log v < 128 * 0.6931471808) : Near v := by
  obtain ⟨m, e, hv, hm, he⟩ := hg
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) (zpow_pos (by norm_num) _).le
    linarith only [this, hv, hv0]
  have hn : v = ((m.toNat : ℕ) : ℝ) * 2 ^ e := by
    rw [hv, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  have hn24 : m.toNat < 2 ^ 24 := by have := (abs_lt.1 hm).2; omega
  set L := Real.log v with hLdef
  have hLa0 : 0 < |L| := lt_of_lt_of_le (by norm_num) hL24
  have hb30 : b ≤ |L| / 2 ^ 30 := by linarith only [hb9, hLa0]
  set W := |Y| with hWdef
  have hWL := abs_sub_abs_le_abs_sub Y L
  have hLW := abs_sub_abs_le_abs_sub L Y
  rw [abs_sub_comm] at hLW
  have hW1 : |L| - b ≤ W := by linarith only [hLW, hY]
  have hW2 : W ≤ |L| + b := by linarith only [hWL, hY]
  have hLW2 : |L| ≤ 2 * W := by linarith only [hW1, hb30, hLa0]
  have hLabs : |L| ≤ 104 := abs_le.2 ⟨by linarith only [hLlo], by linarith only [hLhi]⟩
  have hWg : OnGrid W := by
    rcases abs_choice Y with h | h <;> rw [hWdef, h]
    exacts [hYg, onGrid_neg hYg]
  obtain ⟨k, i, hk31, hi, hWk, hKW⟩ := decomp hWg
    (by norm_num at hL24 ⊢; linarith only [hW1, hb30, hL24]) (by linarith only [hW2, hb30, hLabs])
  set KB : ℤ := (k : ℤ) - 24 with hKB
  have hk30 : k ≤ 30 := by
    by_contra hk
    have : (2 : ℝ) ^ (7 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hKW, hW2, hb30, hLabs]
  have hp : (0 : ℝ) < 2 ^ k / 2 ^ 48 := by positivity
  have hK : (2 : ℝ) ^ (KB + 1) = 2 ^ 25 * (2 ^ k / 2 ^ 48) := by
    rw [hKB, show (k : ℤ) - 24 + 1 = k + (-48 + 25) by ring, zpow_add₀ two_ne_zero, zpow_natCast]
    norm_num; ring
  have hWle : W ≤ (2 ^ 25 - 2) * (2 ^ k / 2 ^ 48) := by
    have hi' : (i : ℝ) + 1 ≤ 2 ^ 23 := by exact_mod_cast (by omega : i + 1 ≤ 2 ^ 23)
    rw [hWk, mul_div_assoc]; nlinarith only [hi', hp]
  have hK2' : |L| < 2 ^ (KB + 1) := by
    rw [hK]; linarith only [hW1, hb30, hLW2, hWle, hp]
  have hbc : b ≤ (if k ≤ 19 then 9 else 4) / 2 ^ 53 * |L| := by
    split_ifs with h19
    · exact hb9
    · apply hb4
      have : (2 : ℝ) ^ (-4 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith only [this, hKW, hW2, hb30, hLa0]
  have hβ := margin_of hKB (by omega) hK2' hb0 hbc
  have hb1 : b ≤ 1 := by linarith only [hb30, hLabs]
  have hμl0 : |Real.log v - Y| ≤ b := by rw [abs_sub_comm]; exact hY
  have hY0 : Y ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hWdef
    linarith only [hWdef, hW1, hb30, hLa0]
  rcases lt_or_gt_of_ne hY0 with hYn | hYp
  · have hWY : W = -Y := by rw [hWdef, abs_of_neg hYn]
    have hYe : Y = -((2 ^ 24 + 2 * i) * 2 ^ k / 2 ^ 48) := by linarith only [hWk, hWY]
    rw [hYe] at hμl0
    have hx := exp_near hμl0 hb1
    rw [Real.exp_log hv0] at hx
    have hi' : 2 ^ 24 + 2 * i ≤ (if k < 30 then 2 ^ 25 - 2 else 27073952) := by
      split_ifs with h30
      · omega
      · obtain rfl : k = 30 := by omega
        have hWr : W < 149 * 0.6931471808 + 1 / 2 ^ 20 := by
          have : |L| < 149 * 0.6931471808 := abs_lt.2 ⟨hLlo, by linarith only [hLhi]⟩
          linarith only [hW2, hb30, hLabs, this]
        rw [hWk] at hWr
        have : (i : ℝ) < 5148369 := by norm_num at hWr; linarith only [hWr]
        have : i < 5148369 := by exact_mod_cast this
        omega
    exact near_neg hk30 hi' hβ hn he hn24 hx
  · rw [hWdef, abs_of_pos hYp] at hWk
    rw [hWk] at hμl0
    have hx := exp_near hμl0 hb1
    rw [Real.exp_log hv0] at hx
    have hi' : i < (if k < 30 then 2 ^ 23 else 3240473) := by
      split_ifs with h30
      · exact hi
      · obtain rfl : k = 30 := by omega
        have hYr : Y < 128 * 0.6931471808 + 1 / 2 ^ 20 := by
          have := (abs_le.1 hY).2; linarith only [this, hb30, hLabs, hLhi]
        rw [hWk] at hYr
        have : (i : ℝ) < 3240473 := by norm_num at hYr; linarith only [hYr]
        exact_mod_cast this
    exact near_pos hk30 hi' hβ hn he hn24 hx

/-- **An input checked one by one**: no binary32 lies within `b` of its `log`. -/
private theorem pt_cell_far {c : ℕ × Bool × ℕ × ℕ × ℕ} (h : ptCellOK c = true) {Y : ℝ} (hY : OnGrid Y)
    (hb : |Y - Real.log (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))| ≤
      logfB (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))) : False := by
  obtain ⟨w, neg, Ng, kk, cc⟩ := c
  simp only [ptCellOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, and_assoc] at h
  obtain ⟨hw, hk30, hcc, hp⟩ := h
  dsimp only at hb
  rw [(val_wordOK hw).2] at hb
  set x : ℝ := ((wordQ w).1 : ℝ) / (wordQ w).2 with hxdef
  have hx : 0 < x := by
    obtain ⟨a, b⟩ := wordQ_pos hw
    exact div_pos (by exact_mod_cast a) (by exact_mod_cast b)
  have hN1 : (2 : ℝ) ^ 23 ≤ Ng := by
    have := hp; simp only [ptOK, Bool.and_eq_true, Nat.ble_eq] at this; exact_mod_cast this.1.1
  have hl1 : ∀ z : ℝ, z / lam false = z := fun z => by simp [lam]
  have hA := ptOK_abs hp le_rfl (by positivity)
  simp only [sub_zero, add_zero, hl1] at hA
  set L := Real.log x
  have hbB : logfB x ≤ ((cc * (Ng + 1) : ℕ) : ℝ) / ((2 ^ (100 - kk) : ℕ) : ℝ) := by
    have hc' : (cc : ℝ) = 9 ∨ ((cc : ℝ) = 4 ∧ 1 / 31 ≤ |L|) := by
      rcases hcc with rfl | ⟨rfl, h20⟩
      · left; norm_num
      · right; refine ⟨by norm_num, le_trans ?_ hA.1.le⟩
        have e3 : (2 : ℝ) ^ 20 ≤ 2 ^ kk := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [le_div_iff₀ (by norm_num)]; nlinarith only [e3, hN1]
    refine (logfB_le hx hc').trans ?_
    have e : ((2 ^ (100 - kk) : ℕ) : ℝ) * 2 ^ kk = 2 ^ 100 := by
      push_cast; rw [← pow_add]; congr 1; omega
    have hcc0 : (0 : ℝ) ≤ cc := Nat.cast_nonneg _
    calc (cc : ℝ) / 2 ^ 53 * |L|
        ≤ cc / 2 ^ 53 * ((2 * (Ng : ℝ) + 2) * 2 ^ kk / 2 ^ 48) := by gcongr; exact hA.2.le
      _ = (cc * ((Ng : ℝ) + 1)) * 2 ^ kk / 2 ^ 100 := by ring
      _ = _ := by rw [← e]; push_cast; field_simp
  have hb0 : 0 ≤ logfB x := by unfold logfB; positivity
  exact pt_far hp hb0 hbB hY (by rw [hl1]; exact hb)

/-- `-∞` is not finite. -/
private theorem not_fin_ninf : ¬ Fin32 ninf := fun h =>
  (fin_iff_word ninf).1 h (by rw [show ExecFloat.Binary.toNatBits ninf = 0xff800000 by decide]; norm_num)

/-- `+∞` is not finite. -/
private theorem not_fin_pinf : ¬ Fin32 pinf := fun h =>
  (fin_iff_word pinf).1 h (by rw [show ExecFloat.Binary.toNatBits pinf = 0x7f800000 by decide]; norm_num)

/-- `v` between two binary32 numbers with none strictly between them: they enclose it. -/
private theorem encl_between {lo hi : Binary32} (flo : Fin32 lo) (fhi : Fin32 hi) {v : ℝ}
    (h1 : val lo ≤ v) (h2 : v ≤ val hi)
    (hb : ∀ z : ℝ, OnGrid z → val lo < z → z < val hi → False) : Encl lo hi v := by
  refine ⟨Or.inr ⟨flo, h1⟩, Or.inr ⟨fhi, h2⟩, fun z fz hl hg => ?_⟩
  rcases hl with hl | ⟨-, hl⟩
  · exact not_fin_ninf (hl ▸ flo)
  rcases hg with hg | ⟨-, hg⟩
  · exact not_fin_pinf (hg ▸ fhi)
  exact hb _ (onGrid_val fz) hl hg

/-- **A hard case**, checked directly: `log x` lies strictly between its listed ends. -/
private theorem hard_encl {c : ℕ × Bool × ℕ × ℕ} (h : hardPtOK c = true) {l u : ℕ}
    (hl : logfInHard.lookup c.1 = some (l, u)) :
    Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits u)
      (Real.log (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))) ∧
      (l ≠ u → ∀ z : Binary32, Fin32 z →
        val z ≠ Real.log (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))) := by
  obtain ⟨w, neg, Ng, kk⟩ := c
  simp only [hardPtOK, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨hw, hp, hlk, hdA, hdB⟩ := h
  dsimp only at hl ⊢
  rw [hl] at hlk
  clear hl
  have hp' := hp
  simp only [ptOK, Bool.and_eq_true, Nat.ble_eq] at hp'
  obtain ⟨⟨hN1, -⟩, hbd⟩ := hp'
  have h0 := boundsOK_sound hbd le_rfl (by simp)
  simp only [sub_zero, add_zero, lam, Bool.false_eq_true, ↓reduceIte, div_one] at h0
  rw [(val_wordOK hw).2]
  set L := Real.log (((wordQ w).1 : ℝ) / (wordQ w).2)
  obtain ⟨fA, vA⟩ := Mathri.F32.of_decodes hdA
  obtain ⟨fB, vB⟩ := Mathri.F32.of_decodes hdB
  have hq : ∀ n : ℕ, ((cellQ neg n kk : ℚ) : ℝ) = (if neg then -1 else 1) * (2 * n * 2 ^ kk / 2 ^ 48) := by
    intro n; unfold cellQ; push_cast; split_ifs <;> ring
  rw [hq] at vA vB
  have hbt : ∀ z : ℝ, OnGrid z → 2 * (Ng : ℝ) * 2 ^ kk / 2 ^ 48 < |z| →
      |z| < (2 * (Ng : ℝ) + 2) * 2 ^ kk / 2 ^ 48 → False := fun z hz h1 h2 =>
    no_between hN1 hz h1 h2
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
    obtain ⟨hl1, hu1⟩ := hlk
    rw [hl1, hu1]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at vA vB
    simp only [expArg, Bool.false_eq_true, ↓reduceIte, one_mul] at h0
    push_cast at vB h0
    have s1 : val (ExecFloat.Binary.ofNatBits (cellWord false Ng kk) : Binary32) < L := by rw [vA]; linarith only [h0.1]
    have s2 : L < val (ExecFloat.Binary.ofNatBits (cellWord false (Ng + 1) kk) : Binary32) := by rw [vB]; linarith only [h0.2]
    refine (fun E => ⟨E, fun _ => encl_ne E (.inr ⟨fA, s1⟩) (.inr ⟨fB, s2⟩)⟩)
      (encl_between fA fB s1.le s2.le fun z hz h1 h2 => hbt z hz ?_ ?_)
    · rw [vA] at h1
      have : (0 : ℝ) < 2 * Ng * 2 ^ kk / 2 ^ 48 := by positivity
      rw [abs_of_pos (by linarith only [this, h1])]; exact h1
    · rw [vB] at h2
      have : (0 : ℝ) < 2 * Ng * 2 ^ kk / 2 ^ 48 := by positivity
      rw [vA] at h1
      rw [abs_of_pos (by linarith only [this, h1])]; linarith only [h2]
  · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
    obtain ⟨hl1, hu1⟩ := hlk
    rw [hl1, hu1]
    simp only [↓reduceIte, neg_mul, one_mul] at vA vB
    simp only [expArg, ↓reduceIte, neg_mul, one_mul] at h0
    push_cast at vB h0
    have s1 : val (ExecFloat.Binary.ofNatBits (cellWord true (Ng + 1) kk) : Binary32) < L := by rw [vB]; linarith only [h0.1]
    have s2 : L < val (ExecFloat.Binary.ofNatBits (cellWord true Ng kk) : Binary32) := by rw [vA]; linarith only [h0.2]
    refine (fun E => ⟨E, fun _ => encl_ne E (.inr ⟨fB, s1⟩) (.inr ⟨fA, s2⟩)⟩)
      (encl_between fB fA s1.le s2.le fun z hz h1 h2 => hbt z hz ?_ ?_)
    · rw [vA] at h2
      have : (0 : ℝ) < 2 * Ng * 2 ^ kk / 2 ^ 48 := by positivity
      rw [abs_of_neg (by linarith only [this, h2])]; linarith only [h2]
    · rw [vB] at h1
      have : (0 : ℝ) < 2 * Ng * 2 ^ kk / 2 ^ 48 := by positivity
      rw [vA] at h2
      rw [abs_of_neg (by linarith only [this, h2])]; linarith only [h1]

/-- The exact entry: `1`, with `+0` as both ends. -/
private theorem one_word : logfInHard.lookup 0x3f800000 = some (0, 0) ∧
    Mathri.F32.decodes 0x3f800000 1 = true ∧ Mathri.F32.decodes 0 0 = true := by
  decide +kernel

/-- The only exact entry is `1`, with `+0` as both ends. -/
private theorem exact_ok : logfInHard.all (fun p => p.2.1 != p.2.2 || (p.1 == 0x3f800000 && p.2.1 == 0)) =
    true := by
  decide +kernel

/-- The word of `1`. -/
private theorem bits_one {x : Binary32} (h1 : val x = 1) : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
  obtain ⟨-, v1⟩ := Mathri.F32.of_decodes one_word.2.1
  rw [bits_of_val (y := ExecFloat.Binary.ofNatBits 0x3f800000) (by rw [h1, v1]; norm_num)
    (by rw [v1]; norm_num)]
  exact bits_lt32 _ (by norm_num)

set_option maxRecDepth 4000 in
/-- Every positive input outside the list: no binary32 lies within `b` of `log x`. -/
private theorem in_word (x : Binary32) (hx : Fin32 x) (hpos : 0 < val x)
    (hl : logfInHard.lookup (ExecFloat.Binary.toNatBits x) = none) (y : Binary32) (hy : Fin32 y)
    (h : |val y - Real.log (val x)| ≤ logfB (val x)) : False := by
  set v := val x with hvdef
  have hv1 : v < 2 ^ 128 := val_lt_128 x hx
  by_cases h1 : v = 1
  · rw [bits_one h1, one_word.1] at hl
    exact absurd hl (by simp)
  obtain ⟨m, e, hv, hm, he⟩ := onGrid_val hx
  rw [← hvdef] at hv
  have l2 := Real.log_two_lt_d9
  have hLhi : Real.log v < 128 * 0.6931471808 := by
    have := log_lt_two_pow (n := 128) hpos hv1
    push_cast at this; linarith only [this, l2]
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) (zpow_pos (by norm_num) _).le
    linarith only [this, hv, hpos]
  have hLlo : -(149 * 0.6931471808) < Real.log v := by
    have h2e : (2 : ℝ) ^ e ≤ v := by
      rw [hv]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have := zpow_pos (by norm_num : (0 : ℝ) < 2) e
      nlinarith only [this, ‹(1 : ℝ) ≤ m›]
    have := Real.log_le_log (zpow_pos (by norm_num) e) h2e
    rw [Real.log_zpow] at this
    have : (-149 : ℝ) ≤ e := by exact_mod_cast he
    nlinarith only [this, ‹(e : ℝ) * Real.log 2 ≤ Real.log v›, l2, Real.log_pos one_lt_two]
  have hV24 := abs_log_ge he hm hv hpos h1
  have hb0 : 0 ≤ logfB v := by unfold logfB; positivity
  obtain ⟨N, E, dd, h1, h2, h3, h4⟩ := near_of_close (onGrid_val hx) hpos (onGrid_val hy) h hb0
    (logfB_le hpos (Or.inl rfl)) (fun h31 => logfB_le hpos (Or.inr ⟨rfl, h31⟩)) hV24 hLlo hLhi
  have hw := word_of_near x hx hpos h1 h2 h3
  simp only [Cert.listed, Bool.or_eq_true, Nat.ble_eq] at h4
  rcases h4 with (h4 | h4) | h4
  · have := (word_pos hx hpos).2; omega
  · rw [← hw, hl] at h4; exact absurd h4 (by decide)
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 h4
  have hcw : c.1 = ExecFloat.Binary.toNatBits x := by
    rw [hw]; simpa using hcw
  have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hvdef, hx'] at h
  exact pt_cell_far (List.all_eq_true.1 Cert.cells_ok c hc) (onGrid_val hy) h

end Mathri.Log.F32.IN

namespace Mathri.TMD

open FloatLib.Floats Mathri.F32

/-- **The statement of the axiom `logf_in_tmd`, proved**, with no axiom beyond Lean's. -/
theorem logf_in_tmd_proved : LogfInTMD logfInHard := by
  intro x hx hpos
  split
  · rename_i l u hl
    have hm := List.all_eq_true.1 Mathri.Log.F32.IN.Cert.hard_cover _ (Mathri.F32.lookup_mem hl)
    simp only [Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with hlu | hm
    · -- the exact entry, `x = 1`
      subst hlu
      have he := List.all_eq_true.1 Mathri.Log.F32.IN.exact_ok _ (Mathri.F32.lookup_mem hl)
      simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨hw, rfl⟩ := he
      obtain ⟨-, v1⟩ := Mathri.F32.of_decodes Mathri.Log.F32.IN.one_word.2.1
      obtain ⟨f0, v0⟩ := Mathri.F32.of_decodes Mathri.Log.F32.IN.one_word.2.2
      have hx1 : val x = 1 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hw, v1]; norm_num
      refine ⟨?_, fun h => (h rfl).elim⟩
      rw [hx1, Real.log_one]
      have := encl_self f0
      rwa [v0, Rat.cast_zero] at this
    obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hm
    have hcw : c.1 = ExecFloat.Binary.toNatBits x := by simpa using hcw
    have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
      rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [← hcw] at hl
    rw [hx']
    exact Mathri.Log.F32.IN.hard_encl (List.all_eq_true.1 Mathri.Log.F32.IN.Cert.hard_ok c hc) hl
  · rename_i hl
    intro y hy
    by_contra h
    exact Mathri.Log.F32.IN.in_word x hx hpos hl y hy (not_lt.1 h)

end Mathri.TMD
