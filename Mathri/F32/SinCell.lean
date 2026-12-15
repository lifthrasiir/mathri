/-
The cells of the 25-bit grid (`Mathri.F32.g25`: binary32's values and their midpoints) from the
lanes of `Mathri.LaneGeo.checkSin`, for the CellPoly axioms of `sin` and `cos`.

* A band of `bandsOK` is separated from every multiple of `2^(q-25)`, which holds every point of
  the grid from `2^(q-P-1)` up: its lanes lie strictly inside one cell (`band_cell`,
  `checkSin_cell`), widened by the margin `M·2^-54·|F| + h` (`CellOK`).
* A lane checked alone (`laneCell`) is separated from every multiple of `2^(q-24)`, the points of
  the grid from `2^(q-P)` up (`SepCell`).
* A listed input (`nearSin`) is enclosed at `2^P` strictly inside its listed cell.
* `cell_of_regions` assembles the statement of the axioms from every binade `E = 115…254` and the
  listed inputs: `M = 64` (`cellCfg`), so the margin is `2^-48·|F|`, and `h = 0`.
-/
module

public import Mathri.F32.SinTMD
public import Mathri.F32.Cell
public import Mathri.F32.LaneCell
import Mathri.F32.CellReal
import Mathri.F32.ScaleReal
import Mathri.F32.Interval
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-- A lane `[lo, hi]` of `2^P·|v|`, `2^q ≤ lo`, widened by its margin (`hiMg`), separated from
every multiple of `2^(q-24)`. -/
def sepCellOne (P M H q lo hi : Nat) : Bool :=
  Nat.ble (pow2 q) lo && Nat.ble 24 q && Nat.ble P (q + 126) &&
    decide (SepCell (q - 24) lo hi (hiMg M H hi))

/-- Lane `j` checked alone against the 25-bit grid, in binade `q`. -/
def laneCell (C : SinCfg) (cs ds : List SQ) (x0 : SQ) (j q : Nat) : Bool :=
  let v := C.val (laneAt C.P cs ds x0 j)
  if 0 < v.1 then sepCellOne C.P C.M C.H q v.1.toNat v.2.toNat
  else Nat.blt 0 (-v.2).toNat && sepCellOne C.P C.M C.H q (-v.2).toNat (-v.1).toNat

/-- The listed lanes `(b, j, q)`, `J = b·2^L + j`: a listed input (`q = 0`), or checked alone in
binade `q`. -/
def excCellOK (C : SinCfg) (cs ds : List SQ) (x0 : SQ) (near : Nat → Bool)
    (xs : List (Nat × Nat × Nat)) : Bool :=
  xs.all fun x =>
    let J := x.1 * 2 ^ cs.length + x.2.1
    if x.2.2 = 0 then near J else laneCell C cs ds x0 J x.2.2

/-- `2^P·g25 n`, for `151 ≤ P`. -/
def g25Q (P n : Nat) : Nat :=
  if n < 2 ^ 24 then n * 2 ^ (P - 150) else (2 ^ 24 + n % 2 ^ 24) * 2 ^ (P + n / 2 ^ 24 - 151)

/-- Lane `J`, enclosed at `2^P`, lies strictly inside the cell `n`: `g25 n < |F| < g25 (n + 1)`. -/
def nearSin (C : SinCfg) (cs ds : List SQ) (x0 : SQ) (J n : Nat) : Bool :=
  let v := C.val (laneAt C.P cs ds x0 J)
  Nat.ble 151 C.P &&
    if 0 < v.1 then decide ((g25Q C.P n : Int) < v.1) && decide (v.2 < g25Q C.P (n + 1))
    else decide ((g25Q C.P n : Int) < -v.2) && decide (-v.1 < g25Q C.P (n + 1))

/-- The configuration of the binade `E` for the cells: margin `64·2^-54 = 2^-48`, `h = 0`. -/
def cellCfg (cos : Bool) (_E : Nat) : SinCfg := { W := 200, P := 96, H := 0, cos := cos, M := 64 }

end Mathri.LaneGeo

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- `F ± (M·2^-54·|F| + h)` lies strictly inside one cell of the 25-bit grid. -/
def CellOK (M : ℕ) (F h : ℝ) : Prop :=
  ∃ n : ℕ, g25 n < |F| - ((M : ℝ) / 2 ^ 54 * |F| + h) ∧
    |F| + ((M : ℝ) / 2 ^ 54 * |F| + h) < g25 (n + 1)

private theorem CellOK.neg {M : ℕ} {F h : ℝ} (hF : CellOK M (-F) h) : CellOK M F h := by
  unfold CellOK at *; rwa [abs_neg] at hF

/-- **A cell of the grid `2^e`** around `w ≥ 2^(e+24)` lies inside one cell of the 25-bit grid. -/
theorem cell_g25 {w b : ℝ} {e N : ℤ} (he : -150 ≤ e) (hw : (2 : ℝ) ^ (e + 24) ≤ w) (hb0 : 0 ≤ b)
    (c1 : N * 2 ^ e < w - b) (c2 : w + b < (N + 1) * 2 ^ e) :
    ∃ n : ℕ, g25 n < w - b ∧ w + b < g25 (n + 1) := by
  have hw0 : 0 < w := lt_of_lt_of_le (two_zpow_pos' _) hw
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hw0 (by norm_num : (1 : ℝ) < 2)
  have hke : e + 24 ≤ k := by
    by_contra hc
    have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (e + 24) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k - 24 = e + d := ⟨(k - 24 - e).toNat, by omega⟩
  obtain ⟨a1, -⟩ := cell_coarse (d := d) c1 (by linarith : w - b < (N + 1) * 2 ^ e)
  obtain ⟨-, a2⟩ := cell_coarse (d := d) (by linarith : (N : ℝ) * 2 ^ e < w + b) c2
  rw [← hd] at a1 a2
  set Q := N / 2 ^ d
  have hK := two_zpow_pos' (k - 24)
  have ek : (2 : ℝ) ^ k = 2 ^ 24 * 2 ^ (k - 24) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have ek1 : (2 : ℝ) ^ (k + 1) = 2 ^ 25 * 2 ^ (k - 24) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  push_cast at a2
  have q1 : (Q : ℝ) < 2 ^ 25 := by
    have : (Q : ℝ) * 2 ^ (k - 24) < 2 ^ 25 * 2 ^ (k - 24) := by
      rw [← ek1]; linarith only [a1, hk2, hb0]
    exact lt_of_mul_lt_mul_right this hK.le
  have q2 : (2 : ℝ) ^ 24 < Q + 1 := by
    have : (2 : ℝ) ^ 24 * 2 ^ (k - 24) < ((Q : ℝ) + 1) * 2 ^ (k - 24) := by
      rw [← ek]; linarith only [a2, hk1, hb0]
    exact lt_of_mul_lt_mul_right this hK.le
  have z1 : Q < 2 ^ 25 := by exact_mod_cast q1
  have z2 : 2 ^ 24 ≤ Q := by
    have : (2 : ℤ) ^ 24 < Q + 1 := by exact_mod_cast q2
    omega
  obtain ⟨g1, g2⟩ := g25_cellIdx (K := k - 24) (N := Q.toNat) (by omega) (by omega)
    (Or.inr (by omega))
  have hQ : ((Q.toNat : ℕ) : ℝ) = (Q : ℝ) := by
    have : ((Q.toNat : ℕ) : ℤ) = Q := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  refine ⟨cellIdx (k - 24) Q.toNat, ?_, ?_⟩
  · rw [g1, hQ]; exact a1
  · rw [g2, hQ]; exact a2

/-- **A lane of a band lies inside one cell**: `2^P·(F + 16)` in `[lo, hi]`, the band's `BandOK`. -/
theorem band_cell {P K0 M H q q' lo hi : ℕ} (hK0 : K0 = 16 * 2 ^ P) (hP : P ≤ 140)
    (hq' : q' ≤ P + 4) (hok : BandOK M K0 H q q' lo hi) {F h : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (F + 16)) (hhi : 2 ^ P * (F + 16) ≤ hi) (hH : 2 ^ P * h ≤ H)
    (h0 : 0 ≤ h) : CellOK M F h := by
  have hb0 : 0 ≤ (M : ℝ) / 2 ^ 54 * |F| + h := by positivity
  obtain ⟨e, N, he, hw, c1, c2⟩ :=
    band_sep hK0 hP hq' hok hlo hhi hb0 (band_mg hK0 hq' hok hlo hhi hH le_rfl)
  have : (2 : ℝ) ^ (e + 24) ≤ 2 ^ (e + 25) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact cell_g25 he (this.trans hw) hb0 c1 c2

/-- **A region, by cells**: every lane `J = b·2^L + j` of the blocks `b0 ≤ b < b0 + |qss|`, not
listed in `exc`, at `μ + J·d`. -/
theorem checkSin_cell {C : SinCfg} (hP : C.P ≤ 140) {cs ds : List SQ} {x0 : SQ}
    {exc : List (ℕ × ℕ)} {b0 : ℕ} {qss : List (List ℕ)} {μ d : ℝ} (hcs : SEncList C.P cs d)
    (hds : SEncList C.P ds (2 ^ cs.length * d)) (hx0 : SEnc C.P x0 μ)
    (hb : b0 + qss.length ≤ 2 ^ ds.length) (h : checkSin C cs ds x0 exc b0 qss = true)
    {b j : ℕ} (hb0 : b0 ≤ b) (hb1 : b < b0 + qss.length) (hj : j < 2 ^ cs.length)
    (hx : (b, j) ∉ exc) {h' : ℝ} (hH : 2 ^ C.P * h' ≤ C.H) (h0 : 0 ≤ h') :
    CellOK C.M (C.fn (μ + (b * 2 ^ cs.length + j : ℕ) * d)) h' := by
  obtain ⟨q, q', lo, hi, hq', hok, hlo, hhi⟩ :=
    checkSin_band hP hcs hds hx0 hb h hb0 hb1 hj hx
  have hK0 : C.K0 = 16 * 2 ^ C.P := by unfold SinCfg.K0; rw [pow2_eq]
  exact band_cell hK0 hP hq' hok hlo hhi hH h0

/-- A lane of positive `F`, checked alone against the grid. -/
private theorem sepCellOne_ok {P M H q lo hi : ℕ} (h : sepCellOne P M H q lo hi = true) {F h' : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * F) (hhi : 2 ^ P * F ≤ hi) (hH : 2 ^ P * h' ≤ H) (h0 : 0 ≤ h') :
    CellOK M F h' := by
  unfold sepCellOne at h
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq, h24⟩, hPq⟩, hsep⟩ := h
  rw [pow2_eq] at hq
  have hP0 : (0 : ℝ) < 2 ^ P := by positivity
  have hqlo : ((2 ^ q : ℕ) : ℝ) ≤ lo := by exact_mod_cast hq
  have hF : 0 < F := by
    have : (0 : ℝ) < 2 ^ P * F := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hqlo) hlo
    exact pos_of_mul_pos_right this hP0.le
  have hFa : |F| = F := abs_of_pos hF
  have hmg := hiMg_ge (M := M) (F := F) (by rw [hFa]; exact hhi) hH
  obtain ⟨hQ, c1, c2⟩ := sepCell_cell hsep hlo hhi hmg
  rw [hFa] at c1 c2
  unfold CellOK
  rw [hFa] at hmg ⊢
  set e : ℤ := ((q - 24 : ℕ) : ℤ) - P
  have hw : (2 : ℝ) ^ (e + 24) ≤ F := by
    have e1 : (2 : ℝ) ^ (e + 24) = 2 ^ q / 2 ^ P := by
      rw [show e + 24 = (q : ℤ) - P by omega, zpow_sub₀ (by norm_num)]; norm_cast
    rw [e1, div_le_iff₀ hP0]; push_cast at hqlo; linarith only [hqlo, hlo]
  generalize hQd : (hi + hiMg M H hi + 2 ^ (q - 24)) / 2 ^ (q - 24) = Q at hQ c1 c2
  have hQ' : (((Q - 1 : ℕ) : ℤ) : ℝ) = ((Q - 1 : ℕ) : ℝ) := by norm_cast
  refine cell_g25 (e := e) (N := ((Q - 1 : ℕ) : ℤ)) (by omega) hw (by positivity)
    (by rw [hQ']; exact c1) ?_
  rw [hQ']
  have : ((Q - 1 : ℕ) : ℝ) + 1 = (Q : ℝ) := by rw [Nat.cast_sub hQ]; push_cast; ring
  rw [this]; exact c2

/-- **A lane checked alone** (`laneCell`). -/
theorem laneCell_sound {C : SinCfg} {cs ds : List SQ} {x0 : SQ} {μ d : ℝ}
    (hcs : SEncList C.P cs d) (hds : SEncList C.P ds (2 ^ cs.length * d)) (hx0 : SEnc C.P x0 μ)
    {j q : ℕ} (hj : j / 2 ^ cs.length < 2 ^ ds.length) (h : laneCell C cs ds x0 j q = true) {h' : ℝ}
    (hH : 2 ^ C.P * h' ≤ C.H) (h0 : 0 ≤ h') : CellOK C.M (C.fn (μ + j * d)) h' := by
  obtain ⟨v1, v2⟩ := C.val_enc (laneAt_enc hcs hds hx0 hj)
  unfold laneCell at h
  dsimp only at h
  generalize C.val (laneAt C.P cs ds x0 j) = v at h v1 v2
  split at h
  · rename_i hpos
    have hp2 : (0 : ℝ) < v.2 := by
      have : (0 : ℝ) < v.1 := by exact_mod_cast hpos
      linarith
    refine sepCellOne_ok h ?_ ?_ hH h0
    · rw [toNat_real hpos.le]; exact v1
    · rw [toNat_real (by exact_mod_cast hp2.le)]; exact v2
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hneg, h⟩ := h
    have hn2 : v.2 < 0 := by omega
    have hn1 : v.1 < 0 := by
      have : (v.2 : ℝ) < 0 := by exact_mod_cast hn2
      have : (v.1 : ℝ) < 0 := by linarith
      exact_mod_cast this
    refine CellOK.neg (sepCellOne_ok h ?_ ?_ hH h0)
    · rw [toNat_real (by omega)]; push_cast; linarith
    · rw [toNat_real (by omega)]; push_cast; linarith

theorem g25Q_eq {P n : ℕ} (hP : 151 ≤ P) : (g25Q P n : ℝ) = 2 ^ P * g25 n := by
  unfold g25Q g25
  generalize n / 2 ^ 24 = a
  generalize n % 2 ^ 24 = r
  have e : ∀ c : ℕ, ∀ z : ℤ, (c : ℤ) = P + z → ((2 ^ c : ℕ) : ℝ) = 2 ^ P * 2 ^ z := by
    intro c z hc
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hc, zpow_add₀ (by norm_num), zpow_natCast]
  split_ifs with hn
  · rw [Nat.cast_mul, e (P - 150) (-150) (by omega)]; ring
  · rw [Nat.cast_mul, e (P + a - 151) ((a : ℤ) - 151) (by omega)]; ring

/-- **A listed input** (`nearSin`): lane `J` lies strictly inside the cell `n`. -/
theorem nearSin_sound {C : SinCfg} {cs ds : List SQ} {x0 : SQ} {μ d : ℝ}
    (hcs : SEncList C.P cs d) (hds : SEncList C.P ds (2 ^ cs.length * d)) (hx0 : SEnc C.P x0 μ)
    {J n : ℕ} (hj : J / 2 ^ cs.length < 2 ^ ds.length) (h : nearSin C cs ds x0 J n = true) :
    g25 n < |C.fn (μ + J * d)| ∧ |C.fn (μ + J * d)| < g25 (n + 1) := by
  obtain ⟨v1, v2⟩ := C.val_enc (laneAt_enc hcs hds hx0 hj)
  unfold nearSin at h
  dsimp only at h
  generalize C.val (laneAt C.P cs ds x0 J) = v at h v1 v2
  generalize C.fn (μ + J * d) = F at v1 v2 ⊢
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hP, h⟩ := h
  have hP0 : (0 : ℝ) < 2 ^ C.P := by positivity
  have g0 : (0 : ℝ) ≤ g25Q C.P n := Nat.cast_nonneg _
  rw [g25Q_eq hP] at g0
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b⟩ := h
    have a' : ((g25Q C.P n : ℤ) : ℝ) < v.1 := by exact_mod_cast a
    have b' : (v.2 : ℝ) < ((g25Q C.P (n + 1) : ℤ) : ℝ) := by exact_mod_cast b
    push_cast at a' b'
    rw [g25Q_eq hP] at a' b'
    have c1 : 2 ^ C.P * g25 n < 2 ^ C.P * F := by linarith only [a', v1]
    have c2 : 2 ^ C.P * F < 2 ^ C.P * g25 (n + 1) := by linarith only [b', v2]
    have l1 := lt_of_mul_lt_mul_left c1 hP0.le
    have l2 := lt_of_mul_lt_mul_left c2 hP0.le
    have hF : 0 ≤ F := by
      have : 0 ≤ g25 n := nonneg_of_mul_nonneg_right (by linarith only [g0]) hP0
      linarith only [this, l1]
    rw [abs_of_nonneg hF]; exact ⟨l1, l2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b⟩ := h
    have a' : ((g25Q C.P n : ℤ) : ℝ) < ((-v.2 : ℤ) : ℝ) := by exact_mod_cast a
    have b' : ((-v.1 : ℤ) : ℝ) < ((g25Q C.P (n + 1) : ℤ) : ℝ) := by exact_mod_cast b
    push_cast at a' b'
    rw [g25Q_eq hP] at a' b'
    have c1 : 2 ^ C.P * g25 n < 2 ^ C.P * -F := by linarith only [a', v2]
    have c2 : 2 ^ C.P * -F < 2 ^ C.P * g25 (n + 1) := by linarith only [b', v1]
    have l1 := lt_of_mul_lt_mul_left c1 hP0.le
    have l2 := lt_of_mul_lt_mul_left c2 hP0.le
    have hF : F ≤ 0 := by
      have : 0 ≤ g25 n := nonneg_of_mul_nonneg_right (by linarith only [g0]) hP0
      linarith only [this, l1]
    rw [abs_of_nonpos hF]; exact ⟨l1, l2⟩

/-! ## A binade -/

/-- **A region, with its listed lanes**: every lane `J` that is not listed in `near`. -/
private theorem region_cell {C : SinCfg} (hP : C.P ≤ 140) {cs ds : List SQ} {x0 : SQ} {μ d : ℝ}
    (hcs : SEncList C.P cs d) (hds : SEncList C.P ds (2 ^ cs.length * d)) (hx0 : SEnc C.P x0 μ)
    {near : ℕ → Bool} {xs : List (ℕ × ℕ × ℕ)} {QS : List (List (List ℕ))} {G nc : ℕ}
    (hG : nc * G = 2 ^ ds.length)
    (hQ : ∀ i < nc, checkSin C cs ds x0 (excKeys xs) (G * i) (QS.getD i []) = true)
    (hl : ∀ i < nc, (QS.getD i []).length = G) (hx : excCellOK C cs ds x0 near xs = true)
    {J : ℕ} (hJ : J < 2 ^ cs.length * 2 ^ ds.length) (hJh : near J = false) {h' : ℝ}
    (hH : 2 ^ C.P * h' ≤ C.H) (h0 : 0 ≤ h') : CellOK C.M (C.fn (μ + J * d)) h' := by
  set L := cs.length
  have hL0 := Nat.two_pow_pos L
  have hb : J / 2 ^ L < 2 ^ ds.length := Nat.div_lt_of_lt_mul hJ
  have eJ : J / 2 ^ L * 2 ^ L + J % 2 ^ L = J := Nat.div_add_mod' J (2 ^ L)
  by_cases hm : (J / 2 ^ L, J % 2 ^ L) ∈ excKeys xs
  · obtain ⟨x, hxm, hxk⟩ := List.mem_map.1 hm
    have hxx := List.all_eq_true.1 hx x hxm
    simp only [Prod.mk.injEq] at hxk
    rw [hxk.1, hxk.2, eJ] at hxx
    dsimp only at hxx
    split at hxx
    · rw [hxx] at hJh; exact absurd hJh (by decide)
    · exact laneCell_sound hcs hds hx0 hb hxx hH h0
  · have hGp : 0 < G := by
      rcases Nat.eq_zero_or_pos G with h | h
      · rw [h, Nat.mul_zero] at hG; exact absurd hG (Nat.two_pow_pos _).ne
      · exact h
    set b := J / 2 ^ L
    have hi : b / G < nc := by
      rw [Nat.div_lt_iff_lt_mul hGp, hG]; exact hb
    have hc := hQ _ hi
    have hlen := hl _ hi
    have r := checkSin_cell hP hcs hds hx0 (b0 := G * (b / G)) (qss := QS.getD (b / G) [])
      (by rw [hlen, ← hG]; nlinarith [Nat.mul_le_mul_right G (Nat.succ_le_of_lt hi)])
      hc (b := b) (j := J % 2 ^ L) (Nat.mul_div_le b G)
      (by rw [hlen]; have := Nat.lt_mul_div_succ b hGp; linarith)
      (Nat.mod_lt _ hL0) hm hH h0
    rwa [eJ] at r

/-- **A binade**: every lane `J` that is not listed lies, with its margin `2^-48·|F|`, inside one
cell. -/
def RegionCell (cos : Bool) (near : List (ℕ × ℕ)) (E : ℕ) : Prop :=
  ∀ J < 2 ^ 23, hardAt near E J = false → CellOK 64 (fnB cos (xOf E J)) 0

/-- **A binade, from its certificate.** -/
theorem regionCell_of {cos : Bool} {near : List (ℕ × ℕ)} {E : ℕ} (hE1 : 115 ≤ E) (hE2 : E ≤ 254)
    {ch : List SQ} (hch : chainOK pow2Q (startS pow2Q) ch = true) (hlen : 162 ≤ ch.length)
    {xs : List (ℕ × ℕ × ℕ)} {QS : List (List (List ℕ))}
    (hQ : ∀ i < 32, checkSin (cellCfg cos E) (csAt 96 ch E) (dsAt 96 ch E) (x0At 96 ch E)
      (excKeys xs) (4 * i) (QS.getD i []) = true)
    (hl : ∀ i < 32, (QS.getD i []).length = 4)
    (hx : excCellOK (cellCfg cos E) (csAt 96 ch E) (dsAt 96 ch E) (x0At 96 ch E) (hardAt near E)
      xs = true) :
    RegionCell cos near E := by
  intro J hJ hJh
  have hP : (96 : ℕ) ≤ pow2Q := by decide
  have hcs : SEncList 96 (csAt 96 ch E) (2 ^ ((E : ℤ) - 150)) :=
    powList_enc hP hch 16 _ (by omega) (by omega)
  have hds0 : SEncList 96 (dsAt 96 ch E) (2 ^ ((E : ℤ) - 134)) :=
    powList_enc hP hch 7 _ (by omega) (by omega)
  have hcl : (csAt 96 ch E).length = 16 := powList_length _ _ _ _
  have hdl : (dsAt 96 ch E).length = 7 := powList_length _ _ _ _
  have hds : SEncList 96 (dsAt 96 ch E) (2 ^ (csAt 96 ch E).length * 2 ^ ((E : ℤ) - 150)) := by
    rw [hcl, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    convert hds0 using 2; push_cast; ring
  have hx0 : SEnc 96 (x0At 96 ch E) (2 ^ ((E : ℤ) - 127)) := pow2C_enc hP hch (by omega) (by omega)
  have r := region_cell (C := cellCfg cos E) (by simp [cellCfg]) hcs hds hx0 (G := 4) (nc := 32)
    (by rw [hdl]; norm_num) hQ hl hx (by rw [hcl, hdl]; omega) hJh (h' := 0)
    (by simp [cellCfg]) le_rfl
  rw [← xOf_eq] at r
  have e : (cellCfg cos E).fn (xOf E J) = fnB cos (xOf E J) := by
    unfold SinCfg.fn fnB cellCfg; rfl
  rwa [e] at r

/-- **A listed input**, from its lane at `2^400`. -/
theorem near_of {cos : Bool} {ch : List SQ} (hch : chainOK pow2Q (startS pow2Q) ch = true)
    (hlen : 162 ≤ ch.length) {E J w n : ℕ} (hw : w = E * 2 ^ 23 + J) (hJ : J < 2 ^ 23)
    (hE1 : 115 ≤ E) (hE2 : E ≤ 254)
    (h : nearSin (hardCfg cos) (csAt 400 ch E) (dsAt 400 ch E) (x0At 400 ch E) J n = true) :
    g25 n < |fnB cos (val (ExecFloat.Binary.ofNatBits w : Binary32))| ∧
      |fnB cos (val (ExecFloat.Binary.ofNatBits w : Binary32))| < g25 (n + 1) := by
  have hP : (400 : ℕ) ≤ pow2Q := le_rfl
  have hcs : SEncList 400 (csAt 400 ch E) (2 ^ ((E : ℤ) - 150)) :=
    powList_enc hP hch 16 _ (by omega) (by omega)
  have hds0 : SEncList 400 (dsAt 400 ch E) (2 ^ ((E : ℤ) - 134)) :=
    powList_enc hP hch 7 _ (by omega) (by omega)
  have hcl : (csAt 400 ch E).length = 16 := powList_length _ _ _ _
  have hdl : (dsAt 400 ch E).length = 7 := powList_length _ _ _ _
  have hds : SEncList 400 (dsAt 400 ch E) (2 ^ (csAt 400 ch E).length * 2 ^ ((E : ℤ) - 150)) := by
    rw [hcl, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    convert hds0 using 2; push_cast; ring
  have hx0 : SEnc 400 (x0At 400 ch E) (2 ^ ((E : ℤ) - 127)) :=
    pow2C_enc hP hch (by omega) (by omega)
  have r := nearSin_sound (C := hardCfg cos) hcs hds hx0 (by rw [hcl, hdl]; omega) h
  rw [← xOf_eq] at r
  rw [hw, val_lane hJ (by omega) hE2]
  exact r

set_option maxRecDepth 4000 in
/-- **The statement of the CellPoly axioms**, from every binade and every listed input. -/
theorem cell_of_regions {cos : Bool} {f : ℝ → ℝ} (hf : ∀ t, f t = fnB cos t)
    {near : List (ℕ × ℕ)} (hR : ∀ E, 115 ≤ E → E ≤ 254 → RegionCell cos near E)
    (hN : ∀ p ∈ near, g25 p.2 < |f (val (ExecFloat.Binary.ofNatBits p.1 : Binary32))| ∧
      |f (val (ExecFloat.Binary.ofNatBits p.1 : Binary32))| < g25 (p.2 + 1)) :
    ∀ x : Binary32, Fin32 x → 1 / 2 ^ 12 ≤ val x →
      match near.lookup (ExecFloat.Binary.toNatBits x) with
      | some n => g25 n < |f (val x)| ∧ |f (val x)| < g25 (n + 1)
      | none => ∃ n : ℕ, g25 n < |f (val x)| - 1 / 2 ^ 48 * |f (val x)| ∧
          |f (val x)| + 1 / 2 ^ 48 * |f (val x)| < g25 (n + 1) := by
  intro x hx h1
  split
  · rename_i n hn
    have := hN _ (lookup_mem hn)
    rwa [ExecFloat.Binary.ofNatBits_toNatBits] at this
  · rename_i hn
    have h0 : 0 < val x := lt_of_lt_of_le (by norm_num) h1
    obtain ⟨-, hw⟩ := word_pos hx h0
    have hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by
      intro hE
      have := abs_val_lt_of_word32 (x := x) (by omega)
      rw [abs_of_pos h0] at this
      have a : (2 : ℝ) ^ (-126 : ℤ) < 2 ^ (-12 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      have b : (2 : ℝ) ^ (-12 : ℤ) = 1 / 2 ^ 12 := by norm_num
      rw [b] at a
      exact absurd h1 (not_le.2 (this.trans a))
    have hv := val_of_word x hx hE0
    have hnh := lookup_none_hard hn
    generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv hnh
    have hs : ¬ w / 2 ^ 31 = 1 := by omega
    simp only [hs, ↓reduceIte, one_mul] at hv
    set E := w / 2 ^ 23 % 256
    set J := w % 2 ^ 23
    have hJ : J < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    have hxv : val x = xOf E J := hv
    have hE1 : 115 ≤ E := by
      by_contra hc
      have a := xOf_lt E J hJ
      have b : (2 : ℝ) ^ ((E : ℤ) - 126) ≤ 2 ^ (-12 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have c : (2 : ℝ) ^ (-12 : ℤ) = 1 / 2 ^ 12 := by norm_num
      rw [c] at b
      rw [hxv] at h1
      exact absurd h1 (not_le.2 (a.trans_le b))
    have hE2 : E ≤ 254 := by omega
    have hwE : w = E * 2 ^ 23 + J := by omega
    have r := hR E hE1 hE2 J hJ (hardAt_false fun p hp => by rw [← hwE]; exact hnh p hp)
    obtain ⟨n, c1, c2⟩ := r
    refine ⟨n, ?_, ?_⟩
    · rw [hxv, hf]; convert c1 using 2; norm_num
    · rw [hxv, hf]; convert c2 using 2; norm_num

end Mathri.F32
