/-
`mathri_erfcf_cr` in every mode with the cells of `Mathri.Erf.dirFn` outside round-to-nearest, from the axiom
`Mathri.TMD.erfcf_cell` and the checks of an instance (`DirErfcOK`), for `0 < |x| < 95/32`:

* for `|x| ≥ 2^-26`, an input that the axiom lists gives the result of the program of every mode (checked one
  by one in each mode), any other a value within `2^-49·erfc x` of `erfc x`, so in the cell of `erfc x`;
* for `|x| < 2^-26` the value is one rounding of `1 + x·g`, `g < 0`, which lies on the same side of `1` as
  `erfc x`; where the rounding gives `1`, the mode rounds `erfc x` to `1` too (`near_one`).

Elsewhere that program runs.
-/
module

public import Mathri.Erfc.F32.CR.Estrin.DirCheck
public import Mathri.Erfc.F32.CR.Estrin.Spec
public import Mathri.Erf.F32.CR.Estrin.DirSame
import Mathri.Erfc.F32.Range
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F64.ModeRound
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics Mathri.Erf
open Mathri.IR (Mode Fn1)

/-- The instance: 191 cells of width `1/32`, for `|x| < 95/32`. One input is left out: `erfc` of it is just
below a midpoint that the kernel gives, which rounds differently in round-to-nearest with ties away from
zero (a mode that C has not, but that the theorem covers). -/
abbrev erfcfD (T : List (BitVec 64)) : DirW := ⟨5, 95, 0x403e0000, true, some 0xb76c9f62#32, T⟩

/-- The check of the row at zero, whose constant is `1`. -/
def row1OK (ws : List ℕ) : Bool :=
  let B := Tr.est7.bndFM (-17 / 1024) (17 / 1024) (ws.map dq)
  ws.all isFinW && decide (ws.length = 8) && decide (dq (ws.getD 0 0) = 1) &&
    Tr.est7.okFM (-17 / 1024) (17 / 1024) (ws.map dq) && decide (-(6 / 5) ≤ B.lo - B.e ∧ B.hi + B.e ≤ -1)

/-- The checks of an instance. -/
structure DirErfcOK (T : List (BitVec 64)) (near : List (ℕ × ℕ)) (g : Fn1) : Prop where
  cells : ∀ i < 191, ∃ C, dirCellOK T i C = true
  one : row1OK (rowOf T 95#32) = true
  same : ∀ m, m ≠ .nearest → (near.all fun p => dirSameOK (erfcfD T) g p.1 m) = true

/-! ## Next to `1` -/

private theorem le_of_toward (m : Mode) (hm : m = .down ∨ m = .towardZero) {w : ℝ} (hw : 0 ≤ w) :
    Model.roundAt fmt w m ≤ w := by
  rcases hm with rfl | rfl
  · exact (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) w).2.1
  · exact ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) w).1 hw).2.1

private theorem ge_of_away (m : Mode) (hm : m = .up ∨ m = .away) {w : ℝ} (hw : 0 ≤ w) :
    w ≤ Model.roundAt fmt w m := by
  rcases hm with rfl | rfl
  · exact (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) w).2.1
  · exact ((round_away_point (β := binaryRadix) (fexp := Model.fexpOf fmt) w).1 hw).2.1

private theorem fmaM_val (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

private theorem g_lo : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
private theorem g_one : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
private theorem g_one' : F32.g25 (127 * 2 ^ 24) = 1 := by unfold F32.g25; norm_num
private theorem g_hi : F32.g25 (127 * 2 ^ 24 + 1) = 1 + 1 / 2 ^ 24 := by unfold F32.g25; norm_num

private theorem round32_one (m : Mode) : Model.roundAt F32.fmt 1 m = 1 :=
  Mathri.FastM.roundM32_of_onGrid m ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

/-- **Next to `1`**, outside round-to-nearest: a binary64 rounding of `w` rounds to binary32 as `v` does,
for `w` and `v` on the same side of `1`. -/
private theorem near_one {m : Mode} (hm : m ≠ .nearest) {y : Binary64} (yf : Fin64 y) {w v : ℝ}
    (hy : val y = Model.roundAt fmt w m) (hw : |w - 1| ≤ 3 / 4 / 2 ^ 25)
    (hs : w < 1 ∧ 1 - 1 / 2 ^ 25 < v ∧ v < 1 ∨ 1 < w ∧ 1 < v ∧ v < 1 + 1 / 2 ^ 24) :
    F32.IsRound m v (rndM m y) := by
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have o1 : OnGrid 1 := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  have oa : OnGrid (1 - 3 / 4 / 2 ^ 25) :=
    ⟨2 ^ 27 - 3, -27, by norm_num, by norm_num, by norm_num⟩
  have ob : OnGrid (1 + 3 / 4 / 2 ^ 25) :=
    ⟨2 ^ 27 + 3, -27, by norm_num, by norm_num, by norm_num⟩
  have w0 : 0 ≤ w := by norm_num at w1; linarith only [w1]
  have hmax : ∀ {t : ℝ}, t ≤ 2 → t ≤ F32.maxR := fun h => by
    rw [F32.maxR, F32.posMax_eq]; have : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    exact h.trans this
  rcases hs with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
  · obtain ⟨y1, y2⟩ := roundAtM_between m oa o1 (by linarith only [w1]) s1.le
    rw [← hy] at y1 y2
    have y3 : 1 - 1 / 2 ^ 25 < val y := lt_of_lt_of_le (by norm_num) y1
    have ypos : 0 < val y := lt_trans (by norm_num) y3
    refine rndM_isRound m yf ypos (hmax (by linarith only [y2])) (lt_trans (by norm_num) s2) ?_
    rcases y2.lt_or_eq with h | h
    · exact F32.roundAt_eq_of_cell m _ (by rw [g_lo]; exact y3) (by rw [g_one]; exact h)
        (by rw [g_lo]; exact s2) (by rw [g_one]; exact s3)
    · rw [h, round32_one, F32.roundAt_cell m (127 * 2 ^ 24 - 1) (by rw [g_lo]; exact s2) (by rw [g_one]; exact s3)]
      have hnot : ¬ (m = .down ∨ m = .towardZero) := fun h' => by
        have := le_of_toward m h' w0
        rw [← hy, h] at this; linarith only [this, s1]
      have e : F32.cellSel m (127 * 2 ^ 24 - 1) = 127 * 2 ^ 24 - 1 + 1 := by
        revert hnot hm; cases m <;> simp [F32.cellSel]
      rw [e, g_one]
  · obtain ⟨y1, y2⟩ := roundAtM_between m o1 ob s1.le (by linarith only [w2])
    rw [← hy] at y1 y2
    have y3 : val y < 1 + 1 / 2 ^ 24 := lt_of_le_of_lt y2 (by norm_num)
    refine rndM_isRound m yf (by linarith only [y1]) (hmax (by norm_num at y3; linarith only [y3]))
      (by linarith only [s2]) ?_
    rcases y1.lt_or_eq with h | h
    · exact F32.roundAt_eq_of_cell m (127 * 2 ^ 24) (by rw [g_one']; exact h) (by rw [g_hi]; exact y3)
        (by rw [g_one']; exact s2) (by rw [g_hi]; exact s3)
    · rw [← h, round32_one, F32.roundAt_cell m (127 * 2 ^ 24) (by rw [g_one']; exact s2) (by rw [g_hi]; exact s3)]
      have hnot : ¬ (m = .up ∨ m = .away) := fun h' => by
        have := ge_of_away m h' w0
        rw [← hy, ← h] at this; linarith only [this, s1]
      have e : F32.cellSel m (127 * 2 ^ 24) = 127 * 2 ^ 24 := by
        revert hnot hm; cases m <;> simp [F32.cellSel]
      rw [e, g_one']

/-! ## The cells -/

/-- **The reduction** to a row. -/
private theorem dir_cell (m : Mode) {T : List (BitVec 64)} {x : Binary32} (hi : dirIn (erfcfD T) x) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ |F32.val x| < 95 / 32 ∧ ∃ i < 191,
      dirKer (erfcfD T) m x = Tr.est8d.fltFM m (dirH (erfcfD T) m x) (rowOf T (BitVec.ofNat 32 i)) ∧
      Fin64 (dirH (erfcfD T) m x) ∧ val (dirH (erfcfD T) m x) = F32.val x - dirC i ∧
      |F32.val x - dirC i| ≤ 17 / 1024 := by
  obtain ⟨hw0, hw1⟩ := dirIn_spec (by norm_num) hi
  dsimp only at hw1
  have hb := F32.bits32_lt x
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  have h0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 hw0
  have hX : |F32.val x| < 95 / 32 :=
    abs_lt_word hx (by norm_num) (by unfold F32.wordAbs32; norm_num) hw1
  refine ⟨hx, h0, hX, ?_⟩
  obtain ⟨j, hd, hI, hf, hv⟩ := dir_red m (D := erfcfD T) (Or.inl rfl) (by norm_num) hx (by linarith only [hX])
  dsimp only at hd hI hv
  have hjr : |(j : ℝ)| < 96 := by
    have h1 := abs_sub_abs_le_abs_sub (j * (2 : ℝ) ^ 5 / 1024) (F32.val x)
    rw [abs_sub_comm, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 1024)] at h1
    norm_num at h1 hd; linarith only [h1, hd, hX]
  have hj : |j| < 96 := by rw [← Int.cast_abs] at hjr; exact_mod_cast hjr
  obtain ⟨j1, j2⟩ := abs_lt.1 hj
  obtain ⟨i, hi'⟩ : ∃ i : ℕ, (i : ℤ) = 95 + j := ⟨(95 + j).toNat, by omega⟩
  have hIw : dirI (erfcfD T) m x = BitVec.ofNat 32 i := by
    have := hI (by push_cast; omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; push_cast at this; omega
  have hc : (j : ℝ) * 2 ^ 5 / 1024 = (dirC i : ℝ) := by
    have : (i : ℝ) = 95 + j := by exact_mod_cast hi'
    unfold dirC; push_cast; rw [this]; ring
  rw [hc] at hd hv
  exact ⟨i, by omega, by unfold dirKer; rw [hIw]; rfl, hf, hv, hd.trans (by norm_num)⟩

/-- **The kernel** in a cell, in any mode: relative accuracy `2^-49`. -/
private theorem dirKer_spec (m : Mode) {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : DirErfcOK T near g) {x : Binary32} (hi : dirIn (erfcfD T) x) :
    Fin64 (dirKer (erfcfD T) m x) ∧
      |val (dirKer (erfcfD T) m x) - erfc (F32.val x)| ≤ 1 / 2 ^ 49 * erfc (F32.val x) := by
  obtain ⟨-, -, -, i, hi0, hk, hf, hv, hd⟩ := dir_cell m hi
  rw [hk]
  obtain ⟨C, hS⟩ := h.cells i hi0
  obtain ⟨hS1, hS2⟩ := Bool.and_eq_true_iff.1 hS
  obtain ⟨yf, a, b, -, hb, hy⟩ := cellOKM_spec m (fun h {cs} hl => Tr.est8d_real h hl) hS1 hS2 hf
    (by rw [hv]; push_cast; exact hd)
  have e : (dirC i : ℝ) + val (dirH (erfcfD T) m x) = F32.val x := by rw [hv]; ring
  have hl : (erfcLow (dirC i) a b : ℝ) ≤ erfc (F32.val x) := by
    have h1 := ((Enclosure.converges_erf (dirC i + b)).contains 90).2
    have h2 : erf (F32.val x) ≤ erf ((dirC i + b : ℚ) : ℝ) :=
      strictMono_erf.monotone (by push_cast; rw [← e]; linarith only [hb])
    unfold erfcLow erfc; push_cast; linarith only [h1, h2]
  rw [e] at hy
  refine ⟨yf, ?_⟩
  have hB : (erfcB : ℝ) = 1 / 2 ^ 49 := by unfold erfcB; push_cast; ring
  rw [hB] at hy
  have h3 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 49)
  have h4 : ((1 : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) * erf (F32.val x) = erfc (F32.val x) := by
    unfold erfc; push_cast; ring
  rw [h4] at hy
  exact hy.trans h3

/-- The cells for `|x| < 2^-26`. -/
private theorem dir_tiny {m : Mode} (hm : m ≠ .nearest) {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : DirErfcOK T near g) {x : Binary32} (hi : dirIn (erfcfD T) x) (hs : |F32.val x| < 1 / 2 ^ 26) :
    F32.IsRound m (erfc (F32.val x)) (rndM m (dirKer (erfcfD T) m x)) := by
  obtain ⟨-, h0, -, i, hi0, hk, hf, hv, hd⟩ := dir_cell m hi
  have hi95 : i = 95 := by
    have h1 := abs_sub_abs_le_abs_sub (dirC i : ℝ) (F32.val x)
    rw [abs_sub_comm] at h1
    have h2 : |(dirC i : ℝ)| < 1 / 32 := by norm_num at h1 hs hd; linarith only [h1, hs, hd]
    have h3 : |(i : ℝ) - 95| < 1 := by
      have e : (dirC i : ℝ) = ((i : ℝ) - 95) / 32 := by unfold dirC; push_cast; ring
      rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h2
      linarith only [h2]
    have h4 : |(i : ℤ) - 95| < 1 := by exact_mod_cast h3
    obtain ⟨a, b⟩ := abs_lt.1 h4; omega
  have hz : (dirC i : ℝ) = 0 := by rw [hi95]; unfold dirC; norm_num
  rw [hz, sub_zero] at hv hd
  rw [hk, hi95, show BitVec.ofNat 32 95 = 95#32 from rfl]
  have ho := h.one
  generalize rowOf T 95#32 = ws at ho ⊢
  simp only [row1OK, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨⟨hfin, hl⟩, hc⟩, hT⟩, hB1, hB2⟩ := ho
  have hw := getD_dq hfin
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  set H := dirH (erfcfD T) m x with hH
  obtain ⟨gf, g1, g2, g3⟩ := Tr.specFM m hf (a := -17 / 1024) (b := 17 / 1024)
    (by rw [hv]; push_cast; linarith only [d1]) (by rw [hv]; push_cast; linarith only [d2]) hw Tr.est7 hT
  set G := Tr.est7.fltFM m H ws with hG
  have b1 := (Rat.cast_le (K := ℝ)).2 hB1
  have b2 := (Rat.cast_le (K := ℝ)).2 hB2
  push_cast at b1 b2
  obtain ⟨g4, g5⟩ := abs_le.1 g3
  have G1 : -(6 / 5) ≤ val G := by linarith only [g1, g4, b1]
  have G2 : val G ≤ -1 := by linarith only [g2, g5, b2]
  obtain ⟨cf, cv⟩ := hw 0
  have cv1 : val (f64w (ws.getD 0 0)) = 1 := by
    rw [cv]
    have : (ws.map dq).getD 0 0 = dq (ws.getD 0 0) := by
      cases ws with
      | nil => simp at hl
      | cons a t => rfl
    rw [this, hc, Rat.cast_one]
  have hGa : |val G| ≤ 6 / 5 := abs_le.2 ⟨G1, by linarith only [G2]⟩
  have hp : |F32.val x * val G| ≤ 3 / 4 / 2 ^ 25 := by
    rw [abs_mul]
    refine (mul_le_mul hs.le hGa (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hsum : |val H * val G + val (f64w (ws.getD 0 0))| ≤ 2 ^ (1023 : ℤ) := by
    rw [hv, cv1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    have h1 : (3 : ℝ) / 4 / 2 ^ 25 + 1 ≤ 2 ^ (1 : ℤ) := by norm_num
    have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (add_le_add hp le_rfl).trans (h1.trans h2)
  obtain ⟨yf, yv⟩ := fmaM_val m hf gf cf hsum
  rw [hv, cv1] at yv
  have hy : Tr.est8d.fltFM m H ws = ExecFloat.Binary.fma H G (f64w (ws.getD 0 0)) m := rfl
  rw [hy]
  obtain ⟨n1, n2⟩ := erfc_near0 hs
  refine near_one hm yf yv (by rw [add_sub_cancel_right]; exact hp) ?_
  rcases lt_or_gt_of_ne h0 with hn | hp'
  · right
    have := mul_pos_of_neg_of_neg hn (lt_of_le_of_lt G2 (by norm_num))
    exact ⟨by linarith only [this], (n2 hn).1, (n2 hn).2⟩
  · left
    have := mul_neg_of_pos_of_neg hp' (lt_of_le_of_lt G2 (by norm_num))
    exact ⟨by linarith only [this], (n1 hp').1, (n1 hp').2⟩

/-- The cells outside round-to-nearest. -/
theorem dirErfc_isRound {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : DirErfcOK T near g) (hax : Mathri.TMD.ErfcfCell near) (hg : ∀ m, ErfcSpec32RM m (g.runM m))
    {m : Mode} (hm : m ≠ .nearest) {x : Binary32} (hi : dirIn (erfcfD T) x) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧
      F32.IsRound m (erfc (F32.val x)) (rndM m (dirKer (erfcfD T) m x)) := by
  obtain ⟨hx, h0, hX, -⟩ := dir_cell m hi
  refine ⟨hx, h0, ?_⟩
  by_cases hs : |F32.val x| < 1 / 2 ^ 26
  · exact dir_tiny hm h hi hs
  push Not at hs
  obtain ⟨yf, ye⟩ := dirKer_spec m h hi
  obtain ⟨X1, X2⟩ := abs_lt.1 hX
  have hc := hax x hx hs (by linarith only [X1]) (by linarith only [X2])
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hc
    obtain ⟨n, c1, c2⟩ := hc
    set F := erfc (F32.val x)
    have hF0 : 0 < F := erfc_pos _
    have hF2 : F < 2 := erfc_lt_two _
    obtain ⟨hy1, hy2⟩ := abs_le.1 ye
    have hsm : 0 ≤ 1 / 2 ^ 49 * F := by positivity
    have hsm' : 1 / 2 ^ 49 * F ≤ F := mul_le_of_le_one_left hF0.le (by norm_num)
    have hmaxF : F + F ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq]; have : (4 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
      linarith only [this, hF2]
    exact isRound_of_cell m yf (by linarith only [hy2, hsm', hmaxF])
      (by linarith only [hy1, c1]) (by linarith only [hy2, c2]) (by linarith only [c1, hsm])
      (by linarith only [c2, hsm])
  | some n =>
    have hs := List.all_eq_true.1 (h.same m hm) _ (mem_of_lookup hl)
    dsimp only at hs
    rw [dirSameOK_run hs hi]
    exact (hg m).1 x hx h0

/-- **`mathri_erfcf_cr` in every mode**, with these cells outside round-to-nearest. -/
theorem estDirErfc_spec {f : Bool} {T T' : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : EstErfcOK f T near g) (h' : DirErfcOK T' near g) (hax : Mathri.TMD.ErfcfCell near)
    (hg : ∀ m, ErfcSpec32RM m (g.runM m)) (cold name : String) (m : Mode) :
    ErfcSpec32RM m ((estDirFn ⟨5, 125, 221, T, f⟩ (erfcfD T') cold g name).runM m) := by
  rw [estDirFn_runM]
  split_ifs with hm
  · subst hm
    have := estErfc_spec h hax hg cold name .nearest
    rwa [estFn_runM, ite_eq_left rfl] at this
  have hrun : (dirFn (erfcfD T') cold g name).runM m = fun x =>
      if dirIn (erfcfD T') x then rndM m (dirKer (erfcfD T') m x) else g.runM m x :=
    funext fun x => dirFn_runM _ _ _ _ _ _
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg m
  have off : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ F32.val x ≠ 0) →
      (dirFn (erfcfD T') cold g name).runM m x = g.runM m x := fun x hx => by
    rw [hrun]; dsimp only
    rw [ite_eq_right]
    intro hi
    obtain ⟨a, b, -⟩ := dirErfc_isRound h' hax hg hm hi
    exact hx ⟨a, b⟩
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rw [hrun]; dsimp only
    split_ifs with hi
    · exact (dirErfc_isRound h' hax hg hm hi).2.2
    · exact g1 x hx h0
  · rw [off x fun h => F32.nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erfc
