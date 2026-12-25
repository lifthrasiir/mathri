/-
The binary64 core of the binary32 `cot`, `csc` and `sec` lies in the cell of the function on the
25-bit grid (`coreF_cell`), from the cells of the family's axiom (`Mathri.Special.Cot.Kind.Cells`) and the
checks of its exceptions (`ExcOK`); `cot` and `csc` overflow for `0 < |x| ≤ 2^-128`, where the core is
`±2^200`. So one rounding of the core is correct (`crF_isRound`) and its ends enclose the function
strictly (`inF_enclX`).
-/
module

public import Mathri.Special.Cot.F32.CR.Fn
public import Mathri.Special.Cot.Spec
public import Mathri.Tgamma.F32.Cell
public import Mathri.F32.CellSign
import Mathri.Special.Cot.F32.CR.Small
import Mathri.F32.EndsSel
import Mathri.F32.CellInSigned
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F32.Grid
import Mathri.F32.InMin
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.CellPoly FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Tgamma (CellOK)
open Mathri.F32 (tail2FM EnclX)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- Every exception `(w, z)` is a listed input with `z` in its cell, and every listed input has one. -/
def excOK (X : List (ℕ × ℕ)) (near : List (ℕ × ℤ)) : Bool :=
  (X.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some c => cpInCellS (decide (c < 0)) c.natAbs (f64w p.2)
    | none => false) &&
  near.all fun p => (X.map Prod.fst).contains p.1

private theorem lookup_mem' {l : List (ℕ × ℤ)} {a : ℕ} {b : ℤ} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨p1, p2⟩ := p
    rw [List.lookup_cons] at h
    by_cases e : a = p1
    · subst e; simp at h; subst h; exact List.mem_cons_self
    · rw [show (a == p1) = false by simpa using e] at h
      exact List.mem_cons_of_mem _ (ih h)

/-! ## The sign -/

private theorem lt0 {x : Binary32} (hx : F32.Fin32 x) :
    x < (ExecFloat.Binary.ofNatBits 0 : Binary32) ↔ F32.val x < 0 := by
  obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [F32.lt_iff hx h0f, h0v]; push_cast; rfl

/-- A cell of an odd function at `|x|`, negated for `x < 0`. -/
private theorem cell_neg {n : ℕ} {a : Binary64} {v : ℝ} (h : CellOK n a v) : CellOK n (-a) (-v) where
  fin := neg_fin h.fin
  ne := by rw [val_neg h.fin]; exact neg_ne_zero.2 h.ne
  sgn := by
    have h0 := h.ne
    have hv : v ≠ 0 := by
      intro e; have := h.v1; rw [e, abs_zero] at this
      have : 0 ≤ F32.g25 n := by unfold F32.g25; split_ifs <;> positivity
      linarith
    rw [val_neg h.fin, neg_lt_zero, neg_lt_zero]
    constructor
    · intro h1; rcases hv.lt_or_gt with h2 | h2
      · exact absurd (h.sgn.2 h2) (not_lt.2 h1.le)
      · exact h2
    · intro h1; rcases h0.lt_or_gt with h2 | h2
      · exact absurd (h.sgn.1 h2) (not_lt.2 h1.le)
      · exact h2
  max := by rw [val_neg h.fin, abs_neg]; exact h.max
  a1 := by rw [val_neg h.fin, abs_neg]; exact h.a1
  a2 := by rw [val_neg h.fin, abs_neg]; exact h.a2
  v1 := by rw [abs_neg]; exact h.v1
  v2 := by rw [abs_neg]; exact h.v2

/-- `CellOK` depends on the binary64 through its value only. -/
private theorem cell_val {n : ℕ} {a b : Binary64} {v : ℝ} (h : CellOK n a v) (fb : Fin64 b)
    (hv : val b = val a) : CellOK n b v :=
  ⟨fb, hv ▸ h.ne, hv ▸ h.sgn, hv ▸ h.max, hv ▸ h.a1, hv ▸ h.a2, h.v1, h.v2⟩

/-- A value within `b` of `f`, when the cell `n` holds `|f| ± b`. -/
private theorem cell_of_margin {n : ℕ} {a : Binary64} {f b : ℝ} (fa : Fin64 a)
    (hb : |val a - f| ≤ b) (h1 : F32.g25 n < |f| - b) (h2 : |f| + b < F32.g25 (n + 1))
    (hf : |f| ≤ 2 ^ 100) : CellOK n a f := by
  have hg : 0 ≤ F32.g25 n := by unfold F32.g25; split_ifs <;> positivity
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hb
  have h3 := abs_sub_abs_le_abs_sub (val a) f
  have h4 := abs_sub_abs_le_abs_sub f (val a)
  rw [abs_sub_comm] at h4
  obtain ⟨h5, h6⟩ := abs_le.1 hb
  have hm : (2 : ℝ) ^ 101 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fa, ?_, ?_, ?_, by linarith only [h4, hb, h1], by linarith only [h3, hb, h2],
    by linarith only [h1, hb0], by linarith only [h2, hb0]⟩
  · intro e
    have h0 : |val a| = 0 := by rw [e, abs_zero]
    linarith only [h0, h4, hb, h1, hg]
  · rcases le_or_gt 0 f with h | h
    · rw [abs_of_nonneg h] at h1
      constructor
      · intro h7; linarith only [h5, h7, h1, hg]
      · intro h7; exact absurd h7 (not_lt.2 h)
    · rw [abs_of_neg h] at h1
      constructor
      · intro _; exact h
      · intro _; linarith only [h6, h1, hg]
  · have : (2 : ℝ) ^ 101 = 2 ^ 100 + 2 ^ 100 := by norm_num
    linarith only [h3, hb, h1, hg, hf, hm, this]

/-! ## Below `2^-12` -/

private theorem consts : (Fin64 (f64w wOne) ∧ val (f64w wOne) = 1) ∧
    (Fin64 (f64w wEps) ∧ val (f64w wEps) = 1 / 2 ^ 50) ∧
    (Fin64 (f64w wThird) ∧ |val (f64w wThird) - 1 / 3| ≤ 1 / 2 ^ 53) ∧
    (Fin64 (f64w wSixth) ∧ |val (f64w wSixth) - 1 / 6| ≤ 1 / 2 ^ 53) ∧
    (Fin64 (f64w wSec) ∧ val (f64w wSec) = 1 + 1 / 2 ^ 30) := by
  obtain ⟨a1, a2⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  obtain ⟨b1, b2⟩ := of_decodes (w := wEps) (q := 1 / 2 ^ 50) (by decide +kernel)
  obtain ⟨c1, c2⟩ := of_decodes (w := wThird) (q := 6004799503160661 / 2 ^ 54) (by decide +kernel)
  obtain ⟨d1, d2⟩ := of_decodes (w := wSixth) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  obtain ⟨e1, e2⟩ := of_decodes (w := wSec) (q := 1 + 1 / 2 ^ 30) (by decide +kernel)
  refine ⟨⟨a1, ?_⟩, ⟨b1, ?_⟩, ⟨c1, ?_⟩, ⟨d1, ?_⟩, ⟨e1, ?_⟩⟩
  · unfold f64w; rw [a2]; norm_num
  · unfold f64w; rw [b2]; norm_num
  · unfold f64w; rw [c2]; push_cast; rw [abs_le]; constructor <;> norm_num
  · unfold f64w; rw [d2]; push_cast; rw [abs_le]; constructor <;> norm_num
  · unfold f64w; rw [e2]; norm_num

private theorem rerr {z y : ℝ} (h : y = Model.roundAt fmt z) :
    |y - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 200 := by
  have := weaken_η (h ▸ roundAt_err z)
  linarith only [this, show (1 : ℝ) / 9007199254740992 = 1 / 2 ^ 53 by norm_num]

set_option maxHeartbeats 1000000 in
/-- The operations of the path below `2^-12`: `r = 1/x`, `a = x·w`, `b = r·2^-50`, `t = a + b` and
`r ∓ t`, each finite and within one rounding. -/
private theorem tiny_ops {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 128 < |F32.val x|)
    (hhi : |F32.val x| ≤ 1 / 4096) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1) :
    ∃ r a b t : ℝ, |r - 1 / F32.val x| ≤ 1 / 2 ^ 53 * |1 / F32.val x| + 1 / 2 ^ 200 ∧
      |a - F32.val x * val w| ≤ 1 / 2 ^ 53 * |F32.val x * val w| + 1 / 2 ^ 200 ∧
      |b - r * (1 / 2 ^ 50)| ≤ 1 / 2 ^ 53 * |r * (1 / 2 ^ 50)| + 1 / 2 ^ 200 ∧
      |t - (a + b)| ≤ 1 / 2 ^ 53 * |a + b| + 1 / 2 ^ 200 ∧
      (Fin64 (f64w wOne / extF x - (extF x * w + f64w wOne / extF x * f64w wEps)) ∧
        |val (f64w wOne / extF x - (extF x * w + f64w wOne / extF x * f64w wEps)) - (r - t)| ≤
          1 / 2 ^ 53 * |r - t| + 1 / 2 ^ 200) ∧
      (Fin64 (f64w wOne / extF x + (extF x * w + f64w wOne / extF x * f64w wEps)) ∧
        |val (f64w wOne / extF x + (extF x * w + f64w wOne / extF x * f64w wEps)) - (r + t)| ≤
          1 / 2 ^ 53 * |r + t| + 1 / 2 ^ 200) := by
  obtain ⟨⟨f1, v1⟩, ⟨fe, ve⟩, -⟩ := consts
  obtain ⟨fx, vx⟩ := ext_spec hx
  have hbig : ∀ {z : ℝ}, |z| ≤ 2 ^ 140 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 140 = 2 ^ (140 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hpos : 0 < |F32.val x| := lt_trans (by positivity) hlo
  have hx0 : val (extF x) ≠ 0 := by rw [vx]; exact abs_pos.1 hpos
  have hR : |1 / F32.val x| ≤ 2 ^ 128 := by
    rw [abs_div, abs_one, div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hlo.le (by positivity : (0 : ℝ) ≤ 2 ^ 128)
    linarith only [this, show (2 : ℝ) ^ 128 * (1 / 2 ^ 128) = 1 by norm_num]
  have fr : Fin64 (f64w wOne / extF x) := div_fin f1 fx hx0 (by
    rw [v1, vx]; exact hbig (hR.trans (by norm_num)))
  have er := rerr (div_val fx fr)
  rw [v1, vx] at er
  set r := val (f64w wOne / extF x) with hr
  have br : |r| ≤ 2 ^ 129 := by
    have := abs_sub_abs_le_abs_sub r (1 / F32.val x)
    linarith only [this, er, hR, show (2 : ℝ) ^ 128 + 1 / 2 ^ 53 * 2 ^ 128 + 1 / 2 ^ 200 ≤ 2 ^ 129 by
      norm_num]
  have bxw : |F32.val x * val w| ≤ 1 := by
    have := pm hhi hw; linarith only [this]
  have fa : Fin64 (extF x * w) := mul_fin fx fw (by
    rw [vx]; exact hbig (bxw.trans (by norm_num)))
  have ea := rerr (mul_val fa)
  rw [vx] at ea
  set a := val (extF x * w) with ha
  have ba : |a| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub a (F32.val x * val w)
    linarith only [this, ea, bxw, show (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 by norm_num]
  have bre : |r * (1 / 2 ^ 50)| ≤ 2 ^ 129 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 50)]
    linarith only [br, abs_nonneg r]
  have fb : Fin64 (f64w wOne / extF x * f64w wEps) := mul_fin fr fe (by
    rw [ve]; exact hbig (bre.trans (by norm_num)))
  have eb := rerr (mul_val fb)
  rw [ve] at eb
  set b := val (f64w wOne / extF x * f64w wEps) with hb
  have bb : |b| ≤ 2 ^ 130 := by
    have := abs_sub_abs_le_abs_sub b (r * (1 / 2 ^ 50))
    linarith only [this, eb, bre, show (2 : ℝ) ^ 129 + 1 / 2 ^ 53 * 2 ^ 129 + 1 / 2 ^ 200 ≤ 2 ^ 130 by
      norm_num]
  have bab : |a + b| ≤ 2 ^ 131 := by
    have := abs_add_le a b
    linarith only [this, ba, bb, show (3 : ℝ) + 2 ^ 130 ≤ 2 ^ 131 by norm_num]
  have ft : Fin64 (extF x * w + f64w wOne / extF x * f64w wEps) :=
    add_fin fa fb (hbig (bab.trans (by norm_num)))
  have et := rerr (add_val ft)
  set t := val (extF x * w + f64w wOne / extF x * f64w wEps) with ht
  have bt : |t| ≤ 2 ^ 132 := by
    have := abs_sub_abs_le_abs_sub t (a + b)
    linarith only [this, et, bab, show (2 : ℝ) ^ 131 + 1 / 2 ^ 53 * 2 ^ 131 + 1 / 2 ^ 200 ≤ 2 ^ 132 by
      norm_num]
  have b1 : |r - t| ≤ 2 ^ 133 := by
    have := abs_sub r t
    linarith only [this, br, bt, show (2 : ℝ) ^ 129 + 2 ^ 132 ≤ 2 ^ 133 by norm_num]
  have b2 : |r + t| ≤ 2 ^ 133 := by
    have := abs_add_le r t
    linarith only [this, br, bt, show (2 : ℝ) ^ 129 + 2 ^ 132 ≤ 2 ^ 133 by norm_num]
  have fs := sub_fin fr ft (hbig (b1.trans (by norm_num)))
  have fp := add_fin fr ft (hbig (b2.trans (by norm_num)))
  exact ⟨r, a, b, t, er, ea, eb, et, ⟨fs, rerr (sub_val fs)⟩, ⟨fp, rerr (add_val fp)⟩⟩

/-- A binary32 of magnitude above `2^-128` has at least `2^-128 + 2^-149`. -/
private theorem word_gap {x : Binary32}
    (h : 0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) (hx : F32.Fin32 x) :
    1 / 2 ^ 128 + 1 / 2 ^ 149 ≤ |F32.val x| := by
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
  · rw [F32.abs_val_sub hs]
    have : (0x00200001 : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ (-149 : ℤ))
    refine le_trans (le_of_eq ?_) h2
    norm_num
  · have hc := F32.word_cmp32 hx (c := 2 ^ 23) le_rfl
    have hv : F32.wordAbs32 (2 ^ 23) = 1 / 2 ^ 126 := by unfold F32.wordAbs32; norm_num
    rw [hv] at hc
    rcases (not_lt.1 hs).eq_or_lt with e | e
    · rw [hc.2.1 e.symm]; norm_num
    · exact le_trans (by norm_num) (hc.2.2 e).le

private theorem word_low {x : Binary32}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x00200001) : |F32.val x| ≤ 1 / 2 ^ 128 := by
  rw [F32.abs_val_sub (by omega)]
  have : ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) ≤ 0x00200000 := by exact_mod_cast (by omega)
  have h2 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ (-149 : ℤ))
  refine h2.trans (le_of_eq ?_)
  norm_num

/-- `cot` and `csc` at `0 < v ≤ 2^-12`, against `1/v`. -/
private theorem F_small {k : Kind} (hk : k.odd = true) {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1 / 4096) :
    1 / v - 1 ≤ k.F v ∧ k.F v ≤ 1 / v + 1 := by
  have h3 : v ^ 3 ≤ 1 := pow_le_one₀ h0.le (by linarith only [h1])
  have h3' : 0 < v ^ 3 := by positivity
  cases k
  · have := cot_small h0 h1
    rw [Real.cot_eq_cos_div_sin] at this
    show 1 / v - 1 ≤ Real.cos v / Real.sin v ∧ Real.cos v / Real.sin v ≤ 1 / v + 1
    exact ⟨by linarith only [this.1, h1, h3], by linarith only [this.2, h0]⟩
  · have := csc_small h0 h1
    show 1 / v - 1 ≤ 1 / Real.sin v ∧ 1 / Real.sin v ≤ 1 / v + 1
    exact ⟨by linarith only [this.1, h0], by linarith only [this.2, h1, h3]⟩
  · exact absurd hk (by decide)

/-- What the core is: a binary64 in the cell of `v`, or `±2^200` where `v` overflows. -/
def Out (a : Binary64) (v : ℝ) : Prop :=
  (∃ n, CellOK n a v) ∨ (a = f64w wHuge ∧ 2 ^ 128 - 2 ^ 103 < v) ∨
    (a = f64w wNHuge ∧ v < -(2 ^ 128 - 2 ^ 103))

/-- `v` and `a` positive in one cell, for a value of the tiny path. -/
private theorem cell_pos {n : ℕ} {a : Binary64} {y f v : ℝ} (fa : Fin64 a) (ha : val a = y)
    (hy : 0 < y) (hf : 0 < f) (h1 : F32.g25 n < y) (h2 : y < F32.g25 (n + 1)) (h3 : F32.g25 n < f)
    (h4 : f < F32.g25 (n + 1)) (hv : 1 / 2 ^ 128 + 1 / 2 ^ 149 ≤ v)
    (hm : y ≤ (1 / v + 1) + 1 / 2 ^ 49 * (1 / v + 1)) : CellOK n a f := by
  refine ⟨fa, by rw [ha]; exact hy.ne', by rw [ha]; exact
    ⟨fun h => absurd h (not_lt.2 hy.le), fun h => absurd h (not_lt.2 hf.le)⟩, ?_,
    by rw [ha, abs_of_pos hy]; exact h1, by rw [ha, abs_of_pos hy]; exact h2,
    by rw [abs_of_pos hf]; exact h3, by rw [abs_of_pos hf]; exact h4⟩
  rw [ha, abs_of_pos hy, F32.maxR, F32.posMax_eq]
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have : 1 / v ≤ 1 / (1 / 2 ^ 128 + 1 / 2 ^ 149) := one_div_le_one_div_of_le (by positivity) hv
  have h5 : (1 : ℝ) / (1 / 2 ^ 128 + 1 / 2 ^ 149) ≤ 2 ^ 128 - 2 ^ 106 := by
    rw [div_le_iff₀ (by positivity)]; norm_num
  have h6 : ((2 : ℝ) ^ 128 - 2 ^ 106 + 1) + 1 / 2 ^ 49 * (2 ^ 128 - 2 ^ 106 + 1) ≤
      16777215 * 2 ^ 104 := by norm_num
  linarith only [hm, this, h5, h6]

/-- The binary64 `a` is `q` with the sign of `v`. -/
private def Same (q a : Binary64) (v : ℝ) : Prop :=
  Fin64 a ∧ val a = if v < 0 then -val q else val q

set_option maxHeartbeats 1000000 in
/-- **The path below `2^-12`** of `cot` and `csc`, from `2^-128` on. -/
private theorem tiny_cell {k : Kind} (hk : k.odd = true) {near : List (ℕ × ℤ)} (hA : k.Cells near)
    {x : Binary32} (hx : F32.Fin32 x) (hw : 0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hhi : |F32.val x| < 1 / 4096)
    (hl : near.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) = none) :
    ∃ n, CellOK n (tinyF k x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32))
      (k.F (F32.val x)) := by
  have hgap := word_gap hw hx
  have hlo : 1 / 2 ^ 128 < |F32.val x| :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hgap
  have hpos : 0 < |F32.val x| := lt_trans (by positivity) hlo
  have hax : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x00200001#32).toNat := by
    rw [F32.word_abs_toNat _ (F32.bits32_lt x)]; exact not_lt.2 hw
  obtain ⟨-, -, ⟨f3, v3⟩, ⟨f6, v6⟩, -⟩ := consts
  have b3 : |val (f64w wThird)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (f64w wThird)) (1 / 3)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at this
    linarith only [this, v3, show (1 : ℝ) / 3 + 1 / 2 ^ 53 ≤ 1 by norm_num]
  have b6 : |val (f64w wSixth)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (f64w wSixth)) (1 / 6)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at this
    linarith only [this, v6, show (1 : ℝ) / 6 + 1 / 2 ^ 53 ≤ 1 by norm_num]
  have fax := F32.abs_fin hx
  have vax := F32.val_abs hx
  have e200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 150 := by norm_num
  have hFs := F_small hk hpos hhi.le
  have hF2 : k.F (F32.val x) = if F32.val x < 0 then -k.F |F32.val x| else k.F |F32.val x| := by
    split_ifs with h
    · rw [abs_of_neg h, k.F_neg, ite_eq_left hk, neg_neg]
    · rw [abs_of_nonneg (not_lt.1 h)]
  have hpole := hA.pole
  -- the operations at `|x|`: those at `x`, negated for `x < 0`
  have key : ∀ {w : Binary64}, Fin64 w → |val w| ≤ 1 → ∃ r a b t : ℝ,
      |r - 1 / (|F32.val x|)| ≤ 1 / 2 ^ 53 * (1 / |F32.val x|) + 1 / 2 ^ 200 ∧
      |a - (|F32.val x|) * val w| ≤ 1 / 2 ^ 53 * |(|F32.val x|) * val w| + 1 / 2 ^ 200 ∧
      |b - r * (1 / 2 ^ 50)| ≤ 1 / 2 ^ 53 * |r * (1 / 2 ^ 50)| + 1 / 2 ^ 200 ∧
      |t - (a + b)| ≤ 1 / 2 ^ 53 * |a + b| + 1 / 2 ^ 200 ∧
      (∃ y : ℝ, (∃ q, Fin64 q ∧ val q = y ∧
          Same q (f64w wOne / extF x - (extF x * w + f64w wOne / extF x * f64w wEps)) (F32.val x)) ∧
        |y - (r - t)| ≤ 1 / 2 ^ 53 * |r - t| + 1 / 2 ^ 200) ∧
      (∃ y : ℝ, (∃ q, Fin64 q ∧ val q = y ∧
          Same q (f64w wOne / extF x + (extF x * w + f64w wOne / extF x * f64w wEps)) (F32.val x)) ∧
        |y - (r + t)| ≤ 1 / 2 ^ 53 * |r + t| + 1 / 2 ^ 200) := by
    intro w fw hw1
    obtain ⟨r, a, b, t, er, ea, eb, et, ⟨fs, es⟩, ⟨fp, ep⟩⟩ := tiny_ops hx hlo hhi.le fw hw1
    have hinv : |1 / F32.val x| = 1 / |F32.val x| := by rw [abs_div, abs_one]
    rw [hinv] at er
    by_cases hn : F32.val x < 0
    · refine ⟨-r, -a, -b, -t, ?_, ?_, ?_, ?_, ⟨_, ⟨_, neg_fin fs, val_neg fs, ?_⟩, ?_⟩,
        ⟨_, ⟨_, neg_fin fp, val_neg fp, ?_⟩, ?_⟩⟩
      · rw [show -r - 1 / |F32.val x| = -(r - 1 / F32.val x) by rw [abs_of_neg hn, div_neg]; ring,
          abs_neg]; exact er
      · rw [show |F32.val x| * val w = -(F32.val x * val w) by rw [abs_of_neg hn]; ring, abs_neg,
          show -a - -(F32.val x * val w) = -(a - F32.val x * val w) by ring, abs_neg]; exact ea
      · rw [show -r * (1 / 2 ^ 50) = -(r * (1 / 2 ^ 50)) by ring, abs_neg,
          show -b - -(r * (1 / 2 ^ 50)) = -(b - r * (1 / 2 ^ 50)) by ring, abs_neg]; exact eb
      · rw [show -t - (-a + -b) = -(t - (a + b)) by ring, show -a + -b = -(a + b) by ring, abs_neg,
          abs_neg]; exact et
      · exact ⟨fs, by rw [ite_eq_left hn, val_neg fs, neg_neg]⟩
      · rw [show -r - -t = -(r - t) by ring, abs_neg, ← neg_sub', abs_neg]; exact es
      · exact ⟨fp, by rw [ite_eq_left hn, val_neg fp, neg_neg]⟩
      · rw [show -r + -t = -(r + t) by ring, abs_neg, ← neg_sub', abs_neg]; exact ep
    · have ha := abs_of_nonneg (not_lt.1 hn)
      rw [ha] at er ⊢
      exact ⟨r, a, b, t, er, ea, eb, et, ⟨_, ⟨_, fs, rfl, fs, by rw [ite_eq_right hn]⟩, es⟩,
        ⟨_, ⟨_, fp, rfl, fp, by rw [ite_eq_right hn]⟩, ep⟩⟩
  have fold : ∀ {n : ℕ} {q a : Binary64}, Same q a (F32.val x) → CellOK n q (k.F |F32.val x|) →
      CellOK n a (k.F (F32.val x)) := by
    intro n q a hs h
    obtain ⟨fa, ha⟩ := hs
    rw [hF2]
    by_cases hn : F32.val x < 0
    · rw [ite_eq_left hn] at ha ⊢
      exact cell_val (cell_neg h) fa (by rw [ha, val_neg h.fin])
    · rw [ite_eq_right hn] at ha ⊢
      exact cell_val h fa ha
  cases k
  · -- cot
    obtain ⟨r, a, b, t, er, ea, eb, et, ⟨y, ⟨q, fq, vq, hq⟩, ey⟩, -⟩ := key f3 b3
    have hr := cot_small_real hpos hhi.le (by positivity) e200 v3 er ea eb et ey
    have hc := hpole _ fax (by rw [vax]; exact hlo) (by rw [vax]; exact hhi)
    rw [hl, vax] at hc
    obtain ⟨n, c1, c2⟩ := hc
    have eF : Kind.cot.F |F32.val x| = Real.cot |F32.val x| := (Real.cot_eq_cos_div_sin _).symm
    rw [eF, zero_mul, add_zero] at c2
    rw [eF] at c1 hFs
    refine ⟨n, ?_⟩
    simp only [tinyF, hax, ite_false]
    refine fold hq ?_
    rw [eF]
    exact cell_pos fq vq hr.2.1 hr.1 (by linarith only [c1, hr.2.2.2]) (by linarith only [c2, hr.2.2.1])
      (by linarith only [c1, hr.1]) c2 hgap (by linarith only [hr.2.2.1, hFs.2, hr.1])
  · -- csc
    obtain ⟨r, a, b, t, er, ea, eb, et, -, ⟨y, ⟨q, fq, vq, hq⟩, ey⟩⟩ := key f6 b6
    have hr := csc_small_real hpos hhi.le (by positivity) e200 v6 er ea eb et ey
    have hc := hpole _ fax (by rw [vax]; exact hlo) (by rw [vax]; exact hhi)
    rw [hl, vax] at hc
    obtain ⟨n, c1, c2⟩ := hc
    have eF : Kind.csc.F |F32.val x| = 1 / Real.sin |F32.val x| := rfl
    rw [eF, zero_mul, sub_zero] at c1
    rw [eF] at c2 hFs
    refine ⟨n, ?_⟩
    simp only [tinyF, hax, ite_false]
    refine fold hq ?_
    rw [eF]
    exact cell_pos fq vq (by linarith only [hr.1, hr.2.1]) hr.1 (by linarith only [c1, hr.2.1])
      (by linarith only [c2, hr.2.2]) c1 (by linarith only [c2, hr.1]) hgap
      (by linarith only [hr.2.2, hFs.2])
  · exact absurd hk (by decide)

/-- `sec` below `2^-12`: `1 + 2^-30` lies in the cell `(1, 1 + 2^-24)`. -/
private theorem sec_cell {v : ℝ} (h0 : v ≠ 0) (h1 : |v| < 1 / 4096) :
    CellOK (127 * 2 ^ 24) (f64w wSec) (Kind.sec.F v) := by
  have h := sec_small (abs_pos.2 h0) h1.le
  rw [Real.cos_abs] at h
  change 1 < Kind.sec.F v ∧ Kind.sec.F v < 1 + 1 / 2 ^ 24 at h
  have g1 : F32.g25 (127 * 2 ^ 24) = 1 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (127 * 2 ^ 24 + 1) = 1 + 1 / 2 ^ 24 := by unfold F32.g25; norm_num
  obtain ⟨-, -, -, -, ⟨fc, vc⟩⟩ := consts
  have ha : |val (f64w wSec)| = 1 + 1 / 2 ^ 30 := by rw [vc, abs_of_pos (by norm_num)]
  have hF : |Kind.sec.F v| = Kind.sec.F v := abs_of_pos (by linarith only [h.1])
  refine ⟨fc, by rw [vc]; norm_num, ?_, by rw [ha, F32.maxR, F32.posMax_eq]; norm_num,
    by rw [ha, g1]; norm_num, by rw [ha, g2]; norm_num, by rw [hF, g1]; exact h.1,
    by rw [hF, g2]; exact h.2⟩
  rw [vc]
  exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' (by linarith only [h.1])⟩

/-! ## The core -/

/-- `|F|` stays below `2^62` from `2^-12` on. -/
private theorem F_le (k : Kind) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    |k.F (F32.val x)| ≤ 2 ^ 100 := by
  obtain ⟨hS, hC, -⟩ := f32_sincos_lower61 hx (le_trans (by norm_num) hlo)
  have hN : |k.N (F32.val x)| ≤ 1 := by
    cases k
    · exact Real.abs_cos_le_one _
    · exact abs_one.le
    · exact abs_one.le
  have hD : 1 / 2 ^ 61 ≤ |k.D (F32.val x)| := by
    cases k
    · exact hS
    · exact hS
    · exact hC
  unfold Kind.F
  rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hD)]
  have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 ^ 100)
  linarith only [this, hN, show (1 : ℝ) ≤ 2 ^ 100 * (1 / 2 ^ 61) by norm_num]

set_option maxHeartbeats 1000000 in
/-- **The core** at every finite `x ≠ 0`. -/
theorem coreF_out (k : Kind) {P : CRTab} {W : CRWords} (hI : CRInst P W) {near : List (ℕ × ℤ)}
    (hA : k.Cells near) {X : List (ℕ × ℕ)} (hX : excOK X near = true) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    Out (coreF k W X x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)) (k.F (F32.val x)) := by
  have hwx := F32.bits32_lt x
  set ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 with haxd
  have hax : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.word_abs_toNat _ hwx
  have hab : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ax.toNat := by
    rw [hax]; exact F32.toNatBits_abs32 x
  have fax := F32.abs_fin hx
  have vax := F32.val_abs hx
  have hpos : 0 < |F32.val x| := abs_pos.2 h0
  simp only [excOK, Bool.and_eq_true, List.all_eq_true] at hX
  obtain ⟨hX1, hX2⟩ := hX
  -- the word against `2^-12`
  have hc12 := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have v12 : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
  rw [v12, ← hax] at hc12
  have hge : ¬ ax.toNat < 0x39800000 → 1 / 4096 ≤ |F32.val x| := fun h => by
    rcases (not_lt.1 h).eq_or_lt with e | e
    · exact (hc12.2.1 e.symm).ge
    · exact (hc12.2.2 e).le
  cases hz : cpLook X ax with
  | some z =>
    -- a listed input
    have hcore : coreF k W X x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ax =
        if F32.val x < 0 ∧ k.odd = true then -f64w z else f64w z := by
      unfold coreF; rw [hz]; dsimp only
      by_cases h : F32.val x < 0 ∧ k.odd = true
      · rw [ite_eq_left h, ite_eq_left ⟨h.2, (lt0 hx).2 h.1⟩]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨(lt0 hx).1 h'.2, h'.1⟩)]
    obtain ⟨p, hp, e1, e2⟩ := F32.cpLook_some' hz
    have hp1 := hX1 p hp
    simp only [decide_eq_true_eq] at hp1
    obtain ⟨hp32, hpc⟩ := hp1
    have ep : p.1 = ax.toNat := by rw [← e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
    rw [ep, e2] at hpc
    cases hl : near.lookup ax.toNat with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some c =>
      rw [hl] at hpc
      dsimp only at hpc
      obtain ⟨fz, sz, z1, z2, zm⟩ := cpInCellS_spec hpc
      have hfirst := List.all_eq_true.1 hA.first _ (lookup_mem' hl)
      simp only [decide_eq_true_eq] at hfirst
      have hin : Mathri.TMD.InCell c (k.F |F32.val x|) := by
        by_cases h12 : ax.toNat < 0x39800000
        · have hlt := hc12.1 h12
          have hk : k.odd = true := by
            cases k
            · rfl
            · rfl
            · exact absurd hfirst (by unfold Kind.first; dsimp only; omega)
          have hf : 0x00200001 ≤ ax.toNat := by
            cases k
            · exact hfirst
            · exact hfirst
            · exact absurd hk (by decide)
          have hlo : 1 / 2 ^ 128 < |F32.val x| := lt_of_lt_of_le
            (lt_add_of_pos_right _ (by positivity)) (word_gap (by rw [← hax]; exact hf) hx)
          have hpole := hA.pole
          cases k
          · have := hpole _ fax (by rw [vax]; exact hlo) (by rw [vax]; exact hlt)
            rwa [hab, hl, vax] at this
          · have := hpole _ fax (by rw [vax]; exact hlo) (by rw [vax]; exact hlt)
            rwa [hab, hl, vax] at this
          · exact absurd hk (by decide)
        · have := hA.reg _ fax (by rw [vax]; exact hge h12)
          rwa [hab, hl, vax] at this
      obtain ⟨i1, i2, i3⟩ := hin
      have hcell : CellOK c.natAbs (f64w z) (k.F |F32.val x|) :=
        ⟨fz, fun e => by
            rw [e, abs_zero] at z1
            have : 0 ≤ F32.g25 c.natAbs := by unfold F32.g25; split_ifs <;> positivity
            linarith only [z1, this],
          by rw [sz, i1]; simp, zm, z1, z2, i2, i3⟩
      refine Or.inl ⟨c.natAbs, ?_⟩
      rw [hcore]
      by_cases hn : F32.val x < 0
      · rw [abs_of_neg hn, k.F_neg] at hcell
        by_cases ho : k.odd = true
        · rw [ite_eq_left ⟨hn, ho⟩]
          rw [ite_eq_left ho] at hcell
          have := cell_neg hcell
          rwa [neg_neg (k.F (F32.val x))] at this
        · rw [ite_eq_right (fun h => ho h.2)]
          rwa [ite_eq_right ho] at hcell
      · rw [ite_eq_right (fun h => hn h.1)]
        rwa [abs_of_nonneg (not_lt.1 hn)] at hcell
  | none =>
    have hcore : coreF k W X x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ax =
        if ax.toNat < 0x39800000 then tinyF k x ax
        else ndMain k W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
      unfold coreF; rw [hz]; rfl
    have hl : near.lookup ax.toNat = none := by
      cases hl : near.lookup ax.toNat with
      | none => rfl
      | some c =>
        have := hX2 _ (lookup_mem' hl)
        simp only [List.contains_iff_mem, List.mem_map] at this
        obtain ⟨q, hq, e⟩ := this
        exact absurd (show BitVec.ofNat 32 q.1 = ax by
          rw [e]; exact BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ax.isLt])) (F32.cpLook_none' hz q hq)
    rw [hcore]
    by_cases h12 : ax.toNat < 0x39800000
    · rw [ite_eq_left h12]
      have hlt := hc12.1 h12
      by_cases ho : k.odd = true
      · by_cases hw : ax.toNat < 0x00200001
        · -- the overflow
          have hle := word_low (x := x) (by rw [← hax]; exact hw)
          have hF := (F_small ho hpos hlt.le).1
          have h1 : (2 : ℝ) ^ 128 ≤ 1 / |F32.val x| := by
            rw [le_div_iff₀ hpos]
            have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 ^ 128)
            linarith only [this, show (2 : ℝ) ^ 128 * (1 / 2 ^ 128) = 1 by norm_num]
          have h2 : 2 ^ 128 - 2 ^ 103 < k.F |F32.val x| := by
            linarith only [h1, hF, show (1 : ℝ) < 2 ^ 103 by norm_num]
          have ht : tinyF k x ax = if F32.val x < 0 then f64w wNHuge else f64w wHuge := by
            have hw' : ax.toNat < (0x00200001#32).toNat := hw
            have : (if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then f64w wNHuge
                else f64w wHuge) = if F32.val x < 0 then f64w wNHuge else f64w wHuge := by
              by_cases h : F32.val x < 0
              · rw [ite_eq_left h, ite_eq_left ((lt0 hx).2 h)]
              · rw [ite_eq_right h, ite_eq_right (fun h' => h ((lt0 hx).1 h'))]
            cases k
            · simp only [tinyF, hw', ite_true]; exact this
            · simp only [tinyF, hw', ite_true]; exact this
            · exact absurd ho (by decide)
          rw [ht]
          by_cases hn : F32.val x < 0
          · rw [ite_eq_left hn]
            rw [abs_of_neg hn, k.F_neg, ite_eq_left ho] at h2
            exact Or.inr (Or.inr ⟨rfl, by linarith only [h2]⟩)
          · rw [ite_eq_right hn]
            rw [abs_of_nonneg (not_lt.1 hn)] at h2
            exact Or.inr (Or.inl ⟨rfl, h2⟩)
        · exact Or.inl (tiny_cell ho hA hx (by rw [← hax]; exact not_lt.1 hw) hlt (by rw [hab]; exact hl))
      · cases k
        · exact absurd rfl ho
        · exact absurd rfl ho
        · exact Or.inl ⟨_, sec_cell h0 hlt⟩
    · rw [ite_eq_right h12]
      obtain ⟨fy, ey⟩ := ndMain_spec k hI x hx (hge h12)
      have hc := hA.reg _ fax (by rw [vax]; exact hge h12)
      rw [hab, hl, vax] at hc
      obtain ⟨n, c1, c2⟩ := hc
      rw [k.abs_F_abs] at c1 c2
      exact Or.inl ⟨n, cell_of_margin fy ey c1 c2 (F_le k hx (hge h12))⟩

/-! ## Rounding and ends -/

private theorem out_isRound {a : Binary64} {v : ℝ} (h : Out a v) :
    F32.IsRound .nearest v (rndM .nearest a) := by
  rcases h with ⟨n, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Mathri.Tgamma.isRound_of_cellOK .nearest h
  · exact huge_rn h
  · exact nhuge_rn h

private theorem out_enclX {a : Binary64} {v : ℝ} (h : Out a v) (hv : 2 ^ (-149 : ℤ) ≤ |v|) :
    EnclX (tail2FM .nearest a).1 (tail2FM .nearest a).2.1 v := by
  have hm : F32.maxR ≤ 2 ^ 128 - 2 ^ 103 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  rcases h with ⟨n, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact F32.tail2M_enclX_cell_signed .nearest h.fin h.max hv h.sgn h.a1 h.a2 h.v1 h.v2
  · exact huge_enclX (by linarith only [h, hm])
  · exact nhuge_enclX (by linarith only [h, hm])

/-- `|F x| ≥ 2^-61` at every finite `x ≠ 0`. -/
private theorem F_ge (k : Kind) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    2 ^ (-149 : ℤ) ≤ |k.F (F32.val x)| := by
  have hpos : 0 < |F32.val x| := abs_pos.2 h0
  have e149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 61 := by norm_num
  by_cases h : 1 / 2 ^ 26 ≤ |F32.val x|
  · obtain ⟨hS, hC, -⟩ := f32_sincos_lower61 hx h
    have hN : 1 / 2 ^ 61 ≤ |k.N (F32.val x)| := by
      cases k
      · exact hC
      · show (1 : ℝ) / 2 ^ 61 ≤ |(1 : ℝ)|; rw [abs_one]; norm_num
      · show (1 : ℝ) / 2 ^ 61 ≤ |(1 : ℝ)|; rw [abs_one]; norm_num
    have hD : |k.D (F32.val x)| ≤ 1 ∧ 0 < |k.D (F32.val x)| := by
      cases k
      · exact ⟨Real.abs_sin_le_one _, lt_of_lt_of_le (by positivity) hS⟩
      · exact ⟨Real.abs_sin_le_one _, lt_of_lt_of_le (by positivity) hS⟩
      · exact ⟨Real.abs_cos_le_one _, lt_of_lt_of_le (by positivity) hC⟩
    unfold Kind.F
    rw [abs_div, le_div_iff₀ hD.2]
    have := mul_le_mul_of_nonneg_left hD.1 (by positivity : (0 : ℝ) ≤ 2 ^ (-149 : ℤ))
    rw [mul_one] at this
    exact (this.trans e149).trans hN
  · have h1 : |F32.val x| ≤ 1 / 4096 := (not_le.1 h).le.trans (by norm_num)
    rw [← k.abs_F_abs]
    refine e149.trans (le_trans (by norm_num : (1 : ℝ) / 2 ^ 61 ≤ 1) (le_trans ?_ (le_abs_self _)))
    by_cases ho : k.odd = true
    · have := (F_small ho hpos h1).1
      have h2 : 4096 ≤ 1 / |F32.val x| := by rw [le_div_iff₀ hpos]; linarith only [h1]
      linarith only [this, h2]
    · cases k
      · exact absurd rfl ho
      · exact absurd rfl ho
      · exact (sec_small hpos h1).1.le

/-! ## The whole functions -/

private theorem ax_lt {x : Binary32} (hx : F32.Fin32 x) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := F32.fin_ax hx

private theorem ax_ne {x : Binary32} (h0 : F32.val x ≠ 0) :
    ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [F32.word_abs_toNat _ (F32.bits32_lt x)] at h1
  have h2 := F32.abs_val_sub (x := x) (by rw [h1]; norm_num)
  rw [h1] at h2
  exact h0 (abs_eq_zero.1 (h2.trans (by simp)))

private theorem ax_nfin {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := by
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have := F32.bits32_lt x
  rw [F32.word_abs_toNat _ this, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]; omega

/-- **Correct rounding** at every finite `x ≠ 0`. -/
theorem crF_isRound (k : Kind) {P : CRTab} {W : CRWords} (hI : CRInst P W) {near : List (ℕ × ℤ)}
    (hA : k.Cells near) {X : List (ℕ × ℕ)} (hX : excOK X near = true) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.IsRound .nearest (k.F (F32.val x)) (crF k W X x) := by
  have := out_isRound (coreF_out k hI hA hX hx h0)
  unfold crF
  dsimp only
  rw [ite_eq_left (ax_lt hx), ite_eq_right (ax_ne h0)]
  exact this

/-- **A strict enclosure** at every finite `x ≠ 0`. -/
theorem inF_enclX (k : Kind) {P : CRTab} {W : CRWords} (hI : CRInst P W) {near : List (ℕ × ℤ)}
    (hA : k.Cells near) {X : List (ℕ × ℕ)} (hX : excOK X near = true) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    EnclX (inF k W X x).1 (inF k W X x).2.1 (k.F (F32.val x)) := by
  have := out_enclX (coreF_out k hI hA hX hx h0) (F_ge k hx h0)
  unfold inF
  dsimp only
  rw [ite_eq_left (ax_lt hx), ite_eq_right (ax_ne h0)]
  exact this

theorem crF_nan (k : Kind) (W : CRWords) (X : List (ℕ × ℕ)) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (crF k W X x) = true := by
  unfold crF
  dsimp only
  rw [ite_eq_right (ax_nfin hx)]
  decide

theorem inF_nan (k : Kind) (W : CRWords) (X : List (ℕ × ℕ)) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (inF k W X x).1 = true ∧
      ExecFloat.Binary.isNaN (inF k W X x).2.1 = true := by
  unfold inF
  dsimp only
  rw [ite_eq_right (ax_nfin hx)]
  exact ⟨by decide, by decide⟩

/-- The two zeros, by evaluation. -/
theorem crF_zeros {k : Kind} (hk : k.odd = true) (W : CRWords) (X : List (ℕ × ℕ)) :
    crF k W X F32.zero32 = F32.inf32 ∧ crF k W X Mathri.Tgamma.nzero32 = F32.ninf32 := by
  unfold crF zeroW
  simp only [hk]
  constructor <;> rfl

theorem inF_zeros {k : Kind} (hk : k.odd = true) (W : CRWords) (X : List (ℕ × ℕ)) :
    inF k W X F32.zero32 = (F32.inf32, F32.inf32, ()) ∧
      inF k W X Mathri.Tgamma.nzero32 = (F32.ninf32, F32.ninf32, ()) := by
  unfold inF zeroW
  simp only [hk]
  constructor <;> rfl

/-- `cot` and `csc`, correctly rounded. -/
theorem crFn_pole {k : Kind} (hk : k.odd = true) {P : CRTab} {W : CRWords} (hI : CRInst P W)
    {near : List (ℕ × ℤ)} (hA : k.Cells near) {X : List (ℕ × ℕ)} (hX : excOK X near = true)
    {H : Mathri.IR.ExHash} (hok : cpHashOK H X = true) (name : String) :
    PoleSpec32CR k.F (crFn k W X H name).run := by
  rw [crFn_run k W hok]
  exact ⟨fun x hx h0 => crF_isRound k hI hA hX hx h0, (crF_zeros hk W X).1, (crF_zeros hk W X).2,
    fun x hx => crF_nan k W X hx⟩

/-- The interval versions of `cot` and `csc`. -/
theorem inFn_pole {k : Kind} (hk : k.odd = true) {P : CRTab} {W : CRWords} (hI : CRInst P W)
    {near : List (ℕ × ℤ)} (hA : k.Cells near) {X : List (ℕ × ℕ)} (hX : excOK X near = true)
    {H : Mathri.IR.ExHash} (hok : cpHashOK H X = true) (name : String) :
    PoleSpec32In k.F (inFn k W X H name).run := by
  rw [inFn_run k W hok]
  refine ⟨fun x hx h0 => inF_enclX k hI hA hX hx h0, ?_, ?_, fun x hx => inF_nan k W X hx⟩
  · dsimp only; rw [(inF_zeros hk W X).1]
  · dsimp only; rw [(inF_zeros hk W X).2]

end Mathri.Special.Cot
