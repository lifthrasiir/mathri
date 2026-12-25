/-
The programs of `Mathri.Special.Silu.F32.Gate` keep the promises of `Mathri.Special.Silu.Act` in every rounding mode:
`gateF_spec` (correct rounding) and `gateInF_spec` (the strict enclosure), for `F(x) = x·S(x)` with
the real facts `ActReal S B E`, from

* a core within `5·2^-51·S(x)` of `S(x)` (`CoreErr`) on `2^-26 ≤ |x|`, `-E < x < B`;
* the axiom's statement `ActCell` and the checks `GateOK` of the exceptions against its list.

For every finite `x ≠ 0` the binary64 that the program rounds, `x·S` or the one listed, has the sign
of `F(x)` and its magnitude lies in the cell of `|F(x)|` on the 25-bit grid (`gate_cell`):

* in the core's domain, by the axiom's margin `2^-48·|F(x)|`, or by the check of the exception;
* for `|x| < 2^-26` both lie in the cell next to `|x|/2`, above it for `x > 0` and below for `x < 0`;
* for `x ≥ B` both lie in the cell below `x`; for `x ≤ -E` both lie below `2^-150`.
-/
module

public import Mathri.Special.Silu.F32.Gate
public import Mathri.Special.Silu.F32.Cell
public import Mathri.Special.Silu.Act
public import Mathri.F32.CellSign
import Mathri.F32.CellNeg
import Mathri.F32.CellInSigned
import Mathri.F32.EndsSel
import Mathri.F32.InMin
import Mathri.F32.Dual
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.EndsX
import Mathri.F32.InTiny
import Mathri.F64.Mode
import Mathri.F64.ModeRound
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Silu

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 endsW tail2FM cpLook_some' cpLook_none')
open Mathri.Erfc (erfcZ w149)

set_option exponentiation.threshold 2000

/-- The real facts about `S`, with `F(x) = x·S(x)`: `S` is between `0` and `1`, near `1/2` around
`0`, near `1` from `B` on, and `|F(x)| < 2^-150` up to `-E`. -/
structure ActReal (S : ℝ → ℝ) (B E : ℝ) : Prop where
  pos : ∀ x, 0 < S x
  lt_one : ∀ x, S x < 1
  nearP : ∀ x, 0 < x → x < 1 / 2 ^ 26 → 1 / 2 < S x ∧ S x < 1 / 2 + 1 / 2 ^ 27
  nearN : ∀ x, x < 0 → -(1 / 2 ^ 26) < x → 1 / 2 - 1 / 2 ^ 27 < S x ∧ S x < 1 / 2
  big : ∀ x, B ≤ x → 1 - 1 / 2 ^ 25 < S x
  small : ∀ x, x ≤ -E → -x * S x < 1 / 2 ^ 150

/-- The words of `B` and `E`. -/
structure Bounds (B E : ℝ) (wB wE : ℕ) : Prop where
  hB : F32.wordAbs32 wB = B
  hE : F32.wordAbs32 wE = E
  loB : wLo < wB
  hiB : wB < 2 ^ 31
  loE : wLo < wE
  hiE : wE < 2 ^ 31
  leB : B ≤ 2 ^ 20
  leE : E ≤ 2 ^ 20

/-- The core's promise: within `5·2^-51·S(x)` of `S(x)`, itself at least `2^-300`. -/
def CoreErr (S : ℝ → ℝ) (B E : ℝ) (C : Mode → Bool → BitVec 32 → Binary64) : Prop :=
  ∀ (m : Mode) {x : Binary32}, F32.Fin32 x → 1 / 2 ^ 26 ≤ |F32.val x| → -E < F32.val x →
    F32.val x < B → ∀ p : Bool, (p = true ↔ 0 < F32.val x) →
    Fin64 (C m p (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) ∧
      |val (C m p (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) - S (F32.val x)| ≤
        5 / 2 ^ 51 * S (F32.val x) ∧ 1 / 2 ^ 300 ≤ S (F32.val x)

/-- The word `w` of an input is in the core's domain. -/
def inCore (wB wE w : ℕ) : Bool :=
  decide (wLo ≤ w % 2 ^ 31) && decide (w % 2 ^ 31 < if w < 2 ^ 31 then wB else wE)

/-- The checks of the exceptions `X` against the axiom's list `near`: the listed words are in the
core's domain and all in `X`, and each binary64 of `X` lies in the cell listed for its word, with
the sign of its word. -/
structure GateOK (wB wE : ℕ) (X near : List (ℕ × ℕ)) : Prop where
  dom : near.all (fun p => inCore wB wE p.1) = true
  cover : near.all (fun p => (X.map Prod.fst).contains p.1) = true
  exc : X.all (fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => cpInCellS (decide (2 ^ 31 ≤ p.1)) n (f64w p.2)
    | none => false) = true

/-! ## The product with `x` -/

/-- `x·s` with one rounding, `s` within `e·S` of `S`. -/
private theorem prod_real {a s S y e : ℝ} (hS : 1 / 2 ^ 300 ≤ S) (ha : 1 / 2 ^ 150 ≤ |a|)
    (he : e ≤ 1) (hs : |s - S| ≤ e * S)
    (hy : |y - a * s| ≤ 2 * u * |a * s| + 2 * η) :
    |y - a * S| ≤ (e + 1 / 2 ^ 50) * |a * S| := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at hy
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hP : |a * S| = |a| * S := by rw [abs_mul, abs_of_pos hS0]
  have hP0 : 0 ≤ |a| * S := mul_nonneg ha0 hS0.le
  have hη : 2 * η ≤ 1 / 2 ^ 60 * (|a| * S) := by
    have h1 : (1 : ℝ) / 2 ^ 150 * (1 / 2 ^ 300) ≤ |a| * S :=
      mul_le_mul ha hS (by positivity) ha0
    have h2 : 2 * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 150 * (1 / 2 ^ 300)) := by norm_num [η]
    linarith only [h1, h2]
  have h1 : |a * s - a * S| ≤ e * (|a| * S) := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hs ha0
    linarith only [this]
  have h2 : |a * s| ≤ |a * s - a * S| + |a| * S := by
    have := abs_add_le (a * s - a * S) (a * S)
    rw [show a * s - a * S + a * S = a * s by ring, hP] at this
    exact this
  have h3 := abs_add_le (y - a * s) (a * s - a * S)
  rw [show y - a * s + (a * s - a * S) = y - a * S by ring] at h3
  have h4 : e * (|a| * S) ≤ |a| * S := mul_le_of_le_one_left hP0 he
  rw [hP]
  linarith only [h3, hy, hη, h1, h2, h4, hP0]

/-- **`y = x·s`** in the mode `m`, for a binary64 `s` within `e·S` of a real `2^-400 ≤ S ≤ 1`. -/
private theorem prod_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    {s : Binary64} (hf : Fin64 s) {S e : ℝ} (hS : 1 / 2 ^ 300 ≤ S) (hS1 : S ≤ 1)
    (he : e ≤ 1 / 4) (hs : |val s - S| ≤ e * S) :
    Fin64 (mul64M m (extM m x) s) ∧
      |val (mul64M m (extM m x) s) - F32.val x * S| ≤ (e + 1 / 2 ^ 50) * |F32.val x * S| := by
  obtain ⟨zf, zv⟩ := extM_spec m hx
  have hxa := F32.abs_val_lt x hx
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hsa : |val s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val s) S
    rw [abs_of_pos hS0] at this
    have h2 : e * S ≤ 1 / 4 * 1 := mul_le_mul he hS1 hS0.le (by norm_num)
    linarith only [this, hs, h2, hS1]
  have hb : |val (extM m x) * val s| ≤ 2 ^ (1023 : ℤ) := by
    rw [zv, abs_mul]
    have := mul_le_mul hxa.le hsa (abs_nonneg _) (by positivity)
    refine this.trans ?_
    rw [show (2 : ℝ) ^ (128 : ℤ) * 2 = 2 ^ (129 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨yf, ye⟩ := mulM_err (m := m) zf hf hb
  rw [zv] at ye
  have hmin : (1 : ℝ) / 2 ^ 150 ≤ |F32.val x| := by
    have := F32.min_le_abs_val hx h0
    refine le_trans ?_ this
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num]; norm_num
  exact ⟨yf, prod_real hS hmin (by linarith only [he]) hs ye⟩

/-! ## The cell of the binary64 that the program rounds -/

/-- `z` and the real `F` have one sign and lie in one cell of the grid. -/
def SameCell (z : Binary64) (F : ℝ) : Prop :=
  Fin64 z ∧ val z ≠ 0 ∧ (val z < 0 ↔ F < 0) ∧ |val z| ≤ F32.maxR ∧
    ∃ n, F32.g25 n < |val z| ∧ |val z| < F32.g25 (n + 1) ∧ F32.g25 n < |F| ∧ |F| < F32.g25 (n + 1)

/-- A binary64 within `e·|F|` of `F`, `e < 1`, with a cell that holds `F` and `F ± e·|F|`. -/
theorem sameCell_of {z : Binary64} (hz : Fin64 z) {F e : ℝ} (hF : F ≠ 0) (he : e < 1)
    (h : |val z - F| ≤ e * |F|) (hmax : |F| + e * |F| ≤ F32.maxR) {n : ℕ}
    (h1 : F32.g25 n < |F| - e * |F|) (h2 : |F| + e * |F| < F32.g25 (n + 1))
    (h3 : F32.g25 n < |F|) (h4 : |F| < F32.g25 (n + 1)) : SameCell z F := by
  have hF0 : 0 < |F| := abs_pos.2 hF
  have hlt : e * |F| < |F| := by have := mul_lt_mul_of_pos_right he hF0; linarith only [this]
  have a1 := abs_sub_abs_le_abs_sub (val z) F
  have a2 := abs_sub_abs_le_abs_sub F (val z)
  rw [abs_sub_comm] at a2
  obtain ⟨b1, b2⟩ := abs_le.1 h
  have hs : val z < 0 ↔ F < 0 := by
    constructor
    · intro hn; by_contra hc; push Not at hc
      rw [abs_of_nonneg hc] at hlt b1; linarith only [hn, hlt, b1]
    · intro hn; rw [abs_of_neg hn] at hlt b2; linarith only [hlt, b2]
  refine ⟨hz, ?_, hs, by linarith only [a1, h, hmax], n, by linarith only [a2, h, h1],
    by linarith only [a1, h, h2], h3, h4⟩
  intro hz0
  rw [hz0] at a2 h
  rw [abs_zero] at a2
  linarith only [a2, h, hlt]

/-- The largest binary32 is above every finite one by a factor. -/
private theorem abs_le_max {x : Binary32} (hx : F32.Fin32 x) : |F32.val x| ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]
  obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
  have hlt := F32.abs_val_lt x hx
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 127 (by
    refine le_trans ?_ hc.le; norm_num)
  have hk' : |F32.val x| = ((|k| : ℤ) : ℝ) * 2 ^ (104 : ℤ) := by
    rw [hk, abs_mul, Int.cast_abs]; norm_num
  rw [hk'] at hc hlt
  have h2 : ((|k| : ℤ) : ℝ) < 2 ^ 24 := by
    have e2 : (2 : ℝ) ^ (128 : ℤ) = 2 ^ 24 * 2 ^ (104 : ℤ) := by norm_num
    rw [e2] at hlt
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  have h1 : (16777215 : ℝ) < ((|k| : ℤ) : ℝ) := lt_of_mul_lt_mul_right hc (by positivity)
  have h1' : (16777215 : ℤ) < |k| := by exact_mod_cast h1
  have h2' : |k| < (2 : ℤ) ^ 24 := by exact_mod_cast h2
  omega

theorem const_spec : (Fin64 (f64w wHP) ∧ val (f64w wHP) = 1 / 2 + 1 / 2 ^ 28) ∧
    (Fin64 (f64w wHM) ∧ val (f64w wHM) = 1 / 2 - 1 / 2 ^ 28) ∧
    (Fin64 (f64w wOM) ∧ val (f64w wOM) = 1 - 1 / 2 ^ 28) ∧
    (Fin64 (f64w wT) ∧ val (f64w wT) = 1 / 2 ^ 400) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wHP) (q := 1 / 2 + 1 / 2 ^ 28) (by unfold wHP; decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wHM) (q := 1 / 2 - 1 / 2 ^ 28) (by unfold wHM; decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := wOM) (q := 1 - 1 / 2 ^ 28) (by unfold wOM; decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := wT) (q := 1 / 2 ^ 400) (by unfold wT; decide +kernel)
  exact ⟨⟨f1, by unfold f64w; rw [v1]; push_cast; ring⟩,
    ⟨f2, by unfold f64w; rw [v2]; push_cast; ring⟩,
    ⟨f3, by unfold f64w; rw [v3]; push_cast; ring⟩,
    ⟨f4, by unfold f64w; rw [v4]; push_cast; ring⟩⟩

/-- Near a point `G` of the grid: two magnitudes just above it share the cell above. -/
private theorem cell_above {G a b : ℝ} {n : ℕ} (hG : F32.g25 n = G)
    (ha1 : G < a) (ha2 : a < G * (1 + 1 / 2 ^ 25)) (hb1 : G < b) (hb2 : b < G * (1 + 1 / 2 ^ 25)) :
    F32.g25 n < a ∧ a < F32.g25 (n + 1) ∧ F32.g25 n < b ∧ b < F32.g25 (n + 1) := by
  have := (g25_step n).1
  rw [hG] at this ⊢
  exact ⟨ha1, by linarith only [ha2, this], hb1, by linarith only [hb2, this]⟩

/-- Just below it, the cell below. -/
private theorem cell_below {G a b : ℝ} {n : ℕ} (hG : F32.g25 (n + 1) = G)
    (ha1 : G * (1 - 1 / 2 ^ 25) < a) (ha2 : a < G) (hb1 : G * (1 - 1 / 2 ^ 25) < b) (hb2 : b < G) :
    F32.g25 n < a ∧ a < F32.g25 (n + 1) ∧ F32.g25 n < b ∧ b < F32.g25 (n + 1) := by
  have := (g25_step n).2
  rw [hG] at this ⊢
  exact ⟨by linarith only [ha1, this], ha2, by linarith only [hb1, this], hb2⟩

/-- `|y|` and `|x·S|` for `y` near `x·c`: the sign, and `|y|` within `2^-50` of `|x|·c`. -/
private theorem side_facts {a c S y : ℝ} (ha : a ≠ 0) (hc : 0 < c) (hS : 0 < S)
    (hy : |y - a * c| ≤ (0 + 1 / 2 ^ 50) * |a * c|) :
    y ≠ 0 ∧ (y < 0 ↔ a * S < 0) ∧ |y| ≤ |a| * (c * (1 + 1 / 2 ^ 50)) ∧
      |a| * (c * (1 - 1 / 2 ^ 50)) ≤ |y| ∧ |a * S| = |a| * S := by
  have ha0 : 0 < |a| := abs_pos.2 ha
  have hac : |a * c| = |a| * c := by rw [abs_mul, abs_of_pos hc]
  have hp : 0 < |a| * c := mul_pos ha0 hc
  rw [hac] at hy
  have h1 := abs_sub_abs_le_abs_sub y (a * c)
  have h2 := abs_sub_abs_le_abs_sub (a * c) y
  rw [abs_sub_comm] at h2
  rw [hac] at h1 h2
  have hlo : |a| * (c * (1 - 1 / 2 ^ 50)) ≤ |y| := by linarith only [h2, hy]
  have hy0 : y ≠ 0 := by
    intro h; rw [h, abs_zero] at hlo; linarith only [hlo, hp]
  refine ⟨hy0, ?_, by linarith only [h1, hy], hlo, by rw [abs_mul, abs_of_pos hS]⟩
  obtain ⟨b1, b2⟩ := abs_le.1 hy
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at b2 hp
    exact ⟨fun _ => mul_neg_of_neg_of_pos h hS, fun _ => by linarith only [b2, hp]⟩
  · rw [abs_of_pos h] at b1 hp
    exact ⟨fun hn => by linarith only [hn, b1, hp],
      fun hn => absurd hn (not_lt.2 (mul_pos h hS).le)⟩

/-- **The sides**: for `|x| < 2^-26`, `x ≥ B` and `x ≤ -E`, the product with the constant lies in the
cell of `F(x)`. -/
theorem gate_side {S : ℝ → ℝ} {B E : ℝ} (hR : ActReal S B E) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (0 < F32.val x → |F32.val x| < 1 / 2 ^ 26 →
      SameCell (mul64M m (extM m x) (f64w wHP)) (F32.val x * S (F32.val x))) ∧
    (F32.val x < 0 → |F32.val x| < 1 / 2 ^ 26 →
      SameCell (mul64M m (extM m x) (f64w wHM)) (F32.val x * S (F32.val x))) ∧
    (0 < F32.val x → B ≤ F32.val x →
      SameCell (mul64M m (extM m x) (f64w wOM)) (F32.val x * S (F32.val x))) ∧
    (F32.val x < 0 → F32.val x ≤ -E →
      SameCell (mul64M m (extM m x) (f64w wT)) (F32.val x * S (F32.val x))) := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩⟩ := const_spec
  have ha0 : 0 < |F32.val x| := abs_pos.2 h0
  have hmax := abs_le_max hx
  have hS := hR.pos (F32.val x)
  refine ⟨fun hp hs => ?_, fun hn hs => ?_, fun hp hb => ?_, fun hn he => ?_⟩
  · obtain ⟨yf, ye⟩ := prod_spec m hx h0 f1 (S := 1 / 2 + 1 / 2 ^ 28) (e := 0) (by norm_num)
      (by norm_num) (by norm_num) (by rw [v1, sub_self, abs_zero, zero_mul])
    obtain ⟨n0, ns, nu, nl, nF⟩ := side_facts h0 (by norm_num) hS ye
    obtain ⟨n, hn⟩ := half_on_g25 hx h0
    rw [abs_of_pos hp] at hs
    obtain ⟨b1, b2⟩ := hR.nearP _ hp hs
    have c1 := mul_lt_mul_of_pos_left b1 ha0
    have c2 := mul_lt_mul_of_pos_left b2 ha0
    refine ⟨yf, n0, ns, by linarith only [nu, hmax, ha0], n + 1, ?_⟩
    rw [nF]
    exact cell_above hn (by linarith only [nl, ha0])
      (by linarith only [nu, ha0]) (by linarith only [c1]) (by linarith only [c2, ha0])
  · obtain ⟨yf, ye⟩ := prod_spec m hx h0 f2 (S := 1 / 2 - 1 / 2 ^ 28) (e := 0) (by norm_num)
      (by norm_num) (by norm_num) (by rw [v2, sub_self, abs_zero, zero_mul])
    obtain ⟨n0, ns, nu, nl, nF⟩ := side_facts h0 (by norm_num) hS ye
    obtain ⟨n, hng⟩ := half_on_g25 hx h0
    rw [abs_of_neg hn] at hs
    obtain ⟨b1, b2⟩ := hR.nearN _ hn (by linarith only [hs])
    have c1 := mul_lt_mul_of_pos_left b1 ha0
    have c2 := mul_lt_mul_of_pos_left b2 ha0
    refine ⟨yf, n0, ns, by linarith only [nu, hmax, ha0], n, ?_⟩
    rw [nF]
    exact cell_below hng (by linarith only [nl, ha0])
      (by linarith only [nu, ha0]) (by linarith only [c1, ha0]) (by linarith only [c2])
  · obtain ⟨yf, ye⟩ := prod_spec m hx h0 f3 (S := 1 - 1 / 2 ^ 28) (e := 0) (by norm_num)
      (by norm_num) (by norm_num) (by rw [v3, sub_self, abs_zero, zero_mul])
    obtain ⟨n0, ns, nu, nl, nF⟩ := side_facts h0 (by norm_num) hS ye
    obtain ⟨n, hng⟩ := abs_on_g25 hx h0
    have c1 := mul_lt_mul_of_pos_left (hR.big _ hb) ha0
    have c2 := mul_lt_mul_of_pos_left (hR.lt_one (F32.val x)) ha0
    refine ⟨yf, n0, ns, by linarith only [nu, hmax, ha0], n, ?_⟩
    rw [nF]
    exact cell_below hng (by linarith only [nl, ha0])
      (by linarith only [nu, ha0]) (by linarith only [c1]) (by linarith only [c2])
  · obtain ⟨zf, zv⟩ := extM_spec m hx
    have hxa := F32.abs_val_lt x hx
    have hxm := F32.min_le_abs_val hx h0
    have hb : |val (extM m x) * val (f64w wT)| ≤ 2 ^ (1023 : ℤ) := by
      rw [zv, v4, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 400)]
      have h1 : |F32.val x| * (1 / 2 ^ 400) ≤ |F32.val x| :=
        mul_le_of_le_one_right ha0.le (by norm_num)
      exact (h1.trans hxa.le).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    obtain ⟨yf, ye⟩ := mulM_err (m := m) zf f4 hb
    rw [zv, v4] at ye
    have hη : 2 * η ≤ 1 / 2 ^ 60 * |F32.val x * (1 / 2 ^ 400)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 400)]
      have h1 := mul_le_mul_of_nonneg_right hxm (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400)
      have h2 : 2 * η ≤ 1 / 2 ^ 60 * ((2 : ℝ) ^ (-149 : ℤ) * (1 / 2 ^ 400)) := by norm_num [η]
      linarith only [h1, h2]
    have hu : u = 1 / 2 ^ 53 := by norm_num [u]
    rw [hu] at ye
    have hp0 := abs_nonneg (F32.val x * (1 / 2 ^ 400))
    obtain ⟨n0, ns, nu, nl, nF⟩ := side_facts (c := 1 / 2 ^ 400) h0 (by positivity) hS
      (y := val (mul64M m (extM m x) (f64w wT))) (by linarith only [ye, hη, hp0])
    have g1 : F32.g25 0 = 0 := by unfold F32.g25; norm_num
    have g2 : F32.g25 (0 + 1) = 1 / 2 ^ 150 := by unfold F32.g25; norm_num
    have hsm : |val (mul64M m (extM m x) (f64w wT))| < 1 / 2 ^ 150 := by
      refine lt_of_le_of_lt nu ?_
      have h1 := mul_lt_mul_of_pos_right hxa
        (by positivity : (0 : ℝ) < 1 / 2 ^ 400 * (1 + 1 / 2 ^ 50))
      refine h1.trans ?_
      rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num]; norm_num
    have hF : |F32.val x| * S (F32.val x) < 1 / 2 ^ 150 := by
      rw [abs_of_neg hn]; exact hR.small _ he
    refine ⟨yf, n0, ns, ?_, 0, ?_, ?_, ?_, ?_⟩
    · refine hsm.le.trans ?_
      rw [F32.maxR, F32.posMax_eq]; norm_num
    · rw [g1]; exact abs_pos.2 n0
    · rw [g2]; exact hsm
    · rw [g1, nF]; exact mul_pos ha0 hS
    · rw [g2, nF]; exact hF

/-- A word below another: its magnitude below that word's value. -/
theorem abs_lt_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |F32.val x| < v :=
  hv ▸ (F32.word_cmp32 hx hc).1 h

theorem le_abs_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    v ≤ |F32.val x| := by
  have hcmp := F32.word_cmp32 hx hc
  rw [hv] at hcmp
  rcases Nat.lt_or_ge c (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (hcmp.2.2 h').le
  · exact (hcmp.2.1 (by omega)).ge

private theorem wa_lo : F32.wordAbs32 wLo = 1 / 2 ^ 26 := by
  unfold F32.wordAbs32 wLo; norm_num

/-- What `gateS` computes on the word `w`: the core in its domain, a constant elsewhere. -/
theorem gateS_eq (C : Bool → BitVec 32 → Binary64) {B E : ℝ} {wB wE : ℕ} (hb : Bounds B E wB wE)
    {w : ℕ} (hw : w < 2 ^ 32) :
    gateS C wB wE (BitVec.ofNat 32 w) =
      if inCore wB wE w = true then C (decide (w < 2 ^ 31)) (BitVec.ofNat 32 (w % 2 ^ 31))
      else if w % 2 ^ 31 < wLo then (if w < 2 ^ 31 then f64w wHP else f64w wHM)
      else (if w < 2 ^ 31 then f64w wOM else f64w wT) := by
  obtain ⟨-, -, l1, h1, l2, h2, -, -⟩ := hb
  have hax : BitVec.ofNat 32 w &&& 0x7fffffff#32 = BitVec.ofNat 32 (w % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat]; omega
  have hlo : wLo = 0x32800000 := rfl
  have hm : w % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have hsub : (BitVec.ofNat 32 (w % 2 ^ 31) - BitVec.ofNat 32 wLo).toNat =
      if wLo ≤ w % 2 ^ 31 then w % 2 ^ 31 - wLo else w % 2 ^ 31 + 2 ^ 32 - wLo := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    split_ifs <;> omega
  unfold gateS inCore
  dsimp only
  rw [hax, hsub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, decide_eq_true_eq, Bool.and_eq_true]
  rw [show 2147483648 % 2 ^ 32 = 2 ^ 31 by norm_num, Nat.mod_eq_of_lt (by omega : wLo < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : w % 2 ^ 31 < 2 ^ 32)]
  have hT : (if w < 2 ^ 31 then BitVec.ofNat 32 (wB - wLo) else BitVec.ofNat 32 (wE - wLo)).toNat =
      (if w < 2 ^ 31 then wB else wE) - wLo := by
    split_ifs <;> rw [BitVec.toNat_ofNat] <;> omega
  rw [hT]
  have hle : wLo ≤ (if w < 2 ^ 31 then wB else wE) := by split_ifs <;> omega
  have hle' : (if w < 2 ^ 31 then wB else wE) < 2 ^ 31 := by split_ifs <;> omega
  refine if_congr ?_ rfl rfl
  generalize (if w < 2 ^ 31 then wB else wE) = c at hle hle' ⊢
  split_ifs with h
  · omega
  · omega

/-- A listed exception word is among those the axiom lists, in its cell. -/
private theorem exc_spec {wB wE : ℕ} {X near : List (ℕ × ℕ)} (h : GateOK wB wE X near) {w z : ℕ}
    (hw : w < 2 ^ 32) (hz : cpLook X (BitVec.ofNat 32 w) = some z) :
    ∃ n, near.lookup w = some n ∧ cpInCellS (decide (2 ^ 31 ≤ w)) n (f64w z) = true := by
  obtain ⟨p, hp, hp1, hp2⟩ := cpLook_some' hz
  have hh := List.all_eq_true.1 h.exc p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hpx : p.1 = w := by
    have := congrArg BitVec.toNat hp1
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh.1, Nat.mod_eq_of_lt hw] at this
  rw [hpx, hp2] at hh
  cases hl : near.lookup w with
  | none => rw [hl] at hh; exact absurd hh.2 (by simp)
  | some n => rw [hl] at hh; exact ⟨n, rfl, hh.2⟩

/-- **Every finite nonzero input**: the binary64 that the program rounds, listed or computed, lies
in the cell of `F(x) = x·S(x)`, with its sign. -/
theorem gate_cell {F S : ℝ → ℝ} (hF : ∀ x, F x = x * S x) {B E : ℝ} (hR : ActReal S B E)
    {wB wE : ℕ} (hb : Bounds B E wB wE) {C : Mode → Bool → BitVec 32 → Binary64}
    (hC : CoreErr S B E C) {X near : List (ℕ × ℕ)} (hX : GateOK wB wE X near)
    (hax : ActCell F (-E) B near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) :
    SameCell (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (gateY m C wB wE (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x)) (F (F32.val x)) := by
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hw : w < 2 ^ 32 := F32.bits32_lt x
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  rw [← hwd] at s1 s2
  have ha0 : 0 < |F32.val x| := abs_pos.2 h0
  have hS := hR.pos (F32.val x)
  have hmax := abs_le_max hx
  have hpos : w < 2 ^ 31 ↔ 0 < F32.val x :=
    ⟨fun h => lt_of_le_of_ne (s1 h) (Ne.symm h0),
      fun h => by by_contra hc; exact absurd (s2 (by omega)) (not_le.2 h)⟩
  have hneg : 2 ^ 31 ≤ w ↔ F32.val x < 0 :=
    ⟨fun h => lt_of_le_of_ne (s2 h) h0, fun h => by
      by_contra hc; exact absurd (s1 (by omega)) (not_le.2 h)⟩
  have hFs : F (F32.val x) < 0 ↔ F32.val x < 0 := by
    rw [hF]
    exact ⟨fun h => by
      by_contra hc; exact absurd (mul_nonneg (not_lt.1 hc) hS.le) (not_le.2 h),
      fun h => mul_neg_of_neg_of_pos h hS⟩
  have hF0 : F (F32.val x) ≠ 0 := by rw [hF]; exact mul_ne_zero h0 hS.ne'
  have hFm : |F (F32.val x)| < |F32.val x| := by
    rw [hF, abs_mul, abs_of_pos hS]
    have := mul_lt_mul_of_pos_left (hR.lt_one (F32.val x)) ha0
    linarith only [this]
  have hlo23 : 2 ^ 23 ≤ wLo := by unfold wLo; norm_num
  -- the reals of the core's domain
  have hcore : inCore wB wE w = true →
      1 / 2 ^ 26 ≤ |F32.val x| ∧ -E < F32.val x ∧ F32.val x < B := by
    intro hi
    unfold inCore at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    refine ⟨le_abs_word hx hlo23 wa_lo hi.1, ?_⟩
    have hBp : 0 < B := by rw [← hb.hB]; unfold F32.wordAbs32; positivity
    have hEp : 0 < E := by rw [← hb.hE]; unfold F32.wordAbs32; positivity
    by_cases hs : w < 2 ^ 31
    · have h2 := hi.2
      rw [ite_eq_left hs] at h2
      have := abs_lt_word hx (hlo23.trans hb.loB.le) hb.hB h2
      rw [abs_of_pos (hpos.1 hs)] at this
      exact ⟨by linarith only [hpos.1 hs, hEp], this⟩
    · have h2 := hi.2
      rw [ite_eq_right hs] at h2
      have := abs_lt_word hx (hlo23.trans hb.loE.le) hb.hE h2
      have hn := hneg.1 (by omega)
      rw [abs_of_neg hn] at this
      exact ⟨by linarith only [this], by linarith only [hn, hBp]⟩
  unfold erfcZ
  cases hL : cpLook X (BitVec.ofNat 32 w) with
  | some z =>
    obtain ⟨n, hl, hc⟩ := exc_spec hX hw hL
    obtain ⟨r1, r2, r3⟩ := hcore (List.all_eq_true.1 hX.dom _ (mem_of_lookup hl))
    have ha := hax x hx r1 r2 r3
    rw [← hwd, hl] at ha
    obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hc
    refine ⟨zf, ?_, ?_, zmax, n, z1, z2, ha.1, ha.2⟩
    · intro hz; rw [hz, abs_zero] at z1; exact absurd z1 (not_lt.2 (g25_nonneg n))
    · rw [hFs, ← hneg, zs, decide_eq_true_eq]
  | none =>
    simp only
    unfold gateY
    rw [gateS_eq (C m) hb hw]
    by_cases hi : inCore wB wE w = true
    · rw [ite_eq_left hi]
      obtain ⟨r1, r2, r3⟩ := hcore hi
      have ha := hax x hx r1 r2 r3
      have hl : near.lookup w = none := by
        cases hl : near.lookup w with
        | none => rfl
        | some v =>
          exfalso
          have := List.all_eq_true.1 hX.cover _ (mem_of_lookup hl)
          simp only [List.contains_iff_mem, List.mem_map] at this
          obtain ⟨p, hp, hp1⟩ := this
          exact cpLook_none' hL p hp (by rw [hp1])
      rw [← hwd, hl] at ha
      obtain ⟨n, a1, a2⟩ := ha
      obtain ⟨cf, ce, c300⟩ := hC m hx r1 r2 r3 (decide (w < 2 ^ 31))
        (by rw [decide_eq_true_eq]; exact hpos)
      rw [← hwd] at cf ce
      obtain ⟨yf, ye⟩ := prod_spec m hx h0 cf c300 (hR.lt_one _).le (by norm_num) ce
      rw [← hF] at ye
      have hp := abs_nonneg (F (F32.val x))
      refine sameCell_of yf hF0 (e := 1 / 2 ^ 48) (by norm_num) (by linarith only [ye, hp]) ?_
        a1 a2 (by linarith only [a1, hp]) (by linarith only [a2, hp])
      have hxs : |F32.val x| ≤ 2 ^ 20 :=
        abs_le.2 ⟨by linarith only [r2, hb.leE], by linarith only [r3, hb.leB]⟩
      have : (2 : ℝ) ^ 21 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [hFm, hxs, this]
    · rw [ite_eq_right hi]
      obtain ⟨g1, g2, g3, g4⟩ := gate_side hR m hx h0
      rw [hF]
      unfold inCore at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hi
      by_cases hlo : w % 2 ^ 31 < wLo
      · rw [ite_eq_left hlo]
        have hs := abs_lt_word hx hlo23 wa_lo hlo
        by_cases hsg : w < 2 ^ 31
        · rw [ite_eq_left hsg]; exact g1 (hpos.1 hsg) hs
        · rw [ite_eq_right hsg]; exact g2 (hneg.1 (by omega)) hs
      · rw [ite_eq_right hlo]
        have hi := hi (by omega)
        by_cases hsg : w < 2 ^ 31
        · rw [ite_eq_left hsg] at hi ⊢
          have := le_abs_word hx (hlo23.trans hb.loB.le) hb.hB hi
          rw [abs_of_pos (hpos.1 hsg)] at this
          exact g3 (hpos.1 hsg) this
        · rw [ite_eq_right hsg] at hi ⊢
          have := le_abs_word hx (hlo23.trans hb.loE.le) hb.hE hi
          have hn := hneg.1 (by omega)
          rw [abs_of_neg hn] at this
          exact g4 hn (by linarith only [this])

/-! ## The programs -/

/-- `SameCell` gives the rounding in every mode. -/
theorem SameCell.isRound {z : Binary64} {F : ℝ} (h : SameCell z F) (m : Mode) :
    F32.IsRound m F (rndM m z) := by
  obtain ⟨zf, z0, zs, zm, n, h1, h2, h3, h4⟩ := h
  exact F32.isRound_of_cell_signed m n zf z0 zs zm h1 h2 h3 h4

/-- The zeros of a finite binary32. -/
theorem zero_cases {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have hw := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
  rcases this with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

set_option maxRecDepth 100000 in
/-- `±0·(1/2 ± 2^-28)` rounds to `±0` in every mode. -/
private theorem zero_prod (m : Mode) :
    rndM m (mul64M m (extM m (ExecFloat.Binary.ofNatBits 0)) (f64w wHP)) =
      ExecFloat.Binary.ofNatBits 0 ∧
    rndM m (mul64M m (extM m (ExecFloat.Binary.ofNatBits 0x80000000)) (f64w wHM)) =
      ExecFloat.Binary.ofNatBits 0x80000000 := by
  cases m <;> float_decide [rndM, mul64M, extM, f64w, wHP, wHM]

/-- An exception's word is no zero. -/
private theorem look_zero {wB wE : ℕ} {X near : List (ℕ × ℕ)} (hX : GateOK wB wE X near) {w : ℕ}
    (hw : w < 2 ^ 32) (h : w % 2 ^ 31 < wLo) : cpLook X (BitVec.ofNat 32 w) = none := by
  cases hL : cpLook X (BitVec.ofNat 32 w) with
  | none => rfl
  | some z =>
    obtain ⟨n, hl, -⟩ := exc_spec hX hw hL
    have := List.all_eq_true.1 hX.dom _ (mem_of_lookup hl)
    unfold inCore at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega

/-- The non-finite inputs. -/
private theorem gateF_special (m : Mode) (C : Mode → Bool → BitVec 32 → Binary64) (wB wE : ℕ)
    (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (gateF m C wB wE X x) = true) ∧
    gateF m C wB wE X inf32 = inf32 ∧ gateF m C wB wE X ninf32 = nzero32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold gateF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold gateF inf32; simp +decide only [ite_true, ite_false]
  · unfold gateF ninf32 nzero32; simp +decide only [ite_true, ite_false]

/-- **The correctly rounded program in every mode**, from the axiom's statement. -/
theorem gateF_spec {F S : ℝ → ℝ} (hF : ∀ x, F x = x * S x) {B E : ℝ} (hR : ActReal S B E)
    {wB wE : ℕ} (hb : Bounds B E wB wE) {C : Mode → Bool → BitVec 32 → Binary64}
    (hC : CoreErr S B E C) {X near : List (ℕ × ℕ)} (hX : GateOK wB wE X near)
    (hax : ActCell F (-E) B near) (m : Mode) : ActSpec32RM m F (gateF m C wB wE X) := by
  obtain ⟨s1, s2, s3⟩ := gateF_special m C wB wE X
  have hfin : ∀ {x : Binary32}, F32.Fin32 x → gateF m C wB wE X x =
      cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (gateY m C wB wE
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x)) := by
    intro x hx
    unfold gateF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x),
      ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
  refine ⟨fun x hx h0 => ?_, s1, s2, s3, fun x hx h0 => ?_⟩
  · have h := (gate_cell hF hR hb hC hX hax m hx h0).isRound m
    rw [hfin hx, cpExc_look]
    unfold erfcZ at h
    cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
    | none => rw [hL] at h; exact h
    | some z => rw [hL] at h; exact h
  · have hw := F32.bits32_lt x
    have hz := F32.word_zero hx h0
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wLo := by rw [hz]; decide
    rw [hfin hx, cpExc_look, look_zero hX hw hlt]
    simp only
    unfold gateY
    have hi : ¬ inCore wB wE (ExecFloat.Binary.toNatBits x) = true := by
      unfold inCore
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      omega
    rw [gateS_eq (C m) hb hw, ite_eq_right hi, ite_eq_left hlt]
    obtain ⟨z1, z2⟩ := zero_prod m
    rcases zero_cases hx h0 with rfl | rfl
    · rw [ite_eq_left (by decide)]; exact z1
    · rw [ite_eq_right (by decide)]; exact z2

/-- Round-to-nearest: `F(x)` is far below the overflow threshold, or rather below `|x|`. -/
theorem actSpec32CR_of_RM {F S : ℝ → ℝ} (hF : ∀ x, F x = x * S x) {B E : ℝ} (hR : ActReal S B E)
    {f : Binary32 → Binary32} (h : ActSpec32RM .nearest F f) : ActSpec32CR F f := by
  obtain ⟨hr, he⟩ := h
  refine ⟨fun x hx => ?_, he⟩
  by_cases h0 : F32.val x = 0
  · rw [he.2.2.2 x hx h0]
    refine ⟨hx, ?_⟩
    rw [h0, hF, zero_mul]
    exact (Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2
      ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _).symm
  · have hr' := hr x hx h0
    have hfix : ∀ y : Binary32, F32.Fin32 y →
        Model.roundAt F32.fmt (F32.val y) .nearest = F32.val y := fun y hy =>
      Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 (F32.onGrid_val hy)) _
    have haf := F32.abs_fin hx
    have hav := F32.val_abs hx
    have hFa : |F (F32.val x)| ≤ |F32.val x| := by
      rw [hF, abs_mul, abs_of_pos (hR.pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hR.lt_one _).le
    obtain ⟨b1, b2⟩ := abs_le.1 hFa
    have u1 := hfix _ haf
    have u2 := hfix _ (F32.neg_fin haf)
    rw [F32.val_neg haf] at u2
    rw [hav] at u1 u2
    have r1 := Model.roundAt_mono F32.fmt b2 .nearest
    have r2 := Model.roundAt_mono F32.fmt b1 .nearest
    rw [u1] at r1; rw [u2] at r2
    unfold F32.IsRound at hr'
    rw [ite_eq_left ((abs_le.2 ⟨r2, r1⟩).trans (abs_le_max hx))] at hr'
    exact ⟨hr'.1, hr'.2.1⟩

/-! ## The interval program -/

private theorem w149_spec : (Fin64 (f64w w149) ∧ val (f64w w149) = 2 ^ (-149 : ℤ)) ∧
    (Fin64 (f64w wM149) ∧ val (f64w wM149) = -2 ^ (-149 : ℤ)) ∧
    (Fin64 (f64w 0) ∧ val (f64w 0) = 0) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := w149) (q := 1 / 2 ^ 149) (by unfold w149; decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wM149) (q := -(1 / 2 ^ 149)) (by unfold wM149; decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨⟨f1, by unfold f64w; rw [v1]; push_cast; norm_num⟩,
    ⟨f2, by unfold f64w; rw [v2]; push_cast; norm_num⟩, ⟨f3, by unfold f64w; rw [v3]; norm_num⟩⟩

/-- **The ends of a binary64 in the cell of `F`.** -/
theorem SameCell.ends {z : Binary64} {F : ℝ} (h : SameCell z F) (m : Mode) :
    F32.EnclX (gateEnds m z).1 (gateEnds m z).2.1 F := by
  obtain ⟨zf, z0, zs, zm, n, h1, h2, h3, h4⟩ := h
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩⟩ := w149_spec
  have hF0 : F ≠ 0 := by
    intro hf; rw [hf, abs_zero] at h3; exact absurd h3 (not_lt.2 (g25_nonneg n))
  by_cases hs : |val z| < 2 ^ (-149 : ℤ)
  · have hn : n ≤ 1 := by
      by_contra hn
      have := g25_ge2 (n := n) (by omega)
      linarith only [this, h1, hs]
    have hF : |F| < 2 ^ (-149 : ℤ) :=
      lt_of_lt_of_le h4 (g25_le2 (n := n + 1) (by omega))
    obtain ⟨a1, a2⟩ := abs_lt.1 hs
    obtain ⟨c1, c2⟩ := abs_lt.1 hF
    have t1 : decide (z < f64w w149) = true := decide_eq_true ((lt_iff zf f1).2 (by rw [v1]; exact a2))
    have t2 : decide (f64w wM149 < z) = true :=
      decide_eq_true ((lt_iff f2 zf).2 (by rw [v2]; exact a1))
    unfold gateEnds
    rw [ite_eq_left t1, ite_eq_left t2]
    rcases lt_or_gt_of_ne z0 with hz | hz
    · rw [ite_eq_right (by
        rw [decide_eq_true_eq, lt_iff f3 zf, v3]; exact not_lt.2 hz.le)]
      exact F32.enclX_min_neg (zs.1 hz) c1
    · rw [ite_eq_left (decide_eq_true ((lt_iff f3 zf).2 (by rw [v3]; exact hz)))]
      have hFp : 0 < F := lt_of_le_of_ne (not_lt.1 fun hf => absurd (zs.2 hf) (not_lt.2 hz.le))
        (Ne.symm hF0)
      exact F32.enclX_min_pos hFp c2
  · push Not at hs
    have hn : 2 ≤ n := by
      by_contra hn
      have := g25_le2 (n := n + 1) (by omega)
      linarith only [this, h2, hs]
    have h149 := g25_ge2 hn
    have ht := F32.tail2M_enclX_cell_signed m zf zm (by linarith only [h149, h3]) zs h1 h2 h3 h4
    have : gateEnds m z = tail2FM m z := by
      unfold gateEnds
      by_cases t1 : decide (z < f64w w149) = true
      · rw [ite_eq_left t1]
        have t1' := (lt_iff zf f1).1 (of_decide_eq_true t1)
        rw [v1] at t1'
        refine ite_eq_right ?_
        rw [decide_eq_true_eq, lt_iff f2 zf, v2, not_lt]
        rcases le_abs.1 hs with h | h <;> linarith only [h, t1']
      · rw [ite_eq_right t1]
    rw [this]; exact ht

/-- **The interval program in every mode**, from the axiom's statement. -/
theorem gateInF_spec {F S : ℝ → ℝ} (hF : ∀ x, F x = x * S x) {B E : ℝ} (hR : ActReal S B E)
    {wB wE : ℕ} (hb : Bounds B E wB wE) {C : Mode → Bool → BitVec 32 → Binary64}
    (hC : CoreErr S B E C) {X near : List (ℕ × ℕ)} (hX : GateOK wB wE X near)
    (hax : ActCell F (-E) B near) (m : Mode) :
    ActSpec32In F (fun x => ((gateInF m C wB wE X x).1, (gateInF m C wB wE X x).2.1)) := by
  have hz : ∀ {x : Binary32}, F32.Fin32 x → F32.val x = 0 → gateInF m C wB wE X x = (x, x, ()) := by
    intro x hx h0
    have hw := F32.bits32_lt x
    have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [F32.word_abs_toNat _ hw, F32.word_zero hx h0]; rfl)
    unfold gateInF
    dsimp only
    rw [ite_eq_left (by rw [e]; decide), ite_eq_left e]
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases h0 : F32.val x = 0
    · show F32.EnclX (gateInF m C wB wE X x).1 (gateInF m C wB wE X x).2.1 _
      rw [hz hx h0, hF, h0, zero_mul, ← h0]
      exact F32.enclX_self hx
    · have hw := F32.bits32_lt x
      have hz' : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
        intro hz
        have := congrArg BitVec.toNat hz
        rw [F32.word_abs_toNat _ hw] at this
        exact F32.word_nonzero hx h0 this
      show F32.EnclX (gateInF m C wB wE X x).1 (gateInF m C wB wE X x).2.1 _
      unfold gateInF
      dsimp only
      rw [F32.word_abs_toNat _ hw,
        ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this), ite_eq_right hz']
      exact (gate_cell hF hR hb hC hX hax m hx h0).ends m
  · unfold gateInF inf32 endsW; simp +decide only [ite_true, ite_false]
  · unfold gateInF ninf32 nzero32 endsW; simp +decide only [ite_true, ite_false]
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold gateInF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · simp only [hz hx h0]

end Mathri.Special.Silu
