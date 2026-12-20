/-
`mathri_atanpif_cr` (`Mathri.Atanpi.F32.CR.Fn`) rounds `atanpi x = arctan(x)/π` correctly in every
rounding mode (`atpFn_spec`), under the axiom `Mathri.TMD.atanpif_cell` and the checks of `ATPOK`:

* `0 < |x| < 2^25`: the kernel is within `6·2^-52·atanpi|x|` of `atanpi|x|` (`atpAbs_acc`), so the
  axiom's cell of `atanpi|x|` holds it, unless `|x|` is listed. A listed `|x|` is a hard input whose
  kernel results, evaluated in each mode, round as its cell for each sign (`oddHardOK`,
  `oddHardEval`), or an exception for that sign, whose binary64 does (`oddExcOK`); `±1` are
  exceptions with `±1/4`, which every mode returns (`Mathri.Atanpi.F32.CR.Odd`);
* `2^25 ≤ |x| < ∞`: `atanpi|x|` lies within `2^-25/π` below `1/2`, in the cell of the 25-bit grid
  just below `1/2`, with `1/2 - 2^-28` (`atp_half`);
* `±0` give themselves, `±∞` give `±1/2`, NaN gives NaN.

In round-to-nearest that is the family's promise `.cr` (`atpFn_cr`).
-/
module

public import Mathri.Atanpi.F32.CR.Ker
public import Mathri.Atanpi.F32.CR.TMD
public import Mathri.Log2.F32.CR.CellPoly.Near
public import Mathri.Atanpi.F32.CR.Odd
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F64.ModeRound
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.CellPoly Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- The binary64 word of `1/4`. -/
def wAtpQuarter : Nat := 0x3fd0000000000000

/-- The exact values among the exceptions: `±1` with `±1/4`. -/
def atpExact : List (ℕ × ℕ) := [(0x3f800000, wAtpQuarter), (0xbf800000, wAtpQuarter + 2 ^ 63)]

/-- The checks of an instance: the words and the polynomial of `mathri_atanf_cr`, and the listed
inputs (`Mathri.Atanpi.F32.CR.Odd`). -/
structure ATPOK (W : ACPWords) (c2 c4 c6 : ℚ) (d : ℕ) (X near : List (ℕ × ℕ))
    (hard : List (ℕ × List ℕ)) : Prop where
  inst : ACPInst W c2 c4 c6 d
  poly : ACPPolyOK c2 c4 c6
  excOK : oddExcOK atpExact X near 0x3f800000 = true
  exactCover : oddSkipCover X 0x4c000000 0x3f800000 = true
  cover : oddCover near hard = true
  hardOK : oddHardOK near X hard = true
  hardEval : ∀ m : Mode, oddHardEval m (atpAbsM m W) hard = true

/-- What `mathri_atanpif_cr` promises in the mode `m`: the rounding of `atanpi x` in `m` on every
finite nonzero input, and the ends of `atanpif`. -/
def AtanpiSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → F32.IsRound m (atanpiR (F32.val x)) (f x)) ∧
  AtanpiEnds32 f

/-! ## `atanpi` -/

theorem atanpiR_neg (v : ℝ) : atanpiR (-v) = -atanpiR v := by
  unfold atanpiR; rw [arctan_neg, neg_div]

theorem atanpiR_abs (v : ℝ) : |atanpiR v| = atanpiR |v| := by
  unfold atanpiR
  rw [abs_div, abs_of_pos pi_pos]
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]
  · rw [abs_of_neg h, abs_of_neg (arctan_lt_zero.2 h), arctan_neg]

theorem atanpiR_lt_zero {v : ℝ} : atanpiR v < 0 ↔ v < 0 := by
  unfold atanpiR
  rw [div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.2 pi_pos.le)
    · exact arctan_lt_zero.1 h
  · intro h; exact Or.inr ⟨arctan_lt_zero.2 h, pi_pos⟩

theorem atanpiR_le_half (v : ℝ) : |atanpiR v| ≤ 1 / 2 := by
  rw [atanpiR_abs]
  unfold atanpiR
  rw [div_le_iff₀ pi_pos]
  have := arctan_lt_pi_div_two |v|
  linarith

theorem atanpiR_one : atanpiR 1 = 1 / 4 := by
  unfold atanpiR; rw [arctan_one]; field_simp

/-- `atanpi a` from `2^25` on: in the cell just below `1/2`. -/
theorem atanpiR_big {a : ℝ} (ha : 2 ^ 25 ≤ a) : 1 / 2 - 1 / 2 ^ 26 < atanpiR a ∧ atanpiR a < 1 / 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hpi := pi_gt_three
  have e := arctan_inv_of_pos ha0
  have hi : arctan a⁻¹ ≤ a⁻¹ := by
    have := Mathri.Real.abs_arctan_le a⁻¹
    rw [abs_of_pos (inv_pos.2 ha0)] at this
    exact (le_abs_self _).trans this
  have hai : a⁻¹ ≤ 1 / 2 ^ 25 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ha
  have h1 := arctan_lt_pi_div_two a
  unfold atanpiR
  constructor
  · rw [lt_div_iff₀ pi_pos]
    nlinarith only [e, hi, hai, hpi]
  · rw [div_lt_iff₀ pi_pos]; linarith only [h1]

/-! ## The cells -/

/-- The cell of the 25-bit grid just below `1/2`. -/
theorem g25_half : F32.g25 (126 * 2 ^ 24 - 1) = 1 / 2 - 1 / 2 ^ 26 ∧
    F32.g25 (126 * 2 ^ 24 - 1 + 1) = 1 / 2 := by
  unfold F32.g25; norm_num

/-- The sign of `atanpi x` from the word of `x`, `x ≠ 0`. -/
private theorem atp_sign {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    (atanpiR (F32.val x) < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) := by
  have hsg := F32.val_word_sign x hx
  rw [atanpiR_lt_zero]
  constructor
  · intro hl; by_contra hc; have := hsg.1 (by omega); linarith only [this, hl]
  · intro hc; exact lt_of_le_of_ne (hsg.2.1 hc) hx0

/-- `|x|` from its word: below `2^25` under `0x4c000000`, at least `2^25` from it on. -/
private theorem atp_word25 {x : Binary32} (hx : F32.Fin32 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c000000 → |F32.val x| < 2 ^ 25) ∧
      (0x4c000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → 2 ^ 25 ≤ |F32.val x|) := by
  have c := F32.word_cmp32 hx (c := 0x4c000000) (by norm_num)
  have cv : F32.wordAbs32 0x4c000000 = 2 ^ 25 := by unfold F32.wordAbs32; norm_num
  rw [cv] at c
  refine ⟨c.1, fun h => ?_⟩
  rcases Nat.lt_or_ge 0x4c000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (c.2.2 h').le
  · exact (c.2.1 (by omega)).ge

/-- The axiom on the word `w` of `|x|`, `0 < |x| < 2^25`, `|x| ≠ 1`. -/
private theorem atp_ax {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AtanpifCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0x3f800000) :
    match near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | some n => F32.g25 n < atanpiR |F32.val x| ∧ atanpiR |F32.val x| < F32.g25 (n + 1)
    | none => ∃ n : ℕ, F32.g25 n < atanpiR |F32.val x| - 1 / 2 ^ 49 * atanpiR |F32.val x| ∧
        atanpiR |F32.val x| + 1 / 2 ^ 49 * atanpiR |F32.val x| < F32.g25 (n + 1) := by
  obtain ⟨fy, vy⟩ := abs_word hx
  have hw := F32.bits32_lt x
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat : Binary32) =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), F32.bits_lt32 _ (by omega)]
  have hpos : 0 < |F32.val x| := by
    have := (F32.val_word_sign x hx).2.2.1 (by omega)
    exact abs_pos.2 this
  have h := hax _ fy (by rw [vy]; exact hpos) (by rw [vy]; exact (atp_word25 hx).1 hw1)
    (by rw [hb]; exact hw2)
  rw [hb, vy] at h
  unfold Mathri.TMD.atanpifCellB at h
  exact h

/-- `F32.IsRound` of a binary64 that is `±1/4`, at `x = ±1`. -/
private theorem atp_exact (m : Mode) {x : Binary32} {z : Binary64} (hz : Fin64 z)
    (hv : F32.val x = 1 ∧ val z = 1 / 4 ∨ F32.val x = -1 ∧ val z = -(1 / 4)) :
    F32.IsRound m (atanpiR (F32.val x)) (rndM m z) := by
  have hM : (1 : ℝ) / 4 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, atanpiR_one]
    exact rndM_isRound m hz (by rw [h2]; norm_num) (by rw [h2]; exact hM) (by norm_num) (by rw [h2])
  · rw [h1, atanpiR_neg, atanpiR_one]
    exact rndM_isRound_neg m hz (by rw [h2]; norm_num) (by rw [h2]; linarith only [hM])
      (by norm_num) (by rw [h2])

/-! ## The kernel path -/

/-- **`0 < |x| < 2^25`**: the exceptions around the signed, rounded kernel give the rounding of
`atanpi x` in `m`. -/
theorem atp_main {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ATPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AtanpifCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c000000) :
    F32.IsRound m (atanpiR (F32.val x))
      (cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (rndM m (atpKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) := by
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hu32 := F32.bits32_lt x
  obtain ⟨fr, hV0, er⟩ := atpAbs_acc m h.inst h.poly hx hw0 (by omega)
  have hV1 : atanpiR |F32.val x| ≤ 1 / 2 := by
    have := atanpiR_le_half |F32.val x|; rwa [abs_of_pos hV0] at this
  unfold atpKerM
  rw [odd_mask hu32]
  refine odd_main m hu32 hw1 (atp_sign hx hx0) (atanpiR_abs _) hV0 hV1
    (by norm_num : (6 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 49) (by norm_num) fr er (atp_ax hax hx hw0 hw1)
    h.excOK h.exactCover h.cover h.hardOK
    (fun ys hp => by
      have hev := List.all_eq_true.1 (h.hardEval m) _ hp
      simpa only [decide_eq_true_eq] using hev) ?_
  intro p hp hpx
  simp only [atpExact, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    obtain ⟨fz, vz⟩ := of_decodes (w := wAtpQuarter) (q := 1 / 4) (by decide +kernel)
    have hxw : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← hpx]
    exact atp_exact m fz (Or.inl ⟨by rw [hxw, v1]; norm_num, by rw [vz]; norm_num⟩)
  · obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
    obtain ⟨fz, vz⟩ := of_decodes (w := wAtpQuarter + 2 ^ 63) (q := -(1 / 4)) (by decide +kernel)
    have hxw : x = ExecFloat.Binary.ofNatBits 0xbf800000 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← hpx]
    exact atp_exact m fz (Or.inr ⟨by rw [hxw, v1]; norm_num, by rw [vz]; norm_num⟩)

/-! ## The shell -/

/-- **`2^25 ≤ |x| < ∞`**: `±(1/2 - 2^-28)` rounds like `atanpi x` in every mode. -/
theorem atp_half (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw : 0x4c000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    F32.IsRound m (atanpiR (F32.val x))
      (rndM m (acpSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (f64w wAtpHalfLo))) := by
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hA := (atp_word25 hx).2 hw
  obtain ⟨hv1, hv2⟩ := atanpiR_big hA
  obtain ⟨fz, vz⟩ := of_decodes (w := wAtpHalfLo) (q := 1 / 2 - 1 / 2 ^ 28) (by decide +kernel)
  have hz0 : 0 < val (f64w wAtpHalfLo) := by
    rw [show f64w wAtpHalfLo = ExecFloat.Binary.ofNatBits wAtpHalfLo from rfl, vz]; norm_num
  have hzv : val (f64w wAtpHalfLo) = 1 / 2 - 1 / 2 ^ 28 := by
    rw [show f64w wAtpHalfLo = ExecFloat.Binary.ofNatBits wAtpHalfLo from rfl, vz]; push_cast; ring
  obtain ⟨sf, sabs, ssg, -, -⟩ := sgn_spec (F32.bits32_lt x) fz hz0
  obtain ⟨g1, g2⟩ := g25_half
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine F32.isRound_of_cell_signed m (126 * 2 ^ 24 - 1) sf ?_ (ssg.trans (atp_sign hx hx0).symm)
    ?_ ?_ ?_ ?_ ?_
  · intro e; rw [e, abs_zero] at sabs; linarith only [sabs, hz0]
  · rw [sabs, hzv]; linarith only [hM]
  · rw [sabs, hzv, g1]; norm_num
  · rw [sabs, hzv, g2]; norm_num
  · rw [atanpiR_abs, g1]; exact hv1
  · rw [atanpiR_abs, g2]; exact hv2

private theorem atp_c1 : (0x4bffffff#32).toNat = 0x4bffffff := rfl
private theorem atp_c2 : (0x7f800000#32).toNat = 0x7f800000 := rfl

/-- The conditions of `atpF` on the word `a` of `|x|`. -/
private theorem atp_conds (x : Binary32) :
    ((((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x4bffffff#32).toNat) ↔
      1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c000000) ∧
    ((F32.wordOf x &&& 0x7fffffff#32) = 0#32 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0) ∧
    ((F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) ∧
    ((F32.wordOf x &&& 0x7fffffff#32) = 0x7f800000#32 ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000) := by
  have h := F32.ax_toNat x
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have eq : ∀ c : BitVec 32, (F32.wordOf x &&& 0x7fffffff#32) = c ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = c.toNat := by
    intro c; rw [← h]; exact ⟨fun e => by rw [e], fun e => BitVec.eq_of_toNat_eq e⟩
  refine ⟨?_, by rw [eq]; rfl, by rw [h]; rfl, by rw [eq]; rfl⟩
  rw [BitVec.toNat_sub, h, show (1#32).toNat = 1 from rfl, show (0x4bffffff#32).toNat = 0x4bffffff from rfl]
  omega

/-- **Every finite nonzero input**: the rounding of `atanpi x` in `m`. -/
theorem atpF_isRound {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ATPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AtanpifCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) :
    F32.IsRound m (atanpiR (F32.val x)) (atpF m W X x) := by
  have hfw := (F32.fin_iff_word x).1 hx
  have hfin : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by omega
  have hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
    intro e; exact h0 ((F32.val_word_sign x hx).2.2.2 e)
  obtain ⟨c1, c2, c3, -⟩ := atp_conds x
  unfold atpF
  dsimp only
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c000000
  · rw [ite_eq_left (c1.2 ⟨by omega, ht⟩)]
    exact atp_main h hax m hx (by omega) ht
  · rw [ite_eq_right (fun e => ht (c1.1 e).2), ite_eq_right (fun e => hw0 (c2.1 e)),
      ite_eq_left (c3.2 hfin)]
    exact atp_half m hx (by omega)

/-- `±0` give themselves. -/
theorem atpF_zero (m : Mode) (W : ACPWords) (X : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : atpF m W X x = x := by
  have hw := F32.word_zero hx h0
  obtain ⟨c1, c2, -, -⟩ := atp_conds x
  unfold atpF
  dsimp only
  rw [ite_eq_right (fun e => by have := (c1.1 e).1; omega), ite_eq_left (c2.2 hw)]

/-- `+∞` and `-∞`. -/
theorem atpF_inf (m : Mode) (W : ACPWords) (X : List (ℕ × ℕ)) :
    atpF m W X (ExecFloat.Binary.ofNatBits 0x7f800000) = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
      atpF m W X (ExecFloat.Binary.ofNatBits 0xff800000) = ExecFloat.Binary.ofNatBits 0xbf000000 := by
  constructor
  · unfold atpF acpSgn; simp +decide only [ite_true, ite_false]
    cases m <;> float_decide [rndM, f64w, wAtpHalf]
  · unfold atpF acpSgn; simp +decide only [ite_true, ite_false]
    cases m <;> float_decide [rndM, f64w, wAtpHalf]

/-- NaN to NaN. -/
theorem atpF_nan (m : Mode) (W : ACPWords) (X : List (ℕ × ℕ)) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (atpF m W X x) = true := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  obtain ⟨c1, c2, c3, c4⟩ := atp_conds x
  unfold atpF
  dsimp only
  rw [ite_eq_right (fun e => by have := (c1.1 e).2; omega), ite_eq_right (fun e => by
      have := c2.1 e; omega), ite_eq_right (fun e => by have := c3.1 e; omega),
    ite_eq_right (fun e => by have := c4.1 e; omega)]
  decide

/-- **`mathri_atanpif_cr` in every mode**, from the checks and the axiom's statement. -/
theorem atpFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ATPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AtanpifCell near) {H : Mathri.IR.ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : AtanpiSpec32RM m ((atpFn W X H name).runM m) := by
  rw [show (atpFn W X H name).runM m = atpF m W X from funext (atpFn_runM m W hH name)]
  obtain ⟨i1, i2⟩ := atpF_inf m W X
  exact ⟨fun x hx h0 => atpF_isRound h hax m hx h0, fun x hx => atpF_nan m W X hx, i1, i2,
    fun x hx h0 => atpF_zero m W X hx h0⟩

/-- **Round-to-nearest**: the family's promise `.cr`. -/
theorem atanpiSpec32CR_of_RM {f : Binary32 → Binary32} (h : AtanpiSpec32RM .nearest f) :
    AtanpiSpec32CR f := by
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h1 : Model.roundAt F32.fmt (1 : ℝ) .nearest = 1 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨1, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hm1 : Model.roundAt F32.fmt (-1 : ℝ) .nearest = -1 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨-1, 0, by norm_num,
      by norm_num, by norm_num⟩) _
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx => ?_, h.2⟩
  by_cases h0 : F32.val x = 0
  · rw [h.2.2.2.2 x hx h0, h0, show atanpiR 0 = 0 by simp [atanpiR], hz]; exact ⟨hx, rfl⟩
  · have hr := h.1 x hx h0
    have a := abs_le.1 ((atanpiR_le_half (F32.val x)).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
    have r1 := (Model.roundAt_mono F32.fmt a.2 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
    have r2 := (Model.roundAt_mono F32.fmt a.1 _ : Model.roundAt F32.fmt _ .nearest ≤ _)
    rw [h1] at r1
    rw [hm1] at r2
    unfold F32.IsRound at hr
    rw [ite_eq_left (abs_le.2 ⟨by linarith only [r2, hM], by linarith only [r1, hM]⟩)] at hr
    exact ⟨hr.1, hr.2.1⟩

theorem atpFn_cr {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ATPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AtanpifCell near) {H : Mathri.IR.ExHash} (hH : cpHashOK H X = true)
    (name : String) : AtanpiSpec32CR (atpFn W X H name).run := by
  have e : (atpFn W X H name).run = (atpFn W X H name).runM .nearest :=
    funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  rw [e]
  exact atanpiSpec32CR_of_RM (atpFn_spec h hax hH name .nearest)

end Mathri.Atanpi
