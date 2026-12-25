/-
The accurate path of the correctly rounded binary64 `lgamma`, on the axiom
`Mathri.TMD.lgamma_tmd`:

* the words (`lg_words`): on a finite `x` without a pole, the five words meet the engine's
  obligations (`LgIn`), and the word of `t = x - round x` is exact;
* the cell (`lg_cell`): the engine's value is within `2^-124` of `log |Γ(x)|`, so `lgOut` names
  the cell of the 54-bit grid holding `|log |Γ(x)||`;
* `_cr` rounds it to nearest (`lgCrAcc_spec`), `_in` takes its ends (`lgInAcc_spec`).
-/
module

public import Mathri.Lgamma.F64.CR.Fn
public import Mathri.Lgamma.F64.CR.Bounds
public import Mathri.Lgamma.F64.CR.Fast
public import Mathri.Lgamma.F64.CR.FastCell
public import Mathri.Lgamma.F64.CR.AccSeed
public import Mathri.F64.CellIn
import Mathri.Lgamma.F64.CR.LinOut
import Mathri.Lgamma.F64.CR.AccOut
import Mathri.Lgamma.F64.CR.FastPZero
import Mathri.Lgamma.F64.Mid
import Mathri.Lgamma.F64.ZOk
import Mathri.F64.CellSigned
import Mathri.F64.EndsS
import Mathri.F64.EndsX
import Mathri.F64.Sign
import Mathri.Pow.F64.CR.AccCall
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.MagExact

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## Words -/

/-- The magnitude word of `x`. -/
def lgA (x : Binary64) : ℕ := ExecFloat.Binary.toNatBits x % 2 ^ 63

theorem lg_ax_toNat (x : Binary64) :
    (word64 x &&& 0x7fffffffffffffff#64).toNat = lgA x :=
  word64_abs_toNat x

theorem lg_abs_word (x : Binary64) :
    ofW64 (word64 x &&& 0x7fffffffffffffff#64) = ExecFloat.Binary.abs x := by
  unfold ofW64
  rw [lg_ax_toNat, lgA, ← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]

theorem lgA_lt {x : Binary64} (hx : Fin64 x) : lgA x < 0x7ff0000000000000 := by
  have := (fin_iff_word64 x).1 hx
  unfold lgA
  omega

/-- The magnitude of a finite `x` is the grid point of twice its magnitude word. -/
theorem lg_abs_g54 {x : Binary64} (hx : Fin64 x) : |val x| = g54 (2 * lgA x) := by
  rw [← (val_word_g54 (lgA_lt hx)).2, lgA, ← toNatBits_abs64,
    ExecFloat.Binary.ofNatBits_toNatBits, val_abs hx]

/-- Comparing magnitudes on the words. -/
theorem lg_word_le_abs {x : Binary64} (hx : Fin64 x) {w : ℕ} (hw : w < 0x7ff0000000000000)
    {c : ℝ} (hc : val (ExecFloat.Binary.ofNatBits w : Binary64) = c) :
    w ≤ lgA x ↔ c ≤ |val x| := by
  rw [lg_abs_g54 hx, ← hc, (val_word_g54 hw).2, g54_strictMono.le_iff_le]
  omega

private theorem val_c {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary64) = (q : ℝ) :=
  of_decodes h

private theorem half_word : Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = 1 / 2 := by
  obtain ⟨f, v⟩ := val_c (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem mhalf_word : Fin64 (ExecFloat.Binary.ofNatBits 0xbfe0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0xbfe0000000000000 : Binary64) = -(1 / 2) := by
  obtain ⟨f, v⟩ := val_c (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem lg_c52 : Fin64 (f64w 0x4330000000000000) ∧ val (f64w 0x4330000000000000) = 2 ^ 52 := by
  obtain ⟨f, v⟩ := val_c (w := 0x4330000000000000) (q := 2 ^ 52) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-! ## `t = x - round x` -/

/-- **The fraction**: for `0 ≤ y < 2^52`, `RN(y + 2^52) - 2^52 - y = n - y` exactly, `n` an
integer within `1/2` of `y`. -/
theorem lgTv_spec {ax : BitVec 64} (fy : Fin64 (ofW64 ax)) (y0 : 0 ≤ val (ofW64 ax))
    (y52 : val (ofW64 ax) < 2 ^ 52) :
    Fin64 (lgTv ax) ∧ ∃ n : ℤ, val (lgTv ax) = n - val (ofW64 ax) ∧
      |(n : ℝ) - val (ofW64 ax)| ≤ 1 / 2 := by
  set a := ofW64 ax with ha
  set y := val a with hy
  obtain ⟨fc, vc⟩ := lg_c52
  set c := f64w 0x4330000000000000 with hc
  have big : ∀ q : ℝ, |q| ≤ 2 ^ 54 → |q| ≤ 2 ^ (1023 : ℤ) := fun q h => by
    refine h.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e54 : (2 : ℝ) ^ 54 = 4 * 2 ^ 52 := by norm_num
  have e53 : (2 : ℝ) ^ 53 = 2 * 2 ^ 52 := by norm_num
  have p52 : (18 : ℝ) ≤ 2 ^ 52 := by norm_num
  set w : ℝ := y + 2 ^ 52 with hw
  have fs : Fin64 (a + c) := add_fin fy fc (big _ (by
    rw [← hy, vc, ← hw, abs_of_nonneg (by linarith only [hw, y0, p52])]
    linarith only [hw, y52, e54, p52]))
  have vs : val (a + c) = Model.roundAt fmt w := by rw [add_val fs, ← hy, vc]
  have hn0 : |((round w : ℤ) : ℝ) - w| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round w
  have hrw : |(round w : ℤ)| ≤ 2 ^ 53 := by
    have h := abs_le.1 hn0
    have h1 : ((round w : ℤ) : ℝ) < 2 ^ 53 + 1 := by linarith only [h.2, hw, y52, e53]
    have h2 : (0 : ℝ) < ((round w : ℤ) : ℝ) := by linarith only [h.1, hw, y0, p52]
    have h1' : (round w : ℤ) < 2 ^ 53 + 1 := by exact_mod_cast h1
    have h2' : (0 : ℤ) < round w := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hg : OnGrid ((round w : ℤ) : ℝ) := by
    have := onGrid_of_int_le (round w) 0 hrw (by norm_num)
    simpa using this
  have near : |val (a + c) - w| ≤ 1 / 2 := by rw [vs]; exact (round_nearest hg w).trans hn0
  -- the sum is an integer
  have sbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (a + c)| := by
    have two : OnGrid ((2 : ℝ) ^ 52) := by
      have := onGrid_of_int_le 1 52 (by norm_num) (by norm_num)
      simpa using this
    have h : (2 : ℝ) ^ 52 ≤ val (a + c) := by
      rw [vs, ← roundAt_of_onGrid two]
      exact Model.roundAt_mono fmt (by linarith only [hw, y0])
    rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
    exact h.trans (le_abs_self _)
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fs) 52 sbig
  have em : val (a + c) = m := by rw [hm]; norm_num
  set n : ℤ := m - 2 ^ 52 with hn
  have en : (n : ℝ) = val (a + c) - 2 ^ 52 := by rw [hn, em]; push_cast; ring
  have hny : |(n : ℝ) - y| ≤ 1 / 2 := by
    have e : (n : ℝ) - y = val (a + c) - w := by rw [en, hw]; ring
    rw [e]; exact near
  have hnb : |n| ≤ 2 ^ 53 := by
    have h := abs_le.1 hny
    have h1 : (n : ℝ) < 2 ^ 53 := by linarith only [h.2, y52, e53, p52]
    have h2 : (-1 : ℝ) < n := by linarith only [h.1, y0]
    have h1' : n < 2 ^ 53 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have gn : OnGrid (n : ℝ) := by
    have := onGrid_of_int_le n 0 hnb (by norm_num)
    simpa using this
  have fd : Fin64 (a + c - c) := sub_fin fs fc (big _ (by
    rw [vc, ← en]
    have h : |(n : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hnb
    exact h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have vd : val (a + c - c) = n := by
    rw [sub_exact fd (by rw [vc, ← en]; exact gn), vc, ← en]
  -- the difference with `y`
  obtain ⟨-, vd'⟩ := Mathri.Tgamma.sub_rint_exact fy fd vd (by rw [← hy, abs_sub_comm]; exact hny)
  have gd : OnGrid (y - n) := by rw [hy, ← vd']; exact onGrid_val (by
    exact (Mathri.Tgamma.sub_rint_exact fy fd vd (by rw [← hy, abs_sub_comm]; exact hny)).1)
  have gd' : OnGrid ((n : ℝ) - y) := by
    have := onGrid_neg gd
    rwa [neg_sub] at this
  have ft : Fin64 (a + c - c - a) := sub_fin fd fy (big _ (by
    rw [vd, ← hy]
    exact hny.trans (by norm_num)))
  have vt : val (a + c - c - a) = n - y := by
    rw [sub_exact ft (by rw [vd, ← hy]; exact gd'), vd, ← hy]
  exact ⟨ft, n, vt, hny⟩

/-- A word's magnitude has the value of its absolute value. -/
private theorem abs_bits (v : Binary64) :
    (word64 v &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs v) := by
  rw [lg_ax_toNat, lgA, toNatBits_abs64]

/-- The word of a value `±1/2` of the magnitude. -/
private theorem half_iff {t : Binary64} (ft : Fin64 t) :
    word64 t &&& 0x7fffffffffffffff#64 = 0x3fe0000000000000#64 ↔ |val t| = 1 / 2 := by
  have h63 : lgA t < 0x7ff0000000000000 := lgA_lt ft
  rw [← BitVec.toNat_inj, lg_ax_toNat,
    show (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 from rfl, lg_abs_g54 ft,
    ← half_word.2, (val_word_g54 (k := 0x3fe0000000000000) (by norm_num)).2,
    g54_strictMono.injective.eq_iff]
  omega

/-- **The word of `t`** for a finite non-integer `x ≤ -1/2` with `|x| < 2^52`: it is
`x - round x` exactly, at least `2^-53` in magnitude. -/
private theorem lgWt_spec {x : Binary64} (hx : Fin64 x) (hn : val x ≤ -1 / 2)
    (h52 : -val x < 2 ^ 52) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) :
    Fin64 (ofW64 (lgWt (word64 x &&& 0x7fffffffffffffff#64))) ∧
      val (ofW64 (lgWt (word64 x &&& 0x7fffffffffffffff#64))) = val x - round (val x) ∧
      1 / 2 ^ 53 ≤ |val x - round (val x)| ∧ |val x - round (val x)| ≤ 1 / 2 := by
  set ax := word64 x &&& 0x7fffffffffffffff#64 with hax
  have ea : ofW64 ax = ExecFloat.Binary.abs x := lg_abs_word x
  have fy : Fin64 (ofW64 ax) := by rw [ea]; exact abs_fin hx
  have vy : val (ofW64 ax) = -val x := by
    rw [ea, val_abs hx, abs_of_neg (by linarith only [hn])]
  obtain ⟨ft, n, vt, hb⟩ := lgTv_spec fy (by rw [vy]; linarith only [hn]) (by rw [vy]; exact h52)
  rw [vy] at vt hb
  have vt' : val (lgTv ax) = val x + n := by rw [vt]; ring
  have hb' : |val x + n| ≤ 1 / 2 := by
    have e : val x + n = (n : ℝ) - -val x := by ring
    rw [e]; exact hb
  -- `x` is not an integer
  have t0 : val x + n ≠ 0 := by
    intro h
    have e : val x = -(n : ℝ) := by linarith only [h]
    have n0 : 0 ≤ n := by
      have : (0 : ℝ) < n := by linarith only [e, hn]
      have : 0 < n := by exact_mod_cast this
      omega
    have h3 : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg n0
    exact hreg n.toNat (by rw [h3]; exact e)
  -- and a multiple of `2^-53`
  have low : 1 / 2 ^ 53 ≤ |val x + n| := by
    have hbig : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
      rw [abs_of_neg (by linarith only [hn])]
      norm_num; linarith only [hn]
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) (-1) hbig
    rw [show (-1 : ℤ) - 52 = -53 by norm_num, zpow_neg] at hm
    have e53 : (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 := by norm_num
    rw [e53, ← div_eq_mul_inv] at hm
    have e : val x + n = ((m + n * 2 ^ 53 : ℤ) : ℝ) / 2 ^ 53 := by
      rw [hm]; push_cast; field_simp
      norm_num [mul_comm]
    have ne : m + n * 2 ^ 53 ≠ 0 := by
      intro h; apply t0; rw [e, h, Int.cast_zero, zero_div]
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 53)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ne
  by_cases h : |val (lgTv ax)| = 1 / 2
  · have hw : lgWt ax = 0xbfe0000000000000#64 := by
      unfold lgWt
      rw [ite_eq_left ((half_iff ft).2 h)]
    have ex : val x - round (val x) = -(1 / 2) := by
      rw [vt'] at h
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with h | h
      · have e : val x = 1 / 2 + ((-n : ℤ) : ℝ) := by push_cast; linarith only [h]
        have r : round (val x) = 1 - n := by
          rw [e, round_add_intCast, show round (1 / 2 : ℝ) = 1 by norm_num [round_eq]]; ring
        rw [r]; push_cast; linarith only [h]
      · have e : val x = -(1 / 2) + ((-n : ℤ) : ℝ) := by push_cast; linarith only [h]
        have r : round (val x) = -n := by
          rw [e, round_add_intCast, show round (-(1 / 2) : ℝ) = 0 by norm_num [round_eq]]; ring
        rw [r]; push_cast; linarith only [h]
    have ev : ofW64 (lgWt ax) =
        (ExecFloat.Binary.ofNatBits 0xbfe0000000000000 : Binary64) := by rw [hw]; rfl
    rw [ev, ex, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact ⟨mhalf_word.1, mhalf_word.2, by norm_num, le_rfl⟩
  · have hw : lgWt ax = word64 (lgTv ax) := by
      unfold lgWt
      rw [ite_eq_right (fun e => h ((half_iff ft).1 e))]
    have ev : ofW64 (lgWt ax) = lgTv ax := by
      rw [hw]
      unfold ofW64
      rw [word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    have lt : |val x + n| < 1 / 2 := lt_of_le_of_ne hb' (by rw [← vt']; exact h)
    have er : round (val x) = -n := by
      have e : val x = (val x + n) + ((-n : ℤ) : ℝ) := by push_cast; ring
      rw [e, round_add_intCast]
      have z : round (val x + n) = 0 := by
        rw [round_eq, Int.floor_eq_iff]
        have b := abs_lt.1 lt
        constructor <;> push_cast <;> linarith only [b.1, b.2]
      rw [z, zero_add]
    have ex : val x - round (val x) = val x + n := by rw [er]; push_cast; ring
    rw [ev, ex]
    exact ⟨ft, vt', low, hb'⟩

/-! ## The accurate path's inputs -/

theorem word_toNat (w : ℕ) (hw : w < 2 ^ 64) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
  bits_lt64 w hw

private theorem wval_mod (w : ℕ) : wval w = wval (w % 2 ^ 63) := by
  have : wME w = (decide (2 ^ 63 ≤ w), (wME (w % 2 ^ 63)).2) := by
    unfold wME
    dsimp only
    rw [show w % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 by omega,
      show w % 2 ^ 63 / 2 ^ 52 % 2048 = w / 2 ^ 52 % 2048 by omega]
  unfold wval
  rw [this]

private theorem wval_abs_wsval (w : ℕ) : wval (w % 2 ^ 63) = |wsval w| := by
  rw [← wval_mod]
  have h0 : 0 ≤ wval w := by unfold wval; positivity
  unfold wsval
  split_ifs
  · rw [neg_one_mul, abs_neg, abs_of_nonneg h0]
  · rw [one_mul, abs_of_nonneg h0]

/-- The words of the accurate path meet its obligations. -/
theorem lg_words {x : Binary64} (hx : Fin64 x) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) :
    let ax := word64 x &&& 0x7fffffffffffffff#64
    LgIn (word64 x).toNat (lgR ax).toNat (lgWt ax).toNat (pcWW ax).toNat
      (pcWW (lgWt ax &&& 0x7fffffffffffffff#64)).toNat := by
  intro ax
  have hw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := word64_toNat x
  have hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = lgA x := rfl
  have h64 : ExecFloat.Binary.toNatBits x < 2 ^ 64 := by rw [← hw]; exact BitVec.isLt _
  have x0 : val x ≠ 0 := by simpa using hreg 0
  have eax : ofW64 (BitVec.ofNat 64 (lgA x)) = ExecFloat.Binary.abs x := by
    unfold ofW64
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := lgA_lt hx; omega), lgA,
      ← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]
  have ofa : (ExecFloat.Binary.ofNatBits (lgA x) : Binary64) = ExecFloat.Binary.abs x := by
    rw [lgA, ← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]
  -- the facts on the reflection path
  have refl : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → 0x3fe0000000000000 ≤ lgA x →
      lgA x < 0x4330000000000000 → _ := fun hs hh h52 => by
    have v0 : val x ≤ 0 := (val_word_sign x hx).2.1 hs
    have hhalf : 1 / 2 ≤ |val x| := (lg_word_le_abs hx (by norm_num) half_word.2).1 hh
    have vn : val x ≤ -1 / 2 := by
      rw [abs_of_nonpos v0] at hhalf; linarith only [hhalf]
    have v52 : -val x < 2 ^ 52 := by
      have v : val (ExecFloat.Binary.ofNatBits 0x4330000000000000 : Binary64) = 2 ^ 52 := lg_c52.2
      have h := not_le.2 h52
      rw [lg_word_le_abs hx (by norm_num) v, abs_of_nonpos v0] at h
      exact not_le.1 h
    exact lgWt_spec hx vn v52 hreg
  refine ⟨BitVec.isLt _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw, hA]
    refine Nat.pos_of_ne_zero fun h => x0 ?_
    have e := lg_abs_g54 hx
    rw [h] at e
    exact abs_eq_zero.1 (e.trans (by unfold g54; norm_num))
  · rw [hw, hA]; exact lgA_lt hx
  · rw [hw, hA, pcWW_toNat]
    unfold ax
    rw [lg_abs_word, ofa]
  · rw [hw, hA]
    intro hs hh hz
    have h52 : lgA x < 0x4330000000000000 := by
      by_contra h
      have v0 : val x ≤ 0 := (val_word_sign x hx).2.1 hs
      have big : (2 : ℝ) ^ 52 ≤ |val x| :=
        (lg_word_le_abs hx (by norm_num) lg_c52.2).1 (not_lt.1 h)
      obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) 52
        (by rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]; exact big)
      have em : val x = m := by rw [hm]; norm_num
      have m0 : m ≤ 0 := by exact_mod_cast em ▸ v0
      have e : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -m by omega)
      exact hreg (-m).toNat (by rw [e, neg_neg]; exact em)
    obtain ⟨ft, vt, tlow, thalf⟩ := refl hs hh h52
    set wt := lgWt ax with hwtd
    have hwt : ExecFloat.Binary.toNatBits (ofW64 wt) = wt.toNat :=
      word_toNat _ wt.isLt
    have ht63 : wt.toNat % 2 ^ 63 = lgA (ofW64 wt) := by rw [lgA, hwt]
    have tabs : |val (ofW64 wt)| = |val x - round (val x)| := by rw [vt]
    refine ⟨wt.isLt, ?_, ?_, h52, ?_⟩
    · rw [ht63]
      refine Nat.pos_of_ne_zero fun h => ?_
      have e := lg_abs_g54 ft
      rw [h, tabs] at e
      have z : g54 (2 * 0) = 0 := by unfold g54; norm_num
      rw [z] at e
      linarith only [e, tlow, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
    · rw [ht63]
      have h := (val_word_g54 (k := 0x3fe0000000000000) (by norm_num)).2
      rw [half_word.2] at h
      have t := thalf
      rw [← tabs, h, lg_abs_g54 ft, g54_strictMono.le_iff_le] at t
      omega
    · rw [pcWW_toNat]
      congr 1
      unfold ofW64
      rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
  · rw [hw, hA]
    intro h32
    have e : (lgR ax).toNat = ExecFloat.Binary.toNatBits
        (f64w 0x3ff0000000000000 / (ExecFloat.Binary.ofNatBits (lgA x) : Binary64)) := by
      have big : ¬ ax.toNat < 0x3ff0000000000000 := by
        have : ax.toNat = lgA x := by
          unfold ax
          rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, hw]
          rfl
        rw [this]; omega
      unfold lgR
      rw [ite_eq_right big]
      unfold ax
      rw [word64_toNat, lg_abs_word, ofa]
    rw [e]
    obtain ⟨fo, vo⟩ := val_c (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    have o1 : val (f64w 0x3ff0000000000000) = 1 := by
      show val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1
      rw [vo]; norm_num
    exact lgSeed_spec fo o1 h32 (lgA_lt hx)

/-- **The accurate path names the cell** of the 54-bit grid holding `|log |Γ(x)||`. -/
theorem lg_cell (pool : ℕ → Binary32) {x : Binary64} (hx : Fin64 x)
    (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) (h1 : val x ≠ 1) (h2 : val x ≠ 2)
    (ht : val x ≤ Mathri.TMD.lgammaTop) :
    ∃ n : ℕ, lgCellBody.evalP pool (.cons x .nil) =
        (ow (if decide (lgam (val x) < 0) then 1 else 0), (ow n, ())) ∧
      g54 n < |lgam (val x)| ∧ |lgam (val x)| < g54 (n + 1) ∧
      n / 2 + 1 ≤ 0x7fefffffffffffff := by
  set L := lgam (val x) with hL
  have low : 1 / 2 ^ 60 ≤ |L| := lg_low hx hreg h1 h2
  have top : |L| < max64 := lg_lt_max hx hreg ht
  have htmd : ∀ n : ℕ, |L| / 2 ^ 122 < abs (g54 n - |L|) :=
    fun n => Mathri.TMD.lgamma_tmd x hx hreg h1 h2 ht n
  have L0 : 0 < |L| := lt_of_lt_of_le (by positivity) low
  have hin := lg_words hx hreg
  dsimp only at hin
  rw [lgCellBody_eval pool x hin]
  set ax := word64 x &&& 0x7fffffffffffffff#64 with hax
  set w := (word64 x).toNat with hwd
  have hw : w = ExecFloat.Binary.toNatBits x := word64_toNat x
  have hA : w % 2 ^ 63 = lgA x := by rw [hw]; rfl
  have xs : val x = wsval w := by rw [hw]; exact val_wsval hx
  set r := (lgR ax).toNat with hr
  set wt := (lgWt ax).toNat with hwt
  -- the engine's bound
  have hzero := fun y hy v hv => zEval_spec (wx := w) y hy v hv
  have hV : |((lgVx (word64 x)).1 : ℝ) * 2 ^ ((lgVx (word64 x)).2 : ℤ) / 2 ^ 192 - L| ≤
      |L| / 2 ^ 124 := by
    have h := lgL_spec (ln := lgLn Mathri.Pow.F64.CR.AccData.D)
      (fun u u0 u1 => (lgData.ln u u0 u1).2) (wx := w) (wt := wt) (wy := w % 2 ^ 63)
      (ρx := lgRho (w % 2 ^ 63) r) (ρy := lgRho (w % 2 ^ 63) r) hzero (val x) xs
      (by rw [hA]; exact lgA_lt hx) hreg h1 h2 ?_ ?_ ?_ ?_
    · exact h
    · intro hn
      have v52 : -val x < 2 ^ 52 := by
        by_contra h
        have big : (2 : ℝ) ^ (52 : ℤ) ≤ |val x| := by
          rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num, abs_of_nonpos (by linarith only [hn])]
          exact not_lt.1 h
        obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) 52 big
        have em : val x = m := by rw [hm]; norm_num
        have m0 : m ≤ 0 := by
          have : val x ≤ 0 := by linarith only [hn]
          exact_mod_cast em ▸ this
        have e : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -m by omega)
        exact hreg (-m).toNat (by rw [e, neg_neg]; exact em)
      obtain ⟨ft, vt, tlow, thalf⟩ := lgWt_spec hx hn v52 hreg
      rw [← hax] at ft vt
      have hwt' : ExecFloat.Binary.toNatBits (ofW64 (lgWt ax)) = wt := word_toNat _ (lgWt ax).isLt
      have ws : wsval wt = val x - round (val x) := by
        rw [← vt, val_wsval ft, hwt']
      refine ⟨?_, ?_, ?_⟩
      · rw [← ws]
        refine (wFix_spec wt).2 ?_
        rw [ws]
        exact le_trans (by norm_num) tlow
      · have := lgA_lt ft
        rwa [lgA, hwt'] at this
      · rw [wval_abs_wsval, ws]
    · intro h32
      refine ⟨by rw [hA]; exact lgA_lt hx, ?_⟩
      have e := wval_abs_wsval w
      rw [← xs] at e
      unfold wsval
      have e2 : wval (w % 2 ^ 63) = -val x := by
        rw [e, abs_of_nonpos (by linarith only [h32])]
      rw [show (wME (w % 2 ^ 63)).1 = decide (2 ^ 63 ≤ w % 2 ^ 63) from rfl,
        decide_eq_false (by omega), ite_eq_right Bool.false_ne_true, one_mul, e2]
    all_goals
      intro h32
      have big : 32 ≤ |val x| := by
        first
          | exact h32.trans (le_abs_self _)
          | rw [abs_of_nonpos (by linarith only [h32])]; linarith only [h32]
      have v32 : val (ExecFloat.Binary.ofNatBits 0x4040000000000000 : Binary64) = 32 := by
        obtain ⟨-, v⟩ := val_c (w := 0x4040000000000000) (q := 32) (by decide +kernel)
        rw [v]; norm_num
      have a32 := (lg_word_le_abs hx (by norm_num) v32).2 big
      rw [← hA] at a32
      have h := (hin.stir a32).2
      have em : ∀ v : ℕ, (wME v).2.1 = wM (v % 2 ^ 63) := fun v => by
        unfold wME wM
        dsimp only
        rw [show v % 2 ^ 63 % 2 ^ 52 = v % 2 ^ 52 by omega,
          show v % 2 ^ 63 / 2 ^ 52 = v / 2 ^ 52 % 2048 by omega]
      rw [em]
      try rw [Nat.mod_mod]
      have h' := (Int.cast_le (R := ℝ)).2 h
      rw [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        Int.cast_pow, Int.cast_pow, Int.cast_ofNat] at h'
      exact h'
  have hE : (lgVx (word64 x)).2 ≠ 0 → 2 ^ 124 ≤ (lgVx (word64 x)).1.natAbs := by
    intro hE
    have key : (lgVx (word64 x)).2 = ((wME w).2.2).toNat ∧ 32 * 2 ^ 192 ≤ wFix w := by
      revert hE
      unfold lgVx lgV lgL stirV
      rw [← hax, ← hwd]
      dsimp only
      split
      · exact fun h => absurd rfl h
      split_ifs <;> intro h <;> first
        | exact absurd rfl h
        | exact ⟨rfl, by assumption⟩
    obtain ⟨eE, big⟩ := key
    have e0 : 0 < (wME w).2.2 := by omega
    -- `|x| = M·2^E` with `M ≥ 2^52`, and `x ≥ 32`
    have hM : 2 ^ 52 ≤ (wME w).2.1 := by
      unfold wME at e0 ⊢
      dsimp only at e0 ⊢
      split_ifs with h
      · rw [h] at e0; norm_num at e0
      · omega
    have x32 : 32 ≤ val x := by
      have s := (wFix_spec w).2
      rw [← xs] at s
      have big' : (32 : ℝ) * 2 ^ 192 ≤ (wFix w : ℝ) := by exact_mod_cast big
      have a := (wFix_spec w).1
      rw [← xs] at a
      have b := (abs_le.1 a).2
      by_contra h
      have c := mul_lt_mul_of_pos_left (not_le.1 h) (show (0 : ℝ) < 2 ^ 192 by positivity)
      by_cases t : (1 : ℝ) / 2 ^ 139 ≤ |val x|
      · rw [s t] at big'; linarith only [big', c]
      · have u := (abs_lt.1 (not_le.1 t)).2
        have d := mul_lt_mul_of_pos_left u (show (0 : ℝ) < 2 ^ 192 by positivity)
        have n1 : (2 : ℝ) ^ 192 * (1 / 2 ^ 139) = 2 ^ 53 := by norm_num
        have n2 : (2 : ℝ) ^ 53 + 1 < 32 * 2 ^ 192 := by norm_num
        linarith only [big', b, d, n1, n2]
    have av : |val x| = ((wME w).2.1 : ℝ) * 2 ^ (wME w).2.2 := by
      rw [xs, ← wval_abs_wsval, ← wval_mod]
      rfl
    rw [abs_of_nonneg (by linarith only [x32])] at av
    have Lx : val x ≤ L := by rw [hL]; exact lgam_ge_self x32
    set V := (lgVx (word64 x)).1 with hVd
    set E := (lgVx (word64 x)).2 with hEd
    have eEz : ((E : ℕ) : ℤ) = (wME w).2.2 := by rw [eE]; exact Int.toNat_of_nonneg e0.le
    rw [eEz] at hV
    have z : (0 : ℝ) < 2 ^ (wME w).2.2 := zpow_pos (by norm_num) _
    have Lp : 0 < L := by linarith only [x32, Lx]
    rw [abs_of_pos Lp] at hV
    have h := (abs_le.1 hV).1
    have small : L / 2 ^ 124 ≤ L / 2 := div_le_div_of_nonneg_left Lp.le two_pos (by norm_num)
    have m52 : (2 : ℝ) ^ 52 ≤ ((wME w).2.1 : ℝ) := by exact_mod_cast hM
    have h1 := mul_le_mul_of_nonneg_right m52 z.le
    have h2 : (2 : ℝ) ^ 52 * 2 ^ (wME w).2.2 / 2 ≤ (V : ℝ) * 2 ^ (wME w).2.2 / 2 ^ 192 := by
      linarith only [h, small, h1, av, Lx]
    have h3 : (2 : ℝ) ^ 243 ≤ (V : ℝ) := by
      rw [le_div_iff₀ (by positivity)] at h2
      refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h2) z
      rw [show (2 : ℝ) ^ 243 = 2 ^ 52 / 2 * 2 ^ 192 by norm_num]
      ring
    have h4 : (2 : ℝ) ^ 124 ≤ (V : ℝ) :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h3
    have h5 : (2 : ℤ) ^ 124 ≤ V := by exact_mod_cast h4
    omega
  set V := (lgVx (word64 x)).1 with hVd
  set E := (lgVx (word64 x)).2 with hEd
  have hn := lgOut_ne_und hV htmd low hE
  obtain ⟨hc, hi⟩ := lgOut_spec hV htmd hn
  have lt : |L| < 2 ^ 1024 := by
    refine top.trans ?_
    rw [max64_def]
    exact sub_lt_self _ (by positivity)
  obtain ⟨c1, c2⟩ := hc lt
  have hnM : lgOut V E < 2 * 0x7fefffffffffffff := by
    rw [← g54_max] at top
    exact g54_strictMono.lt_iff_lt.1 (c1.trans top)
  have sgn : V < 0 ↔ L < 0 := by
    have small : |L| / 2 ^ 124 < |L| := div_lt_self L0 (by norm_num)
    have h := abs_lt.1 (hV.trans_lt small)
    have z : (0 : ℝ) < 2 ^ (E : ℤ) / 2 ^ 192 := by positivity
    have e : (V : ℝ) * 2 ^ (E : ℤ) / 2 ^ 192 = V * (2 ^ (E : ℤ) / 2 ^ 192) := by ring
    rw [e] at h
    constructor
    · intro v
      have : (V : ℝ) * (2 ^ (E : ℤ) / 2 ^ 192) < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast v) z
      by_contra l
      rw [abs_of_nonneg (not_lt.1 l)] at h
      linarith only [h.1, this]
    · intro l
      by_contra v
      have : 0 ≤ (V : ℝ) * (2 ^ (E : ℤ) / 2 ^ 192) :=
        mul_nonneg (by exact_mod_cast not_lt.1 v) z.le
      rw [abs_of_neg l] at h
      linarith only [h.2, this]
  refine ⟨lgOut V E, ?_, c1, c2, by omega⟩
  rw [decide_eq_decide.2 sgn]

/-! ## The accurate path's results -/

/-- The word of the binary64 `k` below `+∞` with the sign `b`. -/
private theorem val_word_sgn (b : Bool) {k : ℕ} (hk : k < 0x7ff0000000000000) :
    Fin64 (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + k) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + k) : Binary64) =
        (if b then -1 else 1) * g54 (2 * k) := by
  obtain ⟨f, v⟩ := val_word_g54 hk
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul]
    exact ⟨f, v⟩
  · simp only [↓reduceIte]
    obtain ⟨n1, n2⟩ := neg_word (w := 2 ^ 63 + k) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at n1 n2
    have f' := n1.2 f
    exact ⟨f', by rw [n2 f', v, neg_one_mul]⟩

-- The calls below take the body as a variable: `simp` must not unfold the accurate program.
private theorem cr_call (B : Exp [.f64] LgOutTy) (pool : ℕ → Binary32) (x : Binary64)
    (sg n : BitVec 64) (h : B.evalP pool (.cons x .nil) = (sg, (n, ()))) :
    (Exp.unpack (names := ["sg", "n"])
        (.call (ps := [.f64]) (params := ["x"]) "lgamma_cell" .cold B (.tcons (v# 0) .tnil))
        (.ofBits64 (.or (.shr (.iadd (v# 0) (.word 1#64)) 1) (.shl (v# 1) 63)))).evalP pool
        (.cons x .nil) =
      (ExecFloat.Binary.ofNatBits ((n + 1#64) >>> 1 ||| sg <<< 63).toNat : Binary64) := by
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux]
  rw [h]

private theorem in_call (B : Exp [.f64] LgOutTy) (x : Binary64)
    (sg n : BitVec 64)
    (h : B.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (sg, (n, ()))) :
    (Exp.unpack (names := ["sg", "n"])
        (.call (ps := [.f64]) (params := ["x"]) "lgamma_cell" .cold B (.tcons (v# 0) .tnil))
        (.let_ "sb" (.shl (v# 1) 63) cellInIR)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil) =
      (ExecFloat.Binary.ofNatBits (cellInW (sg <<< 63) n).1.toNat,
        ExecFloat.Binary.ofNatBits (cellInW (sg <<< 63) n).2.toNat, ()) := by
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  exact cellInIR_eval (sg <<< 63) n _

/-- **`_cr`'s accurate path** rounds `log |Γ(x)|` to nearest. -/
theorem lgCrAcc_spec {x : Binary64} (hx : Fin64 x) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ))
    (h1 : val x ≠ 1) (h2 : val x ≠ 2) (ht : val x ≤ Mathri.TMD.lgammaTop) :
    Fin64 (lgCrAccM x) ∧ val (lgCrAccM x) = Model.roundAt fmt (lgam (val x)) := by
  set L := lgam (val x) with hL
  obtain ⟨n, ec, c1, c2, hn⟩ := lg_cell (fun w => ExecFloat.Binary.ofNatBits w) hx hreg h1 h2 ht
  rw [← hL] at ec c1 c2
  set b : Bool := decide (L < 0) with hb
  have esg : (if b then 1 else 0 : ℕ) = if decide (L < 0) then 1 else 0 := by rw [hb]
  have word : lgCrAccM x =
      ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + (n + 1) / 2) := by
    have e : lgCrAccM x = ExecFloat.Binary.ofNatBits
        ((ow n + 1#64) >>> 1 ||| ow (if b then 1 else 0) <<< 63).toNat := by
      rw [← esg] at ec
      unfold lgCrAccM lgCrAcc lgCellCall
      exact cr_call lgCellBody _ x _ _ ec
    rw [e]
    congr 1
    have o1 : (ow n + 1#64) >>> 1 = ow ((n + 1) / 2) := by
      rw [show (1#64 : BitVec 64) = ow 1 from rfl, Mathri.IR.Lin.ow_add,
        Mathri.IR.Lin.ow_shr (by omega)]
      rfl
    have o2 : ow (if b then 1 else 0) <<< 63 = ow (if b then 2 ^ 63 else 0) := by
      cases b <;> rfl
    rw [o1, o2, BitVec.toNat_or, ow_toNat (by omega), ow_toNat (by split_ifs <;> omega)]
    cases b
    · simp
    · simp only [↓reduceIte]
      have k := Nat.two_pow_add_eq_or_of_lt (show (n + 1) / 2 < 2 ^ 63 by omega) 1
      rw [Nat.mul_one] at k
      rw [Nat.or_comm]
      exact k.symm
  obtain ⟨f, v⟩ := val_word_sgn b (k := (n + 1) / 2) (by omega)
  rw [word]
  refine ⟨f, ?_⟩
  have sel : g54 (2 * ((n + 1) / 2)) = g54 (cellSel .nearest n) := by
    rw [show cellSel .nearest n = n + n % 2 from rfl]
    congr 1; omega
  rw [v, sel]
  by_cases neg : L < 0
  · have bt : b = true := by rw [hb]; exact decide_eq_true neg
    rw [abs_of_neg neg] at c1 c2
    have r := roundAt_cell .nearest n c1 c2
    rw [Model.roundAt_neg_nearest] at r
    rw [bt, ite_eq_left rfl]
    linarith only [r]
  · have bf : b = false := by rw [hb]; exact decide_eq_false neg
    rw [abs_of_nonneg (not_lt.1 neg)] at c1 c2
    rw [bf, ite_eq_right Bool.false_ne_true, one_mul, roundAt_cell .nearest n c1 c2]

/-! ### The ends of the cell, up to the largest binary64 -/

private theorem enclX_of_strict {lo hi : Binary64} {v : ℝ} (E : Encl lo hi v) (fl : Fin64 lo)
    (fh : Fin64 hi) (h1 : val lo < v) (h2 : v < val hi)
    (z1 : 0 < v → val lo = 0 → signBit lo = false)
    (z2 : v < 0 → val hi = 0 → signBit hi = true) : EnclX lo hi v :=
  ⟨E, fun _ z fz ev => E.2.2 z fz (.inr ⟨fl, by rw [ev]; exact h1⟩)
    (.inr ⟨fh, by rw [ev]; exact h2⟩) |>.elim, fun h _ e => z1 h e, fun h _ e => z2 h e⟩

private theorem enclX_pos {k : ℕ} (hk : k + 1 < 0x7ff0000000000000) {v : ℝ}
    (h1 : g54 (2 * k) < v) (h2 : v < g54 (2 * k + 2)) :
    EnclX (ExecFloat.Binary.ofNatBits k : Binary64) (ExecFloat.Binary.ofNatBits (k + 1)) v := by
  obtain ⟨fl, vl⟩ := val_word_g54 (k := k) (by omega)
  obtain ⟨fh, vh⟩ := val_word_g54 (k := k + 1) hk
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at vh
  have bl := bits_lt64 k (by omega)
  have bh := bits_lt64 (k + 1) (by omega)
  have g0 : 0 ≤ g54 (2 * k) := by unfold g54; split_ifs <;> positivity
  have E : Encl (ExecFloat.Binary.ofNatBits k : Binary64) (ExecFloat.Binary.ofNatBits (k + 1))
      v := by
    refine ⟨.inr ⟨fl, by rw [vl]; exact h1.le⟩, .inr ⟨fh, by rw [vh]; exact h2.le⟩,
      fun z fz hl hg => ?_⟩
    rcases hl with hl | ⟨-, hl⟩
    · have := congrArg ExecFloat.Binary.toNatBits hl
      rw [bl, show ExecFloat.Binary.toNatBits ninf = 0xfff0000000000000 from
        bits_lt64 _ (by norm_num)] at this
      omega
    rcases hg with hg | ⟨-, hg⟩
    · have := congrArg ExecFloat.Binary.toNatBits hg
      rw [bh, show ExecFloat.Binary.toNatBits pinf = 0x7ff0000000000000 from
        bits_lt64 _ (by norm_num)] at this
      omega
    have hz := toNatBits_lt64 z
    by_cases zs : ExecFloat.Binary.toNatBits z < 2 ^ 63
    · have a1 := word_lt_of_val fl fz (by rw [bl]; omega) zs hl
      have a2 := word_lt_of_val fz fh zs (by rw [bh]; omega) hg
      rw [bl] at a1
      rw [bh] at a2
      omega
    · have := (val_word_sign z fz).2.1 (by omega)
      linarith only [this, hl, vl, g0]
  refine enclX_of_strict E fl fh (by rw [vl]; exact h1) (by rw [vh]; exact h2) (fun _ _ => ?_)
    (fun hv => absurd hv (by linarith only [h1, g0]))
  unfold signBit
  rw [bl]
  simp only [decide_eq_false_iff_not]
  omega

private theorem enclX_neg {k : ℕ} (hk : k + 1 < 0x7ff0000000000000) {v : ℝ}
    (h1 : g54 (2 * k) < -v) (h2 : -v < g54 (2 * k + 2)) :
    EnclX (ExecFloat.Binary.ofNatBits (2 ^ 63 + (k + 1)) : Binary64)
      (ExecFloat.Binary.ofNatBits (2 ^ 63 + k)) v := by
  have P := enclX_pos hk h1 h2
  obtain ⟨fl, vl⟩ := val_word_sgn true (k := k + 1) hk
  obtain ⟨fh, vh⟩ := val_word_sgn true (k := k) (by omega)
  simp only [↓reduceIte] at fl vl fh vh
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at vl
  have g0 : 0 ≤ g54 (2 * k) := by unfold g54; split_ifs <;> positivity
  have E := encl_neg_word (a := k) (b := k + 1) (by omega) (by omega) (v := v) P.1
  rw [show k + 1 + 2 ^ 63 = 2 ^ 63 + (k + 1) by ring, show k + 2 ^ 63 = 2 ^ 63 + k by ring] at E
  refine enclX_of_strict E fl fh (by rw [vl]; linarith only [h2]) (by rw [vh]; linarith only [h1])
    (fun hv => absurd hv (by linarith only [h1, g0])) (fun _ _ => ?_)
  have bh := bits_lt64 (2 ^ 63 + k) (by omega)
  unfold signBit
  rw [bh]
  simp only [decide_eq_true_eq]
  omega

/-- The end words by sign (`cellInW`). -/
private theorem cell_words (b : Bool) {n : ℕ} (hn : n / 2 + 1 < 0x7ff0000000000000) :
    (cellInW (ow (if b then 1 else 0) <<< 63) (ow n)).1.toNat =
        (if b then 2 ^ 63 + (n / 2 + 1) else n / 2) ∧
      (cellInW (ow (if b then 1 else 0) <<< 63) (ow n)).2.toNat =
        (if b then 2 ^ 63 + n / 2 else n / 2 + 1) := by
  have h1 : ow n >>> 1 = ow (n / 2) := by rw [Mathri.IR.Lin.ow_shr (by omega)]; rfl
  cases b
  · have e : cellInW (ow (if false = true then 1 else 0) <<< 63) (ow n) =
        (ow (n / 2) + ow 0 + ow 0, ow (n / 2) + (ow 1 - ow 0) + ow 0) := by
      simp only [cellInW]; rw [h1]; rfl
    rw [e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Mathri.IR.Lin.ow_sub (by omega) (by omega), Mathri.IR.Lin.ow_add, Mathri.IR.Lin.ow_add,
      Mathri.IR.Lin.ow_add, Mathri.IR.Lin.ow_add, ow_toNat (by omega), ow_toNat (by omega)]
    omega
  · have e : cellInW (ow (if true = true then 1 else 0) <<< 63) (ow n) =
        (ow (n / 2) + ow 1 + ow (2 ^ 63), ow (n / 2) + (ow 1 - ow 1) + ow (2 ^ 63)) := by
      simp only [cellInW]; rw [h1]; rfl
    rw [e]
    simp only [↓reduceIte]
    rw [Mathri.IR.Lin.ow_sub (by omega) (by omega), Mathri.IR.Lin.ow_add,
      Mathri.IR.Lin.ow_add, Mathri.IR.Lin.ow_add, Mathri.IR.Lin.ow_add, ow_toNat (by omega),
      ow_toNat (by omega)]
    omega

/-- **`_in`'s accurate path** encloses `log |Γ(x)|` strictly. -/
theorem lgInAcc_spec {x : Binary64} (hx : Fin64 x) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ))
    (h1 : val x ≠ 1) (h2 : val x ≠ 2) (ht : val x ≤ Mathri.TMD.lgammaTop) :
    lgInAcc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        ((lgInAccM x).1, (lgInAccM x).2, ()) ∧
      EnclX (lgInAccM x).1 (lgInAccM x).2 (lgam (val x)) := by
  set L := lgam (val x) with hL
  obtain ⟨n, ec, c1, c2, hn⟩ := lg_cell (fun w => ExecFloat.Binary.ofNatBits w) hx hreg h1 h2 ht
  rw [← hL] at ec c1 c2
  set b : Bool := decide (L < 0) with hb
  have esg : (if b then 1 else 0 : ℕ) = if decide (L < 0) then 1 else 0 := by rw [hb]
  set sg := ow (if b then 1 else 0) <<< 63 with hsg
  have word : lgInAcc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      (ExecFloat.Binary.ofNatBits (cellInW sg (ow n)).1.toNat,
        ExecFloat.Binary.ofNatBits (cellInW sg (ow n)).2.toNat, ()) := by
    rw [← esg] at ec
    unfold lgInAcc lgCellCall
    exact in_call lgCellBody x _ _ ec
  have m : lgInAccM x = (ExecFloat.Binary.ofNatBits (cellInW sg (ow n)).1.toNat,
      ExecFloat.Binary.ofNatBits (cellInW sg (ow n)).2.toNat) := by
    unfold lgInAccM
    rw [word]
  rw [m]
  refine ⟨word, ?_⟩
  obtain ⟨o1, -, o3⟩ := g54_order n
  obtain ⟨w1, w2⟩ := cell_words b (n := n) (by omega)
  rw [hsg, w1, w2]
  have e1 : n - n % 2 = 2 * (n / 2) := by omega
  rw [e1] at o1 o3
  by_cases neg : L < 0
  · have bt : b = true := by rw [hb]; exact decide_eq_true neg
    rw [abs_of_neg neg] at c1 c2
    rw [bt]
    simp only [↓reduceIte]
    exact enclX_neg (by omega) (by linarith only [o1, c1]) (by linarith only [o3, c2])
  · have bf : b = false := by rw [hb]; exact decide_eq_false neg
    rw [abs_of_nonneg (not_lt.1 neg)] at c1 c2
    rw [bf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact enclX_pos (by omega) (by linarith only [o1, c1]) (by linarith only [o3, c2])

end Mathri.Lgamma
