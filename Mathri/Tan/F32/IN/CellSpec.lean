/-
`tanf_in` on the CellPoly kernel (`Mathri.Tan.F32.IN.CellFn`) keeps `TanSpec32In` in every
rounding mode, under the axiom of `tanf_cr` (`Mathri.TMD.tanf_cell`) and the checks of `TcpOK`:

* `2^-12 ≤ |x|`: the binary64 the program takes the ends of (the kernel's, or the exception's) has
  the sign of `tan x` and its magnitude lies in the cell of `|tan x|` (`tcpNearOK` at the listed
  inputs, `tcpExcOK` at the exceptions, the axiom's margin elsewhere), as in the proof of
  `tcpF_isRound`, so its binary32 ends enclose `tan x` (`Mathri.F32.tail2M_enclX_cell_signed`);
* `|x| < 2^-12`: `[x, x⁺]` for `x > 0`, `[x⁻, x]` for `x < 0`, `[x, x]` at `±0`
  (`Mathri.F32.tinyAbove_enclX`).
-/
module

public import Mathri.Tan.F32.IN.CellFn
public import Mathri.Tan.F32.CR.CellPoly.Spec
public import Mathri.Tan.Spec
public import Mathri.F32.InTiny
public import Mathri.F32.EndsSel
import Mathri.Tan.F64.Fn
import Mathri.F32.Grid
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Tan

open Mathri.F64 Mathri.Sin Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.F32 (endsW tinyAboveF tinyAbove_enclX)

set_option exponentiation.threshold 2000

private theorem maxQ : ((16777215 * 2 ^ 104 : ℚ) : ℝ) = F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; push_cast
  rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]

private theorem maxR_ge : (2 ^ 32 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem e149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 32 := by norm_num

/-- The kernel's error gives the sign of `f`, and puts `|y|` within `2^-47·|f|` of `|f|`. -/
private theorem tcp_sign_of_err' {y f : ℝ}
    (he : |y - f| ≤ (1 / 2 ^ 47 - 1 / 2 ^ 60) * |f| + 2 * η) (hf : 1 / 2 ^ 32 ≤ |f|) :
    (y < 0 ↔ f < 0) ∧ y ≠ 0 ∧ |f| - 1 / 2 ^ 47 * |f| < |y| ∧ |y| < |f| + 1 / 2 ^ 47 * |f| := by
  have hη : 2 * η < 1 / 2 ^ 60 * |f| := by
    have : (2 : ℝ) * η = 2 * 2 ^ (-1075 : ℤ) := rfl
    rw [this, zpow_neg, show (2 : ℝ) ^ (1075 : ℤ) = 2 ^ (1075 : ℕ) by norm_num]
    have h2 : 1 / 2 ^ 60 * (1 / 2 ^ 32 : ℝ) ≤ 1 / 2 ^ 60 * |f| :=
      mul_le_mul_of_nonneg_left hf (by norm_num)
    exact lt_of_lt_of_le (by norm_num) h2
  have hb : |y - f| < 1 / 2 ^ 47 * |f| := by linarith only [he, hη]
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have hf0 : 0 < |f| := lt_of_lt_of_le (by norm_num) hf
  rcases lt_or_gt_of_ne (abs_pos.1 hf0) with hn | hp
  · rw [abs_of_neg hn] at hb b1 b2 hf0 ⊢
    have : y < 0 := by linarith only [b2, hn, hf0]
    refine ⟨⟨fun _ => hn, fun _ => this⟩, this.ne, ?_, ?_⟩
    · rw [abs_of_neg this]; linarith only [b2]
    · rw [abs_of_neg this]; linarith only [b1]
  · rw [abs_of_pos hp] at hb b1 b2 hf0 ⊢
    have : 0 < y := by linarith only [b1, hp, hf0]
    refine ⟨⟨fun h => absurd h (not_lt.2 this.le), fun h => absurd h (not_lt.2 hp.le)⟩,
      this.ne', ?_, ?_⟩
    · rw [abs_of_pos this]; linarith only [b1]
    · rw [abs_of_pos this]; linarith only [b2]

/-- The sign bit of `x`: `1` exactly for a negative `x`. -/
private theorem tcp_sgn' {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32 ↔ F32.val x < 0) := by
  obtain ⟨hs01, hs0⟩ := scpSgn_spec false hx h0
  simp only [scpSgn, Bool.false_eq_true, ite_false, false_or] at hs01 hs0
  rcases hs01 with h | h
  · rw [h]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd (hs0.1 h) (not_lt.2 h'.le)⟩
  · rw [h]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rcases lt_or_gt_of_ne h0 with hn | hp
    · exact hn
    · exact absurd (hs0.2 hp) (by rw [h]; decide)

/-! ## The kernel's branch -/

/-- **The kernel's branch, interval form.** -/
theorem tcp_main_in {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ}
    (h : TcpOK W E H near cq pc a b rest) (hax : TcpCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hs : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.EnclX (F32.tail2FM m (tcpInV m W E x)).1 (F32.tail2FM m (tcpInV m W E x)).2.1
      (Real.tan (F32.val x)) := by
  have hw := F32.bits32_lt x
  have hlo : (1 : ℝ) / 4096 ≤ |F32.val x| := by
    have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
    have hw' : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
    rw [hw'] at hc
    rcases Nat.lt_or_ge 0x39800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc.2.2 h').le
    · exact (hc.2.1 (by omega)).ge
  have h0 : F32.val x ≠ 0 := fun h' => by rw [h', abs_zero] at hlo; norm_num at hlo
  -- the axiom at `|x|`
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hA
  have hxa := F32.abs_fin hx
  have hva := F32.val_abs hx
  have hwa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = A := by
    rw [F32.toNatBits_abs, F32.ax_toNat]
  have hF := hax _ hxa (by rw [hva]; linarith only [hlo])
  rw [hwa, hva, tan_abs_abs] at hF
  have hax' : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
      BitVec.ofNat 32 A := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat]; omega
  unfold tcpInV
  dsimp only
  rw [hax']
  obtain ⟨yf, yerr, yflo, yfhi⟩ := tcpKer_spec h.ker m hx hlo
  have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |Real.tan (F32.val x)| := e149.trans yflo
  generalize hlk : cpLook E (BitVec.ofNat 32 A) = o
  cases o with
  | none =>
    have hne := cpLook_none hlk
    obtain ⟨hsg, hy0, hy1, hy2⟩ := tcp_sign_of_err' yerr yflo
    generalize hl : near.lookup A = ol at hF
    cases ol with
    | some n =>
      obtain ⟨f1, f2⟩ := hF
      have hmem := mem_of_lookup hl
      have hck := List.all_eq_true.1 (h.nearOK m) _ hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hck
      have hnx : scpHasExc E A = false := by
        unfold scpHasExc
        rw [List.any_eq_false]
        intro q hq he
        rw [beq_iff_eq] at he
        exact hne q hq (by rw [he])
      rcases hck with h1 | ⟨h1, h2⟩
      · exact absurd h1 (by rw [hnx]; decide)
      have hc : scpCellO n (tcpKerM m W x) = true := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hp | hp
        · have hAx : A = ExecFloat.Binary.toNatBits x := by rw [hA]; exact Nat.mod_eq_of_lt hp
          rw [hAx, ExecFloat.Binary.ofNatBits_toNatBits] at h1; exact h1
        · have hA31 : A < 2 ^ 31 := by rw [hA]; omega
          have hAx : A + 2 ^ 31 = ExecFloat.Binary.toNatBits x := by rw [hA]; omega
          have hneg : -(ExecFloat.Binary.ofNatBits A : Binary32) = x := by
            rw [← F32.ofNatBits_xor_sign, F32.toNatBits_ofNatBits32 A (by omega),
              F32.toNat_xor_sign hA31, hAx, ExecFloat.Binary.ofNatBits_toNatBits]
          rw [hneg] at h2; exact h2
      obtain ⟨-, c1, c2, c3⟩ := scpCellO_spec hc
      exact F32.tail2M_enclX_cell_signed m yf c3 h149 hsg c1 c2 f1 f2
    | none =>
    obtain ⟨n, f1, f2⟩ := hF
    refine F32.tail2M_enclX_cell_signed m (n := n) yf ?_ h149 hsg (by linarith only [f1, hy1])
      (by linarith only [f2, hy2]) ?_ ?_
    · have : 1 / 2 ^ 47 * |Real.tan (F32.val x)| ≤ 1 / 2 ^ 47 * 2 ^ 31 :=
        mul_le_mul_of_nonneg_left yfhi (by norm_num)
      have h2 := maxR_ge
      have h3 : (2 : ℝ) ^ 31 + 1 / 2 ^ 47 * 2 ^ 31 ≤ 2 ^ 32 := by norm_num
      linarith only [this, h2, h3, hy2, yfhi]
    · have : 0 ≤ 1 / 2 ^ 47 * |Real.tan (F32.val x)| := by positivity
      linarith only [f1, this]
    · have : 0 ≤ 1 / 2 ^ 47 * |Real.tan (F32.val x)| := by positivity
      linarith only [f2, this]
  | some z =>
    obtain ⟨p, hp, hpe, hz⟩ := cpLook_some hlk
    have hck := List.all_eq_true.1 h.excOK p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨hp31, hp64⟩, hck⟩ := hck
    have hAp : A = p.1 := by
      have := congrArg BitVec.toNat hpe
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
    dsimp only
    rw [hz, Nat.mod_eq_of_lt hp64]
    rw [← hAp, ← hwa, ExecFloat.Binary.ofNatBits_toNatBits, hwa] at hck
    generalize hlk' : near.lookup A = o at hF hck
    generalize hzq : ExecFloat.Binary.toRat? (f64w p.2) = oz at hck
    generalize hr : ExecFloat.Binary.toRat? (tcpKerM .nearest W (ExecFloat.Binary.abs x)) = orr
      at hck
    cases o with
    | none => exact absurd hck (by simp)
    | some n =>
    cases oz with
    | none => exact absurd hck (by simp)
    | some q =>
    cases orr with
    | none => exact absurd hck (by simp)
    | some r =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩ := hck
    obtain ⟨f1, f2⟩ := hF
    have zf : Fin64 (f64w p.2) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (f64w p.2)) hzq
    have zv : val (f64w p.2) = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hzq
    have rv : val (tcpKerM .nearest W (ExecFloat.Binary.abs x)) = r :=
      ExecFloat.Binary.toReal_of_toRat?_eq_some hr
    -- the sign of `tan |x|` from the kernel at `|x|`
    obtain ⟨-, aerr, aflo, -⟩ := tcpKer_spec h.ker .nearest hxa (by rw [hva, abs_abs]; exact hlo)
    obtain ⟨asg, -, -, -⟩ := tcp_sign_of_err' aerr aflo
    rw [rv, hva] at asg
    have hq : (q : ℝ) < 0 ↔ Real.tan |F32.val x| < 0 := by
      rw [← asg]; exact_mod_cast q4
    have hT0 : Real.tan |F32.val x| ≠ 0 := by
      intro h'; rw [hva, h', abs_zero] at aflo; norm_num at aflo
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast q0
    have habs : |(q : ℝ)| = ((|q| : ℚ) : ℝ) := by rw [Rat.cast_abs]
    have hsx := tcp_sgn' hx h0
    -- the signed result
    obtain ⟨af, av⟩ : Fin64 (if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32
          then -f64w p.2 else f64w p.2) ∧
        val (if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32
          then -f64w p.2 else f64w p.2) = (if F32.val x < 0 then -(q : ℝ) else q) := by
      by_cases hn : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32
      · rw [ite_eq_left hn, ite_eq_left (hsx.1 hn)]; exact ⟨neg_fin zf, by rw [val_neg zf, zv]⟩
      · rw [ite_eq_right hn, ite_eq_right (fun h' => hn (hsx.2 h'))]; exact ⟨zf, zv⟩
    have hav : |val (if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32
        then -f64w p.2 else f64w p.2)| = ((|q| : ℚ) : ℝ) := by
      rw [av, ← habs]; split_ifs <;> simp
    refine F32.tail2M_enclX_cell_signed m (n := n) af ?_ h149 ?_ ?_ ?_ f1 f2
    · rw [hav, ← maxQ]; exact_mod_cast q3
    · rw [av]
      rcases lt_or_gt_of_ne h0 with hn | hp'
      · rw [ite_eq_left hn, show F32.val x = -|F32.val x| by rw [abs_of_neg hn]; ring, Real.tan_neg]
        constructor
        · intro h'; have : 0 < (q : ℝ) := by linarith only [h']
          have : 0 < Real.tan |F32.val x| := by
            rcases lt_or_gt_of_ne hT0 with h'' | h''
            · exact absurd (hq.2 h'') (not_lt.2 this.le)
            · exact h''
          linarith only [this]
        · intro h'; have : 0 < Real.tan |F32.val x| := by linarith only [h']
          have : 0 < (q : ℝ) := by
            rcases lt_or_gt_of_ne hq0 with h'' | h''
            · exact absurd (hq.1 h'') (not_lt.2 this.le)
            · exact h''
          linarith only [this]
      · rw [ite_eq_right (not_lt.2 hp'.le), show F32.val x = |F32.val x| from (abs_of_pos hp').symm]
        exact hq
    · rw [hav, ← g25Q_eq]; exact_mod_cast q1
    · rw [hav, ← g25Q_eq]; exact_mod_cast q2


/-- `tan` lies above `t` and below `t + t³/2` for small `t > 0`. -/
theorem tan_tinyAbove : F32.TinyAbove Real.tan := by
  intro t h0 h1
  have hpi := Real.pi_gt_three
  refine ⟨Real.lt_tan h0 (by linarith only [h1, hpi]), ?_⟩
  obtain ⟨ht, -⟩ := tan_sub_le (x := t) (by rw [abs_of_pos h0]; linarith only [h1])
  rw [abs_of_pos h0] at ht
  have := (abs_le.1 ht).2
  have h3 : 0 ≤ t ^ 3 := by positivity
  linarith only [this, h3]

/-- **The strict enclosure of `tan x`** on every finite input, in every mode. -/
theorem tcpInF_enclX {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ}
    (h : TcpOK W E H near cq pc a b rest) (hax : TcpCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (tcpInF m W E x).1 (tcpInF m W E x).2.1 (Real.tan (F32.val x)) := by
  have hax' := F32.ax_toNat x
  unfold tcpInF
  dsimp only
  rw [hax', show (BitVec.ofNat 32 wcpTiny).toNat = 0x39800000 from rfl,
    ite_eq_left (by have := F32.fin_ax hx; rwa [hax'] at this)]
  by_cases hst : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left hst]
    have h1 : |F32.val x| < 1 / 4096 := by
      have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
      have hw : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
      rw [hw] at hc
      exact hc.1 hst
    exact tinyAbove_enclX Real.tan_neg tan_tinyAbove hx h1
  · rw [ite_eq_right hst]
    exact tcp_main_in h hax m hx hst

/-- NaN and the infinities give `[NaN, NaN]`. -/
theorem tcpInF_nan (m : Mode) (W : TcpWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (tcpInF m W E x).1 = true ∧
      ExecFloat.Binary.isNaN (tcpInF m W E x).2.1 = true := by
  have hw := F32.bits32_lt x
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra hc; exact hx ((F32.fin_iff_word x).2 hc)
  unfold tcpInF
  dsimp only
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl, ite_eq_right (by omega)]
  decide

/-- **`tanf_in` on the CellPoly kernel keeps `TanSpec32In` in every mode.** -/
theorem tcpInFn_spec {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ}
    (h : TcpOK W E H near cq pc a b rest) (hax : TcpCell near) (name : String)
    (m : Mode) : TanSpec32In ((tcpInFn W E H name).runM m) := by
  have hrun := tcpInFn_runM m W (Or.inr h.hash) name
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hrun]; exact tcpInF_enclX h hax m hx
  · rw [hrun]; exact tcpInF_nan m W E hx
  · have hw := F32.bits32_lt x
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra c; exact (F32.val_word_sign x hx).2.2.1 c h0
    rw [hrun]; unfold tcpInF; dsimp only
    rw [F32.ax_toNat, hz, ite_eq_left (by decide), ite_eq_left (by decide)]
    simp only [tinyAboveF]
    rw [F32.ax_toNat, hz, ite_eq_left (by decide), endsW, F32.word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.Tan
