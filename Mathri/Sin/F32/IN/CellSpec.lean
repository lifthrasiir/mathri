/-
`sinf_in` and `cosf_in` on the CellPoly kernels (`Mathri.Sin.F32.IN.CellFn`) keep `SinSpec32In`
and `CosSpec32In` in every rounding mode, under the axioms of `sinf_cr` and `cosf_cr`
(`Mathri.TMD.sinf_cell`, `cosf_cell`) and the checks of `ScpOK`:

* `2^-12 ≤ |x|`: the binary64 the program takes the ends of (the kernel's, or the exception's) has
  the sign of `f(x)` and its magnitude lies in the cell of `|f(x)|` (`scpCellO` of `ScpOK.nearOK`
  at the listed inputs, the axiom's margin elsewhere), so its binary32 ends enclose `f(x)`
  (`Mathri.F32.tail2M_enclX_cell_signed`);
* `|x| < 2^-12`: `[x⁻, x]` for sin (`Mathri.F32.tinyBelow_enclX`), `[1⁻, 1]` for cos
  (`Mathri.Cos.cosTiny_enclX_at`).
-/
module

public import Mathri.Sin.F32.IN.CellFn
public import Mathri.Sin.F32.CR.CellPoly.Spec
public import Mathri.Cos.F32.IN.Spec
public import Mathri.Cos.Spec
public import Mathri.F32.InTiny
public import Mathri.F32.EndsSel
import Mathri.F32.Grid
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.F32 (cpLook_some' cpLook_none' endsW tinyBelowF tinyBelow_enclX)

set_option exponentiation.threshold 2000

private theorem sign_of_err' {y f : ℝ}
    (he : |y - f| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |f| + 2 * η) (hf : 1 / 2 ^ 32 ≤ |f|) :
    (y < 0 ↔ f < 0) ∧ |f| - 1 / 2 ^ 48 * |f| < |y| ∧ |y| < |f| + 1 / 2 ^ 48 * |f| := by
  have hη : 2 * η < 1 / 2 ^ 60 * |f| := by
    have : (2 : ℝ) * η = 2 * 2 ^ (-1075 : ℤ) := rfl
    rw [this, zpow_neg, show (2 : ℝ) ^ (1075 : ℤ) = 2 ^ (1075 : ℕ) by norm_num]
    have h2 : 1 / 2 ^ 60 * (1 / 2 ^ 32 : ℝ) ≤ 1 / 2 ^ 60 * |f| :=
      mul_le_mul_of_nonneg_left hf (by norm_num)
    exact lt_of_lt_of_le (by norm_num) h2
  have hb : |y - f| < 1 / 2 ^ 48 * |f| := by linarith only [he, hη]
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have hf0 : 0 < |f| := lt_of_lt_of_le (by norm_num) hf
  rcases lt_or_gt_of_ne (abs_pos.1 hf0) with hn | hp
  · rw [abs_of_neg hn] at hb b1 b2 hf0 ⊢
    have : y < 0 := by linarith only [b2, hn, hf0]
    refine ⟨⟨fun _ => hn, fun _ => this⟩, ?_, ?_⟩
    · rw [abs_of_neg this]; linarith only [b2]
    · rw [abs_of_neg this]; linarith only [b1]
  · rw [abs_of_pos hp] at hb b1 b2 hf0 ⊢
    have : 0 < y := by linarith only [b1, hp, hf0]
    refine ⟨⟨fun h => absurd h (not_lt.2 this.le), fun h => absurd h (not_lt.2 hp.le)⟩, ?_, ?_⟩
    · rw [abs_of_pos this]; linarith only [b1]
    · rw [abs_of_pos this]; linarith only [b2]

private theorem maxR_ge' : (1 + 1 / 2 ^ 48 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem scpFun_le' (cos : Bool) (v : ℝ) : |scpFun cos v| ≤ 1 := by
  unfold scpFun; split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

private theorem e149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 32 := by norm_num

/-- **The kernel's branch, interval form.** -/
theorem scp_main_in {cos : Bool} {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash}
    {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpOK cos W E H near cq a b rest) (hax : ScpCell cos near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hs : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.EnclX (F32.cpTail2FM m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (scpKerM m cos W x)).1
      (F32.cpTail2FM m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (scpKerM m cos W x)).2.1
      (scpFun cos (F32.val x)) := by
  have hw := F32.bits32_lt x
  have hlo : 1 / 4096 ≤ |F32.val x| := by
    have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
    have hw' : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
    rw [hw'] at hc
    rcases Nat.lt_or_ge 0x39800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc.2.2 h').le
    · exact (hc.2.1 (by omega)).ge
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hA
  have hxa := F32.abs_fin hx
  have hva := F32.val_abs hx
  have hwa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = A := by
    rw [F32.toNatBits_abs, F32.ax_toNat]
  have hF := hax _ hxa (by rw [hva]; linarith only [hlo])
  rw [hwa, hva, scpFun_abs] at hF
  set f := scpFun cos (F32.val x) with hfdef
  obtain ⟨yf, yerr, yflo⟩ := scpKer_spec h.ker m cos hx hlo
  have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |f| := e149.trans yflo
  unfold F32.cpTail2FM
  cases hL : cpLook E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | none =>
    simp only
    have hnone := cpLook_none' hL
    have hnx : scpHasExc E (ExecFloat.Binary.toNatBits x) = false := by
      unfold scpHasExc
      rw [List.any_eq_false]
      intro p hp he
      rw [beq_iff_eq] at he
      exact hnone p hp (by rw [he])
    obtain ⟨hsg, hy1, hy2⟩ := sign_of_err' yerr yflo
    generalize hlk : near.lookup A = o at hF
    cases o with
    | some n =>
      obtain ⟨f1, f2⟩ := hF
      have hmem := mem_of_lookup hlk
      have hck := List.all_eq_true.1 (h.nearOK m) _ hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hck
      have hyA : |val (scpKerM m cos W x)| =
          |val (scpKerM m cos W (ExecFloat.Binary.ofNatBits A))| := by
        rcases scp_word_split x with ⟨_, hxe⟩ | ⟨_, _, hxe⟩
        · rw [← hxe]
        · rw [hxe, scpKerM_neg]
          cases cos
          · have hyf : Fin64 (scpKerM m false W (ExecFloat.Binary.ofNatBits A)) := by
              rw [hxe, scpKerM_neg] at yf
              simp only [Bool.false_eq_true, ite_false] at yf
              have := neg_fin yf; rwa [scp_neg_neg] at this
            simp only [Bool.false_eq_true, ite_false]; rw [val_neg hyf, abs_neg]
          · simp only [ite_true]; rw [← hA]
      have hc : scpCellO n (scpKerM m cos W (ExecFloat.Binary.ofNatBits A)) = true := by
        rcases hck with ⟨h1, h2⟩ | h1
        · exfalso
          rcases scp_word_split x with ⟨hpos, _⟩ | ⟨_, hneg, _⟩
          · have hAx : A = ExecFloat.Binary.toNatBits x := by rw [hA]; exact Nat.mod_eq_of_lt hpos
            rw [← hAx] at hnx; simp [hnx] at h1
          · rw [← hneg] at h2; simp [hnx] at h2
        · exact h1
      obtain ⟨-, c1, c2, c3⟩ := scpCellO_spec hc
      rw [← hyA] at c1 c2 c3
      exact F32.tail2M_enclX_cell_signed m yf c3 h149 hsg c1 c2 f1 f2
    | none =>
      obtain ⟨n, f1, f2⟩ := hF
      have hf1 := scpFun_le' cos (F32.val x)
      have hmax : |val (scpKerM m cos W x)| ≤ F32.maxR := by
        have : |val (scpKerM m cos W x)| ≤ 1 + 1 / 2 ^ 48 := by
          have := mul_le_mul_of_nonneg_left hf1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 48)
          linarith only [hy2, hf1, this]
        linarith only [this, maxR_ge']
      have p0 : 0 ≤ 1 / 2 ^ 48 * |f| := by positivity
      exact F32.tail2M_enclX_cell_signed m yf hmax h149 hsg (by linarith only [f1, hy1])
        (by linarith only [f2, hy2]) (by linarith only [f1, p0]) (by linarith only [f2, p0])
  | some z =>
    simp only
    obtain ⟨p, hp, hpe, hpz⟩ := cpLook_some' hL
    have hck := List.all_eq_true.1 h.excOK p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨hp32, hck⟩ := hck
    have hxw : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpe
      rwa [F32.word32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32, eq_comm] at this
    rw [← hxw, ← hA] at hck
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at hck
    rw [← hpz]
    generalize hlk : near.lookup A = o at hF hck
    generalize hz : ExecFloat.Binary.toRat? (f64w p.2) = oz at hck
    generalize hr : ExecFloat.Binary.toRat? (scpKerM .nearest cos W x) = orr at hck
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
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (f64w p.2)) hz
    have zv : val (f64w p.2) = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hz
    have rv : val (scpKerM .nearest cos W x) = r := ExecFloat.Binary.toReal_of_toRat?_eq_some hr
    obtain ⟨-, yerr', yflo'⟩ := scpKer_spec h.ker .nearest cos hx hlo
    obtain ⟨hsg, -, -⟩ := sign_of_err' yerr' yflo'
    rw [rv] at hsg
    have ha : |val (f64w p.2)| = ((abs q : ℚ) : ℝ) := by rw [zv, Rat.cast_abs]
    have maxQ : ((16777215 * 2 ^ 104 : ℚ) : ℝ) = F32.maxR := by
      rw [F32.maxR, F32.posMax_eq]; push_cast
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]
    refine F32.tail2M_enclX_cell_signed m zf ?_ h149 ?_ ?_ ?_ f1 f2
    · rw [ha, ← maxQ]; exact_mod_cast q3
    · rw [zv, Rat.cast_lt_zero, q4, ← Rat.cast_lt_zero (K := ℝ)]; exact hsg
    · rw [ha, ← g25Q_eq]; exact_mod_cast q1
    · rw [ha, ← g25Q_eq]; exact_mod_cast q2

/-- `sin` lies below `t` and above `t - t³/2` for small `t > 0`. -/
theorem sin_tinyBelow : F32.TinyBelow Real.sin := by
  intro t h0 h1
  refine ⟨?_, Real.sin_lt h0⟩
  have h2 := Real.sin_gt_sub_cube h0
  have : t ^ 3 / 6 ≤ t ^ 3 / 2 := by have := pow_pos h0 3; linarith only [this]
  linarith only [h2, this]

/-- **The strict enclosure of `f(x)`** on every finite input, in every mode. -/
theorem scpInF_enclX {cos : Bool} {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash}
    {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpOK cos W E H near cq a b rest) (hax : ScpCell cos near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (scpInF m cos W E x).1 (scpInF m cos W E x).2.1 (scpFun cos (F32.val x)) := by
  have hax' := F32.ax_toNat x
  unfold scpInF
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
    cases cos
    · exact tinyBelow_enclX Real.sin_neg sin_tinyBelow hx h1
    · exact Mathri.Cos.cosTiny_enclX_at hx h1 Iff.rfl
  · rw [ite_eq_right hst]
    exact scp_main_in h hax m hx hst

/-- NaN and the infinities give `[NaN, NaN]`. -/
theorem scpInF_nan (m : Mode) (cos : Bool) (W : ScpWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (scpInF m cos W E x).1 = true ∧
      ExecFloat.Binary.isNaN (scpInF m cos W E x).2.1 = true := by
  have hn : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := by
    intro hc
    apply hx
    apply (F32.fin_iff_word x).2
    have := F32.bits32_lt x
    have e := F32.ax_toNat x
    simp only [F32.wordOf] at e
    rw [e, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl] at hc
    omega
  unfold scpInF
  dsimp only
  rw [ite_eq_right hn]
  decide

/-- **`sinf_in` on the CellPoly kernel keeps `SinSpec32In` in every mode.** -/
theorem scpInSinFn_spec {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash}
    {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpOK false W E H near cq a b rest) (hax : ScpCell false near) (name : String)
    (m : Mode) : SinSpec32In ((scpInFn false W E H name).runM m) := by
  have hrun := scpInFn_runM m false W (Or.inr h.hash) name
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hrun]; exact scpInF_enclX h hax m hx
  · rw [hrun]; exact scpInF_nan m false W E hx
  · have hw := F32.bits32_lt x
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra c; exact (F32.val_word_sign x hx).2.2.1 c h0
    rw [hrun]; unfold scpInF; dsimp only
    rw [F32.ax_toNat, hz, ite_eq_left (by decide), ite_eq_left (by decide)]
    simp only [scpInTinyF, Bool.false_eq_true, ite_false, tinyBelowF]
    rw [F32.ax_toNat, hz, ite_eq_left (by decide), endsW, F32.word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

/-- **`cosf_in` on the CellPoly kernel keeps `CosSpec32In` in every mode.** -/
theorem scpInCosFn_spec {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash}
    {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpOK true W E H near cq a b rest) (hax : ScpCell true near) (name : String)
    (m : Mode) : Mathri.Cos.CosSpec32In ((scpInFn true W E H name).runM m) := by
  have hrun := scpInFn_runM m true W (Or.inr h.hash) name
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hrun]; exact scpInF_enclX h hax m hx
  · rw [hrun]; exact scpInF_nan m true W E hx

end Mathri.Sin
