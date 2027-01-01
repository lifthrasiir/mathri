/-
`mathri_{sin,cos,tan}pif_in` outside round-to-nearest, on targets with FMA: the row kernels of `_cr` in the
caller's mode (`Mathri.Pi.F32.AnyRow`), within `65·2^-53` of the value, and both ends from it where its word has a
margin of 128 units to the next binary32 and midpoint (`Mathri.F32.EndsMargin`). Where it has none, on about one
input in `2^20`, where the remainder is zero, and outside the range of the rows, a program of every mode runs.
No axiom but that one's.
-/
module

public import Mathri.Pi.F32.AnyRow.Shell
public import Mathri.Pi.Spec
public import Mathri.F32.EndsMargin
public import Mathri.IR.ModeIn
import Mathri.Pi.F32.CR.CellPoly.Common
import Mathri.Pi.F32.Wide
import Mathri.F32.EndsSel

@[expose] public section

namespace Mathri.Pi.AnyRow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (tail2FM tail2IR marginB marginIR Ends32)

/-! ## The program -/

/-- The fast path over a reduction and a kernel, `g` elsewhere. -/
def inIR (fn : PiFn) (d : Rd) (k : Ker) (hi : BitVec 32) (g : Fn1I) (cold : String) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word (arLo fn))) (.word (hi - arLo fn))) true)
    (.let_ "kf" d.kf
    (.let_ "rf" d.rf
      (.ite (.expect (.lt (.f32 0) (.abs (v# 0))) true)
        (.let_ "r" (.ext (v# 0))
        (.let_ "i" d.ix
        (.let_ "y" k.ir
          (.note (.rem "The ends, if y is further from the next float and midpoint of two than its error.") <|
           .ite (.expect marginIR true) tail2IR (g.cold cold (v# 6))))))
        (g.cold cold (v# 3)))))
    (g.cold cold (v# 1)))

/-- The value in a mode. -/
def inY (d : Rd) (k : Ker) (m : Mode) (x : Binary32) : Binary64 := k.val m (d.i m x) (extM m (d.r m x))

/-- Every input is one of `g`, or its ends are those of a value with a margin. -/
theorem inIR_cases (m : Mode) (fn : PiFn) (d : Rd) (k : Ker) (g : Fn1I) (cold name : String) (x : Binary32) :
    (Fn1I.mk name (inIR fn d k (hiOf fn) g cold)).runM m x = g.runM m x ∨
      ((arLo fn).toNat ≤ aw x ∧ aw x < (hiOf fn).toNat ∧ RNe d m x ∧ marginB (inY d k m x) = true ∧
        (Fn1I.mk name (inIR fn d k (hiOf fn) g cold)).runM m x =
          ((tail2FM m (inY d k m x)).1, (tail2FM m (inY d k m x)).2.1)) := by
  let G := g.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
  have hG : g.runM m x = (G.1, G.2.1) := rfl
  have e : (Fn1I.mk name (inIR fn d k (hiOf fn) g cold)).runM m x =
      let r : Ends32 := if (axW x - arLo fn).toNat < (hiOf fn - arLo fn).toNat then
        if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (d.r m x) then
          if marginB (inY d k m x) = true then tail2FM m (inY d k m x) else G
        else G
      else G
      (r.1, r.2.1) := by
    unfold Fn1I.runM inIR inY Fn1I.cold
    simp only [Exp.evalM, Env.get, Env.pushT, k.ok, d.okk, d.okr, d.oki, decide_eq_true_eq, F32.marginIR_evalM,
      F32.tail2IR_evalM]
    rfl
  have hw : (axW x).toNat < 2 ^ 31 := by rw [show (axW x).toNat = aw x from F32.ax_toNat x]; exact Nat.mod_lt _ (by norm_num)
  have hl : (arLo fn).toNat ≤ (hiOf fn).toNat ∧ (hiOf fn).toNat < 2 ^ 31 := by cases fn <;> decide
  have n1 : (axW x - arLo fn).toNat < (hiOf fn - arLo fn).toNat ↔ (arLo fn).toNat ≤ aw x ∧ aw x < (hiOf fn).toNat := by
    rw [← show (axW x).toNat = aw x from F32.ax_toNat x, BitVec.toNat_sub, BitVec.toNat_sub]; omega
  rw [e, hG]
  simp only [n1]
  split_ifs with c1 c2 c3
  · exact .inr ⟨c1.1, c1.2, c2, c3, rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl

/-! ## The ends -/

private theorem η_small : 200 * η ≤ 1 / 2 ^ 200 := by
  have : η ≤ 1 / 2 ^ 230 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -230)).trans (by norm_num)
  linarith only [this]

private theorem ends_of (m : Mode) {y : Binary64} {v : ℝ} (fy : Fin64 y) (h0 : 1 / 2 ^ 53 ≤ |v|) (h1 : |v| ≤ 2 ^ 26)
    (he : |val y - v| ≤ 64 / 2 ^ 53 * |v|) (hm : marginB y = true) :
    F32.EnclX (tail2FM m y).1 (tail2FM m y).2.1 v := by
  have a1 := abs_sub_abs_le_abs_sub v (val y)
  have a2 := abs_sub_abs_le_abs_sub (val y) v
  rw [abs_sub_comm v] at a1
  have hM : (2 : ℝ) ^ 27 ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num
  have e1 : (1 : ℝ) / 2 ^ 125 ≤ 1 / 2 ^ 54 := by norm_num
  refine F32.tail2_margin m fy ?_ ?_ hm ?_
  · linarith only [a1, he, h0, e1]
  · linarith only [a2, he, h1, hM]
  · linarith only [a1, he, h0]

variable {d : Rd} {m : Mode}

/-- `sinpi` and `cospi`. -/
private theorem s_ends {fn : PiFn} (hfn : fn ≠ .tan) (hr : SRed fn (d.r m) (d.i m)) {x : Binary32}
    (h1 : (arLo fn).toNat ≤ aw x) (h2 : aw x < (hiOf fn).toNat) (h3 : RNe d m x)
    (h4 : marginB (inY d kSin m x) = true) :
    F32.Fin32 x ∧ Real.sin (Real.pi * (F32.val x + if fn = .cos then 1 / 2 else 0)) ≠ 0 ∧
      F32.EnclX (tail2FM m (inY d kSin m x)).1 (tail2FM m (inY d kSin m x)).2.1
        (Real.sin (Real.pi * (F32.val x + if fn = .cos then 1 / 2 else 0))) := by
  obtain ⟨hx, -, j, hi, hj, ef, eb, e, hmin⟩ := sMain hfn hr h1 h2 h3
  obtain ⟨fy, he⟩ := ksinM_err m hi hj ef (eb.trans (by norm_num))
  rw [e] at he
  have hη := η_small
  refine ⟨hx, abs_pos.1 (lt_of_lt_of_le (by norm_num) hmin), ends_of m fy hmin
    ((Real.abs_sin_le_one _).trans (by norm_num)) (he.trans ?_) h4⟩
  linarith only [hη, hmin]

private theorem t_ends (hr : TRed (d.r m) (d.i m)) {x : Binary32}
    (h1 : (arLo .tan).toNat ≤ aw x) (h2 : aw x < (hiOf .tan).toNat) (h3 : RNe d m x)
    (hm : marginB (inY d kTan m x) = true) :
    F32.Fin32 x ∧ (∀ n : ℤ, 2 * F32.val x ≠ n) ∧
      F32.EnclX (tail2FM m (inY d kTan m x)).1 (tail2FM m (inY d kTan m x)).2.1 (Real.tan (Real.pi * F32.val x)) := by
  obtain ⟨hx, hb, j, hi, hj, ef, eb, eT, eS, eC, hmin⟩ := tMain hr h1 h2 h3
  have h4 : ∀ n : ℤ, 2 * F32.val x ≠ n := fun n h =>
    tRed_ne4 hr hx hb h3 (2 * n) (by push_cast; linarith only [h])
  obtain ⟨-, w2, w3⟩ := wide_bounds (F32.onGrid_val hx)
  have hc0 := w2 fun n h => h4 (2 * n + 1) (by rw [h]; push_cast; ring)
  obtain ⟨-, hT1⟩ := w3 h4
  have hcp : 0 < |Real.cos (Real.pi * F32.val x)| := lt_of_lt_of_le (by norm_num) hc0
  have hTs : |Real.sin (Real.pi * F32.val x)| ≤ |Real.tan (Real.pi * F32.val x)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hcp]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hmT := hmin.trans hTs
  obtain ⟨fy, he⟩ := ktanM_err m hi hj ef (eb.trans (by norm_num)) rfl rfl
    (by rw [eC]; exact le_trans (by norm_num) hc0) (by rw [eT]; exact hT1.trans (by norm_num))
  rw [eT, eC] at he
  have hW : (1 + |Real.tan (Real.pi * F32.val x)|) / |Real.cos (Real.pi * F32.val x)| ≤
      2 ^ 80 * |Real.tan (Real.pi * F32.val x)| := by
    have e1 : 1 / |Real.cos (Real.pi * F32.val x)| ≤ 2 ^ 53 * |Real.tan (Real.pi * F32.val x)| := by
      rw [Real.tan_eq_sin_div_cos, abs_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hmin]) hcp.le
    have e2 : (1 + |Real.tan (Real.pi * F32.val x)|) / |Real.cos (Real.pi * F32.val x)| =
        (1 + |Real.tan (Real.pi * F32.val x)|) * (1 / |Real.cos (Real.pi * F32.val x)|) := by ring
    rw [e2]
    refine (mul_le_mul (show 1 + |Real.tan (Real.pi * F32.val x)| ≤ 2 ^ 26 by linarith only [hT1]) e1
      (by positivity) (by norm_num)).trans ?_
    linarith only [abs_nonneg (Real.tan (Real.pi * F32.val x))]
  exact ⟨hx, h4, ends_of m fy hmT (hT1.trans (by norm_num)) (he.trans (by linarith only [hW, hmT])) hm⟩

/-! ## The promises -/

variable {g : Fn1I} (cold name : String)

theorem sinIn_spec (hr : SRed .sin (d.r m) (d.i m)) (hg : SinPiSpec32In (g.runM m)) :
    SinPiSpec32In ((Fn1I.mk name (inIR .sin d kSin (hiOf .sin) g cold)).runM m) := by
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;>
    rcases inIR_cases m .sin d kSin g cold name x with e | ⟨a, b, c, h, e⟩
  · rw [e]; exact hg.1 x hx hn
  · rw [e]; have := (s_ends (by decide) hr a b c h).2.2; simpa using this
  · rw [e]; exact hg.2.1 x hx n hn
  · refine absurd ?_ (s_ends (by decide) hr a b c h).2.1
    rw [hn]; simp only [reduceCtorEq, ite_false, add_zero]; rw [mul_comm]; exact Real.sin_int_mul_pi n
  · rw [e]; exact hg.2.2 x hx
  · exact absurd (s_ends (by decide) hr a b c h).1 hx

private theorem cos_eq (X : ℝ) : Real.cos (Real.pi * X) = Real.sin (Real.pi * (X + 1 / 2)) := by
  rw [show Real.pi * (X + 1 / 2) = Real.pi * X + Real.pi / 2 by ring, Real.sin_add_pi_div_two]

theorem cosIn_spec (hr : SRed .cos (d.r m) (d.i m)) (hg : CosPiSpec32In (g.runM m)) :
    CosPiSpec32In ((Fn1I.mk name (inIR .cos d kSin (hiOf .cos) g cold)).runM m) := by
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;>
    rcases inIR_cases m .cos d kSin g cold name x with e | ⟨a, b, c, h, e⟩
  · rw [e]; exact hg.1 x hx hn
  · rw [e, cos_eq]; have := (s_ends (by decide) hr a b c h).2.2; simpa only [ite_true] using this
  · rw [e]; exact hg.2.1 x hx n hn
  · refine absurd ?_ (s_ends (by decide) hr a b c h).2.1
    rw [hn]; simp only [ite_true]
    rw [show Real.pi * ((n : ℝ) + 1 / 2 + 1 / 2) = ((n + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi _
  · rw [e]; exact hg.2.2 x hx
  · exact absurd (s_ends (by decide) hr a b c h).1 hx

theorem tanIn_spec (hr : TRed (d.r m) (d.i m)) (hg : TanPiSpec32In (g.runM m)) :
    TanPiSpec32In ((Fn1I.mk name (inIR .tan d kTan (hiOf .tan) g cold)).runM m) := by
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;>
    rcases inIR_cases m .tan d kTan g cold name x with e | ⟨a, b, c, h, e⟩
  · rw [e]; exact hg.1 x hx hn
  · rw [e]; exact (t_ends hr a b c h).2.2
  · rw [e]; exact hg.2.1 x hx n hn
  · exact absurd (by rw [hn]; push_cast; ring) ((t_ends hr a b c h).2.1 (2 * n))
  · rw [e]; exact hg.2.2.1 x hx n hn
  · exact absurd (by rw [hn]; push_cast; ring) ((t_ends hr a b c h).2.1 (2 * n + 1))
  · rw [e]; exact hg.2.2.2 x hx
  · exact absurd (t_ends hr a b c h).1 hx

end Mathri.Pi.AnyRow
