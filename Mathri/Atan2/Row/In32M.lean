/-
The ends of `κ·atan2(y, x)` in binary32 on the rows of `Mathri.Atan2.Row` in any rounding mode, or NaN ends
(`inAnyFn`): the shell of `rowIR32W` around the kernel `kerM`, whose `v` is within `2^-46` of the value, and
the binary32 cell of `[|v|(1 - 2^-45), |v|(1 + 2^-45)]` read on the words (`Mathri.F32.cwIR`), of any size. NaN,
where the cell is not one or outside the range of the rows, leaves the rest to another program.
-/
module

public import Mathri.Atan2.Row.Ziv32
public import Mathri.Atan2.F32.AnyMode.InFn
public import Mathri.F64.Word
import Mathri.F64.ModeRound
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (ofW Ends32 endsW cwIR cwM EnclX)
open Mathri.Atan2.Any (nanEndsIR)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

/-- The word of `|v|·c`. -/
def bndW (m : Mode) (v : Binary64) (c : ℕ) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (mul64M m (ExecFloat.Binary.ofNatBits (absW v).toNat) (f64w c)))

/-- The ends from `v`. -/
def cellV (m : Mode) (v : Binary64) : Ends32 := cwM (bndW m v wZlo) (bndW m v wZhi) (decide (v < f64w 0))

/-- The kernel and its cell, in a context `[g, C, t, c, b, a, …]`. -/
def inMIR (K : Tab) : Exp Ctx32 (.tup [.f32, .f32]) :=
  .let_ "v" (kerIR K true)
  (.note (.rem "\nv is within 2^-46 of the result, relatively, in every rounding mode: the ends are those of") <|
   .note (.rem "the binary32 cell of |v| (1 - 2^-45) and |v| (1 + 2^-45), if they are in one.") <|
  .let_ "av" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  (.let_ "s" (.lt64 (v# 1) (.f64 0))
  (.let_ "hb" (.bits64 (.mul64 (v# 1) (.f64 wZhi)))
  (.let_ "lb" (.bits64 (.mul64 (v# 2) (.f64 wZlo))) cwIR))))

/-- The program; `cl` is the clamp of `rowIR32W`. -/
def inAnyFn (K : Tab) (cl : Bool) (name : String) : Fn2I :=
  ⟨name, rowIR32W K cl (inMIR K) (fun _ _ => nanEndsIR)⟩

private theorem z_spec : (Fin64 (f64w wZlo) ∧ val (f64w wZlo) = 1 - 1 / 2 ^ 45) ∧
    (Fin64 (f64w wZhi) ∧ val (f64w wZhi) = 1 + 1 / 2 ^ 45) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wZlo) (q := 1 - 1 / 2 ^ 45) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wZhi) (q := 1 + 1 / 2 ^ 45) (by decide +kernel)
  exact ⟨⟨f1, by rw [show f64w wZlo = ExecFloat.Binary.ofNatBits wZlo from rfl, v1]; push_cast; ring⟩,
    ⟨f2, by rw [show f64w wZhi = ExecFloat.Binary.ofNatBits wZhi from rfl, v2]; push_cast; ring⟩⟩

private theorem prod (m : Mode) {a c : Binary64} {κ : ℝ} (fa : Fin64 a) (fc : Fin64 c) (vc : val c = κ)
    (k1 : 1 / 2 ≤ κ) (k2 : κ ≤ 3 / 2) (V0 : 1 / 2 ^ 301 ≤ val a) (V8 : val a ≤ 8) :
    Fin64 (mul64M m a c) ∧ |val (mul64M m a c) - val a * κ| ≤ 1 / 2 ^ 50 * val a := by
  have Vp : 0 < val a := lt_of_lt_of_le (by positivity) V0
  have e : |val a * val c| = val a * κ := by
    rw [vc, abs_of_pos (mul_pos Vp (by linarith only [k1]))]
  have l1 : val a * κ ≤ val a * (3 / 2) := mul_le_mul_of_nonneg_left k2 Vp.le
  have l2 : val a * (1 / 2) ≤ val a * κ := mul_le_mul_of_nonneg_left k1 Vp.le
  obtain ⟨f, w⟩ := mulM_spec m fa fc (by
    rw [e]
    calc val a * κ ≤ 2 ^ (4 : ℤ) := by norm_num; linarith only [l1, V8]
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have r := roundAtM_relErr m (z := val a * val c) (by
    rw [e]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-302 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 301 * (1 / 2) := by
          rw [show (-302 : ℤ) = -((302 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]; norm_num
      _ ≤ _ := by linarith only [l2, V0])
  rw [← w, e, show 2 * u = 1 / 2 ^ 52 by norm_num [u], vc] at r
  refine ⟨f, r.trans ?_⟩
  have := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  linarith only [this, Vp]

/-- **The cell.** -/
theorem cellV_spec (m : Mode) {v : Binary64} {X : ℝ} (fv : Fin64 v) (h : |val v - X| ≤ 1 / 2 ^ 46 * |X|)
    (h0 : 1 / 2 ^ 300 ≤ |X|) (h4 : |X| ≤ 7) :
    ExecFloat.Binary.isNaN (cellV m v).1 = true ∨ EnclX (cellV m v).1 (cellV m v).2.1 X := by
  obtain ⟨⟨f1, v1⟩, f2, v2⟩ := z_spec
  have X0 : 0 < |X| := lt_of_lt_of_le (by positivity) h0
  have n1 := abs_sub_abs_le_abs_sub (val v) X
  have n2 := abs_sub_abs_le_abs_sub X (val v)
  rw [abs_sub_comm] at n2
  have n3 : 1 / 2 ^ 46 * |X| ≤ 1 / 1000 * |X| := mul_le_mul_of_nonneg_right (by norm_num) X0.le
  have V8 : |val v| ≤ 8 := by linarith only [n1, h, n3, h4]
  have V0 : 1 / 2 ^ 301 ≤ |val v| := by
    have : (1 : ℝ) / 2 ^ 301 ≤ 999 / 1000 * (1 / 2 ^ 300) := by norm_num
    linarith only [n2, h, n3, h0, this]
  have Vp : 0 < |val v| := lt_of_lt_of_le (by positivity) V0
  have ea : (ExecFloat.Binary.ofNatBits (absW v).toNat : Binary64) = ExecFloat.Binary.abs v := by
    rw [sp64_absW, ← abs_eq_word]
  have fa := abs_fin fv
  have va := val_abs fv
  rw [← ea] at fa va
  rw [← va] at V0 V8
  obtain ⟨g1, e1⟩ := prod m fa f1 v1 (by norm_num) (by norm_num) V0 V8
  obtain ⟨g2, e2⟩ := prod m fa f2 v2 (by norm_num) (by norm_num) V0 V8
  rw [va] at e1 e2
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have L0 : 1 / 2 ^ 1000 ≤ val (mul64M m (ExecFloat.Binary.ofNatBits (absW v).toNat) (f64w wZlo)) := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 301) := by norm_num
    rw [va] at V0
    linarith only [a1.1, V0, this]
  have T : val (mul64M m (ExecFloat.Binary.ofNatBits (absW v).toNat) (f64w wZhi)) ≤ 2 ^ 126 := by
    have : (16 : ℝ) ≤ 2 ^ 126 := by norm_num
    rw [va] at V8
    linarith only [a2.2, V8, this]
  have a4 : 1 / 2 ^ 46 * |X| ≤ 1.01 / 2 ^ 46 * |val v| := by linarith only [n2, h, n3, X0]
  have b1 : val (mul64M m (ExecFloat.Binary.ofNatBits (absW v).toNat) (f64w wZlo)) ≤ |X| := by
    linarith only [a1.2, n1, h, a4, Vp]
  have b2 : |X| ≤ val (mul64M m (ExecFloat.Binary.ofNatBits (absW v).toNat) (f64w wZhi)) := by
    linarith only [a2.1, n2, h, a4, Vp]
  have a3 := abs_le.1 (h.trans a4)
  have sg : (if decide (v < f64w 0) = true then -|X| else |X|) = X := by
    have z : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
      obtain ⟨f, w⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      exact ⟨f, w.trans (by norm_num)⟩
    have l : v < f64w 0 ↔ val v < 0 := by rw [lt_iff fv z.1, z.2]
    rcases lt_or_ge (val v) 0 with hs | hs
    · rw [abs_of_neg hs] at a3
      rw [ite_eq_left (by rw [decide_eq_true_eq]; exact l.2 hs), abs_of_neg (by linarith only [a3.1, hs]), neg_neg]
    · rw [abs_of_nonneg hs] at a3 Vp
      rw [ite_eq_right (by rw [decide_eq_true_eq]; exact fun c => absurd (l.1 c) (not_lt.2 hs)),
        abs_of_pos (by linarith only [a3.2, Vp])]
  have r := F32.cwM_spec g1 g2 L0 b1 b2 T (decide (v < f64w 0))
  rw [sg] at r
  exact r

/-- **The program**: NaN ends, or a strict enclosure of `κ·atan2` of the moved operands, in any mode. -/
theorem inAnyFn_moved (m : Mode) {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) (cl : Bool) (name : String) (y x : Binary32) :
    ExecFloat.Binary.isNaN ((inAnyFn K cl name).runM m y x).1 = true ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ ∃ y' x' : Binary32,
        Moved cl (F32.val y) (F32.val x) (F32.val y') (F32.val x') ∧
        EnclX ((inAnyFn K cl name).runM m y x).1 ((inAnyFn K cl name).runM m y x).2
          (κ * atan2R (F32.val y') (F32.val x'))) := by
  rcases rowIR32W_movedM m hK hz hT hO cl (inMIR K) (fun _ _ => nanEndsIR)
    (f := fun _ _ => endsW 0x7fc00000#32 0x7fc00000#32) (fun a b ρ => rfl) y x with h |
      ⟨fy, fx, y0, x0, y', x', hm, H, A₀, C₀, i, j, h, l, ax, ay, ux, uy, inv, A, e⟩
  · refine .inl ?_
    have e1 : ((inAnyFn K cl name).runM m y x).1 = (endsW 0x7fc00000#32 0x7fc00000#32).1 :=
      congrArg Prod.fst h
    rw [e1]; unfold endsW; decide +kernel
  have e2 : (rowIR32W K cl (inMIR K) (fun _ _ => nanEndsIR)).evalM m consts (.cons x (.cons y .nil)) =
      cellV m (kerM m K (ofW l) (ofW h) (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1)) := by
    refine e.trans ?_
    simp only [inMIR, Exp.evalM, Env.get, F32.cwIR_evalM]
    rfl
  have r : (inAnyFn K cl name).runM m y x = ((cellV m (kerM m K (ofW l) (ofW h) (at2 K.T i 0) (at2 K.T i 1)
      (at2 K.O j 0) (at2 K.O j 1))).1, (cellV m (kerM m K (ofW l) (ofW h) (at2 K.T i 0) (at2 K.T i 1)
      (at2 K.O j 0) (at2 K.O j 1))).2.1) := by
    unfold Fn2I.runM inAnyFn
    dsimp only
    rw [e2]
  rw [r]
  obtain ⟨f, v⟩ := kerM_close m hK.poly A
  exact (cellV_spec m f v A.F0 A.F4).imp_right fun h => ⟨fy, fx, y0, x0, y', x', hm, h⟩

end Mathri.Atan2.Row
