/-
`tanf_in` in round-to-nearest for `2^-12 ≤ |x| < 2^10`: the value of the row kernel of `mathri_tanf_cr`
before its last rounding (`Mathri.Tan.Row.ktan_tn`), and the neighbour test on it, as for `sinf_in`
(`Mathri.Sin.F32.IN.Quick`). The kernel is within `2^-34`, relative (`Mathri.Tan.Row.tnB_rel`), and the
half width leaves it `2^-33`: one input in about 128 fails the test and runs another program `g`, as
does every input outside the range. No axiom is used.
-/
module

public import Mathri.Tan.F32.CR.RowFn
public import Mathri.Sin.F32.IN.Quick
public import Mathri.Tan.Spec

@[expose] public section

namespace Mathri.Tan.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nbrF32 nbrF32IR nbrF32IR_eval nbrSel32 nbrSel32_enclX nbr_enclX32 EnclX)
open Mathri.Sin.Row (redK redR inRange inRangeIR inRange_spec redIR run_of_eval32 ite_ends32
  cold_eval32 rel_self)

/-- `24·2^52 + 2^45`: half a unit, less `2^-8` of it. -/
def nbrK : BitVec 64 := 0x0180200000000000#64

/-- The ends on the fast path, `z` where the test fails. -/
def tnInF (z : Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  nbrSel32 (nbrF32 nbrK (ktan (tnI x) (redR 0x47c00000 x))) z

/-- The whole function in round-to-nearest, with `g` as its slow path. -/
def tnInFn (g : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if inRange x then tnInF (g x) x else g x

/-- The program in round-to-nearest. -/
def tnInIR (g : Fn1I) (cold : String) : Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.expect (inRangeIR (v# 0)) true)
    (.note (.rem "x/pi = kf - C + r; the low bits of kf hold it in steps of 1/128.") <|
     .let_ "kf" (.fma (v# 0) (.f32 0x3ea2f983) (.f32 0x47c00000))
    (.let_ "r" (redIR 0x47c00000)
    (.let_ "i4" (.shl (.and (.bits (v# 1)) (.word 127#32)) 2)
    (.note (.rem "tan(pi*(j/128 + r)) from row j, then the floats on both sides of y, or the cold call.") <|
     .let_ "y" ktanIR
    (nbrF32IR nbrK .zero (g.cold cold (v# 7)))))))
    (g.cold cold (v# 0))

private theorem sel_eval (g : Fn1I) (cold : String) (y r : Binary64) (i : BitVec 32) (kf x : Binary32) :
    (nbrF32IR nbrK .zero (g.cold cold (v# 7)) : Exp [.f64, .u32, .f64, .f32, .f32] _).evalP
        (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons i (.cons r (.cons kf (.cons x .nil))))) =
      ((nbrSel32 (nbrF32 nbrK y) (g.run x)).1, (nbrSel32 (nbrF32 nbrK y) (g.run x)).2, ()) :=
  nbrF32IR_eval nbrK .zero _ (z := g.run x) fun _ _ _ => cold_eval32 g cold _ _

private theorem redIR_eval (w : Nat) (kf x : Binary32) :
    (redIR w : Exp [.f32, .f32] .f64).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons kf (.cons x .nil)) =
      ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0xbdeb1bbead603d8b)
        (ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0x3fd45f306e000000)
          (extF (ExecFloat.Binary.ofNatBits w - kf))) := rfl

theorem tnInIR_run (name : String) (g : Fn1I) (cold : String) (x : Binary32) :
    (⟨name, tnInIR g cold⟩ : Fn1I).run x = tnInFn g.run x := by
  refine run_of_eval32 _ x _ ?_
  unfold tnInIR tnInFn tnInF
  rw [← ite_ends32]
  simp only [Exp.evalP, sel_eval, cold_eval32, ktanIR_eval, redIR_eval, inRangeIR, Env.get]
  rfl

/-- **The enclosure** of the fast path. -/
theorem tnInF_encl {x : Binary32} (h : inRange x = true) {z : Binary32 × Binary32}
    (hz : EnclX z.1 z.2 (Real.tan (F32.val x))) :
    EnclX (tnInF z x).1 (tnInF z x).2 (Real.tan (F32.val x)) := by
  obtain ⟨kf, hb⟩ := ktan_tn h
  obtain ⟨hl, hu, hr⟩ := tnB_rel h
  have hb' := hb.trans hr
  have a := abs_sub_abs_le_abs_sub (val (ktan (tnI x) (redR 0x47c00000 x))) (Real.tan (F32.val x))
  have b := abs_sub_abs_le_abs_sub (Real.tan (F32.val x)) (val (ktan (tnI x) (redR 0x47c00000 x)))
  rw [abs_sub_comm] at b
  refine nbrSel32_enclX (fun hn => nbr_enclX32 (D := 2 ^ 45) (ε := 1 / 2 ^ 33 - 1 / 2 ^ 50) rfl
    (by norm_num) (by norm_num) kf ?_ ?_ ?_ (by norm_num) hn) hz
  · refine le_trans (by norm_num : _ ≤ (1 / 2 ^ 33 : ℝ)) ?_
    linarith only [b, hb', hl]
  · refine le_trans ?_ (by norm_num : (2 ^ 33 : ℝ) ≤ _)
    linarith only [a, hb', hu]
  · exact rel_self hb' (by norm_num) (by norm_num)

/-- **`tanf_in`.** -/
theorem tnInFn_tan {g : Binary32 → Binary32 × Binary32} (hg : TanSpec32In g) :
    TanSpec32In (tnInFn g) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold tnInFn
  · split_ifs with h
    · exact tnInF_encl h (hg.1 x hx)
    · exact hg.1 x hx
  · split_ifs with h
    · exact absurd (inRange_spec h).1 hx
    · exact hg.2.1 x hx
  · split_ifs with h
    · have := (inRange_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this
    · exact hg.2.2 x hx h0

end Mathri.Tan.Row
