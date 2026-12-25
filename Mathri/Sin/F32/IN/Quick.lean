/-
`sinf_in` and `cosf_in` in round-to-nearest for `2^-12 ≤ |x| < 2^10`: the value `y` of the row kernel of
`_cr` before its last rounding (`Mathri.Sin.Row.ksin_sc`), and the neighbour test on it
(`Mathri.F32.nbrF32IR`), whose half width `(1/2 - 2^-12)` units leaves `y` an error of `2^-36`,
relative, against the `2^-37` of the kernel (`Mathri.Sin.Row.scB_rel`). No axiom is used.

One input in about 1000 fails the test. It and every input outside the range run another program `g`,
as do the other rounding modes (`Mathri.F32.dualInFn`).
-/
module

public import Mathri.Sin.F32.CR.RowFn
public import Mathri.F32.NbrIR
public import Mathri.IR.Cold
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nbrF32 nbrF32IR nbrF32IR_eval nbrSel32 nbrSel32_enclX nbr_enclX32 EnclX)

/-- `24·2^52 + 2^42`: half a unit, less `2^-11` of it. -/
def nbrK : BitVec 64 := 0x0180040000000000#64

/-- The ends on the fast path, `z` where the test fails. -/
def scInF (c : Bool) (z : Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  nbrSel32 (nbrF32 nbrK (ksin (scI c x) (redR (scC c) x))) z

/-- The whole function in round-to-nearest, with `g` as its slow path. -/
def scInFn (c : Bool) (g : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if inRange x then scInF c (g x) x else g x

/-- The program in round-to-nearest. -/
def scInIR (c : Bool) (g : Fn1I) (cold : String) : Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.expect (inRangeIR (v# 0)) true)
    (.note (.rem "x/pi (+ 1/2 for cos) = kf - C + r; the low bits of kf hold it in steps of 1/64.") <|
     .let_ "kf" (.fma (v# 0) (.f32 0x3ea2f983) (.f32 (scC c)))
    (.let_ "r" (redIR (scC c))
    (.let_ "i8" (.shl (.and (.bits (v# 1)) (.word 127#32)) 3)
    (.note (.rem "sin(pi*(j/64 + r)) from row j, then the floats on both sides of y, or the cold call.") <|
     .let_ "y" ksinIR
    (nbrF32IR nbrK .zero (g.cold cold (v# 7)))))))
    (g.cold cold (v# 0))

theorem run_of_eval32 (f : Fn1I) (x : Binary32) (p : Binary32 × Binary32)
    (h : f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (p.1, p.2, ())) :
    f.run x = p := by
  have e : f.run x = ((f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
    (f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) := (rfl)
  rw [e, h]

theorem ite_ends32 {c : Prop} [Decidable c] (p q : Binary32 × Binary32) :
    (if c then (p.1, p.2, ()) else (q.1, q.2, ()) : Binary32 × Binary32 × Unit) =
      ((if c then p else q).1, (if c then p else q).2, ()) := by split_ifs <;> rfl

theorem cold_eval32 {Γ : List Ty} (f : Fn1I) (n : String) (x : Exp Γ .f32) (ρ : Env Γ) :
    (f.cold n x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((f.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (f.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := (rfl)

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

theorem scInIR_run (name : String) (c : Bool) (g : Fn1I) (cold : String) (x : Binary32) :
    (⟨name, scInIR c g cold⟩ : Fn1I).run x = scInFn c g.run x := by
  refine run_of_eval32 _ x _ ?_
  unfold scInIR scInFn scInF
  rw [← ite_ends32]
  simp only [Exp.evalP, sel_eval, cold_eval32, ksinIR_eval, redIR_eval, inRangeIR, Env.get]
  rfl

/-- The kernel's value within `ε` of `Y`, relative to `Y`, is so relative to itself. -/
theorem rel_self {y Y ε δ : ℝ} (h : |y - Y| ≤ ε * |Y|) (h1 : ε ≤ δ * (1 - ε)) (hδ : 0 ≤ δ) :
    |y - Y| ≤ δ * |y| := by
  have a := abs_sub_abs_le_abs_sub Y y
  rw [abs_sub_comm Y] at a
  have b := mul_le_mul_of_nonneg_right h1 (abs_nonneg Y)
  have c := mul_le_mul_of_nonneg_left (by linarith only [a, h] : (1 - ε) * |Y| ≤ |y|) hδ
  linarith only [h, b, c]

/-- **The enclosure** of the fast path. -/
theorem scInF_encl {c : Bool} {x : Binary32} (h : inRange x = true) {z : Binary32 × Binary32}
    (hz : EnclX z.1 z.2 (scR c (F32.val x))) :
    EnclX (scInF c z x).1 (scInF c z x).2 (scR c (F32.val x)) := by
  obtain ⟨kf, hb⟩ := ksin_sc (c := c) h
  obtain ⟨hl, hr⟩ := scB_rel (c := c) h
  have hb' := hb.trans hr
  have h1 : |scR c (F32.val x)| ≤ 1 := by
    cases c
    exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
  have a := abs_sub_abs_le_abs_sub (val (ksin (scI c x) (redR (scC c) x))) (scR c (F32.val x))
  have b := abs_sub_abs_le_abs_sub (scR c (F32.val x)) (val (ksin (scI c x) (redR (scC c) x)))
  rw [abs_sub_comm] at b
  refine nbrSel32_enclX (fun hn => nbr_enclX32 (D := 2 ^ 42) (ε := 1 / 2 ^ 36 - 1 / 2 ^ 50) rfl
    (by norm_num) (by norm_num) kf ?_ ?_ ?_ (by norm_num) hn) hz
  · refine le_trans (by norm_num : _ ≤ (1 / 2 ^ 33 : ℝ)) ?_
    linarith only [b, hb', hl]
  · refine le_trans ?_ (by norm_num : (3 : ℝ) ≤ _)
    linarith only [a, hb', h1]
  · exact rel_self hb' (by norm_num) (by norm_num)

private theorem range_not_nan {x : Binary32} (hx : ¬ F32.Fin32 x) : inRange x = false :=
  Bool.eq_false_iff.2 fun h => hx (inRange_spec h).1

/-- **`sinf_in`.** -/
theorem scInFn_sin {g : Binary32 → Binary32 × Binary32} (hg : Mathri.Sin.SinSpec32In g) :
    Mathri.Sin.SinSpec32In (scInFn false g) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold scInFn
  · split_ifs with h
    · exact scInF_encl (c := false) h (hg.1 x hx)
    · exact hg.1 x hx
  · rw [range_not_nan hx]; exact hg.2.1 x hx
  · split_ifs with h
    · have := (inRange_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this
    · exact hg.2.2 x hx h0

/-- **`cosf_in`.** -/
theorem scInFn_cos {g : Binary32 → Binary32 × Binary32} (hg : Mathri.Cos.CosSpec32In g) :
    Mathri.Cos.CosSpec32In (scInFn true g) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> unfold scInFn
  · split_ifs with h
    · exact scInF_encl (c := true) h (hg.1 x hx)
    · exact hg.1 x hx
  · rw [range_not_nan hx]; exact hg.2 x hx

end Mathri.Sin.Row
