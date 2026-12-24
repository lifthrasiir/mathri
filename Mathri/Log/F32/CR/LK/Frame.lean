/-
The frame of a two-stage binary32 program, in any rounding mode: a fast kernel gives a binary64 `r`
and a second one `h` with `r ≤ v ≤ h`, the program returns `y = rnd r` unless `y < rnd h`, and then
runs a slower program instead.

* `isRound_of_bracket`: where the test holds, `y` is the rounding of `v` in the mode of the caller,
  since rounding is monotone. The two ends must not both round to a zero: one of them is at least
  `2^-149` in magnitude, on the side away from zero (`r ≤ -2^-149` or `2^-149 ≤ h`).
* `bracketIR`: the test in MathriIR, with the slow program as a function that is never inlined;
  `bracketIR_evalM` is its meaning.
-/
module

public import Mathri.F64.ModeRound
import Mathri.F32.Grid
import Mathri.F32.Bits
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The rounding to binary32 is monotone and fixes `±2^-149`. -/
private theorem round_min (m : Mode) :
    Model.roundAt F32.fmt ((2 : ℝ) ^ (-149 : ℤ)) m = 2 ^ (-149 : ℤ) ∧
      Model.roundAt F32.fmt (-(2 : ℝ) ^ (-149 : ℤ)) m = -2 ^ (-149 : ℤ) :=
  ⟨Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, -149, by norm_num, by norm_num, by norm_num⟩) _,
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-1, -149, by norm_num, by norm_num, by norm_num⟩) _⟩

/-- `rnd` of a finite binary64 up to `2^127`. -/
private theorem rndM_val (m : Mode) {a : Binary64} (ha : Fin64 a) (hr : |val a| ≤ 2 ^ (127 : ℤ)) :
    F32.Fin32 (rndM m a) ∧ F32.val (rndM m a) = Model.roundAt F32.fmt (val a) m := by
  have hr' : |val a| ≤ (Model.posMaxFinite F32.fmt).toReal :=
    hr.trans (by rw [F32.posMax_eq]; norm_num)
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha hr'
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndM F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

/-- **The bracket test**: `r ≤ v ≤ h`, and the roundings of `r` and `h` in the mode `m` are not
apart, so that of `r` is the rounding of `v`. -/
theorem isRound_of_bracket (m : Mode) {r h : Binary64} {v : ℝ} (fr : Fin64 r) (fh : Fin64 h)
    (h1 : val r ≤ v) (h2 : v ≤ val h) (br : |val r| ≤ 2 ^ (127 : ℤ)) (bh : |val h| ≤ 2 ^ (127 : ℤ))
    (hz : val r ≤ -(2 : ℝ) ^ (-149 : ℤ) ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ val h)
    (ht : ¬ rndM m r < rndM m h) : F32.IsRound m v (rndM m r) := by
  obtain ⟨f1, v1⟩ := rndM_val m fr br
  obtain ⟨f2, v2⟩ := rndM_val m fh bh
  rw [F32.lt_iff f1 f2, not_lt, v1, v2] at ht
  have a1 := Model.roundAt_mono F32.fmt h1 m
  have a2 := Model.roundAt_mono F32.fmt h2 m
  have e : Model.roundAt F32.fmt (val r) m = Model.roundAt F32.fmt v m :=
    le_antisymm a1 (a2.trans ht)
  have eh : Model.roundAt F32.fmt (val h) m = Model.roundAt F32.fmt v m :=
    le_antisymm (ht.trans a1) a2
  have hne : Model.roundAt F32.fmt v m ≠ 0 := by
    obtain ⟨p1, p2⟩ := round_min m
    have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
    rcases hz with hz | hz
    · have := Model.roundAt_mono F32.fmt hz m
      rw [p2, e] at this; linarith only [this, hp]
    · have := Model.roundAt_mono F32.fmt hz m
      rw [p1, eh] at this; linarith only [this, hp]
  have hb : |Model.roundAt F32.fmt v m| ≤ F32.maxR := e ▸ v1 ▸ F32.abs_val_le_max f1
  unfold F32.IsRound
  rw [ite_eq_left hb]
  exact ⟨f1, v1.trans e, fun h0 => absurd h0 hne⟩

/-! ## The program -/

/-- The slow program `f` on `x`, a function that is never inlined. -/
def slowIR (name : String) (f : Fn1) {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32]) name .cold f.body (.tcons x .tnil)

theorem slowIR_evalM (m : Mode) (name : String) (f : Fn1) {Γ : List Ty} (x : Exp Γ .f32)
    (ρ : Env Γ) :
    (slowIR name f x).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      f.runM m (x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

/-- `y = rnd r`, or the slow result where `y < rnd h`; `h` and the slow program see `r` as `v# 1`
and `y` as `v# 0`. -/
def bracketIR {Γ : List Ty} (r : Exp Γ .f64) (h : Exp (.f32 :: .f64 :: Γ) .f64)
    (slow : Exp (.f32 :: .f64 :: Γ) .f32) : Exp Γ .f32 :=
  .let_ r (.let_ (.rnd (v# 0)) (.ite (.expect (.lt (v# 0) (.rnd h)) false) slow (v# 0)))

theorem bracketIR_evalM (m : Mode) {Γ : List Ty} {r : Exp Γ .f64}
    {h : Exp (.f32 :: .f64 :: Γ) .f64} {slow : Exp (.f32 :: .f64 :: Γ) .f32} {ρ : Env Γ}
    {R H : Binary64} {S : Binary32}
    (hr : r.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = R)
    (hh : h.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (rndM m R) (.cons R ρ)) = H)
    (hs : slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (rndM m R) (.cons R ρ)) = S) :
    (bracketIR r h slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      if rndM m R < rndM m H then S else rndM m R := by
  subst hr hh hs
  simp only [bracketIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Log.LK
