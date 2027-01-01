/-
The ends of `asinhf_in` for a tiny `x` and from `2^22` up, with no branch between the two: `x` and a neighbour, or
the ends cut from the logarithm of `2|x|` (`Mathri.Asinh.F32.IN.Arm`).
-/
module

public import Mathri.Asinh.F32.IN.Arm
public import Mathri.Asinh.F32.CR.Tab.Asinh
public import Mathri.Asinh.F32.IN.TinyEnds
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.Log.F32.CR.LK.Data

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (truncF tinyBelowF)

/-- The kernel from 8 to `2^22`, and from there up. -/
def asLg (m : Mode) (x : Binary32) : Binary64 :=
  a64Sgn (lgM m lgW false (extM m (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat))) (extM m x)
def asLh (m : Mode) (x : Binary32) : Binary64 :=
  a64Sgn (lhM m lgW (ExecFloat.Binary.ofNatBits (absW (extM m x)).toNat)) (extM m x)

/-- The ends for `0 < |x| < 2^-12`, and from `2^22` up. -/
def asFar (m : Mode) (f : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat then
    truncF wTl (asLh m x) (f x) |> fun p =>
      if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then f x else p
  else f x

/-- `asFar`, in the context `[ax, ux, x]`. -/
def asFarIR (g : Fn1I) (cold : String) : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.note (.rem "\nBelow 2^-12 and from 2^22 up, with no branch between them: x and a neighbour, and") <|
     .note (.rem "the ends from the logarithm of 2|x|, which does not count for a tiny input") <|
     .let_ "xd" (.ext (v# 2))
     (.let_ "y" (flipIR (lhIR lgW (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (v# 0))
     (.let_ "b" (.bits64 (v# 0))
     -- [b, y, xd, ax, ux, x]
     (.ite (.expect (.ult (.word (wTl + wTl - 1#32))
         (.and (.iadd (.trunc (v# 0)) (.word wTl)) (.word 0x1fffffff#32))) true)
       (.let_ "q" (.trunc (.shr (v# 0) 29))
       (.let_ "bias" (.ite (.ult (.trunc (.shr (v# 1) 32)) (.word 0x80000000#32)) (.word 0x40000000#32)
         (.word 0xc0000001#32))
       -- [bias, q, b, y, xd, ax, ux, x]
       (.let_ "n" (.shr (v# 6) 31)
       (.let_ "lo" (.iadd (v# 2) (v# 1))
       (.let_ "hi" (.iadd (v# 3) (.xor (v# 2) (.word 1#32)))
       -- [hi, lo, n, bias, q, b, y, xd, ax, ux, x]
       (.let_ "lt" (.isub (v# 9) (.isub (.word 1#32) (v# 2)))
       (.let_ "ht" (.isub (v# 10) (v# 3))
       (.tcons (.ofBits (.ite (.ult (v# 10) (.word 0x39800000#32)) (v# 1) (v# 3)))
         (.tcons (.ofBits (.ite (.ult (v# 10) (.word 0x39800000#32)) (v# 0) (v# 2))) .tnil)))))))))
       (g.cold cold (v# 5))))))
    (.note (.rem "0, infinity and NaN") (g.cold cold (v# 2)))

private theorem pair_ite {c : Prop} [Decidable c] {A B : Binary32} {z : Binary32 × Binary32} :
    (if c then (A, B, ()) else (z.1, z.2, ())) =
      ((if c then (A, B) else z).1, (if c then (A, B) else z).2, ()) := by
  split_ifs <;> rfl

theorem asFarIR_evalM (m : Mode) {g : Fn1I} (hg : Tiny32 tinyBelowF (g.runM m)) (cold : String)
    (x : Binary32) : (asFarIR g cold).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (F32.wordOf x &&& 0x7fffffff#32) (.cons (F32.wordOf x) (.cons x .nil))) =
      ((asFar m (g.runM m) x).1, (asFar m (g.runM m) x).2, ()) := by
  have hc : ∀ {Γ : List Ty} (e : Exp Γ .f32) (ρ : Env Γ), (g.cold cold e).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((g.runM m (e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (g.runM m (e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := fun _ _ => rfl
  have hn : 1 ≤ (F32.wordOf x &&& 0x7fffffff#32).toNat → (F32.wordOf x &&& 0x7fffffff#32).toNat < 0x39800000 →
      tinyBelowF (F32.wordOf x) = (ExecFloat.Binary.ofNatBits (F32.wordOf x - (1#32 - F32.wordOf x >>> 31)).toNat,
        ExecFloat.Binary.ofNatBits (F32.wordOf x - F32.wordOf x >>> 31).toNat, ()) := fun h1 _ =>
    tinyBelowF_shift h1
  simp only [asFarIR, flipIR, Exp.evalM, Env.get, lhIR_evalM, hc, decide_eq_true_eq]
  unfold asFar
  by_cases h1 : ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat
  swap
  · simp only [h1, ↓reduceIte]
  simp only [h1, ↓reduceIte]
  by_cases h2 : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
  · simp only [h2, ↓reduceIte]
    have h3 : 1 ≤ (F32.wordOf x &&& 0x7fffffff#32).toNat := by
      rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl] at h1
      omega
    have e := hn h3 h2
    rw [hg x h2, e]
    split_ifs <;> rfl
  · simp only [h2, ↓reduceIte]
    unfold truncF F32.truncOK asLh F32.normalEndsQ F32.endsW
    dsimp only
    simp only [decide_eq_true_eq]
    exact pair_ite

end Mathri.Asinh.Tab
