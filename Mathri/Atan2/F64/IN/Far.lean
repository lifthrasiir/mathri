/-
The far quotients of the binary64 `atan2_in` with FMA, for the frame `Mathri.Atan2.flatIR`, as
`Mathri.Atan2.farIR`: the ends of the quadrant's constant, or the tiny branch, and the program itself,
inlined, elsewhere (`farInIR_run`).
-/
module

public import Mathri.Atan2.F64.Far
public import Mathri.Atan2.F64.IN.Fn

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (A64CRWords wPI2h wPIh)

/-- The ends of the magnitude. -/
def farMagInIR : Exp Flat (.tup [.f64, .f64]) :=
  .ite (.ult (v# 5) (.word 0x8000000000000000#64))
    (.ite (v# 2) (a2UpIR wPI2h)
      (.let_ "a" (.note (.rem "x > 0, |y/x| below about 2^-55: the tiny branch.") (.ofBits64 (v# 1)))
          (.let_ "b" (.ofBits64 (v# 1)) (.let_ "aw" (v# 3) (.let_ "bw" (v# 3) a2TinyInIR)))))
    (.ite (v# 2) (a2UpIR wPI2h) (a2UpIR wPIh))

/-- The far quotients, and the program `S` for the rest. -/
def farInIR (S : Exp [.f64, .f64] (.tup [.f64, .f64])) (name : String) : Exp Flat (.tup [.f64, .f64]) :=
  .ite (.expect (.ult (.or (.or (.isub (v# 1) (.word 1#64)) (.isub (v# 0) (.word 0x0380000000000000#64)))
      (.or (.isub (.word 0x7fefffffffffffff#64) (v# 0))
        (.isub (.isub (v# 0) (v# 1)) (.word 0x0370000000000000#64)))) (.word 0x8000000000000000#64)) true)
    (.ite (.ult (v# 6) (.word 0x8000000000000000#64)) farMagInIR (.unpack (names := ["lo", "hi"]) farMagInIR a2NegIR))
    (restIR S name)

/-- The magnitude's ends on the words. -/
def farMagIn (y x : Binary64) : Binary64 × Binary64 :=
  if (bits64 x).toNat < (0x8000000000000000#64).toNat then
    (if (absW x).toNat < (absW y).toNat then a2Up (d64 wPI2h)
      else a2TinyIn (d64 (absW y).toNat) (d64 (absW x).toNat))
  else (if (absW x).toNat < (absW y).toNat then a2Up (d64 wPI2h) else a2Up (d64 wPIh))

private theorem farMagInIR_eval (y x : Binary64) :
    farMagInIR.eval (flatEnv y x) = ((farMagIn y x).1, (farMagIn y x).2, ()) := by
  have ht : ∀ (a b : BitVec 64) (ρ : Env Flat), a2TinyInIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons b (.cons a (.cons (d64 b.toNat) (.cons (d64 a.toNat) ρ)))) =
      ((a2TinyIn (d64 a.toNat) (d64 b.toNat)).1, (a2TinyIn (d64 a.toNat) (d64 b.toNat)).2, ()) :=
    fun a b ρ => by
      have := a2TinyInIR_ok (fun w => ExecFloat.Binary.ofNatBits w) (d64 a.toNat) (d64 b.toNat) ρ
      rwa [bits_d64, bits_d64] at this
  unfold farMagIn flatEnv flatLo flatHi Exp.eval
  simp only [farMagInIR, Exp.evalP, Env.get, ht, decide_eq_true_eq]
  split_ifs <;> rfl

theorem farInIR_eval (S : Exp [.f64, .f64] (.tup [.f64, .f64])) (name : String) (y x : Binary64) :
    (farInIR S name).eval (flatEnv y x) =
      if (farT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat then
        (if (bits64 y).toNat < (0x8000000000000000#64).toNat then
          ((farMagIn y x).1, (farMagIn y x).2, ())
        else ((a2Neg (farMagIn y x)).1, (a2Neg (farMagIn y x)).2, ()))
      else S.eval (.cons x (.cons y .nil)) := by
  have h2 : (Exp.unpack farMagInIR a2NegIR).eval (flatEnv y x) =
      ((a2Neg (farMagIn y x)).1, (a2Neg (farMagIn y x)).2, ()) := by
    have h : (Exp.unpack farMagInIR a2NegIR).eval (flatEnv y x) =
        a2NegIR.eval (Env.pushT (ts := [.f64, .f64]) (farMagInIR.eval (flatEnv y x)) (flatEnv y x)) := rfl
    rw [h, farMagInIR_eval]
    rfl
  rw [← h2, ← farMagInIR_eval, ← restIR_eval S name]
  unfold flatEnv farT Exp.eval
  simp only [farInIR, Exp.evalP, Env.get, decide_eq_true_eq]

/-- **The far quotients of `atan2_in`** are the program's own. -/
theorem farInIR_run (fm : Bool) (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) (name nm : String)
    (y x : Binary64) :
    (farInIR (atan2InFn fm W w nm).body name).eval (flatEnv y x) =
      (((atan2InFn fm W w nm).run y x).1, ((atan2InFn fm W w nm).run y x).2, ()) := by
  rw [farInIR_eval]
  split_ifs with h hs
  · rw [atan2InFn_run, far_run fm W _ h, ite_eq_left hs]
  · rw [atan2InFn_run, far_run fm W _ h, ite_eq_right hs]
  · rfl
where
  far_run (fm : Bool) (W : A64CRWords) (acc : Binary64 → Binary64 → Bool → Bool → Binary64) {y x : Binary64}
      (h : (farT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat) :
      atan2GIn (a2GenIn fm W acc) y x = if (bits64 y).toNat < (0x8000000000000000#64).toNat then farMagIn y x
        else a2Neg (farMagIn y x) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := far_words h
    have e : a2MagIn (a2GenIn fm W acc) (bits64 x) (absW x) (absW y) = farMagIn y x := by
      unfold a2MagIn a2GenIn
      rw [ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6]
      exact a2GenK_far a2Up a2TinyIn _ h
    unfold atan2GIn
    dsimp only
    rw [ite_eq_left h1, ite_eq_left h2, e]

end Mathri.Atan2
