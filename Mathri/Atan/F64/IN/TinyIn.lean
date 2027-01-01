/-
The ends of `asin_in` and `acos_in` for the arguments below their kernels, tested for first (`tinyFirstIn`):
`x` and its neighbour away from zero below `2^-26`, `RN(π/2)` and its successor below `2^-55`. The first two are one
addition to the word of `x` each (`asinTinyEnds_eval`), less than the ends of a value and a sign
(`Mathri.F64.endsSF`), which they are.
-/
module

public import Mathri.Atan.Spec
public import Mathri.Atan.F64.SpecWord
public import Mathri.F64.EndsS
public import Mathri.Atan.F64.CR.SqFn
import Mathri.Atan.F64.CR.SqSpec
import Mathri.Atan.F64.IN.Inst

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `e` where `|x|` is below the word `lo`, else the program `c`. -/
def tinyFirstIn (lo : BitVec 64) (e : Exp [.f64] (.tup [.f64, .f64])) (c : Fn1DI) : Fn1DI :=
  ⟨c.name, .ite (.ult (.and (.bits64 (.var .zero)) (.word 0x7fffffffffffffff#64)) (.word lo)) e c.body⟩

/-- `asin_in` below `2^-26`. -/
def asinTinyEnds : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "asin x is just beyond x: x and its neighbour away from zero (zeros: both ends are x).") <|
  .let_ "xw" (.bits64 (.var .zero))
  (.let_ "sg" (.shr (.var .zero) 63)
  (.ite (.expect (.ult (.word 0#64) (.and (.var (.succ .zero)) (.word 0x7fffffffffffffff#64))) true)
    (.tcons (.ofBits64 (.iadd (.var (.succ .zero)) (.var .zero)))
      (.tcons (.ofBits64 (.iadd (.var (.succ .zero)) (.isub (.word 1#64) (.var .zero)))) .tnil))
    (.tcons (.var (.succ (.succ .zero))) (.tcons (.var (.succ (.succ .zero))) .tnil))))

/-- `acos_in` below `2^-55`. -/
def acosTinyEnds : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "acos x is just above RN(pi/2).") (.tcons (.f64 wPI2h) (.tcons (.f64 wPI2hU) .tnil))

private theorem ends_words (w : BitVec 64) :
    (if (0#64).toNat < (w &&& 0x7fffffffffffffff#64).toNat then (w + w >>> 63, w + (1#64 - w >>> 63)) else (w, w)) =
      let nz := ((w &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
      let dn := (nz + (w >>> 63)) >>> 1
      let m := 0#64 - (w >>> 63)
      (w - ((dn ^^^ m) - m), w + (((nz - dn) ^^^ m) - m)) := by
  have hs : w >>> 63 = 0#64 ∨ w >>> 63 = 1#64 := by
    have : (w >>> 63).toNat < 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := w.isLt; omega
    rcases (by omega : (w >>> 63).toNat = 0 ∨ (w >>> 63).toNat = 1) with h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (BitVec.eq_of_toNat_eq h)
  have hm : (w &&& 0x7fffffffffffffff#64).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize w &&& 0x7fffffffffffffff#64 = a at hm
  have hn : (a + 0x7fffffffffffffff#64) >>> 63 = if (0#64).toNat < a.toNat then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, show (0#64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    split_ifs with h
    · rw [show (1#64).toNat = 1 from rfl]; omega
    · rw [show (0#64).toNat = 0 from rfl]; omega
  dsimp only
  rw [hn]
  rcases hs with h | h <;> rw [h] <;> split_ifs with g
  · rw [show (((1#64 + 0#64) >>> 1 ^^^ (0#64 - 0#64)) - (0#64 - 0#64)) = 0#64 by decide,
      show (((1#64 - (1#64 + 0#64) >>> 1) ^^^ (0#64 - 0#64)) - (0#64 - 0#64)) = 1#64 by decide,
      show (1#64 - 0#64) = 1#64 by decide, BitVec.add_zero, BitVec.sub_zero]
  · rw [show (((0#64 + 0#64) >>> 1 ^^^ (0#64 - 0#64)) - (0#64 - 0#64)) = 0#64 by decide,
      show (((0#64 - (0#64 + 0#64) >>> 1) ^^^ (0#64 - 0#64)) - (0#64 - 0#64)) = 0#64 by decide,
      BitVec.add_zero, BitVec.sub_zero]
  · rw [show (((1#64 + 1#64) >>> 1 ^^^ (0#64 - 1#64)) - (0#64 - 1#64)) = -1#64 by decide,
      show (((1#64 - (1#64 + 1#64) >>> 1) ^^^ (0#64 - 1#64)) - (0#64 - 1#64)) = 0#64 by decide,
      show (1#64 - 1#64) = 0#64 by decide, BitVec.sub_eq_add_neg, show -(-1#64) = 1#64 by decide]
  · rw [show (((0#64 + 1#64) >>> 1 ^^^ (0#64 - 1#64)) - (0#64 - 1#64)) = 0#64 by decide,
      show (((0#64 - (0#64 + 1#64) >>> 1) ^^^ (0#64 - 1#64)) - (0#64 - 1#64)) = 0#64 by decide,
      BitVec.add_zero, BitVec.sub_zero]

/-- They are the ends around `x` by the sign of `x`, in every mode. -/
theorem asinTinyEnds_eval (x : Binary64) :
    asinTinyEnds.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((endsSF x (bits64 x)).1, (endsSF x (bits64 x)).2, ()) := by
  have hx : ExecFloat.Binary.ofNatBits (bits64 x).toNat = x := by
    rw [sp64_bits]; exact ExecFloat.Binary.ofNatBits_toNatBits x
  have e := ends_words (bits64 x)
  dsimp only at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  unfold asinTinyEnds endsSF
  rw [show BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = bits64 x from rfl]
  dsimp only at e1 e2 ⊢
  rw [← e1, ← e2]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> simp only [hx]

theorem tinyFirstIn_run (lo : BitVec 64) (e : Exp [.f64] (.tup [.f64, .f64])) (c : Fn1DI) (x : Binary64) :
    (tinyFirstIn lo e c).run x =
      if (absW x).toNat < lo.toNat then
        ((e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
          (e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) else c.run x := by
  unfold tinyFirstIn Fn1DI.run
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

theorem asinTinyIn_spec {c : Fn1DI} (hc : AsinSpec64In c.run) :
    AsinSpec64In (tinyFirstIn 0x3e50000000000000#64 asinTinyEnds c).run := by
  have old : AsinSpec64In (asin64SqInF false (asinAccInF F64.CR.AccData.D)) := asin64SqInF_spec F64.IN.Inst.accInAsin
  have key : ∀ x, (tinyFirstIn 0x3e50000000000000#64 asinTinyEnds c).run x = c.run x ∨
      (tinyFirstIn 0x3e50000000000000#64 asinTinyEnds c).run x = asin64SqInF false (asinAccInF F64.CR.AccData.D) x := by
    intro x
    rw [tinyFirstIn_run]
    split_ifs with h
    · right
      have h' : (absW x).toNat < 0x3e50000000000000 := h
      rw [asinTinyEnds_eval]
      unfold asin64SqInF
      rw [ite_eq_left (h'.trans (by decide)), ite_eq_left h']
    · exact .inl rfl
  refine ⟨fun x fx h1 => ?_, fun x hx => ?_, fun x fx h0 => ?_⟩ <;> rcases key x with k | k <;> rw [k]
  exacts [hc.1 x fx h1, old.1 x fx h1, hc.2.1 x hx, old.2.1 x hx, hc.2.2 x fx h0, old.2.2 x fx h0]

theorem acosTinyIn_spec {c : Fn1DI} (hc : AcosSpec64In c.run) :
    AcosSpec64In (tinyFirstIn 0x3c80000000000000#64 acosTinyEnds c).run := by
  have old : AcosSpec64In (acos64SqInF false (acosAccInF F64.CR.AccData.D)) := acos64SqInF_spec F64.IN.Inst.accIn
  have key : ∀ x, (tinyFirstIn 0x3c80000000000000#64 acosTinyEnds c).run x = c.run x ∨
      (tinyFirstIn 0x3c80000000000000#64 acosTinyEnds c).run x = acos64SqInF false (acosAccInF F64.CR.AccData.D) x := by
    intro x
    rw [tinyFirstIn_run]
    split_ifs with h
    · right
      have h' : (absW x).toNat < 0x3c80000000000000 := h
      unfold acos64SqInF
      rw [ite_eq_left (h'.trans (by decide)), ite_eq_left h']
      rfl
    · exact .inl rfl
  refine ⟨fun x fx h1 => ?_, fun x hx => ?_⟩ <;> rcases key x with k | k <;> rw [k]
  exacts [hc.1 x fx h1, old.1 x fx h1, hc.2 x hx, old.2 x hx]

end Mathri.Atan
