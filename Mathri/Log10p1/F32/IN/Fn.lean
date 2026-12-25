/-
`mathri_log10p1f_in` on the kernel of `mathri_log10p1f_cr` (`Mathri.Log10p1.l1KerDIR`), in every
rounding mode, as a MathriIR program and its Lean model:

    ux = bits(x)
    -1 < x, x ≠ ±0, finite:
      x = 10^k - 1 (k = 1 … 7)   [k, k]        (the tables `exW`, `exK` of `log10p1f_cr`)
      otherwise                   the ends of ±K, or of the binary64 listed for `ux`, with the sign
                                  of `x` (`Mathri.Asinh.cpSTailFM`)
    |x| = 2^-149, 2^-148          [+0, 2^-149] for x > 0, [-2^-149, -0] for x < 0
    ±0, +∞, NaN of positive sign  [x, x]
    x = -1                        [-∞, -∞]
    otherwise                     [NaN, NaN]

The kernel path starts at `|x| = 3·2^-149`: below, `|log10(1 + x)| < 2^-149`.
-/
module

public import Mathri.Log10p1.F32.FnPos
public import Mathri.Asinh.F32.IN.CellFn

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR)

/-- The model of `mathri_log10p1f_in` in the mode `m`. -/
noncomputable def l1InF (m : Mode) (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ux.toNat < (0xbf800000#32).toNat then
    if ((ux &&& 0x7fffffff#32) - 3#32).toNat < (0x7f7ffffd#32).toNat then
      if ux = exW.getD (exSlot ux) 0 then
        endsW (exK.getD (exSlot ux) 0) (exK.getD (exSlot ux) 0)
      else cpSTailFM m E (sgnW ux) ux (l1KerM m W ux (sgnW ux))
    else if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (2#32).toNat then
      (if ux.toNat < (0x80000000#32).toNat then endsW 0#32 1#32
       else endsW 0x80000001#32 0x80000000#32)
    else (x, x, ())
  else if ux = 0xbf800000#32 then endsW 0xff800000#32 0xff800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The MathriIR of `mathri_log10p1f_in`. -/
def l1InIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Interval [lo, hi] enclosing log10(1 + x), in every rounding mode.") <|
  -- [ux, x]
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (v# 0) (.word 0xbf800000#32))
    (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 3#32)) (.word 0x7f7ffffd#32))
      -- [slot, ux, x]
      (.note (.rem "\nExact cases x = 10^k - 1 (k = 1..7): [k, k]. Bits 24..27 of the word") <|
       .note (.rem "index the two tables.") <|
      .let_ "slot" (.and (.shr (v# 0) 24) (.word 15#32))
        (.ite (.eq (v# 1) (.table "" exW (v# 0)))
          (.let_ "k" (.ofBits (.table "" exK (v# 0))) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
          -- [sw, slot, ux, x], then [key, sw, slot, ux, x]
          (.note (.rem "sw: all ones for negative x, else zero. The ends are those of +-K,") <|
           .note (.rem "with the sign of x, or of a value listed for this word.") <|
            .let_ "sw" (.isub (.word 0#32) (.shr (v# 1) 31)) (.let_ "key" (v# 2)
            (cpSTailIR H E (l1KerDIR W))))))
      (.note (.rem "\n|x| = 2^-149 or 2^-148: the result lies between a signed zero and 2^-149.") <|
       .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 2#32))
        (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0#32 1#32)
          (endsWIR 0x80000001#32 0x80000000#32))
        (.note (.rem "+-0, +inf and NaNs of positive sign: [x, x]") <|
          .tcons (v# 1) (.tcons (v# 1) .tnil))))
    (.note (.rem "\nx = -1: [-inf, -inf]. x < -1 and NaNs of negative sign: [NaN, NaN].") <|
     .ite (.eq (v# 0) (.word 0xbf800000#32)) (endsWIR 0xff800000#32 0xff800000#32)
      (endsWIR 0x7fc00000#32 0x7fc00000#32)))

/-- `mathri_log10p1f_in`. -/
def l1InFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, l1InIR W E H⟩

/-- The test of the kernel path implies that of `mathri_log10p1f_cr`. -/
theorem ax_mid3 {u : BitVec 32} (h : ((u &&& 0x7fffffff#32) - 3#32).toNat < (0x7f7ffffd#32).toNat) :
    ((u &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat := by
  generalize u &&& 0x7fffffff#32 = a at h ⊢
  have := a.isLt
  rw [BitVec.toNat_sub] at h ⊢
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

private theorem exSlot_eq (u : BitVec 32) :
    (u >>> 24 &&& 15#32).toNat % exW.length = exSlot u := rfl

private theorem exSlotK_eq (u : BitVec 32) :
    (u >>> 24 &&& 15#32).toNat % exK.length = exSlot u := rfl

set_option maxRecDepth 8000 in
/-- **`mathri_log10p1f_in` in the mode `m` is its model.** -/
theorem l1InFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (l1InFn W E H name).runM m x = ((l1InF m W E x).1, (l1InF m W E x).2.1) := by
  unfold l1InFn Fn1I.runM l1InIR l1InF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpSTailIR_evalM m hok, l1KerDIR_evalM,
    endsWIR, endsW, exSlot_eq, exSlotK_eq]
  by_cases h1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0xbf800000#32).toNat
  · by_cases h2 : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) -
        3#32).toNat < (0x7f7ffffd#32).toNat
    · simp only [h1, h2, ite_true, l1KerDM_eq m W _ (ax_mid3 h2)]
      split_ifs <;> rfl
    · simp only [h1, h2, ite_true, ite_false]
  · simp only [h1, ite_false]

end Mathri.Log10p1
