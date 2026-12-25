/-
Positive-normal fast-path wrappers for `pow_in`, `powr_in` and `pown_in` (see
`Mathri.Pow.F64.FastWrap`).
-/
module

public import Mathri.Pow.F64.FastWrap
public import Mathri.Pow.F64.IN.SpecN
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.Shell

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval wMinN w1024)
open Mathri.Exp2 (E64Words absF)

set_option exponentiation.threshold 2000
set_option maxRecDepth 16000

/-! ## Positive-only interval decoder for `in` fast paths -/

/-- `magE64 m false` as a program (positive fast path, no sign branch). -/
def magPosIR64 {Γ : List Ty} (m : Exp Γ .u64) : Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "Ends of a positive result from its word: a top bit set means a single point") <|
  .let_ "m" m (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.let_ "lo" (.ite (.ult (v# 0)
      (.word 0x7fefffffffffffff#64)) (v# 0) (.word 0x7fefffffffffffff#64))
  (.let_ "hi" (.isub (.iadd (v# 0) (.word 1#64)) (.shr (v# 2) 63))
    (.tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (v# 0)) .tnil)))))

private theorem magPosIR64_eval (pool : Nat → Binary32) {Γ : List Ty} (m : Exp Γ .u64) (ρ : Env Γ) :
    (magPosIR64 m).evalP pool ρ = magE64 (m.evalP pool ρ) false := by
  simp only [magPosIR64, magE64, decHi64, decLo64, ofW64, Exp.evalP, Env.get,
    Bool.false_eq_true, ite_false]

/-! ## Fast-path wrapper programs -/

/-- Fast wrapper for `pow_in` / `powr_in`: straight-line on positive normal `x ≠ 1`,
`2^-70 ≤ |y| < 2^64`, `y ≠ 1`, `|th| < 1021`, `e < |d|`, using `magPosIR64`. -/
def powInFastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Fast path of pow_in and powr_in: normal x > 0, x != 1, 2^-70 <= |y| < 2^64,") <|
  .note (.rem "y != 1;") <|
  .note (.rem "the slow function elsewhere") <|
  .ite (pq64FastInIR (.bits64 (v# 1)) (.bits64 (v# 0)) (.and (.bits64 (v# 0))
    (.word 0x7fffffffffffffff#64)))
    (.let_ "a" (.f64 w1024)
    (.let_ "" (v# 2)
    (.note (.rem "(h, l) ~ log2(x) as a double-double") <|
     .unpack (names := ["h", "l"]) (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, x]
    (.note (.rem "Renormalize: hn + ln = h + l") <| .let_ "hn" (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, x]
    (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, x]
    (.note (.rem "Product: th + tl ~ y log2(x)") <| .let_ "th" (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, x]
    (.let_ "tl" (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, x]
    (.note (.rem "Only |th| < 1021 is handled here") <|
     .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe80000000000#64))
      (.let_ "" (v# 1)
      (.note (.rem "exp2 kernel on th: 2^th = 2^ie (thp + fl), ie held in sb above bit 12") <|
       .unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.note (.rem "Apply tl: 2^(th + tl) ~ 2^th (1 + tl log 2)") <|
       .let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- y' = th' + fl': [fl', sb, fl, th', th, ...]
      (.note (.rem "yp + d = thp + flp exactly; e = the error bound of the sum") <|
       .let_ "yp" (.add64 (v# 3) (v# 0))
      -- d = (th' - y') + fl': [y', fl', sb, fl, th', th, ...]
      (.let_ "d" (.add64 (.sub64 (v# 4) (v# 0)) (v# 1))
      -- e = th'·E: [d, y', fl', sb, fl, th', th, tl, th, ln, hn, l, h, x, a, y, x]
      (.let_ "e" (.mul64 (v# 5)
          (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63)
            (.f64 wZ62)))
      (.note (.rem "No grid point within e: the interval is yp or one ulp below,") <|
       .note (.rem "by the sign of d") <|
       .ite (.lt64 (v# 0) (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))))
        (magPosIR64 (.isub (.iadd (.bits64 (v# 2)) (.shl (.shr (v# 4) 12) 52)) (.shr
          (.bits64 (v# 1)) 63)))
        (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody (.tcons (v# 17)
          (.tcons (v# 16) .tnil))))))))))
      (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody (.tcons (v# 9)
        (.tcons (v# 8) .tnil)))))))))))
    (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- Fast wrapper for `pown_in`: positive normal `x ≠ 1`, `0 < |n| ≤ 2^53`, `n ≠ 1`,
`|th| < 1021`, `e < |d|`. -/
def pownInFastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.u64, .f64] (.tup [.f64, .f64])) :
    Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Fast path of pown_in: normal x > 0, x != 1, 0 < |n| <= 2^53, n != 1,") <|
  .note (.rem "so that y = n") <|
  .note (.rem "is exact; the slow function elsewhere") <|
  .ite (pq64FastNInIR (.bits64 (v# 1)) (v# 0))
    -- y = cvt64(n): [y, n, x]
    (.let_ "y" (.cvt64 (v# 0))
    (.let_ "a" (.f64 w1024)
    (.let_ "" (v# 3)
    (.note (.rem "(h, l) ~ log2(x) as a double-double") <|
     .unpack (names := ["h", "l"]) (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, n, x]
    (.note (.rem "Renormalize: hn + ln = h + l") <| .let_ "hn" (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, n, x]
    (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, n, x]
    (.note (.rem "Product: th + tl ~ n log2(x)") <| .let_ "th" (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, n, x]
    (.let_ "tl" (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, n, x]
    (.note (.rem "Only |th| < 1021 is handled here") <|
     .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe80000000000#64))
      (.let_ "" (v# 1)
      (.note (.rem "exp2 kernel on th: 2^th = 2^ie (thp + fl), ie held in sb above bit 12") <|
       .unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.note (.rem "Apply tl: 2^(th + tl) ~ 2^th (1 + tl log 2)") <|
       .let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- y' = th' + fl': [fl', sb, fl, th', th, ...]
      (.note (.rem "yp + d = thp + flp exactly; e = the error bound of the sum") <|
       .let_ "yp" (.add64 (v# 3) (v# 0))
      -- d = (th' - y') + fl': [y', fl', sb, fl, th', th, ...]
      (.let_ "d" (.add64 (.sub64 (v# 4) (v# 0)) (v# 1))
      -- e = th'·E: [d, y', fl', sb, fl, th', th, tl, th, ln, hn, l, h, x, a, y, n, x]
      (.let_ "e" (.mul64 (v# 5)
          (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63)
            (.f64 wZ62)))
      (.note (.rem "No grid point within e: the interval is yp or one ulp below,") <|
       .note (.rem "by the sign of d") <|
       .ite (.lt64 (v# 0) (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))))
        (magPosIR64 (.isub (.iadd (.bits64 (v# 2)) (.shl (.shr (v# 4) 12) 52)) (.shr
          (.bits64 (v# 1)) 63)))
        (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody (.tcons (v# 18)
          (.tcons (v# 17) .tnil))))))))))
      (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody (.tcons (v# 10)
        (.tcons (v# 9) .tnil))))))))))))
    (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-! ## Shell reductions on positive normal inputs -/

private theorem powGIW_on_fast {magF : BitVec 64 → Binary64 → BitVec 64} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powGIW magF x y = magE64 (magF (word64 x) y) false := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hxneg : ¬ (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
    simp only [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  have hay_lt : (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
    simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
  unfold powGIW
  simp only [hax, hxne1, hxneg, hay_lt,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
      omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

private theorem powrGIW_on_fast {magF : BitVec 64 → Binary64 → BitVec 64} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powrGIW magF x y = magE64 (magF (word64 x) y) false := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  unfold powrGIW
  simp only [hax, hxne1,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x8000000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
      omega,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

private theorem pownGIW_on_fast {magF : BitVec 64 → BitVec 64 → BitVec 64} {x : Binary64}
    {n : BitVec 64}
    (hx1 : 1 ≤ (word64 x).toNat) (hx2 : (word64 x).toNat < 0x7ff0000000000000) (hne0 : n ≠ 0#64) :
    pownGIW magF x n = magE64 (magF (word64 x) n) false := by
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hsx : (word64 x &&& 0x8000000000000000#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [sx_toNatD, ite_eq_left (show ExecFloat.Binary.toNatBits x < 2 ^ 63 by
      rw [← ux_toNatD]; omega)]
    rfl
  unfold pownGIW
  simp only [hax, hsx, hne0,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
      omega,
    show (0#64 : BitVec 64) ≠ 0x8000000000000000#64 by decide,
    decide_false, Bool.false_eq_true, ite_false]
  cases decide ((n &&& 1#64) = 1#64) <;> rfl

/-! ## Core equivalence -/

private theorem pcMagInW_on_fast (nf : Bool) (L : L64Words) (E : E64Words)
    (acW : BitVec 64 → Binary64 → BitVec 64) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_ne1 : word64 y ≠ 0x3ff0000000000000#64)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hy_nt : pcTiny y = false)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    let y' := k.1 + fl'
    let d := (k.1 - y') + fl'
    let e := k.1 * pdMA nf (ExecFloat.Binary.abs th) (d64 wZ63) (d64 wZ62)
    e < ExecFloat.Binary.abs d →
      pcMagInW nf L E acW (word64 x) y =
        word64 y' + ((k.2.2 >>> 12) <<< 52) - (word64 d >>> 63) := by
  intro r hn ln th tl k fl' y' d e hlt
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1021_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  have hlog : pdLog nf L (word64 x) = r := by
    rw [pdLog_eq]; unfold pcX pcA
    simp only [hnsub, ofW64_word64, decide_false, Bool.false_eq_true, ite_false]; rfl
  have hhn : pdHn nf L (word64 x) = hn := by unfold pdHn; rw [hlog]
  have hln : pdLn nf L (word64 x) = ln := by unfold pdLn; rw [hlog, hhn]
  have hth_eq : pdTh nf L (word64 x) y = th := by unfold pdTh; rw [hhn]
  have htl_eq : pdTl nf L (word64 x) y = tl := by unfold pdTl; rw [hhn, hln, hth_eq]
  unfold pcMagInW pcCoreInW pcBodyInW pcFastInW
  simp only [hy_ne1, hy_big, hy_nt, hth_eq, htl_eq, decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [ite_true]
  change (if decide (e < absF d) then word64 y' + ((k.2.2 >>> 12) <<< 52) - (word64 d >>> 63)
    else acW (word64 x) y) = _
  have habs : absF d = ExecFloat.Binary.abs d := by
    unfold absF; exact ofBits_abs d
  simp only [habs, decide_eq_true_iff.2 hlt, ↓reduceIte]

private theorem pcMagInFails_on_fast (nf : Bool) (L : L64Words) (E : E64Words)
    (acF : BitVec 64 → Binary64 → Bool) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_ne1 : word64 y ≠ 0x3ff0000000000000#64)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hy_nt : pcTiny y = false)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    let y' := k.1 + fl'
    let d := (k.1 - y') + fl'
    let e := k.1 * pdMA nf (ExecFloat.Binary.abs th) (d64 wZ63) (d64 wZ62)
    e < ExecFloat.Binary.abs d →
      pcMagInFails nf L E acF (word64 x) y = false := by
  intro r hn ln th tl k fl' y' d e hlt
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1021_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  have hlog : pdLog nf L (word64 x) = r := by
    rw [pdLog_eq]; unfold pcX pcA
    simp only [hnsub, ofW64_word64, decide_false, Bool.false_eq_true, ite_false]; rfl
  have hhn : pdHn nf L (word64 x) = hn := by unfold pdHn; rw [hlog]
  have hln : pdLn nf L (word64 x) = ln := by unfold pdLn; rw [hlog, hhn]
  have hth_eq : pdTh nf L (word64 x) y = th := by unfold pdTh; rw [hhn]
  have htl_eq : pdTl nf L (word64 x) y = tl := by unfold pdTl; rw [hhn, hln, hth_eq]
  unfold pcMagInFails pcCoreInFails pcBodyInFails
  simp only [hy_ne1, hy_big, hy_nt, hth_eq, htl_eq, decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [ite_true]
  change (if decide (e < absF d) then false else acF (word64 x) y) = _
  have habs : absF d = ExecFloat.Binary.abs d := by
    unfold absF; exact ofBits_abs d
  simp only [habs, decide_eq_true_iff.2 hlt, ↓reduceIte]

/-! ## Public equivalence theorems -/

private theorem powInFastIR_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] (.tup [.f64, .f64])} {acW : BitVec 64 → Binary64 → BitVec 64}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        magE64 (pcMagInW nf L E acW (word64 x) y) false)
    (x y : Binary64) :
    (powInFastIR nf L E slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  unfold powInFastIR
  simp only [pq64FastInIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs, magPosIR64_eval]
  change (if pq64FastInW (word64 x) (word64 y) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.evalP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastInW (word64 x) (word64 y) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hlt
    · obtain ⟨hf0, hy_ne1⟩ := pq64FastInW_spec hf
      obtain ⟨hx1, _, _, hy1, hy2⟩ := pq64FastW_spec hf0
      rw [hslow x y hf0, pcMagInW_on_fast nf L E acW hx1 hy_ne1 hy2 (pcTiny_false_of_ay hy1)
        (of_decide_eq_true hth) (of_decide_eq_true hlt)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- On the fast path's inputs, `pow`'s run fails where the core does. -/
private theorem powGF_on_fast {magF : BitVec 64 → Binary64 → Bool} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powGF magF x y = magF (word64 x) y := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hxneg : ¬ (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
    simp only [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  unfold powGF
  simp only [hax, hxne1, hxneg,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

/-- On the fast path's inputs, `powr`'s run fails where the core does. -/
private theorem powrGF_on_fast {magF : BitVec 64 → Binary64 → Bool} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powrGF magF x y = magF (word64 x) y := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  unfold powrGF
  simp only [hax, hxne1,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x8000000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

private theorem powInFastIR_fails_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] (.tup [.f64, .f64])} {acF : BitVec 64 → Binary64 → Bool}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        pcMagInFails nf L E acF (word64 x) y)
    (x y : Binary64) :
    (powInFastIR nf L E slowName slowBody).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  unfold powInFastIR
  simp only [pq64FastInIR, magPosIR64, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs,
    l64KerNIR_nf, pdTPIR_fails, pdEKIR_nf, fw_pdMAIR_fails, ite_self, Bool.false_or, Bool.or_false]
  change (if pq64FastInW (word64 x) (word64 y) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.failsP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastInW (word64 x) (word64 y) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hlt
    · obtain ⟨hf0, hy_ne1⟩ := pq64FastInW_spec hf
      obtain ⟨hx1, _, _, hy1, hy2⟩ := pq64FastW_spec hf0
      rw [hslow x y hf0, pcMagInFails_on_fast nf L E acF hx1 hy_ne1 hy2 (pcTiny_false_of_ay hy1)
        (of_decide_eq_true hth) (of_decide_eq_true hlt)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem powInFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powInFastIR nf L E slowName (powIRI (pcInCallIR nf coreName acc L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powIRI (pcInCallIR nf coreName acc L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
  powInFastIR_eq nf L E slowName (acW := pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) acc)
    (fun x y hf => by rw [powIRI_eval (pcInCallIR_ok coreName acc L E), powGIW_on_fast hf]) x y

theorem powrInFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powInFastIR nf L E slowName (powrIRI (pcInCallIR nf coreName acc L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrIRI (pcInCallIR nf coreName acc L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
  powInFastIR_eq nf L E slowName (acW := pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) acc)
    (fun x y hf => by rw [powrIRI_eval (pcInCallIR_ok coreName acc L E), powrGIW_on_fast hf]) x y

theorem powInFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (coreName : String) (x y : Binary64) :
    (powInFastIR nf L E slowName (powIRI (pcInCallIR nf coreName acc L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powIRI (pcInCallIR nf coreName acc L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  refine powInFastIR_fails_eq nf L E slowName
    (acF := pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc) (fun x y hf => ?_) x y
  rw [powIRI_fails (pcInCallIR_fok coreName hacc L E)]
  exact powGF_on_fast hf

theorem powrInFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (coreName : String) (x y : Binary64) :
    (powInFastIR nf L E slowName (powrIRI (pcInCallIR nf coreName acc L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrIRI (pcInCallIR nf coreName acc L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  refine powInFastIR_fails_eq nf L E slowName
    (acF := pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc) (fun x y hf => ?_) x y
  rw [powrIRI_fails (pcInCallIR_fok coreName hacc L E)]
  exact powrGF_on_fast hf

private theorem pownInFastIR_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.u64, .f64] (.tup [.f64, .f64])} {acW : BitVec 64 → Binary64 → BitVec 64}
    (hslow : ∀ x n, pq64FastNInW (word64 x) n = true →
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
        magE64 (pcMagInW nf L E acW (word64 x) (cvt64F n)) false)
    (x : Binary64) (n : BitVec 64) :
    (pownInFastIR nf L E slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons x .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  unfold pownInFastIR
  simp only [pq64FastNInIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs, magPosIR64_eval]
  change (if pq64FastNInW (word64 x) n then _ else
    slowBody.evalP _ (.cons n (.cons x .nil))) = _
  by_cases hf : pq64FastNInW (word64 x) n = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hlt
    · obtain ⟨hf0, hne1⟩ := pq64FastNInW_spec hf
      obtain ⟨hx1, _, _, hsm, hne0⟩ := pq64FastNCRW_spec hf0
      obtain ⟨hy_big, hy_nt, hy_ne1⟩ := cvt64_small_words hsm hne0
      rw [hslow x n hf, pcMagInW_on_fast nf L E acW hx1 (hy_ne1 hne1) hy_big hy_nt
        (of_decide_eq_true hth) (of_decide_eq_true hlt)]
      rfl
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem pownInFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (accP acc : Exp [.u64, .u64, .u64] .u64)
    (coreNameN coreName : String) (x : Binary64) (n : BitVec 64) :
    (pownInFastIR nf L E slowName (pownIRI (pncInCallIR nf coreNameN coreName accP acc L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownIRI (pncInCallIR nf coreNameN coreName accP acc L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  refine pownInFastIR_eq nf L E slowName
    (acW := pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) accP) (fun x n hf => ?_) x n
  obtain ⟨hf0, _⟩ := pq64FastNInW_spec hf
  obtain ⟨_, hx2, _, hsm, hne0⟩ := pq64FastNCRW_spec hf0
  rw [pownIRI_eval (pncInCallIR_ok coreNameN coreName accP acc L E),
    pownGIW_on_fast (by omega) hx2 hne0]
  unfold pncMagInW
  simp only [hsm, ↓reduceIte]

theorem pownInFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (accP acc : Exp [.u64, .u64, .u64] .u64)
    (haccP : ∀ ρ, accP.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (coreNameN coreName : String) (x : Binary64) (n : BitVec 64) :
    (pownInFastIR nf L E slowName (pownIRI (pncInCallIR nf coreNameN coreName accP acc L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownIRI (pncInCallIR nf coreNameN coreName accP acc L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  unfold pownInFastIR
  simp only [pq64FastNInIR, magPosIR64, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs,
    l64KerNIR_nf, pdTPIR_fails, pdEKIR_nf, fw_pdMAIR_fails, ite_self, Bool.false_or, Bool.or_false]
  change (if pq64FastNInW (word64 x) n then _ else
    (pownIRI _).failsP _ (.cons n (.cons x .nil))) = _
  by_cases hf : pq64FastNInW (word64 x) n = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hlt
    · obtain ⟨hf0, _⟩ := pq64FastNInW_spec hf
      obtain ⟨hx1, hx2, _, hsm, hne0⟩ := pq64FastNCRW_spec hf0
      rw [pownIRI_fails (pncInCallIR_fok coreNameN coreName haccP hacc L E)]
      have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
      unfold pownGF pncMagInFails
      simp only [hax, hne0, hsm,
        show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
          simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
        show ¬ (word64 x).toNat < (1#64).toNat by
          simp only [show (1#64).toNat = 1 from rfl]; omega,
        show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
          have := congrArg BitVec.toNat e
          simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
          omega,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hy_big, hy_nt, hy_ne1⟩ := cvt64_small_words hsm hne0
      obtain ⟨-, hne1⟩ := pq64FastNInW_spec hf
      exact (pcMagInFails_on_fast nf L E _ hx1 (hy_ne1 hne1) hy_big hy_nt (of_decide_eq_true hth)
        (of_decide_eq_true hlt)).symm
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

end Mathri.Pow
