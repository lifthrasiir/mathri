/-
The binary32 `cot`, `csc` and `sec` (`Mathri.Special.Cot.Kind`), correctly rounded, and their interval
versions, as MathriIR programs around one binary64 core `coreIR` (round-to-nearest, no FMA):

    ax = bits(x) & 0x7fffffff
    ax listed               the listed binary64, with the sign of `x` for `cot` and `csc`
    ax < 2^-12, cot, csc    r = 1/x; r - (x/3 + 2^-50·r) for `cot`, r + (x/6 + 2^-50·r) for `csc`,
                            and `±2^200` from `2^-128` down, where the result overflows
    ax < 2^-12, sec         1 + 2^-30
    otherwise               the quotient `Mathri.Special.Cot.ndMain`

`2^-50·r` puts the value on the side of `1/x` where the function is: at the powers of two `1/x` is
itself on the 25-bit grid. `mathri_<f>f_cr` rounds the core once (`crFn`), `mathri_<f>f_in` takes its
ends with one comparison and two selects (`inFn`, `Mathri.F32.tail2IR`). `±0` gives `±∞` (`sec`: 1),
and NaN and `±∞` give NaN.
-/
module

public import Mathri.Special.Cot.F32.CR.Quot
public import Mathri.Special.Cot.F32.CR.Huge
public import Mathri.F32.CellPoly
import Mathri.F32.CellInSigned
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.IR Mathri.Sin Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM)

/-! ## The model -/

/-- `1`, `2^-50`, `1/3`, `1/6` and `1 + 2^-30` in binary64. -/
def wOne : Nat := 0x3ff0000000000000
def wEps : Nat := 0x3cd0000000000000
def wThird : Nat := 0x3fd5555555555555
def wSixth : Nat := 0x3fc5555555555555
def wSec : Nat := 0x3ff0000000400000

/-- The core for `0 < |x| < 2^-12`. -/
def tinyF (k : Kind) (x : Binary32) (ax : BitVec 32) : Binary64 :=
  match k with
  | .sec => f64w wSec
  | .cot =>
    if ax.toNat < (0x00200001#32).toNat then
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then f64w wNHuge else f64w wHuge
    else f64w wOne / extF x - (extF x * f64w wThird + f64w wOne / extF x * f64w wEps)
  | .csc =>
    if ax.toNat < (0x00200001#32).toNat then
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then f64w wNHuge else f64w wHuge
    else f64w wOne / extF x + (extF x * f64w wSixth + f64w wOne / extF x * f64w wEps)

/-- The core, with the exceptions `X` (`|x|` as a word, a binary64 in the cell of the result). -/
def coreF (k : Kind) (W : CRWords) (X : List (Nat × Nat)) (x : Binary32) (ux ax : BitVec 32) :
    Binary64 :=
  match cpLook X ax with
  | some z =>
    if k.odd = true ∧ x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then -f64w z else f64w z
  | none =>
    if ax.toNat < (0x39800000#32).toNat then tinyF k x ax else ndMain k W x ux

/-- The word of the result at `±0`. -/
def zeroW (k : Kind) (ux : BitVec 32) : BitVec 32 :=
  if k.odd = true then (if ux = 0#32 then 0x7f800000#32 else 0xff800000#32) else 0x3f800000#32

/-- The model of `mathri_<f>f_cr`. -/
def crF (k : Kind) (W : CRWords) (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then ExecFloat.Binary.ofNatBits (zeroW k ux).toNat
    else rndM .nearest (coreF k W X x ux (ux &&& 0x7fffffff#32))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `mathri_<f>f_in`. -/
def inF (k : Kind) (W : CRWords) (X : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then endsW (zeroW k ux) (zeroW k ux)
    else tail2FM .nearest (coreF k W X x ux (ux &&& 0x7fffffff#32))
  else endsW 0x7fc00000#32 0x7fc00000#32

/-! ## The programs -/

/-- The quotient, with the index at variable 0 and `t` at variable 1. -/
def ndQIR {Γ : List Ty} (k : Kind) (W : CRWords) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  match k with
  | .cot => .div64 (.let_ "" (v# 1) (.let_ "" (.iadd (v# 1) (.word 64#32)) (crKerIR W))) (crKerIR W)
  | .csc => .div64 (.f64 0x3ff0000000000000) (crKerIR W)
  | .sec => .div64 (.f64 0x3ff0000000000000)
      (.let_ "" (v# 1) (.let_ "" (.iadd (v# 1) (.word 64#32)) (crKerIR W)))

private theorem crKerIR_evalN {Γ : List Ty} (pool : Nat → Binary32) (W : CRWords) (i : BitVec 32)
    (t : Binary64) (ρ : Env Γ) :
    (crKerIR W).evalM .nearest pool (.cons i (.cons t ρ)) = crKerF W t i := by
  simp only [crKerIR, Exp.evalM, Env.get, crKerF, crKF]
  rfl

theorem ndQIR_evalN {Γ : List Ty} (k : Kind) (pool : Nat → Binary32) (W : CRWords) (i : BitVec 32)
    (t : Binary64) (ρ : Env Γ) :
    (ndQIR k W).evalM .nearest pool (.cons i (.cons t ρ)) = ndQ k W t i := by
  cases k <;> simp only [ndQIR, Exp.evalM, Env.get, crKerIR_evalN, ndQ] <;> rfl

/-- The reduction below `2^20` (`Mathri.Sin.crRedF`) and the quotient, in the context `[ax, ux, x]`. -/
def ndFastIR (k : Kind) (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ "" (.ext (v# 2))
  (.let_ "" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.let_ "" (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC)))
    (.mul64 (v# 1) (.f64 wMLO)))
  (.let_ "" (.trunc (.bits64 (v# 1)))
    (ndQIR k W))))

theorem ndFastIR_evalN (k : Kind) (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (ndFastIR k W).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
      ndQ k W (crRedF x).1 ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32) := by
  simp only [ndFastIR, Exp.evalM, Env.get, ndQIR_evalN]
  rfl

/-- The 128-bit Payne–Hanek path (`Mathri.Sin.crPHF`) and the quotient, negated for `x < 0` where the
function is odd, in the context `[ax, ux, x]`. -/
def ndSlowIR (k : Kind) (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ "" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.let_ "" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ "" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ "" (.iadd (.imul (v# 4)
      (.table "" W.T0 (v# 3)))
    (.shr (v# 0) 32))
  (.let_ "" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  (.let_ "" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "" (.and (v# 3) (.word 0xff#64))
  (.let_ "" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.let_ "" (.trunc (.shr (v# 3) 56))
  -- q: context [i, t, lb, rem, r, flo, fhi, P0, P1, P2, P3, b, m, ax, ux, x]
  (.let_ "" (ndQIR k W)
    (if k.odd = true then .ite (.lt (v# 16) (.f32 0)) (.neg64 (v# 0)) (v# 0)
      else v# 0))))))))))))))

theorem ndSlowIR_evalN (k : Kind) (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (ndSlowIR k W).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
      if k.odd = true ∧ x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -ndQ k W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2
      else ndQ k W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2 := by
  unfold ndSlowIR
  by_cases h : k.odd = true
  · simp only [h, ite_true, Exp.evalM, Env.get, ndQIR_evalN, decide_eq_true_eq, true_and]
    rfl
  · simp only [h, Bool.false_eq_true, ite_false, Exp.evalM, Env.get, ndQIR_evalN, false_and]
    rfl

/-- The two reductions and the quotient, in the context `[ax, ux, x]`. -/
def ndMainIR (k : Kind) (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .ite (.lt (.abs (v# 2)) (.f32 0x49800000)) (ndFastIR k W) (ndSlowIR k W)

theorem ndMainIR_evalN (k : Kind) (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (ndMainIR k W).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = ndMain k W x ux := by
  simp only [ndMainIR, Exp.evalM, Env.get, ndFastIR_evalN, ndSlowIR_evalN, decide_eq_true_eq, ndMain]

/-- `±2^200` with the sign of `x`, in the context `[ax, ux, x]`. -/
def hugeIR : Exp [.u32, .u32, .f32] .f64 := .ite (.lt (v# 2) (.f32 0)) (.f64 wNHuge) (.f64 wHuge)

/-- The core for `0 < |x| < 2^-12`, in the context `[ax, ux, x]`. -/
def tinyIR (k : Kind) : Exp [.u32, .u32, .f32] .f64 :=
  match k with
  | .sec => .f64 wSec
  | .cot =>
    .ite (.ult (v# 0) (.word 0x00200001#32)) hugeIR
      (.let_ "" (.ext (v# 2)) (.let_ "" (.div64 (.f64 wOne) (v# 0))
        (.sub64 (v# 0) (.add64 (.mul64 (v# 1) (.f64 wThird)) (.mul64 (v# 0) (.f64 wEps))))))
  | .csc =>
    .ite (.ult (v# 0) (.word 0x00200001#32)) hugeIR
      (.let_ "" (.ext (v# 2)) (.let_ "" (.div64 (.f64 wOne) (v# 0))
        (.add64 (v# 0) (.add64 (.mul64 (v# 1) (.f64 wSixth)) (.mul64 (v# 0) (.f64 wEps))))))

theorem tinyIR_evalN (k : Kind) (ax ux : BitVec 32) (x : Binary32) :
    (tinyIR k).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = tinyF k x ax := by
  cases k <;> simp only [tinyIR, hugeIR, Exp.evalM, Env.get, decide_eq_true_eq, tinyF] <;> rfl

/-- The binary64 at the slot of `ax`, with the sign of `x` for an odd function. -/
def excIR (k : Kind) (X : List (Nat × Nat)) (H : ExHash) : Exp [.u32, .u32, .f32] .f64 :=
  if k.odd = true then
    .let_ "" (.ofBits64 (.table "" (cpVals H X) (cpSlotIR H)))
      (.ite (.lt (v# 3) (.f32 0)) (.neg64 (v# 0)) (v# 0))
  else .ofBits64 (.table "" (cpVals H X) (cpSlotIR H))

/-- The core, in the context `[ax, ux, x]`. -/
def coreIR (k : Kind) (W : CRWords) (X : List (Nat × Nat)) (H : ExHash) :
    Exp [.u32, .u32, .f32] .f64 :=
  .ite (.eq (.table "" (cpKeys H X) (cpSlotIR H)) (v# 0)) (excIR k X H)
    (.ite (.ult (v# 0) (.word 0x39800000#32)) (tinyIR k) (ndMainIR k W))

theorem coreIR_evalN (k : Kind) (W : CRWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (ax ux : BitVec 32) (x : Binary32) :
    (coreIR k W X H).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = coreF k W X x ux ax := by
  have hfit : ∀ p0 ∈ X, p0.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p0 hp => (hok.1.1.2 p0 hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ax
  have hlt := H.slot_lt hb ax
  have hs : (ax * H.mul) >>> (32 - H.bits) = H.slot ax := rfl
  have hE : (excIR k X H).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
      if k.odd = true ∧ x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -f64w ((cpVals H X).getD (H.slot ax).toNat 0).toNat
      else f64w ((cpVals H X).getD (H.slot ax).toNat 0).toNat := by
    unfold excIR
    split_ifs with h1 h2 h2 <;>
      simp only [cpSlotIR, Exp.evalM, Env.get, cpVals_length, hs, Nat.mod_eq_of_lt hlt,
        decide_eq_true_eq]
    · rw [ite_eq_left h2.2]
    · rw [ite_eq_right (fun h => h2 ⟨h1, h⟩)]
    · exact absurd h2.1 h1
  unfold coreIR coreF
  simp only [Exp.evalM, Env.get, hE, tinyIR_evalN, ndMainIR_evalN, decide_eq_true_eq]
  simp only [cpSlotIR, Exp.evalM, Env.get, cpKeys_length, hs, Nat.mod_eq_of_lt hlt]
  by_cases hk : (cpKeys H X).getD (H.slot ax).toNat 0 = ax
  · rw [ite_eq_left hk] at hL ⊢
    cases hz : cpLook X ax with
    | none => rw [hz] at hL; simp at hL
    | some z =>
      rw [hz, Option.map_some, Option.some_inj] at hL
      obtain ⟨q, hq, -, e⟩ := F32.cpLook_some' hz
      have hzq : z < 2 ^ 64 := e ▸ hfit q hq
      rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
  · rw [ite_eq_right hk] at hL ⊢
    cases hz : cpLook X ax with
    | none => rfl
    | some z => rw [hz] at hL; simp at hL

/-- The word of the result at `±0`, in the context `[ax, ux, x]`, with its flag. -/
def zeroIR (k : Kind) : Exp [.u32, .u32, .f32] .f32 :=
  if k.odd = true then
    .flag .divByZero (.ofBits (.word 0#32))
      (.ite (.eq (v# 1) (.word 0#32)) (.ofBits (.word 0x7f800000#32)) (.ofBits (.word 0xff800000#32)))
  else .ofBits (.word 0x3f800000#32)

private theorem zeroIR_evalN (k : Kind) (ax ux : BitVec 32) (x : Binary32) :
    (zeroIR k).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = ExecFloat.Binary.ofNatBits (zeroW k ux).toNat := by
  unfold zeroIR zeroW
  split_ifs with h1 h2 <;> simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  · rw [ite_eq_left h2]
  · rw [ite_eq_right h2]

/-- `mathri_<f>f_cr`. -/
def crFn (k : Kind) (W : CRWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, .let_ "" (.bits (v# 0))
    (.let_ "" (.and (v# 0) (.word 0x7fffffff#32))
      (.ite (.ult (v# 0) (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0#32)) (zeroIR k) (.rnd (coreIR k W X H)))
        (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))⟩

/-- `mathri_<f>f_in`. -/
def inFn (k : Kind) (W : CRWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, .let_ "" (.bits (v# 0))
    (.let_ "" (.and (v# 0) (.word 0x7fffffff#32))
      (.ite (.ult (v# 0) (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0#32)) (.let_ "" (zeroIR k) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
          (.let_ "" (coreIR k W X H) tail2IR))
        (.flag .invalid (v# 2) (endsWIR 0x7fc00000#32 0x7fc00000#32))))⟩

/-- **`mathri_<f>f_cr` is the model.** -/
theorem crFn_run (k : Kind) (W : CRWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) : (crFn k W X H name).run = crF k W X := by
  funext x
  rw [← Fn1.runM_nearest]
  unfold crFn Fn1.runM crF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, coreIR_evalN k W hok, zeroIR_evalN]
  rfl

/-- **`mathri_<f>f_in` is the model.** -/
theorem inFn_run (k : Kind) (W : CRWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) :
    (inFn k W X H name).run = fun x => ((inF k W X x).1, (inF k W X x).2.1) := by
  rw [← Fn1I.runM_nearest]
  funext x
  unfold inFn Fn1I.runM inF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, coreIR_evalN k W hok, zeroIR_evalN,
    tail2IR_evalM, endsWIR, endsW]

end Mathri.Special.Cot
