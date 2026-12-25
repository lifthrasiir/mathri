/-
`tanf_in` on the CellPoly kernel of `tanf_cr` (`Mathri.Tan.F32.CR.CellPoly.Fn`), in every rounding
mode:

    ux = bits(x), ax = ux & 0x7fffffff
    ax not finite     → [NaN, NaN]
    ax < 2^-12        → `F32.tinyAboveF` ([x, x] at ±0, [x, x⁺] for x > 0, [x⁻, x] for x < 0)
    otherwise         → the binary32 ends (`Mathri.F32.tail2FM`) of the binary64 `±z` listed for
                        `ax` in `E` with the sign of `x` (`tcpInV`), else of the kernel's
                        `±sn/c` or `±c/sn`

The model is `tcpInF`; `tcpInFn_runM` runs the program in the mode `m`.
-/
module

public import Mathri.Tan.F32.CR.CellPoly.Fn
public import Mathri.F32.EndsSel
public import Mathri.F32.InShell
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tinyAboveF tinyAboveIR)

/-- The binary64 the ends come from, for `2^-12 ≤ |x|` finite: the exception `±z` listed for the
word `ax` of `|x|`, with the sign of `x` (the word `ux`), else the kernel's. -/
noncomputable def tcpInV (m : Mode) (W : TcpWords) (E : List (Nat × Nat)) (x : Binary32) :
    Binary64 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  match cpLook E (ux &&& 0x7fffffff#32) with
  | some z => if ux >>> 31 = 1#32 then -f64w (z % 2 ^ 64) else f64w (z % 2 ^ 64)
  | none => tcpKerM m W x

/-- **The model of the interval program** in the mode `m`. -/
noncomputable def tcpInF (m : Mode) (W : TcpWords) (E : List (Nat × Nat)) (x : Binary32) :
    Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpTiny).toNat then tinyAboveF ux
    else F32.tail2FM m (tcpInV m W E x)
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- `tcpInV` by a perfect hash on `ax` (`v# 0`), with the sign of `ux` (`v# 1`), around the
kernel `k`. -/
def tcpInVIR (H : ExHash) (E : List (Nat × Nat)) (k : Exp [.u32, .u32, .f32] .f64) :
    Exp [.u32, .u32, .f32] .f64 :=
  match E with
  | [] => k
  | _ :: _ =>
    .note (.rem "Exceptions, by a perfect hash on ax: the listed value z replaces the kernel's,") <|
    .note (.rem "with the sign of x.") <|
    .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.let_ "z" (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H)))
        (.let_ "nz" (.neg64 (v# 0))
          (.ite (.eq (.shr (v# 3) 31) (.word 1#32)) (v# 0) (v# 1)))) k

/-- The MathriIR of the interval program. -/
def tcpInIR (W : TcpWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "tanf interval: the two binary32 ends of an enclosure of tan(x) in the current") <|
  .note (.rem "rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wcpTiny)))
      (.note (.rem "Below 2^-12: x and its neighbour away from zero, [x, x] at x = 0.") <|
       .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) tinyAboveIR)
      (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
        (.note (.rem "\ny ~ tan(x) in binary64, then the binary32 ends around it.") <|
         .let_ "y" (tcpInVIR H E (tcpKerIR W)) F32.tail2IR)))
    (endsWIR 0x7fc00000#32 0x7fc00000#32))

/-- The interval program. -/
def tcpInFn (W : TcpWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, tcpInIR W E H⟩

/-! ## The program is the model -/

private theorem tcpRedIR_evalM' (m : Mode) (cs : List Nat) (ax ux : BitVec 32) (x : Binary32) :
    (tcpRedIR cs).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      tcpTailM m cs (tcpRedM m x).1 ((tcpRedM m x).2.setWidth 32) (ux >>> 31) := by
  simp only [tcpRedIR, Exp.evalM, Env.get, tcpTailIR_evalM]
  rfl

private theorem tcpPHIR_evalM' (m : Mode) (W : TcpWords) (ax : BitVec 32) (x : Binary32) :
    (tcpPHIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      tcpTailM m W.cs (tcpPHU m (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
        (tcpPHU m (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31) := by
  simp only [tcpPHIR, Exp.evalM, Env.get, tcpTailIR_evalM]
  rfl

private theorem tcpKerIR_evalM' (m : Mode) (W : TcpWords) (x : Binary32) :
    (tcpKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
          (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      tcpKerM m W x := by
  simp only [tcpKerIR, Exp.evalM, Env.get, decide_eq_true_eq, tcpRedIR_evalM', tcpPHIR_evalM']
  rfl

private theorem tcpInVIR_evalM0 (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp [.u32, .u32, .f32] .f64) (ax ux : BitVec 32)
    (x : Binary32) :
    (tcpInVIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      match cpLook E ax with
      | some z => if ux >>> 31 = 1#32 then -f64w (z % 2 ^ 64) else f64w (z % 2 ^ 64)
      | none => k.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons ax (.cons ux (.cons x .nil))) := by
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ax
  cases E with
  | nil => rfl
  | cons p l =>
    have hlt := H.slot_lt hb ax
    have hs : (ax * H.mul) >>> (32 - H.bits) = H.slot ax := rfl
    simp only [tcpInVIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ax).toNat 0 = ax
    · rw [ite_eq_left hk] at hL
      cases hz : cpLook (p :: l) ax with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        simp only [hk, ↓reduceIte, hL, BitVec.toNat_ofNat]
    · rw [ite_eq_right hk] at hL
      cases hz : cpLook (p :: l) ax with
      | none => exact ite_eq_right hk
      | some z => rw [hz] at hL; simp at hL

private theorem tcpInVIR_evalM (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E = [] ∨ cpHashOK H E = true) (W : TcpWords) (x : Binary32) :
    (tcpInVIR H E (tcpKerIR W)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
          (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      tcpInV m W E x := by
  rcases hok with rfl | hok
  · exact tcpKerIR_evalM' m W x
  rw [tcpInVIR_evalM0 m hok, tcpKerIR_evalM']
  rfl

/-- **The interval program in the mode `m` is the model.** -/
theorem tcpInFn_runM (m : Mode) (W : TcpWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) (x : Binary32) :
    (tcpInFn W E H name).runM m x = ((tcpInF m W E x).1, (tcpInF m W E x).2.1) := by
  unfold tcpInFn Fn1I.runM tcpInIR tcpInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, tcpInVIR_evalM m hok W x,
    F32.tail2IR_evalM]
  simp only [tinyAboveIR, tinyAboveF, endsWIR, endsW, Exp.evalM, Env.get, decide_eq_true_eq]

end Mathri.Tan
