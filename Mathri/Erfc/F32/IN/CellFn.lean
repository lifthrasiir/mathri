/-
`mathri_erfcf_in` on the kernel value of `mathri_erfcf_cr` (`Mathri.Erfc.erfcValG`), in every
rounding mode, as a MathriIR program and its Lean model, for any Horner scheme `HM` and `e^X` by
`EF` (without FMA `Mathri.Exp10m1.hornerM` and `Mathri.Exp.expE`, with FMA `hornerFM` and
`Mathri.Erfc.expEF`):

    ux = bits(x); ax = ux & 0x7fffffff
    ax = 0                  [1, 1]
    ax < +∞                 the ends of the binary64 `v`: the one listed for the word `ux` among
                            the exceptions of the `_cr` program, or the kernel value
                              v < 2^-149   [+0, 2^-149]
                              otherwise    `Mathri.F32.tail2FM`, one comparison and two selects
    +∞                      [+0, +0]
    -∞                      [2, 2]
    NaN                     [NaN, NaN]

`erfc x` is positive, so the ends from the first line of the middle case are `[+0, 2^-149]` where
`erfc x < 2^-149`, in the subnormal tail beyond `x ≈ 10.02` (the kernel value of `x ≥ 10.0625` is
`2^-200`), where the cell lemmas of `Mathri.F32.EndsSel` do not apply.
-/
module

public import Mathri.Erfc.F32.Fn
public import Mathri.Erfc.F32.FmaFn
public import Mathri.F32.EndsSel
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM)

/-- `2^-149` as a binary64 word. -/
def w149 : Nat := 0x36a0000000000000

/-- The binary64 of the exception listed for `ux`, or `y`. -/
def erfcZ (E : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) : Binary64 :=
  match cpLook E ux with
  | some z => f64w z
  | none => y

/-- The ends of the binary64 `v` of a positive result: `[+0, 2^-149]` below `2^-149`, where the
cells of the 25-bit grid do not apply, and otherwise those of `Mathri.F32.tail2FM`. -/
def erfcEnds (m : Mode) (v : Binary64) : Ends32 :=
  if decide (v < f64w w149) then endsW 0#32 1#32 else tail2FM m v

/-- `erfcZ`, as a program on `ux` in `v# 0`, the kernel `k`. -/
def erfcZIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f64) :
    Exp (.u32 :: Γ) .f64 :=
  match E with
  | [] => k
  | _ :: _ =>
    .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H))) k

/-- `erfcEnds`, on the binary64 in front of the context. -/
def erfcEndsIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  .ite (.lt64 (v# 0) (.f64 w149)) (endsWIR 0#32 1#32) tail2IR

/-- The ends of `erfcZ`, as a program on `ux` in `v# 0`, the kernel `k`. -/
def erfcTailIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f64) :
    Exp (.u32 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "v = binary64 value of erfc(x) (or the listed hard case). Its ends are [+0, 2^-149]\nbelow 2^-149, else the two binary32 neighbours around v.") <|
  .let_ "v" (erfcZIR H E k) erfcEndsIR

theorem erfcZIR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp (.u32 :: Γ) .f64) (ux : BitVec 32) (ρ : Env Γ) :
    (erfcZIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      erfcZ E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  unfold erfcZ
  cases E with
  | nil => rfl
  | cons p l =>
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [erfcZIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ux).toNat 0 = ux
    · rw [ite_eq_left hk] at hL
      rw [ite_eq_left hk]
      cases hz : cpLook (p :: l) ux with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, -, e⟩ := F32.cpLook_some' hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
    · rw [ite_eq_right hk] at hL
      rw [ite_eq_right hk]
      cases hz : cpLook (p :: l) ux with
      | none => rfl
      | some z => rw [hz] at hL; simp at hL

theorem erfcTailIR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp (.u32 :: Γ) .f64) (ux : BitVec 32) (ρ : Env Γ) :
    (erfcTailIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      erfcEnds m (erfcZ E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ))) := by
  simp only [erfcTailIR, Exp.evalM, erfcZIR_evalM m hok]
  unfold erfcEndsIR erfcEnds
  simp only [Exp.evalM, Env.get, endsWIR, endsW, tail2IR_evalM]

/-! ## The model and the program -/

/-- The model of `mathri_erfcf_in` in the mode `m`, for `HM` and `EF`. -/
noncomputable def erfcInG (HM : Mode → Binary64 → List Nat → Binary64)
    (EF : List (BitVec 64) → Mode → Binary64 → Binary64) (m : Mode) (WE : Erf.ErfWords)
    (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then endsW 0x3f800000#32 0x3f800000#32
    else erfcEnds m (erfcZ X ux (erfcValG HM EF m WE TE W ux))
  else
    if ux = 0x7f800000#32 then endsW 0#32 0#32
    else if ux = 0xff800000#32 then endsW 0x40000000#32 0x40000000#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-- The MathriIR of `mathri_erfcf_in` around the kernel value `val` (in the context `[ux, x]`). -/
def erfcInIR (X : List (Nat × Nat)) (H : ExHash) (val : Exp [.u32, .f32] .f64) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Bounds lo, hi with erfc(x) between them.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.note (.rem "x = +-0: erfc(x) = 1 exactly")
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (endsWIR 0x3f800000#32 0x3f800000#32)
      (erfcTailIR H X val)))
    (.note (.rem "+inf gives [+0, +0], -inf gives [2, 2], NaN gives [NaN, NaN]")
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0#32 0#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0x40000000#32 0x40000000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32)))))

/-- The program. -/
def erfcInFn (X : List (Nat × Nat)) (H : ExHash) (val : Exp [.u32, .f32] .f64) (name : String) :
    Fn1I :=
  ⟨name, erfcInIR X H val⟩

/-- **The program in the mode `m` is the model**, when `val` evaluates to the kernel value. -/
theorem erfcInFn_runM (m : Mode) (HM : Mode → Binary64 → List Nat → Binary64)
    (EF : List (BitVec 64) → Mode → Binary64 → Binary64) (WE : Erf.ErfWords)
    (TE : List (BitVec 64)) (W : ErfcWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) {val : Exp [.u32, .f32] .f64}
    (hs : ∀ (ux : BitVec 32) (x : Binary32),
      val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
        erfcValG HM EF m WE TE W ux)
    (name : String) (x : Binary32) :
    (erfcInFn X H val name).runM m x =
      ((erfcInG HM EF m WE TE W X x).1, (erfcInG HM EF m WE TE W X x).2.1) := by
  unfold erfcInFn Fn1I.runM erfcInIR erfcInG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, erfcTailIR_evalM m hok, hs, endsWIR, endsW]

/-- `mathri_erfcf_in` without FMA. -/
def erfcInNfFn (WE : Erf.ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) (name : String) : Fn1I :=
  erfcInFn X H (erfcValIR WE TE W) name

/-- `mathri_erfcf_in` with FMA. -/
def erfcInFmaFn (WE : Erf.ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  erfcInFn X H (erfcValFIR WE TE W) name

end Mathri.Erfc
