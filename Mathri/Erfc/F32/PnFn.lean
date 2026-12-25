/-
The binary32 `erfc` tiers as a MathriIR program and its Lean model, all in binary32 arithmetic in
round-to-nearest (outside it `mathri_erfcf_pN` runs `mathri_erfcf_cr`, `Mathri.Erfc.altErfcf`):

    ax = bits(x) & 0x7fffffff
    j = ⌊16|x| + 1/2⌋                       from the word of 2|x| (`Mathri.Erf.pnIdx`: ⌊8·2|x| + 1/2⌋)
    k = j                                   x ≥ 0 (cells `0 … 161`, centers `j/16`)
    k = 162 + j                             x < 0 (cells `162 … 225`, centers `-j/16`)
    h = x - center[k]                       exact, |h| ≤ 1/32
    y = G_k(h)                              G_k of degree d, Horner's scheme from d + 1 tables,
                                            one `fma` per step or a product and a sum per step

`erfc x` is `0` for `0x1.4p3 + 1/16 = 161/16 ≤ x` and `2` for `x ≤ -0x1.f64p1`, `+∞` gives `+0`,
`-∞` gives `2`, `±0` give `1`, NaN gives NaN.
-/
module

public import Mathri.Erf.F32.PnIdx
public import Mathri.Erf.F32.Fn

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR FloatLib.Floats Mathri.Erf

/-- The word of `161/16`, from which `erfc` is below `2^-150`. -/
def wHi : Nat := 0x41210000

/-- The cell of the word `ux = bits x` of a finite `x`: `⌊16|x| + 1/2⌋`, `162` further for `x < 0`. -/
def pnIdxC (ux : BitVec 32) : BitVec 32 :=
  let j := pnIdx ((ux &&& 0x7fffffff#32) + 0x800000#32)
  if ux.toNat < 0x80000000 then j else j + 162#32

/-- The kernel on `ux = bits x`: Horner's scheme at `h = x - center`. -/
def pnKerC (fm : Bool) (W : PnWords) (ux : BitVec 32) : Binary32 :=
  let k := pnIdxC ux
  let h := ExecFloat.Binary.ofNatBits ux.toNat - ExecFloat.Binary.ofNatBits (pnTab W.C k)
  hornerW fm h (pnCoefs W k)

/-- The program's model, with the kernel `S` of the words (`ux = bits x`). -/
def erfcTopF (S : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (if ux.toNat < (0x80000000#32).toNat then decide (ux.toNat < (BitVec.ofNat 32 wHi).toNat)
        else decide ((ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wBig).toNat)) = true then
      S ux
    else if ux.toNat < (0x80000000#32).toNat then ExecFloat.Binary.ofNatBits 0
    else ExecFloat.Binary.ofNatBits (0x40000000#32).toNat
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits 0
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0x40000000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model. -/
def pnF (fm : Bool) (W : PnWords) : Binary32 → Binary32 := erfcTopF (pnKerC fm W)

/-! ## The program -/

/-- The kernel, in the context `[ux, …]`. -/
def pnKerIR {Γ : List Ty} (fm : Bool) (W : PnWords) : Exp (.u32 :: Γ) .f32 :=
  -- j: [j, ux, …]
  .note (.rem "j = floor(16*|x| + 1/2), the nearest center, from the word of 2*|x|.\nk = table index: j for x >= 0, 162 + j for x < 0. h = x - center (exact).") <|
  .let_ "j" (.let_ "u2x" (.iadd (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x800000#32)) pnIdxIR) <|
  -- k: [k, j, ux, …]
  .let_ "k" (.ite (.ult (v# 1) (.word 0x80000000#32)) (v# 0) (.iadd (v# 0) (.word 162#32))) <|
  -- h: [h, k, j, ux, …]
  .let_ "h" (.sub (.ofBits (v# 2)) (.ofBits (.table "" W.C (v# 0)))) <|
  .note (.rem "erfc(x) ~ G_k(h), by Horner's scheme.") <|
  hornerWIR fm (v# 0) (v# 1) W.T

/-- The MathriIR of `mathri_erfcf_pN`. -/
def pnIR (fm : Bool) (W : PnWords) : Exp [.f32] .f32 :=
  .note (.rem "erfc(x) in binary32 arithmetic, for round-to-nearest.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ite (.ult (v# 0) (.word 0x80000000#32)) (.ult (v# 0) (.word (BitVec.ofNat 32 wHi)))
        (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wBig))))
      (pnKerIR fm W)
      (.note (.rem "x >= 161/16: erfc(x) < 2^-150, so 0. Large negative x: 2.")
      (.ite (.ult (v# 0) (.word 0x80000000#32)) (.ofBits (.word 0#32))
        (.ofBits (.word 0x40000000#32)))))
    (.note (.rem "+inf gives +0, -inf gives 2, NaN gives NaN")
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0x40000000#32))
        (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def pnFn (fm : Bool) (W : PnWords) (name : String) : Fn1 := ⟨name, pnIR fm W⟩

/-- **The program is the model** (in round-to-nearest). -/
theorem pnFn_run (fm : Bool) (W : PnWords) (name : String) (x : Binary32) :
    (pnFn fm W name).run x = pnF fm W x := by
  unfold pnFn Fn1.run pnIR pnF erfcTopF pnKerC pnIdxC pnIdx
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq, pnKerIR, pnIdxIR,
    hornerWIR_evalP _ (fun _ => rfl)]
  rfl

end Mathri.Erfc
