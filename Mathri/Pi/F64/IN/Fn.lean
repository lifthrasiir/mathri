/-
The binary64 `sinpi_in`, `cospi_in` and `tanpi_in`: strict enclosures of `sin(πx)`, `cos(πx)` and
`tan(πx)` (`Mathri.Pi.PiSpec64In`), the bases of `mathri_{sin,cos,tan}pi_cr` in the directed
rounding modes. The program is the correctly rounded one's (`Mathri.Pi.ppCRIR`) with pairs:

    NaN, ±∞             → [NaN, NaN]
    |x| ≥ 2^52          → [r, r] with r the faithful program's (`ppBig`)
    |x| < 2^-60         → sinpi, tanpi: z = RZ(πx) (`tinyZCallP`), then endsSF(z, bits(z));
                          cospi: endsSF(1, |x| with the sign bit): `[1, 1]` at zero, else
                          `[1⁻, 1]`
    otherwise, on a = |x| reduced as the faithful program does:
      the exact points  → [r, r] with r from a table: `2a ∈ ℤ` (`sinpi`, `cospi`, the table of the
                          faithful program), `4a ∈ ℤ` (`tanpi`, a table of eight words, `±1` at the
                          odd multiples of `1/4`)
      otherwise         → z = the `sin_in` kernel (`tan_in` for `tanpi`) on `t·π/128` if finite,
                          with the sign, else the cold accurate path truncating; endsSF(z, bits(z))

Without FMA the rest is the accurate path alone (`inRestAccIR`).
-/
module

public import Mathri.Pi.F64.CR.Fn
public import Mathri.Pi.F64.CR.NoFma
public import Mathri.Pi.F64.IN.AccTan
public import Mathri.Pi.F64.IN.LinTiny
public import Mathri.Sin.F64.IN.FastIR
public import Mathri.Tan.F64.IN.FastIR
public import Mathri.F64.EndsSIR

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

/-! ## The exact points -/

/-- The low bits of the table index that vanish at the exact points: `2a ∈ ℤ` (`sinpi`, `cospi`),
`4a ∈ ℤ` (`tanpi`). -/
def inMask : PiFn → BitVec 32
  | .tan => 31#32
  | _ => 63#32

/-- The exact values: the faithful program's table (`sinpi`, `cospi`), or that of `tan` at the
multiples of `π/4` (`tanpi`). -/
def inTab : PiFn → List (BitVec 64)
  | .tan => [0#64, 0x3ff0000000000000#64, 0x7ff0000000000000#64, 0xbff0000000000000#64,
      0x8000000000000000#64, 0x3ff0000000000000#64, 0xfff0000000000000#64, 0xbff0000000000000#64]
  | fn => ppTab fn

/-- The entry of the table at the index `i`. -/
def inIdx : PiFn → BitVec 32 → ℕ
  | .tan, i => ((i >>> 5) &&& 7#32).toNat % 8
  | _, i => ((i >>> 6) &&& 3#32).toNat % 4

/-- Whether `t = ±0` and the index is an exact point. -/
abbrev inExact (fn : PiFn) (t : Binary64) (i : BitVec 32) : Prop :=
  (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64) |||
    (i &&& inMask fn).setWidth 64).toNat < (1#64).toNat)

/-! ## The Lean model -/

/-- The main path on `a = |x|`, with the word `ux` of `x`: `[r, r]` at an exact point, else the
ends around `z = rest ux i t`. -/
def inMainG (fn : PiFn) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64) (ux : BitVec 64)
    (a : Binary64) : Binary64 × Binary64 :=
  let t := (ppRed a).1
  let i := ppIdx (ppRed a).2
  if inExact fn t i then
    (ExecFloat.Binary.ofNatBits ((inTab fn).getD (inIdx fn i) 0 ^^^ ppSgn fn ux).toNat,
      ExecFloat.Binary.ofNatBits ((inTab fn).getD (inIdx fn i) 0 ^^^ ppSgn fn ux).toNat)
  else
    endsSF (rest ux i t) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rest ux i t)))

/-- The whole function, on a main path and a path below `2^-60`. -/
def inFG (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64 × Binary64)
    (tiny : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x4330000000000000#64).toNat then
      if ax.toNat < (0x3c30000000000000#64).toNat then tiny x
      else main ux (ExecFloat.Binary.ofNatBits ax.toNat)
    else (ppBig fn ax ux, ppBig fn ax ux)
  else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)

/-- `RZ(πx)` below `2^-60`, on the word of `x`. -/
def tinyZF (x : Binary64) : Binary64 :=
  (tinyZCallP []).evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil)

/-- The path below `2^-60`. -/
def inTiny (fn : PiFn) (x : Binary64) : Binary64 × Binary64 :=
  match fn with
  | .cos => endsSF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) |||
        0x8000000000000000#64)
  | _ => endsSF (tinyZF x) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tinyZF x)))

/-! ## The program -/

/-- The entry of the table, in a context with the index on top. -/
def inIdxIR {Γ : List Ty} : PiFn → Exp (.u32 :: Γ) .u32
  | .tan => .and (.shr (v# 0) 5) (.word 7#32)
  | _ => .and (.shr (v# 0) 6) (.word 3#32)

/-- An exact value `e` with divide-by-zero (`Flag`) at a pole of `tan` (as `ppPoleIR`, on the table
of eight). -/
def inPoleIR {Γ : List Ty} : PiFn → Exp (.u32 :: Γ) .f64 → Exp (.u32 :: Γ) .f64
  | .tan, e => .flag .divByZero (.ofBits64 (.table
      [0x3ff0000000000000#64, 0x3ff0000000000000#64, 0#64, 0x3ff0000000000000#64,
        0x3ff0000000000000#64, 0x3ff0000000000000#64, 0#64, 0x3ff0000000000000#64]
      (.and (.shr (v# 0) 5) (.word 7#32)))) e
  | _, e => e

/-- The main path, in the context `[ax, ux, x]`, on the rest `restIR`. -/
def inMainIRG (fn : PiFn) (restIR : Exp RestCtx .f64) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- [a, ax, ux, x]
  .let_ (.ofBits64 (v# 0)) <|
  .let_ (.mul64 (v# 0) (.f64 wHalf)) <|
  .let_ (.sub64 (.add64 (v# 0) (.f64 wCd)) (.f64 wCd)) <|
  .let_ (.sub64 (v# 2) (.add64 (v# 0) (v# 0))) <|
  .let_ (.mul64 (v# 0) (.f64 w128d)) <|
  .let_ (.add64 (v# 0) (.f64 wCd)) <|
  .let_ (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wCd))) <|
  -- [i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ (.trunc (.bits64 (v# 1))) <|
  .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.zext (.and (v# 0) (.word (inMask fn))))) (.word 1#64))
    (.let_ (inPoleIR fn (.ofBits64 (.xor (.table (inTab fn) (inIdxIR fn)) (ppSgnIR fn (v# 9)))))
      (.tcons (v# 0) (.tcons (v# 0) .tnil)))
    (.let_ restIR (.let_ (.bits64 (v# 0)) endsSIR))

/-- The path below `2^-60`, in the context `[ax, ux, x]`. -/
def inTinyIR : PiFn → Exp [.u64, .u64, .f64] (.tup [.f64, .f64])
  | .cos => .let_ (.f64 0x3ff0000000000000) (.let_ (.or (v# 1) (.word 0x8000000000000000#64)) endsSIR)
  | _ => .let_ (.let_ (v# 1) (tinyZCallP _)) (.let_ (.bits64 (v# 0)) endsSIR)

/-- The whole program, on a main path and a path below `2^-60`. -/
def inIRG (fn : PiFn) (mainIR tinyIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 0) (.word 0x4330000000000000#64))
        (.ite (.ult (v# 0) (.word 0x3c30000000000000#64)) tinyIR mainIR)
        (.let_ (ppBigIR fn) (.tcons (v# 0) (.tcons (v# 0) .tnil))))
      (.flag .invalid (v# 2)
        (.tcons (.ofBits64 (.word (0x7ff8000000000000#64)))
          (.tcons (.ofBits64 (.word (0x7ff8000000000000#64))) .tnil)))))

set_option maxRecDepth 10000 in
/-- **The program computes `inFG`**, for a rest that means `rest`. -/
theorem inIRG_run (fn : PiFn) {restIR : Exp RestCtx .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : RestIROK restIR rest) (name : String)
    (x : Binary64) :
    Fn1DI.run ⟨name, inIRG fn (inMainIRG fn restIR) (inTinyIR fn)⟩ x =
      inFG fn (inMainG fn rest) (inTiny fn) x := by
  cases fn <;>
  · unfold Fn1DI.run Exp.eval inIRG
    simp only [inMainIRG, inTinyIR, inPoleIR, inIdxIR, ppBigIR, ppSgnIR, Exp.evalP, Env.get,
      decide_eq_true_eq, endsSIR_eval]
    rw [hr]
    unfold inFG inMainG inTiny tinyZF inExact inMask inTab inIdx ppRed ppIdx ppBig ppPar ppSgn
    simp only [tinyZCallP, call_top]
    split_ifs <;> rfl

/-! ## The rests -/

/-- The `sin_in` kernel at `i` (`sinpi`) or `i + 64` (`cospi`). -/
def inKer (ws : List (BitVec 64)) (cos : Bool) : BitVec 32 → Binary64 → Binary64 → Binary64 :=
  crKerG (c64FKerZ ws) cos

/-- The kernel as a call of `sin_in_kernel`, in the context `[rl, rh, i, …]`. -/
def inKerIR (ws : List (BitVec 64)) (cos : Bool) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  if cos then
    .call (ps := [.u32, .f64, .f64]) "sin_in_kernel" .hot (c64FKerZIR ws (Γ := []))
      (.tcons (.iadd (v# 2) (.word 64#32))
        (.tcons (v# 1) (.tcons (v# 0) .tnil)))
  else kerCall "sin_in_kernel" (c64FKerZIR ws)

private theorem inKerIR_eval (ws : List (BitVec 64)) (cos : Bool) : D1KerIR (inKerIR ws cos) (inKer ws cos) := by
  intro Γ i rh rl ρ
  cases cos
  · exact kerCall_eval _ (c64FKerZIR_eval ws) i rh rl ρ
  · simp only [inKerIR, inKer, crKerG, ite_true, Exp.evalP, Env.get, Env.pushT]
    exact c64FKerZIR_eval ws _ rh rl .nil

/-- The accurate path of `sinpi_in` or `cospi_in` on the word `ux`. -/
def accZF (cos : Bool) (ux : BitVec 64) : Binary64 :=
  (accZCallP cos []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux .nil)

/-- The accurate path of `tanpi_in` on the word `ux`. -/
def accZFT (ux : BitVec 64) : Binary64 :=
  (accZCallTP []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux .nil)

set_option maxRecDepth 10000 in
private theorem inRestIRK_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (fn : PiFn)
    {accIR : Exp AccCtx .f64} {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env (.f64 :: .f64 :: .f64 :: RestCtx)),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    RestIROK (ppRestCRIRK kerIR fn accIR) (ppRestCRK (ppKt ker) fn acc) := by
  intro i t kf y a2 n2 h a ax ux x
  cases fn <;>
  · simp only [ppRestCRIRK, ppSgnIR, Exp.evalP, Env.get, decide_eq_true_eq]
    rw [hk, hacc]
    unfold ppRestCRK ppKt ppRL ppRH ppSgn
    rfl

private theorem restAccIR_ok' {accIR : Exp (.u64 :: RestCtx) .f64} {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env RestCtx),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    RestIROK (ppRestAccIR accIR) (ppRestAcc acc) := by
  intro i t kf y a2 n2 h a ax ux x
  simp only [ppRestAccIR, Exp.evalP, Env.get]
  rw [hacc]
  rfl

/-- The rest of `sinpi_in` or `cospi_in`: the `sin_in` kernel, else the accurate path. -/
def inRest (ws : List (BitVec 64)) (cos : Bool) :=
  ppRestCRK (ppKt (inKer ws cos)) (ppFnOf cos) (accZF cos)

def inRestIR (ws : List (BitVec 64)) (cos : Bool) : Exp RestCtx .f64 :=
  ppRestCRIRK (inKerIR ws cos) (ppFnOf cos) (accZCallP cos _)

theorem inRestIR_ok (ws : List (BitVec 64)) (cos : Bool) : RestIROK (inRestIR ws cos) (inRest ws cos) :=
  inRestIRK_ok (inKerIR_eval ws cos) _ fun w ρ => accZCallP_top cos _ w ρ

/-- The rest of `tanpi_in`: the `tan_in` kernel, else the accurate path. -/
def inTanRest (ws : List (BitVec 64)) :=
  ppRestCRK (ppKt (Mathri.Tan.tanKerZIn (c64FKP ws))) .tan accZFT

def inTanRestIR (ws : List (BitVec 64)) : Exp RestCtx .f64 :=
  ppRestCRIRK (kerCall "tan_in_kernel" (Mathri.Tan.tanKerZInIR ws)) .tan (accZCallTP _)

theorem inTanRestIR_ok (ws : List (BitVec 64)) : RestIROK (inTanRestIR ws) (inTanRest ws) :=
  inRestIRK_ok (kerCall_eval _ (Mathri.Tan.tanKerZInIR_eval ws)) _ fun w ρ => accZCallTP_top _ w ρ

/-- The rest without FMA: the accurate path alone. -/
def inRestAccIR (cos : Bool) : Exp RestCtx .f64 := ppRestAccIR (accZCallP cos _)

theorem inRestAccIR_ok (cos : Bool) : RestIROK (inRestAccIR cos) (ppRestAcc (accZF cos)) :=
  restAccIR_ok' fun w ρ => accZCallP_top cos _ w ρ

def inTanRestAccIR : Exp RestCtx .f64 := ppRestAccIR (accZCallTP _)

theorem inTanRestAccIR_ok : RestIROK inTanRestAccIR (ppRestAcc accZFT) :=
  restAccIR_ok' fun w ρ => accZCallTP_top _ w ρ

/-! ## The functions -/

/-- The function of a rest. -/
def inFnG (fn : PiFn) (restIR : Exp RestCtx .f64) (name : String) : Fn1DI :=
  ⟨name, inIRG fn (inMainIRG fn restIR) (inTinyIR fn)⟩

/-- `sinpi_in` or `cospi_in` on the table `ws`. -/
def inFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1DI :=
  inFnG (ppFnOf cos) (inRestIR ws cos) name

/-- `tanpi_in` on the table `ws`. -/
def inTanFn (ws : List (BitVec 64)) (name : String) : Fn1DI := inFnG .tan (inTanRestIR ws) name

/-- `sinpi_in` or `cospi_in` without FMA. -/
def inNfFn (cos : Bool) (name : String) : Fn1DI := inFnG (ppFnOf cos) (inRestAccIR cos) name

/-- `tanpi_in` without FMA. -/
def inTanNfFn (name : String) : Fn1DI := inFnG .tan inTanRestAccIR name

end Mathri.Pi
