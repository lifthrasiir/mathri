/-
The faithful binary64 `sinpi`, `cospi` and `tanpi` as MathriIR programs, on the table of the binary64
`sin`, its faithful kernel (`Mathri.Sin.d1Ker`) and, for `tanpi`, the fast kernel of the correctly
rounded `sin` (`Mathri.Sin.c64FKP`):

    ux = bits(x); ax = ux & 0x7fff…
    x not finite        → NaN
    |x| ≥ 2^52          → x is an integer, of parity the last bit of ux below 2^53 (0 above):
                          sinpi → a zero with the sign of x; cospi → ±1; tanpi → a signed zero
    |x| < 2^-60         → sinpi, tanpi: x·RN(π); cospi: 1
    otherwise, on a = |x|:
      a' = a - 2·round(a/2) ∈ [-1, 1] (exact), y = 128·a', K = round(y), t = y - K (exact),
      i = K mod 2^32 (from the word of y + 1.5·2^52);
      t = 0 and K ≡ 0 (mod 64) → the exact value from a table of four words, by K mod 256 / 64;
      otherwise rh + rl = t·(π/128) as a double-double, and the faithful kernel at the entry K
      (sinpi) or K + 64 (cospi), or the double-double quotient of the fast kernel's (tanpi,
      `Mathri.Tan.tanKer`), rounded once;
      for sinpi and tanpi, the sign bit of x on the result.
-/
import Mathri.Tan.C64
import Mathri.Pi.Spec

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## Constants -/

/-- `1/2`, `128`, `1.5·2^52`, `RN(π)`, and `π/128` as a double-double. -/
def wHalf : Nat := 0x3fe0000000000000
def w128d : Nat := 0x4060000000000000
def wCd : Nat := 0x4338000000000000
def wPI : Nat := 0x400921fb54442d18
def wP1 : Nat := 0x3f9921fb54442d18
def wP2 : Nat := 0x3c31a62633145c07

/-- The exact values at `t = 0` and the table entries `0, 64, 128, 192`. -/
def ppTab : PiFn → List (BitVec 64)
  | .sin => [0#64, 0x3ff0000000000000#64, 0#64, 0xbff0000000000000#64]
  | .cos => [0x3ff0000000000000#64, 0#64, 0xbff0000000000000#64, 0#64]
  | .tan => [0#64, 0x7ff0000000000000#64, 0x8000000000000000#64, 0xfff0000000000000#64]

/-! ## The Lean model -/

/-- The sign put on the result: that of `x` for the odd functions. -/
def ppSgn : PiFn → BitVec 64 → BitVec 64
  | .cos, _ => 0#64
  | .sin, ux => ux &&& 0x8000000000000000#64
  | .tan, ux => ux &&& 0x8000000000000000#64

/-- The reduction of `a`: `(t, y + 1.5·2^52)`. -/
def ppRed (a : Binary64) : Binary64 × Binary64 :=
  let C : Binary64 := ExecFloat.Binary.ofNatBits wCd
  let h := a * ExecFloat.Binary.ofNatBits wHalf
  let n2 := (h + C) - C
  let a2 := a - (n2 + n2)
  let y := a2 * ExecFloat.Binary.ofNatBits w128d
  let kf := y + C
  (y - (kf - C), kf)

/-- The index of the table entry: the low word of `y + 1.5·2^52`. -/
def ppIdx (kf : Binary64) : BitVec 32 := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf)).setWidth 32

/-- `t·(π/128)` as a double-double. -/
def ppRH (t : Binary64) : Binary64 := t * ExecFloat.Binary.ofNatBits wP1
def ppRL (t : Binary64) : Binary64 :=
  ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP2)
    (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t))

/-- The kernel: `sin`, `cos` or `tan` of `Kπ/128 + rh + rl`, rounded once. -/
def ppKer (ws : List (BitVec 64)) : PiFn → BitVec 32 → Binary64 → Binary64 → Binary64
  | .sin, i, rh, rl => d1Ker ws i rh rl
  | .cos, i, rh, rl => d1Ker ws (i + 64#32) rh rl
  | .tan, i, rh, rl => tanKer (c64FKP ws) i rh rl

/-- Whether `t = ±0` and `i ≡ 0 (mod 64)`. -/
def ppExact (t : Binary64) (i : BitVec 32) : Prop :=
  (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64) |||
    (i &&& 63#32).setWidth 64).toNat < (1#64).toNat)

instance (t : Binary64) (i : BitVec 32) : Decidable (ppExact t i) :=
  inferInstanceAs (Decidable (_ < _))

/-- The main path on `a = |x|`, with the word `ux` of `x`. -/
def ppMain (ws : List (BitVec 64)) (fn : PiFn) (ux : BitVec 64) (a : Binary64) : Binary64 :=
  let t := (ppRed a).1
  let i := ppIdx (ppRed a).2
  if ppExact t i then
    ExecFloat.Binary.ofNatBits ((ppTab fn).getD (((i >>> 6) &&& 3#32).toNat % 4) 0 ^^^ ppSgn fn ux).toNat
  else
    ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ppKer ws fn i (ppRH t) (ppRL t))) ^^^
        ppSgn fn ux).toNat

/-- The parity of an integer `|x| ≥ 2^52`, as the bit `0` or `1`. -/
def ppPar (ax ux : BitVec 64) : BitVec 64 :=
  if ax.toNat < (0x4340000000000000#64).toNat then ux &&& 1#64 else 0#64

/-- The result on an integer `|x| ≥ 2^52`. -/
def ppBig : PiFn → BitVec 64 → BitVec 64 → Binary64
  | .sin, _, ux => ExecFloat.Binary.ofNatBits (ux &&& 0x8000000000000000#64).toNat
  | .cos, ax, ux => ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 ||| ppPar ax ux <<< 63).toNat
  | .tan, ax, ux =>
    ExecFloat.Binary.ofNatBits ((ux &&& 0x8000000000000000#64) ^^^ ppPar ax ux <<< 63).toNat

/-- The result below `2^-60`. -/
def ppTiny : PiFn → Binary64 → Binary64
  | .cos, _ => ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  | .sin, x => x * ExecFloat.Binary.ofNatBits wPI
  | .tan, x => x * ExecFloat.Binary.ofNatBits wPI

/-- The whole function. -/
def ppF (ws : List (BitVec 64)) (fn : PiFn) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x4330000000000000#64).toNat then
      if ax.toNat < (0x3c30000000000000#64).toNat then ppTiny fn x
      else ppMain ws fn ux (ExecFloat.Binary.ofNatBits ax.toNat)
    else ppBig fn ax ux
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-! ## The program -/

/-- The kernel as a program in the context `[rl, rh, i, …]`. -/
def ppKerIR (ws : List (BitVec 64)) {Γ : List Ty} : PiFn → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64
  | .sin => kerCall "sin_p0_kernel" (d1KerIR ws)
  | .cos =>
    .call (ps := [.u32, .f64, .f64]) "sin_p0_kernel" .hot (d1KerIR ws (Γ := []))
      (.tcons (.iadd (.var (.succ (.succ .zero))) (.word 64#32))
        (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil)))
  | .tan => kerCall "tan_p0_kernel" (tanKerIR ws)

set_option maxRecDepth 10000 in
theorem ppKerIR_eval (ws : List (BitVec 64)) (fn : PiFn) : D1KerIR (ppKerIR ws fn) (ppKer ws fn) := by
  intro Γ i rh rl ρ
  cases fn
  · exact kerCall_eval _ (d1KerIR_eval ws) i rh rl ρ
  · simp only [ppKerIR, ppKer, Exp.evalP, Env.get, Env.pushT]
    exact d1KerIR_eval ws _ rh rl .nil
  · exact kerCall_eval _ (tanKerIR_eval ws) i rh rl ρ

/-- The sign mask in a context whose third variable from the top… is `ux`: `ppSgnIR fn ux`. -/
def ppSgnIR {Γ : List Ty} : PiFn → Exp Γ .u64 → Exp Γ .u64
  | .cos, _ => .word 0#64
  | .sin, ux => .and ux (.word 0x8000000000000000#64)
  | .tan, ux => .and ux (.word 0x8000000000000000#64)

/-- The main path, in the context `[ax, ux, x]`. -/
def ppMainIR (ws : List (BitVec 64)) (fn : PiFn) : Exp [.u64, .u64, .f64] .f64 :=
  -- [a, ax, ux, x]
  .let_ (.ofBits64 (.var .zero)) <|
  -- [h, a, ax, ux, x]
  .let_ (.mul64 (.var .zero) (.f64 wHalf)) <|
  -- [n2, h, a, ax, ux, x]
  .let_ (.sub64 (.add64 (.var .zero) (.f64 wCd)) (.f64 wCd)) <|
  -- [a2, n2, h, a, ax, ux, x]
  .let_ (.sub64 (.var (.succ (.succ .zero))) (.add64 (.var .zero) (.var .zero))) <|
  -- [y, a2, n2, h, a, ax, ux, x]
  .let_ (.mul64 (.var .zero) (.f64 w128d)) <|
  -- [kf, y, a2, n2, h, a, ax, ux, x]
  .let_ (.add64 (.var .zero) (.f64 wCd)) <|
  -- [t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.f64 wCd))) <|
  -- [i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ (.trunc (.bits64 (.var (.succ .zero)))) <|
  .ite (.ult (.or (.and (.bits64 (.var (.succ .zero))) (.word 0x7fffffffffffffff#64))
      (.zext (.and (.var .zero) (.word 63#32)))) (.word 1#64))
    (.ofBits64 (.xor (.table (ppTab fn) (.and (.shr (.var .zero) 6) (.word 3#32)))
      (ppSgnIR fn (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    -- [rh, i, t, …]
    (.let_ (.mul64 (.var (.succ .zero)) (.f64 wP1)) <|
    -- [rl, rh, i, t, kf, y, a2, n2, h, a, ax, ux, x]
    .let_ (.fma64 (.var (.succ (.succ .zero))) (.f64 wP2) (.fma64 (.var (.succ (.succ .zero))) (.f64 wP1) (.neg64 (.var .zero)))) <|
    .ofBits64 (.xor (.bits64 (ppKerIR ws fn)) (ppSgnIR fn (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

/-- The result on an integer `|x| ≥ 2^52`, in the context `[ax, ux, x]`. -/
def ppBigIR : PiFn → Exp [.u64, .u64, .f64] .f64
  | .sin => .ofBits64 (.and (.var (.succ .zero)) (.word 0x8000000000000000#64))
  | .cos =>
    .ofBits64 (.or (.word 0x3ff0000000000000#64)
      (.shl (.ite (.ult (.var .zero) (.word 0x4340000000000000#64))
        (.and (.var (.succ .zero)) (.word 1#64)) (.word 0#64)) 63))
  | .tan =>
    .ofBits64 (.xor (.and (.var (.succ .zero)) (.word 0x8000000000000000#64))
      (.shl (.ite (.ult (.var .zero) (.word 0x4340000000000000#64))
        (.and (.var (.succ .zero)) (.word 1#64)) (.word 0#64)) 63))

/-- The result below `2^-60`, in the context `[ax, ux, x]`. -/
def ppTinyIR : PiFn → Exp [.u64, .u64, .f64] .f64
  | .cos => .f64 0x3ff0000000000000
  | .sin => .mul64 (.var (.succ (.succ .zero))) (.f64 wPI)
  | .tan => .mul64 (.var (.succ (.succ .zero))) (.f64 wPI)

/-- The whole program. -/
def ppIR (ws : List (BitVec 64)) (fn : PiFn) : Exp [.f64] .f64 :=
  .let_ (.bits64 (.var .zero))
  (.let_ (.and (.var .zero) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (.var .zero) (.word 0x7ff0000000000000#64))
      (.ite (.ult (.var .zero) (.word 0x4330000000000000#64))
        (.ite (.ult (.var .zero) (.word 0x3c30000000000000#64))
          (ppTinyIR fn)
          (ppMainIR ws fn))
        (ppBigIR fn))
      (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- The function an instance names. -/
def ppFn (ws : List (BitVec 64)) (fn : PiFn) (name : String) : Fn1D := ⟨name, ppIR ws fn⟩

set_option maxRecDepth 10000 in
theorem ppFn_run (ws : List (BitVec 64)) (fn : PiFn) (name : String) (x : Binary64) :
    (ppFn ws fn name).run x = ppF ws fn x := by
  cases fn <;>
  · unfold ppFn Fn1D.run Exp.eval ppIR
    simp only [ppTinyIR, ppMainIR, ppBigIR, ppSgnIR, Exp.evalP, Env.get, decide_eq_true_eq]
    rw [ppKerIR_eval]
    unfold ppF ppMain ppRed ppIdx ppRH ppRL ppExact ppTiny ppBig ppPar ppSgn
    rfl

end Mathri.Pi
