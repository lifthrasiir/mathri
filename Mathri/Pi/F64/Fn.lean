/-
The binary64 `sinpi`, `cospi` and `tanpi` as MathriIR programs, on the table of the binary64 `sin` and
any of its kernels (`ppFnK`). The faithful ones (`ppFn`) take its faithful kernel
(`Mathri.Sin.d1Ker`) and, for `tanpi`, the fast kernel of the correctly rounded `sin`
(`Mathri.Sin.c64FKP`):

    ux = bits(x); ax = ux & 0x7fff…
    x not finite        → NaN
    |x| ≥ 2^52          → x is an integer, of parity the last bit of ux below 2^53 (0 above):
                          sinpi → a zero with the sign of x; cospi → ±1; tanpi → a signed zero
    |x| < 2^-60         → sinpi, tanpi: x·RN(π); cospi: 1
    otherwise, on a = |x|:
      a' = a - 2·round(a/2) ∈ [-1, 1] (exact), y = 128·a', K = round(y), t = y - K (exact),
      i = K mod 2^32 (from the word of y + 1.5·2^52);
      t = 0 and K ≡ 0 (mod 64) → the exact value from a table of four words, by K mod 256 / 64;
      otherwise rh + rl = t·(π/128) as a double-double, and the kernel: for the faithful ones,
      the faithful kernel at the entry K (sinpi) or K + 64 (cospi), or the double-double quotient
      of the fast kernel's (tanpi, `Mathri.Tan.tanKer`), rounded once;
      for sinpi and tanpi, the sign bit of x on the result.
-/
module

public import Mathri.Tan.F64.Fn
public import Mathri.Pi.Spec

@[expose] public section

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

/-- An exact value `e` (`ppTab`) in a context with the table index `i` on top, with
divide-by-zero (`Flag`) at a pole of `tan`: `1/c`, where `c` is `0` at the entries `64` and `192`
(the infinities) and `1` at the others. -/
def ppPoleIR {Γ : List Ty} : PiFn → Exp (.u32 :: Γ) .f64 → Exp (.u32 :: Γ) .f64
  | .tan, e => .note (.rem "Raise divide-by-zero at the poles of tanpi (table entries 64 and 192).") <|
      .flag .divByZero (.ofBits64 (.table ""
      [0x3ff0000000000000#64, 0#64, 0x3ff0000000000000#64, 0#64] (.and (.shr (v# 0) 6) (.word 3#32)))) e
  | _, e => e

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

/-- The main path on `a = |x|`, with the word `ux` of `x`: the exact value from the table where
`2a` is an integer, else `rest ux i t`. -/
def ppMainG (fn : PiFn) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64) (ux : BitVec 64)
    (a : Binary64) : Binary64 :=
  let t := (ppRed a).1
  let i := ppIdx (ppRed a).2
  if ppExact t i then
    ExecFloat.Binary.ofNatBits ((ppTab fn).getD (((i >>> 6) &&& 3#32).toNat % 4) 0 ^^^ ppSgn fn ux).toNat
  else rest ux i t

/-- The rest of the main path on a kernel of the reduced `t`, `kt i t`, with the sign. -/
def ppRestT (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) (ux : BitVec 64)
    (i : BitVec 32) (t : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kt i t)) ^^^ ppSgn fn ux).toNat

/-- A kernel `ker` of `fn` (at the entry `K` for `sinpi` and `tanpi`, `K + 64` for `cospi`) on the
double-double `ppRH t + ppRL t`, as a kernel of `t`. -/
def ppKt (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (i : BitVec 32) (t : Binary64) :
    Binary64 :=
  ker i (ppRH t) (ppRL t)

/-- A kernel `ker` on the double-double `dd t` of `t·π/128`, as a kernel of `t`. -/
def ppKtD (dd : Binary64 → Binary64 × Binary64) (ker : BitVec 32 → Binary64 → Binary64 → Binary64)
    (i : BitVec 32) (t : Binary64) : Binary64 :=
  ker i (dd t).1 (dd t).2

/-- The rest of the main path on the kernel `ker`. -/
def ppRest (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (fn : PiFn) :
    BitVec 64 → BitVec 32 → Binary64 → Binary64 :=
  ppRestT (ppKt ker) fn

/-- The main path on the kernel `ker`. -/
def ppMain (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (fn : PiFn) :
    BitVec 64 → Binary64 → Binary64 :=
  ppMainG fn (ppRest ker fn)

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

/-- The whole function, on a main path (from the word of `x` and `|x|`) and a path below
`2^-60`. -/
def ppFG (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64) (tiny : Binary64 → Binary64)
    (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x4330000000000000#64).toNat then
      if ax.toNat < (0x3c30000000000000#64).toNat then tiny x
      else main ux (ExecFloat.Binary.ofNatBits ax.toNat)
    else ppBig fn ax ux
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The function on the kernel `ker`. -/
def ppF (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (fn : PiFn) : Binary64 → Binary64 :=
  ppFG fn (ppMain ker fn) (ppTiny fn)

/-! ## The program -/

/-- The kernel as a program in the context `[rl, rh, i, …]`. -/
def ppKerIR (ws : List (BitVec 64)) {Γ : List Ty} : PiFn → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64
  | .sin => kerCall "sin_p0_kernel" (d1KerIR ws)
  | .cos =>
    .call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_p0_kernel" .hot (d1KerIR ws (Γ := []))
      (.tcons (.iadd (v# 2) (.word 64#32))
        (.tcons (v# 1) (.tcons (v# 0) .tnil)))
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

/-- The context of the rest of the main path: `[i, t, kf, y, a2, n2, h, a, ax, ux, x]`. -/
abbrev RestCtx : List Ty := [.u32, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]

/-- What the rest of the main path means: `rest ux i t`. -/
def RestIROK (restIR : Exp RestCtx .f64) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64) :
    Prop :=
  ∀ (i : BitVec 32) (t kf y a2 n2 h a : Binary64) (ax ux : BitVec 64) (x : Binary64),
    restIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t (.cons kf (.cons y (.cons a2 (.cons n2 (.cons h (.cons a (.cons ax
        (.cons ux (.cons x .nil))))))))))) = rest ux i t

/-- What the path below `2^-60` means, in the context `[ax, ux, x]` of `x`. -/
def TinyIROK (tinyIR : Exp [.u64, .u64, .f64] .f64) (tiny : Binary64 → Binary64) : Prop :=
  ∀ x : Binary64, tinyIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = tiny x

/-- The rest of the main path on the kernel program `kerIR`, in the context `RestCtx`. -/
def ppRestIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn) :
    Exp RestCtx .f64 :=
  -- [rh, i, t, …]
  .let_ "rh" (.mul64 (v# 1) (.f64 wP1)) <|
  -- [rl, rh, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ "rl" (.fma64 (v# 2) (.f64 wP2) (.fma64 (v# 2) (.f64 wP1) (.neg64 (v# 0)))) <|
  .ofBits64 (.xor (.bits64 kerIR) (ppSgnIR fn (v# 11)))

set_option maxRecDepth 10000 in
private theorem ppRestIR_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (fn : PiFn) :
    RestIROK (ppRestIR kerIR fn) (ppRest ker fn) := by
  intro i t kf y a2 n2 h a ax ux x
  cases fn <;>
  · simp only [ppRestIR, ppSgnIR, Exp.evalP, Env.get]
    rw [hk]
    unfold ppRest ppRestT ppKt ppRH ppRL ppSgn
    rfl

/-- The main path, in the context `[ax, ux, x]`, on the rest `restIR`. -/
def ppMainIRG (fn : PiFn) (restIR : Exp RestCtx .f64) : Exp [.u64, .u64, .f64] .f64 :=
  -- [a, ax, ux, x]
  .note (.rem "Reduction of a = |x|: a2 = a - 2*round(a/2) in [-1, 1], exact.") <|
  .let_ "a" (.ofBits64 (v# 0)) <|
  -- [h, a, ax, ux, x]
  .let_ "h" (.mul64 (v# 0) (.f64 wHalf)) <|
  -- [n2, h, a, ax, ux, x]
  .let_ "n2" (.sub64 (.add64 (v# 0) (.f64 wCd)) (.f64 wCd)) <|
  -- [a2, n2, h, a, ax, ux, x]
  .let_ "a2" (.sub64 (v# 2) (.add64 (v# 0) (v# 0))) <|
  -- [y, a2, n2, h, a, ax, ux, x]
  .note (.rem "y = 128*a2 = K + t with K an integer and |t| <= 1/2; i = K mod 2^32 is read from") <|
  .note (.rem "the bits of kf = y + 1.5*2^52.") <|
  .let_ "y" (.mul64 (v# 0) (.f64 w128d)) <|
  -- [kf, y, a2, n2, h, a, ax, ux, x]
  .let_ "kf" (.add64 (v# 0) (.f64 wCd)) <|
  -- [t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wCd))) <|
  -- [i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ "i" (.trunc (.bits64 (v# 1))) <|
  .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.zext (.and (v# 0) (.word 63#32)))) (.word 1#64))
    (.note (.rem "2*a is an integer (t = 0, i a multiple of 64): the exact value from a table of") <|
      .note (.rem "four words, with the sign of x for the odd functions.") <|
    ppPoleIR fn (.ofBits64 (.xor (.table "" (ppTab fn) (.and (.shr (v# 0) 6) (.word 3#32)))
      (ppSgnIR fn (v# 9)))))
    restIR

/-- The result on an integer `|x| ≥ 2^52`, in the context `[ax, ux, x]`. -/
def ppBigIR : PiFn → Exp [.u64, .u64, .f64] .f64
  | .sin => .note (.rem "|x| >= 2^52 is an integer: sinpi(x) = +-0, with the sign of x.") <|
      .ofBits64 (.and (v# 1) (.word 0x8000000000000000#64))
  | .cos =>
    .note (.rem "|x| >= 2^52 is an integer: cospi = +-1 by its parity (below 2^53 the last bit).") <|
    .ofBits64 (.or (.word 0x3ff0000000000000#64)
      (.shl (.ite (.ult (v# 0) (.word 0x4340000000000000#64))
        (.and (v# 1) (.word 1#64)) (.word 0#64)) 63))
  | .tan =>
    .note (.rem "|x| >= 2^52 is an integer: tanpi = +-0, the sign of x flipped for odd x.") <|
    .ofBits64 (.xor (.and (v# 1) (.word 0x8000000000000000#64))
      (.shl (.ite (.ult (v# 0) (.word 0x4340000000000000#64))
        (.and (v# 1) (.word 1#64)) (.word 0#64)) 63))

/-- The result below `2^-60`, in the context `[ax, ux, x]`. -/
def ppTinyIR : PiFn → Exp [.u64, .u64, .f64] .f64
  | .cos => .note (.rem "|x| < 2^-60: cospi(x) = 1.") (.f64 0x3ff0000000000000)
  | .sin => .note (.rem "|x| < 2^-60: sinpi(x) = pi*x to the required accuracy.") <|
      .mul64 (v# 2) (.f64 wPI)
  | .tan => .note (.rem "|x| < 2^-60: tanpi(x) = pi*x to the required accuracy.") <|
      .mul64 (v# 2) (.f64 wPI)

theorem ppTinyIR_ok (fn : PiFn) : TinyIROK (ppTinyIR fn) (ppTiny fn) := by
  intro x; cases fn <;> rfl

/-- The whole program, on a main path and a path below `2^-60`; underflow (`Flag`) where the latter
gives a subnormal (`sinpi` and `tanpi` of a nonzero `x` are never exact there). -/
def ppIRG (fn : PiFn) (mainIR tinyIR : Exp [.u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 0) (.word 0x4330000000000000#64))
        (.ite (.ult (v# 0) (.word 0x3c30000000000000#64))
          (.let_ "r" tinyIR (.flag .underflow (v# 0) (v# 0)))
          mainIR)
        (ppBigIR fn))
      (.note (.rem "\nx is infinity or NaN: the result is NaN.") <|
        .flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))

set_option maxRecDepth 10000 in
/-- **The program computes `ppFG`**, for a rest and a tiny path that mean `rest` and `tiny`. -/
theorem ppIRG_run (fn : PiFn) {restIR : Exp RestCtx .f64} {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64}
    {tinyIR : Exp [.u64, .u64, .f64] .f64} {tiny : Binary64 → Binary64} (hr : RestIROK restIR rest)
    (ht : TinyIROK tinyIR tiny) (name : String) (x : Binary64) :
    Fn1D.run ⟨name, ppIRG fn (ppMainIRG fn restIR) tinyIR⟩ x = ppFG fn (ppMainG fn rest) tiny x := by
  cases fn <;>
  · unfold Fn1D.run Exp.eval ppIRG
    simp only [ppMainIRG, ppPoleIR, ppBigIR, ppSgnIR, Exp.evalP, Env.get, decide_eq_true_eq]
    rw [ht, hr]
    unfold ppFG ppMainG ppRed ppIdx ppExact ppBig ppPar ppSgn
    rfl

/-- The program on the kernel program `kerIR`. -/
def ppIRK (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn) :
    Exp [.f64] .f64 :=
  ppIRG fn (ppMainIRG fn (ppRestIR kerIR fn)) (ppTinyIR fn)

/-- The function an instance names, on the kernel program `kerIR`. -/
def ppFnK (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn)
    (name : String) : Fn1D :=
  ⟨name, ppIRK kerIR fn⟩

theorem ppFnK_run {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (fn : PiFn)
    (name : String) (x : Binary64) : (ppFnK kerIR fn name).run x = ppF ker fn x :=
  ppIRG_run fn (ppRestIR_ok hk fn) (ppTinyIR_ok fn) name x

/-- The faithful function an instance names. -/
def ppFn (ws : List (BitVec 64)) (fn : PiFn) (name : String) : Fn1D :=
  ppFnK (fun {_} => ppKerIR ws fn) fn name

private theorem ppFn_run (ws : List (BitVec 64)) (fn : PiFn) (name : String) (x : Binary64) :
    (ppFn ws fn name).run x = ppF (ppKer ws fn) fn x :=
  ppFnK_run (fun i rh rl ρ => ppKerIR_eval ws fn i rh rl ρ) fn name x

end Mathri.Pi
