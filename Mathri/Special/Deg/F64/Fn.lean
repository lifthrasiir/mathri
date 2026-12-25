/-
The binary64 `sind`, `cosd` and `tand` as MathriIR programs, on the table and the faithful kernels
of the binary64 `sin` and `tan`, as `sinpi` and the like (`Mathri.Pi.F64.Fn`):

    ux = bits(x); ax = ux & 0x7fff…; aw = ax, from 2^55 on wrapped below 2^67 modulo 360 (`dhW`)
    x not finite        → NaN
    |x| < 2^-54         → sind, tand: x·RN(π/180); cosd: 1
    otherwise, on a, the binary64 of the word aw:
      the exact reduction to K and y, πa/180 = Kπ/128 + yπ/5760 modulo 2π (`dhR`, `dgY`);
      y = 0 and K ≡ 0 (mod 64) → the exact value from a table of four words, by K mod 256 / 64;
      otherwise rh + rl = y·(π/5760) as a double-double, and the kernel at the entry K (sind,
      tand) or K + 64 (cosd), rounded once;
      for sind and tand, the sign bit of x on the result.
-/
module

public import Mathri.Special.Deg.F64.Red
public import Mathri.Pi.F64.Fn

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- A kernel `ker` on the double-double `dd y` of `y·π/5760`, as a kernel of `y`. -/
def dhKt (dd : Binary64 → Binary64 × Binary64) (ker : BitVec 32 → Binary64 → Binary64 → Binary64)
    (i : BitVec 32) (y : Binary64) : Binary64 :=
  ker i (dd y).1 (dd y).2

/-- `y·(π/5760)` with FMA. -/
def dhDD (y : Binary64) : Binary64 × Binary64 := (dhRH y, dhRL y)

/-- The main path on `a`, before the sign: the exact value from the table at the multiples of 90,
else the kernel `kt` of the numerator `y`. -/
def dhPos (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) (a : Binary64) : Binary64 :=
  let y := (dgY (dhR a)).1
  let i := pfIdx (dgY (dhR a)).2
  if ppExact y i then
    ExecFloat.Binary.ofNatBits ((ppTab fn).getD (((i >>> 6) &&& 3#32).toNat % 4) 0).toNat
  else kt i y

/-- The result below `2^-54`. -/
def dhTiny : PiFn → Binary64 → Binary64
  | .cos, _ => ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  | .sin, x => x * ExecFloat.Binary.ofNatBits wRad
  | .tan, x => x * ExecFloat.Binary.ofNatBits wRad

/-- The whole function. -/
def dhF (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x3c90000000000000#64).toNat then dhTiny fn x
    else ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (dhPos kt fn (ExecFloat.Binary.ofNatBits (dhW ax).toNat))) ^^^ ppSgn fn ux).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-! ## The program -/

/-- `dhW` of the word at variable 0. -/
def dhWIR {Γ : List Ty} : Exp (.u64 :: Γ) .u64 :=
  .let_ "" (.isub (v# 0) (.imul (.shr (.imul (.isub (.shr (v# 0) 52) (.word 1078#64)) (.word 21846#64)) 18)
    (.word 0x00c0000000000000#64)))
  (.ite (.ult (v# 1) (.word 0x4360000000000000#64)) (v# 1) (v# 0))

private theorem dhWIR_eval {Γ : List Ty} (pool : Nat → Binary32) (ax : BitVec 64) (ρ : Env Γ) :
    dhWIR.evalP pool (.cons ax ρ) = dhW ax := by
  simp only [dhWIR, Exp.evalP, Env.get, decide_eq_true_eq]; rfl

/-- `dhS` of the binary64 at variable 0. -/
def dhSIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.sub64 (.add64 (v# 0) (.f64 wC93)) (.f64 wC93))
    (.add64 (.mul64 (v# 0) (.f64 wM36)) (.sub64 (v# 1) (v# 0)))

/-- `dhT` of the binary64 at variable 0. -/
def dhTIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .sub64 (v# 0) (.mul64 (.sub64 (.add64 (.mul64 (v# 0) (.f64 wI360)) (.f64 wC)) (.f64 wC)) (.f64 w360))

/-- `dhR` of the binary64 at variable 0. -/
def dhRIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" dhSIR
  (.let_ "" (.ite (.ult (.bits64 (v# 1)) (.word 0x4360000000000000#64)) (v# 1) (v# 0))
  (.let_ "" dhTIR
    (.ite (.ult (.bits64 (v# 3)) (.word 0x41d0000000000000#64)) (v# 3) (v# 0))))

private theorem dhRIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    dhRIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = dhR a := by
  simp only [dhRIR, dhSIR, dhTIR, Exp.evalP, Env.get, decide_eq_true_eq]
  unfold dhR dhS dhT
  rfl

/-- What a kernel program of the index and the numerator, at variables 0 and 1, means. -/
def KtIR (ktIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) (kt : BitVec 32 → Binary64 → Binary64) :
    Prop :=
  ∀ {Γ : List Ty} (i : BitVec 32) (y : Binary64) (ρ : Env Γ),
    ktIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons y ρ)) = kt i y

/-- `dhKt dhDD` on the kernel program `kerIR`. -/
def dhKtIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) {Γ : List Ty} :
    Exp (.u32 :: .f64 :: Γ) .f64 :=
  -- [rh, i, y, …]
  .let_ "rh" (.mul64 (v# 1) (.f64 wQ1)) <|
  -- [rl, rh, i, y, …]
  .let_ "rl" (.fma64 (v# 2) (.f64 wQ2) (.fma64 (v# 2) (.f64 wQ1) (.neg64 (v# 0)))) kerIR

theorem dhKtIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) :
    KtIR (fun {_} => dhKtIR kerIR) (dhKt dhDD ker) := by
  intro Γ i y ρ
  simp only [dhKtIR, Exp.evalP, Env.get]
  rw [hk]
  rfl

/-- The main path on the binary64 at variable 0, before the sign, on the kernel program `ktIR`. -/
def dhPosIR (ktIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) {Γ : List Ty}
    (fn : PiFn) : Exp (.f64 :: Γ) .f64 :=
  .let_ "r" dhRIR <|
  -- [kf, r, a]
  .let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wKD)) (.f64 wC)) <|
  -- [y, kf, r, a]
  .let_ "y" (.sub64 (.mul64 (v# 1) (.f64 w32)) (.mul64 (.sub64 (v# 0) (.f64 wC)) (.f64 w45))) <|
  -- [i, y, kf, r, a]
  .let_ "i" (.trunc (.bits64 (v# 1))) <|
  .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.zext (.and (v# 0) (.word 63#32)))) (.word 1#64))
    (ppPoleIR fn (.ofBits64 (.table "" (ppTab fn) (.and (.shr (v# 0) 6) (.word 3#32)))))
    ktIR

set_option maxRecDepth 10000 in
private theorem dhPosIR_eval {ktIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64}
    {kt : BitVec 32 → Binary64 → Binary64} (hk : KtIR ktIR kt) {Γ : List Ty}
    (fn : PiFn) (a : Binary64) (ρ : Env Γ) :
    (dhPosIR ktIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = dhPos kt fn a := by
  cases fn <;>
  · simp only [dhPosIR, ppPoleIR, Exp.evalP, Env.get, dhRIR_eval, decide_eq_true_eq]
    rw [hk]
    unfold dhPos ppExact dgY pfIdx
    rfl

/-- The result below `2^-54`, in the context `[ax, ux, x]`. -/
def dhTinyIR : PiFn → Exp [.u64, .u64, .f64] .f64
  | .cos => .f64 0x3ff0000000000000
  | .sin => .mul64 (v# 2) (.f64 wRad)
  | .tan => .mul64 (v# 2) (.f64 wRad)

/-- The whole program; underflow (`Flag`) where the path below `2^-54` gives a subnormal. -/
def dhIR (ktIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) (fn : PiFn) :
    Exp [.f64] .f64 :=
  .let_ "" (.bits64 (v# 0))
  (.let_ "" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 0) (.word 0x3c90000000000000#64))
        (.let_ "" (dhTinyIR fn) (.flag .underflow (v# 0) (v# 0)))
        (.ofBits64 (.xor (.bits64 (.let_ "" dhWIR (.let_ "" (.ofBits64 (v# 0)) (dhPosIR ktIR fn))))
          (ppSgnIR fn (v# 1)))))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- The function an instance names, on the kernel program `ktIR`. -/
def dhFn (ktIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) (fn : PiFn)
    (name : String) : Fn1D :=
  ⟨name, dhIR ktIR fn⟩

set_option maxRecDepth 10000 in
theorem dhFn_run {ktIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64}
    {kt : BitVec 32 → Binary64 → Binary64} (hk : KtIR ktIR kt) (fn : PiFn)
    (name : String) (x : Binary64) : (dhFn ktIR fn name).run x = dhF kt fn x := by
  cases fn <;>
  · unfold dhFn Fn1D.run Exp.eval dhIR
    simp only [ppSgnIR, dhTinyIR, Exp.evalP, Env.get, dhWIR_eval, decide_eq_true_eq]
    rw [dhPosIR_eval hk]
    unfold dhF ppSgn dhTiny
    rfl

end Mathri.Special.Deg
