/-
The kernel `LK` of the binary32 logarithms (docs/logf.md), in any rounding mode: for a normal
binary64 `v > 0` of word `iv` and `λ = 1 / log b`,

    E = iv >> 52,  j = (iv >> 44) & 255,  z = the significand of v in [1, 2)
    w = fma(z, P[j], -λ)                          λ·(z·R[j] - 1), R[j] ≈ 1/z short, P[j] = λ·R[j]
    T = fma(E, λ·log 2, L[j])                     L[j] = -λ·log R[j] - 1023·λ·log 2 - 2^-39
    r = T + fma(w·w, fma(w, q1, q0), w)

so that `r ≤ log_b v ≤ r + 2^-38` (`Mathri.Log.LK.lkKerM_spec`). The rows `(P[j], L[j])` lie next to
each other in one table of 512 words.

`lkFn`: a program that runs the kernel at an argument `a(x)` where a test `t(x)` holds, and returns
`rnd r` if `rnd r` and `rnd (r + 2^-38)` agree, else the slow program `f`; where the test fails it
returns `rest(x)` (`lkShell`). `lkPos` is the test of the logarithms: `x` positive and finite.
-/
module

public import Mathri.Log.F32.CR.LK.Frame

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of one base: `-λ`, `λ·log 2`, the coefficients, and the rows `P[j], L[j]`. -/
structure Words where
  nlam : Nat
  k : Nat
  q0 : Nat
  q1 : Nat
  tab : List (BitVec 64)

/-- The width `2^-38` of the bracket. -/
def wBr : Nat := 0x3d90000000000000

/-- The entry of a table at the word `i`. -/
def tabAt (T : List (BitVec 64)) (i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD (i.toNat % T.length) 0).toNat

/-- The index `2·j` of the row. -/
def rowIx (iv : BitVec 64) : BitVec 32 := (iv >>> 43).setWidth 32 &&& 510#32

/-- The significand `z` in `[1, 2)`. -/
def sigF (iv : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((iv &&& 0x000fffffffffffff#64) ||| 0x3ff0000000000000#64).toNat

section
variable (m : Mode) (W : Words)

/-- `T`, the part of the exponent and the table. -/
def lkTM (iv : BitVec 64) : Binary64 :=
  fma64M m (cvt64M m (iv >>> 52)) (f64w W.k) (tabAt W.tab (rowIx iv ||| 1#32))

/-- The polynomial `w + w²·(q0 + w·q1)`. -/
def lkPM (w : Binary64) : Binary64 :=
  fma64M m (mul64M m w w) (fma64M m w (f64w W.q1) (f64w W.q0)) w

/-- **The kernel.** -/
def lkKerM (v : Binary64) : Binary64 :=
  add64M m (lkTM m W (bits64 v))
    (lkPM m W (fma64M m (sigF (bits64 v)) (tabAt W.tab (rowIx (bits64 v))) (f64w W.nlam)))

/-- The upper end `r + 2^-38`. -/
def lkHiM (r : Binary64) : Binary64 := add64M m r (f64w wBr)

/-- The program: where `t x` holds, the kernel at `a x` with the bracket test, else `f`; `rest` where
it does not. -/
def lkShell (t : Binary32 → Bool) (a : Binary32 → Binary64) (f rest : Binary32 → Binary32)
    (x : Binary32) : Binary32 :=
  if t x = true then
    if rndM m (lkKerM m W (a x)) < rndM m (lkHiM m (lkKerM m W (a x))) then f x
    else rndM m (lkKerM m W (a x))
  else rest x

end

/-! ## The programs -/

/-- The kernel at `v`. -/
def lkKerIR (W : Words) {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "v = 2^e * z, z in [1, 2): 2j picks the table row of z's top 8 fraction bits") <|
  .let_ "iv" (.bits64 v)
  (.let_ "ix" (.and (.trunc (.shr (v# 0) 43)) (.word 510#32))
  (.note (.rem "w = z * P[j] - lambda, a small argument near 0") <|
   .let_ "w" (.fma64
      (.ofBits64 (.or (.and (v# 1) (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64)))
      (.ofBits64 (.table "" W.tab (v# 0))) (.f64 W.nlam))
    (.note (.rem "result = (e*k + L[j]) + (w + w^2*(q0 + w*q1)); e is the biased exponent of v") <|
     .add64
      (.fma64 (.cvt64 (.shr (v# 2) 52)) (.f64 W.k) (.ofBits64 (.table "" W.tab (.or (v# 1) (.word 1#32)))))
      (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 W.q1) (.f64 W.q0)) (v# 0)))))

theorem lkKerIR_evalM (m : Mode) (W : Words) {Γ : List Ty} (v : Exp Γ .f64) (ρ : Env Γ) :
    (lkKerIR W v).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lkKerM m W (v.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [lkKerIR, Exp.evalM, Env.get]
  rfl

/-- The upper end, with `r` at `v# 1`. -/
def lkHiIR {Γ : List Ty} : Exp (.f32 :: .f64 :: Γ) .f64 := .add64 (v# 1) (.f64 wBr)

/-- The word of a binary32. -/
def wordF (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

/-- The program around the kernel, in the context `[ux, x]`; `slow` names the function that runs
`f`. -/
def lkFn (W : Words) (t : Exp [.u32, .f32] .bool) (a : Exp [.u32, .f32] .f64) (f : Fn1)
    (slow : String) (rest : Exp [.u32, .f32] .f32) (name : String) : Fn1 where
  name := name
  body := .let_ "ux" (.bits (v# 0))
    (.note (.rem "fast path where the range test holds: kernel, then a rounding test") <|
     .ite (.expect t true) (bracketIR (lkKerIR W a) lkHiIR (slowIR slow f (v# 3))) rest)

/-- **The program in the mode `m` is the model.** -/
theorem lkFn_runM (m : Mode) (W : Words) {t : Exp [.u32, .f32] .bool} {a : Exp [.u32, .f32] .f64}
    (f : Fn1) (slow : String) {rest : Exp [.u32, .f32] .f32} (name : String)
    {T : Binary32 → Bool} {A : Binary32 → Binary64} {R : Binary32 → Binary32}
    (ht : ∀ x, t.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = T x)
    (ha : ∀ x, a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = A x)
    (hr : ∀ x, rest.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = R x) :
    (lkFn W t a f slow rest name).runM m = lkShell m W T A (f.runM m) R := by
  funext x
  have hb := bracketIR_evalM m (Γ := [.u32, .f32]) (r := lkKerIR W a) (h := lkHiIR)
    (slow := slowIR slow f (v# 3)) (ρ := .cons (wordF x) (.cons x .nil))
    (lkKerIR_evalM m W _ _) rfl (slowIR_evalM m slow f _ _)
  have e : (lkFn W t a f slow rest name).runM m x =
      if t.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) then
        (bracketIR (lkKerIR W a) lkHiIR (slowIR slow f (v# 3))).evalM m
          (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil))
      else rest.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) := rfl
  rw [e, hb, ht, hr, ha]
  rfl

/-! ## The logarithms -/

/-- `0 < x < ∞`. -/
def lkPos (x : Binary32) : Bool := decide ((wordF x - 1#32).toNat < (0x7f7fffff#32).toNat)

def lkPosIR : Exp [.u32, .f32] .bool := .ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)

/-- The results off the positive finite inputs: `-∞` at `±0`, `+∞` at `+∞`, else NaN. -/
def lkEnd (x : Binary32) : Binary32 :=
  if (wordF x &&& 0x7fffffff#32).toNat < (1#32).toNat then ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else if wordF x = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- `lkEnd` on `[ux, x]`, in line: a cold function runs lane by lane in SPMD code. -/
def lkEndIR : Exp [.u32, .f32] .f32 :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
    (.flag .divByZero (v# 1) (.ofBits (.word 0xff800000#32)))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))

theorem lkEndIR_evalM (m : Mode) (x : Binary32) :
    lkEndIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = lkEnd x := by
  simp only [lkEndIR, lkEnd, Exp.evalM, Env.get, decide_eq_true_eq]

/-- The logarithm of base `W`, with the slow program `f`. -/
def logFn (W : Words) (f : Fn1) (slow name : String) : Fn1 :=
  lkFn W lkPosIR (.ext (v# 1)) f slow lkEndIR name

theorem logFn_runM (m : Mode) (W : Words) (f : Fn1) (slow name : String) :
    (logFn W f slow name).runM m = lkShell m W lkPos (extM m) (f.runM m) lkEnd :=
  lkFn_runM m W f slow name (fun _ => rfl) (fun _ => rfl) (lkEndIR_evalM m)

end Mathri.Log.LK
