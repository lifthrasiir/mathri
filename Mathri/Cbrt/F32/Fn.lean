/-
`mathri_cbrtf_cr` as MathriIR and as its Lean model in the rounding mode `m` (every operation
rounding in `m`, `cbF`, `fn_runM`). With `d = x` in binary64 (exact) and its word `wd`:

    E = the exponent field of wd, n = E - 573, q = ⌊n/3⌋ = (n·21846) >> 16, i = n - 3q
                                    |x| = m·2^(3(q - 150) + i), m ∈ [1, 2) the significand of wd
    j = the top 7 bits of m's fraction
    t = m·R[j] - 1                  exact (`m` has 24 bits, `R[j]` 9), |t| ≤ 299/65536
    Q = ((1 + c1·t) + c2·t²) + t³·((c3 + c4·t) + c5·t²)        ≈ ∛(1 + t)
    g = G[128i + j]·2^(q - 150), with the sign of x (through the word: exact)
    y = g·Q                         ≈ ±∛|x| = ±∛(2^i/R[j])·∛(1 + t)·2^(q - 150)
    the low 28 bits of y's word within 32 of a multiple of 2^28   → the cold path `cbHard`
    otherwise                       → rnd(y)

A binary32 value or midpoint (at least `2^-126`) is a binary64 whose low 28 bits are zero. The
cold path takes the nearest such `b = B·2^e` (word `cb·2^28`, `B` of 25 bits) and the sign of
`|x| - b³`, exactly in 64-bit integers: `D = X·2^s - B³` modulo `2^64`, `X` the 24-bit significand
of `x` and `s = E - 3·Eb + 2095` (`Eb` the exponent field of `b`); then `z = b` on `D = 0`
(`|x| = b³`), else `b` nudged by one binary64 ulp toward the cube root, and `rnd(±z)`.

Specials (`±0`, `±∞`, NaN): `x + x`. The program uses no FMA.
-/
module

public import Mathri.Cbrt.Kernel
public import Mathri.F64.Mode
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

section
variable (m : Mode)

/-- The binary64 of the cold path, from the words `wy` of `y` and `wd` of `x`: `cb` the index of the
nearest point `b = B·2^(Eb - 1047)` of the 25-bit grid (word `cb·2^28`, `B = 2^24 + cb mod 2^24`,
`Eb = ⌊cb/2^24⌋`), nudged by one word toward the cube root unless `|x| = b³`. -/
def cbHardZ (wy wd : BitVec 64) : Binary64 :=
  let cb := ((wy &&& 0x7fffffffffffffff#64) + 0x8000000#64) >>> 28
  let D := ((((wd &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29) <<<
      (((((wd >>> 52) &&& 0x7ff#64) - (cb >>> 24) * 3#64) + 2095#64).toNat % 64)) -
    (let B := (cb &&& 0xffffff#64) ||| 0x1000000#64; B * B * B)
  ExecFloat.Binary.ofNatBits
    ((if D = 0#64 then cb <<< 28 else if D.toNat < (0x8000000000000000#64).toNat then (cb <<< 28) + 1#64
      else (cb <<< 28) - 1#64) ||| (wd &&& 0x8000000000000000#64)).toNat

/-- The cold path: `rnd` of `cbHardZ`. -/
noncomputable def cbHard (wy wd : BitVec 64) : Binary32 := rndM m (cbHardZ wy wd)

/-- `±G[128i + j]·2^(q - 150)` for the word `wd`. -/
def cbScale (wd : BitVec 64) : Binary64 :=
  let n := ((wd >>> 52) &&& 0x7ff#64) - 573#64
  let q := (n * 21846#64) >>> 16
  let i := n - q * 3#64
  ExecFloat.Binary.ofNatBits
    (((Data.G.getD ((((i <<< 7) + ((wd >>> 45) &&& 127#64)).setWidth 32).toNat % Data.G.length) 0) +
      ((q - 150#64) <<< 52)) ||| (wd &&& 0x8000000000000000#64)).toNat

/-- `y`, from the word `wd` of `x`. -/
noncomputable def cbY (wd : BitVec 64) : Binary64 :=
  mul64M m (cbScale wd) (cbPolyM m (sub64M m (mul64M m (cbSig wd) (cbR wd)) (f64w wOne64)))

/-- The kernel, on a finite nonzero `x`. -/
noncomputable def cbKer (x : Binary32) : Binary32 :=
  let wd := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x))
  let wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cbY m wd))
  if ((wy + 32#64) &&& 0xfffffff#64).toNat < (64#64).toNat then cbHard m wy wd
  else rndM m (cbY m wd)

/-- The model of `cbrtf`. -/
noncomputable def cbF (x : Binary32) : Binary32 :=
  let a := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  if (a - 1#32).toNat < (0x7f7fffff#32).toNat then cbKer m x else ExecFloat.Binary.add x x m

end

/-! ## The MathriIR -/

/-- The binary64 of the cold path, in the context `[D, wb, cb, wd, wy]`. -/
def cbHardZIR : Exp [.u64, .u64, .u64, .u64, .u64] .f64 :=
  .note (.rem "b if |x| = b^3, else b moved one double toward the cube root; sign of x.") <|
  .ofBits64 (.or
    (.ite (.eq (v# 0) (.word 0#64)) (v# 1)
      (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) (.iadd (v# 1) (.word 1#64))
        (.isub (v# 1) (.word 1#64))))
    (.and (v# 3) (.word 0x8000000000000000#64)))

/-- The cold path around `body`, of the parameters `[wy, wd]` (context `[wd, wy]`). -/
def cbHardLets {τ : Ty} (body : Exp [.u64, .u64, .u64, .u64, .u64] τ) : Exp [.u64, .u64] τ :=
  -- cb: [cb, wd, wy]
  .let_ "cb"
      (.note (.rem "Cold path: b = B * 2^e is y rounded to the 25-bit grid (word cb * 2^28).")
      (.shr (.iadd (.and (v# 1) (.word 0x7fffffffffffffff#64)) (.word 0x8000000#64)) 28))
  -- wb: [wb, cb, wd, wy]
  (.let_ "wb" (.shl (v# 0) 28)
  -- D: [D, wb, cb, wd, wy]
  (.let_ "D" (.note (.rem "D = X * 2^s - B^3 mod 2^64 tells the sign of |x| - b^3.") <| .isub
      (.shlv (.shr (.or (.and (v# 2) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64)) 29)
        (.iadd (.isub (.and (.shr (v# 2) 52) (.word 0x7ff#64)) (.imul (.shr (v# 1) 24) (.word 3#64)))
          (.word 2095#64)))
      (.let_ "B" (.or (.and (v# 1) (.word 0xffffff#64)) (.word 0x1000000#64))
        (.imul (.imul (v# 0) (v# 0)) (v# 0))))
  body))

/-- The cold path, of the parameters `[wy, wd]` (context `[wd, wy]`). -/
def cbHardIR : Exp [.u64, .u64] .f32 := cbHardLets (.rnd cbHardZIR)

/-- `cbY` with `wd` in `v# 0`. -/
def cbYIR {Γ : List Ty} : Exp (.u64 :: Γ) .f64 :=
  .mul64
    -- the scale: n: [n, wd, …]
    (.let_ "n"
      (.note (.rem "Scale +-G[128*i + j] * 2^(q - 150): n = exponent - 573 = 3*q + i, i < 3.")
        (.isub (.and (.shr (v# 0) 52) (.word 0x7ff#64)) (.word 573#64)))
    -- q: [q, n, wd, …]
    (.let_ "q" (.shr (.imul (v# 0) (.word 21846#64)) 16)
    -- i: [i, q, n, wd, …]
    (.let_ "i" (.isub (v# 1) (.imul (v# 0) (.word 3#64)))
      (.ofBits64 (.or
        (.iadd (.table "" Data.G (.trunc (.iadd (.shl (v# 0) 7) (.and (.shr (v# 3) 45) (.word 127#64)))))
          (.shl (.isub (v# 1) (.word 150#64)) 52))
        (.and (v# 3) (.word 0x8000000000000000#64)))))))
    (.let_ "t" (.note (.rem "t = M*R[j] - 1 is exact; then Q(t) ~= cbrt(1 + t).") <| .sub64
        (.mul64 (.ofBits64 (.or (.and (v# 0) (.word 0xfffffffffffff#64)) (.word 0x3ff0000000000000#64)))
          (.ofBits64 (.table "" Data.R (.trunc (.and (.shr (v# 0) 45) (.word 127#64))))))
        (.f64 wOne64))
      cbPolyIR)

/-- The program, on `x` in context `[a, w, x]` (`w` its word, `a` that of `|x|`). -/
def cbIR : Exp [.f32] .f32 :=
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrtf(x) in binary64: y = scale * Q(t), rounded once to float.")
      (.bits (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    -- wd: [wd, a, w, x]
    (.let_ "wd" (.bits64 (.ext (v# 2)))
    -- wy: [wy, wd, a, w, x]
    (.let_ "wy" (.bits64 cbYIR)
      (.ite
          (.note
            (.rem "y within 32 units of a multiple of 2^28 (binary32 value or midpoint): exact.")
          (.ult (.and (.iadd (v# 0) (.word 32#64)) (.word 0xfffffff#64)) (.word 64#64)))
        (.call (ps := [.u64, .u64]) (params := ["wy", "wd"]) "cbrtf_hard" .cold cbHardIR
          (.tcons (v# 0) (.tcons (v# 1) .tnil)))
        (.rnd (.ofBits64 (v# 0))))))
    (.note (.rem "\nZero, infinities and NaN: x + x.") (.add (v# 2) (v# 2)))))

/-- The program. -/
def fn : Fn1 := ⟨"mathri_cbrtf_cr", cbIR⟩

/-! ## The program runs as its model -/

private theorem cbHardIR_evalM' (m : Mode) (wy wd : BitVec 64) :
    cbHardIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons wd (.cons wy .nil)) =
      cbHard m wy wd := by
  simp only [cbHardIR, cbHardLets, cbHardZIR, cbHard, cbHardZ, Exp.evalM, Env.get,
    decide_eq_true_eq]
  rfl

/-- `cbHardZIR` on the words of its context. -/
theorem cbHardZIR_evalM (m : Mode) (pool : Nat → Binary32) (D wb cb wd wy : BitVec 64) :
    cbHardZIR.evalM m pool (.cons D (.cons wb (.cons cb (.cons wd (.cons wy .nil))))) =
      ExecFloat.Binary.ofNatBits
        ((if D = 0#64 then wb else if D.toNat < (0x8000000000000000#64).toNat then wb + 1#64
          else wb - 1#64) ||| (wd &&& 0x8000000000000000#64)).toNat := by
  simp only [cbHardZIR, Exp.evalM, Env.get, decide_eq_true_eq]

/-- `cbHardLets body` runs `body` on the words of the cold path, as `cbHardZ` computes them. -/
theorem cbHardLets_evalM {τ : Ty} (body : Exp [.u64, .u64, .u64, .u64, .u64] τ) (m : Mode)
    (pool : Nat → Binary32) (wy wd : BitVec 64) :
    (cbHardLets body).evalM m pool (.cons wd (.cons wy .nil)) =
      let cb := ((wy &&& 0x7fffffffffffffff#64) + 0x8000000#64) >>> 28
      let D := ((((wd &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29) <<<
          (((((wd >>> 52) &&& 0x7ff#64) - (cb >>> 24) * 3#64) + 2095#64).toNat % 64)) -
        (let B := (cb &&& 0xffffff#64) ||| 0x1000000#64; B * B * B)
      body.evalM m pool (.cons D (.cons (cb <<< 28) (.cons cb (.cons wd (.cons wy .nil))))) := by
  simp only [cbHardLets, Exp.evalM, Env.get]

/-- The same, at the type of a call's body (`ps.reverseAux []`). -/
theorem cbHardIR_evalM (m : Mode) (wy wd : BitVec 64) :
    @Exp.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ([Ty.u64, Ty.u64].reverseAux []) .f32
      cbHardIR (.cons wd (.cons wy .nil)) = cbHard m wy wd :=
  cbHardIR_evalM' m wy wd

theorem cbYIR_evalM (m : Mode) {Γ : List Ty} (wd : BitVec 64) (ρ : Env Γ) :
    (cbYIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons wd ρ) = cbY m wd := by
  simp only [cbYIR, cbPolyIR, Exp.evalM, Env.get]
  rfl

/-- The bits of a binary64 are a word: `ofBits64 (bits64 y) = y`. -/
theorem ofBits_bits (y : Binary64) :
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat : Binary64) = y := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y), ExecFloat.Binary.ofNatBits_toNatBits]

/-- **`cbrtf` in the mode `m` is its model.** -/
theorem fn_runM (m : Mode) (x : Binary32) : fn.runM m x = cbF m x := by
  unfold fn Fn1.runM cbIR cbF cbKer
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cbYIR_evalM, Env.pushT, ofBits_bits,
    cbHardIR_evalM]
  rfl

end Mathri.Cbrt.F32
