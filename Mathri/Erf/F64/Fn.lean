/-
The binary64 `erf` as MathriIR programs and their Lean models in the rounding mode `m`. No FMA:
the same programs serve both ladders. On `x`, `ax` the word of `|x|`:

    |x| < 2^-30:        the integer path (`e64Tiny`): the word of `RN(2/√π·x)`-or-a-neighbour from
                        the significand times a 64-bit `2/√π`, with 64-bit products of 26/32-bit
                        halves; mode independent
    2^-30 ≤ |x| < 1/16:  `x·(c1 + w·S(w))`, `w = x·x`, as the double-double head `Mathri.F64.hddM`
                        with `c0 = 0`, `c1 = c1h + c1l`, tail `c1l + w·S(w)` (`e64SmallM`)
    1/16 ≤ |x| < 95/16:  on `a = |x|`, `i = ⌊16a⌋` from the word, `z = a - (2i + 1)/32` (exact),
                        `P_i(z) = c0 + c1·z + z²·Q_i(z)` as `hddM` with the tail `c1l + z·Q_i(z)`,
                        then the sign of `x` (`e64CellM`)
    95/16 ≤ |x|:         `±1` (`erf` is within `2^-54` of it)
    ±∞ → ±1, NaN → NaN

The pair `(s, l)` of the kernel ends as `s + l` (`e64F false`, the program of round-to-nearest) or
as `Mathri.F64.fixDD m s l` (`e64F true`, the program of the directed modes).
-/
module

public import Mathri.F64.HornerDD
public import Mathri.Erf.F64.Words
public import Mathri.F64.ModeDD
public import Mathri.Erf.F32.Fn
public import Mathri.Erf.F64.Poly
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)

/-- `2^-30`, `1/16` and `95/16` as word magnitudes. -/
def wTiny64 : Nat := 0x3e10000000000000
def wSmall64 : Nat := 0x3fb0000000000000
def wBig64 : Nat := 0x4017c00000000000

/-- `±1` and NaN. -/
def eOne64 : Nat := 0x3ff0000000000000
def eMOne64 : Nat := 0xbff0000000000000
def eNaN64 : Nat := 0x7ff8000000000000

/-- `2/√π·2^63`, rounded to nearest, in two halves. -/
def tC1 : BitVec 64 := 0x906eba82#64
def tC0 : BitVec 64 := 0x14db688d#64

/-! ## The models -/

/-- The cell of `ax`: `⌊16a⌋` for `1/16 ≤ a < 8`. -/
def e64Idx (ax : BitVec 64) : BitVec 32 :=
  (((ax &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>>
    ((1071#64 - (ax >>> 52)).toNat % 64)).setWidth 32

/-- A coefficient of the cell `i`. -/
def e64Co (W : E64Words) (k : Nat) (i : BitVec 32) : Binary64 := f64w (erfTab (W.T.getD k []) i)

/-- A head scheme: the pair of `c0h + c0l + z·c1h + z·r` (`Mathri.F64.hddM`). -/
abbrev HeadFn := Mode → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 →
    Binary64 × Binary64

/-- A tail scheme: `c1l + z·Q(z)` (`Mathri.Erf.tailM`). -/
abbrev TailFn := Mode → Binary64 → Binary64 → List ℕ → Binary64

/-- The cell path on `ax`, before the sign, on the head `hd` and the tail `tl`. -/
noncomputable def e64CellG (hd : HeadFn) (tl : TailFn) (m : Mode) (W : E64Words) (ax : BitVec 64) :
    Binary64 × Binary64 :=
  let i := e64Idx ax
  let z := sub64M m (f64w ax.toNat) (f64w (erfTab W.C i))
  hd m (e64Co W 0 i) (e64Co W 1 i) (e64Co W 2 i) z
    (tl m (e64Co W 3 i) z ((W.T.drop 4).map fun T => erfTab T i))

/-- The small path on `x`, on the head `hd` and the tail `tl`. -/
noncomputable def e64SmallG (hd : HeadFn) (tl : TailFn) (m : Mode) (W : E64Words) (x : Binary64) :
    Binary64 × Binary64 :=
  let w := mul64M m x x
  hd m (f64w 0) (f64w 0) (f64w (W.S.getD 0 0)) x (tl m (f64w (W.S.getD 1 0)) w (W.S.drop 2))

/-- The kernel on `2^-30 ≤ |x| < 95/16`, with the sign of `x`, from the small path `sm` on `x` and
the cell path `ce` on `ax`. -/
noncomputable def e64KerG (sm : Binary64 → Binary64 × Binary64)
    (ce : BitVec 64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  let ax := bits64 x &&& 0x7fffffffffffffff#64
  if ax.toNat < wSmall64 then sm x
  else
    let p := ce ax
    if (bits64 x).toNat < 0x8000000000000000 then p else (-p.1, -p.2)

/-- The cell path on `ax`, before the sign. -/
noncomputable def e64CellM (m : Mode) (W : E64Words) (ax : BitVec 64) : Binary64 × Binary64 :=
  e64CellG hddM tailM m W ax

/-- The small path on `x`. -/
noncomputable def e64SmallM (m : Mode) (W : E64Words) (x : Binary64) : Binary64 × Binary64 :=
  e64SmallG hddM tailM m W x

/-- The kernel on `2^-30 ≤ |x| < 95/16`, with the sign of `x`. -/
noncomputable def e64KerM (m : Mode) (W : E64Words) (x : Binary64) : Binary64 × Binary64 :=
  e64KerG (e64SmallM m W) (e64CellM m W) x

/-- The integer path on the word `u` of `x`: `T ≈ m·C/2^53` for the significand `m` of `x` and
`C ≈ 2/√π·2^63`, then `N ≈ T/2^(10+j)`, `j = 1` when `T ≥ 2^63`, as the significand of the
result. -/
def tinyT (mm : BitVec 64) : BitVec 64 :=
  (((mm >>> 26) * tC1) <<< 5) + (((mm >>> 26) * tC0) >>> 27) +
    (((mm &&& 0x3ffffff#64) * tC1) >>> 21) + (((mm &&& 0x3ffffff#64) * tC0) >>> 53)

/-- The word of the integer path's result. -/
def tinyWord (u : BitVec 64) : BitVec 64 :=
  let E := (u >>> 52) &&& 0x7ff#64
  let mm := if E = 0#64 then u &&& 0xfffffffffffff#64
    else (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64
  let T := tinyT mm
  let j := T >>> 63
  (u &&& 0x8000000000000000#64) +
    (((if E = 0#64 then j else E - 1#64 + j)) <<< 52) +
    ((T + (0x200#64 <<< (j.toNat % 64))) >>> ((10#64 + j).toNat % 64))

/-- The integer path. -/
def e64Tiny (x : Binary64) : Binary64 := f64w (tinyWord (bits64 x)).toNat

/-- The program on the kernel `kp`: its pair ends through `fin`. -/
noncomputable def e64FG (kp : Binary64 → Binary64 × Binary64)
    (fin : Mode → Binary64 → Binary64 → Binary64) (m : Mode) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax.toNat < wBig64 then
      if ax.toNat < wTiny64 then e64Tiny x
      else fin m (kp x).1 (kp x).2
    else if ux.toNat < 0x8000000000000000 then f64w eOne64 else f64w eMOne64
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w eOne64 else f64w eMOne64)
  else f64w eNaN64

/-- The program: the kernel's pair ends through `fin`. -/
noncomputable def e64F (fin : Mode → Binary64 → Binary64 → Binary64) (m : Mode) (W : E64Words)
    (x : Binary64) : Binary64 :=
  e64FG (e64KerM m W) fin m x

/-- The last step of round-to-nearest: `s + l`. -/
noncomputable def finRN (m : Mode) (s l : Binary64) : Binary64 := add64M m s l

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The cell, from `ax` in `v# 0`. -/
def e64IdxIR : Exp (.u64 :: Γ) .u32 :=
  .trunc (.shrv (.or (.and (v# 0) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
    (.isub (.word 1071#64) (.shr (v# 0) 52)))

/-- The cell path, in the context `[ax, …]`. -/
def e64CellIR (W : E64Words) : Exp (.u64 :: Γ) (.tup [.f64, .f64]) :=
  -- i: [i, ax, …]
  .note (.rem "Cell path for 1/16 <= a = |x| < 95/16: i = floor(16*a), z = a - (2*i + 1)/32 (exact),\nerf(a) = c0 + c1*z + z^2*Q_i(z), with c0 = c0h + c0l and c1 = c1h + c1l.") <|
  .let_ "i" e64IdxIR <|
  -- z: [z, i, ax, …]
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.ofBits64 (.table "" W.C (v# 0)))) <|
  -- c0h: [c0h, z, i, …]
  .let_ "c0h" (.ofBits64 (.table "" (W.T.getD 0 []) (v# 1))) <|
  -- c0l: [c0l, c0h, z, i, …]
  .let_ "c0l" (.ofBits64 (.table "" (W.T.getD 1 []) (v# 2))) <|
  -- c1h: [c1h, c0l, c0h, z, i, …]
  .let_ "c1h" (.ofBits64 (.table "" (W.T.getD 2 []) (v# 3))) <|
  -- z: [z, c1h, c0l, c0h, z, i, …]
  .let_ "z" (v# 3) <|
  -- r: [r, z, c1h, c0l, c0h, z, i, …]
  .note (.rem "Tail r = c1l + z*Q_i(z) by Horner's scheme; then the head is summed as a pair s + l.") <|
  .let_ "r" (.add64 (.ofBits64 (.table "" (W.T.getD 3 []) (v# 5)))
    (.mul64 (v# 0) (hornerTIR (v# 0) (v# 5) (W.T.drop 4))))
  hddIR

/-- The small path, in the context `[ax, ux, x, …]`. -/
def e64SmallIR (W : E64Words) : Exp (.u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- w: [w, ax, ux, x, …]
  .note (.rem "Small path for |x| < 1/16: erf(x) = x*(c1 + w*S(w)) with w = x*x, c1 = c1h + c1l.\nThe pair is formed like in the cell path, with c0 = 0 and z = x.") <|
  .let_ "w" (.mul64 (v# 2) (v# 2)) <|
  -- [c0h, w, …], [c0l, c0h, w, …], [c1h, c0l, c0h, w, …]
  .let_ "c0h" (.f64 0) <| .let_ "c0l" (.f64 0) <| .let_ "c1h" (.f64 (W.S.getD 0 0)) <|
  -- z = x: [z, c1h, c0l, c0h, w, ax, ux, x, …]
  .let_ "z" (v# 6) <|
  -- r: [r, z, c1h, c0l, c0h, w, …]
  .let_ "r" (.add64 (.f64 (W.S.getD 1 0)) (.mul64 (v# 4) (hornerIR (v# 4) (W.S.drop 2))))
  hddIR

/-- The kernel from the small path `S` and the cells `C`, in the context `[ax, ux, x, …]`. -/
def e64KerIRG (S C : Exp (.u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Kernel for 2^-30 <= |x| < 95/16: erf(x) = s + l. ax is the word of |x|.") <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 wSmall64))) S
    -- [l, s, ax, ux, x, …]
    -- the sign of `x` into both words, by its sign bit (no branch)
    (.note (.rem "|x| >= 1/16: the cell path on |x|; then copy the sign of x into both words, by XOR of\nthe sign bit (no branch).") <|
    (.unpack (names := ["s", "l"]) C
      (.tcons (.ofBits64 (.xor (.bits64 (v# 1)) (.and (v# 3) (.word 0x8000000000000000#64))))
        (.tcons (.ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word 0x8000000000000000#64))))
          .tnil))))

/-- The kernel, in the context `[ax, ux, x, …]`. -/
def e64KerIR (W : E64Words) : Exp (.u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  e64KerIRG (e64SmallIR W) (e64CellIR W)

/-- `tinyT`, from `mm` in `v# 0`. -/
def tinyTIR : Exp (.u64 :: Γ) .u64 :=
  .iadd (.iadd (.iadd (.shl (.imul (.shr (v# 0) 26) (.word tC1)) 5)
      (.shr (.imul (.shr (v# 0) 26) (.word tC0)) 27))
    (.shr (.imul (.and (v# 0) (.word 0x3ffffff#64)) (.word tC1)) 21))
    (.shr (.imul (.and (v# 0) (.word 0x3ffffff#64)) (.word tC0)) 53)

/-- `tinyWord`, from `u` in `v# 0`. -/
def tinyIR : Exp (.u64 :: Γ) .u64 :=
  -- E: [E, u, …]
  .note (.rem "Integer path for |x| < 2^-30: erf(x) is 2/sqrt(pi)*x rounded, or a neighbour of it,\ncomputed with integers only, so it does not depend on the rounding mode.\nE = biased exponent, mm = significand of x (with the implicit bit if x is normal).") <|
  .let_ "E" (.and (.shr (v# 0) 52) (.word 0x7ff#64)) <|
  -- mm: [mm, E, u, …]
  .let_ "mm" (.ite (.eq (v# 0) (.word 0#64)) (.and (v# 1) (.word 0xfffffffffffff#64))
    (.or (.and (v# 1) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))) <|
  -- T: [T, mm, E, u, …]
  .note (.rem "T ~ mm*C/2^53 with C ~ 2/sqrt(pi)*2^63, from 64-bit products of 26/32-bit halves.") <|
  .let_ "T" tinyTIR <|
  -- j: [j, T, mm, E, u, …]
  .note (.rem "j = 1 when T >= 2^63: the result takes one more bit of shift and exponent.") <|
  .let_ "j" (.shr (v# 0) 63) <|
  .iadd (.iadd (.and (v# 4) (.word 0x8000000000000000#64))
      (.shl (.ite (.eq (v# 3) (.word 0#64)) (v# 0) (.iadd (.isub (v# 3) (.word 1#64)) (v# 0))) 52))
    (.shrv (.iadd (v# 1) (.shlv (.word 0x200#64) (v# 0))) (.iadd (.word 10#64) (v# 0)))

/-- The last step: `s + l`, or the correction of `Mathri.F64.fixDD`, in the context
`[l, s, …]`. -/
def e64FinIR (dir : Bool) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  if dir then
    -- y: [y, l, s, …], e: [e, y, l, s, …]
    .note (.rem "Directed modes: y = s + l, e = (s - y) + l is its error, and y + (e + e) gives the\nfinal rounding.") <|
    .let_ "y" (.add64 (v# 1) (v# 0)) <| .let_ "e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
      .add64 (v# 1) (.add64 (v# 0) (v# 0))
  else .add64 (v# 1) (v# 0)

end

/-- The program from the kernel `K`, in the context `[ax, ux, x]`. -/
def e64IRG (K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (dir : Bool) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "erf(x). ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wBig64)))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
        (.note (.rem "|x| < 2^-30: integer path")
          (.ofBits64 (.let_ "u" (v# 1) tinyIR)))
        (.note (.rem "2^-30 <= |x| < 95/16: erf(x) = s + l, rounded")
          (.unpack (names := ["s", "l"]) K (e64FinIR dir))))
      (.note (.rem "95/16 <= |x|: +-1, as erf(x) is within 2^-54 of it")
        (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 eOne64) (.f64 eMOne64))))
    (.note (.rem "+-inf gives +-1, NaN gives NaN")
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 eOne64) (.f64 eMOne64))
      (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- The program. -/
def e64IR (dir : Bool) (W : E64Words) : Exp [.f64] .f64 := e64IRG (e64KerIR W) dir

/-! ## The programs compute the models -/

section
variable (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}

theorem e64CellIR_evalM (W : E64Words) (ax : BitVec 64) (ρ : Env Γ) :
    (e64CellIR W).evalM m pool (.cons ax ρ) =
      ((e64CellM m W ax).1, (e64CellM m W ax).2, ()) := by
  simp only [e64CellIR, e64IdxIR, Exp.evalM, Env.get, hornerTIR_evalM, hddIR_evalM]
  rfl

theorem e64SmallIR_evalM (W : E64Words) (ax ux : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (e64SmallIR W).evalM m pool (.cons ax (.cons ux (.cons x ρ))) =
      ((e64SmallM m W x).1, (e64SmallM m W x).2, ()) := by
  simp only [e64SmallIR, Exp.evalM, Env.get, hornerIR_evalM, hddIR_evalM]
  rfl

/-- The kernel's program on `[ax, ux, x]` is `e64KerG`, when its small path and cells are. -/
theorem e64KerIRG_evalM {S C : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {sm : Binary64 → Binary64 × Binary64} {ce : BitVec 64 →
    Binary64 × Binary64} (x : Binary64)
    (hS : S.evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((sm x).1, (sm x).2, ()))
    (hC : C.evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((ce (bits64 x &&& 0x7fffffffffffffff#64)).1, (ce (bits64 x &&& 0x7fffffffffffffff#64)).2,
        ())) :
    (e64KerIRG S C).evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((e64KerG sm ce x).1, (e64KerG sm ce x).2, ()) := by
  unfold e64KerIRG e64KerG
  simp only [Exp.evalM, Env.get, hS, hC, Env.pushT, List.reverseAux]
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall64
  · have : decide ((bits64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wSmall64).toNat) = true := by
      simpa [wSmall64] using h
    simp only [this, h, ite_true]
  · have : decide ((bits64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wSmall64).toNat) = false := by
      simpa [wSmall64] using h
    simp only [this, h, ite_false, Bool.false_eq_true]
    have hsg : ∀ a : Binary64, (ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ^^^
          (bits64 x &&& 0x8000000000000000#64)).toNat : Binary64) =
        if (bits64 x).toNat < 0x8000000000000000 then a else -a := fun a => by
      rw [sp64_bits]; exact sp64_sgn a x
    rw [hsg, hsg]
    split_ifs <;> rfl

theorem tinyIR_evalM (u : BitVec 64) (ρ : Env Γ) :
    (tinyIR (Γ := Γ)).evalM m pool (.cons u ρ) = tinyWord u := by
  simp only [tinyIR, tinyTIR, Exp.evalM, Env.get, decide_eq_true_eq, tinyWord, tinyT]

end

end Mathri.Erf
