/-
The binary32 `asinh`, `acosh` and `atanh` with one polynomial that is correctly rounded in every
rounding mode (CellPoly, docs/asinhf.md "CellPoly"), as MathriIR programs and their Lean models in
the mode `m`. With `a = |x|` (`x` for `acosh`), in binary64, every operation rounding in `m`:

    asinhf:  u = a + a²/(1 + √(1 + a²))            y = L(u)
    acoshf:  t = a - 1,  u = t + √(t·(t + 2))      y = L(u)
    atanhf:  u = (a + a)/(1 - a)                   y = L(u)·0.5

and the logarithm `L(u) ≈ log(1 + u)` (`hypLogM`), with tables of 128 entries (`t_j = 1 + j/128`):

    v  = 1 + u;  k = exponent of v;  j = its next 7 bits;  T = 2^k·t_j (v with its low 45 bits cleared)
    r  = ((u - (T - 1))·2^-k)·IT[j]          IT[j] ≈ 1/t_j
    q  = r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·(c6 + r·c7))   (Estrin)
    y  = (k·L2H + LH[j]) + ((k·L2L + LL[j]) + (r + q))

The result is `rnd(±y)`, the sign of `x` put on `y` before the rounding. Below `2^-12` (`asinhf`,
`atanhf`) the programs return `rnd(x·(1 ∓ 2^-26))`, exact in binary64; `acoshf(1) = +0`. Inputs
listed in `E` (by the word of `|x|`) return `rnd(±z)` for their binary64 `z` (an exception, read
through a perfect hash).
-/
module

public import Mathri.F32.CellPoly
public import Mathri.F64.Mode
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- The words of one instance: the coefficients `c2 … c7`, the tables `IT`, `LH`, `LL` and the
two parts `L2H + L2L` of `log 2`. -/
structure CPWords where
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat
  wC5 : Nat
  wC6 : Nat
  wC7 : Nat
  IT : List (BitVec 64)
  LH : List (BitVec 64)
  LL : List (BitVec 64)
  wL2H : Nat
  wL2L : Nat

/-- `1023`. -/
def w1023 : Nat := 0x408ff80000000000

/-- `2`. -/
def wTwo64 : Nat := 0x4000000000000000

/-- `1/2`. -/
def wHalf64 : Nat := 0x3fe0000000000000

/-- `1 - 2^-26` and `1 + 2^-26`, the factors of the paths below `2^-12`. -/
def wTinyAs : Nat := 0x3feffffffc000000
def wTinyAt : Nat := 0x3ff0000004000000

/-- `2^-12`, the least input of the polynomial's path (`asinhf`, `atanhf`). -/
def wCPLo : Nat := 0x39800000

/-- The low 45 bits cleared: `T` from `v`. -/
def wMaskT : BitVec 64 := 0xffffe00000000000#64

/-! ## The Lean model -/

section
variable (m : Mode)

/-- The table entry of `v`'s bits `vb` (`j` = bits 45 … 51). -/
noncomputable def cpTab (T : List (BitVec 64)) (vb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (T.getD ((((vb >>> 45).setWidth 32 &&& 127#32) : BitVec 32).toNat % T.length) 0).toNat

/-- `q = r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·(c6 + r·c7))`, Estrin's scheme. -/
noncomputable def cpPolyM (W : CPWords) (r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  let r4 := mul64M m r2 r2
  mul64M m r2 (add64M m
    (add64M m (add64M m (f64w W.wC2) (mul64M m r (f64w W.wC3)))
      (mul64M m r2 (add64M m (f64w W.wC4) (mul64M m r (f64w W.wC5)))))
    (mul64M m r4 (add64M m (f64w W.wC6) (mul64M m r (f64w W.wC7)))))

/-- The reduced argument `r` from `u` and `v`'s bits `vb`. -/
noncomputable def cpRedM (W : CPWords) (u : Binary64) (vb : BitVec 64) : Binary64 :=
  mul64M m (mul64M m (sub64M m u (sub64M m (ExecFloat.Binary.ofNatBits (vb &&& wMaskT).toNat)
      (f64w wOne64))) (ExecFloat.Binary.ofNatBits ((2046#64 - (vb >>> 52)) <<< 52).toNat))
    (cpTab W.IT vb)

/-- `L(u) ≈ log(1 + u)`. -/
noncomputable def cpLogM (W : CPWords) (u : Binary64) : Binary64 :=
  let vb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (f64w wOne64) u))
  let r := cpRedM m W u vb
  let kd := sub64M m (cvt64M m (vb >>> 52)) (f64w w1023)
  add64M m (add64M m (mul64M m kd (f64w W.wL2H)) (cpTab W.LH vb))
    (add64M m (add64M m (mul64M m kd (f64w W.wL2L)) (cpTab W.LL vb)) (add64M m r (cpPolyM m W r)))

/-- `u` of `asinh` from `a = |x|`. -/
noncomputable def cpArgAsM (a : Binary64) : Binary64 :=
  add64M m a (div64M m (mul64M m a a)
    (add64M m (f64w wOne64) (sqrt64M m (add64M m (f64w wOne64) (mul64M m a a)))))

/-- `u` of `acosh` from `x`. -/
noncomputable def cpArgAcM (x : Binary64) : Binary64 :=
  add64M m (sub64M m x (f64w wOne64)) (sqrt64M m
    (mul64M m (sub64M m x (f64w wOne64)) (add64M m (sub64M m x (f64w wOne64)) (f64w wTwo64))))

/-- `u` of `atanh` from `a = |x|`. -/
noncomputable def cpArgAtM (a : Binary64) : Binary64 :=
  div64M m (add64M m a a) (sub64M m (f64w wOne64) a)

/-- The exceptions, keyed on `ax`, the word of `|x|`: `rnd(±z)` for the listed `z`, the sign that
of the word `ux`; `k` for an input that is not listed. -/
noncomputable def cpExcS (E : List (Nat × Nat)) (ux ax : BitVec 32) (k : Binary32) : Binary32 :=
  match cpLook E ax with
  | some z => rndM m (if ax.toNat < ux.toNat then -(f64w z) else f64w z)
  | none => k

/-- `|x|` in binary64, from the word `ax`. -/
noncomputable def cpAbs (ax : BitVec 32) : Binary64 :=
  extM m (ExecFloat.Binary.ofNatBits ax.toNat)

/-- The kernels at `|x|` (word `ax`): `asinhf`'s, `acoshf`'s and `atanhf`'s binary64 result before
the sign and the rounding. -/
noncomputable def cpKerAs (W : CPWords) (ax : BitVec 32) : Binary64 := cpLogM m W (cpArgAsM m (cpAbs m ax))
noncomputable def cpKerAc (W : CPWords) (ax : BitVec 32) : Binary64 := cpLogM m W (cpArgAcM m (cpAbs m ax))
noncomputable def cpKerAt (W : CPWords) (ax : BitVec 32) : Binary64 :=
  mul64M m (cpLogM m W (cpArgAtM m (cpAbs m ax))) (f64w wHalf64)

/-- The model of `asinhf`. -/
noncomputable def cpAsinhF (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (BitVec.ofNat 32 wCPLo).toNat then rndM m (mul64M m (extM m x) (f64w wTinyAs))
  else if ax.toNat < (0x7f800000#32).toNat then
    cpExcS m E ux ax (rndM m (
      let y := cpLogM m W (cpArgAsM m (cpAbs m ax))
      if ax.toNat < ux.toNat then -y else y))
  else ExecFloat.Binary.add x x m

/-- The model of `atanhf`. -/
noncomputable def cpAtanhF (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (BitVec.ofNat 32 wCPLo).toNat then rndM m (mul64M m (extM m x) (f64w wTinyAt))
  else if ax.toNat < (0x3f800000#32).toNat then
    cpExcS m E ux ax (rndM m (
      let y := mul64M m (cpLogM m W (cpArgAtM m (cpAbs m ax))) (f64w wHalf64)
      if ax.toNat < ux.toNat then -y else y))
  else if ax = 0x3f800000#32 then ExecFloat.Binary.div x (ExecFloat.Binary.ofNatBits 0) m
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `acoshf`. -/
noncomputable def cpAcoshF (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 0x3f800001#32).toNat < (0x3fffffff#32).toNat then
    cpExcS m E ux ux (rndM m (cpLogM m W (cpArgAcM m (cpAbs m ux))))
  else if ux = 0x3f800000#32 then ExecFloat.Binary.ofNatBits 0
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The MathriIR -/

/-- `cpPolyM`, with `r` in `v# 0` (Estrin's scheme). -/
def cpPolyIR {Γ : List Ty} (W : CPWords) : Exp (.f64 :: Γ) .f64 :=
  -- r2: [r2, r, …]
  .note (.rem "q = r^2*((c2 + r*c3 + r^2*(c4 + r*c5)) + r^4*(c6 + r*c7)), Estrin's scheme") <|
  .let_ "r2" (.mul64 (v# 0) (v# 0))
  -- r4: [r4, r2, r, …]
  (.let_ "r4" (.mul64 (v# 0) (v# 0))
  (.mul64 (v# 1) (.add64
    (.add64 (.add64 (.f64 W.wC2) (.mul64 (v# 2) (.f64 W.wC3)))
      (.mul64 (v# 1) (.add64 (.f64 W.wC4) (.mul64 (v# 2) (.f64 W.wC5)))))
    (.mul64 (v# 0) (.add64 (.f64 W.wC6) (.mul64 (v# 2) (.f64 W.wC7)))))))

/-- `cpLogM`, with `u` in `v# 0`. -/
def cpLogIR {Γ : List Ty} (W : CPWords) : Exp (.f64 :: Γ) .f64 :=
  -- vb: [vb, u, …]
  .note (.rem "\nL(u) ~ log(1 + u), table of 128 entries with t_j = 1 + j/128. vb = bits of v =") <|
  .note (.rem "1 + u: its exponent is k, its next 7 bits are j.") <|
  .let_ "vb" (.bits64 (.add64 (.f64 wOne64) (v# 0)))
  -- r: [r, vb, u, …]
  (.note (.rem "r = ((u - (T - 1))*2^-k)*IT[j], IT[j] ~ 1/t_j, where T = 2^k*t_j is v with its") <|
  .note (.rem "low 45 bits cleared") <|
  .let_ "r" (.mul64 (.mul64 (.sub64 (v# 1) (.sub64 (.ofBits64 (.and (v# 0) (.word wMaskT)))
      (.f64 wOne64))) (.ofBits64 (.shl (.isub (.word 2046#64) (.shr (v# 0) 52)) 52)))
    (.ofBits64 (.table "" W.IT (.and (.trunc (.shr (v# 0) 45)) (.word 127#32)))))
  -- kd: [kd, r, vb, u, …]
  (.note (.rem "y = (k*L2H + LH[j]) + ((k*L2L + LL[j]) + (r + q)), where log 2 = L2H + L2L and") <|
  .note (.rem "log t_j = LH[j] + LL[j]") <|
  .let_ "kd" (.sub64 (.cvt64 (.shr (v# 1) 52)) (.f64 w1023))
  (.add64 (.add64 (.mul64 (v# 0) (.f64 W.wL2H))
      (.ofBits64 (.table "" W.LH (.and (.trunc (.shr (v# 2) 45)) (.word 127#32)))))
    (.add64 (.add64 (.mul64 (v# 0) (.f64 W.wL2L))
        (.ofBits64 (.table "" W.LL (.and (.trunc (.shr (v# 2) 45)) (.word 127#32)))))
      (.add64 (v# 1) (.let_ "r" (v# 1) (cpPolyIR W)))))))

/-- The exceptions with the sign of `x`: with `ax` in `v# 0` and `ux` in `v# 1`, the key at the
slot of `ax`, and if it is `ax`, `rnd(±z)` for the `z` at that slot. -/
def cpExcSIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: .u32 :: Γ) .f32) :
    Exp (.u32 :: .u32 :: Γ) .f32 :=
  match E with
  | [] => k
  | _ :: _ =>
    .note (.rem "\nExceptions: a few |x| whose kernel value would not round correctly, found by") <|
    .note (.rem "a perfect hash of ax; for them the listed binary64 z replaces y.") <|
    .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.let_ "z" (.table "" (cpVals H E) (cpSlotIR H))
        (.rnd (.ite (.ult (v# 1) (v# 2)) (.neg64 (.ofBits64 (v# 0))) (.ofBits64 (v# 0)))))
      k

/-- `rnd(±y)` with `ax` in `v# 0` and `ux` in `v# 1`. -/
def cpSignIR {Γ : List Ty} (y : Exp (.u32 :: .u32 :: Γ) .f64) : Exp (.u32 :: .u32 :: Γ) .f32 :=
  .let_ "y" y (.rnd (.ite (.ult (v# 1) (v# 2)) (.neg64 (v# 0)) (v# 0)))

/-- `|x|` in binary64 from `ax` in `v# 0`. -/
def cpAbsIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 := .ext (.ofBits (v# 0))

/-- `cpArgAsM` on `a` in `v# 0`. -/
def cpArgAsIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .add64 (v# 0) (.div64 (.mul64 (v# 0) (v# 0))
    (.add64 (.f64 wOne64) (.sqrt64 (.add64 (.f64 wOne64) (.mul64 (v# 0) (v# 0))))))

/-- `cpArgAcM` on `x` in `v# 0`. -/
def cpArgAcIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .add64 (.sub64 (v# 0) (.f64 wOne64)) (.sqrt64
    (.mul64 (.sub64 (v# 0) (.f64 wOne64)) (.add64 (.sub64 (v# 0) (.f64 wOne64)) (.f64 wTwo64))))

/-- `cpArgAtM` on `a` in `v# 0`. -/
def cpArgAtIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .div64 (.add64 (v# 0) (v# 0)) (.sub64 (.f64 wOne64) (v# 0))

/-- The kernel `L(arg(|x|))` with `ax` in `v# 0`. -/
def cpKerIR {Γ : List Ty} (W : CPWords) (arg : Exp (.f64 :: .u32 :: Γ) .f64) :
    Exp (.u32 :: Γ) .f64 :=
  .let_ "a" cpAbsIR (.let_ "u" arg (cpLogIR W))

/-- The MathriIR of `asinhf`. -/
def cpAsinhIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  -- [ux, x]
  .note (.rem "asinhf, correctly rounded in every rounding mode, by one polynomial and a table.") <|
  .note (.rem "For a = |x| >= 2^-12: y = L(u) in binary64, u = a + a^2/(1 + sqrt(1 + a^2)),") <|
  .note (.rem "L(u) ~ log(1 + u), and the result is y with the sign of x, rounded once.") <|
  .let_ "ux" (.bits (v# 0))
  -- [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wCPLo)))
    (.note (.rem "\n|x| < 2^-12: rnd(x*(1 - 2^-26)), exact in binary64, rounds like arsinh x") <|
    .rnd (.mul64 (.ext (v# 2)) (.f64 wTinyAs)))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.note (.rem "\nfinite x: the kernel, then the exceptions, the sign and the one rounding") <|
      cpExcSIR H E (cpSignIR (cpKerIR W cpArgAsIR)))
      (.add (v# 2) (v# 2)))))

/-- The MathriIR of `atanhf`. Outside `[-1, 1]` and for a NaN, a quiet NaN that raises invalid for
a non-NaN `x` (`Exp.flag`); at `±1`, `x / 0` raises divide-by-zero. -/
def cpAtanhIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "atanhf, correctly rounded in every rounding mode, by one polynomial and a table.") <|
  .note (.rem "For 2^-12 <= |x| < 1: with a = |x|, y = L(2a/(1 - a))/2 in binary64, L(u) ~") <|
  .note (.rem "log(1 + u), and the result is y with the sign of x, rounded once.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wCPLo)))
    (.note (.rem "\n|x| < 2^-12: rnd(x*(1 + 2^-26)), exact in binary64, rounds like artanh x") <|
    .rnd (.mul64 (.ext (v# 2)) (.f64 wTinyAt)))
    (.ite (.ult (v# 0) (.word 0x3f800000#32))
      (.note (.rem "\n|x| < 1: the kernel, halved, then the exceptions, the sign and the one") <|
      .note (.rem "rounding") <|
      cpExcSIR H E (cpSignIR (.mul64 (cpKerIR W cpArgAtIR) (.f64 wHalf64))))
      (.note (.rem "\n|x| = 1: x/0 gives the infinity and raises divide-by-zero; |x| > 1 or") <|
      .note (.rem "NaN: quiet NaN, raising invalid unless x is a NaN") <|
      .ite (.eq (v# 0) (.word 0x3f800000#32)) (.div (v# 2) (.f32 0))
        (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

/-- The MathriIR of `acoshf`: the word of `x` serves as `ax` and `ux` (the domain is positive).
Below 1 and for a NaN, a quiet NaN that raises invalid for a non-NaN `x` (`Exp.flag`). -/
def cpAcoshIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  -- [ux, x]
  .note (.rem "acoshf, correctly rounded in every rounding mode, by one polynomial and a table.") <|
  .note (.rem "For 1 < x < inf: with t = x - 1, y = L(t + sqrt(t(t + 2))) in binary64, L(u) ~") <|
  .note (.rem "log(1 + u), rounded once. The domain is positive, so the word of x serves as ax") <|
  .note (.rem "and ux.") <|
  .let_ "ux" (.bits (v# 0))
  -- [ux, ux, x]
  (.let_ "ax" (v# 0)
  (.ite (.ult (.isub (v# 0) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
    (cpExcSIR H E (.rnd (cpKerIR W cpArgAcIR)))
    (.note (.rem "\nx = 1 gives +0; x = +inf gives +inf; x < 1 or NaN: quiet NaN, raising") <|
    .note (.rem "invalid unless x is a NaN") <|
    .ite (.eq (v# 0) (.word 0x3f800000#32)) (.f32 0)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
        (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

/-- The programs. -/
def cpAsinhFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, cpAsinhIR W E H⟩
def cpAtanhFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, cpAtanhIR W E H⟩
def cpAcoshFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, cpAcoshIR W E H⟩

/-! ## The programs run as their models -/

private theorem cpLook_some_mem' {E : List (Nat × Nat)} {a : BitVec 32} {z : Nat}
    (h : cpLook E a = some z) : ∃ p ∈ E, BitVec.ofNat 32 p.1 = a ∧ p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons p l ih =>
    by_cases hw : a = BitVec.ofNat 32 p.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨p, List.mem_cons_self .., hw.symm, h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q, hq, e⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem cpExcSIR_evalM (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E ≠ [] → cpHashOK H E = true) {Γ : List Ty} (k : Exp (.u32 :: .u32 :: Γ) .f32)
    (ax ux : BitVec 32) (ρ : Env Γ) :
    (cpExcSIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux ρ)) =
      cpExcS m E ux ax (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux ρ))) := by
  unfold cpExcS
  cases E with
  | nil => rfl
  | cons p l =>
    have hok := hok (List.cons_ne_nil _ _)
    have hfit : ∀ p0 ∈ p :: l, p0.2 < 2 ^ 64 := by
      simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      exact fun p0 hp => (hok.1.1.2 p0 hp).2
    have hb : H.bits ≤ 32 := by
      simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.1.2
    have hL := cpHash_look hok ax
    have hlt := H.slot_lt hb ax
    have hs : (ax * H.mul) >>> (32 - H.bits) = H.slot ax := rfl
    simp only [cpExcSIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ax).toNat 0 = ax
    · rw [ite_eq_left hk] at hL
      cases hz : cpLook (p :: l) ax with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, -, e⟩ := cpLook_some_mem' hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        simp only [hk, ↓reduceIte, hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
        rfl
    · rw [ite_eq_right hk] at hL
      cases hz : cpLook (p :: l) ax with
      | none => exact ite_eq_right hk
      | some z => rw [hz] at hL; simp at hL

theorem cpLogIR_evalM (m : Mode) (W : CPWords) {Γ : List Ty} (u : Binary64) (ρ : Env Γ) :
    (cpLogIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons u ρ) = cpLogM m W u := by
  simp only [cpLogIR, cpPolyIR, Exp.evalM, Env.get]
  rfl

theorem cpKerIR_evalM (m : Mode) (W : CPWords) {Γ : List Ty} {arg : Exp (.f64 :: .u32 :: Γ) .f64}
    {g : Binary64 → Binary64}
    (harg : ∀ (a : Binary64) (ax : BitVec 32) (ρ : Env Γ),
      arg.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ax ρ)) = g a)
    (ax : BitVec 32) (ρ : Env Γ) :
    (cpKerIR W arg).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) =
      cpLogM m W (g (cpAbs m ax)) := by
  simp only [cpKerIR, Exp.evalM, harg, cpLogIR_evalM]
  rfl

theorem cpArgAsIR_evalM (m : Mode) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (cpArgAsIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      cpArgAsM m a := rfl

theorem cpArgAcIR_evalM (m : Mode) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (cpArgAcIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      cpArgAcM m a := rfl

theorem cpArgAtIR_evalM (m : Mode) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (cpArgAtIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      cpArgAtM m a := rfl

/-- **`asinhf` in the mode `m` is its model.** -/
theorem cpAsinhFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (cpAsinhFn W E H name).runM m x = cpAsinhF m W E x := by
  unfold cpAsinhFn Fn1.runM cpAsinhIR cpAsinhF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok, cpSignIR,
    cpKerIR_evalM m W (arg := cpArgAsIR) (g := cpArgAsM m) (fun a _ _ => cpArgAsIR_evalM m a _)]
  rfl

/-- **`atanhf` in the mode `m` is its model.** -/
theorem cpAtanhFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (cpAtanhFn W E H name).runM m x = cpAtanhF m W E x := by
  unfold cpAtanhFn Fn1.runM cpAtanhIR cpAtanhF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok, cpSignIR,
    cpKerIR_evalM m W (arg := cpArgAtIR) (g := cpArgAtM m) (fun a _ _ => cpArgAtIR_evalM m a _)]
  rfl

/-- **`acoshf` in the mode `m` is its model.** -/
theorem cpAcoshFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (cpAcoshFn W E H name).runM m x = cpAcoshF m W E x := by
  unfold cpAcoshFn Fn1.runM cpAcoshIR cpAcoshF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok,
    cpKerIR_evalM m W (arg := cpArgAcIR) (g := cpArgAcM m) (fun a _ _ => cpArgAcIR_evalM m a _)]
  rfl

end Mathri.Asinh
