/-
The CellPoly `asinhf`, `acoshf` and `atanhf` with FMA in the logarithm (docs/asinhf.md, "CellPoly"):
the programs of `Mathri.Asinh.F32.CR.CellPoly.Fn` with the polynomial and the two sums of the table
parts evaluated with FMA, every operation rounding in the mode `m`:

    r2 = r·r,  r4 = r2·r2
    P  = fma(r4, fma(r, c7, c6), fma(r2, fma(r, c5, c4), fma(r, c3, c2)))
    s  = fma(r2, P, r)                                ≈ log(1 + r)
    y  = fma(k, L2H, LH[j]) + (fma(k, L2L, LL[j]) + s)

with `v`, `k`, `j`, `r` as in `cpLogM` (`cpRedM`). The arguments, the exceptions, the paths below
`2^-12` and the special inputs are those of `cpAsinhF`, `cpAcoshF` and `cpAtanhF`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Fn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-! ## The Lean model -/

section
variable (m : Mode)

/-- `s = fma(r2, P, r) ≈ log(1 + r)`, `P` by Estrin's scheme with FMA. -/
noncomputable def cpSFM (W : CPWords) (r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  let r4 := mul64M m r2 r2
  fma64M m r2 (fma64M m r4 (fma64M m r (f64w W.wC7) (f64w W.wC6))
    (fma64M m r2 (fma64M m r (f64w W.wC5) (f64w W.wC4)) (fma64M m r (f64w W.wC3) (f64w W.wC2)))) r

/-- `L(u) ≈ log(1 + u)` with FMA. -/
noncomputable def cpLogFM (W : CPWords) (u : Binary64) : Binary64 :=
  let vb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (f64w wOne64) u))
  let r := cpRedM m W u vb
  let kd := sub64M m (cvt64M m (vb >>> 52)) (f64w w1023)
  add64M m (fma64M m kd (f64w W.wL2H) (cpTab W.LH vb))
    (add64M m (fma64M m kd (f64w W.wL2L) (cpTab W.LL vb)) (cpSFM m W r))

/-- The kernels with FMA at `|x|` (word `ax`). -/
noncomputable def cpKerAsF (W : CPWords) (ax : BitVec 32) : Binary64 :=
  cpLogFM m W (cpArgAsM m (cpAbs m ax))
noncomputable def cpKerAcF (W : CPWords) (ax : BitVec 32) : Binary64 :=
  cpLogFM m W (cpArgAcM m (cpAbs m ax))
noncomputable def cpKerAtF (W : CPWords) (ax : BitVec 32) : Binary64 :=
  mul64M m (cpLogFM m W (cpArgAtM m (cpAbs m ax))) (f64w wHalf64)

/-- The model of `asinhf` with FMA. -/
noncomputable def cpAsinhFF (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (BitVec.ofNat 32 wCPLo).toNat then rndM m (mul64M m (extM m x) (f64w wTinyAs))
  else if ax.toNat < (0x7f800000#32).toNat then
    cpExcS m E ux ax (rndM m (
      let y := cpLogFM m W (cpArgAsM m (cpAbs m ax))
      if ax.toNat < ux.toNat then -y else y))
  else ExecFloat.Binary.add x x m

/-- The model of `atanhf` with FMA. -/
noncomputable def cpAtanhFF (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (BitVec.ofNat 32 wCPLo).toNat then rndM m (mul64M m (extM m x) (f64w wTinyAt))
  else if ax.toNat < (0x3f800000#32).toNat then
    cpExcS m E ux ax (rndM m (
      let y := mul64M m (cpLogFM m W (cpArgAtM m (cpAbs m ax))) (f64w wHalf64)
      if ax.toNat < ux.toNat then -y else y))
  else if ax = 0x3f800000#32 then ExecFloat.Binary.div x (ExecFloat.Binary.ofNatBits 0) m
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `acoshf` with FMA. -/
noncomputable def cpAcoshFF (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 0x3f800001#32).toNat < (0x3fffffff#32).toNat then
    cpExcS m E ux ux (rndM m (cpLogFM m W (cpArgAcM m (cpAbs m ux))))
  else if ux = 0x3f800000#32 then ExecFloat.Binary.ofNatBits 0
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The MathriIR -/

/-- `cpSFM`, with `r` in `v# 0`. -/
def cpSFIR {Γ : List Ty} (W : CPWords) : Exp (.f64 :: Γ) .f64 :=
  -- r2: [r2, r, …]
  .note (.rem "s = r + r^2*P(r) ~ log(1 + r), P of degree 5 by Estrin's scheme with FMA") <|
  .let_ "r2" (.mul64 (v# 0) (v# 0))
  -- r4: [r4, r2, r, …]
  (.let_ "r4" (.mul64 (v# 0) (v# 0))
  (.fma64 (v# 1)
    (.fma64 (v# 0) (.fma64 (v# 2) (.f64 W.wC7) (.f64 W.wC6))
      (.fma64 (v# 1) (.fma64 (v# 2) (.f64 W.wC5) (.f64 W.wC4)) (.fma64 (v# 2) (.f64 W.wC3) (.f64 W.wC2))))
    (v# 2)))

/-- `cpLogFM`, with `u` in `v# 0`. -/
def cpLogFIR {Γ : List Ty} (W : CPWords) : Exp (.f64 :: Γ) .f64 :=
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
  (.note (.rem "log(1 + u) = k*log 2 + log t_j + log(1 + r) with log 2 = L2H + L2L and log t_j") <|
  .note (.rem "= LH[j] + LL[j]; the high parts are added last") <|
  .let_ "kd" (.sub64 (.cvt64 (.shr (v# 1) 52)) (.f64 w1023))
  (.add64 (.fma64 (v# 0) (.f64 W.wL2H)
      (.ofBits64 (.table "" W.LH (.and (.trunc (.shr (v# 2) 45)) (.word 127#32)))))
    (.add64 (.fma64 (v# 0) (.f64 W.wL2L)
        (.ofBits64 (.table "" W.LL (.and (.trunc (.shr (v# 2) 45)) (.word 127#32)))))
      (.let_ "r" (v# 1) (cpSFIR W))))))

/-- The kernel `L(arg(|x|))` with FMA, with `ax` in `v# 0`. -/
def cpKerFIR {Γ : List Ty} (W : CPWords) (arg : Exp (.f64 :: .u32 :: Γ) .f64) :
    Exp (.u32 :: Γ) .f64 :=
  .let_ "a" cpAbsIR (.let_ "u" arg (cpLogFIR W))

/-- The MathriIR of `asinhf` with FMA. -/
def cpAsinhFIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "asinhf, correctly rounded in every rounding mode, with FMA in the logarithm. For") <|
  .note (.rem "a = |x| >= 2^-12: y = L(u) in binary64, u = a + a^2/(1 + sqrt(1 + a^2)), L(u) ~") <|
  .note (.rem "log(1 + u), and the result is y with the sign of x, rounded once.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wCPLo)))
    (.note (.rem "\n|x| < 2^-12: rnd(x*(1 - 2^-26)), exact in binary64, rounds like arsinh x") <|
    .rnd (.mul64 (.ext (v# 2)) (.f64 wTinyAs)))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.note (.rem "\nfinite x: the kernel, then the exceptions, the sign and the one rounding") <|
      cpExcSIR H E (cpSignIR (cpKerFIR W cpArgAsIR)))
      (.add (v# 2) (v# 2)))))

/-- The MathriIR of `atanhf` with FMA. -/
def cpAtanhFIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "atanhf, correctly rounded in every rounding mode, with FMA in the logarithm. For") <|
  .note (.rem "2^-12 <= |x| < 1: with a = |x|, y = L(2a/(1 - a))/2 in binary64, L(u) ~ log(1 +") <|
  .note (.rem "u), and the result is y with the sign of x, rounded once.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wCPLo)))
    (.note (.rem "\n|x| < 2^-12: rnd(x*(1 + 2^-26)), exact in binary64, rounds like artanh x") <|
    .rnd (.mul64 (.ext (v# 2)) (.f64 wTinyAt)))
    (.ite (.ult (v# 0) (.word 0x3f800000#32))
      (.note (.rem "\n|x| < 1: the kernel, halved, then the exceptions, the sign and the one") <|
      .note (.rem "rounding") <|
      cpExcSIR H E (cpSignIR (.mul64 (cpKerFIR W cpArgAtIR) (.f64 wHalf64))))
      (.note (.rem "\n|x| = 1: x/0 gives the infinity and raises divide-by-zero; |x| > 1 or") <|
      .note (.rem "NaN: quiet NaN, raising invalid unless x is a NaN") <|
      .ite (.eq (v# 0) (.word 0x3f800000#32)) (.div (v# 2) (.f32 0))
        (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

/-- The MathriIR of `acoshf` with FMA. -/
def cpAcoshFIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "acoshf, correctly rounded in every rounding mode, with FMA in the logarithm. For") <|
  .note (.rem "1 < x < inf: with t = x - 1, y = L(t + sqrt(t(t + 2))) in binary64, L(u) ~ log(1") <|
  .note (.rem "+ u), rounded once. The domain is positive, so the word of x serves as ax and") <|
  .note (.rem "ux.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (v# 0)
  (.ite (.ult (.isub (v# 0) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
    (cpExcSIR H E (.rnd (cpKerFIR W cpArgAcIR)))
    (.note (.rem "\nx = 1 gives +0; x = +inf gives +inf; x < 1 or NaN: quiet NaN, raising") <|
    .note (.rem "invalid unless x is a NaN") <|
    .ite (.eq (v# 0) (.word 0x3f800000#32)) (.f32 0)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
        (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

/-- The programs with FMA. -/
def cpAsinhFFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, cpAsinhFIR W E H⟩
def cpAtanhFFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, cpAtanhFIR W E H⟩
def cpAcoshFFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, cpAcoshFIR W E H⟩

/-! ## The programs run as their models -/

theorem cpLogFIR_evalM (m : Mode) (W : CPWords) {Γ : List Ty} (u : Binary64) (ρ : Env Γ) :
    (cpLogFIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons u ρ) = cpLogFM m W u := by
  simp only [cpLogFIR, cpSFIR, Exp.evalM, Env.get]
  rfl

theorem cpKerFIR_evalM (m : Mode) (W : CPWords) {Γ : List Ty} {arg : Exp (.f64 :: .u32 :: Γ) .f64}
    {g : Binary64 → Binary64}
    (harg : ∀ (a : Binary64) (ax : BitVec 32) (ρ : Env Γ),
      arg.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ax ρ)) = g a)
    (ax : BitVec 32) (ρ : Env Γ) :
    (cpKerFIR W arg).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) =
      cpLogFM m W (g (cpAbs m ax)) := by
  simp only [cpKerFIR, Exp.evalM, harg, cpLogFIR_evalM]
  rfl

/-- **`asinhf` with FMA in the mode `m` is its model.** -/
theorem cpAsinhFFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (cpAsinhFFn W E H name).runM m x = cpAsinhFF m W E x := by
  unfold cpAsinhFFn Fn1.runM cpAsinhFIR cpAsinhFF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok, cpSignIR,
    cpKerFIR_evalM m W (arg := cpArgAsIR) (g := cpArgAsM m) (fun a _ _ => cpArgAsIR_evalM m a _)]
  rfl

/-- **`atanhf` with FMA in the mode `m` is its model.** -/
theorem cpAtanhFFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (cpAtanhFFn W E H name).runM m x = cpAtanhFF m W E x := by
  unfold cpAtanhFFn Fn1.runM cpAtanhFIR cpAtanhFF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok, cpSignIR,
    cpKerFIR_evalM m W (arg := cpArgAtIR) (g := cpArgAtM m) (fun a _ _ => cpArgAtIR_evalM m a _)]
  rfl

/-- **`acoshf` with FMA in the mode `m` is its model.** -/
theorem cpAcoshFFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (cpAcoshFFn W E H name).runM m x = cpAcoshFF m W E x := by
  unfold cpAcoshFFn Fn1.runM cpAcoshFIR cpAcoshFF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok,
    cpKerFIR_evalM m W (arg := cpArgAcIR) (g := cpArgAcM m) (fun a _ _ => cpArgAcIR_evalM m a _)]
  rfl

end Mathri.Asinh
