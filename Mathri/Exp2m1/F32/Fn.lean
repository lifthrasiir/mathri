/-
The binary32 `2^x - 1` (`mathri_exp2m1f_cr`, `mathri_exp2m1f_p0`) as MathriIR programs and their
Lean models in a rounding mode `m`. One binary64 kernel, no FMA, every operation in the caller's
mode; `d = x` in binary64:

    |x| < 2^-7:   y = d·C1H + d·(C1L + d·P2(d))        C1H + C1L ≈ log 2, d·C1H exact
    otherwise:    s = d + 1.5·2^46,  r = d - (s - 1.5·2^46)   (s - SH = k/64, r exact)
                  th = TH[k mod 64]·2^⌊k/64⌋,  tl = TL[k mod 64]·2^⌊k/64⌋   (exact)
                  q = r·(C1 + r·P2(r))                  ≈ 2^r - 1
                  y = (th - 1) + (th·q + tl)            ≈ 2^(k/64)·2^r - 1

with `P2(z) = C2 + z·(C3 + … + z·C7)` (Horner), `Cᵢ` the binary64 values nearest to
`(log 2)^i/i!`, and `TH + TL` the double-double table of `2^(j/64)` of the binary64 `exp2`
(`Mathri.Exp2.F64.Data`). Around the kernel (`ux` the word of `x`, `ax = ux & 0x7fffffff`):

    -25 ≤ x < 128:   the kernel, rounded
    x < -25:     rnd(-1 + 2^-40)       (`2^x - 1` and it lie in one cell: `(-1, -1 + 2^-25)`)
    x = 128:     rnd(2^128 - 2^102)    (cr: in the cell of 2^128 - 1, for the flags)
    x > 128:     rnd(2^200)            (overflow in the mode)
    ±∞, NaN:     +∞, -1, NaN

`mathri_exp2m1f_cr` rounds in the caller's mode, behind the exceptions (`Mathri.CellPoly.cpExc`);
`mathri_exp2m1f_p0` rounds on the words (`Mathri.F32.rndWF`, as round-to-nearest in every mode),
returns `-1` below `-25` and `+∞` from `128` up, and has no exceptions.
-/
module

public import Mathri.Exp2.F32.Fn
public import Mathri.Exp2m1.Poly
public import Mathri.Exp2.F64.Fn
public import Mathri.Exp2.F64.Data
public import Mathri.F64.Mode
public import Mathri.F32.RndW
public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.Exp2 (wSH wBias e2ScaleF tabF tabIR)

/-! ## The words -/

/-- `-1 + 2^-40`, returned below `-25`. -/
def wNeg : Nat := 0xbfefffffffffe000
/-- `2^200`, whose rounding overflows in every mode. -/
def wBig : Nat := 0x4c70000000000000
/-- `2^128 - 2^102`, the midpoint of the cell `(2^128 - 2^103, 2^128)` that holds `2^128 - 1`:
`mathri_exp2m1f_cr` returns its rounding at `x = 128`, which overflows only where `2^128 - 1` does
(round-to-nearest and upward), not `rnd(2^200)`, whose rounding raises overflow in every mode. -/
def wTop : Nat := 0x47effffff8000000
/-- The binary32 word of `2^-7`: `ax` below it is `|x| < 2^-7`. -/
def wTiny32 : Nat := 0x3c000000
/-- The binary32 `-25`. -/
def wM25 : Nat := 0xc1c80000
/-- The binary32 `128`. -/
def wHi : Nat := 0x43000000

/-- The double-double table `2^(j/64)`: `Mathri.Exp2.F64.Data.W`'s `T0h`, `T0l`. -/
abbrev TH : List (BitVec 64) := Mathri.Exp2.F64.Data.W.T0h
abbrev TL : List (BitVec 64) := Mathri.Exp2.F64.Data.W.T0l

/-! ## The model in the mode `m` -/

section
variable (m : Mode)

/-- The kernel below `2^-7`. -/
noncomputable def tinyM (d : Binary64) : Binary64 :=
  add64M m (mul64M m d (f64w wC1H))
    (mul64M m d (add64M m (f64w wC1L) (mul64M m d (p2M m d))))

/-- `q = r·(C1 + r·P2(r)) ≈ 2^r - 1`. -/
noncomputable def qM (r : Binary64) : Binary64 :=
  mul64M m r (add64M m (f64w wC1) (mul64M m r (p2M m r)))

/-- The main kernel's last steps, from the word `sb` of `s` and `r`. -/
noncomputable def coreM (sb : BitVec 64) (r : Binary64) : Binary64 :=
  let th := mul64M m (tabF TH sb) (e2ScaleF sb)
  let tl := mul64M m (tabF TL sb) (e2ScaleF sb)
  add64M m (sub64M m th (f64w wOne64)) (add64M m (mul64M m th (qM m r)) tl)

/-- The main kernel. -/
noncomputable def mainM (d : Binary64) : Binary64 :=
  let s := add64M m d (f64w wSH)
  let r := sub64M m d (sub64M m s (f64w wSH))
  coreM m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

/-- The binary64 kernel. -/
noncomputable def kerM (x : Binary32) : Binary64 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (BitVec.ofNat 32 wTiny32).toNat then tinyM m (extM m x)
  else mainM m (extM m x)

end

/-- The shell: the finite inputs from `-25` to below `128` get `fin x`, below `-25` `neg`, from
`128` up `big`; `+∞`, `-∞` and NaN `+∞`, `-1`, NaN. -/
noncomputable def shellF (neg big : Binary32) (fin : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits wHi : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits wM25 : Binary32) then neg else fin x
    else big
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The result of `mathri_exp2m1f_cr` from `128` up: `rnd(2^128 - 2^102)` at `128`, `rnd(2^200)`
above. -/
noncomputable def bigF (m : Mode) (x : Binary32) : Binary32 :=
  if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 32 wHi then rndM m (f64w wTop)
  else rndM m (f64w wBig)

/-- The model of `mathri_exp2m1f_cr` in the mode `m`, with the exceptions `E`. -/
noncomputable def crF (m : Mode) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  shellF (rndM m (f64w wNeg)) (bigF m x)
    (fun x => cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (kerM m x))) x

/-- The model of `mathri_exp2m1f_p0` in the mode `m`. -/
noncomputable def p0F (m : Mode) : Binary32 → Binary32 :=
  shellF (ExecFloat.Binary.ofNatBits 0xbf800000) (ExecFloat.Binary.ofNatBits 0x7f800000)
    (fun x => F32.rndWF (kerM m x))

/-! ## The programs -/

/-- The kernel below `2^-7`, `d` in `v# 0`. -/
def tinyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "|x| < 2^-7: y = d*C1H + d*(C1L + d*P2(d)), C1H + C1L ~ log 2, d*C1H exact") <|
  .add64 (.mul64 (v# 0) (.f64 wC1H))
    (.mul64 (v# 0) (.add64 (.f64 wC1L) (.mul64 (v# 0) p2IR)))

/-- The main kernel, `d` in `v# 0`. -/
def mainIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, d]
  .note (.rem "s - SH = k/64 (SH = 1.5*2^46), r = d - k/64 exact") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH))
  -- r: [r, s, d]
  (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
  -- sb: [sb, r, s, d]
  (.let_ "sb" (.bits64 (v# 1))
  -- sc: [sc, sb, r, ...]
  (.note (.rem "\nsc = 2^floor(k/64), built from the bits of s") <|
    .let_ "sc" (.ofBits64 (.iadd (.shl (.shr (v# 0) 6) 52) (.word wBias)))
  -- th, tl: [tl, th, sc, sb, r, ...]
  (.note (.rem "th + tl = 2^floor(k/64) * 2^((k mod 64)/64), double-double table, exact") <|
    .let_ "th" (.mul64 (tabIR TH (v# 1)) (v# 0))
  (.let_ "tl" (.mul64 (tabIR TL (v# 2)) (v# 1))
  -- q: [q, tl, th, sc, sb, r, ...]
  (.note (.rem "\nq = r*(C1 + r*P2(r)) ~ 2^r - 1") <|
    .let_ "q" (.mul64 (v# 4) (.add64 (.f64 wC1) (.mul64 (v# 4) (.let_ "r" (v# 4) p2IR))))
    (.note (.rem "y = (th - 1) + (th*q + tl) ~ 2^x - 1") <|
      .add64 (.sub64 (v# 2) (.f64 wOne64)) (.add64 (.mul64 (v# 2) (v# 0)) (v# 1)))))))))

/-- The kernel, in the context `[ux, x]`. -/
def kerIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "Binary64 kernel y ~ 2^x - 1: the tiny path for |x| < 2^-7, else the table") <|
  .note (.rem "path") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wTiny32)))
    (.let_ "d" (.ext (v# 1)) tinyIR) (.let_ "d" (.ext (v# 1)) mainIR)

/-- The shell around `fin`, `neg` and `big`, in the context `[x]`. -/
def shellIR (neg big fin : Exp [.u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "x finite: separate results for x >= 128 (overflow) and x < -25 (near -1)") <|
    .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 1) (.f32 wHi))
      (.ite (.lt (v# 1) (.f32 wM25)) neg fin)
      big)
    (.note (.rem "+inf -> +inf, -inf -> -1, NaN -> NaN") <|
      .ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xbf800000#32))
        (.ofBits (.word 0x7fc00000#32)))))

/-- `mathri_exp2m1f_cr`, with the exceptions `E` behind the perfect hash `H`. -/
def crIR (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Correctly rounded 2^x - 1 in the current rounding mode. At x = 128 round the") <|
  .note (.rem "midpoint of the cell of 2^128 - 1, so overflow is raised only if 2^128 - 1") <|
  .note (.rem "overflows") <|
  shellIR (.rnd (.opq64 (.f64 wNeg)))
    (.ite (.eq (v# 0) (.word (BitVec.ofNat 32 wHi))) (.rnd (.opq64 (.f64 wTop)))
      (.rnd (.opq64 (.f64 wBig))))
    (cpExcIR H E (.rnd kerIR))

/-- `mathri_exp2m1f_p0`. -/
def p0IR : Exp [.f32] .f32 :=
  .note (.rem "2^x - 1: round the binary64 kernel to nearest on the words, in every") <|
  .note (.rem "rounding mode") <|
  shellIR (.ofBits (.word 0xbf800000#32))
    (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32)))
    (F32.rndWIR kerIR)

/-- `crIR` with `+∞` from `128` up in every mode. -/
def dirIR (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "2^x - 1, faithful in every rounding mode: the correctly rounded program, but") <|
  .note (.rem "+inf in every mode from x = 128 up") <|
  shellIR (.rnd (.opq64 (.f64 wNeg)))
    (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32)))
    (cpExcIR H E (.rnd kerIR))

def dirFn (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 := ⟨name, dirIR E H⟩

def crFn (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 := ⟨name, crIR E H⟩

def p0Fn (name : String) : Fn1 := ⟨name, p0IR⟩

/-! ## The programs are the models -/

private theorem kerIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wTiny32).toNat then tinyM m (extM m x)
      else mainM m (extM m x) := by
  simp only [kerIR, tinyIR, mainIR, Exp.evalM, Env.get, p2IR_evalM, decide_eq_true_eq]
  rfl

private theorem shellIR_evalM (m : Mode) {neg big fin : Exp [.u32, .f32] .f32} {negV : Binary32}
    {bigV finF : Binary32 → Binary32}
    (hn : ∀ x : Binary32, neg.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = negV)
    (hb : ∀ x : Binary32, big.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = bigV x)
    (hf : ∀ x : Binary32, fin.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = finF x)
    (x : Binary32) :
    (shellIR neg big fin).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      shellF negV (bigV x) finF x := by
  simp only [shellIR, Exp.evalM, Env.get, decide_eq_true_eq, hn, hb, hf]
  rfl

/-- **`mathri_exp2m1f_cr` in the mode `m` is the model.** -/
theorem crFn_runM (m : Mode) {E : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H E = true)
    (name : String) (x : Binary32) : (crFn E H name).runM m x = crF m E x := by
  unfold crFn Fn1.runM crIR crF
  refine shellIR_evalM m (bigV := bigF m) (fun _ => rfl) (fun x => ?_) (fun x => ?_) x
  · simp only [Exp.evalM, Env.get, decide_eq_true_eq, bigF]
    rfl
  rw [cpExcIR_evalM m hok]
  simp only [Exp.evalM, kerIR_evalM]
  rfl

/-- `dirFn` in the mode `m`. -/
theorem dirFn_runM (m : Mode) {E : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H E = true)
    (name : String) (x : Binary32) : (dirFn E H name).runM m x =
      shellF (rndM m (f64w wNeg)) (ExecFloat.Binary.ofNatBits 0x7f800000)
        (fun x => cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (kerM m x))) x := by
  unfold dirFn Fn1.runM dirIR
  refine shellIR_evalM m (bigV := fun _ => _) (fun _ => rfl) (fun _ => rfl) (fun x => ?_) x
  rw [cpExcIR_evalM m hok]
  simp only [Exp.evalM, kerIR_evalM]
  rfl

/-- **`mathri_exp2m1f_p0` in the mode `m` is the model.** -/
theorem p0Fn_runM (m : Mode) (name : String) (x : Binary32) : (p0Fn name).runM m x = p0F m x := by
  unfold p0Fn Fn1.runM p0IR p0F
  refine shellIR_evalM m (bigV := fun _ => _) (fun _ => rfl) (fun _ => rfl) (fun x => ?_) x
  rw [F32.rndWIR_evalM, kerIR_evalM]
  rfl

end Mathri.Exp2m1
