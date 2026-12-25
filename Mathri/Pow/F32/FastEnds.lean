/-
The programs around the kernel of `Mathri.Pow.F32.FastCore`: `fkKIR` computes `t` and tests its range; inside,
an end works on `E`, outside, another part on `t`.

* `endPN`, `farPN` (the `pN`): `E` rounded, for `t` from `-153` up to `129`, where the conversion to binary32 takes
  care of the subnormal results and of the overflow; `0` or `+∞` elsewhere. No input is left.
* `endCR`, `farCR`: `E` rounded, behind the rounding test, for normal results. Elsewhere the subnormal ones, by the
  test on `E + 2^-126` (`Mathri.Pow.F32.FastSub`): the conversion raises their underflow at no cost, where an operation
  for it would take several times the program; `0` below `-151.5` and `+∞` above `128.5`.
* `endIN`, `farIN`: the binary32 neighbours of `E`, behind their test, with the same cases. For `|t| < 2^-30` they
  are those of `1` on the side of `t`.

Each gives a flag as well, `0` where its result is proved (`Mathri.Pow.F32.FastEndsSpec`).
-/
module

public import Mathri.Pow.F32.FastCore
public import Mathri.Pow.F32.FastSub

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Lite (Poly)
open Mathri.Pow.F64 (ma maIR maIR_eval)
open Mathri.Exp2 (p0TabOK)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The context of the ends: `[E, T, r, n, v, t, …]`. -/
abbrev KE (Γ : List Ty) : List Ty := .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: .f64 :: Γ

/-- `E` on `[n, v, t, …]`. -/
def expIR (nf : Bool) (S : Poly) (E : List (BitVec 64)) {τ : Ty} {Γ : List Ty} (f : Exp (KE Γ) τ) :
    Exp (.u64 :: .f64 :: .f64 :: Γ) τ :=
  -- r: [n, v, t, …]; T: [r, n, v, t, …]; E: [T, r, n, v, t, …]
  .note (.rem "E = 2^t = T*(1 + r*P(r)): T from the table, r the rest of t") <|
  .let_ "r" (.sub64 (v# 2) (.sub64 (v# 1) (.f64 wS)))
  (.let_ "T" (.ofBits64 (.iadd (.shl (v# 1) 45) (.table "" E (.trunc (.and (v# 1) (.word 127#64))))))
  (.let_ "E" (maIR nf (v# 0) (.mul64 (v# 1) (S.PIR (v# 1))) (v# 0)) f))

/-- The kernel on `[kt, w, y, …]`: `f` where the test of the range passes, `d` elsewhere. -/
def fkKIR (nf : Bool) (S : Poly) (E : List (BitVec 64)) (lo sz : BitVec 64) {τ : Ty} (f : ∀ {Γ : List Ty}, Exp (KE Γ) τ)
    (d : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: .f64 :: Γ) τ) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) τ :=
  -- w2: [kt, w, y]; t: [w2, kt, w, y]; v: [t, w2, kt, w, y]; n: [v, t, …]
  .note (.rem "t = y*(kt + log2(1 + w)) = y*log2 x; v holds t rounded to a multiple of 2^-7") <|
  .let_ "w2" (.mul64 (v# 1) (v# 1))
  (.let_ "t" (.mul64 (v# 3) (maIR nf (v# 0) (S.QIR (v# 2) (v# 0)) (maIR nf (v# 2) (.f64 Mathri.Pow.F64.Fs.wC1h) (v# 1))))
  (.let_ "v" (.add64 (v# 0) (.f64 wS))
  (.let_ "n" (.bits64 (v# 0))
  (.ite (.ult (.isub (v# 0) (.word lo)) (.word sz)) (expIR nf S E f) d))))

theorem expIR_eval (nf : Bool) (S : Poly) (E : List (BitVec 64)) {τ : Ty} {pool : Nat → Binary32} {Γ : List Ty}
    {f : Exp (KE Γ) τ} {F : Binary64 → Binary64 → τ.denote}
    (hf : ∀ e T r n v t (ρ : Env Γ), f.evalP pool (.cons e (.cons T (.cons r (.cons n (.cons v (.cons t ρ)))))) = F e t)
    (t : Binary64) (ρ : Env Γ) :
    (expIR nf S E f).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)))
      (.cons (t + d64 wS) (.cons t ρ))) = F (fkEP S.P E t nf) t := by
  simp only [expIR, Exp.evalP, Env.get, S.evP, hf, maIR_eval]
  rfl

theorem fkKIR_eval (nf : Bool) (S : Poly) (E : List (BitVec 64)) (lo sz : BitVec 64) {τ : Ty}
    {f : ∀ {Γ : List Ty}, Exp (KE Γ) τ} {d : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: .f64 :: Γ) τ}
    {pool : Nat → Binary32} {F : Binary64 → Binary64 → τ.denote} {D : Binary64 → τ.denote}
    (hf : ∀ {Γ : List Ty} e T r n v t (ρ : Env Γ),
      f.evalP pool (.cons e (.cons T (.cons r (.cons n (.cons v (.cons t ρ)))))) = F e t)
    (hd : ∀ {Γ : List Ty} t (ρ : Env Γ), d.evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (t + d64 wS))) (.cons (t + d64 wS) (.cons t ρ))) = D t) {Γ : List Ty} (y w kt : Binary64) (ρ : Env Γ) :
    (fkKIR nf S E lo sz (@f) (@d)).evalP pool (.cons kt (.cons w (.cons y ρ))) =
      if rng lo sz (y * kL nf S w kt) = true then F (fkEP S.P E (y * kL nf S w kt) nf) (y * kL nf S w kt)
        else D (y * kL nf S w kt) := by
  have e := fun {Γ : List Ty} (t : Binary64) (ρ : Env Γ) => expIR_eval nf S E (pool := pool) (f := f) hf t ρ
  unfold fkKIR
  simp only [Exp.evalP, Env.get, S.evQ, maIR_eval]
  rw [show ∀ (t : Binary64) {Γ : List Ty} (ρ : Env Γ), _ from fun t _ ρ => e t ρ, hd]
  rfl

/-! ## The ends -/

/-- The flag of the rounding test on `E`. -/
def gateCR {Γ : List Ty} (e : Exp Γ .f64) : Exp Γ .u64 :=
  .ite (.ult (.word 65536#64) (.and (.iadd (.bits64 e) (.word 0x10008000#64)) (.word 0x1fffffff#64)))
    (.word 0#64) (.word 1#64)

/-- `E` rounded, and the flag of the rounding test. -/
def endCR {Γ : List Ty} : Exp (KE Γ) (.tup [.f32, .u64]) :=
  .tcons (.rnd (v# 0)) (.tcons (gateCR (v# 0)) .tnil)

/-- `E` rounded. -/
def endPN {Γ : List Ty} : Exp (KE Γ) (.tup [.f32, .u64]) :=
  .tcons (.rnd (v# 0)) (.tcons (.word 0#64) .tnil)

/-- The neighbours of the word `v# 0`, and the flag of their test. -/
def nbrIR {Γ : List Ty} : Exp (.u64 :: Γ) (.tup [.f32, .f32, .u64]) :=
  .note (.rem "The neighbours of E in binary32, accepted when E is not too close to either") <|
  .let_ "m" (.and (v# 0) (.word 0xffffffffe0000000#64))
  (.tcons (.rnd (.ofBits64 (v# 0))) (.tcons (.rnd (.ofBits64 (.iadd (v# 0) (.word 0x20000000#64))))
    (.tcons (.ite (.ult (.word 65536#64) (.and (.iadd (v# 1) (.word 0x8000#64)) (.word 0x1fffffff#64)))
      (.word 0#64) (.word 1#64)) .tnil)))

/-- The word of `E`, or for `|t| < 2^-30` one between `1` and its neighbour on the side of `t`. -/
def wNear (e t : Binary64) : BitVec 64 :=
  if decide ((ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&&
      0x7fffffffffffffff#64).toNat : Binary64) < d64 0x3e10000000000000)
    then if decide (t < d64 0) then 0x3feffffff0000000#64 else 0x3ff0000010000000#64
    else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e)

def endIN {Γ : List Ty} : Exp (KE Γ) (.tup [.f32, .f32, .u64]) :=
  .note (.rem "A tiny t: the result lies between 1 and its neighbour on the side of t") <|
  .let_ "e" (.ite (.lt64 (.ofBits64 (.and (.bits64 (v# 5)) (.word 0x7fffffffffffffff#64))) (.f64 0x3e10000000000000))
    (.ite (.lt64 (v# 5) (.f64 0)) (.word 0x3feffffff0000000#64) (.word 0x3ff0000010000000#64)) (.bits64 (v# 0)))
  nbrIR

/-! ## Off the range -/

/-- `-151.5` and `128.5`, and the words of `151.5` and `128.5`. -/
def wU : Nat := 0xc062f00000000000
def wO : Nat := 0x4060100000000000
def bU : BitVec 64 := 0x4062f00000000000#64
def bO : BitVec 64 := 0x4060100000000000#64

/-- Subnormal results: from `-151.5` up to `-126`. -/
def loS : BitVec 64 := 0x42c7ffffffffb440#64
def szS : BitVec 64 := 3264#64

/-- For `pN`, which promise no exceptions: an underflow can cost more than the whole program. -/
def farPN {Γ : List Ty} : Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f32, .u64]) :=
  .ite (.lt64 (v# 2) (.f64 0)) (.tcons (.f32 0) (.tcons (.word 0#64) .tnil))
    (.tcons (.ofBits (.word 0x7f800000#32)) (.tcons (.word 0#64) .tnil))

/-- `z - 2^-126` by its word. -/
def sub32IR {Γ : List Ty} (z : Exp Γ .f32) : Exp Γ .f32 := .ofBits (.isub (.bits z) (.word 0x00800000#32))

def farCR (nf : Bool) (S : Poly) (E : List (BitVec 64)) {Γ : List Ty} : Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f32, .u64]) :=
  .ite (.ult (.isub (v# 0) (.word loS)) (.word szS))
    (expIR nf S E (.let_ "Es" (.add64 (v# 0) (.f64 0x3810000000000000))
      (.tcons (.rnd (v# 1)) (.tcons (gateCR (v# 0)) .tnil))))
    (.ite (.lt64 (v# 2) (.f64 wU))
      (.tcons (.flag .underflow (.f32 1) (.f32 0)) (.tcons (.word 0#64) .tnil))
      (.ite (.lt64 (.f64 wO) (v# 2))
        (.tcons (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32))) (.tcons (.word 0#64) .tnil))
        (.tcons (.f32 0) (.tcons (.word 1#64) .tnil))))

/-- Off the subnormal results only selects, by the word of `t`: its sign and its magnitude. -/
def farIN (nf : Bool) (S : Poly) (E : List (BitVec 64)) {Γ : List Ty} :
    Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f32, .f32, .u64]) :=
  .ite (.ult (.isub (v# 0) (.word loS)) (.word szS))
    (expIR nf S E (.let_ "b" (.bits64 (.add64 (v# 0) (.f64 0x3810000000000000)))
      (.unpack (names := ["lo", "hi", "flag"]) nbrIR (.tcons (sub32IR (v# 2)) (.tcons (sub32IR (v# 1)) (.tcons (v# 0) .tnil))))))
    (.let_ "b" (.bits64 (v# 2))
    (.let_ "neg" (.ult (.word 0x8000000000000000#64) (v# 0))
    (.tcons (.ite (v# 0) (.f32 0) (.f32 0x7f7fffff)) (.tcons (.ite (v# 0) (.f32 1) (.ofBits (.word 0x7f800000#32)))
      (.tcons (.ite (.ult (.ite (v# 0) (.word bU) (.word bO)) (.and (v# 1) (.word 0x7fffffffffffffff#64)))
        (.word 0#64) (.word 1#64)) .tnil)))))

/-! ## What they compute -/

/-- The flag of `endCR`. -/
def fkFlagC (e : Binary64) : BitVec 64 :=
  if decide ((65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) + 0x10008000#64) &&&
    0x1fffffff#64).toNat) then 0#64 else 1#64

/-- The neighbours of a word and their flag. -/
def nbr (b : BitVec 64) : Binary32 × Binary32 × BitVec 64 × Unit :=
  (rndF (ExecFloat.Binary.ofNatBits (b &&& 0xffffffffe0000000#64).toNat),
    rndF (ExecFloat.Binary.ofNatBits ((b &&& 0xffffffffe0000000#64) + 0x20000000#64).toNat),
    if decide ((65536#64).toNat < ((b + 0x8000#64) &&& 0x1fffffff#64).toNat) then 0#64 else 1#64, ())

/-- The binary32 constants. -/
abbrev P0 : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

abbrev w32 (w : ℕ) : Binary32 := ExecFloat.Binary.ofNatBits w

def farPNv (t : Binary64) : Binary32 × BitVec 64 × Unit :=
  if decide (t < d64 0) then (w32 0, 0#64, ()) else (w32 0x7f800000, 0#64, ())

def farCRv (P : Binary64 → Binary64) (E : List (BitVec 64)) (t : Binary64) (nf : Bool) : Binary32 × BitVec 64 × Unit :=
  if rng loS szS t then
    (rndF (fkEP P E t nf), fkFlagC (fkEP P E t nf + d64 0x3810000000000000), ())
  else if decide (t < d64 wU) then (w32 0, 0#64, ())
  else if decide (d64 wO < t) then (w32 0x7f800000, 0#64, ()) else (w32 0, 1#64, ())

/-- The enclosure of a result off the range, by the word of `t`. -/
def satIN (b : BitVec 64) : Binary32 × Binary32 × BitVec 64 × Unit :=
  (if decide ((0x8000000000000000#64).toNat < b.toNat) then w32 0 else w32 0x7f7fffff,
    if decide ((0x8000000000000000#64).toNat < b.toNat) then w32 1 else w32 0x7f800000,
    if decide ((if decide ((0x8000000000000000#64).toNat < b.toNat) then bU else bO).toNat <
      (b &&& 0x7fffffffffffffff#64).toNat) then 0#64 else 1#64, ())

def farINv (P : Binary64 → Binary64) (E : List (BitVec 64)) (t : Binary64) (nf : Bool) :
    Binary32 × Binary32 × BitVec 64 × Unit :=
  if rng loS szS t then
    let p := nbr (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (fkEP P E t nf + d64 0x3810000000000000)))
    (sub32 p.1, sub32 p.2.1, p.2.2.1, ())
  else satIN (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t))

variable {Γ : List Ty}

theorem endCR_eval (e T r n v t) (ρ : Env Γ) :
    endCR.evalP P0 (.cons e (.cons T (.cons r (.cons n (.cons v (.cons t ρ)))))) = (rndF e, fkFlagC e, ()) := rfl

theorem endPN_eval (e T r n v t) (ρ : Env Γ) :
    endPN.evalP P0 (.cons e (.cons T (.cons r (.cons n (.cons v (.cons t ρ)))))) = (rndF e, 0#64, ()) := rfl

theorem nbrIR_eval (b : BitVec 64) (ρ : Env Γ) : nbrIR.evalP P0 (.cons b ρ) = nbr b := by
  simp only [nbrIR, Exp.evalP, Env.get]
  rfl

theorem endIN_eval (e T r n v t) (ρ : Env Γ) :
    endIN.evalP P0 (.cons e (.cons T (.cons r (.cons n (.cons v (.cons t ρ)))))) = nbr (wNear e t) := by
  simp only [endIN, Exp.evalP, Env.get, nbrIR_eval]
  rfl

theorem farPN_eval (n v t) (ρ : Env Γ) :
    farPN.evalP P0 (.cons n (.cons v (.cons t ρ))) = farPNv t := rfl

theorem farCR_eval (nf : Bool) (S : Poly) (E : List (BitVec 64)) (t : Binary64) (ρ : Env Γ) :
    (farCR nf S E).evalP P0 (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)))
      (.cons (t + d64 wS) (.cons t ρ))) = farCRv S.P E t nf := by
  unfold farCR
  simp only [Exp.evalP]
  rw [expIR_eval nf S E (F := fun e _ => (rndF e,
    fkFlagC (e + d64 0x3810000000000000), ())) (fun _ _ _ _ _ _ _ => rfl)]
  rfl

theorem farIN_eval (nf : Bool) (S : Poly) (E : List (BitVec 64)) (t : Binary64) (ρ : Env Γ) :
    (farIN nf S E).evalP P0 (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)))
      (.cons (t + d64 wS) (.cons t ρ))) = farINv S.P E t nf := by
  unfold farIN
  simp only [Exp.evalP]
  rw [expIR_eval nf S E (F := fun e _ =>
    let p := nbr (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (e + d64 0x3810000000000000)))
    (sub32 p.1, sub32 p.2.1, p.2.2.1, ())) (fun _ _ _ _ _ _ _ => by simp only [Exp.evalP, Env.get, nbrIR_eval]; rfl)]
  rfl

end Mathri.Pow.F32.Fast
