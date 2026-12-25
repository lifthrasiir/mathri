/-
The magic-constant cube root on a positive-exponent binary64 `x` (normal), its model in the
rounding mode `m` (`mgCore`) and as MathriIR (`mgCoreIR`, `x` in `v# 0`):

    ib = |x|'s word,  q = ⌊ib/3⌋ = umulhi(ib, 0x5555555555555556)
    r  = the word magic - q                       ≈ |x|^(-1/3)
    u  = (|x|·r)·(r·r)  ∈ [0.6663, 0.7903]        = |x|·r³
    d  = u - mid                                  exact (Sterbenz)
    P  = Horner(ws)(d)                            ≈ u^(-2/3)
    y  = ((x·r)·r)·P                              ≈ ∛x
-/
module

public import Mathri.Cbrt.Magic.Horn
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Cbrt.Magic

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of `0.7283`. -/
def midW : ℕ := 0x3fe74e3bcd35a858

/-- The word of `|x|`. -/
def mgIb (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64

/-- `⌊ib/3⌋`. -/
def mgQ (ib : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (ib.toNat * (0x5555555555555556#64).toNat / 2 ^ 64)

/-- The seed `r ≈ |x|^(-1/3)`. -/
def mgR (ib : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (0x553c71c71c71c71c#64 - mgQ ib).toNat

/-- `u = (|x|·r)·(r·r)`. -/
noncomputable def mgU (m : Mode) (ib : BitVec 64) : Binary64 :=
  mul64M m (mul64M m (ExecFloat.Binary.ofNatBits ib.toNat) (mgR ib)) (mul64M m (mgR ib) (mgR ib))

/-- The model of the core. -/
noncomputable def mgCore (m : Mode) (fma : Bool) (ws : List ℕ) (x : Binary64) : Binary64 :=
  mul64M m (mul64M m (mul64M m x (mgR (mgIb x))) (mgR (mgIb x)))
    (hornM m fma (sub64M m (mgU m (mgIb x)) (f64w midW)) ws)

/-- Horner's scheme as MathriIR, `d` in `v# 0`. -/
def hornIR {Γ : List Ty} (fma : Bool) : List ℕ → Exp (.f64 :: Γ) .f64
  | [] => .f64 0
  | [w] => .f64 w
  | w :: w' :: ws =>
    if fma then .fma64 (v# 0) (hornIR fma (w' :: ws)) (.f64 w)
    else .add64 (.f64 w) (.mul64 (v# 0) (hornIR fma (w' :: ws)))

/-- The core as MathriIR on `x` in `v# 0`. -/
def mgCoreIR {Γ : List Ty} (fma : Bool) (ws : List ℕ) : Exp (.f64 :: Γ) .f64 :=
  -- ib: [ib, x, …]
  .let_ "ib" (.note (.rem "Magic-constant cube root: r = magic - word(|x|)/3 ~= |x|^(-1/3).")
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  -- r: [r, ib, x, …]
  (.let_ "r" (.ofBits64 (.isub (.word 0x553c71c71c71c71c#64) (.umulhi (v# 0)
      (.word 0x5555555555555556#64))))
  -- r2: [r2, r, ib, x, …]
  (.let_ "r2" (.mul64 (v# 0) (v# 0))
  -- u: [u, r2, r, ib, x, …]
  (.let_ "u"
      (.note (.rem "u = |x| r^3 is near 1; P(d) ~= u^(-2/3), d = u - 0.7283; cbrt(x) ~= x r^2 P.")
      (.mul64 (.mul64 (.ofBits64 (v# 2)) (v# 1)) (v# 0)))
  -- d: [d, u, r2, r, ib, x, …]
  (.let_ "d" (.sub64 (v# 0) (.f64 midW))
    (.mul64 (.mul64 (.mul64 (v# 5) (v# 3)) (v# 3)) (hornIR fma ws))))))

theorem hornIR_evalM (m : Mode) (fma : Bool) {Γ : List Ty} (d : Binary64)
    (ρ : Env Γ) :
    ∀ ws : List ℕ, (hornIR (Γ := Γ) fma ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d ρ) = hornM m fma d ws
  | [] => rfl
  | [w] => rfl
  | w :: w' :: ws => by
    have ih := hornIR_evalM m fma d ρ (w' :: ws)
    cases fma
    · simp only [hornIR, hornM, Bool.false_eq_true, ↓reduceIte, Exp.evalM, Env.get, ih]
    · simp only [hornIR, hornM, ↓reduceIte, Exp.evalM, Env.get, ih]

theorem mgCoreIR_evalM (m : Mode) (fma : Bool) {Γ : List Ty} (ws : List ℕ) (x : Binary64)
    (ρ : Env Γ) :
    (mgCoreIR (Γ := Γ) fma ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      mgCore m fma ws x := by
  simp only [mgCoreIR, Exp.evalM, Env.get, hornIR_evalM]
  rfl

end Mathri.Cbrt.Magic
