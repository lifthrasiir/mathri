/-
The kernel of `sinh` and `cosh` on tables in any rounding mode `m`, with FMA (`Mathri.Sinh.hyK`): that of
`Mathri.Sinh.quickHF` with what a directed mode asks for. On `0 ≤ a ≤ 620`:

    s = fma(a, INV, SH);  k = s - SH          SH = 1.5·2^52 - 512; k is either integer next to a·512/log 2
    r = fma(-k, L2L, fma(-k, L2H, a))         |r| up to log 2/512, twice as far as in round-to-nearest
    v = bits(s);  u = -1024 - v               the words of both table entries
    tp, lp;  tm, lm                           2^(±n/512)/2 = t·(1 + l), t with 42 bits
    e = fma(r², C4, 1/2);  f = fma(r², C5, C3)        Taylor's coefficients, one more than there
    qp = fma(r², fma(r, f, e), r + fma(lp, r, lp))    e^r - 1, with lp
    qm = fma(r², fma(-r, f, e), fma(-lm, r, lm) - r)  e^-r - 1, with lm
    h = tp ∓ tm;  l = fma(tp, qp, fma(∓tm, qm, (tp - h) ∓ tm))

`h + l` is within `10.6·2^-62·cosh a` of `sinh a` or `cosh a` (`Mathri.Sinh.hySinhV`, `hyCoshV`).
-/
module

public import Mathri.Sinh.F64.WideFn
public import Mathri.Sinh.F64.AnyMode.SinhFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.F64 (d64 fixDD)

/-- `RN(1/6)`, `RN(1/120)`. -/
def wHC3 : Nat := 0x3fc5555555555555
def wHC5 : Nat := 0x3f81111111111111

/-! ## The Lean model -/

/-- `s`, `k` and `r` of the reduction. -/
noncomputable def hyS (m : Mode) (a : Binary64) : Binary64 := ExecFloat.Binary.fma a (d64 wQInv) (d64 wQSHb) m
noncomputable def hyN (m : Mode) (a : Binary64) : Binary64 := ExecFloat.Binary.sub (hyS m a) (d64 wQSHb) m
noncomputable def hyR (m : Mode) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(hyN m a)) (d64 wQL2L) (ExecFloat.Binary.fma (-(hyN m a)) (d64 wQL2H) a m) m

/-- The factor of `r²`, on `±r`. -/
noncomputable def hyP (m : Mode) (r ρ : Binary64) : Binary64 :=
  let r2 := ExecFloat.Binary.mul r r m
  ExecFloat.Binary.fma ρ (ExecFloat.Binary.fma r2 (d64 wHC5) (d64 wHC3) m)
    (ExecFloat.Binary.fma r2 (d64 wQC4) (d64 wQC2) m) m

/-- `e^r - 1`, with the tail `lp` of the table. -/
noncomputable def hyQp (m : Mode) (r lp : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m) (hyP m r r)
    (ExecFloat.Binary.add r (ExecFloat.Binary.fma lp r lp m) m) m

/-- `e^-r - 1`, with the tail `lm`. -/
noncomputable def hyQm (m : Mode) (r lm : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m) (hyP m r (-r))
    (ExecFloat.Binary.sub (ExecFloat.Binary.fma (-lm) r lm m) r m) m

/-- The words of the two table entries. -/
noncomputable def hyV (m : Mode) (a : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyS m a))

/-- The kernel: `(tp, qp, tm, qm)`. -/
noncomputable def hyK (m : Mode) (T : List (BitVec 64)) (a : Binary64) :
    (Binary64 × Binary64) × (Binary64 × Binary64) :=
  let v := hyV m a
  let u := 0xfffffffffffffc00#64 - v
  ((quickTF T v, hyQp m (hyR m a) (quickTrF T v)), (quickTF T u, hyQm m (hyR m a) (quickTrF T u)))

/-- `(h, l)` for `sinh`. -/
noncomputable def hySh (m : Mode) (p : (Binary64 × Binary64) × (Binary64 × Binary64)) : Binary64 × Binary64 :=
  let h := ExecFloat.Binary.sub p.1.1 p.2.1 m
  (h, ExecFloat.Binary.fma p.1.1 p.1.2 (ExecFloat.Binary.fma (-p.2.1) p.2.2
    (ExecFloat.Binary.sub (ExecFloat.Binary.sub p.1.1 h m) p.2.1 m) m) m)

/-- `(h, l)` for `cosh`. -/
noncomputable def hyCh (m : Mode) (p : (Binary64 × Binary64) × (Binary64 × Binary64)) : Binary64 × Binary64 :=
  let h := ExecFloat.Binary.add p.1.1 p.2.1 m
  (h, ExecFloat.Binary.fma p.1.1 p.1.2 (ExecFloat.Binary.fma p.2.1 p.2.2
    (ExecFloat.Binary.add (ExecFloat.Binary.sub p.1.1 h m) p.2.1 m) m) m)

/-! ## The program -/

/-- What the kernel leaves in scope: `[l, h, qm, qp, f, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, …]`. -/
abbrev HyCtx (Γ : List Ty) : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
  .u64 :: .u64 :: .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ

/-- The kernel of `sinh` or `cosh` on `a` (variable 0), then `k`, which finds `l` and `h` in the variables 0
and 1. -/
def hyIR (sinh : Bool) (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty} (k : Exp (HyCtx Γ) τ) : Exp (.f64 :: Γ) τ :=
  .note (.rem "e^a/2 and e^-a/2 from one reduction a = k log2/512 + r, k either integer next to a*512/log2") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wQSHb))
  (.let_ "k" (.sub64 (v# 0) (.f64 wQSHb))
  (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2)))
  (.let_ "v" (.bits64 (v# 2))
    (quickTabIR T
    (.note (.rem "v ends in n - 512, u = -1024 - v in -n - 512: tp, tm = 2^(+-n/512)/2") <|
    .let_ "u" (.isub (.word 0xfffffffffffffc00#64) (v# 3))
      (quickTabIR T
      -- r2: [r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a]
      (.note (.rem "e^(+-r) - 1 = r^2 (e +- r f) +- r") <|
      .let_ "r2" (.mul64 (v# 8) (v# 8))
      (.let_ "e" (.fma64 (v# 0) (.f64 wQC4) (.f64 wQC2))
      (.let_ "f" (.fma64 (v# 1) (.f64 wHC5) (.f64 wHC3))
      -- qp: [qp, f, e, r2, lm, tm, i', u, lp, tp, i, v, r, …]
      (.let_ "qp" (.fma64 (v# 2) (.fma64 (v# 11) (v# 0) (v# 1)) (.add64 (v# 11) (.fma64 (v# 7) (v# 11) (v# 7))))
      -- qm: [qm, qp, f, e, r2, lm, tm, i', u, lp, tp, i, v, r, …]
      (.let_ "qm" (.fma64 (v# 3) (.fma64 (.neg64 (v# 12)) (v# 1) (v# 2))
          (.sub64 (.fma64 (.neg64 (v# 4)) (v# 12) (v# 4)) (v# 12)))
      (.note (.rem "h + l: (tp + tp qp) - (tm + tm qm) for sinh, the sum of the two for cosh") <|
      .let_ "h" (if sinh then .sub64 (v# 10) (v# 6) else .add64 (v# 10) (v# 6))
      -- l: [l, h, qm, qp, f, e, r2, lm, tm, i', u, lp, tp, …]
      (.let_ "l" (.fma64 (v# 11) (v# 2)
          (if sinh then .fma64 (.neg64 (v# 7)) (v# 1) (.sub64 (.sub64 (v# 11) (v# 0)) (v# 7))
            else .fma64 (v# 7) (v# 1) (.add64 (.sub64 (v# 11) (v# 0)) (v# 7))))
        k)))))))))))))

/-- The sign of `x` (variable 0 after `y`) on `y ≥ 0`, by the words. -/
def hySgn (y x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64)).toNat

/-- `|x|` by the word. -/
def hyAbs (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat

/-- `|x|`. -/
abbrev hyAbsIR : Exp [.f64] .f64 := .ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))

/-- `sinh x` from `1/16` up. -/
noncomputable def hySinhF (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let p := hySh m (hyK m T (hyAbs x))
  hySgn (fixDD m p.1 p.2) x

/-- `cosh x`. -/
noncomputable def hyCoshF (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let p := hyCh m (hyK m T (hyAbs x))
  fixDD m p.1 p.2

/-- `sinh x` below `1/8`: `Mathri.Sinh.shaSmall` with the sign of `x`. -/
noncomputable def hySmallF (m : Mode) (x : Binary64) : Binary64 := hySgn (shaSmall m (hyAbs x)) x

/-- `y` (variable 0) with the sign of `x`. -/
def hySgnIR {Γ : List Ty} (y x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 y) (.and (.bits64 x) (.word 0x8000000000000000#64)))

/-- `sinh`: the table from `1/16` up, else the polynomial. -/
def hySinhFn (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, .let_ "a" hyAbsIR
    (.ite (.ult (.bits64 (v# 0)) (.word wQuickLoS))
      (.note (.rem "a < 1/16: sinh a ~ a + a s q(s), s = a^2, q odd Taylor terms up to a^9") <|
      .let_ "s" (.mul64 (v# 0) (v# 0))
      (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wS9d) (.f64 wS7d)) (.f64 wS5d)) (.f64 wS3d))
      (.let_ "h" (v# 2) (.let_ "l" (.mul64 (v# 3) (.mul64 (v# 2) (v# 1))) (hySgnIR fixIR (v# 5))))))
      (hyIR true T (hySgnIR fixIR (v# 19))))⟩

/-- `cosh`. -/
def hyCoshFn (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name, .let_ "a" hyAbsIR (hyIR false T fixIR)⟩

theorem hySinhFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (hySinhFn T name).runM m x =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyAbs x))).toNat < wQuickLoS.toNat then hySmallF m x
      else hySinhF m T x := by
  unfold hySinhFn hyIR quickTabIR Fn1D.runM hySgnIR fixIR hySmallF hySinhF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, ite_true]
  rfl

theorem hyCoshFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (hyCoshFn T name).runM m x = hyCoshF m T x := by
  unfold hyCoshFn hyIR quickTabIR Fn1D.runM fixIR hyCoshF
  simp only [Exp.evalM, Env.get, Bool.false_eq_true, ite_false]
  rfl

end Mathri.Sinh
