/-
The kernel of `sinh_cr`, `cosh_cr` and `tanh_cr` in the directed modes, with FMA: `sinh a` and `cosh a` as
double-doubles within `9·2^-72·cosh a` in every rounding mode, on the table of `Mathri.Sinh.hyK`, for
`2^-8 ≤ a < 40`:

    s = fma(a, INV, SH);  k = s - SH;  g = fma(-k, L2H, a);  d = -k·L2L        a = k·log2/512 + g + d, g exact
    tp, lp;  tm, lm                          2^(±k/512)/2 = t·(1 + l)
    h + he = tp - tm + (tp·lp - tm·lm);  c + ce = tp + tm + (tp·lp + tm·lm)    sinh and cosh of k·log2/512
    r = g + d;  C = r²·(1/2 + r²/24 + r⁴/720);  S = r·r²·(1/6 + r²/120)        cosh r - 1, sinh r - r
    sinh a = h·cosh r + c·sinh r;  cosh a = c·cosh r + h·sinh r                both by `hdSum`

Only `c·g` and `h·g` are larger than `2^-19` beside the leading term; they are exact products (`hdSum`), so what is
rounded is small. Then the rounding test on a width of `11·2^-72·c`, which one input in some thousands fails.
-/
module

public import Mathri.Sinh.F64.AnyMode.HypFn
public import Mathri.Sinh.F64.AnyMode.Full
public import Mathri.Expm1.F64.AnyMode.Ends

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.F64 (d64 rangeE rangeE_iff)
open Mathri.Expm1 (zwF)

/-- `RN(1/720)`, `RN(1/24)`; `11·2^-72`. -/
def wHd6 : Nat := 0x3f56c16c16c16c17
def wHd4 : Nat := 0x3fa5555555555555
def wHdW : Nat := 0x3ba6000000000000
/-- The words of `2^-8` and `40`. -/
def wHdLo : ℕ := 0x3f70000000000000
def wHdHi : ℕ := 0x4044000000000000

/-! ## The Lean model -/

/-- `g` and `d` of the reduction. -/
noncomputable def hdG (m : Mode) (a : Binary64) : Binary64 := ExecFloat.Binary.fma (-(hyN m a)) (d64 wQL2H) a m
noncomputable def hdD (m : Mode) (a : Binary64) : Binary64 := ExecFloat.Binary.mul (-(hyN m a)) (d64 wQL2L) m

/-- `cosh r - 1` and `sinh r - r`. -/
noncomputable def hdC (m : Mode) (r : Binary64) : Binary64 :=
  let r2 := ExecFloat.Binary.mul r r m
  ExecFloat.Binary.mul r2 (ExecFloat.Binary.fma r2 (ExecFloat.Binary.fma r2 (d64 wHd6) (d64 wHd4) m) (d64 wQC2) m) m
noncomputable def hdS (m : Mode) (r : Binary64) : Binary64 :=
  let r2 := ExecFloat.Binary.mul r r m
  ExecFloat.Binary.mul (ExecFloat.Binary.mul r r2 m) (ExecFloat.Binary.fma r2 (d64 wHC5) (d64 wHC3) m) m

/-- `tp ∓ tm` and its tail, the table's tails included; `M = ∓tm`, `q = RM(tm·lm)` with its sign. -/
noncomputable def hdT (m : Mode) (tp lp H tl q : Binary64) : Binary64 × Binary64 :=
  (H, ExecFloat.Binary.add tl (ExecFloat.Binary.fma tp lp q m) m)

/-- `h + he`. -/
noncomputable def hdH (m : Mode) (p : (Binary64 × Binary64) × (Binary64 × Binary64)) : Binary64 × Binary64 :=
  let H := ExecFloat.Binary.sub p.1.1 p.2.1 m
  hdT m p.1.1 p.1.2 H (ExecFloat.Binary.sub (ExecFloat.Binary.sub p.1.1 H m) p.2.1 m)
    (-(ExecFloat.Binary.mul p.2.1 p.2.2 m))

/-- `c + ce`. -/
noncomputable def hdK (m : Mode) (p : (Binary64 × Binary64) × (Binary64 × Binary64)) : Binary64 × Binary64 :=
  let H := ExecFloat.Binary.add p.1.1 p.2.1 m
  hdT m p.1.1 p.1.2 H (ExecFloat.Binary.add (ExecFloat.Binary.sub p.1.1 H m) p.2.1 m)
    (ExecFloat.Binary.mul p.2.1 p.2.2 m)

/-- The leading term of `X·cosh r + Y·sinh r`, and the rest. -/
noncomputable def hdTop (m : Mode) (X Y : Binary64 × Binary64) (g : Binary64) : Binary64 :=
  ExecFloat.Binary.add X.1 (ExecFloat.Binary.mul Y.1 g m) m
noncomputable def hdLow (m : Mode) (X Y : Binary64 × Binary64) (g d r C S : Binary64) : Binary64 :=
  let P := ExecFloat.Binary.mul Y.1 g m
  let pe := ExecFloat.Binary.fma Y.1 g (-P) m
  let e := ExecFloat.Binary.add (ExecFloat.Binary.sub X.1 (ExecFloat.Binary.add X.1 P m) m) P m
  let t := ExecFloat.Binary.add (ExecFloat.Binary.fma Y.1 d pe m) (ExecFloat.Binary.add X.2 e m) m
  ExecFloat.Binary.fma (ExecFloat.Binary.add X.1 X.2 m) C
    (ExecFloat.Binary.fma Y.1 S (ExecFloat.Binary.fma Y.2 r t m) m) m

/-- The table entries `((tp, lp), (tm, lm))`. -/
noncomputable def hdTab (m : Mode) (T : List (BitVec 64)) (a : Binary64) :
    (Binary64 × Binary64) × (Binary64 × Binary64) :=
  let v := hyV m a
  let u := 0xfffffffffffffc00#64 - v
  ((quickTF T v, quickTrF T v), (quickTF T u, quickTrF T u))

/-- `sinh a` and `cosh a`. -/
noncomputable def hdSinh (m : Mode) (T : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  let p := hdTab m T a
  let r := ExecFloat.Binary.add (hdG m a) (hdD m a) m
  (hdTop m (hdH m p) (hdK m p) (hdG m a), hdLow m (hdH m p) (hdK m p) (hdG m a) (hdD m a) r (hdC m r) (hdS m r))
noncomputable def hdCosh (m : Mode) (T : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  let p := hdTab m T a
  let r := ExecFloat.Binary.add (hdG m a) (hdD m a) m
  (hdTop m (hdK m p) (hdH m p) (hdG m a), hdLow m (hdK m p) (hdH m p) (hdG m a) (hdD m a) r (hdC m r) (hdS m r))

/-- The width of the test. -/
noncomputable def hdW (m : Mode) (T : List (BitVec 64)) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (hdK m (hdTab m T a)).1 (d64 wHdW) m

/-- `sinh x` or `cosh x`, or NaN. -/
noncomputable def hdSinhCr (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  zwF m (hySgn (hdSinh m T (hyAbs x)).1 x) (hySgn (hdSinh m T (hyAbs x)).2 x) (hdW m T (hyAbs x)) id
noncomputable def hdCoshCr (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  zwF m (hdCosh m T (hyAbs x)).1 (hdCosh m T (hyAbs x)).2 (hdW m T (hyAbs x)) id

/-! ## The program -/

/-- What the kernel leaves in scope: `[S, C, r, ce, c, he, h, q, lm, tm, i', u, lp, tp, i, v, d, g, k, s, a, …]`. -/
abbrev HdCtx (Γ : List Ty) : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
  .f64 :: .u64 :: .u64 :: .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ

/-- The kernel on `a` (variable 0), then `k`. -/
def hdIR (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty} (k : Exp (HdCtx Γ) τ) : Exp (.f64 :: Γ) τ :=
  .note (.rem "a = k log2/512 + g + d, k either integer next to a*512/log2, g exact") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wQSHb))
  (.let_ "k" (.sub64 (v# 0) (.f64 wQSHb))
  (.let_ "g" (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2))
  (.let_ "d" (.mul64 (.neg64 (v# 1)) (.f64 wQL2L))
  -- v: [v, d, g, k, s, a]
  (.let_ "v" (.bits64 (v# 3))
    (quickTabIR T
    -- u: [u, lp, tp, i, v, d, g, k, s, a]
    (.note (.rem "v ends in k - 512, u = -1024 - v in -k - 512: tp, tm = 2^(+-k/512)/2") <|
    .let_ "u" (.isub (.word 0xfffffffffffffc00#64) (v# 3))
      (quickTabIR T
      -- q: [q, lm, tm, i', u, lp, tp, i, v, d, g, k, s, a]
      (.note (.rem "h + he = sinh(k log2/512), c + ce = cosh(k log2/512)") <|
      .let_ "q" (.mul64 (v# 1) (v# 0))
      (.let_ "h" (.sub64 (v# 6) (v# 2))
      -- he: [he, h, q, lm, tm, i', u, lp, tp, …]
      (.let_ "he" (.add64 (.sub64 (.sub64 (v# 7) (v# 0)) (v# 3)) (.fma64 (v# 7) (v# 6) (.neg64 (v# 1))))
      (.let_ "c" (.add64 (v# 8) (v# 4))
      -- ce: [ce, c, he, h, q, lm, tm, i', u, lp, tp, i, v, d, g, k, s, a]
      (.let_ "ce" (.add64 (.add64 (.sub64 (v# 9) (v# 0)) (v# 5)) (.fma64 (v# 9) (v# 8) (v# 3)))
      -- r: [r, ce, c, he, h, q, lm, tm, i', u, lp, tp, i, v, d, g, k, s, a]
      (.note (.rem "C = cosh r - 1, S = sinh r - r") <|
      .let_ "r" (.add64 (v# 14) (v# 13))
      (.let_ "C" (.let_ "r2" (.mul64 (v# 0) (v# 0)) (.mul64 (v# 0)
          (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wHd6) (.f64 wHd4)) (.f64 wQC2))))
      (.let_ "S" (.let_ "r2" (.mul64 (v# 1) (v# 1)) (.mul64 (.mul64 (v# 2) (v# 0))
          (.fma64 (v# 0) (.f64 wHC5) (.f64 wHC3))))
        k)))))))))))))))

/-- `hdTop` and `hdLow` of `X + Xe`, `Y + Ye`, in any scope, then `k`, which finds the rest in the variable 0 and
the leading term in the variable 2: `[l, e, t, pe, P, …]`. -/
def hdSumIR {Γ : List Ty} {τ : Ty} (X Xe Y Ye g d r C S : Var Γ .f64)
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) : Exp Γ τ :=
  .let_ "P" (.mul64 (.var Y) (.var g))
  (.let_ "pe" (.fma64 (.var Y.succ) (.var g.succ) (.neg64 (v# 0)))
  (.let_ "t" (.add64 (.var X.succ.succ) (v# 1))
  (.let_ "e" (.add64 (.sub64 (.var X.succ.succ.succ) (v# 0)) (v# 2))
  -- [e, t, pe, P, …]
  (.let_ "l" (.fma64 (.add64 (.var X.succ.succ.succ.succ) (.var Xe.succ.succ.succ.succ)) (.var C.succ.succ.succ.succ)
      (.fma64 (.var Y.succ.succ.succ.succ) (.var S.succ.succ.succ.succ)
        (.fma64 (.var Ye.succ.succ.succ.succ) (.var r.succ.succ.succ.succ)
          (.add64 (.fma64 (.var Y.succ.succ.succ.succ) (.var d.succ.succ.succ.succ) (v# 2))
            (.add64 (.var Xe.succ.succ.succ.succ) (v# 0)))))) k))))

/-- The variables of `HdCtx`. -/
abbrev hvS {Γ : List Ty} : Var (HdCtx Γ) .f64 := .zero
abbrev hvC {Γ : List Ty} : Var (HdCtx Γ) .f64 := .succ .zero
abbrev hvR {Γ : List Ty} : Var (HdCtx Γ) .f64 := .succ (.succ .zero)
abbrev hvCe {Γ : List Ty} : Var (HdCtx Γ) .f64 := .succ (.succ (.succ .zero))
abbrev hvCh {Γ : List Ty} : Var (HdCtx Γ) .f64 := .succ (.succ (.succ (.succ .zero)))
abbrev hvHe {Γ : List Ty} : Var (HdCtx Γ) .f64 := .succ (.succ (.succ (.succ (.succ .zero))))
abbrev hvH {Γ : List Ty} : Var (HdCtx Γ) .f64 := .succ (.succ (.succ (.succ (.succ (.succ .zero)))))
abbrev hvD {Γ : List Ty} : Var (HdCtx Γ) .f64 := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
  (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
abbrev hvG {Γ : List Ty} : Var (HdCtx Γ) .f64 := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
  (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

theorem hdSumIR_evalM {Γ : List Ty} {τ : Ty} (X Xe Y Ye g d r C S : Var Γ .f64)
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) (m : Mode) (pool : ℕ → Binary32) (ρ : Env Γ) :
    ∃ e pe P, (hdSumIR X Xe Y Ye g d r C S k).evalM m pool ρ = k.evalM m pool
      (.cons (hdLow m (ρ.get X, ρ.get Xe) (ρ.get Y, ρ.get Ye) (ρ.get g) (ρ.get d) (ρ.get r) (ρ.get C) (ρ.get S))
        (.cons e (.cons (hdTop m (ρ.get X, ρ.get Xe) (ρ.get Y, ρ.get Ye) (ρ.get g)) (.cons pe (.cons P ρ))))) :=
  ⟨_, _, _, rfl⟩

theorem hdIR_evalM (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty} (k : Exp (HdCtx Γ) τ) (m : Mode)
    (pool : ℕ → Binary32) (a : Binary64) (ρ : Env Γ) :
    ∃ q lm tm i' u lp tp i v kk s, (hdIR T k).evalM m pool (.cons a ρ) =
      k.evalM m pool (.cons (hdS m (ExecFloat.Binary.add (hdG m a) (hdD m a) m))
        (.cons (hdC m (ExecFloat.Binary.add (hdG m a) (hdD m a) m)) (.cons (ExecFloat.Binary.add (hdG m a) (hdD m a) m)
        (.cons (hdK m (hdTab m T a)).2 (.cons (hdK m (hdTab m T a)).1 (.cons (hdH m (hdTab m T a)).2
        (.cons (hdH m (hdTab m T a)).1 (.cons q (.cons lm (.cons tm (.cons i' (.cons u (.cons lp (.cons tp (.cons i
        (.cons v (.cons (hdD m a) (.cons (hdG m a) (.cons kk (.cons s (.cons a ρ))))))))))))))))))))) := by
  unfold hdIR quickTabIR
  simp only [Exp.evalM, Env.get]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-- The test on `[w, l, h, …]`, or NaN. -/
def hdTestIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are the sum moved down and up by w, more than its error") <|
  .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- The ends: the signs, the width and the test, on `[l, e, t, pe, P, S, C, r, ce, c, …, a, x]`. -/
def hdSinhEnd : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: HdCtx [.f64]) .f64 :=
  .let_ "sh" (hySgnIR (v# 2) (v# 26)) (.let_ "sl" (hySgnIR (v# 1) (v# 27))
    (.let_ "w" (.mul64 (v# 11) (.f64 wHdW)) hdTestIR))
def hdCoshEnd : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: HdCtx [.f64]) .f64 :=
  .let_ "h" (v# 2) (.let_ "l" (v# 1) (.let_ "w" (.mul64 (v# 11) (.f64 wHdW)) hdTestIR))

/-- `sinh` or `cosh` after the kernel. -/
def hdTail (sinh : Bool) : Exp (HdCtx [.f64]) .f64 :=
  if sinh then .note (.rem "sinh a = h cosh r + c sinh r, as t + l")
    (hdSumIR hvH hvHe hvCh hvCe hvG hvD hvR hvC hvS hdSinhEnd)
  else .note (.rem "cosh a = c cosh r + h sinh r, as t + l")
    (hdSumIR hvCh hvCe hvH hvHe hvG hvD hvR hvC hvS hdCoshEnd)

/-- `sinh` or `cosh` on `2^-8 ≤ |x| < 40`, else `slow`. -/
def hdFn (sinh : Bool) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D := ⟨name,
  .ite (.expect (rangeE wHdLo wHdHi) true) (.let_ "a" hyAbsIR (hdIR T (hdTail sinh))) (slow.cold slowName (v# 0))⟩

/-- A program that is `body` on a range of words, else `slow`. -/
theorem rangeFn_runM {S H : ℕ} (hS : S < H) (hH : H < 2 ^ 63) {body : Exp [.f64] .f64} {slow : Fn1D}
    {slowName name : String} (m : Mode) (x y : Binary64)
    (hb : body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = y) :
    Fn1D.runM ⟨name, .ite (.expect (rangeE S H) true) body (slow.cold slowName (v# 0))⟩ m x =
      if S ≤ aw x ∧ aw x < H then y else slow.runM m x := by
  have h := rangeE_iff m (fun w => ExecFloat.Binary.ofNatBits w) x hS hH
  rw [← hb]
  unfold Fn1D.runM Fn1D.cold
  simp only [Exp.evalM, h]
  rfl

theorem hdFn_sinh_runM (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (m : Mode) (x : Binary64) :
    (hdFn true T slow slowName name).runM m x =
      if wHdLo ≤ aw x ∧ aw x < wHdHi then hdSinhCr m T x else slow.runM m x := by
  refine rangeFn_runM (by decide) (by decide) m x _ ?_
  obtain ⟨q, lm, tm, i', u, lp, tp, i, v, kk, t, e⟩ := hdIR_evalM T (hdTail true) m
    (fun w => ExecFloat.Binary.ofNatBits w) (hyAbs x) (.cons x .nil)
  refine e.trans ?_
  obtain ⟨_, _, _, e2⟩ := hdSumIR_evalM hvH hvHe hvCh hvCe hvG hvD hvR hvC hvS hdSinhEnd m
    (fun w => ExecFloat.Binary.ofNatBits w) _
  refine e2.trans ?_
  unfold hdSinhEnd hdTestIR hySgnIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem hdFn_cosh_runM (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (m : Mode) (x : Binary64) :
    (hdFn false T slow slowName name).runM m x =
      if wHdLo ≤ aw x ∧ aw x < wHdHi then hdCoshCr m T x else slow.runM m x := by
  refine rangeFn_runM (by decide) (by decide) m x _ ?_
  obtain ⟨q, lm, tm, i', u, lp, tp, i, v, kk, t, e⟩ := hdIR_evalM T (hdTail false) m
    (fun w => ExecFloat.Binary.ofNatBits w) (hyAbs x) (.cons x .nil)
  refine e.trans ?_
  obtain ⟨_, _, _, e2⟩ := hdSumIR_evalM hvCh hvCe hvH hvHe hvG hvD hvR hvC hvS hdCoshEnd m
    (fun w => ExecFloat.Binary.ofNatBits w) _
  refine e2.trans ?_
  unfold hdCoshEnd hdTestIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-! ## The first try of `cosh` -/

/-- `12.2·2^-62`, and the word of `40`. -/
def wHyW : Nat := 0x3c48666666666666

/-- `cosh x` from the kernel of `Mathri.Sinh.hyK`, if the test on the width `12.2·2^-62·h` passes, else `els`. -/
noncomputable def hyCoshCr (m : Mode) (T : List (BitVec 64)) (x els : Binary64) : Binary64 :=
  let p := hyCh m (hyK m T (hyAbs x))
  let w := ExecFloat.Binary.mul p.1 (d64 wHyW) m
  let lb := ExecFloat.Binary.add p.1 (ExecFloat.Binary.sub p.2 w m) m
  let ub := ExecFloat.Binary.add p.1 (ExecFloat.Binary.add p.2 w m) m
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub) then lb
  else els

/-- `cosh x` below `40`: first the faster kernel, and where its test fails, and from `40` up, `slow`. -/
def hyCoshCrFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D := ⟨name,
  .let_ "a" hyAbsIR
  (.ite (.expect (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wHdHi))) true)
    -- [l, h, qm, qp, f, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
    (hyIR false T (.let_ "w" (.mul64 (v# 1) (.f64 wHyW))
      (.note (.rem "Rounding test: lb and ub are h + l moved down and up by w, more than its error") <|
      .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
      (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
        (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1) (slow.cold slowName (v# 22)))))))
    (slow.cold slowName (v# 1)))⟩

theorem hyCoshCrFn_runM (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (m : Mode) (x : Binary64) :
    (hyCoshCrFn T slow slowName name).runM m x =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyAbs x))).toNat < (BitVec.ofNat 64 wHdHi).toNat then
        hyCoshCr m T x (slow.runM m x)
      else slow.runM m x := by
  unfold hyCoshCrFn hyIR quickTabIR Fn1D.runM Fn1D.cold
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Sinh
