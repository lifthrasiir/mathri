/-
The fast path of the correctly rounded binary64 `atan` with FMA on the extended table
(`Mathri.Atan.F64.XData`): one reduction `arctan a = arctan t + arctan((a - t)/(1 + a·t))` for
`a = |x| < 255`, as a Lean model and as a MathriIR program, and the proof that the program computes
the model (`atan64CRXIR_run`). On `a`:

    a < 2^-8·(1 + 2^-7):   the Taylor branch of the core K2(a, 0)
    a < 255:               t = a rounded to 7 significant bits, j its index from 2^-8
                           n = a - t (exact),  dh = fma(a, t, 1),  dl = fma(a, t, 1 - dh)
                           zh = n/dh,  zl = (1/dh)·(fma(-zh, dh, n) - zh·dl)
                           c = zh·(S·(C3 + S·(C5 + … + S·C11))),  S = zh·zh
                           (H, e) = Fast2Sum(Th[j], zh),  L = e + (Tl[j] + (zl + c))
    otherwise:             π/2 - K2(1/a), as `Mathri.Atan.a64AtanF`

The two divisions are independent, and `1/a` as a double-double is gone for `1 < a < 255`. The
branches other than the table's are rare, so the SPMD versions run the same program.
-/
module

public import Mathri.Atan.F64.CR.Fn
import Mathri.Atan.F64.CR.FnEval
import Mathri.Atan.F64.CR.FnK2
import Mathri.Atan.F64.FnEval
public import Mathri.Atan.F64.XTab

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The model -/

/-- The table branch with FMA on `a`, `2^-8·(1 + 2^-7) ≤ a < 255`, on the tables `Th`, `Tl`. -/
def a64KX (W : A64CRWords) (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  let tw := a64TW a
  let t := d64 tw.toNat
  let j := (tw - BitVec.ofNat 64 wT02) >>> 46
  let n := a - t
  let dh := ExecFloat.Binary.fma a t (d64 wOne64)
  let dl := ExecFloat.Binary.fma a t (d64 wOne64 - dh)
  let zh := n / dh
  let zl := d64 wOne64 / dh * (ExecFloat.Binary.fma (-zh) dh n - zh * dl)
  let S := zh * zh
  let c := zh * (S * (d64 W.wC3 + S * (d64 W.wC5 + S * (d64 W.wC7 + S * (d64 W.wC9 +
    S * d64 W.wC11)))))
  let s := a64F2S (a64Tab Th j) zh
  (s.1, s.2 + (a64Tab Tl j + (zl + c)))

/-- `arctan a` for `2^-27 ≤ a < 2^54`, as a double-double. -/
def a64AtanXF (fm : Bool) (W : A64CRWords) (a : Binary64) : Binary64 × Binary64 :=
  if (bits64 a).toNat < wTay2 then a64K2 W a (d64 wZero64)
  else if (bits64 a).toNat < wX255 then a64KX W F64.XData.Th F64.XData.Tl a
  else
    let q := a64DivS fm (d64 wOne64) (d64 wZero64) a
    a64Comb2Sub (d64 wPI2h) (d64 wPI2l) (a64K2 W q.1 q.2)

/-- `atan` `cr` on the extended table, around the accurate path `acc`. -/
def atan64CRXF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e40000000000000 then x
      else a64Sel (a64AtanXF fm W (d64 (absW x).toNat)) acc x true
    else a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The table branch, on `[a, …]`. -/
def a64KXIR (W : A64CRWords) (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [tw, a, …]
  .note (.rem "Table branch: t = a rounded to 7 significant bits, j its index.") <|
  .let_ "tw" (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
  -- [t, tw, a, …]
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a, …]
  (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [n, j, t, tw, a, …]
  (.note (.rem "arctan a = arctan t + arctan(n/(dh + dl)), n = a - t exact, dh + dl = 1 + a*t.") <|
  .let_ "n" (.sub64 (v# 3) (v# 1))
  -- [dh, n, j, t, tw, a, …]
  (.let_ "dh" (.fma64 (v# 4) (v# 2) (.f64 wOne64))
  -- [dl, dh, n, j, t, tw, a, …]
  (.let_ "dl" (.fma64 (v# 5) (v# 3) (.sub64 (.f64 wOne64) (v# 0)))
  -- [zh, dl, dh, n, j, …]
  (.note (.rem "zh + zl = n/(dh + dl), a double-double quotient.") <|
  .let_ "zh" (.div64 (v# 2) (v# 1))
  -- [zl, zh, dl, dh, n, j, …]
  (.let_ "zl" (.mul64 (.div64 (.f64 wOne64) (v# 2))
    (.sub64 (.fma64 (.neg64 (v# 0)) (v# 2) (v# 3)) (.mul64 (v# 0) (v# 1))))
  -- [S, zl, zh, dl, dh, n, j, …]
  (.note (.rem "c: Taylor terms of arctan zh past zh, S = zh^2; add Th + Tl = arctan t.") <|
  .let_ "S" (.mul64 (v# 1) (v# 1))
  -- [c, S, zl, zh, dl, dh, n, j, …]
  (.let_ "c" (.mul64 (v# 2) (.mul64 (v# 0) (.add64 (.f64 W.wC3) (.mul64 (v# 0)
      (.add64 (.f64 W.wC5) (.mul64 (v# 0) (.add64 (.f64 W.wC7) (.mul64 (v# 0)
        (.add64 (.f64 W.wC9) (.mul64 (v# 0) (.f64 W.wC11)))))))))))
  -- [th, c, S, zl, zh, dl, dh, n, j, …]
  (.let_ "th" (.ofBits64 (.table "" Th (v# 7)))
  -- [se, sH, th, c, S, zl, zh, dl, dh, n, j, …]
  (.unpack (names := ["sH", "se"]) (a64F2SIR (v# 0) (v# 4))
  (.tcons (v# 1) (.tcons (.add64 (v# 0) (.add64 (.ofBits64 (.table "" Tl (v# 10)))
    (.add64 (v# 5) (v# 3)))) .tnil)))))))))))))

/-- `arctan a` as a double-double, on `[a, …]`. -/
def a64AtanXFIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "a < 2^-8 (1 + 2^-7): Taylor core; a < 255: table; else pi/2 - arctan(1/a).") <|
  .ite (.ult (.bits64 (v# 0)) (.word 0x3f70200000000000#64))
    (a64K2IR W (v# 0) (.f64 wZero64))
    (.ite (.ult (.bits64 (v# 0)) (.word 0x406fe00000000000#64))
      (a64KXIR W F64.XData.Th F64.XData.Tl)
      -- [ql, qh, a, …]
      (.unpack (names := ["qh", "ql"]) (a64DivSIR fm (.f64 wOne64) (.f64 wZero64) (v# 0))
        (a64Comb2SubIR wPI2h wPI2l (a64K2IR W (v# 1) (v# 0)))))

end

/-- `atan` `cr` on the extended table: the scalar program, which the SPMD versions run as well. -/
def atan64CRXIR (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "NaN gives NaN, |x| >= 2^54 gives +-pi/2, |x| < 2^-27 gives x, else use |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x4350000000000000#64))
      (.ite (.ult (v# 0) (.word 0x3e40000000000000#64)) (.flag .underflow (v# 2) (v# 2))
        -- [ux, ax, ux, x], then [a, ux, ax, ux, x]
        (.let_ "ux" (v# 1) (a64SelIR true acc (.let_ "a" (.ofBits64 (v# 1)) (a64AtanXFIR fm W)))))
      (a64SgnIR (.f64 wPI2h) (v# 1)))
    (.ofBits64 (.word 0x7ff8000000000000#64))))

/-! ## The program computes the model -/

/-- The pool of `Exp.eval`. -/
abbrev a64XPool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

section
variable (pool : Nat → Binary32) {Γ : List Ty}

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

/-- On tables given as variables, so that `rfl` never unfolds them. -/
private theorem a64KXIR_eval (W : A64CRWords) (Th Tl : List (BitVec 64)) (a : Binary64)
    (ρ : Env Γ) :
    (a64KXIR W Th Tl).evalP pool (.cons a ρ) = ((a64KX W Th Tl a).1, (a64KX W Th Tl a).2, ()) := by
  unfold a64KXIR a64KX; rfl

private theorem a64AtanXFIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64AtanXFIR fm W).evalP pool (.cons a ρ) =
      ((a64AtanXF fm W a).1, (a64AtanXF fm W a).2, ()) := by
  unfold a64AtanXFIR a64AtanXF
  by_cases h : (bits64 a).toNat < wTay2
  · iteT h; rw [ite_eq_left h]; exact a64K2IR_eval pool W _ _ _
  · iteF h; rw [ite_eq_right h]
    by_cases h2 : (bits64 a).toNat < wX255
    · iteT h2; rw [ite_eq_left h2]; exact a64KXIR_eval pool W _ _ a ρ
    · iteF h2; rw [ite_eq_right h2]
      change (a64Comb2SubIR _ _ _).evalP pool (Env.pushT ((a64DivSIR fm _ _ _).evalP pool _) _) = _
      rw [a64DivSIR_eval (fm := fm)]
      exact a64Comb2SubIR_eval pool _ _ _ _ (a64K2IR_eval pool W _ _ _)

end

section
variable {Γ : List Ty}

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem a64SelIR_evalX (sgn : Bool) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) (x : Binary64) (ρ : Env Γ) {H L : Binary64}
    (hk : k.evalP a64XPool (.cons (bits64 x) ρ) = (H, L, ())) :
    (a64SelIR sgn acc k).evalP a64XPool (.cons (bits64 x) ρ) = a64Sel (H, L) accF x sgn := by
  unfold a64SelIR
  rw [a64note_eval, a64unpack_eval, hk]
  unfold a64Sel
  by_cases h : 0 < (bits64 (a64Ziv (H, L)).1 ^^^ bits64 (a64Ziv (H, L)).2).toNat
  · rw [ite_eq_left h]
    iteT h
    exact hacc _ _ _
  · rw [ite_eq_right h]
    iteF h
    cases sgn <;> rfl

end

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem atan64CRXIR_eval (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (x : Binary64) :
    (atan64CRXIR fm W acc).evalP a64XPool (.cons x .nil) = atan64CRXF fm W accF x := by
  unfold atan64CRXIR atan64CRXF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e40000000000000
      · iteT h3; rw [ite_eq_left h3]; rfl
      · iteF h3; rw [ite_eq_right h3, a64let_eval]
        exact a64SelIR_evalX true hacc _ x _
          ((a64let_eval _ _ _ _).trans (a64AtanXFIR_eval (fm := fm) _ W _ _))
    · iteF h2; rw [ite_eq_right h2]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

theorem atan64CRXIR_run (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) :
    (⟨name, atan64CRXIR fm W acc⟩ : Fn1D).run = atan64CRXF fm W accF :=
  funext (atan64CRXIR_eval (fm := fm) W hacc)

end Mathri.Atan
