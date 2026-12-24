/-
The two-stage correctly rounded binary64 `atan` with FMA, as a Lean model and as a MathriIR program,
and the proof that the program computes the model (`atan64ZIR_run`). For `a = |x|` from
`2^-8·(1 + 2^-7)` to `255`, on the tables of `Mathri.Atan.F64.XData`:

    t = a rounded to 7 significant bits, j its index from 2^-8
    n = a - t (exact),  dh = fma(a, t, 1),  dl = fma(a, t, 1 - dh)
    zh = n/dh,  R = 1/dh,  S = zh·zh
    P = fma(S·S, fma(S, C9, C7), fma(S, C5, C3))
    res = fma(-zh, dl, fma(-zh, dh, n))
    (s, e) = Fast2Sum(Th[j], zh),  L = fma(zh·S, P, fma(R, res, Tl[j])) + e
    y = s + L,  accepted when fma(L - (y - s), 1 + 2^-13, y) = y (`Mathri.Atan.zt_near68`)

and for `2^-27 ≤ a < 2^-8·(1 + 2^-7)`, with `S = a·a` and `P` as above, `s = a`, `L = (a·S)·P`, tested
with `1 + 2^-9`.

The test runs after the result, in the shadow of a predicted branch. A rejected input takes the
accurate path, and every other `a` the program `Mathri.Atan.atan64CRXIR`, a cold call.
-/
module

public import Mathri.Atan.F64.CR.XFn
public import Mathri.Atan.F64.CR.ZTest
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The model -/

/-- The polynomial of the first stage, on `S`. -/
def a64ZP (W : A64CRWords) (S : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (S * S) (ExecFloat.Binary.fma S (d64 W.wC9) (d64 W.wC7))
    (ExecFloat.Binary.fma S (d64 W.wC5) (d64 W.wC3))

/-- The first stage on `a`, `2^-8·(1 + 2^-7) ≤ a < 255`: `s` and `L`. -/
def a64KZ (W : A64CRWords) (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  let tw := a64TW a
  let t := d64 tw.toNat
  let j := (tw - BitVec.ofNat 64 wT02) >>> 46
  let n := a - t
  let dh := ExecFloat.Binary.fma a t (d64 wOne64)
  let dl := ExecFloat.Binary.fma a t (d64 wOne64 - dh)
  let zh := n / dh
  let S := zh * zh
  let P := a64ZP W S
  let res := ExecFloat.Binary.fma (-zh) dl (ExecFloat.Binary.fma (-zh) dh n)
  let s := a64F2S (a64Tab Th j) zh
  (s.1, ExecFloat.Binary.fma (zh * S) P (ExecFloat.Binary.fma (d64 wOne64 / dh) res (a64Tab Tl j))
    + s.2)

/-- The first stage on `a`, `2^-27 ≤ a < 2^-8·(1 + 2^-7)`: `s` and `L`. -/
def a64KZ0 (W : A64CRWords) (a : Binary64) : Binary64 × Binary64 :=
  let S := a * a
  (a, a * S * a64ZP W S)

/-- The result of the first stage with the sign of `x` when the test with `c` accepts it, else
`acc`. -/
def a64ZSel (c : Nat) (k : Binary64 × Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if bits64 (ztT k.1 k.2 (d64 c)) = bits64 (ztY k.1 k.2) then a64Sgn (ztY k.1 k.2) x
  else acc (bits64 x)

/-- The two-stage `atan` `cr` around the accurate path `acc` and the program `rest`. -/
def atan64ZF (W : A64CRWords) (acc : BitVec 64 → Binary64) (rest : Binary64 → Binary64)
    (x : Binary64) : Binary64 :=
  if (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000 then
    if (absW x).toNat < 0x3f70200000000000 then a64ZSel wCy (a64KZ0 W (d64 (absW x).toNat)) acc x
    else a64ZSel wCz (a64KZ W F64.XData.Th F64.XData.Tl (d64 (absW x).toNat)) acc x
  else rest x

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The polynomial, on `[S, …]`. -/
def a64ZPIR (W : A64CRWords) : Exp (.f64 :: Γ) .f64 :=
  .fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 W.wC9) (.f64 W.wC7))
    (.fma64 (v# 0) (.f64 W.wC5) (.f64 W.wC3))

/-- The first stage, on `[a, …]`. -/
def a64KZIR (W : A64CRWords) (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [tw, a, …]
  .let_ (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
  -- [t, tw, a, …]
  (.let_ (.ofBits64 (v# 0))
  -- [j, t, tw, a, …]
  (.let_ (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [n, j, t, tw, a, …]
  (.let_ (.sub64 (v# 3) (v# 1))
  -- [dh, n, j, t, tw, a, …]
  (.let_ (.fma64 (v# 4) (v# 2) (.f64 wOne64))
  -- [dl, dh, n, j, t, tw, a, …]
  (.let_ (.fma64 (v# 5) (v# 3) (.sub64 (.f64 wOne64) (v# 0)))
  -- [zh, dl, dh, n, j, …]
  (.let_ (.div64 (v# 2) (v# 1))
  -- [S, zh, dl, dh, n, j, …]
  (.let_ (.mul64 (v# 0) (v# 0))
  -- [P, S, zh, dl, dh, n, j, …]
  (.let_ (a64ZPIR W)
  -- [res, P, S, zh, dl, dh, n, j, …]
  (.let_ (.fma64 (.neg64 (v# 2)) (v# 3) (.fma64 (.neg64 (v# 2)) (v# 4) (v# 5)))
  -- [th, res, P, S, zh, dl, dh, n, j, …]
  (.let_ (.ofBits64 (.table Th (v# 7)))
  -- [e, s, th, res, P, S, zh, dl, dh, n, j, …]
  (.unpack (a64F2SIR (v# 0) (v# 4))
  (.tcons (v# 1) (.tcons (.add64
    (.fma64 (.mul64 (v# 6) (v# 5)) (v# 4)
      (.fma64 (.div64 (.f64 wOne64) (v# 8)) (v# 3) (.ofBits64 (.table Tl (v# 10)))))
    (v# 0)) .tnil)))))))))))))

/-- The first stage below the table, on `[a, …]`. -/
def a64KZ0IR (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [S, a, …], then [P, S, a, …]
  .let_ (.mul64 (v# 0) (v# 0))
  (.let_ (a64ZPIR W)
  (.tcons (v# 2) (.tcons (.mul64 (.mul64 (v# 2) (v# 1)) (v# 0)) .tnil)))

/-- The test and the sign, on `[ux, …]`, from the first stage `k`. -/
def a64ZSelIR (c : Nat) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) : Exp (.u64 :: Γ) .f64 :=
  -- [L, s, ux, …]
  .unpack k
  -- [y, L, s, ux, …]
  (.let_ (.add64 (v# 1) (v# 0))
  (.ite (.expect (.eq (.bits64 (.fma64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (.f64 c) (v# 0)))
      (.bits64 (v# 0))) true)
    (a64SgnIR (v# 0) (v# 3))
    (.let_ (v# 3) (acc _))))

end

/-- The two-stage `atan` `cr`: `rest` on `x` outside the first stage's range. -/
def atan64ZIR (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (rest : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e40000000000000#64))
      (.word 0x022fe00000000000#64)) true)
    (.ite (.expect (.ult (v# 0) (.word 0x3f70200000000000#64)) false)
      -- [ux, ax, ux, x], then [a, ux, ax, ux, x]
      (.let_ (v# 1) (a64ZSelIR wCy acc (.let_ (.ofBits64 (v# 1)) (a64KZ0IR W))))
      (.let_ (v# 1)
        (a64ZSelIR wCz acc (.let_ (.ofBits64 (v# 1)) (a64KZIR W F64.XData.Th F64.XData.Tl)))))
    (.call (ps := [.f64]) "atan_rest" .cold rest (.tcons (v# 2) .tnil))))

/-! ## The program computes the model -/

/-- On tables given as variables, so that `rfl` never unfolds them. -/
private theorem a64KZIR_eval {Γ : List Ty} (pool : Nat → Binary32) (W : A64CRWords)
    (Th Tl : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (a64KZIR W Th Tl).evalP pool (.cons a ρ) = ((a64KZ W Th Tl a).1, (a64KZ W Th Tl a).2, ()) := by
  unfold a64KZIR a64KZ; rfl

private theorem a64KZ0IR_eval {Γ : List Ty} (pool : Nat → Binary32) (W : A64CRWords)
    (a : Binary64) (ρ : Env Γ) :
    (a64KZ0IR W).evalP pool (.cons a ρ) = ((a64KZ0 W a).1, (a64KZ0 W a).2, ()) := by
  unfold a64KZ0IR a64KZ0; rfl

theorem a64ZSelIR_eval {Γ : List Ty} (c : Nat) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) (x : Binary64) (ρ : Env Γ) {s L : Binary64}
    (hk : k.evalP a64XPool (.cons (bits64 x) ρ) = (s, L, ())) :
    (a64ZSelIR c acc k).evalP a64XPool (.cons (bits64 x) ρ) = a64ZSel c (s, L) accF x := by
  unfold a64ZSelIR
  rw [a64unpack_eval, hk]
  unfold a64ZSel ztT ztY
  by_cases h : bits64 (ExecFloat.Binary.fma (L - (s + L - s)) (d64 c) (s + L)) = bits64 (s + L)
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rfl
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans ?_
    · exact decide_eq_false h
    · exact hacc _ _ _

theorem atan64ZIR_run (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (rest : Exp [.f64] .f64)
    (name : String) :
    (⟨name, atan64ZIR W acc rest⟩ : Fn1D).run =
      atan64ZF W accF (fun x => rest.evalP a64XPool (.cons x .nil)) := by
  funext x
  show (atan64ZIR W acc rest).evalP a64XPool (.cons x .nil) = _
  unfold atan64ZIR atan64ZF
  rw [a64let_eval, a64let_eval]
  by_cases h : (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · by_cases h2 : (absW x).toNat < 0x3f70200000000000
      · rw [ite_eq_left h2]
        refine (a64ite_T _ ?_).trans ?_
        · exact decide_eq_true h2
        · rw [a64let_eval]
          exact a64ZSelIR_eval _ hacc _ x _ ((a64let_eval _ _ _ _).trans (a64KZ0IR_eval _ W _ _))
      · rw [ite_eq_right h2]
        refine (a64ite_F _ ?_).trans ?_
        · exact decide_eq_false h2
        · rw [a64let_eval]
          exact a64ZSelIR_eval _ hacc _ x _
            ((a64let_eval _ _ _ _).trans (a64KZIR_eval _ W _ _ _ _))
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans ?_
    · exact decide_eq_false h
    · rfl

end Mathri.Atan
