/-
A binary32 function by cells of degree 7 centred on the multiples of `2^-k`, to nearest: the program
shared by `mathri_erff_cr` and `mathri_erfcf_cr` (docs/erff.md, docs/erfcf.md).

    round-to-nearest-even only (`Mathri.F32.dualFn`):
    s = x + 1.5·2^(23-k),   i = word(s) - (word(1.5·2^(23-k)) - J)
    i < N:      h = (double)(x - (s - 1.5·2^(23-k)))        exact
                y = Σ T[8i + n]·hⁿ, n = 0 … 7               Estrin's scheme, with FMA or without
                (float)y
    otherwise, and in the other modes: the program `g` of every mode, a function of its own that the
                SPMD versions run on all lanes

One table holds the rows, 8 words each. There is no exception list: the certificate of an instance
checks the inputs next to a midpoint one by one.
-/
module

public import Mathri.Erf.F32.MagicRed
public import Mathri.Erf.EstrinF
public import Mathri.F32.Dual
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The row `i` of a table of 8 words a row. -/
def rowOf (T : List (BitVec 64)) (i : BitVec 32) : List ℕ :=
  (List.range 8).map fun n => (T.getD ((i <<< 3 + BitVec.ofNat 32 n).toNat % T.length) 0).toNat

/-- An instance: cells of width `2^-k`, the first centred on `-J·2^-k`, `N` of them, the rows, and
whether the scheme runs with FMA. -/
structure EstW where
  k : ℕ
  J : ℕ
  N : ℕ
  T : List (BitVec 64)
  f : Bool

/-- The kernel. -/
def estKer (W : EstW) (x : Binary32) : Binary64 :=
  Tr.est8.fltF W.f (extF (x - magT W.k x)) (rowOf W.T (magI W.k W.J x))

/-- The kernel's IR, in the context `[h, i, …]`. -/
def estIR {Γ : List Ty} (f : Bool) (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "The polynomial of degree 7 of the row r in h, by Estrin's scheme.") <|
  .let_ "r" (.shl (v# 1) 3) <|
  .let_ "h2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "h4" (.mul64 (v# 0) (v# 0)) <|
  -- [h4, h2, r, h, i, …]
  let c (n : ℕ) : Exp (.f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64 :=
    .ofBits64 (.table "" T (.iadd (v# 2) (.word (BitVec.ofNat 32 n))))
  let q (n : ℕ) : Exp (.f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64 :=
    fmaIR f (v# 1) (fmaIR f (v# 3) (c (n + 3)) (c (n + 2))) (fmaIR f (v# 3) (c (n + 1)) (c n))
  fmaIR f (v# 0) (q 4) (q 0)

theorem rowOf_getD (T : List (BitVec 64)) (i : BitVec 32) {n : ℕ} (hn : n < 8) :
    (rowOf T i).getD n 0 = (T.getD ((i <<< 3 + BitVec.ofNat 32 n).toNat % T.length) 0).toNat := by
  unfold rowOf
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn,
    Option.map_some, Option.getD_some]

theorem estIR_evalP (f : Bool) (T : List (BitVec 64)) (pool : Nat → Binary32) {Γ : List Ty} (h : Binary64)
    (i : BitVec 32) (ρ : Env Γ) :
    (estIR f T).evalP pool (.cons h (.cons i ρ)) = Tr.est8.fltF f h (rowOf T i) := by
  simp only [Tr.est8, Tr.quad, Tr.h4, Tr.h2, Tr.fltF, Nat.reduceAdd,
    rowOf_getD T i (show 0 < 8 by norm_num), rowOf_getD T i (show 1 < 8 by norm_num),
    rowOf_getD T i (show 2 < 8 by norm_num), rowOf_getD T i (show 3 < 8 by norm_num),
    rowOf_getD T i (show 4 < 8 by norm_num), rowOf_getD T i (show 5 < 8 by norm_num),
    rowOf_getD T i (show 6 < 8 by norm_num), rowOf_getD T i (show 7 < 8 by norm_num)]
  simp only [estIR, fmaIR_evalP, Exp.evalP, Env.get, Nat.reduceAdd, f64w]

/-- The body to nearest, from the words `M` of the addend and `I` of the first cell. -/
def estRnBody (f : Bool) (M I N : ℕ) (T : List (BitVec 64)) (slow : String) (g : Exp [.f32] .f32) :
    Exp [.f32] .f32 :=
  .note (.rem
      "Round to nearest only. i = index of the cell whose center is nearest to x: adding\nM = \
          1.5*2^(23-k) leaves x*2^k, rounded, in the low bits of s.") <|
  .let_ "s" (.add (v# 0) (.f32 M)) <|
  .let_ "i" (.isub (.bits (v# 0)) (.word (BitVec.ofNat 32 I))) <|
  -- [i, s, x]
  .note (.rem
      "\nInside the table: h = x - center (exact) and the polynomial of the cell, rounded to \
          float.\nElse the program of every rounding mode.") <|
  .ite (.expect (.ult (v# 0) (.word (BitVec.ofNat 32 N))) true)
    (.rnd (.let_ "h" (.ext (.sub (v# 2) (.sub (v# 1) (.f32 M)))) (estIR f T)))
    (.call (ps := [.f32]) (params := ["x"]) slow .dontCare g (.tcons (v# 2) .tnil))

theorem estRnBody_evalP (f : Bool) (M I : ℕ) {N : ℕ} (T : List (BitVec 64)) (slow : String)
    (g : Exp [.f32] .f32) (pool : Nat → Binary32) (x : Binary32) :
    (estRnBody f M I N T slow g).evalP pool (.cons x .nil) =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (x + pool M)) - BitVec.ofNat 32 I).toNat <
          (BitVec.ofNat 32 N).toNat then
        rndF (Tr.est8.fltF f (extF (x - (x + pool M - pool M)))
          (rowOf T (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (x + pool M)) - BitVec.ofNat 32 I)))
      else g.evalP pool (.cons x .nil) := by
  simp only [estRnBody, Exp.evalP, Env.get, decide_eq_true_eq, estIR_evalP, Env.pushT, rndF, extF]
  rfl

/-- The program to nearest: the cells, and elsewhere the function `g`, called `slow`. -/
def estRnFn (W : EstW) (slow : String) (g : Fn1) (name : String) : Fn1 :=
  ⟨name, estRnBody W.f (magW W.k) (magW W.k - W.J) W.N W.T slow g.body⟩

private theorem run_mk (name : String) (b : Exp [.f32] .f32) (x : Binary32) :
    Fn1.run ⟨name, b⟩ x = b.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := rfl

/-- **The program to nearest is its model.** -/
theorem estRnFn_run (W : EstW) (hN : W.N < 2 ^ 32) (slow : String) (g : Fn1) (name : String)
    (x : Binary32) : (estRnFn W slow g name).run x =
      if (magI W.k W.J x).toNat < W.N then rndF (estKer W x) else g.run x := by
  have hg : g.run x = g.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) :=
    run_mk g.name g.body x
  rw [estRnFn, run_mk, estRnBody_evalP, hg]
  simp only [estKer, magI, magT, magS, magM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The program: to nearest the cells, in the other modes `g`. -/
def estFn (W : EstW) (slow : String) (g : Fn1) (name : String) : Fn1 :=
  F32.dualFn name (estRnFn W slow g name) ⟨name, .call (ps := [.f32]) (params := ["x"]) slow .dontCare g.body (.tcons (v# 0) .tnil)⟩

theorem estFn_runM (W : EstW) (slow : String) (g : Fn1) (name : String) (m : Mode) :
    (estFn W slow g name).runM m =
      if m = .nearest then (estRnFn W slow g name).run else g.runM m := by
  unfold estFn
  rw [F32.dualFn_runM]
  rfl

/-- The check of an input: in a cell, the result is that of `g`. -/
def estSameOK (W : EstW) (g : Fn1) (w : ℕ) : Bool :=
  !decide ((magI W.k W.J (ExecFloat.Binary.ofNatBits w)).toNat < W.N) ||
    decide (ExecFloat.Binary.toNatBits (rndF (estKer W (ExecFloat.Binary.ofNatBits w))) =
      ExecFloat.Binary.toNatBits (g.run (ExecFloat.Binary.ofNatBits w)))

/-- An input that passes the check. -/
theorem estSameOK_run {W : EstW} {g : Fn1} {x : Binary32}
    (h : estSameOK W g (ExecFloat.Binary.toNatBits x) = true)
    (hi : (magI W.k W.J x).toNat < W.N) : rndF (estKer W x) = g.run x := by
  unfold estSameOK at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  simp only [hi, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF (estKer W x)), h,
    ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.Erf
