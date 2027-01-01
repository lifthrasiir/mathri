/-
The kernel of the binary64 `erf` in the caller's mode (docs/erf.md): the rows of `erf_cr`'s first
stage (`Mathri.Erf.rowOps`) without FMA, with Dekker's error of `zs·c1h`, or with it (`f`), and, last, the sum
`h + r = s + l` as a pair with a small second word. `Mathri.IR.SL` bounds the errors in every mode.
-/
module

public import Mathri.Erf.F64.Row.Fn
public import Mathri.IR.SL.Mode

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The kernel: `(h, r)` with `h + r` near `h0 + h1 + c1·zs + zs·z·q(z)`, `|r|` below an ulp of `h`. -/
def rowOpsM : List SL.Op := sl% [c1h, c1l, k0, k1, k2, k3, k4, k5, k6, k7, h0, h1, z, zs] {
  z2 := z * z;
  z4 := z2 * z2;
  zz := z * zs;
  m3 := z * k7;
  a3 := m3 + k6;
  m2 := z * k5;
  a2 := m2 + k4;
  m1 := z * k3;
  a1 := m1 + k2;
  m0 := z * k1;
  a0 := m0 + k0;
  n1 := z2 * a3;
  b1 := n1 + a2;
  n0 := z2 * a1;
  b0 := n0 + a0;
  mq := z4 * b1;
  q := mq + b0;
  (p, pe) := dk(zs, c1h);
  (s, e) := h0 + p;
  mt := zs * c1l;
  t := mt + h1;
  t2 := pe + t;
  t3 := e + t2;
  ml := zz * q;
  l := ml + t3;
  (h, r) := s + l; }

/-- The same with FMA: each product and sum in one operation, and the error of `zs·c1h` by an FMA. -/
def rowOpsMF : List SL.Op := sl% [c1h, c1l, k0, k1, k2, k3, k4, k5, k6, k7, h0, h1, z, zs] {
  z2 := z * z;
  z4 := z2 * z2;
  zz := z * zs;
  a3 := fma(z, k7, k6);
  a2 := fma(z, k5, k4);
  a1 := fma(z, k3, k2);
  a0 := fma(z, k1, k0);
  b1 := fma(z2, a3, a2);
  b0 := fma(z2, a1, a0);
  q := fma(z4, b1, b0);
  (p, pe) := zs * c1h;
  (s, e) := h0 + p;
  t := fma(zs, c1l, h1);
  t2 := pe + t;
  t3 := e + t2;
  l := fma(zz, q, t3);
  (h, r) := s + l; }

/-- The kernel with FMA (`f`) or without. -/
def rowOpsB (f : Bool) : List SL.Op := if f then rowOpsMF else rowOpsM

/-- `h` and `r` in the mode `m`. -/
def rowKerM (f : Bool) (m : Mode) (ws : List Nat) (z zs : Binary64) : Binary64 × Binary64 :=
  ((SL.runM m (rowOpsB f) (rowIn ws z zs)).getD 1 (SL.word 0),
    (SL.runM m (rowOpsB f) (rowIn ws z zs)).getD 0 (SL.word 0))

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The kernel, on `[zs, z, r', r, …]`. -/
def rowKerMIR (f : Bool) (T : List (BitVec 64)) :
    Exp (.f64 :: .f64 :: .u32 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem
      "The row: h + r = h0 + h1 + c1*zs + zs*z*(k0 + k1*z + ... + k7*z^7), c1 = c1h + c1l, \
          the polynomial by Estrin's scheme.") <|
  .let_ "c1h" (rwIR T (v# 3) 0) <| .let_ "c1l" (rwIR T (v# 4) 1) <| .let_ "k0" (rwIR T (v# 5) 2) <|
  .let_ "k1" (rwIR T (v# 6) 3) <| .let_ "k2" (rwIR T (v# 7) 4) <| .let_ "k3" (rwIR T (v# 8) 5) <|
  .let_ "k4" (rwIR T (v# 9) 6) <| .let_ "k5" (rwIR T (v# 10) 7) <| .let_ "k6" (rwIR T (v# 11) 8) <|
  .let_ "k7" (rwIR T (v# 12) 9) <| .let_ "h0" (rwIR T (v# 12) 10) <| .let_ "h1" (rwIR T (v# 13) 11) <|
  .let_ "z" (v# 13) <| .let_ "zs" (v# 13) <|
  SL.compile (Γ := .f64 :: .f64 :: .u32 :: .u32 :: Γ) (rowOpsB f) 14
    (.tcons (SL.varIR (SL.after (rowOpsB f) 14) 1) (.tcons (SL.varIR (SL.after (rowOpsB f) 14) 0) .tnil))

end

private theorem kerM_eval {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ops : List SL.Op) (n i j : ℕ)
    (ρ : Env (SL.Ctx Γ n)) :
    (SL.compile ops n (.tcons (SL.varIR (SL.after ops n) i)
      (.tcons (SL.varIR (SL.after ops n) j) .tnil))).evalM m pool ρ =
      ((SL.runM m ops (SL.vals n ρ)).getD i (SL.word 0), (SL.runM m ops (SL.vals n ρ)).getD j (SL.word 0), ()) := by
  rw [SL.compile_evalM]
  simp only [Exp.evalM, SL.varIR_runM]

theorem rowKerMIR_evalM (f : Bool) {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64))
    (z zs : Binary64) (r r' : BitVec 32) (ρ : Env Γ) :
    (rowKerMIR f T).evalM m pool (.cons zs (.cons z (.cons r' (.cons r ρ)))) =
      ((rowKerM f m (rowW T r r') z zs).1, (rowKerM f m (rowW T r r') z zs).2, ()) := by
  simp only [rowKerMIR, rwIR, Exp.evalM, Env.get]
  exact kerM_eval (Γ := .f64 :: .f64 :: .u32 :: .u32 :: Γ) m pool (rowOpsB f) 14 1 0 _

end Mathri.Erf
