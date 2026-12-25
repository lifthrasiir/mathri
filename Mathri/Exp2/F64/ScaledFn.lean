/-
The neighbour test and the rounding test of the binary64 `exp2`, `exp` and `exp10` on `t` scaled to
`[1, 2)`: `t = h·2^k`, and from the same `q`

    h = (bits(t) & (2^52 - 1)) + bits(1);  e = bits(t) - bits(h)       e = k·2^52
    the ends lo, hi or the result y of h + h·q, and its test
    lo·2^k, hi·2^k or y·2^k                                            e added to the word

so that no value but the result depends on `k`: the tests hold up to the ends of the normal range
(`w`, half a unit of `t`, and the errors stay normal), and a lane of a vector outside the range
of the fast path makes no subnormal number, whose handling costs an x86 core over 100 cycles.

* `sclInIR`, the ends (`Mathri.Exp2.sclIn_spec`), with FMA or without. `w` is
  `Mathri.F64.nbrHalfR`, of the binade below for `h = 1` and `r < 0`: every `x < 0` near `0` has `h = 1`.
* `sclCRIR`, the rounding (`sclCR_spec`), without FMA.
-/
module

public import Mathri.F64.Nbr
public import Mathri.IR

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- `h`: `t` with the exponent of `1`. -/
def sclT (t : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0xfffffffffffff#64) + 0x3ff0000000000000#64).toNat

/-- `k·2^52`. -/
def sclE (t : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) - BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sclT t))

/-- `y·2^k`. -/
def sclA (y : Binary64) (e : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + e).toNat

/-- `h·q - w`. -/
def sclLo (f : Bool) (h q w : Binary64) : Binary64 :=
  match f with
  | true => ExecFloat.Binary.fma h q (-w)
  | false => h * q - w

/-- `h·q + w`. -/
def sclHi (f : Bool) (h q w : Binary64) : Binary64 :=
  match f with
  | true => ExecFloat.Binary.fma h q w
  | false => h * q + w

/-- The ends `lo` and `hi`, times `2^k`, when they pass the neighbour test, `z` otherwise. -/
def sclSel (t h lo hi : Binary64) (z : Binary64 × Binary64) : Binary64 × Binary64 :=
  let e := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) - BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h)
  if nbrOK lo hi then (sclA lo e, sclA hi e) else z

/-- The ends of `t + t·q` when they pass the neighbour test, `z` otherwise. -/
def sclIn (f : Bool) (K : BitVec 64) (t r q : Binary64) (z : Binary64 × Binary64) : Binary64 × Binary64 :=
  sclSel t (sclT t) (sclT t + sclLo f (sclT t) q (nbrHalfR K (sclT t) r))
    (sclT t + sclHi f (sclT t) q (nbrHalfR K (sclT t) r)) z

/-- `y = RN(h + p)` times `2^k` when it passes the rounding test with the factor `C`, `z` otherwise. -/
def sclCREnd (C : Nat) (t h p z : Binary64) : Binary64 :=
  let y := h + p
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y + ((h - y) + p) * d64 C)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) then
    sclA y (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) - BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h))
  else z

theorem sclIn_eq (f : Bool) (K : BitVec 64) (t r q : Binary64) (z : Binary64 × Binary64) :
    sclIn f K t r q z = if nbrOK (sclT t + sclLo f (sclT t) q (nbrHalfR K (sclT t) r))
        (sclT t + sclHi f (sclT t) q (nbrHalfR K (sclT t) r)) then
      (sclA (sclT t + sclLo f (sclT t) q (nbrHalfR K (sclT t) r)) (sclE t),
        sclA (sclT t + sclHi f (sclT t) q (nbrHalfR K (sclT t) r)) (sclE t)) else z := by
  simp only [sclIn, sclSel, sclE]

/-- `RN(t + t·q)` when it passes the rounding test with the factor `C`, `z` otherwise. -/
def sclCR (C : Nat) (t q z : Binary64) : Binary64 := sclCREnd C t (sclT t) (sclT t * q) z

/-! ## The programs -/

/-- `h`. -/
def sclTIR {Γ : List Ty} (t : Var Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.iadd (.and (.bits64 (.var t)) (.word 0xfffffffffffff#64)) (.word 0x3ff0000000000000#64))

/-- `sclSel` on `hi` (variable 0), `lo` (variable 1), `t` and `h`, `slow` on `[e, hi, lo, …]`. -/
def sclSelIR {Γ : List Ty} (t h : Var (.f64 :: .f64 :: Γ) .f64)
    (slow : Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "The test on the scaled ends: neighbours in one binade; then") <|
  .note (.rem "e, the exponent of t, goes back into the words of both.") <|
  .let_ "e" (.isub (.bits64 (.var t)) (.bits64 (.var h)))
    (.ite (.eq (.or (.isub (.isub (.bits64 (v# 1)) (.bits64 (v# 2))) (.word 1#64))
        (.shr (.xor (.bits64 (v# 2)) (.bits64 (v# 1))) 52)) (.word 0#64))
      (.tcons (.ofBits64 (.iadd (.bits64 (v# 2)) (v# 0)))
        (.tcons (.ofBits64 (.iadd (.bits64 (v# 1)) (v# 0))) .tnil)) slow)

theorem sclSelIR_eval {Γ : List Ty} (t h : Var (.f64 :: .f64 :: Γ) .f64)
    {slow : Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (lo hi : Binary64) (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons hi (.cons lo ρ))) = (z.1, z.2, ())) :
    (sclSelIR t h slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons hi (.cons lo ρ)) =
      ((sclSel ((Env.cons hi (.cons lo ρ)).get t) ((Env.cons hi (.cons lo ρ)).get h) lo hi z).1,
        (sclSel ((Env.cons hi (.cons lo ρ)).get t) ((Env.cons hi (.cons lo ρ)).get h) lo hi z).2, ()) := by
  simp only [sclSelIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold sclSel nbrOK sclA
  dsimp only
  split_ifs <;> rfl

/-- The factor or the product of the ends: `q` with FMA, `h·q` without. -/
def sclPIR (f : Bool) {Γ : List Ty} (h q : Var Γ .f64) : Exp Γ .f64 :=
  match f with
  | true => .var q
  | false => .mul64 (.var h) (.var q)

/-- `h + (h·q - w)` on `[p, w, h, …]`. -/
def sclLoIR (f : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  match f with
  | true => .add64 (v# 2) (.fma64 (v# 2) (v# 0) (.neg64 (v# 1)))
  | false => .add64 (v# 2) (.sub64 (v# 0) (v# 1))

/-- `h + (h·q + w)` on `[lo, p, w, h, …]`. -/
def sclHiIR (f : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  match f with
  | true => .add64 (v# 3) (.fma64 (v# 3) (v# 1) (v# 2))
  | false => .add64 (v# 3) (.add64 (v# 1) (v# 2))

/-- `w` on `[h, …]`. -/
def sclWIR {Γ : List Ty} (K : BitVec 64) (r : Var Γ .f64) : Exp (.f64 :: Γ) .f64 :=
  .ofBits64 (.isub (.and (.isub (.bits64 (v# 0)) (.shr (.bits64 (.var r.succ)) 63))
    (.word 0x7ff0000000000000#64)) (.word K))

/-- `sclIn`, `slow` on `[e, hi, lo, p, w, h, …]`. -/
def sclInIR (f : Bool) {Γ : List Ty} (K : BitVec 64) (t r q : Var Γ .f64)
    (slow : Exp (.u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "h = t scaled into [1, 2), so that no step underflows; the ends") <|
  .note (.rem "lo and hi are h + h*q less and plus the error bound w.") <|
  .let_ "h" (sclTIR t) (.let_ "w" (sclWIR K r) (.let_ "p" (sclPIR f (.succ .zero) q.succ.succ)
    (.let_ "lo" (sclLoIR f) (.let_ "hi" (sclHiIR f)
      (sclSelIR t.succ.succ.succ.succ.succ (.succ (.succ (.succ (.succ .zero)))) slow)))))

theorem sclInIR_eval (f : Bool) {Γ : List Ty} (K : BitVec 64) (t r q : Var Γ .f64)
    {slow : Exp (.u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c d g h, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d (.cons g (.cons h ρ)))))) = (z.1, z.2, ())) :
    (sclInIR f K t r q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((sclIn f K (ρ.get t) (ρ.get r) (ρ.get q) z).1, (sclIn f K (ρ.get t) (ρ.get r) (ρ.get q) z).2, ()) := by
  unfold sclInIR
  simp only [Exp.evalP]
  rw [sclSelIR_eval (z := z) _ _ _ _ _ (fun a => hz a _ _ _ _ _)]
  cases f <;> simp only [sclIn, sclTIR, sclWIR, sclPIR, sclLoIR, sclHiIR, Exp.evalP, Env.get, sclLo, sclHi,
    sclT, nbrHalfR]

/-- `sclCREnd` on `p` (variable 0) and `h` (variable 1), `slow` on `[d, y, p, h, …]`. -/
def sclCREndIR (C : Nat) {Γ : List Ty} (t : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- y: [y, p, h, …]
  .note (.rem "Rounding test: y = RN(h + p) and d its error; if y + C*d rounds") <|
  .note (.rem "to y, return y with the exponent of t, else the second stage.") <|
  .let_ "y" (.add64 (v# 1) (v# 0))
  -- d: [d, y, p, h, …]
  (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.ite (.eq (.bits64 (.add64 (v# 1) (.mul64 (v# 0) (.f64 C)))) (.bits64 (v# 1)))
      (.ofBits64 (.iadd (.bits64 (v# 1)) (.isub (.bits64 (.var t.succ.succ.succ.succ)) (.bits64 (v# 3)))))
      slow))

theorem sclCREndIR_eval (C : Nat) {Γ : List Ty} (t : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64} (p h : Binary64) (ρ : Env Γ) {z : Binary64}
    (hz : ∀ a b, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons p (.cons h ρ)))) = z) :
    (sclCREndIR C t slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons p (.cons h ρ)) =
      sclCREnd C (ρ.get t) h p z := by
  simp only [sclCREndIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  rfl

/-- `sclCR`, `slow` on `[d, y, p, h, …]`. -/
def sclCRIR (C : Nat) {Γ : List Ty} (t q : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) : Exp Γ .f64 :=
  .note (.rem "h = t scaled into [1, 2), so that no step underflows; p = h*q.") <|
  .let_ "h" (sclTIR t) (.let_ "p" (.mul64 (v# 0) (.var q.succ)) (sclCREndIR C t slow))

theorem sclCRIR_eval (C : Nat) {Γ : List Ty} (t q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64} (ρ : Env Γ) {z : Binary64}
    (hz : ∀ a b c d, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d ρ)))) = z) :
    (sclCRIR C t q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      sclCR C (ρ.get t) (ρ.get q) z := by
  unfold sclCRIR
  simp only [Exp.evalP]
  rw [sclCREndIR_eval (z := z) C _ _ _ _ (fun a b => hz a b _ _)]
  simp only [sclCR, sclTIR, Exp.evalP, Env.get, sclT]

/-- A pair of ends out of a program's value, for a pair the kernel need not look into. -/
theorem pair_run {e : Binary64 × Binary64 × Unit} {s : Binary64 × Binary64} (h : e = (s.1, s.2, ())) :
    (e.1, e.2.1) = s := by rw [h]

/-- `sclInIR_eval` for arguments with other names: the kernel compares them one by one. -/
theorem sclInIR_eval' (f : Bool) {Γ : List Ty} (K : BitVec 64) (t r q : Var Γ .f64)
    {slow : Exp (.u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c d g h, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d (.cons g (.cons h ρ)))))) = (z.1, z.2, ()))
    {t' r' q' : Binary64} (ht : ρ.get t = t') (hr : ρ.get r = r') (hq : ρ.get q = q') :
    (sclInIR f K t r q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((sclIn f K t' r' q' z).1, (sclIn f K t' r' q' z).2, ()) := by
  subst ht hr hq; exact sclInIR_eval f K t r q ρ hz

theorem sclCRIR_eval' (C : Nat) {Γ : List Ty} (t q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64} (ρ : Env Γ) {z : Binary64}
    (hz : ∀ a b c d, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d ρ)))) = z)
    {t' q' : Binary64} (ht : ρ.get t = t') (hq : ρ.get q = q') :
    (sclCRIR C t q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = sclCR C t' q' z := by
  subst ht hq; exact sclCRIR_eval C t q ρ hz

end Mathri.Exp2
