/-
The neighbour test (`Mathri.F64.Nbr`) as MathriIR: `nbrTQIR` returns the ends of `t + t·q` when
they pass it, and a slow path's otherwise. For either sign (`Mathri.F64.NbrS`): `nbrTQSIR`, and
`nbrABIR` for the ends of `a + b`.
-/
module

public import Mathri.F64.Nbr
public import Mathri.F64.NbrS
public import Mathri.IR

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

/-- The ends `p` when they pass the neighbour test, `z` otherwise. -/
def nbrSel (p z : Binary64 × Binary64) : Binary64 × Binary64 := if nbrOK p.1 p.2 then p else z

theorem nbrSel_enclX {p z : Binary64 × Binary64} {Y : ℝ} (hp : nbrOK p.1 p.2 → EnclX p.1 p.2 Y)
    (hz : EnclX z.1 z.2 Y) : EnclX (nbrSel p z).1 (nbrSel p z).2 Y := by
  unfold nbrSel
  split_ifs with h
  · exact hp h
  · exact hz

/-- `w` from the word of `a`. -/
def nbrHalfIR {Γ : List Ty} (K : BitVec 64) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.isub (.and (.bits64 a) (.word 0x7ff0000000000000#64)) (.word K))

/-- The test on `hi` (variable 0) and `lo` (variable 1), which it returns, or `slow`. -/
def nbrEndIR {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.eq (.or (.isub (.isub (.bits64 (v# 0)) (.bits64 (v# 1))) (.word 1#64))
      (.shr (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) 52)) (.word 0#64))
    (.tcons (v# 1) (.tcons (v# 0) .tnil)) slow

/-- The ends of `t + t·q`, `slow` in the context `[hi, lo, w, …]`. -/
def nbrTQIR {Γ : List Ty} (K : BitVec 64) (t q : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  -- w: [w, …]
  .let_ "w" (nbrHalfIR K (.var t))
  -- lo: [lo, w, …]
  (.let_ "lo" (.add64 (.var t.succ) (.fma64 (.var t.succ) (.var q.succ) (.neg64 (v# 0))))
  -- hi: [hi, lo, w, …]
  (.let_ "hi" (.add64 (.var t.succ.succ) (.fma64 (.var t.succ.succ) (.var q.succ.succ) (v# 1)))
    (nbrEndIR slow)))

theorem nbrTQIR_eval {Γ : List Ty} (K : BitVec 64) (t q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = (z.1, z.2, ())) :
    (nbrTQIR K t q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSel (nbrTQ K (ρ.get t) (ρ.get q)) z).1, (nbrSel (nbrTQ K (ρ.get t) (ρ.get q)) z).2, ()) := by
  simp only [nbrTQIR, nbrHalfIR, nbrEndIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSel nbrTQ nbrOK nbrHalf
  dsimp only
  split_ifs <;> rfl

/-- `nbrTQIR` with `w` from the side of `r` (`nbrHalfR`). -/
def nbrTQRIR {Γ : List Ty} (K : BitVec 64) (t r q : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "w" (.ofBits64 (.isub (.and (.isub (.bits64 (.var t)) (.shr (.bits64 (.var r)) 63))
    (.word 0x7ff0000000000000#64)) (.word K)))
  (.let_ "lo" (.add64 (.var t.succ) (.fma64 (.var t.succ) (.var q.succ) (.neg64 (v# 0))))
  (.let_ "hi" (.add64 (.var t.succ.succ) (.fma64 (.var t.succ.succ) (.var q.succ.succ) (v# 1)))
    (nbrEndIR slow)))

theorem nbrTQRIR_eval {Γ : List Ty} (K : BitVec 64) (t r q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = (z.1, z.2, ())) :
    (nbrTQRIR K t r q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSel (nbrTQR K (ρ.get t) (ρ.get r) (ρ.get q)) z).1,
        (nbrSel (nbrTQR K (ρ.get t) (ρ.get r) (ρ.get q)) z).2, ()) := by
  simp only [nbrTQRIR, nbrEndIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSel nbrTQR nbrOK nbrHalfR
  dsimp only
  split_ifs <;> rfl

/-! ## Either sign -/

/-- The ends `p` when they pass the neighbour test of either sign, `z` otherwise. -/
def nbrSelS (p z : Binary64 × Binary64) : Binary64 × Binary64 := if nbrOKS p.1 p.2 then p else z

theorem nbrSelS_enclX {p z : Binary64 × Binary64} {Y : ℝ} (hp : nbrOKS p.1 p.2 → EnclX p.1 p.2 Y)
    (hz : EnclX z.1 z.2 Y) : EnclX (nbrSelS p z).1 (nbrSelS p z).2 Y := by
  unfold nbrSelS
  split_ifs with h
  · exact hp h
  · exact hz

/-- The test on `hi` (variable 0) and `lo` (variable 1), which it returns, or `slow`. -/
def nbrEndSIR {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.eq (.or (.and (.iadd (.isub (.bits64 (v# 0)) (.bits64 (v# 1))) (.word 1#64))
      (.word 0xfffffffffffffffd#64))
      (.shr (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) 52)) (.word 0#64))
    (.tcons (v# 1) (.tcons (v# 0) .tnil)) slow

/-- The test alone: `lo` and `hi` are any two values in scope (`hi` variable 0, `lo` variable 1). -/
theorem nbrEndSIR_eval {Γ : List Ty} {slow : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64])}
    (lo hi : Binary64) (ρ : Env Γ) {z : Binary64 × Binary64}
    (hz : slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons hi (.cons lo ρ)) =
      (z.1, z.2, ())) :
    (nbrEndSIR slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons hi (.cons lo ρ)) =
      ((nbrSelS (lo, hi) z).1, (nbrSelS (lo, hi) z).2, ()) := by
  simp only [nbrEndSIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSelS nbrOKS
  dsimp only
  split_ifs <;> rfl

/-- The ends of `t + t·q` of either sign, `slow` in the context `[hi, lo, w, …]`. -/
def nbrTQSIR {Γ : List Ty} (K : BitVec 64) (t q : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "w" (nbrHalfIR K (.var t))
  (.let_ "lo" (.add64 (.var t.succ) (.fma64 (.var t.succ) (.var q.succ) (.neg64 (v# 0))))
  (.let_ "hi" (.add64 (.var t.succ.succ) (.fma64 (.var t.succ.succ) (.var q.succ.succ) (v# 1)))
    (nbrEndSIR slow)))

theorem nbrTQSIR_eval {Γ : List Ty} (K : BitVec 64) (t q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = (z.1, z.2, ())) :
    (nbrTQSIR K t q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSelS (nbrTQS K (ρ.get t) (ρ.get q)) z).1,
        (nbrSelS (nbrTQS K (ρ.get t) (ρ.get q)) z).2, ()) := by
  simp only [nbrTQSIR, nbrHalfIR, nbrEndSIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSelS nbrTQS nbrTQ nbrOKS nbrHalf
  dsimp only
  split_ifs <;> rfl

/-- The ends of `a + b` of either sign, `w` from the binade of `s`, `slow` in the context
`[hi, lo, w, …]`. -/
def nbrABIR {Γ : List Ty} (K : BitVec 64) (s a b : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "w" (nbrHalfIR K (.var s))
  (.let_ "lo" (.add64 (.var a.succ) (.sub64 (.var b.succ) (v# 0)))
  (.let_ "hi" (.add64 (.var a.succ.succ) (.add64 (.var b.succ.succ) (v# 1)))
    (nbrEndSIR slow)))

theorem nbrABIR_eval {Γ : List Ty} (K : BitVec 64) (s a b : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = (z.1, z.2, ())) :
    (nbrABIR K s a b slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSelS (nbrAB K (ρ.get s) (ρ.get a) (ρ.get b)) z).1,
        (nbrSelS (nbrAB K (ρ.get s) (ρ.get a) (ρ.get b)) z).2, ()) := by
  simp only [nbrABIR, nbrHalfIR, nbrEndSIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSelS nbrAB nbrOKS nbrHalf
  dsimp only
  split_ifs <;> rfl

end Mathri.F64
