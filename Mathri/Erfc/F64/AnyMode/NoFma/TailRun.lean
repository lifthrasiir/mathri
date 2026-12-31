/-
What the program of `Mathri.Erfc.ntFn` computes in the mode `m` on the middle range and at both ends.
-/
module

public import Mathri.Erfc.F64.AnyMode.NoFma.Tail
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (e64Fin e64FinIR_evalM)
open Mathri.Exp10m1 (hornerIR_evalM)

theorem ntFinIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (q : Binary64) (ρ : Env Γ) :
    ntFinIR.evalM m pool (.cons q ρ) = ntFin m q := by
  simp only [ntFinIR, ntFin, ntW, Exp.evalM, Env.get, decide_eq_true_eq,
    show (BitVec.ofNat 64 ntSub).toNat = ntSub from rfl]

theorem ntSubIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (ntSubIR Mathri.Erfc.F64.Data.words).evalM m pool
        (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = ntSubM m x := by
  unfold ntSubIR ntSubM c64BigM c64Comb c64U c64W c64Z c64Sh c64Sq c64J
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, c64CellIR_evalM, hornerIR_evalM,
    e64FinIR_evalM, ntFinIR_evalM]
  rfl

theorem ntFn_runM (g : Fn1D) (name : String) (m : Mode) (x : Binary64) :
    (ntFn g name).runM m x =
      if ntLo ≤ (absW x).toNat ∧ (absW x).toNat < wAlt then g.runM m x else ntM m x := by
  have window (u : BitVec 64) :
      (u - BitVec.ofNat 64 ntLo).toNat < (BitVec.ofNat 64 wAlt - BitVec.ofNat 64 ntLo).toNat ↔
        ntLo ≤ u.toNat ∧ u.toNat < wAlt := by
    rw [BitVec.toNat_sub, show (BitVec.ofNat 64 ntLo).toNat = ntLo from rfl,
      show (BitVec.ofNat 64 wAlt - BitVec.ofNat 64 ntLo).toNat = wAlt - ntLo from rfl]
    have := u.isLt
    unfold ntLo wAlt
    omega
  have hsub := ntSubIR_evalM m (fun w => ExecFloat.Binary.ofNatBits w) x
  unfold ntFn Fn1D.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, window]
  change (if ntLo ≤ (absW x).toNat ∧ (absW x).toNat < wAlt then _ else _) = _
  split
  · rfl
  next h =>
    have hone : ExecFloat.Binary.mul (f64w wOne64) (f64w wOne64) m = f64w wOne64 := by
      cases m <;> decide +kernel
    have hax := sp64_absW x
    have hw := sp64_bits x
    have hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := hw
    have hx := toNatBits_lt64 x
    unfold ntIR ntM
    simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, hsub, decide_eq_true_eq,
      BitVec.toNat_sub, show (BitVec.ofNat 64 wAlt).toNat = wAlt from rfl,
      show (BitVec.ofNat 64 wZero).toNat = wZero from rfl,
      show (BitVec.ofNat 64 (wZero - wAlt)).toNat = wZero - wAlt from rfl,
      show (BitVec.ofNat 64 (2 ^ 63 - wZero)).toNat = 2 ^ 63 - wZero from rfl,
      show (BitVec.ofNat 64 (2 ^ 63 + wAlt)).toNat = 2 ^ 63 + wAlt from rfl]
    unfold wAlt wZero ntLo at *
    split_ifs <;> first | rfl | exact hone | omega

end Mathri.Erfc
