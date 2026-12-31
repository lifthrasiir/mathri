/-
A directed fast path on a word interval. A vector inside the interval uses the
vector kernel. Other vectors run the same scalar entry on each lane.
-/
module

public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- Use `fast` inside the interval and try `ends` elsewhere. A NaN from
`ends` requests the original program in round-to-nearest. -/
def IR.Fn1D.runWindow64 (f fast ends : IR.Fn1D) (lo hi : BitVec 64) (m : IR.Mode)
    (x : Binary64) : Binary64 :=
  if m = .nearest then f.run x
  else if alt64Cond hi x ∧ ¬alt64Cond lo x then fast.runM m x
  else if ExecFloat.Binary.isNaN (ends.runM m x) then f.run x else ends.runM m x

/-- The two kernels and their joint guarantee in all four modes. -/
structure Window64 where
  entry : AltMode64
  lo : BitVec 64
  bounds : lo.toNat < entry.bound.toNat ∧ entry.bound.toNat < 2^63
  ends : IR.Fn1D
  anyMode : ∀ m : IR.Mode, m.InC → entry.onRun
    (entry.impl.fn.runWindow64 entry.alt ends lo entry.bound m) entry.impl.acc
  theorem_ : String

end Mathri
