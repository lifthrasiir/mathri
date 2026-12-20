/-
**`rootnf` correctly rounded** (axiom `Mathri.TMD.rootnf_tmd`).

For finite `X = |x| > 0` and `n ≠ 0`, with `R = X^(1/n)` (`rfMag_spec`):

* the core runs on `yd = 1/(double)n`, where `X^yd = R·q`, `|q - 1| ≤ 2^-42` (`yd_rel`), so `E` is
  within `2^-40·R` of `R` on the middle path; below and above it `|n| = 1`, `R = X^yd`, which
  rounds to `+0` or `+∞` (for `|n| ≥ 2`, `R ∈ [2^-75, 2^75]` keeps the core on its middle path);
* the tail (`Mathri.Rootn.rtTail_spec`) gives `RN(R)`, or `c` with `RN(p) = c` for `p` just below
  `R`, which the decoding step resolves (`rtDec_spec`):
  - `|n| ≥ 2^32`: `R` is within `2^-25.2` of `1`, which it rounds to;
  - otherwise `R` is at least `R/2^100` from the midpoint `M` above `c` (the axiom; beyond its range
    `R < 2^-151 < M` or `R > 2^128 > M` by far), so `d = log2 X - n·log2 M = n·(log2 R - log2 M)`
    is at least `2^-100` in magnitude (`Mathri.Rootn.log_sep`), with `|n·log2 M| ≤ 2000`
    (`Mathri.Rootn.log_near`): the comparison (`Mathri.Rootn.rtCmp_spec`) tells the side of `M`,
    and `Mathri.Rootn.bracket` gives `RN(R)` on each side.
-/
module

public import Mathri.Rootn.F32.CR.Dec
public import Mathri.Rootn.F32.Shell
public import Mathri.Pow.F32.CR.Spec
public import Mathri.Rootn.Spec
import Mathri.Rootn.F32.CR.TMD
import Mathri.Rootn.F32.P0.Mag
import Mathri.Pow.F32.Kernel
import Mathri.Pow.F32.CR.Far
import Mathri.Log2.F32.Spec
import Mathri.F64.Cvt
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathri.Log2.F64.CR.AccKernel

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 Mathri.Pow Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-- **The magnitude**: `RN(R)` below `2^31`. -/
theorem rfMag_spec {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n ≠ 0) :
    (rfMag DL lg E ax n).toNat < 2 ^ 31 ∧
      RN32 (ofW32 (rfMag DL lg E ax n)) (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) := by
  have hcore := rtCore_spec hL hE hxf hx0 hn
  unfold rfMag
  dsimp only at hcore ⊢
  generalize pwMag lg E rtTail ax (ydOf n) = m at hcore ⊢
  rcases hcore with ⟨hm, h⟩ | ⟨c, p, hc, hm, hcp, hp1, hp2, -⟩
  · rw [ite_eq_left (decide_eq_true (by rw [BitVec.toNat_ofNat]; omega))]
    exact ⟨hm, h⟩
  · rw [ite_eq_right (by rw [decide_eq_true_eq, BitVec.toNat_ofNat]; omega)]
    have hmask : (m &&& 0x7fffffff#32).toNat = c := by
      rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    exact rtDec_spec hI hDL hLL hxf hx0 hn (by rw [hmask]; exact hc) (by rw [hmask]; exact hcp)
      hp1 hp2

/-- **`rootnf` correctly rounded** (axiom `Mathri.TMD.rootnf_tmd`). -/
theorem rootnf_crG {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) :
    RootnSpec32CR (rootnfGN (rfMag DL lg E)) := by
  refine ⟨fun x n hd => ?_, rootnfGN_ends _⟩
  refine (rootnfGN_dom _ (fun z r => r ≠ 0 ∧ RN32 z r)
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, rn32_neg hm h.1 h.2⟩)
    (fun hn ax h1 h2 => ?_) hd).2
  obtain ⟨hm, hc⟩ := rfMag_spec hL hE hI hDL hLL h1 h2 hn
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

end Mathri.Rootn
