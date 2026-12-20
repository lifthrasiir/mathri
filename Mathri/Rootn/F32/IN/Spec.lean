/-
**`rootnf_in` encloses `x^(1/n)` strictly** (axiom `Mathri.TMD.rootnf_in_tmd`).

The core is that of `rootnf_cr` (`Mathri.Rootn.rtCore_specG`): `+0` and `+∞` below and above its
middle path, which give `[0, 2^-149]` and `[max, +∞]`, and on it `E` within `2^-40·R` of `R`. The
tail (`rfTailIn_spec`) encloses `R` or hands a word within `2^-38·R` of `R` to the decoding step
(`rfDecIn_spec`). The shell (`rootnfGI_dom`, `rootnfGI_ends`) does the rest.
-/
module

public import Mathri.Rootn.F32.IN.Shell
public import Mathri.Rootn.F32.CR.Core
public import Mathri.Pow.F32.CR.Spec
public import Mathri.Rootn.Spec
public import Mathri.Log2.F64.CR.AccSpec
import Mathri.Rootn.F32.IN.TailSpec
import Mathri.Rootn.F32.IN.Dec
import Mathri.Pow.F32.IN.Mag

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 Mathri.Pow Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2

set_option exponentiation.threshold 2000

/-- `n = 1`: `[|x|, |x|]`. -/
private theorem rfOne_in {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n = 1#64) :
    InN (ax ||| 0x80000000#32).toNat (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) := by
  have hb := toNatBits_ofW32 ax
  have hax : ax.toNat < 2 ^ 31 := by
    by_contra hc
    have := (F32.val_word_sign _ hxf).2.1 (by rw [hb]; omega)
    linarith only [this, hx0]
  have hfin : ax.toNat ≤ 0x7f7fffff := by
    have := F32.word_fin hxf
    rw [hb, Nat.mod_eq_of_lt hax] at this; omega
  have hor : (ax ||| 0x80000000#32).toNat = ax.toNat + 2 ^ 31 := by
    rw [BitVec.toNat_or, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
      Nat.or_two_pow_eq_add_of_lt hax]
  have h1 : ((1 : ℝ) / n.toInt) = 1 := by subst hn; norm_num
  rw [hor, h1, Real.rpow_one]
  exact ⟨ax.toNat, ax.toNat, hfin, .inr ⟨rfl, rfl⟩, F32.enclX_self hxf⟩

/-- **The interval magnitude** encloses `R = X^(1/n)`. -/
theorem rfMagIn_spec {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n ≠ 0) :
    InN (rfMagIn DL lg E ax n).toNat (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) := by
  have hR0 : 0 < F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) := Real.rpow_pos_of_pos hx0 _
  unfold rfMagIn
  by_cases h1 : n = 1#64
  · rw [ite_eq_left_of_eq_true _ _ (by simp [h1])]
    exact rfOne_in hxf hx0 h1
  rw [ite_eq_right_of_eq_false _ _ (by simpa using h1)]
  refine rtCore_specG hL hE hxf hx0 hn (fun m => InN (if decide (m.toNat < (0x80000000#32).toNat)
      then m else rfDecIn DL ax n (m &&& 0x7fffffff#32)).toNat
      (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt))) (fun h => ?_) (fun h => ?_)
    (fun e hEf hRlo hRhi hEb => ?_)
  · rw [ite_eq_left (by decide)]
    exact in_zero hR0 (lt_of_lt_of_le h (by norm_num))
  · rw [ite_eq_left (by decide)]
    rw [ovf32_eq] at h
    exact in_inf (lt_of_lt_of_le (by norm_num) h)
  · rcases rfTailIn_spec hEf hRlo hRhi hEb (ydOf n) ax with ⟨h1, h2⟩ | ⟨c, hc1, hc, hm, hlo, hhi⟩
    · rw [ite_eq_left (decide_eq_true (by rw [BitVec.toNat_ofNat]; omega))]
      exact h2
    · rw [ite_eq_right (by rw [decide_eq_true_eq, BitVec.toNat_ofNat]; omega)]
      have hmask : (rfTailIn e (ydOf n) ax &&& 0x7fffffff#32).toNat = c := by
        rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
        omega
      exact rfDecIn_spec hI hDL hLL hxf hx0 hn (by rw [hmask]; exact hc1) (by rw [hmask]; exact hc)
        (by rw [hmask]; exact hlo) (by rw [hmask]; exact hhi)

/-- **`rootnf_in` encloses `x^(1/n)` strictly** (axiom `Mathri.TMD.rootnf_in_tmd`). -/
theorem rootnf_inG {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) :
    RootnSpec32In (fun x n => ((rootnfGI (rfMagIn DL lg E) x n).1,
      (rootnfGI (rfMagIn DL lg E) x n).2.1)) :=
  ⟨fun _ _ hd => rootnfGI_dom _ (fun hn _ h1 h2 => rfMagIn_spec hL hE hI hDL hLL h1 h2 hn) hd,
    (rootnfGI_ends _).1, (rootnfGI_ends _).2⟩

end Mathri.Rootn
