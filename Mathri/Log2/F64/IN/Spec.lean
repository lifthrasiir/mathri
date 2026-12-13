/-
The binary64 `log2_in` keeps its promise (`l64InFn_spec`), for any accurate path whose ends
enclose `log2 x` off the powers of two (`L64InAccSpec`), with FMA or without:

- on a power of two the result is exact and both ends are it (`Mathri.Log2.l64Pow2_spec`);
- past the fast path's test its ends enclose `log2 x` (`Mathri.Log2.l64InFast_encl`);
- otherwise the accurate path's ends do;
- the other inputs give `cr`'s results at both ends (`Mathri.Log2.l64Shell_ends`).
-/
module

import Mathri.Log2.F64.IN.Fast
public import Mathri.Log2.F64.IN.Exact
public import Mathri.Log2.Spec
import Mathri.F64.Bits
import Mathri.F64.Sign
public import Mathri.Log2.F64.Kernel
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What `log2_in` needs of its accurate path: on the word of every finite positive `x` that is no
power of two, a finite `c` whose ends with the word of `c` enclose `log2 x`. -/
def L64InAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x → (∀ n : ℤ, val x ≠ (2 : ℝ) ^ n) →
    Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) ∧
      Encl (endsSF (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).1
        (endsSF (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).2
        (Real.logb 2 (val x))

/-- The branches of the main path. -/
private theorem l64InMainF_pow2 (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) {x : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) &&& wFrac64).toNat < (1#64).toNat) :
    l64InMainF nf W acc x = (l64Pow2 (l64Pre x).1 (l64Pre x).2.1, 0#64) :=
  ite_eq_left h

private theorem l64InMainF_nf (W : L64Words) (acc : BitVec 64 → Binary64) {x : Binary64}
    (h : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) &&& wFrac64).toNat <
      (1#64).toNat) :
    l64InMainF true W acc x =
      withBits (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) :=
  (ite_eq_right h).trans (ite_eq_left rfl)

private theorem l64InMainF_fma (W : L64Words) (acc : BitVec 64 → Binary64) {x : Binary64}
    (h : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) &&& wFrac64).toNat <
      (1#64).toNat) :
    l64InMainF false W acc x = l64InFast W (l64Pre x).1 (l64Pre x).2.1
      (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) :=
  (ite_eq_right h).trans (ite_eq_right Bool.false_ne_true)

private theorem l64InFast_pass (W : L64Words) (x' a ca : Binary64)
    (h : Mathri.Exp2.absF ((l64Ker W x' a).1 + (l64Ker W x' a).2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF ((l64Ker W x' a).1 - ((l64Ker W x' a).1 + (l64Ker W x' a).2) + (l64Ker W x' a).2)) :
    l64InFast W x' a ca = ((l64Ker W x' a).1 + (l64Ker W x' a).2, BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits ((l64Ker W x' a).1 - ((l64Ker W x' a).1 + (l64Ker W x' a).2) +
        (l64Ker W x' a).2))) :=
  ite_eq_left h

private theorem l64InFast_fail (W : L64Words) (x' a ca : Binary64)
    (h : ¬ Mathri.Exp2.absF ((l64Ker W x' a).1 + (l64Ker W x' a).2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF ((l64Ker W x' a).1 - ((l64Ker W x' a).1 + (l64Ker W x' a).2) + (l64Ker W x' a).2)) :
    l64InFast W x' a ca = withBits ca :=
  ite_eq_right h

/-- **The main path encloses `log2 x`.** -/
private theorem l64InMain_encl (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hacc : L64InAccSpec acc) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Encl (endsSF (l64InMainF nf W acc x).1 (l64InMainF nf W acc x).2).1
      (endsSF (l64InMainF nf W acc x).1 (l64InMainF nf W acc x).2).2 (Real.logb 2 (val x)) := by
  by_cases h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) &&& wFrac64).toNat <
      (1#64).toNat
  · rw [l64InMainF_pow2 nf W acc h1, endsSF_zero]
    obtain ⟨fc, vc⟩ := l64Pow2_spec hx hpos h1
    rw [← vc]; exact encl_self fc
  have hp2 := l64_notPow2 hx hpos h1
  cases nf
  · rw [l64InMainF_fma W acc h1]
    by_cases ht : Mathri.Exp2.absF ((l64Ker W (l64Pre x).1 (l64Pre x).2.1).1 +
        (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF ((l64Ker W (l64Pre x).1 (l64Pre x).2.1).1 -
        ((l64Ker W (l64Pre x).1 (l64Pre x).2.1).1 + (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2) +
        (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2)
    · rw [l64InFast_pass W _ _ _ ht]
      obtain ⟨fh, fl, e1, e2, e3⟩ := l64Main_spec hI hx hpos
      have hY0 : Real.logb 2 (val x) ≠ 0 :=
        Real.logb_ne_zero_of_pos_of_ne_one one_lt_two hpos (by simpa using hp2 0)
      have hY : 1 / 2 ^ 55 ≤ |Real.logb 2 (val x)| := by
        rcases e3 with h | h
        · exact absurd h hY0
        · exact le_trans (by norm_num) h
      have hY1 : |Real.logb 2 (val x)| ≤ 1100 := (abs_logb2_le64 hx hpos).trans (by norm_num)
      exact l64InFast_encl fh fl (K := 37 / 2 ^ 69) (by norm_num) e1
        (e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hY hY1 ht
    · rw [l64InFast_fail W _ _ _ ht]
      exact (hacc x hx hpos hp2).2
  · rw [l64InMainF_nf W acc h1]
    exact (hacc x hx hpos hp2).2

/-- The shell on a finite positive input: the ends of the main path. -/
theorem l64InShell_pos (main : Binary64 → Binary64 × BitVec 64) {x : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) : l64InShell main x = endsSF (main x).1 (main x).2 := by
  have ht := (l64Test _ (toNatBits_lt64 x)).2 (word_pos64 hx hpos)
  unfold l64InShell; rw [ite_eq_left ht]

set_option maxRecDepth 8000 in
/-- **The shell**: the special inputs, for any main path. -/
theorem l64InShell_ends (main : Binary64 → Binary64 × BitVec 64) :
    Log2SpecEnds64In (l64InShell main) := by
  have key : ∀ x : Binary64,
      ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat < (0x7fefffffffffffff#64).toNat →
      l64InShell main x = (l64Shell id x, l64Shell id x) := by
    intro x h; unfold l64InShell; rw [ite_eq_right h]; rfl
  have hpw : ∀ x : Binary64,
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat < (0x7fefffffffffffff#64).toNat →
      Fin64 x ∧ 0 < val x := by
    intro x h
    obtain ⟨w1, w2⟩ := (l64Test _ (toNatBits_lt64 x)).1 h
    have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
    obtain ⟨s1, -, s3, -⟩ := val_word_sign x hf
    exact ⟨hf, lt_of_le_of_ne (s1 (by omega)) (s3 (by omega)).symm⟩
  obtain ⟨E1, E2, E3, E4, E5⟩ := l64Shell_ends id
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    rw [key x (fun h => (hpw x h).2.ne' h0), E1 x hx h0]
  · intro x hx hn
    rw [key x (fun h => absurd (hpw x h).2 (not_lt.2 hn.le))]
    exact ⟨E2 x hx hn, E2 x hx hn⟩
  · intro x hn
    have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hn
      exact Bool.false_ne_true (this.symm.trans hf)
    rw [key x (fun h => hnf (hpw x h).1)]
    exact ⟨E3 x hn, E3 x hn⟩
  · rw [key inf64 (by unfold inf64; decide), E4]
  · rw [key ninf64 (by unfold ninf64; decide)]
    exact ⟨E5, E5⟩

/-- `log2_in` keeps its promise. -/
private theorem l64InF_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hacc : L64InAccSpec acc) : Log2Spec64In (l64InF nf W acc) :=
  ⟨fun _ hx hpos => by
    rw [l64InF, l64InShell_pos _ hx hpos]; exact l64InMain_encl nf hI hacc hx hpos, l64InShell_ends _⟩

/-- **`log2_in` as a program keeps its promise.** -/
theorem l64InFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hir : AccIR64 acc accF) (hacc : L64InAccSpec accF) (name : String) :
    Log2Spec64In (l64InFn nf W acc name).run := by
  have : (l64InFn nf W acc name).run = l64InF nf W accF := funext (l64InFn_run nf W hir name)
  rw [this]; exact l64InF_spec nf hI hacc

end Mathri.Log2
