/-
The binary64 `log10_in` keeps its promise (`lgInFn_spec`), for any accurate path whose ends enclose
`log10 x` off the powers of ten (`LgInAccSpec`), with FMA or without:

- at `x = 10^k` (`k = 0 … 22`, found by the table `lgPowT`), the result is `[k, k]` (`lgPow_hit`);
- past the fast test its ends enclose `log10 x` (`lgInFast_encl`, `lgnInFast_encl`), as `log_in`'s
  (`Mathri.Log.F64.IN.Spec`) with `log10 2` in place of `log 2`;
- otherwise the accurate path's ends do;
- the other inputs are `log2_in`'s (`Mathri.Log2.l64InShell_ends`).

The enclosure is strict (`Mathri.F64.EnclX`): `[k, k]` at `10^k`, and off the powers of ten the
axiom `Mathri.TMD.log10_in_tmd` keeps every binary64 away from `log10 x` (`log10_strict`).
-/
module

public import Mathri.Log10.F64.IN.Fn
public import Mathri.Log10.F64.IN.TMD
public import Mathri.Log2.F64.IN.Spec
public import Mathri.Log10.Spec
import Mathri.Log10.F64.Spec
import Mathri.Log10.F64.CR.Acc
import Mathri.Log10.F64.IN.AccOut

import Mathri.Log10.Real
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Log2.F64.IN.Fast
import Mathri.Log2.F64.NoFma.Kernel
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What `log10_in` needs of its accurate path: on the word of every finite positive `x` but the
powers of ten, a finite `c` whose ends with the word of `c` enclose `log10 x`. -/
def LgInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x → ExecFloat.Binary.toNatBits x ∉ Mathri.Log10.log10Pow →
    Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) ∧
      Encl (endsSF (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).1
        (endsSF (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).2
        (Real.logb 10 (val x))

/-! ## Strictness -/

/-- **An enclosure of `log10 x` is strict** on every finite `x > 0` but the powers of ten. -/
theorem log10_strict {lo hi : Binary64} {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (hp : ExecFloat.Binary.toNatBits x ∉ Mathri.Log10.log10Pow)
    (hE : Encl lo hi (Real.logb 10 (val x))) : EnclX lo hi (Real.logb 10 (val x)) := by
  have hax := Mathri.TMD.log10_in_tmd.1
  have hn : ∀ z : Binary64, Fin64 z → val z ≠ Real.logb 10 (val x) := fun z hz e => by
    by_cases hh : ExecFloat.Binary.toNatBits x = Mathri.TMD.log10InHardX
    · obtain ⟨-, h1, h2⟩ := Mathri.TMD.log10_in_tmd
      have hx' : x = ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardX := by
        rw [← hh, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [hx'] at e
      exact hard_ne h1 h2 z hz e
    · have := hax x hx hpos hp hh z hz
      rw [e, sub_self, abs_zero] at this
      exact absurd this (not_lt.2 (by unfold Mathri.TMD.log10B; positivity))
  refine enclX_of_ne hE hn ?_
  obtain ⟨f0, v0⟩ := Mathri.F64.zero64_spec
  rcases logb2_ge64 hx hpos with h0 | h0
  · exact absurd (by rw [v0, logb10_eq, h0, zero_mul]) (hn _ f0)
  · rw [logb10_eq, abs_mul, abs_of_pos lg2_pos, zpow_neg]
    have := lg2_gt
    have h1 : (1 : ℝ) / 2 ^ 53 * (30102 / 100000) ≤ |Real.logb 2 (val x)| * Real.logb 10 2 :=
      mul_le_mul h0 this.le (by norm_num) (abs_nonneg _)
    refine le_trans ?_ h1
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    norm_num

/-! ## The fast path -/

/-- The fast path of `log10_in` encloses `y·log 2` when its test passes, from a kernel `h + l` of
`log2`'s within `37·2^-69·|y|` of `y`. -/
private theorem lgInFast_encl {h l : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hrel : |val h + val l - y| ≤ 37 / 2 ^ 69 * |y|) (hlr : |val l| ≤ 1 / 2 ^ 12 * |y|)
    (hy : 1 / 2 ^ 53 ≤ |y|) (hy1 : |y| ≤ 1074) (ca : Binary64)
    (ht : Mathri.Exp2.absF ((lgHead h).1 + ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2) *
        d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF ((lgHead h).1 - ((lgHead h).1 + ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2) +
        ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2)) :
    Encl (endsSF (lnInFast (lgHead h).1 (ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2) ca).1
        (lnInFast (lgHead h).1 (ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2) ca).2).1
      (endsSF (lnInFast (lgHead h).1 (ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2) ca).1
        (lnInFast (lgHead h).1 (ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2) ca).2).2
      (y * Real.logb 10 2) := by
  have hf : lnInFast (lgHead h).1 (ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2) ca =
      ((lgHead h).1 + ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2, BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits ((lgHead h).1 - ((lgHead h).1 +
          ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2) + ExecFloat.Binary.fma l (d64 wLgH) (lgHead h).2))) :=
    ite_eq_left ht
  rw [hf]
  obtain ⟨f1, f2, r1, r2, r3⟩ := lgTail fh hrel hlr (le_trans (by norm_num) hy) hy1
  set q := lgHead h with hqd
  obtain ⟨fH, -, -, -, -, -, -⟩ := lgw64_spec
  set Y := y * Real.logb 10 2 with hYd
  set A := |Y| with hA
  have hA0 : 0 ≤ A := abs_nonneg Y
  obtain ⟨hb1, hb0⟩ := lg_bounds (hy1.trans (by norm_num)) (.inr hy)
  have hYl : 1 / 2 ^ 55 ≤ A := by
    rcases hb0 with h0 | h0
    · exfalso
      have : (0 : ℝ) < Real.logb 10 2 := Mathri.Log10.lg2_pos
      have : y = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · exact h
        · linarith only [h, this]
      rw [this, abs_zero] at hy; norm_num at hy
    · exact h0
  -- `l' = RN(l·LH + t)`
  set s := val l * val (d64 wLgH) + val q.2 with hsd
  have hs : |s| ≤ 102 / 100 / 2 ^ 12 * A := by
    have := abs_add_le (val l * val (d64 wLgH)) (val q.2)
    rw [hsd]; linarith only [this, r2, r3, hA0]
  have fl' : Fin64 (ExecFloat.Binary.fma l (d64 wLgH) q.2) :=
    fma_fin fl fH f2 (Mathri.Log2.big64 (by linarith only [hs, hb1, hA0]))
  have el := roundAt_err s
  rw [← fma_val fl', Mathri.F64.u_val] at el
  have hη := Mathri.F64.η_le
  have hηA : η ≤ A / 2 ^ 145 := by linarith only [hη, hYl]
  have hel : |val (ExecFloat.Binary.fma l (d64 wLgH) q.2) - s| ≤ 17 / 2 ^ 69 * A := by
    have : 1 / 2 ^ 53 * |s| ≤ 1 / 2 ^ 53 * (102 / 100 / 2 ^ 12 * A) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith only [el, this, hηA, hA0]
  refine l64InFast_encl f1 fl' (K := 60 / 2 ^ 69) (by norm_num) ?_ ?_ hYl hb1 ht
  · have e : val q.1 + val (ExecFloat.Binary.fma l (d64 wLgH) q.2) - Y =
        (val q.1 + val l * val (d64 wLgH) + val q.2 - Y) +
          (val (ExecFloat.Binary.fma l (d64 wLgH) q.2) - s) := by rw [hsd]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [← hA]
    linarith only [r1, hel, hA0]
  · have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma l (d64 wLgH) q.2)) s
    rw [← hA]
    linarith only [this, hel, hs, hA0]

/-- **The fast path without FMA encloses `log10 x`**: `rh + d` within `117·2^-69·|log10 x|` and
`|d| ≤ 2^-11·|log10 x|` meet `log2_in`'s test (`l64InFast_encl`). -/
private theorem lgnInFast_encl {h l : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hrel : |val h + val l - y| ≤ 37 / 2 ^ 69 * |y|) (hlr : |val l| ≤ 1 / 2 ^ 12 * |y|)
    (hy : 1 / 2 ^ 53 ≤ |y|) (hy1 : |y| ≤ 1074) (ca : Binary64)
    (ht : Mathri.Exp2.absF ((lgHeadD h l).1 + (lgHeadD h l).2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF ((lgHeadD h l).1 - ((lgHeadD h l).1 + (lgHeadD h l).2) + (lgHeadD h l).2)) :
    Encl (endsSF (lnInFast (lgHeadD h l).1 (lgHeadD h l).2 ca).1
        (lnInFast (lgHeadD h l).1 (lgHeadD h l).2 ca).2).1
      (endsSF (lnInFast (lgHeadD h l).1 (lgHeadD h l).2 ca).1
        (lnInFast (lgHeadD h l).1 (lgHeadD h l).2 ca).2).2
      (y * Real.logb 10 2) := by
  have hf : lnInFast (lgHeadD h l).1 (lgHeadD h l).2 ca =
      ((lgHeadD h l).1 + (lgHeadD h l).2, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        ((lgHeadD h l).1 - ((lgHeadD h l).1 + (lgHeadD h l).2) + (lgHeadD h l).2))) :=
    ite_eq_left ht
  rw [hf]
  obtain ⟨f1, f2, E, hd, -⟩ := lgHeadD_spec fh fl hrel hlr (le_trans (by norm_num) hy) hy1
  obtain ⟨hb1, hb0⟩ := lg_bounds (hy1.trans (by norm_num)) (.inr hy)
  have hΛ := Mathri.Log10.lg2_gt
  have hP : |y * Real.logb 10 2| = |y| * Real.logb 10 2 := by
    rw [abs_mul, abs_of_pos Mathri.Log10.lg2_pos]
  have hP1 : 30102 / 100000 * |y| ≤ |y| * Real.logb 10 2 := by nlinarith only [hΛ, abs_nonneg y]
  have hYl : 1 / 2 ^ 55 ≤ |y * Real.logb 10 2| := by
    rcases hb0 with h0 | h0
    · exfalso
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h, abs_zero] at hy; norm_num at hy
      · linarith only [h, Mathri.Log10.lg2_pos]
    · exact h0
  refine l64InFast_encl f1 f2 (K := 37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) (by norm_num) E
    ?_ hYl hb1 ht
  rw [hP]
  linarith only [hd, hP1, abs_nonneg y]

/-! ## The main path -/

private theorem lgInMainF_pow (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) {x : Binary64}
    (h : lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    lgInMainF nf W acc x = (ExecFloat.Binary.ofNatBits
      (lgPowK.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat, 0#64) :=
  ite_eq_left h

private theorem lgInMainF_nf (W : L64Words) (acc : BitVec 64 → Binary64) {x : Binary64}
    (h : ¬ lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    lgInMainF true W acc x =
      lnInFast (lgHeadD (l64dKer W (l64Pre x).1 (l64Pre x).2.1).1
          (l64dKer W (l64Pre x).1 (l64Pre x).2.1).2).1
        (lgHeadD (l64dKer W (l64Pre x).1 (l64Pre x).2.1).1
          (l64dKer W (l64Pre x).1 (l64Pre x).2.1).2).2
        (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) :=
  (ite_eq_right h).trans (ite_eq_left rfl)

private theorem lgInMainF_fma (W : L64Words) (acc : BitVec 64 → Binary64) {x : Binary64}
    (h : ¬ lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    lgInMainF false W acc x =
      lnInFast (lgHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).1
        (ExecFloat.Binary.fma (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 (d64 wLgH)
          (lgHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).2)
        (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) :=
  (ite_eq_right h).trans (ite_eq_right Bool.false_ne_true)

private theorem lnInFast_fail (h l ca : Binary64)
    (ht : ¬ Mathri.Exp2.absF (h + l) * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF (h - (h + l) + l)) :
    lnInFast h l ca = withBits ca :=
  ite_eq_right ht

/-- **The main path encloses `log10 x`** off the powers of ten. -/
private theorem lgInMain_encl (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hacc : LgInAccSpec acc) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h1 : ¬ lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    Encl (endsSF (lgInMainF nf W acc x).1 (lgInMainF nf W acc x).2).1
      (endsSF (lgInMainF nf W acc x).1 (lgInMainF nf W acc x).2).2 (Real.logb 10 (val x)) := by
  have hp := lgPow_miss h1
  have hy : 1 / 2 ^ 53 ≤ |Real.logb 2 (val x)| := by
    rcases logb2_ge64 hx hpos with h | h
    · exfalso
      have hv : val x = 1 := by
        rcases Real.logb_eq_zero.1 h with h | h | h | h | h | h <;> norm_num at h <;> linarith
      apply hp
      rw [word_one hx hpos hv]
      decide
    · exact h
  rw [logb10_eq]
  cases nf
  · rw [lgInMainF_fma W acc h1]
    by_cases ht : Mathri.Exp2.absF ((lgHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).1 +
        ExecFloat.Binary.fma (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 (d64 wLgH)
          (lgHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF ((lgHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).1 -
        ((lgHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).1 +
          ExecFloat.Binary.fma (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 (d64 wLgH)
            (lgHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).2) +
        ExecFloat.Binary.fma (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 (d64 wLgH)
          (lgHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).2)
    · obtain ⟨fh, fl, hrel, hlr, -⟩ := l64Main_spec hI hx hpos
      exact lgInFast_encl fh fl hrel hlr hy (abs_logb2_le64 hx hpos) _ ht
    · rw [lnInFast_fail _ _ _ ht, ← logb10_eq]
      exact (hacc x hx hpos hp).2
  · rw [lgInMainF_nf W acc h1]
    set r := l64dKer W (l64Pre x).1 (l64Pre x).2.1
    by_cases ht : Mathri.Exp2.absF ((lgHeadD r.1 r.2).1 + (lgHeadD r.1 r.2).2) *
        d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF ((lgHeadD r.1 r.2).1 -
          ((lgHeadD r.1 r.2).1 + (lgHeadD r.1 r.2).2) + (lgHeadD r.1 r.2).2)
    · obtain ⟨fh, fl, hrel, hlr, -⟩ := l64dMain_ok hI hx hpos
      exact lgnInFast_encl fh fl hrel hlr hy (abs_logb2_le64 hx hpos) _ ht
    · rw [lnInFast_fail _ _ _ ht, ← logb10_eq]
      exact (hacc x hx hpos hp).2

/-- **The main path encloses `log10 x` strictly**: `[k, k]` at `10^k`. -/
private theorem lgInMain_enclX (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hacc : LgInAccSpec acc) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    EnclX (endsSF (lgInMainF nf W acc x).1 (lgInMainF nf W acc x).2).1
      (endsSF (lgInMainF nf W acc x).1 (lgInMainF nf W acc x).2).2 (Real.logb 10 (val x)) := by
  by_cases h1 : lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  · rw [lgInMainF_pow nf W acc h1, endsSF_zero]
    obtain ⟨fk, vk⟩ := lgPow_hit hx hpos h1
    have := enclX_self fk
    rwa [vk] at this
  exact log10_strict hx hpos (lgPow_miss h1) (lgInMain_encl nf hI hacc hx hpos h1)

/-- `log10_in` keeps its promise. -/
private theorem lgInF_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hacc : LgInAccSpec acc) : Log10Spec64In (lgInF nf W acc) :=
  ⟨fun _ hx hpos => by
    rw [lgInF, l64InShell_pos _ hx hpos]; exact lgInMain_enclX nf hI hacc hx hpos, l64InShell_ends _⟩

/-- **`log10_in` as a program keeps its promise.** -/
theorem lgInFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hir : AccIR64 acc accF) (hacc : LgInAccSpec accF) (name : String) :
    Log10Spec64In (lgInFn nf W acc name).run := by
  have : (lgInFn nf W acc name).run = lgInF nf W accF := funext (lgInFn_run nf W hir name)
  rw [this]; exact lgInF_spec nf hI hacc

end Mathri.Log10
