/-
The binary64 `log_in` keeps its promise (`lnInFn_spec`), for any accurate path whose ends enclose
`log x` off `x = 1` (`LnInAccSpec`), with FMA or without:

- at `x = 1` the result is `[+0, +0]`;
- past the fast test its ends enclose `log x` (`lnInFast_encl`): `rh + l'`, with
  `l' = RN(l·LH + t)`, is within `60·2^-69·|log x|` of `log x` (`lnTail` and the rounding of
  `l'`), and `Mathri.Log2.l64InFast_encl` applies;
- otherwise the accurate path's ends do;
- the other inputs are `log2_in`'s (`Mathri.Log2.l64InShell_ends`).

The enclosure is strict (`Mathri.F64.EnclX`): `[+0, +0]` at `x = 1`, `Mathri.Log.log_strict`
elsewhere.
-/
module

public import Mathri.Log.F64.IN.Fn
import Mathri.Log.F64.Spec
import Mathri.Log.F64.CR.Acc
public import Mathri.Log2.F64.IN.Spec
import Mathri.F64.Err
import Mathri.F64.Word
public import Mathri.Log.Spec
import Mathri.Log2.F64.IN.Fast
import Mathri.Log.F64.NoFma.Core
import Mathri.Log.F64.IN.Strict
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What `log_in` needs of its accurate path: on the word of every finite positive `x` but `1`, a
finite `c` whose ends with the word of `c` enclose `log x`. -/
def LnInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x → val x ≠ 1 →
    Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) ∧
      Encl (endsSF (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).1
        (endsSF (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).2
        (Real.log (val x))

set_option maxRecDepth 8000 in
/-- The word of `1`. -/
private theorem word_one_iff {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 ↔ val x = 1 := by
  obtain ⟨f1, v1⟩ := Mathri.F64.wOne64_spec
  have hb1 : ExecFloat.Binary.toNatBits (d64 Mathri.F64.wOne64) = 0x3ff0000000000000 :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)
  have hs : ∀ y : Binary64, Fin64 y → 0 < val y → ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    intro y hy hp
    by_contra h; push Not at h
    have := (val_word_sign y hy).2.1 h; linarith only [this, hp]
  have hw := toNatBits_lt64 x
  constructor
  · intro h
    have hx1 : x = d64 Mathri.F64.wOne64 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← Mathri.F64.word64_toNat, h]; rfl
    rw [hx1, v1]
  · intro h
    have e1 := val_eq_wordVal hx (hs x hx hpos)
    have e2 := val_eq_wordVal f1 (hs _ f1 (by rw [v1]; norm_num))
    rw [hb1] at e2
    have hn : ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) 0x3ff0000000000000 with c | c | c
      · have := wordVal_lt c; linarith only [this, e1, e2, h, v1]
      · exact c
      · have := wordVal_lt c; linarith only [this, e1, e2, h, v1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hn]; rfl

/-- The fast path of `log_in` encloses `y·log 2` when its test passes, from a kernel `h + l` of
`log2`'s within `37·2^-69·|y|` of `y`. -/
private theorem lnInFast_encl {h l : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hrel : |val h + val l - y| ≤ 37 / 2 ^ 69 * |y|) (hlr : |val l| ≤ 1 / 2 ^ 12 * |y|)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074) (ca : Binary64)
    (ht : Mathri.Exp2.absF ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) *
        d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF ((lnHead h).1 - ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) +
        ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2)) :
    Encl (endsSF (lnInFast (lnHead h).1 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) ca).1
        (lnInFast (lnHead h).1 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) ca).2).1
      (endsSF (lnInFast (lnHead h).1 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) ca).1
        (lnInFast (lnHead h).1 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) ca).2).2
      (y * Real.log 2) := by
  have hf : lnInFast (lnHead h).1 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) ca =
      ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2, BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits ((lnHead h).1 - ((lnHead h).1 +
          ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) + ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2))) :=
    ite_eq_left ht
  rw [hf]
  obtain ⟨f1, f2, r1, r2, r3⟩ := lnTail fh hrel hlr hy hy1
  set q := lnHead h with hqd
  obtain ⟨fH, -, -, -, -, -⟩ := lnw64_spec
  set Y := y * Real.log 2 with hYd
  set A := |Y| with hA
  have hA0 : 0 ≤ A := abs_nonneg Y
  obtain ⟨hb1, hb0⟩ := ln_bounds (hy1.trans (by norm_num)) (.inr hy)
  have hYl : 1 / 2 ^ 55 ≤ A := by
    rcases hb0 with h0 | h0
    · exfalso
      have : (0 : ℝ) < Real.log 2 := Mathri.Real.log2_pos
      have : y = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · exact h
        · linarith only [h, this]
      rw [this, abs_zero] at hy; norm_num at hy
    · exact h0
  -- `l' = RN(l·LH + t)`
  set s := val l * val (d64 wLnH) + val q.2 with hsd
  have hs : |s| ≤ 102 / 100 / 2 ^ 12 * A := by
    have := abs_add_le (val l * val (d64 wLnH)) (val q.2)
    rw [hsd]; linarith only [this, r2, r3, hA0]
  have fl' : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) q.2) :=
    fma_fin fl fH f2 (Mathri.Log2.big64 (by linarith only [hs, hb1, hA0]))
  have el := roundAt_err s
  rw [← fma_val fl', Mathri.F64.u_val] at el
  have hη := Mathri.F64.η_le
  have hηA : η ≤ A / 2 ^ 145 := by linarith only [hη, hYl]
  have hel : |val (ExecFloat.Binary.fma l (d64 wLnH) q.2) - s| ≤ 17 / 2 ^ 69 * A := by
    have : 1 / 2 ^ 53 * |s| ≤ 1 / 2 ^ 53 * (102 / 100 / 2 ^ 12 * A) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith only [el, this, hηA, hA0]
  refine l64InFast_encl f1 fl' (K := 60 / 2 ^ 69) (by norm_num) ?_ ?_ hYl hb1 ht
  · have e : val q.1 + val (ExecFloat.Binary.fma l (d64 wLnH) q.2) - Y =
        (val q.1 + val l * val (d64 wLnH) + val q.2 - Y) +
          (val (ExecFloat.Binary.fma l (d64 wLnH) q.2) - s) := by rw [hsd]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [← hA]
    linarith only [r1, hel, hA0]
  · have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma l (d64 wLnH) q.2)) s
    rw [← hA]
    linarith only [this, hel, hs, hA0]

/-- **The fast path without FMA encloses `log x`**: `rh + d` within `117·2^-69·|log x|` and
`|d| ≤ 2^-11·|log x|` meet `log2_in`'s test (`l64InFast_encl`). -/
private theorem lnnInFast_encl {h l : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hrel : |val h + val l - y| ≤ 37 / 2 ^ 69 * |y|) (hlr : |val l| ≤ 1 / 2 ^ 12 * |y|)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074) (ca : Binary64)
    (ht : Mathri.Exp2.absF ((lnHeadD h l).1 + (lnHeadD h l).2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF ((lnHeadD h l).1 - ((lnHeadD h l).1 + (lnHeadD h l).2) + (lnHeadD h l).2)) :
    Encl (endsSF (lnInFast (lnHeadD h l).1 (lnHeadD h l).2 ca).1
        (lnInFast (lnHeadD h l).1 (lnHeadD h l).2 ca).2).1
      (endsSF (lnInFast (lnHeadD h l).1 (lnHeadD h l).2 ca).1
        (lnInFast (lnHeadD h l).1 (lnHeadD h l).2 ca).2).2
      (y * Real.log 2) := by
  have hf : lnInFast (lnHeadD h l).1 (lnHeadD h l).2 ca =
      ((lnHeadD h l).1 + (lnHeadD h l).2, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        ((lnHeadD h l).1 - ((lnHeadD h l).1 + (lnHeadD h l).2) + (lnHeadD h l).2))) :=
    ite_eq_left ht
  rw [hf]
  obtain ⟨f1, f2, E, hd, -⟩ := lnHeadD_spec fh fl hrel hlr hy hy1
  obtain ⟨hb1, hb0⟩ := ln_bounds (hy1.trans (by norm_num)) (.inr hy)
  have hΛ := Mathri.Real.log2_gt
  have hP : |y * Real.log 2| = |y| * Real.log 2 := by
    rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
  have hP1 : 6931 / 10000 * |y| ≤ |y| * Real.log 2 := by nlinarith only [hΛ, abs_nonneg y]
  have hYl : 1 / 2 ^ 55 ≤ |y * Real.log 2| := by
    rcases hb0 with h0 | h0
    · exfalso
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h, abs_zero] at hy; norm_num at hy
      · linarith only [h, Mathri.Real.log2_pos]
    · exact h0
  refine l64InFast_encl f1 f2 (K := 37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) (by norm_num) E
    ?_ hYl hb1 ht
  rw [hP]
  linarith only [hd, hP1, abs_nonneg y]

/-- The branches of the main path. -/
private theorem lnInMainF_one (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) {x : Binary64}
    (h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64) :
    lnInMainF nf W acc x = (d64 0, 0#64) :=
  ite_eq_left h

private theorem lnInMainF_nf (W : L64Words) (acc : BitVec 64 → Binary64) {x : Binary64}
    (h : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64) :
    lnInMainF true W acc x =
      lnInFast (lnHeadD (l64dKer W (l64Pre x).1 (l64Pre x).2.1).1
          (l64dKer W (l64Pre x).1 (l64Pre x).2.1).2).1
        (lnHeadD (l64dKer W (l64Pre x).1 (l64Pre x).2.1).1
          (l64dKer W (l64Pre x).1 (l64Pre x).2.1).2).2
        (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) :=
  (ite_eq_right h).trans (ite_eq_left rfl)

private theorem lnInMainF_fma (W : L64Words) (acc : BitVec 64 → Binary64) {x : Binary64}
    (h : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64) :
    lnInMainF false W acc x =
      lnInFast (lnHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).1
        (ExecFloat.Binary.fma (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 (d64 wLnH)
          (lnHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).2)
        (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) :=
  (ite_eq_right h).trans (ite_eq_right Bool.false_ne_true)

private theorem lnInFast_fail (h l ca : Binary64)
    (ht : ¬ Mathri.Exp2.absF (h + l) * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF (h - (h + l) + l)) :
    lnInFast h l ca = withBits ca :=
  ite_eq_right ht

/-- **The main path encloses `log x`.** -/
private theorem lnInMain_encl (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hacc : LnInAccSpec acc) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Encl (endsSF (lnInMainF nf W acc x).1 (lnInMainF nf W acc x).2).1
      (endsSF (lnInMainF nf W acc x).1 (lnInMainF nf W acc x).2).2 (Real.log (val x)) := by
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64
  · rw [lnInMainF_one nf W acc h1, endsSF_zero, (word_one_iff hx hpos).1 h1, Real.log_one]
    obtain ⟨f0, v0⟩ := Mathri.F64.zero64_spec
    have := encl_self f0
    rwa [v0] at this
  have hne : val x ≠ 1 := fun h => h1 ((word_one_iff hx hpos).2 h)
  cases nf
  · rw [lnInMainF_fma W acc h1]
    by_cases ht : Mathri.Exp2.absF ((lnHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).1 +
        ExecFloat.Binary.fma (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 (d64 wLnH)
          (lnHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF ((lnHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).1 -
        ((lnHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).1 +
          ExecFloat.Binary.fma (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 (d64 wLnH)
            (lnHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).2) +
        ExecFloat.Binary.fma (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 (d64 wLnH)
          (lnHead (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1).2)
    · obtain ⟨fh, fl, hrel, hlr, hy0⟩ := l64Main_spec hI hx hpos
      have hy : 1 / 2 ^ 54 ≤ |Real.logb 2 (val x)| := by
        rcases hy0 with h | h
        · exact absurd h (Real.logb_ne_zero_of_pos_of_ne_one one_lt_two hpos hne)
        · exact h
      rw [Mathri.Real.log_eq_logb2]
      exact lnInFast_encl fh fl hrel hlr hy (abs_logb2_le64 hx hpos) _ ht
    · rw [lnInFast_fail _ _ _ ht]
      exact (hacc x hx hpos hne).2
  · rw [lnInMainF_nf W acc h1]
    set r := l64dKer W (l64Pre x).1 (l64Pre x).2.1
    by_cases ht : Mathri.Exp2.absF ((lnHeadD r.1 r.2).1 + (lnHeadD r.1 r.2).2) *
        d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF ((lnHeadD r.1 r.2).1 -
          ((lnHeadD r.1 r.2).1 + (lnHeadD r.1 r.2).2) + (lnHeadD r.1 r.2).2)
    · obtain ⟨fh, fl, hrel, hlr, hy0⟩ := l64dMain_ok hI hx hpos
      have hy : 1 / 2 ^ 54 ≤ |Real.logb 2 (val x)| := by
        rcases hy0 with h | h
        · exact absurd h (Real.logb_ne_zero_of_pos_of_ne_one one_lt_two hpos hne)
        · exact h
      rw [Mathri.Real.log_eq_logb2]
      exact lnnInFast_encl fh fl hrel hlr hy (abs_logb2_le64 hx hpos) _ ht
    · rw [lnInFast_fail _ _ _ ht]
      exact (hacc x hx hpos hne).2

/-- **The main path encloses `log x` strictly**: `[+0, +0]` at `x = 1`. -/
private theorem lnInMain_enclX (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hacc : LnInAccSpec acc) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    EnclX (endsSF (lnInMainF nf W acc x).1 (lnInMainF nf W acc x).2).1
      (endsSF (lnInMainF nf W acc x).1 (lnInMainF nf W acc x).2).2 (Real.log (val x)) := by
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64
  · rw [lnInMainF_one nf W acc h1, endsSF_zero, (word_one_iff hx hpos).1 h1, Real.log_one]
    obtain ⟨f0, v0⟩ := Mathri.F64.zero64_spec
    have := enclX_self f0
    rwa [v0] at this
  exact log_strict hx (lnInMain_encl nf hI hacc hx hpos)
    ⟨hpos, fun h => h1 ((word_one_iff hx hpos).2 h)⟩

/-- `log_in` keeps its promise. -/
private theorem lnInF_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hacc : LnInAccSpec acc) : LogSpec64In (lnInF nf W acc) :=
  ⟨fun _ hx hpos => by
    rw [lnInF, l64InShell_pos _ hx hpos]; exact lnInMain_enclX nf hI hacc hx hpos, l64InShell_ends _⟩

/-- **`log_in` as a program keeps its promise.** -/
theorem lnInFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hir : AccIR64 acc accF) (hacc : LnInAccSpec accF) (name : String) :
    LogSpec64In (lnInFn nf W acc name).run := by
  have : (lnInFn nf W acc name).run = lnInF nf W accF := funext (lnInFn_run nf W hir name)
  rw [this]; exact lnInF_spec nf hI hacc

end Mathri.Log
