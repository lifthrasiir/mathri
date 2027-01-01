/-
**The binary64 `trigamma` in the directed modes**: `anyFn` is NaN (undecided) or within an ulp (`anyF_good`), and a program of
round-to-nearest that tries it first keeps its promise in every mode (`tryN_spec`).
-/
module

public import Mathri.Special.Trigamma.Spec64
public import Mathri.Special.Trigamma.F64.AnyMode.Fn
public import Mathri.Special.Trigamma.F64.AnyMode.Row
public import Mathri.Promise.TryNaN
import Mathri.Special.Trigamma.F64.AnyMode.Eval
import Mathri.Special.Trigamma.F64.AnyMode.Main
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Digamma.F64.AnyMode (geOne)

set_option exponentiation.threshold 2000

/-- A directed mode. -/
abbrev Dir (m : Mode) : Prop := m = .down ∨ m = .up ∨ m = .towardZero

private theorem subW {a t c : BitVec 64} (htc : t.toNat ≤ c.toNat) :
    (a - t).toNat < (c - t).toNat ↔ t.toNat ≤ a.toNat ∧ a.toNat < c.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := c.isLt; have := t.isLt
  omega

private theorem wa1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa16 : wordAbs 0x4030000000000000 = 16 := by unfold wordAbs; norm_num
private theorem waLo : wordAbs 0x21f0000000000000 = 1 / 2 ^ 480 := by unfold wordAbs; norm_num

/-- The pair `H + L` of `v > 0`, corrected. -/
private theorem fix_end {m : Mode} (hm : Dir m) {H L : Binary64} (fH : Fin64 H) (fL : Fin64 L) {v : ℝ} (v0 : 1 / 2 ^ 12 ≤ v)
    (v1 : v ≤ 2 ^ 962) (hL : |val L| ≤ v / 2 ^ 20) (h : |val H + val L - v| ≤ 31 / 32 / 2 ^ 54 * v) :
    Fin64 (fixDD m H L) ∧ |val (fixDD m H L) - v| ≤ ulp v := by
  have vp : 0 < v := lt_of_lt_of_le (by positivity) v0
  have lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 13 := by
    rw [show (1 : ℝ) / 2 ^ 13 = 2 ^ (-13 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have up : (2 : ℝ) * 2 ^ 962 ≤ 2 ^ (1000 : ℤ) := by norm_num
  have av : |v| = v := abs_of_pos vp
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  have Hl : v / 2 ≤ val H := by linarith only [h1, l2, vp]
  have Hu : val H ≤ 2 * v := by linarith only [h2, l1, vp]
  have aH : |val H| = val H := abs_of_pos (by linarith only [Hl, vp])
  refine fixDD_faithful hm fH fL (by rw [aH]; exact lo.trans (by linarith only [Hl, v0])) (by rw [aH]; linarith only [Hu, v1, up])
    (by rw [aH]; linarith only [hL, Hl, vp]) (by rw [av]; exact lo.trans (by linarith only [v0])) (h.trans ?_)
  rw [av]; exact mul_le_mul_of_nonneg_right (by norm_num) vp.le

/-- **`anyFn` in the directed modes.** -/
theorem anyF_good {m : Mode} (hm : Dir m) {T : List (BitVec 64)} (hT : RowsAny T) (x : Binary64) :
    anyF m T x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      (Fin64 x ∧ 0 < val x ∧ Fin64 (anyF m T x) ∧ |val (anyF m T x) - psi1 (val x)| ≤ ulp (psi1 (val x))) := by
  unfold anyF
  by_cases c : (bits64 x - wLo).toNat < (wHi - wLo).toNat
  swap
  · rw [ite_eq_right c]; exact .inl rfl
  rw [ite_eq_left c]
  rw [subW (by decide), sp64_bits] at c
  change 0x21f0000000000000 ≤ _ ∧ _ < 0x4030000000000000 at c
  have hmod : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt (by omega)
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have xp : 0 ≤ val x := (val_word_sign x fx).1 (by omega)
  have g0 := word_ge fx (c := 0x21f0000000000000) (by norm_num) (by omega)
  have c16 := (word_cmp fx (c := 0x4030000000000000) (by norm_num)).1 (by omega)
  rw [waLo, abs_of_nonneg xp] at g0
  rw [wa16, abs_of_nonneg xp] at c16
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) g0
  have gi : geOne x = true ↔ 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    unfold geOne
    rw [decide_eq_true_eq, show (0x4010000000000000#64) = 0x8000000000000000#64 - 0x3ff0000000000000#64 by decide, subW (by decide), sp64_bits]
    exact Iff.rfl
  by_cases hg : geOne x = true
  · have g1 := word_ge fx (c := 0x3ff0000000000000) (by norm_num) (by rw [hmod]; exact not_lt.2 (gi.1 hg).1)
    rw [wa1, abs_of_nonneg xp] at g1
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sum_ge m hT fx g1 c16 hg
    have up : (2 : ℝ) ≤ 2 ^ 962 := le_self_pow₀ (by norm_num) (by norm_num)
    have r := fix_end hm s1 s2 s5 (s6.trans up) (by linarith only [s4, s5]) s3
    exact .inr ⟨fx, x0, r.1, r.2⟩
  · have c1 := (word_cmp fx (c := 0x3ff0000000000000) (by norm_num)).1 (by
      rw [hmod]; by_contra k; exact hg (gi.2 ⟨not_lt.1 k, by omega⟩))
    rw [wa1, abs_of_nonneg xp] at c1
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sum_lt m hT fx g0 c1 (by simpa using hg)
    have r := fix_end hm s1 s2 (by linarith only [s5]) s6 (by linarith only [s4, s5]) s3
    exact .inr ⟨fx, x0, r.1, r.2⟩

/-- **Behind `MATHRI_RM_TRY`**: a program of round-to-nearest that tries `anyFn` first keeps its promise in every mode. -/
theorem try_spec {f : Fn1D} {T : List (BitVec 64)} (hT : RowsAny T) (hf : TrigammaSpec64 f.run 0) (m : Mode) (hm : m.InC) :
    TrigammaSpec64 (Kind.runTry .f64 f (anyFn T) m) 0 := by
  have key : ∀ x, Kind.runTry .f64 f (anyFn T) m x = f.run x ∨
      (Fin64 x ∧ 0 < val x ∧ Close64 (Kind.runTry .f64 f (anyFn T) m x) (psi1 (val x)) 0) := by
    intro x
    have e : Kind.runTry .f64 f (anyFn T) m x =
        if m ≠ .nearest ∧ ExecFloat.Binary.isNaN ((anyFn T).runM m x) = false then (anyFn T).runM m x else f.run x := rfl
    rw [e]
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hu⟩ := h
    have er := anyFn_runM m T x
    rcases anyF_good (hm.resolve_left hn) hT x with c | ⟨c1, c2, c3, c4⟩
    · have c' : (anyFn T).runM m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := er.trans c
      have hu' : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = false := c' ▸ hu
      exact absurd hu' (by decide +kernel)
    · rw [← er] at c3 c4
      exact .inr ⟨c1, c2, .inl ⟨c3, by rw [zpow_zero, one_mul]; exact c4⟩⟩
  have off : ∀ {x}, (Fin64 x → val x ≤ 0) → Kind.runTry .f64 f (anyFn T) m x = f.run x := fun {x} h =>
    (key x).resolve_right fun g => absurd (h g.1) (not_le.2 g.2.1)
  have vz : val zero64 = 0 := by
    have := (of_decodes (w := 0) (q := 0) (by decide +kernel)).2; push_cast at this; exact this
  have vn : val Mathri.Special.Digamma.nzero64 = 0 := by
    have := (of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)).2; push_cast at this; exact this
  have i1 : ¬ Fin64 inf64 := by decide +kernel
  have i2 : ¬ Fin64 ninf64 := by decide +kernel
  obtain ⟨h1, e1, e2, e3, e4, e5, e6⟩ := hf
  refine ⟨fun x fx h0 => ?_, ?_, ?_, ?_, fun x fx h0 => ?_, ?_, fun x hx => ?_⟩
  · rcases key x with e | g
    · rw [e]; exact h1 x fx h0
    · exact g.2.2
  · rw [off (fun _ => vz.le)]; exact e1
  · rw [off (fun _ => vn.le)]; exact e2
  · rw [off (fun h => absurd h i1)]; exact e3
  · rw [off (fun _ => h0.le)]; exact e4 x fx h0
  · rw [off (fun h => absurd h i2)]; exact e5
  · rw [off (fun h => absurd h (nan_not_fin hx))]; exact e6 x hx

end Mathri.Special.Trigamma.F64.AnyMode
