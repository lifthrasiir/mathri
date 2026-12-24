/-
Positive-normal fast-path wrappers for the binary64 powers (`pow`, `powr`, `pown`): what the
wrappers of every accuracy (`P0.FastWrap`, `CR.FastWrap`, `IN.FastWrap`) share.

* On normal positive finite `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (plus `y ≠ 1` for `in`), the fast
  path runs `l64KerNIR nf L` directly on `(x, 1024)` (no shell branches, no `yOddD`/`yNotIntD`,
  no subnormal scaling), checks `|th| < 1020` (`p0`) or `|th| < 1021` (`cr`/`in`) in one integer
  compare, and finishes `e64Ker` + Ziv / scaling straight-line, with a positive-only interval
  decoder (`magPosIR64`) for `in`.
* Everything else falls through to a `.cold` call of the existing full shell (`powIR`, `powrIR`,
  `pownIR`, `powIRI`, `powrIRI`, `pownIRI`).
* Every wrapper is proved bit-for-bit equal in both `evalP` and `failsP` to its slow program, so
  all existing accuracy, rounding, exception, and TMD theorems transfer directly.

This module holds the fast-path tests with their meaning, the ranges they give, and the shells on
positive normal inputs.
-/
module

public import Mathri.Pow.F64.CR.FnEval
public import Mathri.Pow.F64.CR.FnN
public import Mathri.Pow.F64.FnN
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F64.Shell

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval wMinN w1024)
open Mathri.Exp2 (E64Words)

set_option exponentiation.threshold 2000
set_option maxRecDepth 16000

/-! ## Fast-path predicates -/

/-- `0x0010000000000000 ≤ ux < 0x7ff0000000000000` (positive normal finite `x`), `ux ≠ 1.0`,
and `0x3b90000000000000 ≤ ay < 0x43f0000000000000` (`2^-70 ≤ |y| < 2^64`). -/
def pq64FastW (ux ay : BitVec 64) : Bool :=
  decide ((((if decide ((ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat)
      then 0#64 else 1#64) |||
    (if decide ((ay - 0x3b90000000000000#64).toNat < (0x0860000000000000#64).toNat)
      then 0#64 else 1#64)) |||
    (if decide (ux = 0x3ff0000000000000#64) then 1#64 else 0#64)) = 0#64)

def pq64FastIR {Γ : List Ty} (ux ay : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub ux (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.isub ay (.word 0x3b90000000000000#64)) (.word 0x0860000000000000#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq ux (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- Same as `pq64FastW`, plus `uy ≠ 1.0` (for `pow_in` / `powr_in`). -/
def pq64FastInW (ux uy ay : BitVec 64) : Bool :=
  decide (((((if decide ((ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat)
      then 0#64 else 1#64) |||
    (if decide ((ay - 0x3b90000000000000#64).toNat < (0x0860000000000000#64).toNat)
      then 0#64 else 1#64)) |||
    (if decide (ux = 0x3ff0000000000000#64) then 1#64 else 0#64)) |||
    (if decide (uy = 0x3ff0000000000000#64) then 1#64 else 0#64)) = 0#64)

def pq64FastInIR {Γ : List Ty} (ux uy ay : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or (.or (.or
    (.ite (.ult (.isub ux (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.isub ay (.word 0x3b90000000000000#64)) (.word 0x0860000000000000#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq ux (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64)))
    (.ite (.eq uy (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- Fast test for `pown_p0`: positive finite `x` and `n ≠ 0`. -/
def pq64FastNP0W (ux n : BitVec 64) : Bool :=
  decide (((if decide ((ux - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then 0#64 else 1#64) |||
    (if decide (n = 0#64) then 1#64 else 0#64)) = 0#64)

def pq64FastNP0IR {Γ : List Ty} (ux n : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or
    (.ite (.ult (.isub ux (.word 1#64)) (.word 0x7fefffffffffffff#64)) (.word 0#64) (.word 1#64))
    (.ite (.eq n (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- Fast test for `pown_cr`: positive normal `x ≠ 1`, `0 < |n| ≤ 2^53`. -/
def pq64FastNCRW (ux n : BitVec 64) : Bool :=
  decide (((((if decide ((ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat)
      then 0#64 else 1#64) |||
    (if decide ((n + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat)
      then 0#64 else 1#64)) |||
    (if decide (ux = 0x3ff0000000000000#64) then 1#64 else 0#64)) |||
    (if decide (n = 0#64) then 1#64 else 0#64)) = 0#64)

def pq64FastNCRIR {Γ : List Ty} (ux n : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or (.or (.or
    (.ite (.ult (.isub ux (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.iadd n (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq ux (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64)))
    (.ite (.eq n (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- Fast test for `pown_in`: positive normal `x ≠ 1`, `0 < |n| ≤ 2^53`, `n ≠ 1`. -/
def pq64FastNInW (ux n : BitVec 64) : Bool :=
  decide ((((((if decide ((ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat)
      then 0#64 else 1#64) |||
    (if decide ((n + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat)
      then 0#64 else 1#64)) |||
    (if decide (ux = 0x3ff0000000000000#64) then 1#64 else 0#64)) |||
    (if decide (n = 0#64) then 1#64 else 0#64)) |||
    (if decide (n = 1#64) then 1#64 else 0#64)) = 0#64)

def pq64FastNInIR {Γ : List Ty} (ux n : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or (.or (.or (.or
    (.ite (.ult (.isub ux (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.iadd n (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq ux (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64)))
    (.ite (.eq n (.word 0#64)) (.word 1#64) (.word 0#64)))
    (.ite (.eq n (.word 1#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-! ## Predicate and range helpers -/

private theorem bv64_or_eq_zero {a b : BitVec 64} (h : (a ||| b) = 0#64) : a = 0#64 ∧ b = 0#64 := by
  constructor <;>
    (ext i
     have hi := congrArg (fun v => v[i]) h
     simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at hi
     simp [hi])

private theorem sub_lt_iff64 {u lo len : BitVec 64} (h : lo.toNat + len.toNat ≤ 2 ^ 64) :
    (u - lo).toNat < len.toNat ↔ lo.toNat ≤ u.toNat ∧ u.toNat < lo.toNat + len.toNat := by
  have hu := u.isLt
  rw [BitVec.toNat_sub]
  omega

theorem pq64FastW_spec {ux ay : BitVec 64} (h : pq64FastW ux ay = true) :
    0x0010000000000000 ≤ ux.toNat ∧ ux.toNat < 0x7ff0000000000000 ∧
      ux ≠ 0x3ff0000000000000#64 ∧
      0x3b90000000000000 ≤ ay.toNat ∧ ay.toNat < 0x43f0000000000000 := by
  unfold pq64FastW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h12, h3⟩ := bv64_or_eq_zero h
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h12
  have hx : (ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat := by
    by_contra hc
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
    exact absurd h1 (by decide)
  have hy : (ay - 0x3b90000000000000#64).toNat < (0x0860000000000000#64).toNat := by
    by_contra hc
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
    exact absurd h2 (by decide)
  have hne : ux ≠ 0x3ff0000000000000#64 := by
    intro heq; simp [heq] at h3
  have hx' := (sub_lt_iff64 (by norm_num [BitVec.toNat_ofNat])).1 hx
  have hy' := (sub_lt_iff64 (by norm_num [BitVec.toNat_ofNat])).1 hy
  simp only [show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl,
    show (0x3b90000000000000#64).toNat = 0x3b90000000000000 from rfl,
    show (0x0860000000000000#64).toNat = 0x0860000000000000 from rfl] at hx' hy'
  exact ⟨hx'.1, by omega, hne, hy'.1, by omega⟩

theorem pq64FastInW_spec {ux uy ay : BitVec 64} (h : pq64FastInW ux uy ay = true) :
    pq64FastW ux ay = true ∧ uy ≠ 0x3ff0000000000000#64 := by
  unfold pq64FastInW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h
  refine ⟨by unfold pq64FastW; rw [decide_eq_true_iff]; exact h1, ?_⟩
  intro heq; simp [heq] at h2

theorem pq64FastNP0W_spec {ux n : BitVec 64} (h : pq64FastNP0W ux n = true) :
    1 ≤ ux.toNat ∧ ux.toNat < 0x7ff0000000000000 ∧ n ≠ 0#64 := by
  unfold pq64FastNP0W at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h
  have hx : (ux - 1#64).toNat < (0x7fefffffffffffff#64).toNat := by
    by_contra hc
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
    exact absurd h1 (by decide)
  have hne : n ≠ 0#64 := by intro heq; simp [heq] at h2
  have hx' := (sub_lt_iff64 (by norm_num [BitVec.toNat_ofNat])).1 hx
  simp only [show (1#64).toNat = 1 from rfl,
    show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at hx'
  exact ⟨hx'.1, by omega, hne⟩

theorem pq64FastNCRW_spec {ux n : BitVec 64} (h : pq64FastNCRW ux n = true) :
    0x0010000000000000 ≤ ux.toNat ∧ ux.toNat < 0x7ff0000000000000 ∧
      ux ≠ 0x3ff0000000000000#64 ∧ pncSmall n = true ∧ n ≠ 0#64 := by
  unfold pq64FastNCRW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h123, h4⟩ := bv64_or_eq_zero h
  obtain ⟨h12, h3⟩ := bv64_or_eq_zero h123
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h12
  have hx : (ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat := by
    by_contra hc
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
    exact absurd h1 (by decide)
  have hn : pncSmall n = true := by
    unfold pncSmall; rw [decide_eq_true_iff]
    by_contra hc
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
    exact absurd h2 (by decide)
  have hne1 : ux ≠ 0x3ff0000000000000#64 := by intro heq; simp [heq] at h3
  have hne0 : n ≠ 0#64 := by intro heq; simp [heq] at h4
  have hx' := (sub_lt_iff64 (by norm_num [BitVec.toNat_ofNat])).1 hx
  simp only [show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl] at hx'
  exact ⟨hx'.1, by omega, hne1, hn, hne0⟩

theorem pq64FastNInW_spec {ux n : BitVec 64} (h : pq64FastNInW ux n = true) :
    pq64FastNCRW ux n = true ∧ n ≠ 1#64 := by
  unfold pq64FastNInW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h
  refine ⟨by unfold pq64FastNCRW; rw [decide_eq_true_iff]; exact h1, ?_⟩
  intro heq; simp [heq] at h2

private theorem abs_th_bounds {th : Binary64} {c : ℕ} (hc_lo : 2 ^ 52 ≤ c)
    (hc_hi : c < 0x7ff0000000000000)
    (h : (word64 th &&& 0x7fffffffffffffff#64).toNat < c) :
    Fin64 th ∧ |val th| < wordAbs c := by
  rw [ax_toNatD] at h
  have hf : Fin64 th := fin_of_magword (lt_trans h hc_hi)
  exact ⟨hf, (word_cmp hf hc_lo).1 h⟩

theorem th_lt_1020_spec {th : Binary64}
    (h : (word64 th &&& 0x7fffffffffffffff#64).toNat < (0x408fe00000000000#64).toNat) :
    decide (th < d64 w1024p) = true ∧ decide (d64 wM1075 < th) = true ∧
      decide (th < d64 wM1020) = false ∧ decide (th < d64 w1022) = true := by
  obtain ⟨fth, hth⟩ := abs_th_bounds (c := 0x408fe00000000000) (by norm_num) (by norm_num) h
  have hw : wordAbs 0x408fe00000000000 = 1020 := by unfold wordAbs; norm_num
  rw [hw] at hth
  have h1024p : Fin64 (d64 w1024p) ∧ val (d64 w1024p) = 1024 + 2 / 2 ^ 42 := by
    have := of_decodes (w := w1024p) (q := 1024 + 2 / 2 ^ 42) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hM1075 : Fin64 (d64 wM1075) ∧ val (d64 wM1075) = -1075 := by
    have := of_decodes (w := wM1075) (q := -1075) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hM1020 : Fin64 (d64 wM1020) ∧ val (d64 wM1020) = -1020 := by
    have := of_decodes (w := wM1020) (q := -1020) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h1022 : Fin64 (d64 w1022) ∧ val (d64 w1022) = 1022 := by
    have := of_decodes (w := w1022) (q := 1022) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨hl, hu⟩ := abs_lt.1 hth
  refine ⟨decide_eq_true_iff.2 ((lt_iff fth h1024p.1).2 (by rw [h1024p.2]; linarith)),
    decide_eq_true_iff.2 ((lt_iff hM1075.1 fth).2 (by rw [hM1075.2]; linarith)),
    decide_eq_false_iff_not.2 (fun hc => by
        have := (lt_iff fth hM1020.1).1 hc
        rw [hM1020.2] at this; linarith),
    decide_eq_true_iff.2 ((lt_iff fth h1022.1).2 (by rw [h1022.2]; linarith))⟩

theorem th_lt_1021_spec {th : Binary64}
    (h : (word64 th &&& 0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    decide (th < d64 w1025) = true ∧ decide (d64 wM1076 < th) = true ∧
      decide (d64 wM1021 < th) = true ∧ decide (th < d64 w1023) = true := by
  obtain ⟨fth, hth⟩ := abs_th_bounds (c := 0x408fe80000000000) (by norm_num) (by norm_num) h
  have hw : wordAbs 0x408fe80000000000 = 1021 := by unfold wordAbs; norm_num
  rw [hw] at hth
  have h1025 : Fin64 (d64 w1025) ∧ val (d64 w1025) = 1025 := by
    have := of_decodes (w := w1025) (q := 1025) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hM1076 : Fin64 (d64 wM1076) ∧ val (d64 wM1076) = -1076 := by
    have := of_decodes (w := wM1076) (q := -1076) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hM1021 : Fin64 (d64 wM1021) ∧ val (d64 wM1021) = -1021 := by
    have := of_decodes (w := wM1021) (q := -1021) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h1023 : Fin64 (d64 w1023) ∧ val (d64 w1023) = 1023 := by
    have := of_decodes (w := w1023) (q := 1023) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨hl, hu⟩ := abs_lt.1 hth
  refine ⟨decide_eq_true_iff.2 ((lt_iff fth h1025.1).2 (by rw [h1025.2]; linarith)),
    decide_eq_true_iff.2 ((lt_iff hM1076.1 fth).2 (by rw [hM1076.2]; linarith)),
    decide_eq_true_iff.2 ((lt_iff hM1021.1 fth).2 (by rw [hM1021.2]; linarith)),
    decide_eq_true_iff.2 ((lt_iff fth h1023.1).2 (by rw [h1023.2]; linarith))⟩

/-- `0 < |n| ≤ 2^53` implies `cvt64F n` has magnitude word in `[1.0, 2^64)` and `be ≥ 953`,
and `n ≠ 1` implies `word64 (cvt64F n) ≠ 1.0`. -/
theorem cvt64_small_words {n : BitVec 64} (hs : pncSmall n = true) (hne0 : n ≠ 0#64) :
    (word64 (cvt64F n) &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat ∧
      pcTiny (cvt64F n) = false ∧
      (n ≠ 1#64 → word64 (cvt64F n) ≠ 0x3ff0000000000000#64) := by
  have hle : |n.toInt| ≤ 2 ^ 53 := (pncSmall_iff n).1 hs
  obtain ⟨fy, vy⟩ := cvt64_small hle
  have hnz : n.toInt ≠ 0 := by
    intro h0; apply hne0
    exact BitVec.eq_of_toInt_eq (by simpa using h0)
  have hge1 : (1 : ℝ) ≤ |val (cvt64F n)| := by
    rw [vy]; have : (1 : ℤ) ≤ |n.toInt| := Int.one_le_abs hnz
    exact_mod_cast this
  have hlt64 : |val (cvt64F n)| < 2 ^ 64 := by
    rw [vy]; have : (|n.toInt| : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hle
    linarith only [this]
  have hbig : ExecFloat.Binary.toNatBits (cvt64F n) % 2 ^ 63 < 0x43f0000000000000 := by
    by_contra hc
    have hge : 0x43f0000000000000 ≤ ExecFloat.Binary.toNatBits (cvt64F n) % 2 ^ 63 := by omega
    have hw : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rcases eq_or_lt_of_le hge with he | hlt
    · have := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.1 he.symm
      rw [hw] at this; linarith
    · have := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.2 hlt
      rw [hw] at this; linarith
  have hge1w : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits (cvt64F n) % 2 ^ 63 := by
    by_contra hc
    have hlt : ExecFloat.Binary.toNatBits (cvt64F n) % 2 ^ 63 < 0x3ff0000000000000 := by omega
    have := (word_cmp fy (c := 0x3ff0000000000000) (by norm_num)).1 hlt
    have hw : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
    rw [hw] at this; linarith
  refine ⟨by rw [ax_toNatD]; exact hbig, ?_, ?_⟩
  · unfold pcTiny
    rw [decide_eq_false_iff_not, BitVec.toNat_and, BitVec.toNat_ushiftRight, ux_toNatD]
    have hlt := toNatBits_lt64 (cvt64F n)
    have : (2047#64).toNat = 2 ^ 11 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have : (953#64).toNat = 953 := rfl
    rw [this]; omega
  · intro hne1 heq
    have hval1 : val (cvt64F n) = 1 := by
      have hb : ExecFloat.Binary.toNatBits (cvt64F n) = 0x3ff0000000000000 := by
        have := congrArg BitVec.toNat heq; rw [ux_toNatD] at this; exact this
      have h1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (cvt64F n), hb]
      simpa using h1.2
    rw [vy] at hval1
    have h1 : n.toInt = 1 := by exact_mod_cast hval1
    apply hne1
    exact BitVec.eq_of_toInt_eq (by simpa using h1)

/-! ## Shell reductions on positive normal inputs -/

theorem ax_eq_ux {x : Binary64} (hpos : (word64 x).toNat < 2 ^ 63) :
    (word64 x &&& 0x7fffffffffffffff#64) = word64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [ax_toNatD, ux_toNatD] at *
  exact Nat.mod_eq_of_lt hpos

theorem powG_on_fast {magF : BitVec 64 → Binary64 → BitVec 64} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powG magF x y = ofW64 (magF (word64 x) y) := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hxneg : ¬ (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
    simp only [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  have hax_lt : (word64 x).toNat < (0x7ff0000000000000#64).toNat := hx2
  have hay_lt : (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
    simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
  unfold powG
  simp only [hax, hxne1, hxneg, hay_lt,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
      omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, BitVec.or_zero]

theorem powrG_on_fast {magF : BitVec 64 → Binary64 → BitVec 64} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powrG magF x y = ofW64 (magF (word64 x) y) := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  unfold powrG
  simp only [hax, hxne1,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x8000000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
      omega,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

theorem pownG_on_fast {magF : BitVec 64 → BitVec 64 → BitVec 64} {x : Binary64} {n : BitVec 64}
    (hx1 : 1 ≤ (word64 x).toNat) (hx2 : (word64 x).toNat < 0x7ff0000000000000) (hne0 : n ≠ 0#64) :
    pownG magF x n = ofW64 (magF (word64 x) n) := by
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hsx : (word64 x &&& 0x8000000000000000#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [sx_toNatD, ite_eq_left (show ExecFloat.Binary.toNatBits x < 2 ^ 63 by
      rw [← ux_toNatD]; omega)]
    rfl
  unfold pownG
  simp only [hax, hsx, hne0,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
      omega,
    decide_false, Bool.false_eq_true, ite_false, ite_self, BitVec.or_zero]

theorem pcTiny_false_of_ay {y : Binary64}
    (h : 0x3b90000000000000 ≤ (word64 y &&& 0x7fffffffffffffff#64).toNat) :
    pcTiny y = false := by
  unfold pcTiny
  rw [decide_eq_false_iff_not, BitVec.toNat_and, BitVec.toNat_ushiftRight, ux_toNatD]
  rw [ax_toNatD] at h
  have hlt := toNatBits_lt64 y
  rw [show (2047#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, show (953#64).toNat = 953 from rfl]
  omega

/-! ## Failures of the program pieces -/

theorem fw_pdMAIR_fails (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) (ρ : Env Γ) :
    (pdMAIR nf a b c).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (a.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
       b.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
       c.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  cases nf <;> simp [pdMAIR, Exp.failsP]

end Mathri.Pow
