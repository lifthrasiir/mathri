/-
The reductions of `pow`, `powr` (`powRed`) and `pown` (`pownRed`) for the fast paths of
`Mathri.Pow.F64.CR.FastRed`: `Mathri.Pow.F64.Dd.ddIn` on a positive normal `x ≠ 1`, with
`2^-70 ≤ |y| < 2^64`, or `y = n` for `0 < |n| ≤ 2^53`.
-/
module

public import Mathri.Pow.F64.CR.FastRed
public import Mathri.Pow.F64.CR.FastRow
public import Mathri.Pow.F64.CR.LnWrap
public import Mathri.Pow.F64.CR.LnWrapN
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F64.CR.DdRed
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd)
open Mathri.Pow.F64.Dd (ddIn ddTabOK ddIn_specR rOf rIR wK)

set_option exponentiation.threshold 2000

/-- `ddIn` on `[x, …]`, then `k` on `[ll, s0, r, i, u, ix, x, …]`. -/
def ddInIR (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    (k : Exp (.f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t) : Exp (.f64 :: Γ) t :=
  .note (.rem "log2 x = (s0 + ll) + log2(1 + r): z = 2^-k*x, r = z*R[i] - 1 (exact),") <|
  .note (.rem "s0 + ll = k - log2 R[i]") <|
  .let_ "ix" (.bits64 (v# 0))
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  (.let_ "i" (.shl (.and (.shr (v# 0) 44) (.word 255#64)) 2)
  (.let_ "r" (rIR nf T)
  (.let_ "s0" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.shr (v# 2) 52))) (.f64 wK))
      (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64))))))
  (.let_ "ll" (.ofBits64 (.table "" T (.trunc (.iadd (v# 2) (.word 2#64)))))
    k)))))

theorem ddInIR_eval (nf : Bool) (T : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty} {t : Ty}
    {k : Exp (.f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t} (x : Binary64) (ρ : Env Γ)
    {f : Binary64 → Binary64 → Binary64 → t.denote}
    (hk : ∀ ll s0 r i u ix, k.evalP pool
      (.cons ll (.cons s0 (.cons r (.cons i (.cons u (.cons ix (.cons x ρ))))))) = f r s0 ll) :
    (ddInIR nf T k).evalP pool (.cons x ρ) = f (rOf nf T x) (ddIn T x).2.1 (ddIn T x).2.2 := by
  cases nf <;>
  · simp only [ddInIR, Exp.evalP, Env.get, hk]
    rfl

theorem ne_one {x : Binary64} (fx : Fin64 x) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x)
    (h : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000) : val x ≠ 1 := by
  intro h1
  obtain ⟨a, b, -⟩ := pos_word fx hlo
  obtain ⟨w1, w2, w3⟩ := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
  have e : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
  rw [Nat.mod_eq_of_lt a, h1, abs_one, e] at w1 w3
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) 0x3ff0000000000000 with g | g | g
  · exact lt_irrefl _ (w1 g)
  · exact h g
  · exact lt_irrefl _ (w3 g)

private theorem ddIn_inL (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {x : Binary64} (fx : Fin64 x)
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) (hne : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000) :
    InL (Real.logb 2 (val x)) (rOf nf T x) (ddIn T x).2.1 (ddIn T x).2.2 :=
  inL_of_in (Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) (lt_of_lt_of_le (two_zpow_pos _) hlo)
    (ne_one fx hlo hne)) (ddIn_specR nf hT fx hlo)

/-! ## `pow` and `powr` -/

/-- The guard of `pow` on `[y, x]`. -/
def powG' : Exp [.f64, .f64] .bool :=
  pq64FastIR (.bits64 (v# 1)) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))

theorem powG'_eval (x y : Binary64) :
    powG'.evalP P0 (.cons y (.cons x .nil)) = pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) :=
  rfl

/-- What the guard of `pow` gives. -/
theorem powG'_dom {x y : Binary64} (h : powG'.evalP P0 (.cons y (.cons x .nil)) = true) :
    Fin64 x ∧ 0 < val x ∧ ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 ∧ Fin64 y ∧ val y ≠ 0 :=
  LnCR.pz_fdom (powG'_eval x y ▸ h)

/-- The normal `x ≠ 1` of the guard of `pow`. -/
theorem powG'_norm {x y : Binary64} (h : powG'.evalP P0 (.cons y (.cons x .nil)) = true) :
    Fin64 x ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val x ∧ Real.logb 2 (val x) ≠ 0 := by
  rw [powG'_eval] at h
  obtain ⟨-, -, hne, -, -⟩ := LnCR.pz_fdom h
  obtain ⟨hx1, hx2, -, -, -⟩ := pq64FastW_spec h
  obtain ⟨fx, -, hlo⟩ := LnCR.pz_x hx1 hx2
  exact ⟨fx, hlo, Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) (lt_of_lt_of_le (two_zpow_pos _) hlo)
    (ne_one fx hlo hne)⟩

def powRed (T : List (BitVec 64)) (nf : Bool := false) : Red .f64 where
  g := powG'
  red := .let_ "" (v# 1) (ddInIR nf T (.tcons (v# 7) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
  gF := rfl
  redF := by cases nf <;> rfl

theorem powRed_ok {T : List (BitVec 64)} (hT : ddTabOK T = true) (nf : Bool := false) :
    (powRed T nf).OK fun x y => val y * Real.logb 2 (val x) := by
  intro x y h
  change powG'.evalP P0 (.cons y (.cons x .nil)) = true at h
  unfold powRed
  rw [powG'_eval] at h
  obtain ⟨-, -, hne, fy, -⟩ := LnCR.pz_fdom h
  obtain ⟨hx1, hx2, -, hy1, hy2⟩ := pq64FastW_spec h
  obtain ⟨fx, -, hlo⟩ := LnCR.pz_x hx1 hx2
  rw [ax_toNatD] at hy1 hy2
  simp only [Exp.evalP, Env.get]
  rw [ddInIR_eval nf T x _ (f := fun r s0 ll => (y, r, s0, ll, ())) (fun _ _ _ _ _ _ => rfl)]
  refine ⟨Real.logb 2 (val x), ddIn_inL nf hT fx hlo hne, fy, ?_, ?_, ?_⟩
  · have e : wordAbs 0x3b90000000000000 = 1 / 2 ^ 70 := by unfold wordAbs; norm_num
    rw [← e]
    obtain ⟨-, w2, w3⟩ := word_cmp fy (c := 0x3b90000000000000) (by norm_num)
    rcases Nat.lt_or_eq_of_le hy1 with h | h
    · exact (w3 h).le
    · exact (w2 h.symm).ge
  · have e : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rw [← e]; exact ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hy2).le
  · rw [sub_self, abs_zero]; positivity

/-- `2^X` is the power. -/
theorem powRed_X {x y : Binary64} (hx : 0 < val x) :
    (2 : ℝ) ^ (val y * Real.logb 2 (val x)) = powR (val x) (val y) := (pd_rpow hx).symm

/-! ## `pown` -/

/-- The guard of `pown` on `[n, x]`. -/
def pownG' : Exp [.u64, .f64] .bool := pq64FastNCRIR (.bits64 (v# 1)) (v# 0)

theorem pownG'_eval (x : Binary64) (n : BitVec 64) :
    pownG'.evalP P0 (.cons n (.cons x .nil)) = pq64FastNCRW (word64 x) n := rfl

theorem pownG'_dom {x : Binary64} {n : BitVec 64} (h : pownG'.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 x ∧ 0 < val x ∧ n ≠ 0#64 := by
  obtain ⟨hx1, hx2, -, -, hn0⟩ := LnCR.fastN_spec (pownG'_eval x n ▸ h)
  obtain ⟨fx, hpos, -⟩ := LnCR.pz_x hx1 hx2
  exact ⟨fx, hpos, hn0⟩

theorem pownG'_norm {x : Binary64} {n : BitVec 64} (h : pownG'.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 x ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val x := by
  obtain ⟨hx1, hx2, -, -, -⟩ := LnCR.fastN_spec (pownG'_eval x n ▸ h)
  obtain ⟨fx, -, hlo⟩ := LnCR.pz_x hx1 hx2
  exact ⟨fx, hlo⟩

/-- What the guard of `pown` gives the reductions. -/
theorem pownG'_red {T : List (BitVec 64)} (hT : ddTabOK T = true) {x : Binary64} {n : BitVec 64}
    (h : pownG'.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 (cvt64F n) ∧ Real.logb 2 (val x) ≠ 0 ∧ (∀ nf, Dd.In (val x) (rOf nf T x) (ddIn T x).2.1 (ddIn T x).2.2) ∧
      1 ≤ |val (cvt64F n)| ∧ |val (cvt64F n)| ≤ 2 ^ 53 ∧ val (cvt64F n) = n.toInt := by
  rw [pownG'_eval] at h
  obtain ⟨hx1, hx2, hs, hne, hn0⟩ := LnCR.fastN_spec h
  obtain ⟨fx, -, hlo⟩ := LnCR.pz_x hx1 hx2
  have hle : |n.toInt| ≤ 2 ^ 53 := (pncSmall_iff n).1 hs
  obtain ⟨fy, vy⟩ := cvt64_small hle
  have hn1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs fun h => hn0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hn2 : |(n.toInt : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hle
  have hne' : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 := fun h => hne (by
    show BitVec.ofNat 64 _ = _; rw [h])
  exact ⟨fy, Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) (lt_of_lt_of_le (two_zpow_pos _) hlo)
    (ne_one fx hlo hne'), fun nf => ddIn_specR nf hT fx hlo, by rw [vy]; exact hn1, by rw [vy]; exact hn2, vy⟩

/-- `pownG'` without `n ≠ 0`. -/
def pownGz : Exp [.u64, .f64] .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub (.bits64 (v# 1)) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.iadd (v# 0) (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq (.bits64 (v# 1)) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

theorem pownGz_of {x : Binary64} {n : BitVec 64} (h : pownGz.evalP P0 (.cons n (.cons x .nil)) = true)
    (hn : n ≠ 0#64) : pownG'.evalP P0 (.cons n (.cons x .nil)) = true := by
  have e : (if decide (n = 0#64) then 1#64 else 0#64 : BitVec 64) = 0#64 :=
    ite_eq_right (by rw [decide_eq_true_iff]; exact hn)
  refine decide_eq_true ?_
  refine (congrArg₂ (· ||| ·) (of_decide_eq_true h) e).trans ?_
  change (0#64 ||| 0#64 : BitVec 64) = 0#64
  decide

def pownRed (T : List (BitVec 64)) (nf : Bool := false) : Red .u64 where
  g := pownG'
  red := .let_ "y" (.cvt64 (v# 0)) (.let_ "" (v# 2)
    (ddInIR nf T (.tcons (v# 7) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))
  gF := rfl
  redF := by cases nf <;> rfl

theorem pownRed_ok {T : List (BitVec 64)} (hT : ddTabOK T = true) (nf : Bool := false) :
    (pownRed T nf).OK fun x n => n.toInt * Real.logb 2 (val x) := by
  intro x n h
  obtain ⟨fy, hX, H, n1, n2, vy⟩ := pownG'_red hT h
  unfold pownRed
  simp only [Exp.evalP, Env.get]
  rw [ddInIR_eval nf T x _ (f := fun r s0 ll => (cvt64F n, r, s0, ll, ())) (fun _ _ _ _ _ _ => rfl)]
  refine ⟨_, inL_of_in hX (H nf), fy, le_trans (by norm_num) n1, n2.trans (by norm_num), ?_⟩
  rw [vy, sub_self, abs_zero]; positivity

theorem pownRed_X {x : Binary64} {n : BitVec 64} (hx : 0 < val x) :
    (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (val x)) = val x ^ n.toInt := by
  have h : (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (val x)) = powR (val x) n.toInt := (pd_rpow hx).symm
  exact h.trans (powR_int _ _)

end Mathri.Pow.F64.Fs
