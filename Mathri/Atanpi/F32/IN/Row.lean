/-
What the binary32 `atanpif_in` and the FMA-free `acospif_in` (`Mathri.Atanpi.F32.IN.WideFn`) share: the shell
around a binary64 kernel `y` and the neighbour test (`Mathri.F32.Nbr`), in round-to-nearest

    if lo ≤ word(|x|) < lo + len
      y = the kernel                             within 2^-48·|f(x)| of f(x)
      w = a little less than half a binary32 unit of y
      [(float)(y - w), (float)(y + w)] if they are adjacent in one binade, else slow(x)
    else slow(x)

(`rowInF32`, `rowInF32_encl`), and the sign of an odd function (`withSign_near`). The fast path rejects about one
input in `2^21` and needs no axiom.
-/
module

public import Mathri.Atan.F32.CR.Row.Spec
public import Mathri.Atanpi.Spec
public import Mathri.F32.NbrIR
public import Mathri.F32.DualIn
public import Mathri.IR.Cold
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf nbrF32 nbrSel32 nbrF32IR nbrF32IR_eval nbrSel32_enclX nbr_enclX32)
open Mathri.Atan.Row (abs32 mag64)

/-! ## The shell -/

/-- `24·2^52 + δ·2^53` for `δ = 3·2^-23`. -/
def wNbrRow : BitVec 64 := 0x01800000c0000000#64

/-- The model in round-to-nearest, around a kernel on the word of `|x|` and that of the binary64 of `x`. -/
def rowInF32 (lo len : BitVec 32) (K : BitVec 32 → BitVec 64 → Binary64)
    (slow : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat then
    nbrSel32 (nbrF32 wNbrRow (K (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)))) (slow x)
  else slow x

/-- The word of `|x|` in the range. -/
theorem row32_range (x : Binary32) {lo len : BitVec 32} (h : lo.toNat + len.toNat ≤ 2 ^ 31) :
    ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat ↔
      lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat := by
  have h' := F32.ax_toNat x
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.toNat_sub, h']
  omega

/-- The ends of a kernel within `2^-48` of a value of an ordinary size. -/
private theorem ends_encl {y : Binary64} {F : ℝ} (fy : Fin64 y) (h1 : 1 / 2 ^ 124 ≤ |F|) (h2 : |F| ≤ 4)
    (hy : |val y - F| ≤ 1 / 2 ^ 48 * |F|) (hn : F32.nbrOK32 (nbrF32 wNbrRow y).1 (nbrF32 wNbrRow y).2) :
    F32.EnclX (nbrF32 wNbrRow y).1 (nbrF32 wNbrRow y).2 F := by
  have t1 := abs_sub_abs_le_abs_sub (val y) F
  have t2 := abs_sub_abs_le_abs_sub F (val y)
  rw [abs_sub_comm F] at t2
  refine nbr_enclX32 (D := 3 * 2 ^ 30) (ε := 1 / 2 ^ 48 * (1 + 1 / 2 ^ 20)) (by decide) (by norm_num)
    (by norm_num) fy ?_ ?_ ?_ (by norm_num) hn
  · have : (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 2 ^ 125 := by
      rw [show (1 : ℝ) / 2 ^ 125 = 2 ^ (-125 : ℤ) by norm_num]
    refine this.trans ?_
    linarith only [t2, hy, h1]
  · have : (5 : ℝ) ≤ 3 * 2 ^ (126 : ℤ) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 126)
      linarith only [this]
    linarith only [this, t1, hy, h2]
  · linarith only [hy, t2, h1]

/-- **An input**: the kernel near `f` on the range, a slow path that encloses `f`. -/
theorem rowInF32_encl {lo len : BitVec 32} (hl : lo.toNat + len.toNat ≤ 2 ^ 31)
    {K : BitVec 32 → BitVec 64 → Binary64} {slow : Binary32 → Binary32 × Binary32} {x : Binary32} {f : ℝ}
    (hK : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat → ∃ y,
        K (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)) = y ∧ Fin64 y ∧ 1 / 2 ^ 124 ≤ |f| ∧
          |f| ≤ 4 ∧ |val y - f| ≤ 1 / 2 ^ 48 * |f|)
    (hs : F32.EnclX (slow x).1 (slow x).2 f) :
    F32.EnclX (rowInF32 lo len K slow x).1 (rowInF32 lo len K slow x).2 f := by
  unfold rowInF32
  split_ifs with h
  · rw [row32_range x hl] at h
    obtain ⟨y, e, fy, h1, h2, hy⟩ := hK h.1 h.2
    rw [e]
    exact nbrSel32_enclX (ends_encl fy h1 h2 hy) hs
  · exact hs

/-- Off the range the result is the slow path's. -/
theorem rowInF32_slow {lo len : BitVec 32} (hl : lo.toNat + len.toNat ≤ 2 ^ 31)
    (K : BitVec 32 → BitVec 64 → Binary64) (slow : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat)) : rowInF32 lo len K slow x = slow x := by
  unfold rowInF32
  rw [ite_eq_right fun hc => h ((row32_range x hl).1 hc)]

/-! ## The sign of an odd function -/

/-- The sign: a value near `g |x|`, `g` odd, with the sign of `x`, is as near `g x`. -/
theorem withSign_near {g : ℝ → ℝ} (hg : ∀ t, g (-t) = -g t) {ε : ℝ} (hε : ε ≤ 1 / 2) {x : Binary32}
    (hx : F32.Fin32 x) (hw : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) (h0 : 1 / 2 ^ 124 ≤ g |F32.val x|)
    {y : Binary64} (fy : Fin64 y) (hy : |val y - g (|F32.val x|)| ≤ ε * g |F32.val x|) :
    Fin64 (Atan.Row.withSign (Atan.Row.word64 (extF x)) y) ∧ |g (F32.val x)| = g |F32.val x| ∧
      |val (Atan.Row.withSign (Atan.Row.word64 (extF x)) y) - g (F32.val x)| ≤ ε * |g (F32.val x)| := by
  obtain ⟨-, -, hs⟩ := Atan.Row.word_ext hx rfl (by omega)
  have hW : (Atan.Row.word64 (extF x)).toNat = ExecFloat.Binary.toNatBits (extF x) := by
    rw [Atan.Row.word64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 _)
  have hsx := F32.val_word_sign x hx
  have hvA : g (F32.val x) = if ExecFloat.Binary.toNatBits (extF x) < 2 ^ 63 then
      g |F32.val x| else -(g |F32.val x|) := by
    split_ifs with h
    · rw [abs_of_nonneg (hsx.1 (hs.1 h))]
    · rw [abs_of_nonpos (hsx.2.1 (by have := mt hs.2 h; omega)), hg, neg_neg]
  clear hsx hs
  generalize g |F32.val x| = A at *
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) h0
  have hy' := mul_le_mul_of_nonneg_right hε hA.le
  have hy0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y := by
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -125)) ?_
    have := (abs_le.1 hy).1
    norm_num at this h0 ⊢
    linarith only [this, h0, hy']
  obtain ⟨fz, vz⟩ := Atan.Row.withSign_val fy hy0 (Atan.Row.word64 (extF x))
  rw [hW] at vz
  have eA : |g (F32.val x)| = A := by
    rw [hvA]; split_ifs <;> simp only [abs_neg, abs_of_pos hA]
  refine ⟨fz, eA, ?_⟩
  rw [eA, vz, hvA]
  split_ifs
  · exact hy
  · rw [show -val y - -A = -(val y - A) by ring, abs_neg]; exact hy

end Mathri.Atanpi
