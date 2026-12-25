/-
`a·b + c` for the kernels of the powers that run with FMA or without (`nf`): one rounding, or two (`ma`, `ma_err`).

Without FMA, `z·R + c` for an `R` with 9 bits after the point, as in the table of `Mathri.Pow.F64.Dd`, and a `c` of `0`
or `-1` is still exact where the FMA is: `z` splits into its high 26 bits and the rest, whose products with `R` are both
exact (`spR`, `spR_val`).
-/
module

public import Mathri.IR
public import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `a·b + c`: one FMA, or without it (`nf`) a product and a sum. -/
def ma (nf : Bool) (a b c : Binary64) : Binary64 := match nf with
  | false => ExecFloat.Binary.fma a b c
  | true => a * b + c

def maIR (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 := match nf with
  | false => .fma64 a b c
  | true => .add64 (.mul64 a b) c

theorem maIR_eval (nf : Bool) {pool : Nat → Binary32} {Γ : List Ty} (a b c : Exp Γ .f64) (ρ : Env Γ) :
    (maIR nf a b c).evalP pool ρ = ma nf (a.evalP pool ρ) (b.evalP pool ρ) (c.evalP pool ρ) := by
  cases nf <;> rfl

/-- What the rounding of the product adds. -/
noncomputable def xtr (nf : Bool) (t : ℝ) : ℝ := if nf then 1001 / 1000 / 9007199254740992 * t else 0

private theorem weaken300 {a z : ℝ} (h : |a| ≤ u * |z| + η) :
    |a| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 300 := by
  rw [u_eq] at h
  refine h.trans (add_le_add le_rfl ?_)
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `ma` with one rounding or two. -/
theorem ma_err' (nf : Bool) {a b c : Binary64} {A C : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hA : |val a * val b| ≤ A) (hC : |val c| ≤ C) (h : A + C ≤ 2 ^ 60) :
    Fin64 (ma nf a b c) ∧ |val (ma nf a b c) - (val a * val b + val c)| ≤
      1 / 9007199254740992 * |val a * val b + val c| + xtr nf |val a * val b| + 3 / 2 ^ 300 := by
  have m0 := abs_nonneg (val a * val b)
  have c0 := (abs_nonneg _).trans hC
  have big : (2 : ℝ) ^ 60 * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 60 * 4 = 2 ^ (62 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ab := abs_add_le (val a * val b) (val c)
  cases nf
  · have f := fma_fin fa fb fc (ab.trans (by linarith only [hA, hC, h, big]))
    have e := roundAt_err (val a * val b + val c)
    rw [← fma_val f] at e
    refine ⟨f, (weaken300 e).trans ?_⟩
    rw [xtr, ite_eq_right (by decide)]
    linarith only []
  · have f1 := mul_fin fa fb (hA.trans (by linarith only [h, c0, big]))
    have e1 := roundAt_err (val a * val b)
    rw [← mul_val f1] at e1
    have e1 := weaken300 e1
    have b1 := abs_le_of_sub e1
    have f2 := add_fin f1 fc ((abs_add_le _ _).trans (by linarith only [b1, hA, hC, h, c0, big]))
    have e2 := roundAt_err (val (a * b) + val c)
    rw [← add_val f2] at e2
    have e2 := weaken300 e2
    refine ⟨f2, ?_⟩
    have t := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
    rw [show val (a * b + c) - (val (a * b) + val c) + (val (a * b) - val a * val b) =
      val (a * b + c) - (val a * val b + val c) by ring] at t
    have q := abs_add_le (val (a * b) - val a * val b) (val a * val b + val c)
    rw [show val (a * b) - val a * val b + (val a * val b + val c) = val (a * b) + val c by ring] at q
    change |val (a * b + c) - _| ≤ _
    rw [xtr, ite_eq_left rfl]
    linarith only [t, q, e1, e2, m0]

theorem ma_err (nf : Bool) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (h : A * B + C ≤ 2 ^ 60) :
    Fin64 (ma nf a b c) ∧ |val (ma nf a b c) - (val a * val b + val c)| ≤
      1 / 9007199254740992 * |val a * val b + val c| + xtr nf |val a * val b| + 3 / 2 ^ 300 :=
  ma_err' nf fa fb fc (pm hA hB) hC h

/-! ## `z·R + c` -/

/-- `z` with its last 27 bits cleared. -/
def hi26 (z : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) &&& 0xfffffffff8000000#64).toNat

/-- `z·R + c`, without FMA for `nf`. -/
def spR (nf : Bool) (z R c : Binary64) : Binary64 := match nf with
  | false => ExecFloat.Binary.fma z R c
  | true => (hi26 z * R + c) + (z - hi26 z) * R

/-- On variables: `z` and `R` are used more than once. -/
def spRIR (nf : Bool) {Γ : List Ty} (z R : Var Γ .f64) (c : Exp Γ .f64) : Exp Γ .f64 := match nf with
  | false => .fma64 (.var z) (.var R) c
  | true => .add64 (.add64 (.mul64 (.ofBits64 (.and (.bits64 (.var z)) (.word 0xfffffffff8000000#64))) (.var R)) c)
      (.mul64 (.sub64 (.var z) (.ofBits64 (.and (.bits64 (.var z)) (.word 0xfffffffff8000000#64)))) (.var R))

theorem spRIR_eval (nf : Bool) {pool : Nat → Binary32} {Γ : List Ty} (z R : Var Γ .f64) (c : Exp Γ .f64) (ρ : Env Γ) :
    (spRIR nf z R c).evalP pool ρ = spR nf (ρ.get z) (ρ.get R) (c.evalP pool ρ) := by
  cases nf <;> rfl

/-- A mask of all bits from `k` on clears the last `k` bits. Proved bit by bit, not by `bv_decide`, whose native
evaluation is an axiom. -/
theorem and_mask {m : BitVec 64} {k : ℕ} (hm : ∀ i : Fin 64, m.getLsbD i = decide (k ≤ i.val)) (x : BitVec 64) :
    x &&& m = (x >>> k) <<< k := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, hm ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : k ≤ i
  · rw [show k + (i - k) = i by omega]; simp [h, hi]
  · simp [h, hi]

/-- With a program for `R`; `z` and `c` are variables. -/
def spLIR (nf : Bool) {Γ : List Ty} (R : Exp Γ .f64) (z c : Var Γ .f64) : Exp Γ .f64 := match nf with
  | false => .fma64 (.var z) R (.var c)
  | true => .let_ "R" R (spRIR true (.succ z) .zero (.var (.succ c)))

theorem spLIR_eval (nf : Bool) {pool : Nat → Binary32} {Γ : List Ty} (R : Exp Γ .f64) (z c : Var Γ .f64) (ρ : Env Γ) :
    (spLIR nf R z c).evalP pool ρ = spR nf (ρ.get z) (R.evalP pool ρ) (ρ.get c) := by
  cases nf <;> rfl

private theorem hi26_spec {z : Binary64} (fz : Fin64 z) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z|) :
    ∃ Mh Ml k : ℤ, |Mh| < 2 ^ 26 ∧ |Ml| < 2 ^ 27 ∧ -1074 ≤ k ∧ Fin64 (hi26 z) ∧
      val (hi26 z) = (Mh * 2 ^ 27 : ℤ) * 2 ^ k ∧ val z = (Mh * 2 ^ 27 + Ml : ℤ) * 2 ^ k ∧
      (2 : ℝ) ^ 52 * 2 ^ k ≤ |val z| := by
  have hbf := word_fin fz
  have hbl := toNatBits_lt64 z
  have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits z % 2 ^ 63 := by
    by_contra hc
    have := abs_val_lt_of_word (x := z) (by omega)
    linarith only [this, h]
  have ex : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits z) : Binary64) = z :=
    ExecFloat.Binary.ofNatBits_toNatBits z
  obtain ⟨b, hb⟩ : ∃ b, b = ExecFloat.Binary.toNatBits z := ⟨_, rfl⟩
  unfold hi26
  rw [← hb] at hbf hbl h52 ex ⊢
  have hm : (BitVec.ofNat 64 b &&& 0xfffffffff8000000#64).toNat = b - b % 2 ^ 27 := by
    have e : BitVec.ofNat 64 b &&& 0xfffffffff8000000#64 = (BitVec.ofNat 64 b >>> 27) <<< 27 := and_mask (by decide) _
    rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [hm]
  obtain ⟨s, E, F, hE0, hE, hF, e⟩ : ∃ (s : Bool) (E F : ℕ), 0 < E ∧ E < 2047 ∧ F < 2 ^ 52 ∧
      b = (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F := by
    refine ⟨decide (2 ^ 63 ≤ b), b % 2 ^ 63 / 2 ^ 52, b % 2 ^ 52, by omega, by omega, Nat.mod_lt _ (by norm_num), ?_⟩
    by_cases g : 2 ^ 63 ≤ b
    · rw [ite_eq_left (decide_eq_true g)]; omega
    · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact g)]; omega
  obtain ⟨f1, v1⟩ := val_ofNatBits_normal s E F hE0 hE hF
  obtain ⟨f2, v2⟩ := val_ofNatBits_normal s E (F - F % 2 ^ 27) hE0 hE (by omega)
  rw [show b - b % 2 ^ 27 = (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + (F - F % 2 ^ 27) by
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> omega]
  rw [e] at ex
  rw [ex] at v1
  have n1 : 2 ^ 52 + (F - F % 2 ^ 27) = (2 ^ 25 + F / 2 ^ 27) * 2 ^ 27 := by omega
  have n2 : 2 ^ 52 + F = (2 ^ 25 + F / 2 ^ 27) * 2 ^ 27 + F % 2 ^ 27 := by omega
  have m1 : 2 ^ 25 + F / 2 ^ 27 < 2 ^ 26 := by omega
  have m2 : F % 2 ^ 27 < 2 ^ 27 := Nat.mod_lt _ (by norm_num)
  rw [n1] at v2
  have a52 : (2 : ℝ) ^ 52 * 2 ^ ((E : ℤ) - 1075) ≤ |val z| := by
    rw [v1, mul_assoc, abs_mul, show |(if s then -1 else 1 : ℝ)| = 1 by cases s <;> norm_num, one_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) F]) (two_zpow_pos _).le
  rw [n2] at v1
  generalize 2 ^ 25 + F / 2 ^ 27 = A at *
  generalize F % 2 ^ 27 = B at *
  have m1' : (A : ℤ) < 2 ^ 26 := by exact_mod_cast m1
  have m2' : (B : ℤ) < 2 ^ 27 := by exact_mod_cast m2
  cases s
  · refine ⟨A, B, (E : ℤ) - 1075, by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact m1',
      by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact m2', by omega, f2, ?_, ?_, a52⟩
    · rw [v2]; simp only [Bool.false_eq_true, ite_false]; push_cast; ring
    · rw [v1]; simp only [Bool.false_eq_true, ite_false]; push_cast; ring
  · refine ⟨-A, -B, (E : ℤ) - 1075, by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact m1',
      by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact m2', by omega, f2, ?_, ?_, a52⟩
    · rw [v2]; simp only [ite_true]; push_cast; ring
    · rw [v1]; simp only [ite_true]; push_cast; ring

/-- **`z·R + c` without FMA** is exact where it is a binary64, `R` having 9 bits after the point. -/
theorem spR_val (nf : Bool) {z R c : Binary64} (fz : Fin64 z) (fR : Fin64 R) (fc : Fin64 c) {N C : ℤ}
    (hz : 1 / 2 ^ 60 ≤ |val z|) (hz2 : |val z| ≤ 2) (hR : val R = N / 2 ^ 9) (hN : |N| < 2 ^ 10) (hc : val c = C)
    (hC : C = 0 ∨ (|C| = 1 ∧ 1 / 2 ≤ |val z|)) (hg : OnGrid (val z * val R + val c)) :
    Fin64 (spR nf z R c) ∧ val (spR nf z R c) = val z * val R + val c := by
  have aC : |val c| ≤ 1 := by
    rw [hc, ← Int.cast_abs]
    rcases hC with h | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have aR : |val R| ≤ 2 := by
    rw [hR, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 9), div_le_iff₀ (by positivity), ← Int.cast_abs]
    exact_mod_cast (by omega : |N| ≤ 2 * 2 ^ 9)
  have az := pm hz2 aR
  have at' : |val z * val R + val c| ≤ 5 := (abs_add_le _ _).trans (by linarith only [az, aC])
  cases nf
  · have f := fma_fin fz fR fc (at'.trans (by norm_num))
    exact ⟨f, fma_exact f hg⟩
  obtain ⟨Mh, Ml, k, h1, h2, hk, fh, vh, vz, a52⟩ := hi26_spec fz (le_trans (by norm_num) hz)
  have p := two_zpow_pos k
  have kb : -115 ≤ k := by
    -- `|z| < 2^53·2^k`
    have b : |val z| ≤ 2 ^ 54 * 2 ^ k := by
      rw [vz, abs_mul, abs_of_pos p, ← Int.cast_abs]
      refine mul_le_mul_of_nonneg_right ?_ p.le
      have := (abs_add_le (Mh * 2 ^ 27) Ml).trans (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 27)]; omega : _ ≤ (2 : ℤ) ^ 54)
      exact_mod_cast this
    by_contra hc'
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ -116)
    have e : (2 : ℝ) ^ 54 * 2 ^ (-116 : ℤ) < 1 / 2 ^ 60 := by norm_num
    exact absurd hz (not_le.2 (b.trans_lt ((mul_le_mul_of_nonneg_left this (by positivity)).trans_lt e)))
  have z9 : (2 : ℝ) ^ (k - 9) = 2 ^ k / 2 ^ 9 := by rw [zpow_sub₀ (by norm_num)]; norm_cast
  have grid : ∀ {n j : ℤ}, |n| < 2 ^ 53 → -1000 ≤ j → OnGrid ((n : ℝ) * 2 ^ j) := fun h h' => onGrid_of_int _ _ h (by omega)
  -- `zl`
  have dl : val z - val (hi26 z) = (Ml : ℝ) * 2 ^ k := by rw [vz, vh]; push_cast; ring
  have hz' : |val (hi26 z)| ≤ 4 := by
    have a := abs_sub (val z) (val z - val (hi26 z))
    rw [sub_sub_cancel, dl, abs_mul, abs_of_pos p, ← Int.cast_abs] at a
    have b : ((|Ml| : ℤ) : ℝ) ≤ 2 ^ 27 := by exact_mod_cast h2.le
    have c := mul_le_mul_of_nonneg_right b p.le
    have d : (2 : ℝ) ^ 27 * 2 ^ k ≤ 2 ^ 52 * 2 ^ k := mul_le_mul_of_nonneg_right (by norm_num) p.le
    linarith only [a, c, d, a52, hz2]
  have big : (20 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    (by norm_num : (20 : ℝ) ≤ 2 ^ (5 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have fl := sub_fin fz fh ((abs_sub _ _).trans (by linarith only [hz2, hz', big]))
  have vl : val (z - hi26 z) = (Ml : ℝ) * 2 ^ k := by
    rw [sub_exact fl (by rw [dl]; exact grid (h2.trans (by norm_num)) (by omega)), dl]
  have al : |val (z - hi26 z)| ≤ 6 := by rw [vl, ← dl]; exact (abs_sub _ _).trans (by linarith only [hz2, hz'])
  have N1 : |N| ≤ 2 ^ 10 := hN.le
  -- the products
  have gh : val (hi26 z) * val R = ((Mh * N : ℤ) : ℝ) * 2 ^ (k + 18) := by
    rw [vh, hR, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (18 : ℤ) = 2 ^ 27 / 2 ^ 9 by norm_num]; push_cast; ring
  have b1 : |Mh * N| < 2 ^ 53 := by
    rw [abs_mul]
    calc |Mh| * |N| ≤ 2 ^ 26 * 2 ^ 10 := mul_le_mul h1.le N1 (abs_nonneg _) (by norm_num)
      _ < 2 ^ 53 := by norm_num
  have f1 := mul_fin fh fR ((pm hz' aR).trans (by linarith only [big]))
  have v1 : val (hi26 z * R) = val (hi26 z) * val R := by
    rw [mul_val f1, roundAt_of_onGrid (by rw [gh]; exact grid b1 (by omega))]
  have gl : val (z - hi26 z) * val R = ((Ml * N : ℤ) : ℝ) * 2 ^ (k - 9) := by
    rw [vl, hR, z9]; push_cast; ring
  have b2 : |Ml * N| < 2 ^ 53 := by
    rw [abs_mul]
    calc |Ml| * |N| ≤ 2 ^ 27 * 2 ^ 10 := mul_le_mul h2.le N1 (abs_nonneg _) (by norm_num)
      _ < 2 ^ 53 := by norm_num
  have f2 := mul_fin fl fR ((pm al aR).trans (by linarith only [big]))
  have v2 : val ((z - hi26 z) * R) = val (z - hi26 z) * val R := by
    rw [mul_val f2, roundAt_of_onGrid (by rw [gl]; exact grid b2 (by omega))]
  -- the sums
  have f3 := add_fin f1 fc ((abs_add_le _ _).trans (by rw [v1]; linarith only [pm hz' aR, aC, big]))
  have v3 : val (hi26 z * R + c) = val (hi26 z * R) + val c := by
    refine add_exact f3 ?_
    rw [v1]
    rcases hC with h | ⟨h, hz1⟩
    · rw [hc, h, Int.cast_zero, add_zero, gh]; exact grid b1 (by omega)
    · -- `k + 18 ≥ -36`
      have k2 : -54 ≤ k := by
        have b : |val z| < 2 ^ 53 * 2 ^ k := by
          rw [vz, abs_mul, abs_of_pos p, ← Int.cast_abs]
          refine mul_lt_mul_of_pos_right ?_ p
          have : |Mh * 2 ^ 27 + Ml| < 2 ^ 53 := by
            refine (abs_add_le _ _).trans_lt ?_
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 27)]; omega
          exact_mod_cast this
        by_contra hc'
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ -55)
        have e : (2 : ℝ) ^ 53 * 2 ^ (-55 : ℤ) < 1 / 2 := by norm_num
        exact absurd hz1 (not_le.2 (b.trans_le ((mul_le_mul_of_nonneg_left this (by positivity)).trans e.le)))
      have k3 : k ≤ -51 := by
        by_contra hc'
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (-50 : ℤ) ≤ k)
        have e : (2 : ℝ) < 2 ^ 52 * 2 ^ (-50 : ℤ) := by norm_num
        exact absurd hz2 (not_le.2 ((e.trans_le (mul_le_mul_of_nonneg_left this (by positivity))).trans_le a52))
      obtain ⟨t, ht⟩ : ∃ t : ℕ, -(k + 18) = t := ⟨(-(k + 18)).toNat, by omega⟩
      have tb : t ≤ 36 := by omega
      have e : (2 : ℝ) ^ t * 2 ^ (k + 18) = 1 := by
        rw [← zpow_natCast, ← ht, ← zpow_add₀ (by norm_num)]; norm_num
      rw [gh, hc, show ((Mh * N : ℤ) : ℝ) * 2 ^ (k + 18) + C = ((Mh * N + C * 2 ^ t : ℤ) : ℝ) * 2 ^ (k + 18) by
        push_cast; rw [add_mul, mul_assoc (C : ℝ), e, mul_one]]
      refine grid ?_ (by omega)
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul C, h, one_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ t)]
      have : (2 : ℤ) ^ t ≤ 2 ^ 36 := pow_le_pow_right₀ (by norm_num) tb
      have b1' : |Mh * N| ≤ 2 ^ 36 := by
        rw [abs_mul]
        calc |Mh| * |N| ≤ 2 ^ 26 * 2 ^ 10 := mul_le_mul h1.le N1 (abs_nonneg _) (by norm_num)
          _ = 2 ^ 36 := by norm_num
      linarith only [this, b1', show (2 : ℤ) ^ 36 + 2 ^ 36 < 2 ^ 53 by norm_num]
  have sum : val (hi26 z * R + c) + val ((z - hi26 z) * R) = val z * val R + val c := by
    rw [v3, v1, v2, vl, ← dl]; ring
  have f4 := add_fin f3 f2 (by rw [sum]; exact at'.trans (by linarith only [big]))
  refine ⟨f4, ?_⟩
  change val (hi26 z * R + c + (z - hi26 z) * R) = _
  rw [add_exact f4 (by rw [sum]; exact hg), sum]

end Mathri.Pow.F64
