/-
The table of the first stage of the correctly rounded binary64 exponentials: `2^(j/512)`, `j < 512`,
as a binary64 `t` and the relative rest `tr`, interleaved. The word of `t` is stored with `j·2^43`
taken off, so that for `n = 512·k + j` in the low bits of a word `v`,

    word + (v <<< 43)  =  bits(t) + k·2^52,   the word of  2^k·t,

with no separate extraction of `k` (`quickT_spec`). `quickTabOK` is the kernel's check of the table
(`quickTab_spec`): `t·(1 + tr)` is within `2^-74` of `2^(j/512)`, relatively.
-/
module

public import Mathri.Exp2.F64.P0.Table
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 6000

/-- The word of the entry `j`: the stored one with `j·2^43` put back. -/
def quickW (T : List (BitVec 64)) (j : ℕ) : BitVec 64 := T.getD (2 * j) 0 + BitVec.ofNat 64 (j * 2 ^ 43)

/-- The entry `j`. -/
def quickH (T : List (BitVec 64)) (j : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (quickW T j).toNat

/-- `⌊x·2^80⌋`: the powers of the check are then those of natural numbers, which the kernel computes
quickly. -/
def quickN (x : ℚ) : ℕ := ((x.num * (2 : ℤ) ^ 80) / (x.den : ℤ)).toNat

private theorem quickN_eq {x : ℚ} (hx : 0 ≤ x) : (truncQ x 80 : ℝ) = (quickN x : ℝ) / 2 ^ 80 := by
  have h0 : 0 ≤ (x.num * (2 : ℤ) ^ 80) / (x.den : ℤ) :=
    Int.ediv_nonneg (mul_nonneg (Rat.num_nonneg.2 hx) (by positivity)) (by positivity)
  unfold truncQ quickN
  generalize (x.num * (2 : ℤ) ^ 80) / (x.den : ℤ) = z at h0 ⊢
  have hz : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg h0
  rw [hz]; push_cast; rfl

private theorem pow_le_of_nat {a e k j : ℕ} (he : 0 < e) (h : a ^ k ≤ 2 ^ j * e ^ k) :
    ((a : ℝ) / e) ^ k ≤ 2 ^ j := by
  have he' : (0 : ℝ) < (e : ℝ) ^ k := by positivity
  have h' : (a : ℝ) ^ k ≤ 2 ^ j * (e : ℝ) ^ k := by exact_mod_cast h
  rw [div_pow]; exact (div_le_iff₀ he').2 h'

private theorem le_pow_of_nat {a e k j : ℕ} (he : 0 < e) (h : 2 ^ j * e ^ k ≤ a ^ k) :
    (2 : ℝ) ^ j ≤ ((a : ℝ) / e) ^ k := by
  have he' : (0 : ℝ) < (e : ℝ) ^ k := by positivity
  have h' : 2 ^ j * (e : ℝ) ^ k ≤ (a : ℝ) ^ k := by exact_mod_cast h
  rw [div_pow]; exact (le_div_iff₀ he').2 h'

/-- The check of an entry `h`, `r`, for `2^(j/512)`. -/
def quickEntryOK (h r : Binary64) (j : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? h, ExecFloat.Binary.toRat? r with
  | some h, some r =>
      let n := quickN (h * (1 + r))
      decide (1 ≤ h) && decide (h ≤ 1998 / 1000) && decide (|r| ≤ 1 / 2 ^ 53) &&
      decide ((n * (2 ^ 75 - 1)) ^ 512 ≤ 2 ^ j * (2 ^ 155) ^ 512) &&
      decide (2 ^ j * (2 ^ 155) ^ 512 ≤ ((n + 1) * (2 ^ 75 + 1)) ^ 512)
  | _, _ => false

/-- `f a b j` for the pairs `(a, b)` of an interleaved table, numbered from `j`: one walk down the
list, where a lookup of each entry would walk to it every time. -/
def pairsAll (f : BitVec 64 → BitVec 64 → ℕ → Bool) : List (BitVec 64) → ℕ → Bool
  | a :: b :: T, j => f a b j && pairsAll f T (j + 1)
  | _, _ => true

theorem pairsAll_get {f : BitVec 64 → BitVec 64 → ℕ → Bool} : ∀ (i : ℕ) {T : List (BitVec 64)} {s : ℕ},
    pairsAll f T s = true → 2 * i + 1 < T.length →
      f (T.getD (2 * i) 0) (T.getD (2 * i + 1) 0) (s + i) = true
  | _, [], _, _, hi => absurd hi (by simp)
  | _, [_], _, _, hi => absurd hi (by simp)
  | 0, a :: b :: T, s, h, _ => by
    simp only [pairsAll, Bool.and_eq_true] at h
    exact h.1
  | i + 1, a :: b :: T, s, h, hi => by
    simp only [pairsAll, Bool.and_eq_true] at h
    have := pairsAll_get i h.2 (by simp only [List.length_cons] at hi; omega)
    rw [show s + (i + 1) = s + 1 + i by omega, show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
      show 2 * i + 1 + 1 + 1 = (2 * i + 1) + 1 + 1 by omega]
    simpa only [List.getD_cons_succ] using this

/-- The kernel's check of the table. -/
def quickTabOK (T : List (BitVec 64)) : Bool :=
  T.length == 1024 && pairsAll (fun a b j => quickEntryOK
    (ExecFloat.Binary.ofNatBits (a + BitVec.ofNat 64 (j * 2 ^ 43)).toNat)
    (ExecFloat.Binary.ofNatBits b.toNat) j) T 0

private theorem quickEntry_spec {h r : Binary64} {j : ℕ} (hj' : quickEntryOK h r j = true) :
    Fin64 h ∧ Fin64 r ∧ 1 ≤ val h ∧ val h ≤ 1998 / 1000 ∧ |val r| ≤ 1 / 2 ^ 53 ∧
      |val h * (1 + val r) - (2 : ℝ) ^ ((j : ℝ) / 512)| ≤ val h * (1 + val r) / 2 ^ 74 := by
  unfold quickEntryOK at hj'
  generalize hv : ExecFloat.Binary.toRat? h = o at hj'
  generalize hw : ExecFloat.Binary.toRat? r = o' at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some a =>
  cases o' with
  | none => exact absurd hj' (by simp)
  | some b =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hj'
    have hf : Fin64 (h) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (h)) hv
    have hf' : Fin64 (r) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some
        (value := ExecFloat.Binary.toModel (r)) hw
    have hval : val (h) = a := ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    have hval' : val (r) = b := ExecFloat.Binary.toReal_of_toRat?_eq_some hw
    rw [hval, hval']
    have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) ≤ 1998 / 1000 := by
      have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
    have h3' : |(b : ℝ)| ≤ 1 / 2 ^ 53 := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    have hv1 : (1 / 2 : ℝ) ≤ (a : ℝ) * (1 + b) := by
      have := (abs_le.1 h3').1
      nlinarith only [h1', this]
    obtain ⟨hq1, hq2⟩ := truncQ_bounds (x := a * (1 + b)) (k := 80)
    push_cast at hq1 hq2
    have hN : (truncQ (a * (1 + b)) 80 : ℝ) = (quickN (a * (1 + b)) : ℝ) / 2 ^ 80 :=
      quickN_eq (by
        have : (0 : ℝ) ≤ ((a * (1 + b) : ℚ) : ℝ) := by push_cast; linarith only [hv1]
        exact_mod_cast this)
    generalize quickN (a * (1 + b)) = n at h4 h5 hN
    have h4' : ((truncQ (a * (1 + b)) 80 : ℝ) * (1 - 1 / 2 ^ 75)) ^ 512 ≤ 2 ^ j := by
      have e : (n : ℝ) / 2 ^ 80 * (1 - 1 / 2 ^ 75) =
          ((n * (2 ^ 75 - 1) : ℕ) : ℝ) / ((2 ^ 155 : ℕ) : ℝ) := by push_cast; ring
      rw [hN, e]; exact pow_le_of_nat (by positivity) h4
    have h5' : (2 : ℝ) ^ j ≤
        (((truncQ (a * (1 + b)) 80 : ℝ) + 1 / 2 ^ 80) * (1 + 1 / 2 ^ 75)) ^ 512 := by
      have e : ((n : ℝ) / 2 ^ 80 + 1 / 2 ^ 80) * (1 + 1 / 2 ^ 75) =
          (((n + 1) * (2 ^ 75 + 1) : ℕ) : ℝ) / ((2 ^ 155 : ℕ) : ℝ) := by push_cast; ring
      rw [hN, e]; exact le_pow_of_nat (by positivity) h5
    have hlo : ((a : ℝ) * (1 + b) * (1 - 1 / 2 ^ 74)) ^ 512 ≤ 2 ^ j := by
      have hm : (a : ℝ) * (1 + b) * (1 - 1 / 2 ^ 74) ≤
          (truncQ (a * (1 + b)) 80 : ℝ) * (1 - 1 / 2 ^ 75) := by
        linarith only [hq2, hv1]
      exact (pow_le_pow_left₀ (by linarith only [hv1]) hm 512).trans h4'
    have hhi : (2 : ℝ) ^ j ≤ ((a : ℝ) * (1 + b) * (1 + 1 / 2 ^ 74)) ^ 512 := by
      have hm : ((truncQ (a * (1 + b)) 80 : ℝ) + 1 / 2 ^ 80) * (1 + 1 / 2 ^ 75) ≤
          (a : ℝ) * (1 + b) * (1 + 1 / 2 ^ 74) := by
        linarith only [hq1, hv1]
      exact h5'.trans (pow_le_pow_left₀ (by linarith only [hq2, hv1]) hm 512)
    obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := 512) (by norm_num)
      (by linarith only [hv1]) hlo hhi
    push_cast at l r
    exact ⟨hf, hf', h1', h2', h3', by rw [abs_le]; constructor <;> linarith only [l, r]⟩

theorem quickTab_spec {T : List (BitVec 64)} (h : quickTabOK T = true) :
    T.length = 1024 ∧ ∀ j < 512,
      Fin64 (quickH T j) ∧ Fin64 (tabW T (2 * j + 1)) ∧
      1 ≤ val (quickH T j) ∧ val (quickH T j) ≤ 1998 / 1000 ∧
      |val (tabW T (2 * j + 1))| ≤ 1 / 2 ^ 53 ∧
      |val (quickH T j) * (1 + val (tabW T (2 * j + 1))) - (2 : ℝ) ^ ((j : ℝ) / 512)| ≤
        val (quickH T j) * (1 + val (tabW T (2 * j + 1))) / 2 ^ 74 := by
  unfold quickTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun j hj => quickEntry_spec (j := j) ?_⟩
  have := pairsAll_get j h.2 (by omega)
  rw [Nat.zero_add] at this
  exact this

/-! ## The lookup -/

/-- `2^k·t` from the word `v` that ends in `n = 512·k + j`. -/
def quickTF (T : List (BitVec 64)) (v : BitVec 64) : Binary64 :=
  let i := (v &&& 511#64) <<< 1
  ExecFloat.Binary.ofNatBits (T.getD ((i.setWidth 32).toNat % T.length) 0 + (v <<< 43)).toNat

/-- `tr` from the word `v`. -/
def quickTrF (T : List (BitVec 64)) (v : BitVec 64) : Binary64 :=
  let i := ((v &&& 511#64) <<< 1) + 1#64
  ExecFloat.Binary.ofNatBits (T.getD ((i.setWidth 32).toNat % T.length) 0).toNat

private theorem quick_idx_nat (w : ℕ) :
    (((BitVec.ofNat 64 w &&& 511#64) <<< 1).setWidth 32).toNat % 1024 = 2 * (w % 512) := by
  have h1 : (BitVec.ofNat 64 w &&& 511#64).toNat = w % 512 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (511#64).toNat = 2 ^ 9 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : ((BitVec.ofNat 64 w &&& 511#64) <<< 1).toNat = 2 * (w % 512) := by
    rw [BitVec.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_setWidth, h2]
  omega

private theorem quick_idx1_nat (w : ℕ) :
    ((((BitVec.ofNat 64 w &&& 511#64) <<< 1) + 1#64).setWidth 32).toNat % 1024 =
      2 * (w % 512) + 1 := by
  have h1 : (BitVec.ofNat 64 w &&& 511#64).toNat = w % 512 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (511#64).toNat = 2 ^ 9 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : (((BitVec.ofNat 64 w &&& 511#64) <<< 1) + 1#64).toNat = 2 * (w % 512) + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_setWidth, h2]
  omega

/-- The shifted word is the index's bias and `k·2^52`. -/
private theorem quick_shift (w : ℕ) (n k : ℤ) (j : ℕ) (hj : w % 512 = j) (hn : n = 512 * k + j)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    (BitVec.ofNat 64 w) <<< 43 = BitVec.ofNat 64 (j * 2 ^ 43) + BitVec.ofInt 64 (k * 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, Nat.shiftLeft_eq]
  push_cast
  omega

set_option maxRecDepth 100000 in
/-- **The lookup**: `t = 2^k·h`, `tr = r` with `h·(1 + r) ≈ 2^(j/512)`, from the word `w` of the
shifted argument. -/
theorem quickT_spec {T : List (BitVec 64)} (htab : quickTabOK T = true) (w : ℕ) (n : ℤ)
    (hn1 : -512000 ≤ n) (hn2 : n ≤ 512000)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    ∃ k : ℤ, ∃ j : ℕ, ∃ h r : ℝ, j < 512 ∧ n = 512 * k + j ∧ -1000 ≤ k ∧ k ≤ 1000 ∧
      Fin64 (quickTF T (BitVec.ofNat 64 w)) ∧ Fin64 (quickTrF T (BitVec.ofNat 64 w)) ∧
      val (quickTF T (BitVec.ofNat 64 w)) = h * 2 ^ k ∧
      val (quickTrF T (BitVec.ofNat 64 w)) = r ∧
      1 ≤ h ∧ h ≤ 1998 / 1000 ∧ |r| ≤ 1 / 2 ^ 53 ∧
      |h * (1 + r) - (2 : ℝ) ^ ((j : ℝ) / 512)| ≤ h * (1 + r) / 2 ^ 74 := by
  obtain ⟨hlen, hT⟩ := quickTab_spec htab
  have hj : w % 512 < 512 := Nat.mod_lt _ (by norm_num)
  set j := w % 512 with hjd
  obtain ⟨fh, fr, h1, h2, h3, hTj⟩ := hT j hj
  have hn : n = 512 * ((n - j) / 512) + j := by omega
  set k := (n - j) / 512
  have hk1 : -1000 ≤ k := by omega
  have hk2 : k ≤ 1000 := by omega
  have hsh := quick_shift w n k j hjd.symm hn hmod
  have htw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (quickH T j)) = quickW T j := by
    unfold quickH
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _)]
    apply BitVec.eq_of_toNat_eq
    simp
  have ht : quickTF T (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (quickH T j)) + BitVec.ofInt 64 (k * 2 ^ 52)).toNat := by
    rw [htw]
    simp only [quickTF, quickW, hlen, quick_idx_nat, ← hjd, hsh, BitVec.add_assoc]
  have htr : quickTrF T (BitVec.ofNat 64 w) = tabW T (2 * j + 1) := by
    simp only [quickTrF, tabW, hlen, quick_idx1_nat, ← hjd]
  have hk0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hkp := two_zpow_pos k
  have hk3 : (2 : ℝ) * 2 ^ k < 2 ^ (1024 : ℤ) := by
    have : (2 : ℝ) ^ (k + 1) < 2 ^ (1024 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    rwa [zpow_add₀ (by norm_num), zpow_one, mul_comm] at this
  obtain ⟨ft, vt⟩ := scale_word fh k (le_trans m1022_le (by linarith only [h1]))
    (le_trans hk0 (le_mul_of_one_le_left hkp.le h1))
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [h2]) hkp.le) hk3)
  rw [← ht] at ft vt
  exact ⟨k, j, _, _, hj, hn, hk1, hk2, ft, htr ▸ fr, vt, congrArg val htr, h1, h2, h3, hTj⟩

end Mathri.Exp2
