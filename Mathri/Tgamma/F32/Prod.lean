/-
The two products of the binary32 `tgamma` kernel's general path: with `k = ⌊x - 5/2⌋` from the
reduction, `numM` is a node of the `k` factors `x - 1, …, x - k` (none for `k ≤ 0`) and `denPM` a
node of the `-k` factors `x, x + 1, …, x - k - 1` (none for `k ≥ 0`); every other factor is an
exact `1` (`num_spec`, `den_spec`). With `t = x - k - 3`, `Γ(x)·D = Γ(3 + t)·N` (`gamma_chain`).
-/
module

public import Mathri.Tgamma.F32.Chain
public import Mathri.Real.GammaShift
import Mathri.Tgamma.F32.Red

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset
open Mathri.IR (Mode)

/-! ## The real chain -/

/-- `Γ(x)·∏_{j<-k}(x + j) = Γ(3 + t)·∏_{j<k}(x - j - 1)` for `x = k + 3 + t`, `t ≥ -1/2`, `x` not a
pole. -/
theorem gamma_chain {X t : ℝ} {k : ℤ} (hX : X = k + 3 + t) (ht : -1 / 2 ≤ t)
    (hreg : ∀ n : ℕ, X ≠ -(n : ℝ)) :
    Real.Gamma X * ∏ j ∈ range (-k).toNat, (X + j) =
      Real.Gamma (3 + t) * ∏ j ∈ range k.toNat, (X - (j + 1)) := by
  rcases le_or_gt 0 k with hk | hk
  · have hn : (-k).toNat = 0 := by omega
    rw [hn, prod_range_zero, mul_one]
    have hK : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk
    have hs := Mathri.Real.gamma_shift (3 + t) k.toNat (fun j _ => (show (0 : ℝ) < 3 + t + j by have := (j : ℕ).cast_nonneg (α := ℝ); linarith only [ht]).ne')
    rw [hK, show 3 + t + (k : ℝ) = X by rw [hX]; ring] at hs
    rw [hs]
    congr 1
    rw [← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hX, ← hK]
    push_cast; ring
  · have hn : k.toNat = 0 := by omega
    rw [hn, prod_range_zero, mul_one]
    have hK : (((-k).toNat : ℕ) : ℝ) = -k := by
      have := Int.toNat_of_nonneg (show 0 ≤ -k by omega); exact_mod_cast this
    have hs := Mathri.Real.gamma_shift X (-k).toNat (fun j _ h => hreg j (by linarith only [h]))
    rw [hK, show X + -(k : ℝ) = 3 + t by rw [hX]; ring] at hs
    exact hs.symm

/-! ## The integer words -/

private theorem wInts_dec : ∀ j < 45, decodes (wInt j) (j : ℚ) = true := by decide +kernel

theorem wInt_spec {j : ℕ} (hj : j < 45) : Fin64 (f64w (wInt j)) ∧ val (f64w (wInt j)) = j := by
  have := of_decodes (wInts_dec j hj)
  exact ⟨this.1, by rw [this.2]; push_cast; rfl⟩

/-! ## The leaves -/

theorem fin_big (v : ℝ) (h : |v| ≤ 2 ^ 60) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    have : (2 : ℝ) ^ (60 : ℕ) ≤ 2 ^ (1023 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact_mod_cast this)

/-- `X ± j` on the grid of `X = n·2^-41`. -/
theorem onGrid_shift {X : ℝ} {n : ℤ} (hn : X = n * 2 ^ (-41 : ℤ)) (hlo : -2 ^ 47 < n)
    (hhi : n < 2 ^ 47) (j : ℤ) (hj : |j| ≤ 64) : OnGrid (X + j) := by
  have : X + j = ((n + j * 2 ^ 41 : ℤ) : ℝ) * 2 ^ (-41 : ℤ) := by
    rw [hn]; push_cast
    have h1 : (2 : ℝ) ^ (-41 : ℤ) * 2199023255552 = 1 := by norm_num
    linear_combination (-(j : ℝ)) * h1
  rw [this]
  refine onGrid_of_int _ _ ?_ (by norm_num)
  rw [abs_lt]; constructor <;> cases abs_le.1 hj <;> omega

/-- The numerator's factor `j + 1`. -/
theorem num_leaf (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|)
    (hhi : F32.val x < 36) {k : ℤ} (hk : k ≤ F32.val x - 5 / 2) (hk0 : -45 ≤ k)
    {ko : BitVec 32} (hko : ko.toNat = (k + 64).toNat) {j : ℕ} (hj : j < 44) :
    ONode (if j < k.toNat then 1 else 0) (facM m (extM m x) ko (j + 1))
      (if j < k.toNat then F32.val x - (j + 1) else 1) := by
  obtain ⟨hzf, hzv⟩ := extM_spec m hx
  have hb : (BitVec.ofNat 32 (64 + (j + 1))).toNat = 64 + (j + 1) := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold facM
  rw [hb, hko]
  by_cases h : j < k.toNat
  · have hc : ¬ ((k + 64).toNat < 64 + (j + 1)) := by omega
    rw [ite_eq_right hc, ite_eq_left h, ite_eq_left h]
    right
    obtain ⟨hjf, hjv⟩ := wInt_spec (j := j + 1) (by omega)
    obtain ⟨n, hn⟩ := mult41 hx hsm
    have h41 : (2 : ℝ) ^ (-41 : ℤ) = 1 / 2199023255552 := by norm_num
    have hjk : ((j : ℤ) + 1) ≤ k := by omega
    have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    have hpos : 0 < F32.val x - (j + 1) := by linarith only [hk, hjk']
    have habs : |F32.val x - (j + 1)| ≤ 64 := by rw [abs_of_pos hpos]; linarith only [hhi]
    have hnlo : (-2 ^ 47 : ℤ) < n := by
      have : (-2 ^ 47 : ℝ) < n := by
        have : 0 < F32.val x := by linarith only [hpos]
        rw [hn, h41] at this; linarith only [this]
      exact_mod_cast this
    have hnhi : n < (2 ^ 47 : ℤ) := by
      have : (n : ℝ) < 2 ^ 47 := by rw [hn, h41] at hhi; linarith only [hhi]
      exact_mod_cast this
    have hg : OnGrid (val (extM m x) - val (f64w (wInt (j + 1)))) := by
      rw [hzv, hjv]
      have := onGrid_shift hn hnlo hnhi (-((j : ℤ) + 1)) (by rw [abs_le]; constructor <;> omega)
      push_cast at this ⊢; simpa [sub_eq_add_neg] using this
    obtain ⟨hf, hv⟩ := subM_exact m hzf hjf (by rw [hzv, hjv]; push_cast; exact fin_big _ (by linarith only [habs])) hg
    rw [hzv, hjv] at hv; push_cast at hv
    refine ⟨le_rfl, ?_⟩
    have := node_leaf hf (by rw [hv]; exact habs)
    rwa [hv] at this
  · have hc : (k + 64).toNat < 64 + (j + 1) := by omega
    rw [ite_eq_left hc, ite_eq_right h, ite_eq_right h]
    exact .inl ⟨rfl, wOne_spec.1, wOne_spec.2, rfl⟩

/-- The denominator's factor `j`. -/
theorem den_leaf (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|)
    (hlo : -85 / 2 ≤ F32.val x) {k : ℤ} (hk : F32.val x - 5 / 2 < k + 1) (hk0 : -45 ≤ k)
    {ko : BitVec 32} (hko : ko.toNat = (k + 64).toNat) {j : ℕ} (hj : j < 45) :
    ONode (if j < (-k).toNat then 1 else 0) (denM m (extM m x) ko j)
      (if j < (-k).toNat then F32.val x + j else 1) := by
  obtain ⟨hzf, hzv⟩ := extM_spec m hx
  have hb : (BitVec.ofNat 32 (64 - j)).toNat = 64 - j := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold denM
  rw [hb, hko]
  by_cases h : j < (-k).toNat
  · have hc : (k + 64).toNat < 64 - j := by omega
    rw [ite_eq_left hc, ite_eq_left h, ite_eq_left h]
    right
    have hjk : (j : ℤ) + 1 ≤ -k := by omega
    have hjk' : (j : ℝ) + 1 ≤ -k := by exact_mod_cast hjk
    have habs : |F32.val x + j| ≤ 64 := by
      rw [abs_le]; constructor <;> linarith only [hlo, hk, hjk']
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl]
      simp only [Nat.cast_zero, add_zero] at habs ⊢
      refine ⟨le_rfl, ?_⟩
      have := node_leaf hzf (by rw [hzv]; exact habs)
      rwa [hzv] at this
    · rw [ite_eq_right hj0]
      obtain ⟨hjf, hjv⟩ := wInt_spec hj
      obtain ⟨n, hn⟩ := mult41 hx hsm
      have h41 : (2 : ℝ) ^ (-41 : ℤ) = 1 / 2199023255552 := by norm_num
      have hnlo : (-2 ^ 47 : ℤ) < n := by
        have : (-2 ^ 47 : ℝ) < n := by rw [hn, h41] at hlo; linarith only [hlo]
        exact_mod_cast this
      have hnhi : n < (2 ^ 47 : ℤ) := by
        have : (n : ℝ) < 2 ^ 47 := by
          have : F32.val x < 3 := by linarith only [hk, hjk']
          rw [hn, h41] at this; linarith only [this]
        exact_mod_cast this
      have hg : OnGrid (val (extM m x) + val (f64w (wInt j))) := by
        rw [hzv, hjv]
        have := onGrid_shift hn hnlo hnhi j (by rw [abs_le]; constructor <;> omega)
        push_cast at this; exact this
      obtain ⟨hf, hv⟩ := addM_exact m hzf hjf
        (by rw [hzv, hjv]; exact fin_big _ (habs.trans (by norm_num))) hg
      rw [hzv, hjv] at hv
      refine ⟨le_rfl, ?_⟩
      have := node_leaf hf (by rw [hv]; exact habs)
      rwa [hv] at this
  · have hc : ¬ ((k + 64).toNat < 64 - j) := by omega
    rw [ite_eq_right hc, ite_eq_right h, ite_eq_right h]
    exact .inl ⟨rfl, wOne_spec.1, wOne_spec.2, rfl⟩

/-! ## The products -/

private theorem count_range (K : ℕ) : ∀ n : ℕ,
    ((List.range n).map fun j => if j < K then 1 else 0).sum = min n K
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, count_range K n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

private theorem prod_range_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := Mathri.Real.list_prod_range f n

/-- **The numerator**: a node of `k` factors, `N = ∏_{j<k}(x - j - 1)`. -/
theorem num_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|)
    (hhi : F32.val x < 36) {k : ℤ} (hk : k ≤ F32.val x - 5 / 2) (hk0 : -45 ≤ k)
    {ko : BitVec 32} (hko : ko.toNat = (k + 64).toNat) {nN dN : ℕ} (hnN : nN ≤ 44)
    (hkN : k ≤ nN) (hd : nN ≤ 2 ^ dN) :
    ONode k.toNat (numM m (extM m x) ko nN dN) (∏ j ∈ range k.toNat, (F32.val x - (j + 1))) := by
  have := treeP_err m (fun j => facM m (extM m x) ko (j + 1))
    (fun j => if j < k.toNat then F32.val x - (j + 1) else 1)
    (fun j => if j < k.toNat then 1 else 0) dN (List.range nN) (by simpa using hd)
    (by rw [count_range]; omega)
    (fun j hj => num_leaf m hx hsm hhi hk hk0 hko (by simp at hj; omega))
  rw [count_range, prod_range_list, Mathri.Real.prod_mask _ _ (by omega),
    show min nN k.toNat = k.toNat by omega] at this
  exact this

/-- **The denominator**: a node of `-k` factors, `D = ∏_{j<-k}(x + j)`. -/
theorem den_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|)
    (hlo : -85 / 2 ≤ F32.val x) {k : ℤ} (hk : F32.val x - 5 / 2 < k + 1) (hk0 : -45 ≤ k)
    {ko : BitVec 32} (hko : ko.toNat = (k + 64).toNat) {nD dD : ℕ} (hnD : nD ≤ 45)
    (hkD : -k ≤ nD) (hd : nD ≤ 2 ^ dD) :
    ONode (-k).toNat (denPM m (extM m x) ko nD dD) (∏ j ∈ range (-k).toNat, (F32.val x + j)) := by
  have := treeP_err m (fun j => denM m (extM m x) ko j)
    (fun j => if j < (-k).toNat then F32.val x + j else 1)
    (fun j => if j < (-k).toNat then 1 else 0) dD (List.range nD) (by simpa using hd)
    (by rw [count_range]; omega)
    (fun j hj => den_leaf m hx hsm hlo hk hk0 hko (by simp at hj; omega))
  rw [count_range, prod_range_list, Mathri.Real.prod_mask _ _ (by omega),
    show min nD (-k).toNat = (-k).toNat by omega] at this
  exact this

end Mathri.Tgamma
