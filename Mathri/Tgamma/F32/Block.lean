/-
The long path's products of the binary32 `tgamma` kernel, in blocks (`numBM`, `denBM`): with
`u = 3 + t = x - k` exact, `numBM` is a node of the `k` factors `x - 1, …, x - k` and `denBM` one of
the `-k` factors `x, …, x - k - 1`, as `numM` and `denPM` (`numB_spec`, `denB_spec`).
-/
module

public import Mathri.Tgamma.F32.Chain
public import Mathri.Tgamma.F32.Fn
import Mathri.Tgamma.F32.Prod
import Mathri.Tgamma.F32.Red
import Mathri.Real.GammaShift

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset
open Mathri.IR (Mode)

/-! ## Exact shifts -/

private theorem grid_n {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|)
    (hlo : -85 / 2 ≤ F32.val x) (hhi : F32.val x < 36) :
    ∃ n : ℤ, F32.val x = n * 2 ^ (-41 : ℤ) ∧ -2 ^ 47 < n ∧ n < 2 ^ 47 := by
  obtain ⟨n, hn⟩ := mult41 hx hsm
  have h41 : (2 : ℝ) ^ (-41 : ℤ) = 1 / 2199023255552 := by norm_num
  have hnlo : (-2 ^ 47 : ℤ) < n := by
    have : (-2 ^ 47 : ℝ) < n := by rw [hn, h41] at hlo; linarith only [hlo]
    exact_mod_cast this
  have hnhi : n < (2 ^ 47 : ℤ) := by
    have : (n : ℝ) < 2 ^ 47 := by rw [hn, h41] at hhi; linarith only [hhi]
    exact_mod_cast this
  exact ⟨n, hn, hnlo, hnhi⟩

/-- `a + j` is exact for `a = x + c`, `c` an integer. -/
private theorem add_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hsm : 1 / 2 ^ 18 ≤ |F32.val x|) (hlo : -85 / 2 ≤ F32.val x) (hhi : F32.val x < 36)
    {a : Binary64} (ha : Fin64 a) {c : ℤ} (hav : val a = F32.val x + c) {j : ℕ} (hj : j < 45)
    (hb : |F32.val x + c + j| ≤ 64) (hcj : |c + j| ≤ 64) :
    Fin64 (add64M m a (f64w (wInt j))) ∧ val (add64M m a (f64w (wInt j))) = F32.val x + c + j := by
  obtain ⟨hjf, hjv⟩ := wInt_spec hj
  obtain ⟨n, hn, hnlo, hnhi⟩ := grid_n hx hsm hlo hhi
  have hg := onGrid_shift hn hnlo hnhi (c + j) hcj
  obtain ⟨hf, hv⟩ := addM_exact m ha hjf
    (by rw [hav, hjv]; exact fin_big _ (hb.trans (by norm_num)))
    (by rw [hav, hjv]; push_cast at hg ⊢; rwa [← add_assoc] at hg)
  exact ⟨hf, by rw [hv, hav, hjv]⟩

/-- `a - j` is exact for `a = x + c`, `c` an integer. -/
private theorem sub_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hsm : 1 / 2 ^ 18 ≤ |F32.val x|) (hlo : -85 / 2 ≤ F32.val x) (hhi : F32.val x < 36)
    {a : Binary64} (ha : Fin64 a) {c : ℤ} (hav : val a = F32.val x + c) {j : ℕ} (hj : j < 45)
    (hb : |F32.val x + c - j| ≤ 64) (hcj : |c - j| ≤ 64) :
    Fin64 (sub64M m a (f64w (wInt j))) ∧ val (sub64M m a (f64w (wInt j))) = F32.val x + c - j := by
  obtain ⟨hjf, hjv⟩ := wInt_spec hj
  obtain ⟨n, hn, hnlo, hnhi⟩ := grid_n hx hsm hlo hhi
  have hg := onGrid_shift hn hnlo hnhi (c - j) hcj
  obtain ⟨hf, hv⟩ := subM_exact m ha hjf
    (by rw [hav, hjv]; exact fin_big _ (hb.trans (by norm_num)))
    (by rw [hav, hjv]; push_cast at hg ⊢; rwa [← add_sub_assoc] at hg)
  exact ⟨hf, by rw [hv, hav, hjv]⟩

/-- `u = t + 3 = x - k`, exact. -/
theorem u_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|)
    (hlo : -85 / 2 ≤ F32.val x) (hhi : F32.val x < 36) {k : ℤ} (hk1 : k ≤ F32.val x - 5 / 2)
    (hk2 : F32.val x - 5 / 2 < k + 1) (hk0 : -45 ≤ k) (hk33 : k ≤ 33) {t : Binary64} (htf : Fin64 t)
    (htv : val t = F32.val x - k - 3) :
    Fin64 (add64M m t (f64w (wInt 3))) ∧ val (add64M m t (f64w (wInt 3))) = F32.val x + ((-k : ℤ) : ℝ) := by
  obtain ⟨hf, hv⟩ := add_exact m hx hsm hlo hhi htf (c := -k - 3) (by rw [htv]; push_cast; ring)
    (j := 3) (by norm_num) (by push_cast; rw [abs_le]; constructor <;> linarith only [hk1, hk2])
    (by rw [abs_le]; constructor <;> omega)
  exact ⟨hf, by rw [hv]; push_cast; ring⟩

/-! ## The real products -/

private theorem prod_blocks (f : ℕ → ℝ) : ∀ q : ℕ,
    ∏ j ∈ range (8 * q), f j = ∏ s ∈ range q, ∏ l ∈ range 8, f (8 * s + l)
  | 0 => by simp
  | q + 1 => by
    rw [show 8 * (q + 1) = 8 * q + 8 by ring, prod_range_add, prod_blocks f q,
      prod_range_succ (fun s => ∏ l ∈ range 8, f (8 * s + l))]

/-- `∏_{j<8q+r} f j`: `q` blocks and the remainder, reversed. -/
private theorem prod_split (f : ℕ → ℝ) (q r : ℕ) :
    ∏ j ∈ range (8 * q + r), f j =
      (∏ i ∈ range r, f (8 * q + r - 1 - i)) * ∏ s ∈ range q, ∏ l ∈ range 8, f (8 * s + l) := by
  rw [prod_range_add, prod_blocks, mul_comm]
  congr 1
  rw [← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  congr 1; omega

private theorem count_range (c K : ℕ) : ∀ n : ℕ,
    ((List.range n).map fun j => if j < K then c else 0).sum = c * min n K
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, count_range c K n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs with h
    · rw [show min (n + 1) K = min n K + 1 by omega]; ring
    · rw [show min (n + 1) K = min n K by omega]; ring

private theorem prod_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := Mathri.Real.list_prod_range f n

/-! ## The masks -/

private theorem and7 : ∀ v < 128, ((BitVec.ofNat 32 v) &&& 7#32).toNat = v % 8 := by decide +kernel

private theorem neg_and7 : ∀ v < 64, ((0#32 - BitVec.ofNat 32 v) &&& 7#32).toNat = (64 - v) % 8 := by
  decide +kernel

/-- `|k|` as a word. -/
private theorem absK_val {ko : BitVec 32} {k : ℤ} (hko : ko.toNat = (k + 64).toNat) (hk0 : -45 ≤ k)
    (hk : k ≤ 33) : (absK ko).toNat = k.natAbs := by
  unfold absK kPos
  rw [show (63#32 : BitVec 32).toNat = 63 from rfl]
  split_ifs with h
  · rw [BitVec.toNat_sub, hko, show (64#32 : BitVec 32).toNat = 64 from rfl]; omega
  · rw [BitVec.toNat_sub, hko, show (64#32 : BitVec 32).toNat = 64 from rfl]; omega

private theorem kPos_iff {ko : BitVec 32} {k : ℤ} (hko : ko.toNat = (k + 64).toNat) (hk0 : -45 ≤ k) :
    kPos ko ↔ 0 ≤ k := by
  unfold kPos; rw [show (63#32 : BitVec 32).toNat = 63 from rfl, hko]; omega

/-! ## The blocks -/

private theorem one_node : ONode 0 (f64w wOne) 1 := .inl ⟨rfl, wOne_spec.1, wOne_spec.2, rfl⟩

private theorem leaf_node {c : Binary64} {v : ℝ} (hc : Fin64 c) (hv : val c = v) (hb : |v| ≤ 64) :
    ONode 1 c v := by
  right; refine ⟨le_rfl, ?_⟩
  have := node_leaf hc (by rw [hv]; exact hb)
  rwa [hv] at this

/-- A block of 8 exact leaves. -/
private theorem block8 (m : Mode) (f : ℕ → Binary64) (g : ℕ → ℝ)
    (h : ∀ l < 8, Fin64 (f l) ∧ val (f l) = g l ∧ |g l| ≤ 64) :
    ONode 8 (treeP (mul64M m) (f64w wOne) 3 ((List.range 8).map f)) (∏ l ∈ range 8, g l) := by
  have := treeP_err m f g (fun _ => 1) 3 (List.range 8) (by simp) (by simp)
    (fun l hl => by
      obtain ⟨a, b, c⟩ := h l (List.mem_range.1 hl)
      exact leaf_node a b c)
  simpa [prod_list] using this

/-- The leaves' data, for `treeP_err` on a list of mixed leaves. -/
private abbrev T := Binary64 × ℝ × ℕ

private theorem mixed (m : Mode) (d : ℕ) (l : List T) (hlen : l.length ≤ 2 ^ d)
    (h64 : (l.map fun p => p.2.2).sum ≤ 64) (hl : ∀ p ∈ l, ONode p.2.2 p.1 p.2.1) :
    ONode (l.map fun p => p.2.2).sum (treeP (mul64M m) (f64w wOne) d (l.map Prod.fst))
      (l.map fun p => p.2.1).prod :=
  treeP_err m Prod.fst (fun p => p.2.1) (fun p => p.2.2) d l hlen h64 hl

/-- The product of the long path for bases `b = x + cb` and `ρ = x + cb + K`: a node of the `K`
factors `x + cb + j`. -/
private theorem prod_gen (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hsm : 1 / 2 ^ 18 ≤ |F32.val x|) (hlo : -85 / 2 ≤ F32.val x) (hhi : F32.val x < 36)
    {b ρ : Binary64} {cb : ℤ} {K : ℕ} (hb : Fin64 b) (hbv : val b = F32.val x + cb) (hρ : Fin64 ρ)
    (hρv : val ρ = F32.val x + ((cb + K : ℤ) : ℝ)) (hK : K ≤ 45)
    (hbnd : ∀ j < K, |F32.val x + cb + j| ≤ 64 ∧ |cb + j| ≤ 64)
    {cc rr : BitVec 32} (hc : cc.toNat = K) (hr : rr.toNat = K % 8) :
    ONode K (treeP (mul64M m) (f64w wOne) 4
        ((List.range 7).map (remM m ρ rr) ++ (List.range 5).map (blkM m b cc)))
      (∏ j ∈ range K, (F32.val x + cb + j)) := by
  set X := F32.val x with hXd
  obtain ⟨r, hrd⟩ : ∃ r, K % 8 = r := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, K / 8 = q := ⟨_, rfl⟩
  rw [hrd] at hr
  have hq : q ≤ 5 := by omega
  let R : ℕ → T := fun i => (remM m ρ rr i, if i < r then X + cb + (K - 1 - i : ℕ) else 1,
    if i < r then 1 else 0)
  let Bk : ℕ → T := fun s => (blkM m b cc s,
    if s < q then ∏ l ∈ range 8, (X + cb + (8 * s + l : ℕ)) else 1, if s < q then 8 else 0)
  have hR : ∀ i < 7, ONode (R i).2.2 (R i).1 (R i).2.1 := by
    intro i hi
    simp only [R, remM]
    rw [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases h : i < r
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      obtain ⟨hb1, hb2⟩ := hbnd (K - 1 - i) (by omega)
      have hj : ((K - 1 - i : ℕ) : ℤ) = K - (i + 1) := by omega
      have hjr : ((K - 1 - i : ℕ) : ℝ) = (K : ℝ) - (i + 1) := by exact_mod_cast hj
      obtain ⟨hf, hv⟩ := sub_exact m hx hsm hlo hhi hρ hρv (j := i + 1) (by omega)
        (by rw [hjr] at hb1; push_cast at hb1 ⊢; convert hb1 using 2; ring)
        (by rw [show (cb + K : ℤ) - ((i + 1 : ℕ) : ℤ) = cb + ((K - 1 - i : ℕ) : ℤ) by push_cast; omega]
            exact_mod_cast hb2)
      refine leaf_node hf (by rw [hv, hjr]; push_cast; ring) hb1
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      exact one_node
  have hBk : ∀ s < 5, ONode (Bk s).2.2 (Bk s).1 (Bk s).2.1 := by
    intro s hs
    simp only [Bk, blkM]
    rw [show (BitVec.ofNat 32 (8 * s + 7)).toNat = 8 * s + 7 by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega), hc]
    by_cases h : s < q
    · rw [ite_eq_left (show 8 * s + 7 < K by omega), ite_eq_left h, ite_eq_left h]
      refine block8 m _ _ fun l hl => ?_
      obtain ⟨hb1, hb2⟩ := hbnd (8 * s + l) (by omega)
      obtain ⟨hf, hv⟩ := add_exact m hx hsm hlo hhi hb hbv (j := 8 * s + l) (by omega) hb1 hb2
      exact ⟨hf, hv, hb1⟩
    · rw [ite_eq_right (show ¬ 8 * s + 7 < K by omega), ite_eq_right h, ite_eq_right h]
      exact one_node
  have hl := mixed m 4 ((List.range 7).map R ++ (List.range 5).map Bk) (by simp)
    (by
      simp only [List.map_append, List.map_map, List.sum_append, Function.comp_def, R, Bk]
      rw [count_range, count_range]; omega)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨s, hs, rfl⟩
      · exact hR i hi
      · exact hBk s hs)
  have hfl : ((List.range 7).map R ++ (List.range 5).map Bk).map Prod.fst =
      (List.range 7).map (remM m ρ rr) ++ (List.range 5).map (blkM m b cc) := by
    simp only [List.map_append, List.map_map]; rfl
  have hsum : (((List.range 7).map R ++ (List.range 5).map Bk).map fun p => p.2.2).sum = K := by
    simp only [List.map_append, List.map_map, List.sum_append, Function.comp_def, R, Bk]
    rw [count_range, count_range]; omega
  have hprod : (((List.range 7).map R ++ (List.range 5).map Bk).map fun p => p.2.1).prod =
      ∏ j ∈ range K, (X + cb + j) := by
    simp only [List.map_append, List.map_map, List.prod_append, Function.comp_def, R, Bk, prod_list]
    rw [Mathri.Real.prod_mask _ _ (by omega), Mathri.Real.prod_mask _ _ (by omega),
      show K = 8 * q + r by omega, prod_split]
  rw [hfl, hsum, hprod] at hl
  exact hl

/-- **The product** of the long path: a node of `|k|` factors, `P = ∏_{j<|k|}(b + j)` with `b = x - k`
for `k ≥ 0` and `b = x` for `k < 0`. -/
theorem prodB_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|)
    (hlo : -85 / 2 ≤ F32.val x) (hhi : F32.val x < 36) {k : ℤ} (hk1 : k ≤ F32.val x - 5 / 2)
    (hk2 : F32.val x - 5 / 2 < k + 1) (hk0 : -45 ≤ k) (hk32 : k ≤ 32)
    {ko : BitVec 32} (hko : ko.toNat = (k + 64).toNat) {u : Binary64} (hu : Fin64 u)
    (huv : val u = F32.val x + ((-k : ℤ) : ℝ)) :
    ONode k.natAbs (prodBM m (extM m x) u ko)
      (∏ j ∈ range k.natAbs, (F32.val x + (if 0 ≤ k then -k else 0 : ℤ) + j)) := by
  obtain ⟨hzf, hzv⟩ := extM_spec m hx
  have hc := absK_val hko hk0 (by omega)
  have hr : (absK ko &&& 7#32).toNat = k.natAbs % 8 := by
    have hb : absK ko = BitVec.ofNat 32 (absK ko).toNat := by simp
    rw [hb, and7 _ (by omega), hc]
  have hk1' : (k : ℝ) ≤ F32.val x - 5 / 2 := hk1
  have hk32' : (k : ℝ) ≤ 32 := by exact_mod_cast hk32
  unfold prodBM
  by_cases h : 0 ≤ k
  · have hp := (kPos_iff hko hk0).2 h
    rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left h]
    refine prod_gen m hx hsm hlo hhi hu huv hzf
      (by rw [hzv, show (-k + (k.natAbs : ℤ)) = 0 by omega]; simp) (by omega) (fun j hj => ?_) hc hr
    have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show (j : ℤ) + 1 ≤ k by omega)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨?_, by rw [abs_le]; constructor <;> omega⟩
    push_cast; rw [abs_le]; constructor <;> linarith only [hk1', hk2, hj, hj0, hk32']
  · have hp : ¬ kPos ko := mt (kPos_iff hko hk0).1 h
    rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right h]
    refine prod_gen m hx hsm hlo hhi hzf (cb := 0) (by rw [hzv]; simp) hu
      (by rw [huv, show (0 + (k.natAbs : ℤ)) = -k by omega]) (by omega) (fun j hj => ?_) hc hr
    have hj : (j : ℝ) + 1 ≤ -k := by exact_mod_cast (show (j : ℤ) + 1 ≤ -k by omega)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨?_, by rw [abs_le]; constructor <;> omega⟩
    push_cast; rw [abs_le]; constructor <;> linarith only [hk1', hk2, hj, hj0, hlo]

/-- The numerator: `P` for `k ≥ 0`, else `1`. -/
theorem numB_spec {x : Binary32} {k : ℤ} (hk0 : -45 ≤ k) {ko : BitVec 32}
    (hko : ko.toNat = (k + 64).toNat) {Pc : Binary64}
    (hP : ONode k.natAbs Pc (∏ j ∈ range k.natAbs, (F32.val x + (if 0 ≤ k then -k else 0 : ℤ) + j))) :
    ONode k.toNat (if kPos ko then Pc else f64w wOne) (∏ j ∈ range k.toNat, (F32.val x - (j + 1))) := by
  by_cases h : 0 ≤ k
  · rw [ite_eq_left ((kPos_iff hko hk0).2 h)]
    rw [ite_eq_left h, show k.natAbs = k.toNat by omega] at hP
    convert hP using 1
    rw [← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hk : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg h
    push_cast; rw [hk]; ring
  · rw [ite_eq_right (mt (kPos_iff hko hk0).1 h), show k.toNat = 0 by omega, prod_range_zero]
    exact one_node

/-- The denominator: `P` for `k < 0`, else `1`. -/
theorem denB_spec {x : Binary32} {k : ℤ} (hk0 : -45 ≤ k) {ko : BitVec 32}
    (hko : ko.toNat = (k + 64).toNat) {Pc : Binary64}
    (hP : ONode k.natAbs Pc (∏ j ∈ range k.natAbs, (F32.val x + (if 0 ≤ k then -k else 0 : ℤ) + j))) :
    ONode (-k).toNat (if kPos ko then f64w wOne else Pc) (∏ j ∈ range (-k).toNat, (F32.val x + j)) := by
  by_cases h : 0 ≤ k
  · rw [ite_eq_left ((kPos_iff hko hk0).2 h), show (-k).toNat = 0 by omega, prod_range_zero]
    exact one_node
  · rw [ite_eq_right (mt (kPos_iff hko hk0).1 h)]
    rw [ite_eq_right h, show k.natAbs = (-k).toNat by omega] at hP
    simpa using hP

end Mathri.Tgamma
