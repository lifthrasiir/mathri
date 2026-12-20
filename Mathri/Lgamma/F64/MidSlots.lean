/-
The product `Π` of the binary64 `lgamma`'s middle path (`Mathri.Lgamma.lgPi`) on
`-17.5 < x < 8.5`, `x` not an integer, `|x| ≥ 2^-56`:

* `lgFacP_spec`, `lgFacN_spec`: the slots, exact;
* `lgPi_spec`: `(ph, pl)` within `2^-88` of `Π`, relative, with `2^-73 ≤ |Π| ≤ 2^51`, and
  `log |Γ(x)| = log Γ(1 + t) + σ·log |Π|`.
-/
module

public import Mathri.Lgamma.F64.MidFn
public import Mathri.Tgamma.F64.Chain
import Mathri.Tgamma.F64.MidSlots
import Mathri.Tgamma.F64.MidPos
import Mathri.Tgamma.F64.MidNeg
import Mathri.Lgamma.F64.Chain
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem mf_words :
    ((List.range 7).all fun k =>
      decodes (mfPC.getD k 0) (k + 1) && decodes (mfPA.getD k 0) (k + 3 / 2)) = true ∧
    ((List.range 17).all fun k =>
      decodes (mfNC.getD k 0) (-k) && decodes (mfNA.getD k 0) (-1 / 2 - k)) = true := by
  constructor <;> decide +kernel

private theorem ltd {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    decide (a < b) = true ↔ val a < val b := by
  rw [decide_eq_true_iff]; exact lt_iff ha hb

private theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

private theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

private theorem one_spec : Fin64 (f64w Tgamma.wOne64) ∧ val (f64w Tgamma.wOne64) = 1 := by
  obtain ⟨-, -, ⟨f, v⟩, -⟩ := tg_consts
  exact ⟨f, by rw [v]; norm_num⟩

/-- `sub_int_exact` up to `32`. -/
private theorem sub_int_exact32 {v r : Binary64} (fv : Fin64 v) (fr : Fin64 r) {M : ℤ}
    (hr : val r = M) (hM : |val v - M| ≤ |val v|) (hv0 : 1 / 2 ^ 60 ≤ |val v|) (hv : |val v| ≤ 32) :
    Fin64 (v - r) ∧ val (v - r) = val v - M := by
  have hv00 : val v ≠ 0 := by
    intro h; rw [h, abs_zero] at hv0; linarith only [hv0]
  obtain ⟨E, h1, h2⟩ := exists_binade hv00
  have hE1 : -1022 ≤ E := by
    by_contra hc
    have a1 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have a2 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 60 := by
      rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
      exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    exact lt_irrefl _ (lt_of_le_of_lt hv0 ((h2.trans_le a1).trans a2))
  have hE2 : E ≤ 52 := by
    by_contra hc
    have a1 : (2 : ℝ) ^ (53 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have a2 : (32 : ℝ) < 2 ^ (53 : ℤ) := by norm_num
    exact lt_irrefl _ ((a2.trans_le a1).trans_le (h1.trans hv))
  have hg : OnGrid (val v - M) := sub_int_grid (onGrid_val fv) hE1 hE2 (fun _ => h1)
    (by linarith only [hM, h2])
  have hf : Fin64 (v - r) := sub_fin fv fr (by
    rw [hr]; have : (32 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hM, hv, this])
  exact ⟨hf, by rw [sub_exact hf (by rw [hr]; exact hg), hr]⟩

/-- **A slot for `n ≥ 1`.** -/
theorem lgFacP_spec {x r : Binary64} (fx : Fin64 x) (fr : Fin64 r) {n : ℤ} (hr : val r = n)
    (hn : |val x - n| ≤ 1 / 2) (hx : |val x| < 17 / 2) {k : ℕ} (hk : k < 7) :
    Fin64 (lgFacP x r k) ∧
      val (lgFacP x r k) = (if (k : ℤ) + 1 < n then val x - (k + 1) else 1) ∧
      1 / 2 ≤ |val (lgFacP x r k)| ∧ |val (lgFacP x r k)| ≤ 8 := by
  have h := List.all_eq_true.1 mf_words.1 k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at h
  obtain ⟨fc, vc⟩ := of_decodes h.1
  obtain ⟨fa, va⟩ := of_decodes h.2
  push_cast at vc va
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨hn1', hn2'⟩ := abs_le.1 hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold lgFacP
  by_cases hc : (k : ℤ) + 1 < n
  · have hc' : ((k : ℝ) + 2) ≤ n := by
      have : (k : ℤ) + 2 ≤ n := hc
      exact_mod_cast this
    have hlt : val (f64w (mfPA.getD k 0)) < val r := by rw [va, hr]; linarith only [hc']
    rw [ite_t ((ltd fa fr).2 hlt), ite_t hc]
    have hv : |val x - ((k + 1 : ℤ) : ℝ)| ≤ |val x| := by
      push_cast
      rw [abs_of_pos (by linarith only [hc', hn1']), abs_of_pos (by linarith only [hc', hn1', hk0])]
      linarith only [hk0]
    obtain ⟨ff, vf⟩ := sub_int_exact fx fc (M := k + 1) (by rw [vc]; push_cast; ring) hv (by
        have : (1 / 2 : ℝ) ≤ |val x| := by
          rw [abs_of_pos (by linarith only [hc', hn1', hk0])]; linarith only [hc', hn1', hk0]
        linarith only [this]) (by linarith only [hx])
    push_cast at vf
    refine ⟨ff, vf, ?_, ?_⟩
    · rw [vf, abs_of_pos (by linarith only [hc', hn1'])]; linarith only [hc', hn1']
    · rw [vf, abs_le]; constructor <;> linarith only [hc', hn1', hn2', (abs_lt.1 hx).2, hk0]
  · have hge : ¬ val (f64w (mfPA.getD k 0)) < val r := by
      rw [va, hr]; have : (n : ℝ) ≤ (k : ℤ) + 1 := by exact_mod_cast not_lt.1 hc
      push_cast at this; linarith only [this]
    rw [ite_f (fun h => hge ((ltd fa fr).1 h)), ite_f hc]
    exact ⟨f1, v1, by rw [v1]; norm_num, by rw [v1]; norm_num⟩

/-- **A slot for `n ≤ 0`.** -/
theorem lgFacN_spec {x r : Binary64} (fx : Fin64 x) (fr : Fin64 r) {n : ℤ} (hr : val r = n)
    (hn : |val x - n| ≤ 1 / 2) (hx1 : -35 / 2 < val x) (hx2 : val x ≤ 1 / 2) {k : ℕ} (hk : k < 17) :
    Fin64 (lgFacN x r k) ∧
      val (lgFacN x r k) = (if (k : ℤ) < -n then val x + k else 1) ∧
      1 / 2 ≤ |val (lgFacN x r k)| ∧ |val (lgFacN x r k)| ≤ 35 / 2 - k := by
  have h := List.all_eq_true.1 mf_words.2 k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at h
  obtain ⟨fc, vc⟩ := of_decodes h.1
  obtain ⟨fa, va⟩ := of_decodes h.2
  push_cast at vc va
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨hn1', hn2'⟩ := abs_le.1 hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk16 : (k : ℝ) ≤ 16 := by exact_mod_cast (show k ≤ 16 by omega)
  unfold lgFacN
  by_cases hc : (k : ℤ) < -n
  · have hc' : (k : ℝ) + 1 ≤ -n := by
      have : (k : ℤ) + 1 ≤ -n := hc
      exact_mod_cast this
    have hlt : val r < val (f64w (mfNA.getD k 0)) := by rw [va, hr]; linarith only [hc']
    rw [ite_t ((ltd fr fa).2 hlt), ite_t hc]
    have hv : |val x - ((-(k : ℤ) : ℤ) : ℝ)| ≤ |val x| := by
      push_cast
      rw [abs_of_neg (by linarith only [hc', hn2']), abs_of_neg (by linarith only [hc', hn2', hk0])]
      linarith only [hk0]
    obtain ⟨ff, vf⟩ := sub_int_exact32 fx fc (M := -(k : ℤ)) (by rw [vc]; push_cast; ring) hv (by
        have : (1 / 2 : ℝ) ≤ |val x| := by
          rw [abs_of_neg (by linarith only [hc', hn2', hk0])]; linarith only [hc', hn2', hk0]
        linarith only [this]) (by rw [abs_le]; constructor <;> linarith only [hx1, hx2])
    push_cast at vf
    rw [sub_neg_eq_add] at vf
    have hn17 : (-17 : ℝ) ≤ n := by
      have : (-18 : ℝ) < n := by linarith only [hx1, hn2']
      have : (-18 : ℤ) < n := by exact_mod_cast this
      have : (-17 : ℤ) ≤ n := by omega
      exact_mod_cast this
    refine ⟨ff, vf, ?_, ?_⟩
    · rw [vf, abs_of_neg (by linarith only [hc', hn2'])]; linarith only [hc', hn2']
    · rw [vf, abs_of_neg (by linarith only [hc', hn2'])]; linarith only [hn1', hn17]
  · have hge : ¬ val r < val (f64w (mfNA.getD k 0)) := by
      rw [va, hr]; have : (-n : ℝ) ≤ k := by
        have : -n ≤ (k : ℤ) := not_lt.1 hc
        exact_mod_cast this
      linarith only [this]
    rw [ite_f (fun h => hge ((ltd fr fa).1 h)), ite_f hc]
    exact ⟨f1, v1, by rw [v1]; norm_num, by rw [v1]; linarith only [hk16]⟩

/-- A product with the slots from `m` on masked to `1`. -/
private theorem prod_maskN (g : ℕ → ℝ) {m N : ℕ} (hm : m ≤ N) :
    ∏ k ∈ Finset.range N, (if k < m then g k else 1) = ∏ k ∈ Finset.range m, g k := by
  rw [← Finset.prod_filter]
  congr 1
  ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

private theorem take_map_range (f : ℕ → Binary64) (i N : ℕ) :
    (((List.range N).map f).take i).map val = (List.range (min i N)).map (fun k => val (f k)) := by
  rw [← List.map_take, List.take_range, List.map_map]; rfl

/-- `|∏_{k<m} g k|` from `(1/2)^m` to `∏_{k<N} b k`, `m ≤ N`, for `1/2 ≤ |g k| ≤ b k`. -/
private theorem prod_bounds (g b : ℕ → ℝ) {N : ℕ} (hg : ∀ k < N, 1 / 2 ≤ |g k| ∧ |g k| ≤ b k)
    (hb : ∀ k < N, 1 ≤ b k) {m : ℕ} (hm : m ≤ N) :
    (1 / 2) ^ N ≤ |∏ k ∈ Finset.range m, g k| ∧ |∏ k ∈ Finset.range m, g k| ≤ ∏ k ∈ Finset.range N, b k := by
  rw [Finset.abs_prod]
  constructor
  · have h1 : ∏ k ∈ Finset.range m, (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range m, |g k| :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun k hk =>
        (hg k (by have := Finset.mem_range.1 hk; omega)).1
    rw [Finset.prod_const, Finset.card_range] at h1
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans h1
  · have h1 : ∏ k ∈ Finset.range m, |g k| ≤ ∏ k ∈ Finset.range m, b k :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk =>
        (hg k (by have := Finset.mem_range.1 hk; omega)).2
    refine h1.trans ?_
    have hpos : ∀ j ≤ N, 0 ≤ ∏ k ∈ Finset.range j, b k := fun j hj =>
      Finset.prod_nonneg fun k hk => by
        have := hb k (by have := Finset.mem_range.1 hk; omega); linarith only [this]
    induction N, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ N hmN ih =>
      rw [Finset.prod_range_succ]
      have h0 := hpos N (by omega)
      have e := ih (fun k hk => hg k (by omega)) (fun k hk => hb k (by omega))
        (fun j hj => hpos j (by omega))
      have := mul_le_mul_of_nonneg_left (hb N (by omega)) h0
      linarith only [e, this]

private theorem ddr_mono {h l : Binary64} {V ε c ε' c' : ℝ} (hd : DDR h l V ε c) (hε : ε ≤ ε')
    (hc : c ≤ c') : DDR h l V ε' c' := by
  obtain ⟨a, b, e1, e2⟩ := hd
  exact ⟨a, b, e1.trans (mul_le_mul_of_nonneg_right hε (abs_nonneg _)),
    e2.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))⟩

private theorem zero_spec : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  have h := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at h; exact h

/-- **The product for `n ≥ 1`.** -/
theorem lgPi_pos (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : |val x| < 17 / 2) {n : ℤ}
    (hn : |val x - n| ≤ 1 / 2) (fr : Fin64 (tgR x)) (vr : val (tgR x) = n) (hn1 : 1 ≤ n) :
    DDR (ddChain nf (f64w Tgamma.wOne64, f64w 0) ((List.range 7).map (lgFacP x (tgR x)))).1
      (ddChain nf (f64w Tgamma.wOne64, f64w 0) ((List.range 7).map (lgFacP x (tgR x)))).2
      (∏ k ∈ Finset.range (n - 1).toNat, (val x - (k + 1))) (1 / 2 ^ 88) (1 / 2 ^ 46) ∧
    1 / 2 ^ 7 ≤ ∏ k ∈ Finset.range (n - 1).toNat, (val x - (k + 1)) ∧
    ∏ k ∈ Finset.range (n - 1).toNat, (val x - (k + 1)) ≤ 2 ^ 51 := by
  have hn8 : n ≤ 8 := by
    have h1 := (abs_le.1 hn).1
    have h2 := (abs_lt.1 hx).2
    have : (n : ℝ) < 9 := by linarith only [h1, h2]
    have : n < 9 := by exact_mod_cast this
    omega
  set fs := (List.range 7).map (lgFacP x (tgR x)) with hfs
  set g : ℕ → ℝ := fun k => val (lgFacP x (tgR x) k)
  have hg : ∀ k < 7, 1 / 2 ≤ |g k| ∧ |g k| ≤ 8 := fun k hk => by
    obtain ⟨-, -, a, b⟩ := lgFacP_spec fx fr vr hn hx hk; exact ⟨a, b⟩
  have hprod : (fs.map val).prod = ∏ k ∈ Finset.range (n - 1).toNat, (val x - (k + 1)) := by
    rw [hfs, List.map_map, list_prod_range]
    rw [← prod_maskN (fun k => val x - (k + 1)) (show (n - 1).toNat ≤ 7 by omega)]
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨-, v, -⟩ := lgFacP_spec fx fr vr hn hx (Finset.mem_range.1 hk)
    simp only [Function.comp, v]
    congr 1
    apply propext; omega
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨f0, v0⟩ := zero_spec
  have hD : DDR (f64w Tgamma.wOne64) (f64w 0) 1 0 0 :=
    ⟨f1, f0, by rw [v1, v0]; norm_num, by rw [v0]; norm_num⟩
  have hpre : ∀ i ≤ fs.length, 1 / 2 ^ 98 ≤ |1 * ((fs.take i).map val).prod| ∧
      |1 * ((fs.take i).map val).prod| ≤ 2 ^ 58 := by
    intro i hi
    rw [hfs, take_map_range, one_mul, list_prod_range]
    obtain ⟨a, b⟩ := prod_bounds g (fun _ => 8) hg (fun _ _ => by norm_num) (min_le_right i 7)
    simp only [Finset.prod_const, Finset.card_range] at b
    exact ⟨le_trans (by norm_num) a, b.trans (by norm_num)⟩
  have hch := ddChain_spec' nf fs hD (fun f hf => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
      obtain ⟨a, -, b, c⟩ := lgFacP_spec fx fr vr hn hx (List.mem_range.1 hk)
      exact ⟨a, le_trans (by norm_num) b, c.trans (by norm_num)⟩)
    le_rfl le_rfl (by rw [hfs]; simp only [List.length_map, List.length_range]; norm_num)
    (by rw [hfs]; simp only [List.length_map, List.length_range]; norm_num) hpre
  rw [one_mul, hprod] at hch
  have hl : (fs.length : ℝ) = 7 := by rw [hfs]; simp
  rw [hl] at hch
  have hb := prod_bounds g (fun _ => 8) hg (fun _ _ => by norm_num) (show (n - 1).toNat ≤ 7 by omega)
  simp only [Finset.prod_const, Finset.card_range] at hb
  have hP : ∏ k ∈ Finset.range (n - 1).toNat, g k = ∏ k ∈ Finset.range (n - 1).toNat, (val x - (k + 1)) :=
    Finset.prod_congr rfl fun k hk => by
      obtain ⟨-, v, -⟩ := lgFacP_spec fx fr vr hn hx (show k < 7 by have := Finset.mem_range.1 hk; omega)
      show val (lgFacP x (tgR x) k) = _
      rw [v, ite_t (by have := Finset.mem_range.1 hk; omega)]
  rw [hP] at hb
  have hpos : 0 < ∏ k ∈ Finset.range (n - 1).toNat, (val x - (k + 1)) :=
    Finset.prod_pos fun k hk => by
      have hk' := Finset.mem_range.1 hk
      have : (k : ℝ) + 2 ≤ n := by
        have : (k : ℤ) + 2 ≤ n := by omega
        exact_mod_cast this
      linarith only [this, (abs_le.1 hn).1]
  rw [abs_of_pos hpos] at hb
  exact ⟨ddr_mono hch (by norm_num) (by norm_num), le_trans (by norm_num) hb.1, hb.2.trans (by norm_num)⟩

/-- **The product for `n ≤ 0`.** -/
theorem lgPi_neg (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx1 : -35 / 2 < val x)
    {n : ℤ} (hn : |val x - n| ≤ 1 / 2) (hn0 : n ≤ 0) (fr : Fin64 (tgR x))
    (vr : val (tgR x) = n) (ft : Fin64 (tgTt x)) (vt : val (tgTt x) = val x - n)
    (ht0 : 1 / 2 ^ 56 ≤ |val x - n|) :
    DDR (ddChain nf (tgTt x, f64w 0) ((List.range 17).map (lgFacN x (tgR x)))).1
      (ddChain nf (tgTt x, f64w 0) ((List.range 17).map (lgFacN x (tgR x)))).2
      ((val x - n) * ∏ k ∈ Finset.range (-n).toNat, (val x + k)) (1 / 2 ^ 88) (1 / 2 ^ 46) ∧
    1 / 2 ^ 73 ≤ |(val x - n) * ∏ k ∈ Finset.range (-n).toNat, (val x + k)| ∧
    |(val x - n) * ∏ k ∈ Finset.range (-n).toNat, (val x + k)| ≤ 2 ^ 51 := by
  have hn17 : -17 ≤ n := by
    have : (-18 : ℝ) < n := by linarith only [hx1, (abs_le.1 hn).2]
    have : (-18 : ℤ) < n := by exact_mod_cast this
    omega
  have hx2 : val x ≤ 1 / 2 := by
    have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    linarith only [this, (abs_le.1 hn).2]
  set fs := (List.range 17).map (lgFacN x (tgR x)) with hfs
  set g : ℕ → ℝ := fun k => val (lgFacN x (tgR x) k)
  set b : ℕ → ℝ := fun k => 35 / 2 - k
  have hg : ∀ k < 17, 1 / 2 ≤ |g k| ∧ |g k| ≤ b k := fun k hk => by
    obtain ⟨-, -, a, c⟩ := lgFacN_spec fx fr vr hn hx1 hx2 hk; exact ⟨a, c⟩
  have hb1 : ∀ k < 17, 1 ≤ b k := fun k hk => by
    have : (k : ℝ) ≤ 16 := by exact_mod_cast (show k ≤ 16 by omega)
    show (1 : ℝ) ≤ 35 / 2 - k; linarith only [this]
  have hB : ∏ k ∈ Finset.range 17, b k ≤ 2 ^ 52 := by
    simp only [b, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
  have ht := abs_le.1 hn
  have hprod : (fs.map val).prod = ∏ k ∈ Finset.range (-n).toNat, (val x + k) := by
    rw [hfs, List.map_map, list_prod_range]
    rw [← prod_maskN (fun k => val x + k) (show (-n).toNat ≤ 17 by omega)]
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨-, v, -⟩ := lgFacN_spec fx fr vr hn hx1 hx2 (Finset.mem_range.1 hk)
    simp only [Function.comp, v]
    congr 1
    apply propext; omega
  obtain ⟨f0, v0⟩ := zero_spec
  have hD : DDR (tgTt x) (f64w 0) (val x - n) 0 0 :=
    ⟨ft, f0, by rw [vt, v0]; norm_num, by rw [v0]; norm_num⟩
  have hpre : ∀ i ≤ fs.length, 1 / 2 ^ 98 ≤ |(val x - n) * ((fs.take i).map val).prod| ∧
      |(val x - n) * ((fs.take i).map val).prod| ≤ 2 ^ 58 := by
    intro i hi
    rw [hfs, take_map_range, list_prod_range, abs_mul]
    obtain ⟨a, c⟩ := prod_bounds g b hg hb1 (min_le_right i 17)
    have hP0 := abs_nonneg (∏ k ∈ Finset.range (min i 17), g k)
    constructor
    · have := mul_le_mul ht0 a (by norm_num) (abs_nonneg _)
      exact le_trans (by norm_num) this
    · have := mul_le_mul (abs_le.2 ht) (c.trans hB) hP0 (by norm_num)
      exact this.trans (by norm_num)
  have hch := ddChain_spec' nf fs hD (fun f hf => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
      obtain ⟨a, -, c, d⟩ := lgFacN_spec fx fr vr hn hx1 hx2 (List.mem_range.1 hk)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact ⟨a, le_trans (by norm_num) c, d.trans (by linarith only [hk0])⟩)
    le_rfl le_rfl (by rw [hfs]; simp only [List.length_map, List.length_range]; norm_num)
    (by rw [hfs]; simp only [List.length_map, List.length_range]; norm_num) hpre
  rw [hprod] at hch
  have hl : (fs.length : ℝ) = 17 := by rw [hfs]; simp
  rw [hl] at hch
  have hb := prod_bounds g b hg hb1 (show (-n).toNat ≤ 17 by omega)
  have hP : ∏ k ∈ Finset.range (-n).toNat, g k = ∏ k ∈ Finset.range (-n).toNat, (val x + k) :=
    Finset.prod_congr rfl fun k hk => by
      obtain ⟨-, v, -⟩ := lgFacN_spec fx fr vr hn hx1 hx2
        (show k < 17 by have := Finset.mem_range.1 hk; omega)
      show val (lgFacN x (tgR x) k) = _
      rw [v, ite_t (by have := Finset.mem_range.1 hk; omega)]
  rw [hP] at hb
  refine ⟨ddr_mono hch (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [abs_mul]
    have := mul_le_mul ht0 hb.1 (by norm_num) (abs_nonneg _)
    exact le_trans (by norm_num) this
  · rw [abs_mul]
    have := mul_le_mul (abs_le.2 ht) (hb.2.trans hB) (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)

end Mathri.Lgamma
