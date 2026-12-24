/-
**The middle path** of the fast binary64 `tgamma`, `2^-106 ≤ |x| < 8.5` (`tgFastMid_spec`): within
`2^-66·|Γ(x)|`. The reduction is exact, the cell within `11·2^-72` (`tgFCell_spec`), the chains as
p0's (`ddChain_spec`), and the quotient for `n ≤ 0` (`fd_div`, also for tiny `x`).
-/
module

public import Mathri.Tgamma.F64.CR.FastCellT
public import Mathri.Tgamma.F64.CR.FastDiv
public import Mathri.Tgamma.F64.Chain
import Mathri.Tgamma.F64.CR.FastSlots
import Mathri.Tgamma.F64.MidPos
import Mathri.Tgamma.F64.MidNeg

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Lgamma (fw)

set_option exponentiation.threshold 2000

/-- The chain for `n ≥ 1`. -/
private theorem mid_pos (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : |val x| < 17 / 2) {M : ℤ}
    (hM : |val x - M| ≤ 1 / 2) (hM1 : 1 ≤ M) {g : Binary64 × Binary64} (fg1 : Fin64 g.1)
    (fg2 : Fin64 g.2)
    (hg : |val g.1 + val g.2 - Real.Gamma (1 + (val x - M))| ≤
      11 / 2 ^ 72 * Real.Gamma (1 + (val x - M)))
    (hgl : |val g.2| ≤ 1 / 2 ^ 47 * |val g.1|)
    (hG : 87 / 100 ≤ Real.Gamma (1 + (val x - M))) (hG2 : Real.Gamma (1 + (val x - M)) ≤ 2) :
    let r := ddChain nf g ((List.range 8).map fun j =>
      if j < M.toNat - 1 then x - f64w (facPC.getD j 0) else f64w wOne64)
    DDR r.1 r.2 (Real.Gamma (val x)) (1 / 2 ^ 66) (1 / 2 ^ 45) := by
  intro r
  obtain ⟨hM1', hM2'⟩ := abs_le.1 hM
  set G := Real.Gamma (1 + (val x - M)) with hGd
  have G0 : 0 ≤ G := by linarith only [hG]
  have hM8 : M ≤ 8 := by
    have h2 := (abs_lt.1 hx).2
    have : (M : ℝ) < 9 := by linarith only [hM1', h2]
    have : M < 9 := by exact_mod_cast this
    omega
  set m := M.toNat - 1 with hm
  have hm7 : m ≤ 7 := by omega
  have hfac : ∀ j < m, Fin64 (x - f64w (facPC.getD j 0)) ∧
      val (x - f64w (facPC.getD j 0)) = val x - (j + 1) ∧
      1 / 2 ≤ |val x - (j + 1)| ∧ |val x - (j + 1)| ≤ 9 := by
    intro j hj
    have hjM : (j : ℤ) + 2 ≤ M := by omega
    have hjM' : (j : ℝ) + 2 ≤ M := by exact_mod_cast hjM
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have xp : 0 < val x := by linarith only [hjM', hM1', j0]
    have xj : 0 < val x - (j + 1) := by linarith only [hjM', hM1']
    obtain ⟨fr, vr⟩ := (fac_vals (show j < 8 by omega)).1
    obtain ⟨ff, vf⟩ := sub_int_exact fx fr (M := j + 1) (by rw [vr]; push_cast; ring)
      (by
        push_cast
        rw [abs_of_pos xj, abs_of_pos xp]
        linarith only [j0])
      (by
        rw [abs_of_pos xp]
        have n : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
        linarith only [n, hjM', hM1', j0])
      (by linarith only [hx])
    push_cast at vf
    refine ⟨ff, vf, ?_, ?_⟩
    · rw [abs_of_pos xj]; linarith only [hjM', hM1']
    · rw [abs_of_pos xj]
      have h2 := (abs_lt.1 hx).2
      linarith only [h2, j0]
  set fs := (List.range 8).map fun j =>
    if j < m then x - f64w (facPC.getD j 0) else f64w wOne64 with hfs
  have hfsl : fs.length = 8 := by rw [hfs, List.length_map, List.length_range]
  have hff : ∀ f ∈ fs, Fin64 f ∧ 1 / 2 ≤ |val f| ∧ |val f| ≤ 9 := by
    intro f hf
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hf
    split_ifs with hj
    · obtain ⟨a, b, c, d⟩ := hfac j hj
      exact ⟨a, by rw [b]; exact c, by rw [b]; exact d⟩
    · obtain ⟨fo, vo⟩ := one_vals
      exact ⟨fo, by rw [vo]; norm_num, by rw [vo]; norm_num⟩
  have hd : DDR g.1 g.2 G (11 / 2 ^ 72) (1 / 2 ^ 47) :=
    ⟨fg1, fg2, by rw [abs_of_nonneg G0]; exact hg, hgl⟩
  have hch := ddChain_spec nf fs hd hff (by positivity) (by positivity)
    (by
      rw [hfsl]; norm_num)
    (by
      rw [hfsl]; norm_num)
    (by
      rw [hfsl, abs_of_nonneg G0]
      have h := mul_le_mul_of_nonneg_right hG (show (0 : ℝ) ≤ (1 / 2) ^ 8 by positivity)
      exact le_trans (by norm_num) h)
    (by
      rw [hfsl, abs_of_nonneg G0]
      have h := mul_le_mul_of_nonneg_right hG2 (show (0 : ℝ) ≤ 9 ^ 8 by positivity)
      exact le_trans h (by norm_num))
  have hprod : G * (fs.map val).prod = Real.Gamma (val x) := by
    have e : (fs.map val).prod = ∏ k ∈ Finset.range (M - 1).toNat, (val x - (k + 1)) := by
      rw [hfs, List.map_map, list_prod_range,
        show (M - 1).toNat = m by omega,
        ← prod_pad (fun k : ℕ => val x - (k + 1)) (show m ≤ 8 by omega)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Function.comp]
      split_ifs with hj
      · exact (hfac j hj).2.1
      · exact one_vals.2
    rw [e, hGd]
    exact (gamma_pos hM hM1).symm
  rw [hprod, hfsl] at hch
  obtain ⟨a, b, c, d⟩ := hch
  refine ⟨a, b, c.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)),
    d.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
  · norm_num
  · norm_num

/-- The denominator for `n ≤ 0`: `t·x·(x + 1)…(x - n - 1)`. -/
private theorem mid_den (nf : Bool) {x : Binary64} (fx : Fin64 x)
    (hx0 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|) (hx : |val x| < 17 / 2) {M : ℤ}
    (hM : |val x - M| ≤ 1 / 2) (hM0 : M ≤ 0) (hne : val x ≠ M) {t : Binary64} (ft : Fin64 t)
    (vt : val t = val x - M) :
    let D := ddChain nf (t, fw 0) ((List.range 8).map fun j =>
      if j < (-M).toNat then x - f64w (facNC.getD j 0) else f64w wOne64)
    let V := (val x - M) * ∏ k ∈ Finset.range (-M).toNat, (val x + k)
    DDR D.1 D.2 V (1 / 2 ^ 89) (1 / 2 ^ 48) ∧ 1 / 2 ^ 107 ≤ |V| ∧ |V| ≤ 2 ^ 26 := by
  intro D V
  obtain ⟨hM1', hM2'⟩ := abs_le.1 hM
  have hM8 : -8 ≤ M := by
    have h2 := (abs_lt.1 hx).1
    have : (-9 : ℝ) < M := by linarith only [hM2', h2]
    have : -9 < M := by exact_mod_cast this
    omega
  set m := (-M).toNat with hm
  have hm8 : m ≤ 8 := by omega
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at v0
  change Fin64 (fw 0) at f0
  change val (fw 0) = 0 at v0
  have ht0 : val x - M ≠ 0 := sub_ne_zero.2 hne
  have htlo : 1 / 2 ^ 106 ≤ |val x - M| ∧ (M ≠ 0 → 1 / 2 ^ 56 ≤ |val x - M|) := by
    have e : (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 := by norm_num
    have key : M ≠ 0 → 1 / 2 ^ 56 ≤ |val x - M| := by
      intro h
      have hx1 : 1 / 2 ≤ |val x| := by
        have h1 : (1 : ℝ) ≤ |(M : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
        have := abs_sub_abs_le_abs_sub (M : ℝ) (val x)
        rw [abs_sub_comm] at this
        linarith only [this, h1, hM]
      exact t_lower fx (le_trans (by norm_num) hx1) hM hne
    refine ⟨?_, key⟩
    by_cases h : M = 0
    · rw [h, Int.cast_zero, sub_zero, ← e]; exact hx0
    · exact le_trans (by norm_num) (key h)
  have htu : |val x - M| ≤ 1 / 2 := hM
  -- the factors
  have hfac : ∀ j < m, Fin64 (x - f64w (facNC.getD j 0)) ∧
      val (x - f64w (facNC.getD j 0)) = val x + j ∧
      1 / 2 ≤ |val x + j| ∧ |val x + j| ≤ 9 := by
    intro j hj
    have hjM : (j : ℤ) + 1 ≤ -M := by omega
    have hjM' : (j : ℝ) + 1 ≤ -M := by exact_mod_cast hjM
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have xn : val x < 0 := by linarith only [hjM', hM2', j0]
    have xj : val x + j < 0 := by linarith only [hjM', hM2']
    obtain ⟨fr, vr⟩ := (fac_vals (show j < 8 by omega)).2.1
    obtain ⟨ff, vf⟩ := sub_int_exact fx fr (M := -j) (by rw [vr]; push_cast; ring)
      (by
        push_cast
        rw [sub_neg_eq_add, abs_of_neg xj, abs_of_neg xn]
        linarith only [j0])
      (by
        rw [abs_of_neg xn]
        have n : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
        linarith only [n, hjM', hM2', j0])
      (by linarith only [hx])
    push_cast at vf
    rw [sub_neg_eq_add] at vf
    have hb := (abs_lt.1 hx).1
    refine ⟨ff, vf, ?_, ?_⟩
    · rw [abs_of_neg xj]; linarith only [hjM', hM2']
    · rw [abs_of_neg xj]; linarith only [hb, j0]
  set fs := (List.range 8).map fun j =>
    if j < m then x - f64w (facNC.getD j 0) else f64w wOne64 with hfs
  have hfsl : fs.length = 8 := by rw [hfs, List.length_map, List.length_range]
  have hff : ∀ f ∈ fs, Fin64 f ∧ 1 / 2 ≤ |val f| ∧ |val f| ≤ 9 := by
    intro f hf
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hf
    split_ifs with hj
    · obtain ⟨a, b, c, d⟩ := hfac j hj
      exact ⟨a, by rw [b]; exact c, by rw [b]; exact d⟩
    · obtain ⟨fo, vo⟩ := one_vals
      exact ⟨fo, by rw [vo]; norm_num, by rw [vo]; norm_num⟩
  have hprod : (fs.map val).prod = ∏ k ∈ Finset.range m, (val x + k) := by
    rw [hfs, List.map_map, list_prod_range,
      ← prod_pad (fun k : ℕ => val x + k) (show m ≤ 8 by omega)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp]
    split_ifs with hj
    · exact (hfac j hj).2.1
    · exact one_vals.2
  have hP := prod_neg_bounds hM hM0 hM8
  rw [← hm] at hP
  obtain ⟨P1, P2⟩ := hP
  have hV : V = (val x - M) * ∏ k ∈ Finset.range m, (val x + k) := rfl
  have V1 : 1 / 2 ^ 107 ≤ |V| := by
    rw [hV, abs_mul]
    have h := mul_le_mul htlo.1 P1 (by norm_num) (abs_nonneg _)
    exact le_trans (by norm_num) h
  have V2 : |V| ≤ 2 ^ 26 := by
    rw [hV, abs_mul]
    have h := mul_le_mul htu P2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact le_trans h (by norm_num)
  refine ⟨?_, V1, V2⟩
  have hd : DDR t (fw 0) (val x - M) 0 0 :=
    ⟨ft, f0, by rw [v0, add_zero, vt, sub_self, abs_zero, zero_mul], by
      rw [v0, abs_zero, zero_mul]⟩
  by_cases h0 : M = 0
  · have m0 : m = 0 := by omega
    have eD : D = ddChain nf (t, fw 0) (List.replicate 8 (f64w wOne64)) := by
      show ddChain nf (t, fw 0) fs = _
      rw [hfs, m0]
      simp only [Nat.not_lt_zero, ↓reduceIte, List.map_const', List.length_range]
    have eV : V = val x - M := by rw [hV, m0, Finset.prod_range_zero, mul_one]
    have tl : 1 / 2 ^ 400 ≤ |val t| := by
      rw [vt]
      have n : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 106 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact n.trans htlo.1
    have tu : |val t| ≤ 2 ^ 64 := by
      rw [vt]; exact htu.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))
    have l1 : |val (fw 0)| ≤ 2 ^ 64 := by rw [v0, abs_zero]; positivity
    have o := ddChain_ones nf 8 ft f0 tl tu l1
    rw [← eD] at o
    obtain ⟨a, b, c, d⟩ := o
    refine ⟨a, b, ?_, ?_⟩
    · rw [c, d, v0, add_zero, eV, vt, sub_self, abs_zero]; positivity
    · rw [d, v0, abs_zero]; positivity
  have ht56 := htlo.2 h0
  have hch := ddChain_spec nf fs hd hff le_rfl le_rfl
    (by rw [hfsl, zero_add]; norm_num)
    (by rw [hfsl, zero_add]; norm_num)
    (by
      rw [hfsl]
      have h := mul_le_mul_of_nonneg_right ht56 (show (0 : ℝ) ≤ (1 / 2) ^ 8 by positivity)
      exact le_trans (by norm_num) h)
    (by
      rw [hfsl]
      have h := mul_le_mul_of_nonneg_right htu (show (0 : ℝ) ≤ 9 ^ 8 by positivity)
      exact le_trans h (by norm_num))
  rw [hprod, ← hV, hfsl, zero_add, zero_add] at hch
  obtain ⟨a, b, c, d⟩ := hch
  refine ⟨a, b, c.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)),
    d.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
  · norm_num
  · norm_num

/-- **The middle path**: within `2^-66·|Γ(x)|` (measured `2^-72.6`). -/
theorem tgFastMid_spec (nf : Bool) {x : Binary64} (fx : Fin64 x)
    (hx0 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|) (hx : |val x| < 17 / 2) (hint : ∀ k : ℤ, val x ≠ k) :
    Mathri.Tgamma.DDR (tgFastMid nf x).1 (tgFastMid nf x).2 (Real.Gamma (val x)) (1 / 2 ^ 66)
      (1 / 2 ^ 45) := by
  have hx49 : |val x| ≤ 2 ^ 49 := hx.le.trans (by norm_num)
  obtain ⟨M, hM, fr, vr, vi⟩ := rnd52_spec fx hx49
  obtain ⟨ft, vt⟩ := sub_rint_exact fx fr vr hM
  have htb : |val (x - (rnd52 x).1)| ≤ 1 / 2 := by rw [vt]; exact hM
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := tgFCell_spec nf ft htb
  rw [vt] at g3 g5 g6
  set t := x - (rnd52 x).1 with ht
  set g := tgFCell nf t with hg
  set G := Real.Gamma (1 + (val x - M)) with hGd
  have G0 : 0 < G := by linarith only [g5]
  -- the high part of the cell
  have gh : 1 / 2 ≤ |val g.1| ∧ |val g.1| ≤ 4 := by
    have h1 := abs_sub_abs_le_abs_sub (val g.1 + val g.2) G
    have h2 := abs_sub_abs_le_abs_sub G (val g.1 + val g.2)
    rw [abs_sub_comm G] at h2
    have h3 := abs_add_le (val g.1) (val g.2)
    have h4 : |val g.1| ≤ |val g.1 + val g.2| + |val g.2| := by
      have := abs_sub (val g.1 + val g.2) (val g.2)
      rwa [add_sub_cancel_right] at this
    rw [abs_of_pos G0] at h1 h2
    have h5 : 11 / 2 ^ 72 * G ≤ 1 / 100 := by
      have := mul_le_mul_of_nonneg_left g6 (show (0 : ℝ) ≤ 11 / 2 ^ 72 by positivity)
      exact this.trans (by norm_num)
    have n : (1 : ℝ) / 2 ^ 48 ≤ 1 / 100 := by norm_num
    constructor <;> linarith only [h1, h2, h3, h4, h5, n, g3, g4, g5, g6]
  have gl : |val g.2| ≤ 1 / 2 ^ 47 * |val g.1| := by
    have := mul_le_mul_of_nonneg_left gh.1 (show (0 : ℝ) ≤ 1 / 2 ^ 47 by positivity)
    exact g4.trans (le_trans (by norm_num) this)
  have hpos : (f64w wHalf64 < (rnd52 x).1) ↔ 1 ≤ M := by
    obtain ⟨fh, vh⟩ := half_vals
    rw [lt_iff fh fr, vh, vr]
    constructor
    · intro h
      have : (0 : ℝ) < M := by linarith only [h]
      have : 0 < M := by exact_mod_cast this
      omega
    · intro h
      have : (1 : ℝ) ≤ M := by exact_mod_cast h
      linarith only [this]
  by_cases h1 : 1 ≤ M
  · have eq : tgFastMid nf x = ddChain nf g ((List.range 8).map fun j =>
        if j < M.toNat - 1 then x - f64w (facPC.getD j 0) else f64w wOne64) := by
      have e := List.map_congr_left (l := List.range 8) (f := tgFac true x (rnd52 x).1)
        fun j hj => slot_pos fr vr (List.mem_range.1 hj)
      unfold tgFastMid
      simp only [hpos.2 h1, decide_true, ↓reduceIte, ← ht, ← hg, e]
    rw [eq]
    exact mid_pos nf fx hx hM h1 g1 g2 g3 gl g5 g6
  have eq : tgFastMid nf x =
      ddDiv nf g.1 g.2
        (ddChain nf (t, fw 0) ((List.range 8).map fun j =>
          if j < (-M).toNat then x - f64w (facNC.getD j 0) else f64w wOne64)).1
        (ddChain nf (t, fw 0) ((List.range 8).map fun j =>
          if j < (-M).toNat then x - f64w (facNC.getD j 0) else f64w wOne64)).2 := by
    have e := List.map_congr_left (l := List.range 8) (f := tgFac false x (rnd52 x).1)
      fun j hj => slot_neg fr vr (List.mem_range.1 hj)
    have hp : ¬ f64w wHalf64 < (rnd52 x).1 := fun h => h1 (hpos.1 h)
    unfold tgFastMid
    simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, ← ht, ← hg, e]
  rw [eq]
  have hM0 : M ≤ 0 := by omega
  obtain ⟨⟨d1, d2, d3, d4⟩, V1, V2⟩ := mid_den nf fx hx0 hx hM hM0 (hint M) ft vt
  have dh := ddr_h (show DDR _ _ _ (1 / 2 ^ 89) (1 / 2 ^ 48) from ⟨d1, d2, d3, d4⟩)
    (by norm_num) (by norm_num)
  set D := ddChain nf (t, fw 0) ((List.range 8).map fun j =>
    if j < (-M).toNat then x - f64w (facNC.getD j 0) else f64w wOne64) with hD
  set V := (val x - M) * ∏ k ∈ Finset.range (-M).toNat, (val x + k) with hV
  have V0 : V ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) V1)
  have dh1 : 1 / 2 ^ 110 ≤ |val D.1| := by
    have n : (1 : ℝ) / 2 ^ 110 ≤ 1 / 2 ^ 107 / 2 := by norm_num
    linarith only [n, V1, dh.1]
  have dh2 : |val D.1| ≤ 2 ^ 40 := by
    have n : (2 : ℝ) * 2 ^ 26 ≤ 2 ^ 40 := by norm_num
    linarith only [n, V2, dh.2]
  have nh0 : 1 / 2 ^ 60 ≤ |val g.1| := le_trans (by norm_num) gh.1
  have nh1 : |val g.1| ≤ 2 ^ 20 := gh.2.trans (by norm_num)
  obtain ⟨q1, q2, qe, ql⟩ := fd_div nf g1 g2 d1 d2 nh0 nh1 dh1 dh2
    (α := 1 / 2 ^ 47) (β := 1 / 2 ^ 48) (by norm_num) (by norm_num) gl d4
  have hΓ : Real.Gamma (val x) = G / V := by
    have h := gamma_neg (X := val x) (n := M) (fun j _ => hint j) hM0
    rw [← hGd, ← hV] at h
    rw [h, mul_div_assoc, div_self V0, mul_one]
  have hr := fd_ratio (N := G) (N' := val g.1 + val g.2) (D := V) (D' := val D.1 + val D.2)
    (e₁ := 11 / 2 ^ 72) (e₂ := 1 / 2 ^ 89) V0 (by rw [abs_of_pos G0]; exact g3) d3
    (by positivity) (by norm_num)
  rw [← hΓ] at hr
  refine ⟨q1, q2, ?_, ql.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩
  set Q := val (ddDiv nf g.1 g.2 D.1 D.2).1 + val (ddDiv nf g.1 g.2 D.1 D.2).2 with hQ
  set R := (val g.1 + val g.2) / (val D.1 + val D.2) with hR
  set Γx := Real.Gamma (val x) with hΓx
  have h1 := abs_sub_le Q R Γx
  have h2 : |R| ≤ 101 / 100 * |Γx| := by
    have h3 := abs_sub_abs_le_abs_sub R Γx
    have h4 := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) * (11 / 2 ^ 72 + 1 / 2 ^ 89) ≤ 1 / 100 by norm_num) (abs_nonneg Γx)
    linarith only [h3, h4, hr]
  have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 85 by positivity)
  have h6 := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) / 2 ^ 85 * (101 / 100) + 2 * (11 / 2 ^ 72 + 1 / 2 ^ 89) ≤ 1 / 2 ^ 66 by
      norm_num) (abs_nonneg Γx)
  have e : (1 / 2 ^ 85 * (101 / 100) + 2 * (11 / 2 ^ 72 + 1 / 2 ^ 89)) * |Γx| =
      1 / 2 ^ 85 * (101 / 100 * |Γx|) + 2 * (11 / 2 ^ 72 + 1 / 2 ^ 89) * |Γx| := by ring
  linarith only [h1, h5, h6, e, qe, hr]

end Mathri.Tgamma
