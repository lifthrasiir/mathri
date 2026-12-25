/-
**The middle path** of the fast binary64 `tgamma`, `2^-106 ≤ |x| < 8.5` (`tgFastMid_spec`): within
`2^-66·|Γ(x)|`. The reduction is exact, the cell within `11·2^-72` (`tgFCell_spec`), the chains as
p0's (`ddChain_spec`; for `n ≥ 3` from `1`, then times the cell, `ddMul_spec`), and the quotient
with one reciprocal for `n ≤ 0` (`fd_divR`, also for tiny `x`).
-/
module

public import Mathri.Tgamma.F64.CR.FastCellT
public import Mathri.Tgamma.F64.CR.FastDivR
public import Mathri.Tgamma.F64.Chain
import Mathri.Tgamma.F64.CR.FastSlots
import Mathri.Tgamma.F64.MidPos
import Mathri.Tgamma.F64.MidNeg

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Lgamma (fw ddMul ddMul_spec)

set_option exponentiation.threshold 2000

/-- The word `0`. -/
private theorem zero_vals : Fin64 (fw 0) ∧ val (fw 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at v
  exact ⟨f, v⟩

/-- `3/2 < n` is `2 ≤ n`. -/
private theorem pos_two {r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) :
    (f64w (facPA.getD 0 0) < r) ↔ 2 ≤ M := by
  obtain ⟨-, -, ⟨fa, va⟩, -⟩ := fac_vals (show 0 < 8 by norm_num)
  rw [lt_iff fa fr, va, vr, Nat.cast_zero, zero_add]
  constructor
  · intro h
    have h1 : ((1 : ℤ) : ℝ) < M := by push_cast; linarith only [h]
    have : 1 < M := by exact_mod_cast h1
    omega
  · intro h
    have : (2 : ℝ) ≤ M := by exact_mod_cast h
    linarith only [this]

private theorem pos_three {r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) :
    (f64w (facPA.getD 1 0) < r) ↔ 3 ≤ M := by
  obtain ⟨-, -, ⟨fa, va⟩, -⟩ := fac_vals (show 1 < 8 by norm_num)
  rw [lt_iff fa fr, va, vr, Nat.cast_one]
  constructor
  · intro h
    have h1 : ((2 : ℤ) : ℝ) < M := by push_cast; linarith only [h]
    have : 2 < M := by exact_mod_cast h1
    omega
  · intro h
    have : (3 : ℝ) ≤ M := by exact_mod_cast h
    linarith only [this]

private theorem neg_one {r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) :
    (r < f64w (facNA.getD 0 0)) ↔ M ≤ -1 := by
  obtain ⟨-, -, -, ⟨fa, va⟩⟩ := fac_vals (show 0 < 8 by norm_num)
  rw [lt_iff fr fa, va, vr, Nat.cast_zero, sub_zero]
  constructor
  · intro h
    have h1 : (M : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith only [h]
    have : M < 0 := by exact_mod_cast h1
    omega
  · intro h
    have : (M : ℝ) ≤ -1 := by exact_mod_cast h
    linarith only [this]

private theorem neg_two {r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) :
    (r < f64w (facNA.getD 1 0)) ↔ M ≤ -2 := by
  obtain ⟨-, -, -, ⟨fa, va⟩⟩ := fac_vals (show 1 < 8 by norm_num)
  rw [lt_iff fr fa, va, vr, Nat.cast_one]
  constructor
  · intro h
    have h1 : (M : ℝ) < ((-1 : ℤ) : ℝ) := by push_cast; linarith only [h]
    have : M < -1 := by exact_mod_cast h1
    omega
  · intro h
    have : (M : ℝ) ≤ -2 := by exact_mod_cast h
    linarith only [this]

/-- The factors `x - (j + 1)` of the slots below `n - 1`. -/
private theorem mid_fac {x : Binary64} (fx : Fin64 x) (hx : |val x| < 17 / 2) {M : ℤ}
    (hM : |val x - M| ≤ 1 / 2) {j : ℕ} (hj : j < 8) (hjM : (j : ℤ) + 2 ≤ M) :
    Fin64 (x - f64w (facPC.getD j 0)) ∧ val (x - f64w (facPC.getD j 0)) = val x - (j + 1) ∧
      1 / 2 ≤ val x - (j + 1) ∧ val x - (j + 1) ≤ 9 := by
  obtain ⟨hM1', hM2'⟩ := abs_le.1 hM
  have hjM' : (j : ℝ) + 2 ≤ M := by exact_mod_cast hjM
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have xp : 0 < val x := by linarith only [hjM', hM1', j0]
  have xj : 0 < val x - (j + 1) := by linarith only [hjM', hM1']
  obtain ⟨fr, vr⟩ := (fac_vals hj).1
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
  · linarith only [hjM', hM1']
  · have h2 := (abs_lt.1 hx).2
    linarith only [h2, j0]

/-- The chain for `n ≥ 1`, from `1`: the product `(x - 1)…(x - n + 1)`. -/
private theorem mid_chain (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : |val x| < 17 / 2) {M : ℤ}
    (hM : |val x - M| ≤ 1 / 2) (hM1 : 1 ≤ M) :
    let P := ddChain nf (f64w wOne64, fw 0) ((List.range 8).map fun j =>
      if j < M.toNat - 1 then x - f64w (facPC.getD j 0) else f64w wOne64)
    let V := ∏ k ∈ Finset.range (M - 1).toNat, (val x - (k + 1))
    DDR P.1 P.2 V (8 / 2 ^ 93) (8 / 2 ^ 51) ∧ 1 / 2 ^ 8 ≤ V ∧ V ≤ 9 ^ 8 := by
  intro P V
  have hM8 : M ≤ 8 := by
    have h1 := (abs_le.1 hM).1
    have h2 := (abs_lt.1 hx).2
    have : (M : ℝ) < 9 := by linarith only [h1, h2]
    have : M < 9 := by exact_mod_cast this
    omega
  set m := M.toNat - 1 with hm
  have hm7 : m ≤ 7 := by omega
  have hfac : ∀ j < m, Fin64 (x - f64w (facPC.getD j 0)) ∧
      val (x - f64w (facPC.getD j 0)) = val x - (j + 1) ∧
      1 / 2 ≤ val x - (j + 1) ∧ val x - (j + 1) ≤ 9 :=
    fun j hj => mid_fac fx hx hM (by omega) (by omega)
  set fs := (List.range 8).map fun j =>
    if j < m then x - f64w (facPC.getD j 0) else f64w wOne64 with hfs
  have hfsl : fs.length = 8 := by rw [hfs, List.length_map, List.length_range]
  have hff : ∀ f ∈ fs, Fin64 f ∧ 1 / 2 ≤ |val f| ∧ |val f| ≤ 9 := by
    intro f hf
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hf
    split_ifs with hj
    · obtain ⟨a, b, c, d⟩ := hfac j hj
      have p : 0 ≤ val x - (j + 1) := le_trans (by norm_num) c
      exact ⟨a, by rw [b, abs_of_nonneg p]; exact c, by rw [b, abs_of_nonneg p]; exact d⟩
    · obtain ⟨fo, vo⟩ := one_vals
      exact ⟨fo, by rw [vo]; norm_num, by rw [vo]; norm_num⟩
  have eV : (fs.map val).prod = V := by
    show _ = ∏ k ∈ Finset.range (M - 1).toNat, (val x - (k + 1))
    rw [hfs, List.map_map, list_prod_range,
      show (M - 1).toNat = m by omega,
      ← prod_pad (fun k : ℕ => val x - (k + 1)) (show m ≤ 8 by omega)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp]
    split_ifs with hj
    · exact (hfac j hj).2.1
    · exact one_vals.2
  have em : (M - 1).toNat = m := by omega
  have V1 : 1 / 2 ^ 8 ≤ V := by
    have h : ∏ _k ∈ Finset.range m, (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range m, (val x - (k + 1)) :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num)
        fun j hj => (hfac j (Finset.mem_range.1 hj)).2.2.1
    rw [Finset.prod_const, Finset.card_range] at h
    show _ ≤ ∏ k ∈ Finset.range (M - 1).toNat, (val x - (k + 1))
    rw [em]
    refine le_trans ?_ h
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have V2 : V ≤ 9 ^ 8 := by
    have h : ∏ k ∈ Finset.range m, (val x - (k + 1)) ≤ ∏ _k ∈ Finset.range m, (9 : ℝ) :=
      Finset.prod_le_prod₀
        (fun j hj => le_trans (by norm_num) (hfac j (Finset.mem_range.1 hj)).2.2.1)
        fun j hj => (hfac j (Finset.mem_range.1 hj)).2.2.2
    rw [Finset.prod_const, Finset.card_range] at h
    show ∏ k ∈ Finset.range (M - 1).toNat, (val x - (k + 1)) ≤ _
    rw [em]
    exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨?_, V1, V2⟩
  obtain ⟨fo, vo⟩ := one_vals
  obtain ⟨f0, v0⟩ := zero_vals
  have hd : DDR (f64w wOne64) (fw 0) 1 0 0 :=
    ⟨fo, f0, by rw [vo, v0, add_zero, sub_self, abs_zero, zero_mul], by
      rw [v0, abs_zero, zero_mul]⟩
  have hch := ddChain_spec nf fs hd hff le_rfl le_rfl
    (by rw [hfsl]; norm_num)
    (by rw [hfsl]; norm_num)
    (by rw [hfsl, abs_one]; norm_num)
    (by rw [hfsl, abs_one]; norm_num)
  rw [eV, hfsl, one_mul, zero_add, zero_add] at hch
  exact hch

/-- The product of the cell and the chain. -/
private theorem mid_mul (nf : Bool) {g P : Binary64 × Binary64} {G V : ℝ}
    (hg : DDR g.1 g.2 G (11 / 2 ^ 72) (1 / 2 ^ 47)) (hG : 87 / 100 ≤ G) (hG2 : G ≤ 2)
    (hP : DDR P.1 P.2 V (8 / 2 ^ 93) (8 / 2 ^ 51)) (V1 : 1 / 2 ^ 8 ≤ V) (V2 : V ≤ 9 ^ 8) :
    DDR (ddMul nf g P).1 (ddMul nf g P).2 (G * V) (1 / 2 ^ 66) (1 / 2 ^ 45) := by
  have G0 : 0 < G := lt_of_lt_of_le (by norm_num) hG
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) V1
  have gh := ddr_h hg (by norm_num) (by norm_num)
  have Ph := ddr_h hP (by norm_num) (by norm_num)
  obtain ⟨fg1, fg2, ge, gl⟩ := hg
  obtain ⟨fP1, fP2, Pe, Pl⟩ := hP
  rw [abs_of_pos G0] at gh ge
  rw [abs_of_pos V0] at Ph Pe
  set A := |val g.1| with hA
  set B := |val P.1| with hB
  have A0 : 0 ≤ A := abs_nonneg _
  have B0 : 0 ≤ B := abs_nonneg _
  have Au : A ≤ 4 := gh.2.trans (by linarith only [hG2])
  have Bu : B ≤ 2 ^ 40 := by
    have n : (2 : ℝ) * 9 ^ 8 ≤ 2 ^ 40 := by norm_num
    linarith only [Ph.2, V2, n]
  have al : 1 / 2 ^ 47 * A ≤ 2 ^ 64 := by
    have n : (1 : ℝ) / 2 ^ 47 * 4 ≤ 2 ^ 64 := by norm_num
    linarith only [n, Au]
  have bl : 8 / 2 ^ 51 * B ≤ 2 ^ 64 := by
    have n : (8 : ℝ) / 2 ^ 51 * 2 ^ 40 ≤ 2 ^ 64 := by norm_num
    linarith only [n, Bu]
  obtain ⟨f1, f2, me, ml, -⟩ := ddMul_spec nf (a := g) (b := P) fg1 fg2 fP1 fP2 le_rfl gl le_rfl Pl
    (Au.trans (by norm_num)) al (Bu.trans (by norm_num)) bl
  rw [← hA, ← hB] at me ml
  set H := val (ddMul nf g P).1 + val (ddMul nf g P).2 with hH
  set X := G * V with hX
  have X0 : 0 < X := mul_pos G0 V0
  have Xlo : 1 / 2 ^ 9 ≤ X := by
    have h := mul_le_mul (show (1 / 2 : ℝ) ≤ G by linarith only [hG]) V1 (by positivity) G0.le
    exact le_trans (by norm_num) h
  have AB : A * B ≤ 4 * X := by
    have h := mul_le_mul gh.2 Ph.2 B0 (by positivity)
    have e : 2 * G * (2 * V) = 4 * X := by rw [hX]; ring
    linarith only [h, e]
  have AB0 : 0 ≤ A * B := mul_nonneg A0 B0
  have tiny : (1 : ℝ) / 2 ^ 280 ≤ 1 / 2 ^ 100 * X :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left Xlo (by positivity))
  have e1 : A * (8 / 2 ^ 51 * B) + 1 / 2 ^ 47 * A * B = (8 / 2 ^ 51 + 1 / 2 ^ 47) * (A * B) := by
    ring
  have e2 : 1 / 2 ^ 47 * A * (8 / 2 ^ 51 * B) = 1 / 2 ^ 47 * (8 / 2 ^ 51) * (A * B) := by ring
  -- the error of the product
  have h1 : |H - (val g.1 + val g.2) * (val P.1 + val P.2)| ≤ 1 / 2 ^ 80 * X := by
    refine me.trans ?_
    rw [e1, e2]
    have h := mul_le_mul_of_nonneg_left AB (show (0 : ℝ) ≤
      1 / 2 ^ 101 + 1 / 2 ^ 50 * (8 / 2 ^ 51 + 1 / 2 ^ 47) + 1 / 2 ^ 47 * (8 / 2 ^ 51) by
        positivity)
    have n := mul_le_mul_of_nonneg_right
      (show (1 / 2 ^ 101 + 1 / 2 ^ 50 * (8 / 2 ^ 51 + 1 / 2 ^ 47) + 1 / 2 ^ 47 * (8 / 2 ^ 51)) * 4 +
        1 / 2 ^ 100 ≤ (1 : ℝ) / 2 ^ 80 by norm_num) X0.le
    linarith only [h, n, tiny]
  -- the error of the factors
  have h2 : |(val g.1 + val g.2) * (val P.1 + val P.2) - X| ≤ 12 / 2 ^ 72 * X := by
    set a := val g.1 + val g.2 with ha
    set b := val P.1 + val P.2 with hb
    have e : a * b - X = (a - G) * b + G * (b - V) := by rw [hX]; ring
    have bu : |b| ≤ (1 + 8 / 2 ^ 93) * V := by
      have h := abs_sub_abs_le_abs_sub b V
      rw [abs_of_pos V0] at h
      linarith only [h, Pe]
    have t1 : |(a - G) * b| ≤ 11 / 2 ^ 72 * G * ((1 + 8 / 2 ^ 93) * V) := by
      rw [abs_mul]; exact mul_le_mul ge bu (abs_nonneg _) (by positivity)
    have t2 : |G * (b - V)| ≤ G * (8 / 2 ^ 93 * V) := by
      rw [abs_mul, abs_of_pos G0]; exact mul_le_mul_of_nonneg_left Pe G0.le
    have t3 := abs_add_le ((a - G) * b) (G * (b - V))
    rw [← e] at t3
    have n := mul_le_mul_of_nonneg_right
      (show (11 : ℝ) / 2 ^ 72 * (1 + 8 / 2 ^ 93) + 8 / 2 ^ 93 ≤ 12 / 2 ^ 72 by norm_num) X0.le
    have e' : 11 / 2 ^ 72 * G * ((1 + 8 / 2 ^ 93) * V) + G * (8 / 2 ^ 93 * V) =
        (11 / 2 ^ 72 * (1 + 8 / 2 ^ 93) + 8 / 2 ^ 93) * X := by rw [hX]; ring
    linarith only [t1, t2, t3, n, e']
  have h3 : |H - X| ≤ 1 / 2 ^ 66 * X := by
    have h := abs_sub_le H ((val g.1 + val g.2) * (val P.1 + val P.2)) X
    have n := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 80 + 12 / 2 ^ 72 ≤ 1 / 2 ^ 66 by norm_num) X0.le
    linarith only [h, h1, h2, n]
  have l2 : |val (ddMul nf g P).2| ≤ 1 / 2 ^ 47 * X := by
    refine ml.trans ?_
    rw [e1]
    have h := mul_le_mul_of_nonneg_left AB (show (0 : ℝ) ≤
      1 / 2 ^ 51 + 1 / 2 ^ 49 * (8 / 2 ^ 51 + 1 / 2 ^ 47) by positivity)
    have n := mul_le_mul_of_nonneg_right
      (show (1 / 2 ^ 51 + 1 / 2 ^ 49 * (8 / 2 ^ 51 + 1 / 2 ^ 47)) * 4 + 1 / 2 ^ 100 ≤
        (1 : ℝ) / 2 ^ 47 by norm_num) X0.le
    linarith only [h, n, tiny]
  refine ⟨f1, f2, by rw [abs_of_pos X0]; exact h3, l2.trans ?_⟩
  have h4 := abs_sub_abs_le_abs_sub X H
  rw [abs_sub_comm, abs_of_pos X0] at h4
  have h5 := abs_add_le (val (ddMul nf g P).1) (val (ddMul nf g P).2)
  rw [← hH] at h5
  have n := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) / 2 ^ 66 + 1 / 2 ^ 47 ≤ 1 / 2 by norm_num) X0.le
  have xh : X / 2 ≤ |val (ddMul nf g P).1| := by linarith only [h3, h4, h5, l2, n]
  have m := mul_le_mul_of_nonneg_left xh (show (0 : ℝ) ≤ 1 / 2 ^ 45 by positivity)
  have n2 := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) / 2 ^ 47 ≤ 1 / 2 ^ 45 * (1 / 2) by norm_num) X0.le
  linarith only [m, n2]

/-- The three branches for `n ≥ 1`. -/
private theorem mid_pos (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : |val x| < 17 / 2) {M : ℤ}
    (hM : |val x - M| ≤ 1 / 2) (hM1 : 1 ≤ M) {g : Binary64 × Binary64}
    (hd : DDR g.1 g.2 (Real.Gamma (1 + (val x - M))) (11 / 2 ^ 72) (1 / 2 ^ 47))
    (hG : 87 / 100 ≤ Real.Gamma (1 + (val x - M))) (hG2 : Real.Gamma (1 + (val x - M)) ≤ 2) :
    let r := if 3 ≤ M then
        ddMul nf g (ddChain nf (f64w wOne64, fw 0) ((List.range 8).map fun j =>
          if j < M.toNat - 1 then x - f64w (facPC.getD j 0) else f64w wOne64))
      else if 2 ≤ M then ddMD nf g.1 g.2 (x - f64w (facPC.getD 0 0))
      else g
    DDR r.1 r.2 (Real.Gamma (val x)) (1 / 2 ^ 66) (1 / 2 ^ 45) := by
  intro r
  set G := Real.Gamma (1 + (val x - M)) with hGd
  have G0 : 0 ≤ G := by linarith only [hG]
  have eΓ : Real.Gamma (val x) = G * ∏ k ∈ Finset.range (M - 1).toNat, (val x - (k + 1)) := by
    rw [hGd]; exact gamma_pos hM hM1
  by_cases h3 : 3 ≤ M
  · have er : r = ddMul nf g (ddChain nf (f64w wOne64, fw 0) ((List.range 8).map fun j =>
        if j < M.toNat - 1 then x - f64w (facPC.getD j 0) else f64w wOne64)) := ite_eq_left h3
    obtain ⟨hP, V1, V2⟩ := mid_chain nf fx hx hM hM1
    rw [er, eΓ]
    exact mid_mul nf hd hG hG2 hP V1 V2
  by_cases h2 : 2 ≤ M
  · have er : r = ddMD nf g.1 g.2 (x - f64w (facPC.getD 0 0)) := by
      show ite _ _ _ = _
      rw [ite_eq_right h3, ite_eq_left h2]
    obtain ⟨ff, vf, f1, f9⟩ := mid_fac fx hx hM (j := 0) (by norm_num) (by push_cast; omega)
    rw [Nat.cast_zero, zero_add] at vf f1 f9
    have f0 : (0 : ℝ) ≤ val x - 1 := le_trans (by norm_num) f1
    have eV : Real.Gamma (val x) = G * val (x - f64w (facPC.getD 0 0)) := by
      rw [eΓ, show (M - 1).toNat = 1 by omega, Finset.prod_range_one, Nat.cast_zero, zero_add, vf]
    have s := ddr_step nf hd (by norm_num) (by norm_num) (by norm_num) ff
      (by rw [vf, abs_of_nonneg f0]; exact f1) (by rw [vf, abs_of_nonneg f0]; exact f9)
      (by rw [abs_of_nonneg G0]; exact le_trans (by norm_num) hG)
      (by rw [abs_of_nonneg G0]; exact hG2.trans (by norm_num))
    rw [er, eV]
    obtain ⟨a, b, c, d⟩ := s
    refine ⟨a, b, c.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)),
      d.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
    · norm_num
    · norm_num
  have er : r = g := by
    show ite _ _ _ = _
    rw [ite_eq_right h3, ite_eq_right h2]
  have eV : Real.Gamma (val x) = G := by
    rw [eΓ, show (M - 1).toNat = 0 by omega, Finset.prod_range_zero, mul_one]
  rw [er, eV]
  obtain ⟨a, b, c, d⟩ := hd
  refine ⟨a, b, c.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)),
    d.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
  · norm_num
  · norm_num

/-- The denominator for `n ≤ 0`: `t·x·(x + 1)…(x - n - 1)`. -/
private theorem mid_den (nf : Bool) {x : Binary64} (fx : Fin64 x)
    (hx0 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|) (hx : |val x| < 17 / 2) {M : ℤ}
    (hM : |val x - M| ≤ 1 / 2) (hM0 : M ≤ 0) (hne : val x ≠ M) {t : Binary64} (ft : Fin64 t)
    (vt : val t = val x - M) :
    let D := if M ≤ -2 then
        ddChain nf (t, fw 0) ((List.range 8).map fun j =>
          if j < (-M).toNat then x - f64w (facNC.getD j 0) else f64w wOne64)
      else if M ≤ -1 then ddMD nf t (fw 0) x
      else (t, fw 0)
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
  obtain ⟨f0, v0⟩ := zero_vals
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
  · have eD : D = (t, fw 0) := by
      show ite _ _ _ = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have eV : V = val x - M := by
      rw [hV, show m = 0 by omega, Finset.prod_range_zero, mul_one]
    rw [eD]
    obtain ⟨a, b, c, d⟩ := hd
    refine ⟨a, b, ?_, ?_⟩
    · rw [eV]
      exact c.trans (mul_le_mul_of_nonneg_right (by positivity) (abs_nonneg _))
    · exact d.trans (mul_le_mul_of_nonneg_right (by positivity) (abs_nonneg _))
  have ht56 := htlo.2 h0
  by_cases h1 : M = -1
  · have eD : D = ddMD nf t (fw 0) x := by
      show ite _ _ _ = _
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have eV : V = (val x - M) * val x := by
      rw [hV, show m = 1 by omega, Finset.prod_range_one, Nat.cast_zero, add_zero]
    obtain ⟨x1, x2⟩ : 1 / 2 ≤ |val x| ∧ |val x| ≤ 9 := by
      have e : (M : ℝ) = -1 := by exact_mod_cast h1
      rw [e] at hM1' hM2'
      rw [abs_of_neg (by linarith only [hM2'])]
      constructor <;> linarith only [hM1', hM2']
    have s := ddr_step nf hd (by norm_num) le_rfl (by norm_num) fx x1 x2
      (le_trans (by norm_num) ht56) (htu.trans (by norm_num))
    rw [eD, eV]
    obtain ⟨a, b, c, d⟩ := s
    refine ⟨a, b, c.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)),
      d.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
    · norm_num
    · norm_num
  have eD : D = ddChain nf (t, fw 0) fs := ite_eq_left (by omega)
  rw [eD]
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
  have hd : DDR g.1 g.2 G (11 / 2 ^ 72) (1 / 2 ^ 47) :=
    ⟨g1, g2, by rw [abs_of_pos G0]; exact g3, gl⟩
  by_cases h1 : 1 ≤ M
  · have eq : tgFastMid nf x = if 3 ≤ M then
          ddMul nf g (ddChain nf (f64w wOne64, fw 0) ((List.range 8).map fun j =>
            if j < M.toNat - 1 then x - f64w (facPC.getD j 0) else f64w wOne64))
        else if 2 ≤ M then ddMD nf g.1 g.2 (x - f64w (facPC.getD 0 0))
        else g := by
      have e := List.map_congr_left (l := List.range 8) (f := tgFac true x (rnd52 x).1)
        fun j hj => slot_pos fr vr (List.mem_range.1 hj)
      unfold tgFastMid
      simp only [hpos.2 h1, ↓reduceIte, pos_two fr vr, pos_three fr vr, ← ht, ← hg, e]
    rw [eq]
    exact mid_pos nf fx hx hM h1 hd g5 g6
  have eq : tgFastMid nf x =
      let D := if M ≤ -2 then
          ddChain nf (t, fw 0) ((List.range 8).map fun j =>
            if j < (-M).toNat then x - f64w (facNC.getD j 0) else f64w wOne64)
        else if M ≤ -1 then ddMD nf t (fw 0) x
        else (t, fw 0)
      ddDivR nf g.1 g.2 D.1 D.2 := by
    have e := List.map_congr_left (l := List.range 8) (f := tgFac false x (rnd52 x).1)
      fun j hj => slot_neg fr vr (List.mem_range.1 hj)
    have hp : ¬ f64w wHalf64 < (rnd52 x).1 := fun h => h1 (hpos.1 h)
    unfold tgFastMid
    simp only [hp, ↓reduceIte, neg_one fr vr, neg_two fr vr, ← ht, ← hg, e]
  rw [eq]
  have hM0 : M ≤ 0 := by omega
  obtain ⟨⟨d1, d2, d3, d4⟩, V1, V2⟩ := mid_den nf fx hx0 hx hM hM0 (hint M) ft vt
  have dh := ddr_h (show DDR _ _ _ (1 / 2 ^ 89) (1 / 2 ^ 48) from ⟨d1, d2, d3, d4⟩)
    (by norm_num) (by norm_num)
  set D := if M ≤ -2 then
      ddChain nf (t, fw 0) ((List.range 8).map fun j =>
        if j < (-M).toNat then x - f64w (facNC.getD j 0) else f64w wOne64)
    else if M ≤ -1 then ddMD nf t (fw 0) x
    else (t, fw 0) with hD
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
  obtain ⟨q1, q2, qe, ql⟩ := fd_divR nf g1 g2 d1 d2 nh0 nh1 dh1 dh2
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
  set Q := val (ddDivR nf g.1 g.2 D.1 D.2).1 + val (ddDivR nf g.1 g.2 D.1 D.2).2 with hQ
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
