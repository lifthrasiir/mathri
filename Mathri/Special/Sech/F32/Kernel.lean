/-
The binary64 that the programs of `sechf`, `cschf` and `cothf` round or take the ends of
(`Mathri.Special.Sech.zOf` of `Mathri.Special.Sech.kerF`) lies in the cell of `F x` on the 25-bit grid
(`Mathri.Cbrt.F32.CellOf`), for every finite `x ≠ 0` (past `2^-128` for `csch` and `coth`): `sech_cell`,
`csch_cell`, `coth_cell`, for any binary64 `cosh`, `sinh`, `tanh` within an ulp.

* On `[lo, hi)`: `1/g(x)` is within `2^-50·|F x|` of `F x` (`main_err`: an ulp of `g`, half an ulp of
  the division), so in the cell the axiom gives (`Mathri.TMD.RecipCell`); a listed input's binary64
  lies in the cell listed for `|x|` (`RecipOK`, checked) (`zOf_cell`).
* Below: `Mathri.Special.Sech.rec_cell`, or `1 - 2^-40` in the cell `(1 - 2^-25, 1)` (`sech`); above,
  `±2^-200` in `(0, 2^-150)`, or `±(1 + 2^-40)` in `(1, 1 + 2^-24)` (`coth`).
-/
module

public import Mathri.Special.Sech.F32.CR.TMD
public import Mathri.Special.Sech.F32.Fn
public import Mathri.Special.Sech.F32.Real
public import Mathri.Special.Sech.F32.Tiny
public import Mathri.F32.CellSign
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Sech

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64 Mathri.CellPoly
open Mathri.F32 (g25)
open Mathri.Cbrt.F32 (CellOf)
open Mathri.TMD (RecipCell)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- Every exception `(w, z)` is a word whose magnitude is in `[lo, hi)` and listed in `near` with a
cell `n` that holds `|z|`, `z` of the sign of `w` (`odd`), or positive. -/
def recExcOK (odd : Bool) (K : Ker) (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) && decide (K.lo.toNat ≤ p.1 % 2 ^ 31) &&
    decide (p.1 % 2 ^ 31 < K.hi.toNat) &&
    match near.lookup (p.1 % 2 ^ 31) with
    | some n => cpInCellS (odd && decide (2 ^ 31 ≤ p.1)) n (f64w p.2)
    | none => false

/-- Both signs of every listed input are exceptions. -/
def recCover (near X : List (ℕ × ℕ)) : Bool :=
  near.all fun p => (X.map Prod.fst).contains p.1 && (X.map Prod.fst).contains (p.1 + 2 ^ 31)

/-- The checks of a list of exceptions. -/
structure RecipOK (odd : Bool) (K : Ker) (X near : List (ℕ × ℕ)) : Prop where
  exc : recExcOK odd K X near = true
  cover : recCover near X = true

/-! ## The main range -/

/-- `ulp s ≤ 2^-52·|s|` in the normal range. -/
theorem ulp_le_rel {s : ℝ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |s|) : ulp s ≤ 1 / 2 ^ 52 * |s| := by
  have h0 : 0 < |s| := lt_of_lt_of_le (zpow_pos (by norm_num) _) h
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow h0 (by norm_num : (1 : ℝ) < 2)
  have hn : -1022 ≤ n := by
    by_contra h'
    have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, h, h2]
  refine (ulp_le_of_lt (abs_pos.1 h0) (by omega) h2).trans ?_
  rw [show n + 1 - 53 = -52 + n by ring, zpow_add₀ (by norm_num)]
  exact mul_le_mul (by norm_num) h1 (by positivity) (by norm_num)

/-- **`1/S` for `S` within an ulp of `s`**, `2^-30 ≤ |s| ≤ 2^200`: within `2^-50/|s|` of `1/s`. -/
theorem main_err {S : Binary64} {s : ℝ} (fS : Fin64 S) (h : |val S - s| ≤ 2 ^ (0 : ℤ) * ulp s)
    (h1 : 1 / 2 ^ 30 ≤ |s|) (h2 : |s| ≤ 2 ^ 200) :
    Fin64 (f64w wOne64 / S) ∧ |val (f64w wOne64 / S) - s⁻¹| ≤ 1 / 2 ^ 50 * |s⁻¹| := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  change Fin64 (f64w wOne64) at f1
  change val (f64w wOne64) = 1 at v1
  have hs0 : 0 < |s| := lt_of_lt_of_le (by norm_num) h1
  have hs : s ≠ 0 := abs_pos.1 hs0
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |s| := by
    refine le_trans ?_ h1
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 30 := by norm_num
  have hS : |val S - s| ≤ 1 / 2 ^ 52 * |s| := by
    rw [zpow_zero, one_mul] at h; exact h.trans (ulp_le_rel hn)
  have t1 := abs_sub_abs_le_abs_sub s (val S)
  rw [abs_sub_comm] at t1
  have t2 := abs_sub_abs_le_abs_sub (val S) s
  have hS1 : 1 / 2 ^ 31 ≤ |val S| := by norm_num at *; linarith only [t1, hS, h1, hs0]
  have hS2 : |val S| ≤ 2 ^ 201 := by norm_num at *; linarith only [t2, hS, h2, hs0]
  have hS0 : 0 < |val S| := lt_of_lt_of_le (by norm_num) hS1
  have hq2 : |val (f64w wOne64) / val S| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_div, abs_one, div_le_iff₀ hS0]
    calc (1 : ℝ) = 2 ^ (31 : ℤ) * (1 / 2 ^ 31) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) * |val S| := mul_le_mul
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hS1 (by norm_num) (by positivity)
  have fy := div_fin f1 fS (abs_pos.1 hS0) hq2
  refine ⟨fy, (recip_err hs hS ?_).2⟩
  have hr := roundAt_err (1 / val S)
  rw [← v1, ← div_val fS fy, v1] at hr
  refine hr.trans ?_
  have hq1 : 1 / 2 ^ 201 ≤ |1 / val S| := by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hS0 hS2
  have hη : η ≤ 1 / 2 ^ 53 * (1 / 2 ^ 201) := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 201) = 2 ^ (-254 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  rw [hu]
  have := mul_le_mul_of_nonneg_left hq1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [this, hη]

/-- The sign of a finite nonzero binary32 from its word. -/
theorem neg_iff_word' {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
  obtain ⟨h1, h2, -, -⟩ := F32.val_word_sign x hx
  constructor
  · intro h; by_contra h'; have := h1 (by omega); linarith only [h, this]
  · intro h; exact lt_of_le_of_ne (h2 h) h0

/-- `|x|` against the words of a kernel's ends. -/
theorem range_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} {q : ℝ} (hc : 2 ^ 23 ≤ c)
    (hq : F32.wordAbs32 c = q) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → |F32.val x| < q) ∧
      (c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → q ≤ |F32.val x|) := by
  obtain ⟨h1, h2, h3⟩ := F32.word_cmp32 hx hc
  rw [hq] at h1 h2 h3
  refine ⟨h1, fun h => ?_⟩
  rcases h.eq_or_lt with h | h
  · exact (h2 h.symm).ge
  · exact (h3 h).le

/-- **On `[lo, hi)`**: the listed binary64, or the kernel within `2^-50·|F x|`, is in the cell of
`F x`. -/
theorem zOf_main {F : ℝ → ℝ} {odd : Bool} {K : Ker} {lo hi : ℝ} {X near : List (ℕ × ℕ)}
    (ok : RecipOK odd K X near) (hax : RecipCell F lo hi near)
    (hF : ∀ v, v ≠ 0 → |F v| = F |v| ∧ (F v < 0 ↔ (odd = true ∧ v < 0)))
    {x : Binary32} (hx : F32.Fin32 x) (hl : lo ≤ |F32.val x|) (hh : |F32.val x| < hi)
    (h0 : F32.val x ≠ 0) (hpos : 0 < F |F32.val x|) (hmax : F |F32.val x| ≤ 2 ^ 100)
    {y : Binary64} (fy : Fin64 y) (hy : |val y - F (F32.val x)| ≤ 1 / 2 ^ 50 * |F (F32.val x)|) :
    CellOf (F (F32.val x)) (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y) := by
  have hw := F32.bits32_lt x
  obtain ⟨hFa, hFs⟩ := hF _ h0
  have hc := hax (ExecFloat.Binary.abs x) (F32.abs_fin hx) (by rw [F32.val_abs hx]; exact hl)
    (by rw [F32.val_abs hx]; exact hh)
  rw [F32.val_abs hx, F32.toNatBits_abs32, ← hFa] at hc
  rw [← hFa] at hpos hmax
  set T := F (F32.val x)
  set wa := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hwad
  unfold zOf
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := F32.cpLook_some' hL
    have hp := List.all_eq_true.1 ok.exc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hp32, -⟩, -⟩, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hp1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw] at this
      exact this.symm
    rw [← hpx, ← hwad] at hpc
    cases hl' : near.lookup wa with
    | none => rw [hl'] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl'] at hpc hc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      rw [← hp2]
      refine ⟨zf, ?_, ?_, zmax, n, z1, z2, hc.1, hc.2⟩
      · intro hz; rw [hz, abs_zero] at z1; exact absurd z1 (not_lt.2 (g25_nonneg n))
      · rw [zs, hFs, neg_iff_word' hx h0]; simp
  | none =>
    simp only
    have hnone := F32.cpLook_none' hL
    have hcov : near.lookup wa = none := by
      cases hl' : near.lookup wa with
      | none => rfl
      | some v =>
        exfalso
        have := List.all_eq_true.1 ok.cover _ (mem_of_lookup hl')
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at this
        by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
        · obtain ⟨p, hp, hp1⟩ := this.1
          exact hnone p hp (by rw [hp1, hwad, Nat.mod_eq_of_lt hs])
        · obtain ⟨p, hp, hp1⟩ := this.2
          exact hnone p hp (by rw [hp1, hwad]; congr 1; omega)
    rw [hcov] at hc
    obtain ⟨n, h1, h2⟩ := hc
    have a1 := abs_sub_abs_le_abs_sub T (val y)
    rw [abs_sub_comm] at a1
    have a2 := abs_sub_abs_le_abs_sub (val y) T
    have hsm : 0 < 1 / 2 ^ 50 * |T| := by positivity
    have hsm' : 1 / 2 ^ 50 * |T| < |T| := mul_lt_of_lt_one_left hpos (by norm_num)
    have hyp : 0 < |val y| := by linarith only [a1, hy, hsm']
    refine ⟨fy, abs_pos.1 hyp, ?_, ?_, n, by linarith only [a1, hy, h1],
      by linarith only [a2, hy, h2], by linarith only [h1, hsm], by linarith only [h2, hsm]⟩
    · obtain ⟨e1, e2⟩ := abs_le.1 hy
      constructor
      · intro h; by_contra h'; push Not at h'
        rw [abs_of_nonneg h'] at e1 hsm'; linarith only [e1, hsm', h]
      · intro h; rw [abs_of_neg h] at e2 hsm'; linarith only [e2, hsm']
    · rw [F32.maxR, F32.posMax_eq]
      norm_num at hmax ⊢
      linarith only [a2, hy, hsm', hmax]

/-! ## Off `[lo, hi)` -/

/-- No exception off `[lo, hi)`. -/
theorem zOf_out {odd : Bool} {K : Ker} {X near : List (ℕ × ℕ)} (ok : RecipOK odd K X near)
    (x : Binary32) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < K.lo.toNat ∨
      K.hi.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) (y : Binary64) :
    zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y = y := by
  unfold zOf
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | none => rfl
  | some z =>
    exfalso
    obtain ⟨p, hpE, hp1, -⟩ := F32.cpLook_some' hL
    have hp := List.all_eq_true.1 ok.exc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hp32, h1⟩, h2⟩, -⟩ := hp
    have := congrArg BitVec.toNat hp1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
      Nat.mod_eq_of_lt (F32.bits32_lt x)] at this
    rw [this] at h1 h2
    omega

/-- A constant in the cell of `T`. -/
theorem const_cell {T : ℝ} {w : ℕ} {q : ℚ} (h : decodes w q = true) (n : ℕ) (hq : (q : ℝ) ≠ 0)
    (hs : (q : ℝ) < 0 ↔ T < 0) (hm : |(q : ℝ)| ≤ 1 + 1) (h1 : g25 n < |(q : ℝ)|)
    (h2 : |(q : ℝ)| < g25 (n + 1)) (h3 : g25 n < |T|) (h4 : |T| < g25 (n + 1)) :
    CellOf T (f64w w) := by
  obtain ⟨f, v⟩ := of_decodes h
  change Fin64 (f64w w) at f
  change val (f64w w) = q at v
  refine ⟨f, by rw [v]; exact hq, by rw [v]; exact hs, ?_, n, by rw [v]; exact h1,
    by rw [v]; exact h2, h3, h4⟩
  rw [v, F32.maxR, F32.posMax_eq]; refine hm.trans ?_; norm_num

theorem g25_c0 : g25 0 = 0 ∧ g25 (0 + 1) = 2 ^ (-150 : ℤ) := by unfold F32.g25; norm_num
theorem g25_c1 : g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 ∧ g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by
  unfold F32.g25; norm_num
theorem g25_c2 : g25 (127 * 2 ^ 24) = 1 ∧ g25 (127 * 2 ^ 24 + 1) = 1 + 1 / 2 ^ 24 := by
  unfold F32.g25; norm_num

/-- `±2^-200` below `2^-150`. -/
private theorem low_cell {T : ℝ} (h0 : T ≠ 0) (h : |T| < 2 ^ (-150 : ℤ)) (b : Prop) [Decidable b]
    (hb : T < 0 ↔ ¬ b) :
    CellOf T (if b then f64w 0x3370000000000000 else f64w 0xb370000000000000) := by
  obtain ⟨g1, g2⟩ := g25_c0
  have hT := abs_pos.2 h0
  split_ifs with hb'
  · exact const_cell (q := 1 / 2 ^ 200) (by decide +kernel) 0 (by norm_num)
      ⟨fun h => by norm_num at h, fun h => absurd hb' (hb.1 h)⟩ (by norm_num [abs_of_pos])
      (by rw [g1]; norm_num) (by rw [g2]; norm_num [abs_of_pos]) (by rw [g1]; exact hT)
      (by rw [g2]; exact h)
  · exact const_cell (q := -(1 / 2 ^ 200)) (by decide +kernel) 0 (by norm_num)
      ⟨fun _ => hb.2 hb', fun _ => by norm_num⟩ (by norm_num [abs_of_pos])
      (by rw [g1]; norm_num) (by rw [g2]; norm_num [abs_of_pos]) (by rw [g1]; exact hT)
      (by rw [g2]; exact h)

/-- `±(1 + 2^-40)` between `1` and `1 + 2^-24`. -/
private theorem one_cell {T : ℝ} (h1 : 1 < |T|) (h2 : |T| < 1 + 1 / 2 ^ 24) (b : Prop) [Decidable b]
    (hb : T < 0 ↔ ¬ b) :
    CellOf T (if b then f64w 0x3ff0000000001000 else f64w 0xbff0000000001000) := by
  obtain ⟨g1, g2⟩ := g25_c2
  split_ifs with hb'
  · have e : |((1 + 1 / 2 ^ 40 : ℚ) : ℝ)| = 1 + 1 / 2 ^ 40 := by
      push_cast; rw [abs_of_pos (by norm_num)]
    exact const_cell (q := 1 + 1 / 2 ^ 40) (by decide +kernel) (127 * 2 ^ 24) (by norm_num)
      ⟨fun h => by norm_num at h, fun h => absurd hb' (hb.1 h)⟩ (by rw [e]; norm_num)
      (by rw [g1, e]; norm_num) (by rw [g2, e]; norm_num) (by rw [g1]; exact h1)
      (by rw [g2]; exact h2)
  · have e : |((-(1 + 1 / 2 ^ 40) : ℚ) : ℝ)| = 1 + 1 / 2 ^ 40 := by
      push_cast; rw [abs_neg, abs_of_pos (by norm_num)]
    exact const_cell (q := -(1 + 1 / 2 ^ 40)) (by decide +kernel) (127 * 2 ^ 24) (by norm_num)
      ⟨fun _ => hb.2 hb', fun _ => by norm_num⟩ (by rw [e]; norm_num)
      (by rw [g1, e]; norm_num) (by rw [g2, e]; norm_num) (by rw [g1]; exact h1)
      (by rw [g2]; exact h2)

theorem word_lo32 {x : Binary32} :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.word_abs_toNat _ (F32.bits32_lt x)

private theorem w13 : F32.wordAbs32 0x39000000 = 1 / 2 ^ 13 := by unfold F32.wordAbs32; norm_num
private theorem w26 : F32.wordAbs32 0x32800000 = 1 / 2 ^ 26 := by unfold F32.wordAbs32; norm_num
private theorem w105 : F32.wordAbs32 0x42d20000 = 105 := by unfold F32.wordAbs32; norm_num
private theorem w9 : F32.wordAbs32 0x41100000 = 9 := by unfold F32.wordAbs32; norm_num

private theorem exp_le_200 {a : ℝ} (h : a ≤ 105) : Real.exp a ≤ 2 ^ 200 := by
  refine (Real.exp_le_exp.2 h).trans ?_
  rw [show (105 : ℝ) = ((105 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans
    (by norm_num : (2.7182818286 : ℝ) ≤ 3)) 105).trans (by norm_num)

private theorem sinh_lt_exp (a : ℝ) : Real.sinh a < Real.exp a := by
  rw [Real.sinh_eq]; have := Real.exp_pos a; have := Real.exp_pos (-a); linarith

/-! ## The three functions -/

/-- **`sechf`**: what the programs round is in the cell of `sech x`, for `x ≠ 0`. -/
theorem sech_cell {X near : List (ℕ × ℕ)} (ok : RecipOK false sechK X near)
    (hax : RecipCell sechR (1 / 2 ^ 13) 105 near) {g : Binary64 → Binary64}
    (hg : Sinh.CoshSpec64 g 0) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    CellOf (sechR (F32.val x)) (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (kerF sechK g (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x)) := by
  obtain ⟨l1, l2⟩ := range_word hx (c := 0x39000000) (by norm_num) w13
  obtain ⟨r1, r2⟩ := range_word hx (c := 0x42d20000) (by norm_num) w105
  have ha := abs_pos.2 h0
  have hT0 := sechR_pos (F32.val x)
  have hTa := sechR_abs (F32.val x)
  unfold kerF
  rw [word_lo32]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < sechK.lo.toNat
  · rw [ite_eq_left h1, zOf_out ok x (.inl h1)]
    obtain ⟨t1, t2⟩ := sech_tiny ha (l1 h1)
    rw [← hTa] at t1 t2
    obtain ⟨g1, g2⟩ := g25_c1
    have e : |((1 - 1 / 2 ^ 40 : ℚ) : ℝ)| = 1 - 1 / 2 ^ 40 := by
      push_cast; rw [abs_of_pos (by norm_num)]
    exact const_cell (q := 1 - 1 / 2 ^ 40) (by decide +kernel) (127 * 2 ^ 24 - 1) (by norm_num)
      ⟨fun h => by norm_num at h, fun h => absurd h (not_lt.2 hT0.le)⟩ (by rw [e]; norm_num)
      (by rw [g1, e]; norm_num) (by rw [g2, e]; norm_num) (by rw [g1]; exact t1)
      (by rw [g2]; exact t2)
  rw [ite_eq_right h1]
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < sechK.hi.toNat
  · rw [ite_eq_left h2]
    have hl := l2 (not_lt.1 h1)
    have hh := r1 h2
    obtain ⟨fe, ve⟩ := ext_spec hx
    have hc1 : 1 ≤ Real.cosh (F32.val x) := Real.one_le_cosh _
    have hc2 : Real.cosh (F32.val x) ≤ 2 ^ 200 := by
      rw [← Real.cosh_abs]
      refine le_trans ?_ (exp_le_200 hh.le)
      rw [Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -|F32.val x| ≤ |F32.val x| by linarith only [ha])
      linarith only [this]
    have hca : |Real.cosh (F32.val x)| = Real.cosh (F32.val x) := abs_of_pos (Real.cosh_pos _)
    obtain ⟨fS, eS⟩ := hg.1 (extF x) fe (by rw [ve]; exact hc2.trans_lt (by norm_num))
    rw [ve] at eS
    obtain ⟨fy, ey⟩ := main_err fS eS (by rw [hca]; refine le_trans ?_ hc1; norm_num)
      (by rw [hca]; exact hc2)
    refine zOf_main ok hax (fun v _ => ⟨sechR_abs v, ?_⟩) hx hl hh h0 (sechR_pos _) ?_ fy ey
    · simp only [Bool.false_eq_true, false_and, iff_false, not_lt]; exact (sechR_pos v).le
    · unfold sechR; exact (inv_le_one_of_one_le₀ (Real.one_le_cosh _)).trans (by norm_num)
  · rw [ite_eq_right h2, zOf_out ok x (.inr (not_lt.1 h2))]
    have hs := sinh_big (r2 (not_lt.1 h2))
    have hc := hs.trans (Real.sinh_lt_cosh _)
    have hT : |sechR (F32.val x)| < 2 ^ (-150 : ℤ) := by
      rw [hTa]; unfold sechR
      rw [zpow_neg]
      exact inv_strictAnti₀ (by positivity) (by exact_mod_cast hc)
    have := low_cell hT0.ne' hT True (by simp [hT0.le])
    rwa [ite_eq_left trivial] at this

/-- The odd functions, from their behavior at the ends. -/
private theorem odd_cell {F G : ℝ → ℝ} (hFG : ∀ v, F v = (G v)⁻¹) (hodd : ∀ v, F (-v) = -F v)
    (hpos : ∀ v, 0 < v → 0 < F v) {K : Ker} {hi : ℝ} {X near : List (ℕ × ℕ)}
    (ok : RecipOK true K X near) (hax : RecipCell F (1 / 2 ^ 26) hi near)
    (hlo : K.lo = 0x32800000#32) (hhi : 2 ^ 23 ≤ K.hi.toNat) (hhw : F32.wordAbs32 K.hi.toNat = hi)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    {g : Binary64 → Binary64}
    (hg : 1 / 2 ^ 26 ≤ |F32.val x| → |F32.val x| < hi → Fin64 (g (extF x)) ∧
      |val (g (extF x)) - G (F32.val x)| ≤ 2 ^ (0 : ℤ) * ulp (G (F32.val x)) ∧
      1 / 2 ^ 30 ≤ |G (F32.val x)| ∧ |G (F32.val x)| ≤ 2 ^ 200)
    (ht : |F32.val x| < 1 / 2 ^ 26 → CellOf (F (F32.val x))
      (K.tiny.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))))
    (hb : hi ≤ |F32.val x| → CellOf (F (F32.val x))
      (K.big.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) :
    CellOf (F (F32.val x)) (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (kerF K g (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x)) := by
  obtain ⟨l1, l2⟩ := range_word hx (c := 0x32800000) (by norm_num) w26
  obtain ⟨r1, r2⟩ := range_word hx hhi hhw
  have hlo' : K.lo.toNat = 0x32800000 := by rw [hlo]; rfl
  unfold kerF
  rw [word_lo32]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < K.lo.toNat
  · rw [ite_eq_left h1, zOf_out ok x (.inl h1)]
    exact ht (l1 (by rw [← hlo']; exact h1))
  rw [ite_eq_right h1]
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < K.hi.toNat
  · rw [ite_eq_left h2]
    have hl := l2 (by rw [← hlo']; exact not_lt.1 h1)
    have hh := r1 h2
    obtain ⟨fS, eS, s1, s2⟩ := hg hl hh
    obtain ⟨fy, ey⟩ := main_err fS eS s1 s2
    rw [← hFG] at ey
    have hF : ∀ v, v ≠ 0 → |F v| = F |v| ∧ (F v < 0 ↔ (true = true ∧ v < 0)) := fun v hv => by
      obtain ⟨o1, o2⟩ := odd_facts hodd hpos hv
      exact ⟨o1, by rw [o2]; simp⟩
    refine zOf_main ok hax hF hx hl hh h0 (hpos _ (abs_pos.2 h0)) ?_ fy ey
    rw [← (hF _ h0).1, hFG, abs_inv]
    exact (inv_anti₀ (by norm_num) s1).trans (by norm_num)
  · rw [ite_eq_right h2, zOf_out ok x (.inr (not_lt.1 h2))]
    exact hb (r2 (not_lt.1 h2))

private theorem ux_nat (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
  F32.word32_toNat x

private theorem neg_iff_ux {F : ℝ → ℝ} (hodd : ∀ v, F (-v) = -F v) (hpos : ∀ v, 0 < v → 0 < F v)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F (F32.val x) < 0 ↔
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32).toNat := by
  rw [(odd_facts hodd hpos h0).2, neg_iff_word' hx h0, ux_nat, not_lt]; rfl

private theorem sgnIR_evalM (c c' : ℕ) (ux : BitVec 32) (x : Binary32) :
    (sgnIR c c').evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      if ux.toNat < (0x80000000#32).toNat then f64w c else f64w c' := by
  simp only [sgnIR, Mathri.IR.Exp.evalM, Mathri.IR.Env.get, decide_eq_true_eq]

private theorem recIR_evalM (c : ℕ) (ux : BitVec 32) (x : Binary32) :
    (recIR c).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      f64w wOne64 / extF x * f64w c := rfl

/-- **`cschf`**: what the programs round is in the cell of `csch x`, past `2^-128`. -/
theorem csch_cell {X near : List (ℕ × ℕ)} (ok : RecipOK true cschK X near)
    (hax : RecipCell cschR (1 / 2 ^ 26) 105 near) {g : Binary64 → Binary64}
    (hg : Sinh.SinhSpec64 g 0) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hw : 0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    CellOf (cschR (F32.val x)) (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (kerF cschK g (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x)) := by
  have ha := abs_pos.2 h0
  have hTa := (odd_facts cschR_neg (fun v => cschR_pos) h0).1
  have hsa : |Real.sinh (F32.val x)| = Real.sinh |F32.val x| := Real.abs_sinh _
  refine odd_cell (F := cschR) (G := Real.sinh) (fun _ => rfl) cschR_neg (fun v => cschR_pos) ok hax rfl
    (by decide) w105 hx h0 (fun hl hh => ?_) (fun ht => ?_) (fun hb => ?_)
  · obtain ⟨fe, ve⟩ := ext_spec hx
    have hc2 : |Real.sinh (F32.val x)| ≤ 2 ^ 200 := by
      rw [hsa]; exact (sinh_lt_exp _).le.trans (exp_le_200 hh.le)
    obtain ⟨fS, eS⟩ := hg.1 (extF x) fe (by rw [ve]; exact hc2.trans_lt (by norm_num))
    rw [ve] at eS
    refine ⟨fS, eS, ?_, hc2⟩
    rw [hsa]
    refine le_trans (le_trans (by norm_num) hl) (Real.self_le_sinh_iff.2 ha.le)
  · show CellOf _ ((recIR _).evalM _ _ _)
    rw [recIR_evalM]
    obtain ⟨t1, t2⟩ := csch_tiny ha ht
    have hd := of_decodes (w := 0x3feffffffffffffc) (q := 1 - 1 / 2 ^ 51) (by decide +kernel)
    refine rec_cell hx ht hw (odd_facts cschR_neg (fun v => cschR_pos) h0).2
      (.inl ⟨hd.1, by have := hd.2; push_cast at this; exact this, ?_, ?_⟩)
    · rw [hTa]; exact t1
    · rw [hTa]; exact t2
  · show CellOf _ ((sgnIR _ _).evalM _ _ _)
    rw [sgnIR_evalM]
    refine low_cell (abs_pos.1 (by rw [hTa]; exact cschR_pos ha)) ?_ _
      (neg_iff_ux cschR_neg (fun v => cschR_pos) hx h0)
    rw [hTa]; unfold cschR
    rw [zpow_neg]
    exact inv_strictAnti₀ (by positivity) (by exact_mod_cast sinh_big hb)

/-- **`cothf`**: what the programs round is in the cell of `coth x`, past `2^-128`. -/
theorem coth_cell {X near : List (ℕ × ℕ)} (ok : RecipOK true cothK X near)
    (hax : RecipCell cothR (1 / 2 ^ 26) 9 near) {g : Binary64 → Binary64}
    (hg : Sinh.TanhSpec64 g 0) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hw : 0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    CellOf (cothR (F32.val x)) (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (kerF cothK g (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x)) := by
  have ha := abs_pos.2 h0
  have hTa := (odd_facts cothR_neg (fun v => cothR_pos) h0).1
  have hta : |Real.tanh (F32.val x)| = Real.tanh |F32.val x| := by
    have := congrArg (·⁻¹) hTa
    simpa only [cothR, abs_inv, inv_inv] using this
  refine odd_cell (F := cothR) (G := Real.tanh) (fun _ => rfl) cothR_neg (fun v => cothR_pos) ok hax rfl
    (by decide) w9 hx h0 (fun hl hh => ?_) (fun ht => ?_) (fun hb => ?_)
  · obtain ⟨fe, ve⟩ := ext_spec hx
    obtain ⟨fS, eS⟩ := hg.1 (extF x) fe
    rw [ve] at eS
    refine ⟨fS, eS, ?_, ?_⟩
    · rw [hta]; exact tanh_ge hl
    · rw [hta]; exact (tanh_lt_one' _).le.trans (by norm_num)
  · show CellOf _ ((recIR _).evalM _ _ _)
    rw [recIR_evalM]
    obtain ⟨t1, t2⟩ := coth_tiny ha ht
    have hd := of_decodes (w := 0x3ff0000000000002) (q := 1 + 1 / 2 ^ 51) (by decide +kernel)
    refine rec_cell hx ht hw (odd_facts cothR_neg (fun v => cothR_pos) h0).2
      (.inr ⟨hd.1, by have := hd.2; push_cast at this; exact this, ?_, ?_⟩)
    · rw [hTa]; exact t1
    · rw [hTa]; exact t2
  · show CellOf _ ((sgnIR _ _).evalM _ _ _)
    rw [sgnIR_evalM]
    obtain ⟨t1, t2⟩ := coth_big hb
    rw [← hTa] at t1 t2
    exact one_cell t1 t2 _ (neg_iff_ux cothR_neg (fun v => cothR_pos) hx h0)

end Mathri.Special.Sech
