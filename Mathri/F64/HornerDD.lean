/-
The head of a polynomial as a double-double, in any rounding mode and without FMA (`hddM`): from
binary64 words `c0h`, `c0l`, `c1h` (`c1h` of at most 26 significant bits), an argument `z` and a
binary64 `r ≈ ρ` (the program's tail, e.g. `c1l + z·Q(z)` by Horner's scheme), the pair `(s, l)`
with `s + l ≈ c0h + c0l + z·c1h + z·ρ`:

    zh = hi(z, 26)                     the top 27 bits of z (`Mathri.NoFma.hi`): z - zh exact
    p1 = zh·c1h                        exact: 27 × 26 bits
    s  = c0h + p1
    e  = (c0h - s) + p1                c0h - s exact (`Mathri.F64.f2s_first_onGrid`)
    l  = ((e + c0l) + (z - zh)·c1h) + z·r

Every operation rounds in the caller's mode. `hddM_spec`: the pair is within `hddE` of
`c0h + c0l + z·c1h + z·ρ`, a bound computed on rationals from bounds on the operands, and
`|l| ≤ hddL`. The polynomial's evaluation in a generated certificate checks these bounds; the last
step (round to nearest, or `Mathri.F64.fixDD` in a directed mode) is the caller's.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.Split
public import Mathri.IR.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The pair `(s, l)` in the mode `m`. -/
noncomputable def hddM (m : Mode) (c0h c0l c1h z r : Binary64) : Binary64 × Binary64 :=
  let zh := NoFma.hi z 26
  let p1 := mul64M m zh c1h
  let s := add64M m c0h p1
  let e := add64M m (sub64M m c0h s) p1
  (s, add64M m (add64M m (add64M m e c0l) (mul64M m (sub64M m z zh) c1h)) (mul64M m z r))

/-- The MathriIR of `hddM`, in the context `[r, z, c1h, c0l, c0h, …]`. -/
def hddIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- zh: [zh, r, z, c1h, c0l, c0h, …]
  .note (.rem "Head of the polynomial as a double-double (s, l) ~ c0h + c0l + z*(c1h + r).") <|
  .note (.rem "zh is the top 27 bits of z, so that p1 = zh*c1h is exact.") <|
  .let_ "zh" (NoFma.hiIR (v# 1) 26) <|
  -- p1: [p1, zh, r, z, c1h, c0l, c0h, …]
  .let_ "p1" (.mul64 (v# 0) (v# 3)) <|
  -- s: [s, p1, zh, r, z, c1h, c0l, c0h, …]
  .let_ "s" (.add64 (v# 6) (v# 0)) <|
  .tcons (v# 0) (.tcons
    (.add64 (.add64 (.add64 (.add64 (.sub64 (v# 7) (v# 0)) (v# 1)) (v# 6))
        (.mul64 (.sub64 (v# 4) (v# 2)) (v# 5)))
      (.mul64 (v# 4) (v# 3))) .tnil)

theorem hddIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (c0h c0l c1h z r : Binary64)
    (ρ : Env Γ) :
    (hddIR (Γ := Γ)).evalM m pool (.cons r (.cons z (.cons c1h (.cons c0l (.cons c0h ρ))))) =
      ((hddM m c0h c0l c1h z r).1, (hddM m c0h c0l c1h z r).2, ()) := by rfl

/-! ## The bound -/

/-- The rounding of one operation in any mode: `2u = 2^-52`, `2η = 2^-1074`. -/
def ddU : ℚ := 1 / 2 ^ 52
def ddH : ℚ := 1 / 2 ^ 1074

/-- The bound on `|s + l - (c0h + c0l + z·c1h + z·ρ)|`, for `|c0h| ≤ A0`, `|c0l| ≤ A0l`,
`|c1h| ≤ A1`, `|z| ≤ R`, `|r| ≤ Br` and `|r - ρ| ≤ Er`. -/
def hddE (A0 A0l A1 R Br Er : ℚ) : ℚ :=
  let Es := ddU * (A0 + R * A1) + ddH
  let Ee := ddU * Es + ddH
  let E1 := ddU * (Es + Ee + A0l) + ddH
  let B2 := R * A1 / 2 ^ 26
  let E2' := ddU * B2 + ddH
  let E2 := ddU * (Es + Ee + A0l + E1 + (B2 + E2')) + ddH
  let Et := ddU * (R * Br) + ddH
  let El := ddU * (Es + Ee + A0l + E1 + (B2 + E2') + E2 + (R * Br + Et)) + ddH
  Ee + E1 + E2' + E2 + Et + R * Er + El

/-- The bound on `|l|`. -/
def hddL (A0 A0l A1 R Br : ℚ) : ℚ :=
  let Es := ddU * (A0 + R * A1) + ddH
  let Ee := ddU * Es + ddH
  let E1 := ddU * (Es + Ee + A0l) + ddH
  let B2 := R * A1 / 2 ^ 26
  let E2' := ddU * B2 + ddH
  let E2 := ddU * (Es + Ee + A0l + E1 + (B2 + E2')) + ddH
  let Et := ddU * (R * Br) + ddH
  let El := ddU * (Es + Ee + A0l + E1 + (B2 + E2') + E2 + (R * Br + Et)) + ddH
  Es + Ee + A0l + E1 + (B2 + E2') + E2 + (R * Br + Et) + El

private theorem ddU_eq : ((ddU : ℚ) : ℝ) = 2 * u := by unfold ddU u; push_cast; norm_num
private theorem ddH_eq : ((ddH : ℚ) : ℝ) = 2 * η := by unfold ddH η; push_cast; norm_num

/-- One rounding of a value of at most `B`, as the bound counts it. -/
private theorem rnd_le {v z : ℝ} {B : ℝ} (he : |v - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |v - z| ≤ (ddU : ℝ) * B + ddH := by
  rw [ddU_eq, ddH_eq]
  have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 2 * u)
  linarith only [he, this]

private theorem abs_le_add {v z : ℝ} {B E : ℝ} (he : |v - z| ≤ E) (hz : |z| ≤ B) : |v| ≤ B + E := by
  have := abs_sub_abs_le_abs_sub v z; linarith only [this, he, hz]

private theorem big64 {x : ℝ} (h : |x| ≤ 2 ^ 64) : |x| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
              exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem ddU_nn : (0 : ℝ) ≤ ddU := by unfold ddU; positivity
private theorem ddH_nn : (0 : ℝ) ≤ ddH := by unfold ddH; positivity
private theorem ddU_le : (ddU : ℝ) ≤ 1 / 2 ^ 52 := by unfold ddU; push_cast; norm_num
private theorem ddH_le : (ddH : ℝ) ≤ 1 / 2 ^ 1000 := by unfold ddH; push_cast; norm_num

private theorem ue_le {B : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ 64) : (ddU : ℝ) * B + ddH ≤ 1 := by
  have h1 := ddU_le; have h2 := ddH_le; have h0 := ddU_nn
  have := mul_le_mul h1 hB hB0 (by norm_num)
  linarith only [this, h2]

private theorem ue_nn {B : ℝ} (hB0 : 0 ≤ B) : 0 ≤ (ddU : ℝ) * B + ddH :=
  add_nonneg (mul_nonneg ddU_nn hB0) ddH_nn

set_option maxHeartbeats 1000000 in
/-- **The double-double head in any mode.** -/
theorem hddM_spec (m : Mode) {c0h c0l c1h z r : Binary64} {A0 A0l A1 R Br Er : ℚ} {ρ : ℝ}
    (f0 : Fin64 c0h) (f0l : Fin64 c0l) (f1 : Fin64 c1h) (fz : Fin64 z) (fr : Fin64 r)
    (h0 : |val c0h| ≤ A0) (h0l : |val c0l| ≤ A0l) (h1 : |val c1h| ≤ A1) (hz : |val z| ≤ R)
    (hr : |val r| ≤ Br) (hρ : |val r - ρ| ≤ Er)
    (hA0 : A0 ≤ 4) (hA0l : A0l ≤ 1) (hA1 : A1 ≤ 4) (hR1 : R ≤ 1) (hBr : Br ≤ 4)
    (hc1w : NoFma.hi c1h 27 = c1h) (hc1n : (2 : ℝ) ^ (-400 : ℤ) ≤ |val c1h|)
    (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|)
    (hc0 : val c0h = 0 ∨ (R * A1 ≤ |val c0h| ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val c0h|)) :
    Fin64 (hddM m c0h c0l c1h z r).1 ∧ Fin64 (hddM m c0h c0l c1h z r).2 ∧
      |val (hddM m c0h c0l c1h z r).1 + val (hddM m c0h c0l c1h z r).2 -
        (val c0h + val c0l + val z * val c1h + val z * ρ)| ≤ hddE A0 A0l A1 R Br Er ∧
      |val (hddM m c0h c0l c1h z r).2| ≤ hddL A0 A0l A1 R Br := by
  unfold hddM
  dsimp only [add64M, sub64M, mul64M]
  have hU0 := ddU_nn
  have hH0 := ddH_nn
  have hU1 := ddU_le
  have hH1 := ddH_le
  have hR0 : (0 : ℝ) ≤ R := (abs_nonneg _).trans hz
  have hA1' : (A1 : ℝ) ≤ 4 := by exact_mod_cast hA1
  have hA0' : (A0 : ℝ) ≤ 4 := by exact_mod_cast hA0
  have hA0l' : (A0l : ℝ) ≤ 1 := by exact_mod_cast hA0l
  have hBr' : (Br : ℝ) ≤ 4 := by exact_mod_cast hBr
  have hR1' : (R : ℝ) ≤ 1 := by exact_mod_cast hR1
  have hA10 : (0 : ℝ) ≤ A1 := (abs_nonneg _).trans h1
  have hA00 : (0 : ℝ) ≤ A0 := (abs_nonneg _).trans h0
  have hA0l0 : (0 : ℝ) ≤ A0l := (abs_nonneg _).trans h0l
  have hBr0 : (0 : ℝ) ≤ Br := (abs_nonneg _).trans hr
  have hRA0 : (0 : ℝ) ≤ R * A1 := mul_nonneg hR0 hA10
  have hRB0 : (0 : ℝ) ≤ R * Br := mul_nonneg hR0 hBr0
  have hRA : (R : ℝ) * A1 ≤ 4 := by
    have := mul_le_mul hR1' hA1' hA10 zero_le_one; linarith only [this]
  have hRB : (R : ℝ) * Br ≤ 4 := by
    have := mul_le_mul hR1' hBr' hBr0 zero_le_one; linarith only [this]
  -- the split of `z`
  obtain ⟨fzh, ⟨M1, e1, hM1e, hM1, -⟩, gzl, hzl, hzh⟩ :=
    NoFma.hi_spec fz (hz0.imp id fun h => (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h)
      26 ⟨le_rfl, by norm_num⟩
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num] at hzl
  generalize hzhd : (NoFma.hi z 26) = zh at *
  -- `c1h` has 26 bits
  obtain ⟨-, ⟨M2, e2, hM2e, hM2, -⟩, -, -, -⟩ :=
    NoFma.hi_spec f1 (Or.inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hc1n))
      27 ⟨by norm_num, by norm_num⟩
  rw [hc1w] at hM2e
  -- p1 = zh·c1h, exactly
  have hp1b : |val zh * val c1h| ≤ R * A1 := by
    rw [abs_mul]; exact mul_le_mul (hzh.trans hz) h1 (abs_nonneg _) hR0
  have gp1 : OnGrid (val zh * val c1h) := by
    rcases hz0 with hz0 | hz0
    · have : val zh = 0 := abs_nonpos_iff.1 (by rw [hz0, abs_zero] at hzh; exact hzh)
      rw [this, zero_mul]; exact onGrid_zero
    refine NoFma.onGrid_mul_split hM1e hM2e (by simpa using hM1) (by simpa using hM2) ?_
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hc1n)
    have : |val z| ≤ |val zh| + |val z - val zh| := by
      have := abs_add_le (val zh) (val z - val zh); rwa [add_sub_cancel] at this
    have h400 : (2 : ℝ) ^ (-500 : ℤ) ≤ (2 : ℝ) ^ (-400 : ℤ) / 2 := by norm_num
    have : (2 : ℝ) ^ (-400 : ℤ) / 2 ≤ |val zh| := by
      have h26 : 1 / 2 ^ 26 * |val z| ≤ |val z| / 2 := by
        have := abs_nonneg (val z); linarith only [this]
      have hzh' : |val z| / 2 ≤ |val zh| := by linarith only [this, hzl, h26]
      have : (2 : ℝ) ^ (-400 : ℤ) / 2 ≤ |val z| / 2 := div_le_div_of_nonneg_right hz0 (by norm_num)
      exact this.trans hzh'
    exact h400.trans this
  obtain ⟨fp1, vp1⟩ := mulM_exact m fzh f1 (big64 (hp1b.trans (by linarith only [hRA]))) gp1
  generalize hp1d : (ExecFloat.Binary.mul zh c1h m) = p1 at *
  -- s = c0h + p1
  have hsb : |val c0h + val p1| ≤ A0 + R * A1 := by
    rw [vp1]; exact (abs_add_le _ _).trans (add_le_add h0 hp1b)
  have hp1v : |val p1| ≤ R * A1 := by rw [vp1]; exact hp1b
  obtain ⟨fs, es, -⟩ := rm_add m f0 fp1 h0 hp1v (by linarith only [hA0', hRA])
  generalize hsd : (ExecFloat.Binary.add c0h p1 m) = s at *
  have es' : |val s - (val c0h + val p1)| ≤ ddU * (A0 + R * A1) + ddH := rnd_le es hsb
  -- d = c0h - s, exactly
  have gd : OnGrid (val c0h - val s) := by
    obtain ⟨-, vs⟩ := addM_spec m f0 fp1 (big64 (hsb.trans (by linarith only [hA0', hRA])))
    rw [← hsd, vs]
    rcases hc0 with hc0 | ⟨hc0, hc0b⟩
    · rw [hc0, zero_add, roundAtM_of_onGrid m (onGrid_val fp1), zero_sub]
      exact onGrid_neg (onGrid_val fp1)
    · exact f2s_first_onGrid m (onGrid_val f0) (onGrid_val fp1) (by rw [vp1]; exact hp1b.trans hc0)
        hc0b
  have hdb : |val c0h - val s| ≤ 2 * A0 + R * A1 + 1 := by
    have := abs_sub_abs_le_abs_sub (val s) (val c0h + val p1)
    have := abs_sub (val c0h) (val s)
    have hEs : (ddU : ℝ) * (A0 + R * A1) + ddH ≤ 1 :=
      ue_le (add_nonneg hA00 hRA0) (by linarith only [hA0', hRA])
    linarith only [es', hsb, this, ‹|val s| - |val c0h + val p1| ≤ _›, h0, hEs]
  obtain ⟨fd, vd⟩ := subM_exact m f0 fs (big64 (hdb.trans (by linarith only [hA0', hRA]))) gd
  generalize hdd : (ExecFloat.Binary.sub c0h s m) = d at *
  -- e = d + p1
  have hdp' : |val d + val p1| ≤ ddU * (A0 + R * A1) + ddH := by
    rw [vd, show val c0h - val s + val p1 = -(val s - (val c0h + val p1)) by ring, abs_neg]; exact es'
  have hEs1 : (ddU : ℝ) * (A0 + R * A1) + ddH ≤ 1 :=
    ue_le (add_nonneg hA00 hRA0) (by linarith only [hA0', hRA])
  have hEs0 : (0 : ℝ) ≤ ddU * (A0 + R * A1) + ddH := ue_nn (add_nonneg hA00 hRA0)
  have hdv : |val d| ≤ 2 * A0 + R * A1 + 1 := by rw [vd]; exact hdb
  obtain ⟨fe, ee, -⟩ := rm_add m fd fp1 hdv hp1v (by linarith only [hRA, hA0'])
  generalize hed : (ExecFloat.Binary.add d p1 m) = e at *
  have ee' : |val e - (val d + val p1)| ≤ ddU * (ddU * (A0 + R * A1) + ddH) + ddH :=
    rnd_le ee hdp'
  set Es : ℝ := ddU * (A0 + R * A1) + ddH with hEsd
  set Ee : ℝ := ddU * Es + ddH with hEed
  have hEe1 : Ee ≤ 1 := ue_le hEs0 (by linarith only [hEs1])
  have hEe0 : 0 ≤ Ee := ue_nn hEs0
  have heb : |val e| ≤ Es + Ee := abs_le_add ee' hdp'
  -- a1 = e + c0l
  have ha1b : |val e + val c0l| ≤ Es + Ee + A0l := (abs_add_le _ _).trans (add_le_add heb h0l)
  obtain ⟨fa1, ea1, -⟩ := rm_add m fe f0l heb h0l (by linarith only [hEs1, hEe1, hA0l'])
  generalize ha1d : (ExecFloat.Binary.add e c0l m) = a1 at *
  set E1 : ℝ := ddU * (Es + Ee + A0l) + ddH with hE1d
  have ea1' : |val a1 - (val e + val c0l)| ≤ E1 := rnd_le ea1 ha1b
  have hE11 : E1 ≤ 1 := ue_le (by linarith only [hEs0, hEe0, hA0l0])
    (by linarith only [hEs1, hEe1, hA0l'])
  have hE10 : 0 ≤ E1 := ue_nn (by linarith only [hEs0, hEe0, hA0l0])
  have ha1 : |val a1| ≤ Es + Ee + A0l + E1 := abs_le_add ea1' ha1b
  -- p2 = (z - zh)·c1h
  have hzl1 : |val z - val zh| ≤ 2 ^ 64 := by
    have := abs_nonneg (val z)
    linarith only [hzl, hz, hR1', this]
  obtain ⟨fzl, vzl⟩ := subM_exact m fz fzh (big64 hzl1) gzl
  generalize hzld : (ExecFloat.Binary.sub z zh m) = zl at *
  set B2 : ℝ := R * A1 / 2 ^ 26 with hB2d
  have hp2b : |val zl * val c1h| ≤ B2 := by
    rw [abs_mul, vzl, hB2d]
    have : |val z - val zh| ≤ R / 2 ^ 26 := by
      have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 26)
      linarith only [hzl, this]
    calc |val z - val zh| * |val c1h| ≤ R / 2 ^ 26 * A1 :=
          mul_le_mul this h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hB21 : B2 ≤ 1 := by rw [hB2d]; linarith only [hRA]
  have hB20 : 0 ≤ B2 := by rw [hB2d]; positivity
  have hzlv : |val zl| ≤ 1 := by
    rw [vzl]; have := abs_nonneg (val z); linarith only [hzl, hz, hR1', this]
  obtain ⟨fp2, ep2, -⟩ := rm_mul m fzl f1 hzlv h1 (by linarith only [hA1'])
  generalize hp2d : (ExecFloat.Binary.mul zl c1h m) = p2 at *
  set E2' : ℝ := ddU * B2 + ddH with hE2'd
  have ep2' : |val p2 - val zl * val c1h| ≤ E2' := rnd_le ep2 hp2b
  have hp2 : |val p2| ≤ B2 + E2' := abs_le_add ep2' hp2b
  have hE2'1 : E2' ≤ 1 := ue_le hB20 (by linarith only [hB21])
  have hE2'0 : 0 ≤ E2' := ue_nn hB20
  -- a2 = a1 + p2
  have ha2b : |val a1 + val p2| ≤ Es + Ee + A0l + E1 + (B2 + E2') :=
    (abs_add_le _ _).trans (add_le_add ha1 hp2)
  obtain ⟨fa2, ea2, -⟩ := rm_add m fa1 fp2 ha1 hp2 (by
    linarith only [hEs1, hEe1, hA0l', hE11, hB21, hE2'1])
  generalize ha2d : (ExecFloat.Binary.add a1 p2 m) = a2 at *
  set E2 : ℝ := ddU * (Es + Ee + A0l + E1 + (B2 + E2')) + ddH with hE2d
  have ea2' : |val a2 - (val a1 + val p2)| ≤ E2 := rnd_le ea2 ha2b
  have ha2 : |val a2| ≤ Es + Ee + A0l + E1 + (B2 + E2') + E2 := abs_le_add ea2' ha2b
  have hE21 : E2 ≤ 1 := ue_le (by linarith only [hEs0, hEe0, hA0l0, hE10, hB20, hE2'0])
    (by linarith only [hEs1, hEe1, hA0l', hE11, hB21, hE2'1])
  have hE20 : 0 ≤ E2 := ue_nn (by linarith only [hEs0, hEe0, hA0l0, hE10, hB20, hE2'0])
  -- t = z·r
  have htb : |val z * val r| ≤ R * Br := by
    rw [abs_mul]; exact mul_le_mul hz hr (abs_nonneg _) hR0
  obtain ⟨ft, et, -⟩ := rm_mul m fz fr hz hr (by linarith only [hRB])
  generalize htd : (ExecFloat.Binary.mul z r m) = t at *
  set Et : ℝ := ddU * (R * Br) + ddH with hEtd
  have et' : |val t - val z * val r| ≤ Et := rnd_le et htb
  have ht : |val t| ≤ R * Br + Et := abs_le_add et' htb
  have hEt1 : Et ≤ 1 := ue_le hRB0 (by linarith only [hRB])
  -- l = a2 + t
  have hlb : |val a2 + val t| ≤ Es + Ee + A0l + E1 + (B2 + E2') + E2 + (R * Br + Et) :=
    (abs_add_le _ _).trans (add_le_add ha2 ht)
  obtain ⟨fl, el, -⟩ := rm_add m fa2 ft ha2 ht (by
    linarith only [hEs1, hEe1, hA0l', hE11, hB21, hE2'1, hE21, hRB, hEt1])
  generalize hld : (ExecFloat.Binary.add a2 t m) = l at *
  set El : ℝ := ddU * (Es + Ee + A0l + E1 + (B2 + E2') + E2 + (R * Br + Et)) + ddH with hEld
  have el' : |val l - (val a2 + val t)| ≤ El := rnd_le el hlb
  have hl : |val l| ≤ Es + Ee + A0l + E1 + (B2 + E2') + E2 + (R * Br + Et) + El :=
    abs_le_add el' hlb
  -- the sum
  have hzr : |val z * (val r - ρ)| ≤ R * Er := by
    rw [abs_mul]; exact mul_le_mul hz hρ (abs_nonneg _) hR0
  have hz1 : val z * val c1h = val p1 + val zl * val c1h := by rw [vp1, vzl]; ring
  have key : val s + val l - (val c0h + val c0l + val z * val c1h + val z * ρ) =
      (val e - (val d + val p1)) + (val a1 - (val e + val c0l)) +
        (val p2 - val zl * val c1h) + (val a2 - (val a1 + val p2)) +
        (val t - val z * val r) + val z * (val r - ρ) + (val l - (val a2 + val t)) := by
    rw [hz1, vd]; ring
  refine ⟨fs, fl, ?_, ?_⟩
  · rw [key]
    unfold hddE; push_cast
    rw [← hEsd, ← hEed, ← hE1d, ← hB2d, ← hE2'd, ← hE2d, ← hEtd, ← hEld]
    have t1 := abs_add_le ((val e - (val d + val p1)) + (val a1 - (val e + val c0l)) +
        (val p2 - val zl * val c1h) + (val a2 - (val a1 + val p2)) +
        (val t - val z * val r) + val z * (val r - ρ)) (val l - (val a2 + val t))
    have t2 := abs_add_le ((val e - (val d + val p1)) + (val a1 - (val e + val c0l)) +
        (val p2 - val zl * val c1h) + (val a2 - (val a1 + val p2)) +
        (val t - val z * val r)) (val z * (val r - ρ))
    have t3 := abs_add_le ((val e - (val d + val p1)) + (val a1 - (val e + val c0l)) +
        (val p2 - val zl * val c1h) + (val a2 - (val a1 + val p2))) (val t - val z * val r)
    have t4 := abs_add_le ((val e - (val d + val p1)) + (val a1 - (val e + val c0l)) +
        (val p2 - val zl * val c1h)) (val a2 - (val a1 + val p2))
    have t5 := abs_add_le ((val e - (val d + val p1)) + (val a1 - (val e + val c0l)))
        (val p2 - val zl * val c1h)
    have t6 := abs_add_le (val e - (val d + val p1)) (val a1 - (val e + val c0l))
    linarith only [t1, t2, t3, t4, t5, t6, ee', ea1', ep2', ea2', et', hzr, el']
  · unfold hddL; push_cast
    rw [← hEsd, ← hEed, ← hE1d, ← hB2d, ← hE2'd, ← hE2d, ← hEtd, ← hEld]
    exact hl

end Mathri.F64

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem fin_zero64 : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  have h := val_ofNatBits_grid false 0 0 (by norm_num) (by norm_num) (Or.inl rfl)
  simpa using h

private theorem eta_le {z : ℝ} (hz0 : (2 : ℝ) ^ (-400 : ℤ) ≤ |z|) : 8 * η ≤ |z| * (1 / 2 ^ 600) := by
  have : 8 * η ≤ (2 : ℝ) ^ (-400 : ℤ) * (1 / 2 ^ 600) := by unfold η; norm_num
  exact this.trans (mul_le_mul_of_nonneg_right hz0 (by norm_num))

set_option maxHeartbeats 400000 in
/-- **The double-double head with `c0 = 0`**, relative to `z`: the product `zh·c1h` is `s`, and
`l` carries `zl·c1h + z·r` with three roundings. -/
theorem hddM_spec0 (m : Mode) {c1h z r : Binary64} {A1 Br Er ρ : ℝ}
    (f1 : Fin64 c1h) (fz : Fin64 z) (fr : Fin64 r)
    (h1 : |val c1h| ≤ A1) (hz : |val z| ≤ 1) (hr : |val r| ≤ Br) (hρ : |val r - ρ| ≤ Er)
    (hA1 : A1 ≤ 4) (hBr : Br ≤ 4)
    (hc1w : NoFma.hi c1h 27 = c1h) (hc1n : (2 : ℝ) ^ (-400 : ℤ) ≤ |val c1h|)
    (hz0 : (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    Fin64 (hddM m (f64w 0) (f64w 0) c1h z r).1 ∧ Fin64 (hddM m (f64w 0) (f64w 0) c1h z r).2 ∧
      val (hddM m (f64w 0) (f64w 0) c1h z r).1 = val (NoFma.hi z 26) * val c1h ∧
      |val (hddM m (f64w 0) (f64w 0) c1h z r).1 + val (hddM m (f64w 0) (f64w 0) c1h z r).2 -
        (val z * val c1h + val z * ρ)| ≤
          |val z| * (Er + 3 / 2 ^ 52 * (A1 / 2 ^ 26 + Br) + 1 / 2 ^ 600) ∧
      |val (hddM m (f64w 0) (f64w 0) c1h z r).2| ≤
        |val z| * (2 * (A1 / 2 ^ 26 + Br) + 1 / 2 ^ 600) := by
  unfold hddM
  dsimp only [add64M, sub64M, mul64M]
  obtain ⟨fo, vo⟩ := fin_zero64
  have hA10 : 0 ≤ A1 := (abs_nonneg _).trans h1
  have hBr0 : 0 ≤ Br := (abs_nonneg _).trans hr
  have hza := abs_nonneg (val z)
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη0 : 0 ≤ η := by unfold η; positivity
  have h8η := eta_le hz0
  -- the split of `z`
  obtain ⟨fzh, ⟨M1, e1, hM1e, hM1, -⟩, gzl, hzl, hzh⟩ :=
    NoFma.hi_spec fz (Or.inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hz0))
      26 ⟨le_rfl, by norm_num⟩
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num] at hzl
  generalize hzhd : (NoFma.hi z 26) = zh at *
  obtain ⟨-, ⟨M2, e2, hM2e, hM2, -⟩, -, -, -⟩ :=
    NoFma.hi_spec f1 (Or.inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hc1n))
      27 ⟨by norm_num, by norm_num⟩
  rw [hc1w] at hM2e
  have hp1b : |val zh * val c1h| ≤ 4 := by
    rw [abs_mul]; exact mul_le_mul (hzh.trans hz) (h1.trans hA1) (abs_nonneg _) zero_le_one |>.trans
      (by norm_num)
  have gp1 : OnGrid (val zh * val c1h) := by
    refine NoFma.onGrid_mul_split hM1e hM2e (by simpa using hM1) (by simpa using hM2) ?_
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hc1n)
    have hzz : |val z| ≤ |val zh| + |val z - val zh| := by
      have := abs_add_le (val zh) (val z - val zh); rwa [add_sub_cancel] at this
    have h26 : 1 / 2 ^ 26 * |val z| ≤ |val z| / 2 := by linarith only [hza]
    have h400 : (2 : ℝ) ^ (-500 : ℤ) ≤ (2 : ℝ) ^ (-400 : ℤ) / 2 := by norm_num
    have : (2 : ℝ) ^ (-400 : ℤ) / 2 ≤ |val z| / 2 := div_le_div_of_nonneg_right hz0 (by norm_num)
    have hzh2 : |val z| / 2 ≤ |val zh| := by linarith only [hzz, hzl, h26]
    exact h400.trans (this.trans hzh2)
  have b64 : ∀ {x : ℝ}, |x| ≤ 4 → |x| ≤ 2 ^ (1023 : ℤ) := fun h => big64 (h.trans (by norm_num))
  obtain ⟨fp1, vp1⟩ := mulM_exact m fzh f1 (b64 hp1b) gp1
  generalize hp1d : (ExecFloat.Binary.mul zh c1h m) = p1 at *
  -- s = 0 + p1
  have hs0 : |val (f64w 0) + val p1| ≤ 4 := by rw [vo, zero_add, vp1]; exact hp1b
  obtain ⟨fs, vs⟩ := addM_exact m fo fp1 (b64 hs0) (by rw [vo, zero_add]; exact onGrid_val fp1)
  rw [vo, zero_add] at vs
  generalize hsd : (ExecFloat.Binary.add (f64w 0) p1 m) = s at *
  -- d = 0 - s, e = d + p1 = 0, a1 = e + 0 = 0
  have hd0 : |val (f64w 0) - val s| ≤ 4 := by rw [vo, zero_sub, abs_neg, vs, vp1]; exact hp1b
  obtain ⟨fd, vd⟩ := subM_exact m fo fs (b64 hd0) (by rw [vo, zero_sub]; exact onGrid_neg (onGrid_val fs))
  generalize hdd : (ExecFloat.Binary.sub (f64w 0) s m) = d at *
  have hde : val d + val p1 = 0 := by rw [vd, vo, vs]; ring
  obtain ⟨fe, ve⟩ := addM_exact m fd fp1 (by rw [hde, abs_zero]; positivity) (by rw [hde]; exact onGrid_zero)
  rw [hde] at ve
  generalize hed : (ExecFloat.Binary.add d p1 m) = e at *
  obtain ⟨fa1, va1⟩ := addM_exact m fe fo (by rw [ve, vo, add_zero, abs_zero]; positivity)
    (by rw [ve, vo, add_zero]; exact onGrid_zero)
  rw [ve, vo, add_zero] at va1
  generalize ha1d : (ExecFloat.Binary.add e (f64w 0) m) = a1 at *
  -- zl = z - zh, p2 = zl·c1h rounded
  have hzlz : |val z - val zh| ≤ |val z| / 2 ^ 26 := by linarith only [hzl]
  have hzl1 : |val z - val zh| ≤ 1 := by linarith only [hzlz, hz]
  obtain ⟨fzl, vzl⟩ := subM_exact m fz fzh (big64 (hzl1.trans (by norm_num))) gzl
  generalize hzld : (ExecFloat.Binary.sub z zh m) = zl at *
  have hzlv : |val zl| ≤ 1 := by rw [vzl]; exact hzl1
  have hpz : |val zl * val c1h| ≤ |val z| * (A1 / 2 ^ 26) := by
    rw [abs_mul, vzl]
    calc |val z - val zh| * |val c1h| ≤ |val z| / 2 ^ 26 * A1 :=
          mul_le_mul hzlz h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨fp2, ep2, hb⟩ := rm_mul m fzl f1 hzlv (h1.trans hA1) (by norm_num)
  generalize hp2d : (ExecFloat.Binary.mul zl c1h m) = p2 at *
  -- a2 = a1 + p2 = p2
  have ha2 : |val a1 + val p2| ≤ 2 ^ (1023 : ℤ) := by
    rw [va1, zero_add]
    exact big64 (hb.trans (by norm_num))
  obtain ⟨fa2, va2⟩ := addM_exact m fa1 fp2 ha2 (by rw [va1, zero_add]; exact onGrid_val fp2)
  rw [va1, zero_add] at va2
  generalize ha2d : (ExecFloat.Binary.add a1 p2 m) = a2 at *
  -- t = z·r
  have hzr : |val z * val r| ≤ |val z| * Br := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr hza
  obtain ⟨ft, et, hbt⟩ := rm_mul m fz fr hz (hr.trans hBr) (by norm_num)
  generalize htd : (ExecFloat.Binary.mul z r m) = t at *
  -- l = a2 + t
  have hu' : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη' : η = 1 / 2 ^ 1075 := by unfold η; norm_num
  rw [hu', hη'] at ep2 et
  rw [hη'] at h8η
  have hp2b : |val a2| ≤ |val z| * (A1 / 2 ^ 26) * (1 + 2 / 2 ^ 53) + 2 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub (val p2) (val zl * val c1h)
    rw [va2]; linarith only [this, ep2, hpz]
  have htb : |val t| ≤ |val z| * Br * (1 + 2 / 2 ^ 53) + 2 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub (val t) (val z * val r)
    linarith only [this, et, hzr]
  have hzA : |val z| * (A1 / 2 ^ 26) ≤ 1 := by
    have := mul_le_mul hz (by linarith only [hA1] : A1 / 2 ^ 26 ≤ 1) (by positivity) zero_le_one
    linarith only [this]
  have hzB : |val z| * Br ≤ 4 := by
    have := mul_le_mul hz hBr hBr0 zero_le_one; linarith only [this]
  obtain ⟨fl, el, -⟩ := rm_add m fa2 ft hp2b htb (by linarith only [hzA, hzB])
  rw [hu', hη'] at el
  generalize hld : (ExecFloat.Binary.add a2 t m) = l at *
  have hat : |val a2 + val t| ≤ |val z| * (A1 / 2 ^ 26) * (1 + 2 / 2 ^ 53) +
      |val z| * Br * (1 + 2 / 2 ^ 53) + 4 / 2 ^ 1075 :=
    (abs_add_le _ _).trans (by linarith only [hp2b, htb])
  have hzE : |val z * (val r - ρ)| ≤ |val z| * Er := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hρ hza
  refine ⟨fs, fl, by rw [vs, vp1], ?_, ?_⟩
  · have key : val s + val l - (val z * val c1h + val z * ρ) =
        (val l - (val a2 + val t)) + (val p2 - val zl * val c1h) + (val t - val z * val r) +
          val z * (val r - ρ) := by
      rw [vs, vp1, va2, vzl]; ring
    rw [key]
    have h4 := abs_add_le ((val l - (val a2 + val t)) + (val p2 - val zl * val c1h) +
      (val t - val z * val r)) (val z * (val r - ρ))
    have h3 := abs_add_le ((val l - (val a2 + val t)) + (val p2 - val zl * val c1h))
      (val t - val z * val r)
    have h2 := abs_add_le (val l - (val a2 + val t)) (val p2 - val zl * val c1h)
    have hzA0 : 0 ≤ |val z| * (A1 / 2 ^ 26) := by positivity
    have hzB0 : 0 ≤ |val z| * Br := mul_nonneg hza hBr0
    linarith only [h4, h3, h2, el, ep2, et, hat, hpz, hzr, hzE, h8η, hzA0, hzB0]
  · have := abs_sub_abs_le_abs_sub (val l) (val a2 + val t)
    have hzA0 : 0 ≤ |val z| * (A1 / 2 ^ 26) := by positivity
    have hzB0 : 0 ≤ |val z| * Br := mul_nonneg hza hBr0
    linarith only [this, el, hat, h8η, hzA0, hzB0]

end Mathri.F64
