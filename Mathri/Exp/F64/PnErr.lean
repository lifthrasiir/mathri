/-
The `pN` tiers of the binary64 `exp` (`Mathri.Exp.pnEFn`): their reductions with FMA (`pnE_lin`) and
without (`pnEn_lin`), the fast path on `|x| < 700` (`pnEF_V`), and the promises, given a faithful slow
path (`pnE_p0`, `pnE_p1`, `pnE_pN`). No axiom.

With FMA, `z = x - n·H` is off the reduced argument by `n·L`, at most `2.4·10^-14`, which the
polynomial's terms of degree 2 and above miss: `150` of the `δ` (in units of `2^-63`) of `PnKer`,
where `p0` allows `250`. The linear term has it.
-/
module

public import Mathri.Exp.F64.P0.WindowFn
public import Mathri.Exp.F64.PnFn
public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Exp.Spec
public import Mathri.Exp2.F64.PnErr
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp.F64.Red
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `log 2/512` to 30 bits, and the rest. -/
def wPnL2H : Nat := 0x3f562e42ff000000
def wPnL2L : Nat := 0xbd3718432a1b0e26

/-- The words of a program of `exp`. -/
def pnEV (f : Bool) (W : QuickWords) : PnWords :=
  match f with
  | true => ⟨W, wQInv, wQL2H, wQL2L⟩
  | false => ⟨W, wQInv, wPnL2H, wPnL2L⟩

/-- The bound on the reduced argument. -/
def ρpE : ℚ := 67691 / 10 ^ 8

private theorem le1023 {a : ℝ} (h : a ≤ 1) : a ≤ 2 ^ (1023 : ℤ) :=
  h.trans (one_le_zpow₀ (by norm_num) (by norm_num))

/-- `a + tr`, rounded, for the tail `tr` of the table. -/
theorem addTail {a tr : Binary64} {A σ : ℝ} (fa : Fin64 a) (ftr : Fin64 tr)
    (htr : |val tr| ≤ 1 / 2 ^ 53) (ha : |val a - A| ≤ σ) (hA : |A| ≤ 7 / 10000)
    (hσ : σ ≤ 1 / 10000) :
    Fin64 (a + tr) ∧ |val (a + tr) - (A + val tr)| ≤ σ + 1 / 2 ^ 64 + 1 / 2 ^ 200 := by
  have hs : |val a + val tr| ≤ 1 / 2 ^ 10 := by
    have h1 := abs_le_of_sub ha
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, hA, htr, hσ]
  have fs := add_fin fa ftr (le1023 (hs.trans (by norm_num)))
  have es := rnd_lt 10 (by norm_num) hs
  rw [← add_val fs] at es
  refine ⟨fs, ?_⟩
  rw [show val (a + tr) - (A + val tr) = (val (a + tr) - (val a + val tr)) + (val a - A) by ring]
  refine (abs_add_le _ _).trans ?_
  norm_num at es ⊢
  linarith only [es, ha]

private theorem hR (tl : Bool) (t : ℝ) :
    (if tl then (1 : ℝ) else 0) * t = if tl then t else 0 := by cases tl <;> simp

/-- **The reduction with FMA.** -/
theorem pnE_lin (tl : Bool) {W : QuickWords} {T : List (BitVec 64)}
    (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    let s := pnSF true (pnEV true W) x
    let k := s - d64 wSH52
    let z := pnZF true (pnEV true W) x k
    let tr := quickTrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
    Fin64 tr ∧ |val tr| ≤ 1 / 2 ^ 53 ∧
    PnLin (val x) (Real.log 2 / 512) (ExecFloat.Binary.toNatBits s) z
      (pnLF true true tl (pnEV true W) k z tr) ((1 : ℚ) : ℝ) ρpE (24 / 10 ^ 15) (1 / 2 ^ 63 + 1 / 2 ^ 90)
      ((if tl then 1 else 0) * val tr) := by
  intro s k z tr
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨n, hn, ⟨fk, vk, fz, ez⟩, fr, hrz, hz, hmod⟩ := quickERedH (b := 0) hx hxa.le fS
    (by rw [vS]; norm_num) (by norm_num)
  rw [add_zero] at hmod
  have hn' : |(n : ℝ)| ≤ 518400 := hn.trans (by norm_num)
  obtain ⟨ftr, htr⟩ := pnTr_le hT _ n hn' hmod
  refine ⟨ftr, htr, n, hn', ?_, fz, ?_, ?_⟩
  · unfold ρpE; push_cast; exact hz
  · have h1 : |(n : ℝ) * (7525737178955839 / 166153499473114484112975882535043072)| ≤ 235 / 10 ^ 16 :=
      (pm hn (le_refl _)).trans (by norm_num [abs_of_pos])
    have h2 := abs_add_le (val z - (val x - n * (Real.log 2 / 512)) -
      n * (7525737178955839 / 166153499473114484112975882535043072))
      (n * (7525737178955839 / 166153499473114484112975882535043072))
    rw [sub_add_cancel] at h2
    refine h2.trans ((add_le_add ez h1).trans (by norm_num))
  · rw [hR]
    push_cast
    rw [one_mul]
    cases tl
    · refine ⟨fr, ?_, hmod⟩
      rw [ite_eq_right (by simp), add_zero]
      exact hrz.trans (by norm_num)
    · obtain ⟨f1, h1⟩ := addTail fr ftr htr hrz (hz.trans (by norm_num)) (by norm_num)
      exact ⟨f1, by rw [ite_eq_left rfl]; exact h1.trans (by norm_num), hmod⟩

private theorem wNL_red : Fin64 (d64 wPnL2H) ∧ val (d64 wPnL2H) = ((372130559 : ℕ) : ℝ) / 2 ^ 38 ∧
    Fin64 (d64 wPnL2L) ∧
    val (d64 wPnL2L) = -3250300606318355 / 39614081257132168796771975168 := by
  have h2 := of_decodes (w := wPnL2H) (q := 372130559 / 274877906944) (by decide +kernel)
  have h3 := of_decodes (w := wPnL2L) (q := -3250300606318355 / 39614081257132168796771975168)
    (by decide +kernel)
  push_cast at h2 h3
  exact ⟨h2.1, by rw [h2.2]; norm_num, h3.1, h3.2⟩

/-- **The reduction without FMA.** -/
theorem pnEn_lin (tl : Bool) {W : QuickWords} {T : List (BitVec 64)}
    (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    let s := pnSF false (pnEV false W) x
    let k := s - d64 wSH52
    let z := pnZF false (pnEV false W) x k
    let tr := quickTrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
    Fin64 tr ∧ |val tr| ≤ 1 / 2 ^ 53 ∧
    PnLin (val x) (Real.log 2 / 512) (ExecFloat.Binary.toNatBits s) z
      (pnLF false true tl (pnEV false W) k z tr) ((1 : ℚ) : ℝ) ρpE (1 / 2 ^ 64 + 1 / 2 ^ 72)
      (1 / 2 ^ 63 + 1 / 2 ^ 71) ((if tl then 1 else 0) * val tr) := by
  intro s k z tr
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨f1, v1, -⟩ := wQ_red
  obtain ⟨f2, v2, f3, v3⟩ := wNL_red
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hinv : |3248660424278399 / 4398046511104 - 1 / (Real.log 2 / 512)| ≤ 1 / 2 ^ 42 := by
    rw [one_div_div, abs_le]
    constructor
    · have : 512 / Real.log 2 ≤ 3248660424278399 / 4398046511104 + 1 / 2 ^ 42 := by
        rw [div_le_iff₀ hL0]; norm_num at l1 ⊢; linarith only [l1]
      linarith only [this]
    · have : 3248660424278399 / 4398046511104 - 1 / 2 ^ 42 ≤ 512 / Real.log 2 := by
        rw [le_div_iff₀ hL0]; norm_num at l2 ⊢; linarith only [l2]
      linarith only [this]
  have hC : |val (d64 wQInv)| ≤ 73867 / 100 := by rw [v1]; norm_num [abs_le]
  obtain ⟨n, hn, fr, hrz, hz, hmod⟩ := stepRedN (Λ := Real.log 2 / 512) (N := 517101) (g := 10) hx f1 fS
    f2 f3 vS v2 v3 (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by norm_num at l1 ⊢; linarith only [l1]) (by norm_num at l2 ⊢; linarith only [l2])
    ((pm hxa.le hC).trans (by norm_num)) (by norm_num)
    (by
      rw [show val x * val (d64 wQInv) - val x / (Real.log 2 / 512) =
        val x * (3248660424278399 / 4398046511104 - 1 / (Real.log 2 / 512)) by rw [v1]; ring]
      exact (pm hxa.le hinv).trans (by norm_num))
    (by rw [abs_div, abs_neg]; norm_num [abs_of_pos])
    (by
      have : |((372130559 : ℕ) : ℝ) / 2 ^ 38 +
          -3250300606318355 / 39614081257132168796771975168 - Real.log 2 / 512| ≤ 1 / 2 ^ 118 + 26 / 10 ^ 31 := by
        rw [abs_le]; norm_num at l1 l2 ⊢; constructor <;> linarith only [l1, l2]
      refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num))
  have hn' : |(n : ℝ)| ≤ 518400 := hn.trans (by norm_num)
  have hz' : |val x - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8 := by
    refine hz.trans ?_
    norm_num at l2 ⊢; linarith only [l2]
  obtain ⟨ftr, htr⟩ := pnTr_le hT _ n hn' hmod
  refine ⟨ftr, htr, n, hn', ?_, fr, hrz, ?_⟩
  · unfold ρpE; push_cast; exact hz'
  · rw [hR]
    push_cast
    rw [one_mul]
    cases tl
    · refine ⟨fr, ?_, hmod⟩
      rw [ite_eq_right (by simp), add_zero]
      exact hrz.trans (by norm_num)
    · obtain ⟨f1, h1⟩ := addTail fr ftr htr hrz (hz'.trans (by norm_num)) (by norm_num)
      exact ⟨f1, by rw [ite_eq_left rfl]; exact h1.trans (by norm_num), hmod⟩

/-- **The kernel**, `B` the error of its polynomial. -/
theorem pnETQ_ker (f tl : Bool) {d4 : Bool} {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ}
    (hI : PnInst d4 W T 1 1 ρpE B 1 c2 c3 c4) (h2 : |c2| ≤ 51 / 100) (h3 : |c3| ≤ 1 / 5)
    (h4 : |c4| ≤ 1 / 5) {δ : ℝ} (hδ : 156 / 2 ^ 63 + (B : ℝ) ≤ δ / 2 ^ 63)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    PnKer (pnETQ f true tl d4 (pnEV f W) T x).1 (pnETQ f true tl d4 (pnEV f W) T x).2 (Real.exp (val x)) δ
      (if tl then 1 else 0) := by
  have hb : (if tl then (1 : ℝ) else 0) = 0 ∨ (if tl then (1 : ℝ) else 0) = 1 := by cases tl <;> simp
  have g2 : |(c2 : ℝ)| ≤ 51 / 100 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have g3 : |(c3 : ℝ)| ≤ 1 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  have g4 : |((pnC4 d4 c4 : ℚ) : ℝ)| ≤ 1 / 5 := by
    unfold pnC4
    split_ifs
    · have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    · simp
  have hK : ∀ e : ℝ, 0 ≤ e → e ≤ 24 / 10 ^ 15 → 2 * ((ρpE : ℝ) + e) * |(c2 : ℝ)| +
      3 * ((ρpE : ℝ) + e) ^ 2 * |(c3 : ℝ)| + 4 * ((ρpE : ℝ) + e) ^ 3 * |((pnC4 d4 c4 : ℚ) : ℝ)| ≤
        691 / 1000000 := by
    intro e he0 he
    have hr : (ρpE : ℝ) + e ≤ 67692 / 10 ^ 8 := by unfold ρpE; push_cast; linarith only [he]
    have hr0 : 0 ≤ (ρpE : ℝ) + e := by unfold ρpE; push_cast; linarith only [he0]
    have m1 := mul_le_mul hr g2 (abs_nonneg _) (by norm_num)
    have m2 := mul_le_mul (pow_le_pow_left₀ hr0 hr 2) g3 (abs_nonneg _) (by norm_num)
    have m3 := mul_le_mul (pow_le_pow_left₀ hr0 hr 3) g4 (abs_nonneg _) (by norm_num)
    norm_num at m1 m2 m3 ⊢
    linarith only [m1, m2, m3]
  have hL : (1 : ℝ) ∈ Set.Icc ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by simp
  rw [show Real.exp (val x) = Real.exp (val x * 1) by rw [mul_one]]
  cases f
  · obtain ⟨-, htr, hlin⟩ := pnEn_lin tl (W := W) hI.tab hx hxa
    refine pnKer_lin false hI hL (by ring) hlin hb htr ?_ ?_ ?_
      (hK _ (by positivity) (by norm_num)) ?_
    · unfold ρpE; norm_num
    · unfold ρpE; norm_num
    · unfold ρpE; norm_num
    · refine le_trans ?_ hδ; norm_num
  · obtain ⟨-, htr, hlin⟩ := pnE_lin tl (W := W) hI.tab hx hxa
    refine pnKer_lin true hI hL (by ring) hlin hb htr ?_ ?_ ?_
      (hK _ (by positivity) (by norm_num)) ?_
    · unfold ρpE; norm_num
    · unfold ρpE; norm_num
    · unfold ρpE; norm_num
    · refine le_trans ?_ hδ; norm_num

/-- **The kernel without FMA**: its reduced argument is whole, and `δ` that much smaller. -/
theorem pnETQ_kerN (tl : Bool) {d4 : Bool} {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ}
    (hI : PnInst d4 W T 1 1 ρpE B 1 c2 c3 c4) (h2 : |c2| ≤ 51 / 100) (h3 : |c3| ≤ 1 / 5)
    (h4 : |c4| ≤ 1 / 5) {δ : ℝ} (hδ : 2 / 2 ^ 63 + (B : ℝ) ≤ δ / 2 ^ 63)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    PnKer (pnETQ false true tl d4 (pnEV false W) T x).1 (pnETQ false true tl d4 (pnEV false W) T x).2 (Real.exp (val x)) δ
      (if tl then 1 else 0) := by
  have hb : (if tl then (1 : ℝ) else 0) = 0 ∨ (if tl then (1 : ℝ) else 0) = 1 := by cases tl <;> simp
  have g2 : |(c2 : ℝ)| ≤ 51 / 100 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have g3 : |(c3 : ℝ)| ≤ 1 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  have g4 : |((pnC4 d4 c4 : ℚ) : ℝ)| ≤ 1 / 5 := by
    unfold pnC4
    split_ifs
    · have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    · simp
  have hK : ∀ e : ℝ, 0 ≤ e → e ≤ 24 / 10 ^ 15 → 2 * ((ρpE : ℝ) + e) * |(c2 : ℝ)| +
      3 * ((ρpE : ℝ) + e) ^ 2 * |(c3 : ℝ)| + 4 * ((ρpE : ℝ) + e) ^ 3 * |((pnC4 d4 c4 : ℚ) : ℝ)| ≤
        691 / 1000000 := by
    intro e he0 he
    have hr : (ρpE : ℝ) + e ≤ 67692 / 10 ^ 8 := by unfold ρpE; push_cast; linarith only [he]
    have hr0 : 0 ≤ (ρpE : ℝ) + e := by unfold ρpE; push_cast; linarith only [he0]
    have m1 := mul_le_mul hr g2 (abs_nonneg _) (by norm_num)
    have m2 := mul_le_mul (pow_le_pow_left₀ hr0 hr 2) g3 (abs_nonneg _) (by norm_num)
    have m3 := mul_le_mul (pow_le_pow_left₀ hr0 hr 3) g4 (abs_nonneg _) (by norm_num)
    norm_num at m1 m2 m3 ⊢
    linarith only [m1, m2, m3]
  have hL : (1 : ℝ) ∈ Set.Icc ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by simp
  rw [show Real.exp (val x) = Real.exp (val x * 1) by rw [mul_one]]
  obtain ⟨-, htr, hlin⟩ := pnEn_lin tl (W := W) hI.tab hx hxa
  refine pnKer_lin false hI hL (by ring) hlin hb htr ?_ ?_ ?_
    (hK _ (by positivity) (by norm_num)) ?_
  · unfold ρpE; norm_num
  · unfold ρpE; norm_num
  · unfold ρpE; norm_num
  · refine le_trans ?_ hδ; norm_num

/-- **The fast path**. -/
theorem pnEF_V (f tl : Bool) {d4 : Bool} {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ}
    (hI : PnInst d4 W T 1 1 ρpE B 1 c2 c3 c4) (h2 : |c2| ≤ 51 / 100) (h3 : |c3| ≤ 1 / 5)
    (h4 : |c4| ≤ 1 / 5) {δ : ℝ} (hδ : 156 / 2 ^ 63 + (B : ℝ) ≤ δ / 2 ^ 63) (hδ' : δ ≤ 1000000)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    PnV (pnEF f true tl d4 (pnEV f W) T x) (Real.exp (val x)) δ (if tl then 1 else 0) :=
  pnYF_V f (pnETQ_ker f tl hI h2 h3 h4 hδ hx hxa) (by cases tl <;> simp) hδ'

/-! ## The whole functions -/

private theorem wordAbs_quickE : wordAbs wPnHiE.toNat = 700 := by
  change wordAbs 0x4085e00000000000 = 700
  unfold wordAbs; norm_num

/-- A fast path within `2^p` ulp on `|x| < 700`, `p ≥ 0`, and a faithful slow path. -/
theorem pnE_shell {fast : Binary64 → Binary64} {slow : Binary64 → Binary64} {p : ℕ}
    (hS : ExpSpec64 slow 0)
    (hF : ∀ x : Binary64, Fin64 x → |val x| < 700 →
      Fin64 (fast x) ∧ |val (fast x) - Real.exp (val x)| ≤ 2 ^ (p : ℤ) * ulp (Real.exp (val x))) :
    ExpSpec64 (pnShellF wPnHiE fast slow) p := by
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 700 ≤ |val x|) → pnShellF wPnHiE fast slow x = slow x :=
    fun x hx => pnShell_slow (by decide) (by decide) wordAbs_quickE _ _ hx
  have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases pnShell_or (by decide) (by decide) wordAbs_quickE fast slow x with ⟨-, hxa, he⟩ | he
    · rw [he]; exact hF x hx hxa
    · rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx h1024
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge (Real.exp (val x)))
      refine mul_le_mul_of_nonneg_right ?_ hu
      rw [zpow_zero, zpow_natCast]; exact one_le_pow₀ (by norm_num)
  · rw [hslow x (fun _ => le_abs.2 (.inl (by linarith only [h, hL])))]; exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by linarith only [h, hL])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

variable {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ} {slow : Fn1D}

/-- **`p0`**: the table's tail and degree 4, and `slow` for the tiny `x`. -/
theorem pnE_p0 (f : Bool) (hI : PnInst true W T 1 1 ρpE B 1 c2 c3 c4) (h2 : |c2| ≤ 51 / 100)
    (h3 : |c3| ≤ 1 / 5) (h4 : |c4| ≤ 1 / 5) (hB : B ≤ 80 / 2 ^ 63) (hS : ExpSpec64 slow.run 0)
    (name : String) :
    ExpSpec64 (pnEWFn wPnHiE f true (pnEV f W) T slow name).run 0 := by
  rw [show (pnEWFn wPnHiE f true (pnEV f W) T slow name).run = _ from
    funext (pnEWFn_run _ f true _ (quickTab_spec hI.tab).1 slow name), pnShellWF_eq (by decide)]
  have hB' : (B : ℝ) ≤ 80 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  refine pnE_shell (p := 0) hS fun x hx hxa => ?_
  split_ifs
  · exact hS.1 x hx (by
        have := Real.log_two_gt_d9; linarith only [(abs_lt.1 hxa).2, this])
  · exact pnEnd_p0 (δ := 240)
      (pnEF_V f true hI h2 h3 h4 (by linarith only [hB']) (by norm_num) hx hxa) (by norm_num)

/-- **`p1`**: degree 4 without the tail. -/
theorem pnE_p1 (f : Bool) (hI : PnInst true W T 1 1 ρpE B 1 c2 c3 c4) (h2 : |c2| ≤ 51 / 100)
    (h3 : |c3| ≤ 1 / 5) (h4 : |c4| ≤ 1 / 5) (hB : B ≤ 80 / 2 ^ 63) (hS : ExpSpec64 slow.run 0)
    (name : String) :
    ExpSpec64 (pnEFn wPnHiE f true false true (pnEV f W) T slow name).run 1 := by
  rw [show (pnEFn wPnHiE f true false true (pnEV f W) T slow name).run = _ from
    funext (pnEFn_run _ f true false true _ (quickTab_spec hI.tab).1 slow name)]
  have hB' : (B : ℝ) ≤ 80 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  exact pnE_shell (p := 1) hS fun x hx hxa => pnEnd_p1 (δ := 240)
    (pnEF_V f false hI h2 h3 h4 (by linarith only [hB']) (by norm_num) hx hxa) (by norm_num)

/-- **`p4`**: degree 3 without the tail. -/
theorem pnE_p4 (f : Bool) (hI : PnInst false W T 1 1 ρpE B 1 c2 c3 c4) (h2 : |c2| ≤ 51 / 100)
    (h3 : |c3| ≤ 1 / 5) (h4 : |c4| ≤ 1 / 5) (hB : B ≤ 14000 / 2 ^ 63) (hS : ExpSpec64 slow.run 0)
    (name : String) :
    ExpSpec64 (pnEFn wPnHiE f true false false (pnEV f W) T slow name).run 4 := by
  rw [show (pnEFn wPnHiE f true false false (pnEV f W) T slow name).run = _ from
    funext (pnEFn_run _ f true false false _ (quickTab_spec hI.tab).1 slow name)]
  have hB' : (B : ℝ) ≤ 14000 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  exact pnE_shell (p := 4) hS fun x hx hxa => pnEnd_pN (δ := 14200)
    (pnEF_V f false hI h2 h3 h4 (by linarith only [hB']) (by norm_num) hx hxa) (by norm_num)
    (by norm_num) (by norm_num)

end Mathri.Exp
