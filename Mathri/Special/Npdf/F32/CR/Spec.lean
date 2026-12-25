/-
`mathri_npdff_cr` and `mathri_npdff_in` (`Mathri.Special.Npdf.shape` around the kernel `npdfK`) in every
rounding mode, from the axiom `Mathri.TMD.npdff_cell` and the checks of the exceptions
(`Mathri.Special.Npdf.CROK`): for `2^-13 ≤ |x| < 14.5` the kernel within `2^-49` of `e^(-x²/2)/√(2π)`,
relatively, or the exception, in its cell; for `|x| < 2^-13` the binary64 nearest `1/√(2π)`, in the
cell of the exact value; from `14.5` on the value is below `2^-150`, with `2^-200`.
-/
module

public import Mathri.Special.Npdf.F32.Fn
public import Mathri.Special.Npdf.F32.CR.TMD
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.F64.Mode
import Mathri.F64.ModeRound
import Mathri.Real.Log2
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Npdf

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Ndtr
open Mathri.F32 (inf32 ninf32)
open Mathri.Exp2.F64.AnyMode.Data (T512)
open Mathri.Erfc (erfcZ)

set_option exponentiation.threshold 2000

/-- The words of the kernel's range: those the exceptions may have. -/
def inRange (w : ℕ) : Bool := decide (wLo ≤ w) && decide (w < wHi)

/-- The checks of the exceptions `X` against the axiom's list. -/
structure CROK (X near : List (ℕ × ℕ)) : Prop where
  exc : excOK X near = true
  cov : cover near X = true
  rng : excIn X inRange = true

private theorem wa_lo : F32.wordAbs32 0x39000000 = 1 / 2 ^ 13 := by unfold F32.wordAbs32; norm_num
private theorem wa_hi : F32.wordAbs32 0x41680000 = 29 / 2 := by unfold F32.wordAbs32; norm_num

/-- `1/√(2π)` against its binary64 `C`. -/
private theorem c_close : |7186705221432913 / 2 ^ 54 - 1 / √(2 * Real.pi)| ≤ 1 / 2 ^ 55 := by
  have hs : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have a1 : √(2 * Real.pi) ≤ 1 / (7186705221432913 / 2 ^ 54 - 1 / 2 ^ 55) :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num at p2 ⊢; linarith only [p2]⟩
  have a2 : 1 / (7186705221432913 / 2 ^ 54 + 1 / 2 ^ 55) ≤ √(2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by norm_num at p1 ⊢; linarith only [p1])
  have b1 := one_div_le_one_div_of_le hs a1
  have b2 := one_div_le_one_div_of_le (by norm_num) a2
  rw [one_div_one_div] at b1 b2
  rw [abs_le]; constructor <;> linarith only [b1, b2]

private theorem c_spec : Fin64 (f64w wC) ∧ val (f64w wC) = 7186705221432913 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := wC) (q := 7186705221432913 / 2 ^ 54)
    (by unfold wC; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

theorem npdf_eq (x : ℝ) : npdf x = Real.exp (-(x ^ 2 / 2)) * (1 / √(2 * Real.pi)) := by
  unfold npdf; ring

theorem npdf_pos (x : ℝ) : 0 < npdf x := by unfold npdf; positivity

private theorem c_le : 1 / √(2 * Real.pi) ≤ 1 / 2 := by
  have := (abs_le.1 c_close).1; linarith only [this]

theorem npdf_le_one (x : ℝ) : npdf x ≤ 1 := by
  rw [npdf_eq]
  have h1 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ x ^ 2 := by positivity
    linarith only [this])
  have := mul_le_mul h1 c_le (by positivity) (by norm_num)
  linarith only [this]

/-- From `14.5` on, the density is below `2^-150`. -/
private theorem tiny {v : ℝ} (h : 29 / 2 ≤ v) : npdf v < 1 / 2 ^ 150 := by
  have h1 := pow_le_pow_left₀ (by norm_num) h 2
  have h2 := Mathri.Real.ln2_mem.2
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h2
  have e : (1 : ℝ) / 2 ^ 150 = Real.exp (-(((150 : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have h3 : Real.exp (-(v ^ 2 / 2)) < 1 / 2 ^ 150 := by
    rw [e]
    refine Real.exp_lt_exp.2 ?_
    norm_num at h1 h2 ⊢
    linarith only [h1, h2]
  have h4 := mul_le_mul_of_nonneg_left c_le (Real.exp_pos (-(v ^ 2 / 2))).le
  have h5 := Real.exp_pos (-(v ^ 2 / 2))
  rw [npdf_eq]
  linarith only [h3, h4, h5]

/-- Near `0` the density lies in the cell of `C`. -/
private theorem near0 {v : ℝ} (hv : v ^ 2 < 1 / 2 ^ 26) : InCell (f64w wC) (npdf v) := by
  have g1 : F32.g25 2107147347 = 26772563 / 2 ^ 26 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (2107147347 + 1) = 26772564 / 2 ^ 26 := by unfold F32.g25; norm_num
  obtain ⟨c1, c2⟩ := abs_le.1 c_close
  have h0 : 0 ≤ v ^ 2 := by positivity
  have he := Real.add_one_le_exp (-(v ^ 2 / 2))
  have he1 : Real.exp (-(v ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
  have hc0 : (0 : ℝ) ≤ 1 / √(2 * Real.pi) := by positivity
  refine inCell_word (q := 7186705221432913 / 2 ^ 54) (by unfold wC; decide +kernel) 2107147347
    (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num) ?_ ?_
  · rw [g1, npdf_eq]
    have := mul_le_mul (by linarith only [he, hv] : 1 - 1 / 2 ^ 27 ≤ Real.exp (-(v ^ 2 / 2)))
      (by linarith only [c2] : 7186705221432913 / 2 ^ 54 - 1 / 2 ^ 55 ≤ 1 / √(2 * Real.pi))
      (by norm_num) (Real.exp_pos _).le
    refine lt_of_lt_of_le (by norm_num) this
  · rw [g2, npdf_eq]
    have := mul_le_mul_of_nonneg_right he1 hc0
    linarith only [this, c1]

/-- The errors of `E·C`, on reals. -/
private theorem mid_real {V c E K y : ℝ} (hV : (2 : ℝ) ^ (-1002 : ℤ) ≤ V) (hc : 1 / 4 ≤ c)
    (hE : |E - V| ≤ 5 / 2 ^ 54 * V) (hK : |K - c| ≤ 1 / 2 ^ 55)
    (hy : |y - E * K| ≤ 2 * u * |E * K| + 2 * η) : |y - V * c| ≤ 1 / 2 ^ 49 * (V * c) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at hy
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  have hVc : 0 ≤ V * c := mul_nonneg hV0 hc0
  have hη : 2 * η ≤ 1 / 2 ^ 60 * (V * c) := by
    have h1 := mul_le_mul hV hc (by norm_num) hV0
    have : 2 * η ≤ 1 / 2 ^ 60 * (2 ^ (-1002 : ℤ) * (1 / 4)) := by norm_num [η]
    exact this.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have hKc : |K - c| ≤ 1 / 2 ^ 53 * c := by linarith only [hK, hc]
  have hKa : |K| ≤ (1 + 1 / 2 ^ 53) * c := by
    have := abs_sub_abs_le_abs_sub K c
    rw [abs_of_nonneg hc0] at this; linarith only [this, hKc]
  have h1 : |(E - V) * K| ≤ 5 / 2 ^ 54 * V * ((1 + 1 / 2 ^ 53) * c) := by
    rw [abs_mul]; exact mul_le_mul hE hKa (abs_nonneg _) (by positivity)
  have h2 : |V * (K - c)| ≤ V * (1 / 2 ^ 53 * c) := by
    rw [abs_mul, abs_of_nonneg hV0]; exact mul_le_mul_of_nonneg_left hKc hV0
  have h3 : |E * K - V * c| ≤ 2 / 2 ^ 52 * (V * c) := by
    have h := abs_add_le ((E - V) * K) (V * (K - c))
    rw [show (E - V) * K + V * (K - c) = E * K - V * c by ring] at h
    linarith only [h, h1, h2, hVc]
  have h4 : |E * K| ≤ 2 * (V * c) := by
    have := abs_sub_abs_le_abs_sub (E * K) (V * c)
    rw [abs_of_nonneg hVc] at this; linarith only [this, h3, hVc]
  have h := abs_sub_le y (E * K) (V * c)
  linarith only [h, hy, h3, h4, hη, hVc]

/-- **The kernel's promise.** -/
theorem kerOK {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell npdf Mathri.TMD.npdffDom 49 near) : KerOK shape npdfK X npdf := by
  intro m x hx hge h0
  have hw := F32.bits32_lt x
  have hp : 0 < F32.val x := lt_of_le_of_ne (hge rfl) (Ne.symm h0)
  have hnz := word_ne0 hx h0
  by_cases hr : inRange (ExecFloat.Binary.toNatBits x) = true
  · refine .inl ?_
    unfold inRange wLo wHi at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have h1 := le_word hx hp (by norm_num) wa_lo hr.1
    have h2 := lt_word hx hp (by norm_num) wa_hi hr.2
    have hk : npdfK m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
        mul64M m (Mathri.Exp.expE T512 m (hsqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) (f64w wC) := by
      unfold npdfK wLo wHi
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ite_eq_right (by omega), ite_eq_left hr.2]
    rw [hk]
    obtain ⟨Ef, Ee, EV⟩ := expHalfSq_spec m hx (by rw [abs_of_pos hp]; linarith only [h2])
    set E := Mathri.Exp.expE T512 m (hsqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
    have hV1 : Real.exp (-(F32.val x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ F32.val x ^ 2 := by positivity
      linarith only [this])
    have hEa : |val E| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (val E) (Real.exp (-(F32.val x ^ 2 / 2)))
      rw [abs_of_pos (Real.exp_pos _)] at this
      linarith only [this, Ee, hV1]
    obtain ⟨cf, cv⟩ := c_spec
    obtain ⟨yf, ye, -⟩ := rm_mul (B := 1) m Ef cf hEa (by rw [cv]; norm_num [abs_le]) (by norm_num)
    have hF := npdf_pos (F32.val x)
    have h1' := npdf_le_one (F32.val x)
    have hc4 : 1 / 4 ≤ 1 / √(2 * Real.pi) := by
      have := (abs_le.1 c_close).2; linarith only [this]
    have he := mid_real EV hc4 Ee (by rw [cv]; exact c_close) ye
    rw [← npdf_eq] at he
    refine good_of_near hax h.exc h.cov hx ⟨h1, h2⟩ hF yf he ?_
    have he' := (abs_le.1 he).2
    rw [F32.maxR, F32.posMax_eq]
    have h3 : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    have he2 : val (mul64M m E (f64w wC)) - npdf (F32.val x) ≤ 1 / 2 ^ 49 * npdf (F32.val x) := he'
    linarith only [he2, h1', hF, h3]
  · have hr' : inRange (ExecFloat.Binary.toNatBits x) = false := by simpa using hr
    rw [erfcZ_none h.rng hw hr']
    unfold inRange wLo wHi at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    unfold npdfK wLo wHi
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    by_cases hlo : ExecFloat.Binary.toNatBits x < 0x39000000
    · refine .inl ?_
      have hv := lt_word hx hp (by norm_num) wa_lo hlo
      have hv2 : F32.val x ^ 2 < 1 / 2 ^ 26 := by
        have := mul_self_lt_mul_self hp.le hv
        rw [pow_two]; linarith only [this]
      have hv0 : 0 < F32.val x ^ 2 := by positivity
      rw [ite_eq_left hlo]
      exact near0 hv2
    · have hv := le_word hx hp (by norm_num) wa_hi (by omega)
      rw [ite_eq_right hlo, ite_eq_right (by omega)]
      refine .inl ?_
      have g1 : F32.g25 0 = 0 := by unfold F32.g25; norm_num
      have g2 : F32.g25 (0 + 1) = 1 / 2 ^ 150 := by unfold F32.g25; norm_num
      exact inCell_word (q := 1 / 2 ^ 200) (by unfold Erfc.wTiny64; decide +kernel) 0
        (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num)
        (by rw [g1]; exact npdf_pos _) (by rw [g2]; exact tiny hv)

/-- **At `±0`**: the kernel's constant is in the cell of `1/√(2π)`. -/
theorem zeroOK {X near : List (ℕ × ℕ)} (h : CROK X near) : ZeroOK shape npdfK X npdf := by
  have hg : ∀ (m : Mode) (x : Binary32), F32.Fin32 x →
      (shape.even = true → ExecFloat.Binary.toNatBits x < 2 ^ 31) → F32.val x = 0 →
      InCell (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (npdfK m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) (npdf 0) := by
    intro m x hx hs h0
    have hz : ExecFloat.Binary.toNatBits x = 0 := by
      have := F32.word_zero hx h0
      rwa [Nat.mod_eq_of_lt (hs rfl)] at this
    rw [erfcZ_none h.rng (F32.bits32_lt x) (by rw [hz]; rfl)]
    have hk : npdfK m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = f64w wC := by
      unfold npdfK; rw [hz, ite_eq_left (by decide)]
    rw [hk]; exact near0 (by norm_num)
  exact ⟨fun m x hx hs h0 => good_isRound m (o := false) (.inl (hg m x hx hs h0)),
    fun m x hx hs h0 => .inl (hg m x hx hs h0)⟩

theorem npdf_abs (x : ℝ) : npdf |x| = npdf x := by unfold npdf; rw [sq_abs]

/-! ## The programs -/

/-- **`mathri_npdff_cr` in every mode**, from the checks and the axiom's statement. -/
theorem cr_spec {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell npdf Mathri.TMD.npdffDom 49 near) {H : ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : Spec32RM m ((⟨name, crIR shape X H npdfIR⟩ : Fn1).runM m) := by
  rw [show (⟨name, crIR shape X H npdfIR⟩ : Fn1).runM m = crF shape npdfK X m from
    funext (crIR_runM shape hH npdfIR_evalM name m)]
  exact ⟨crF_isRound (fun _ => npdf_abs) (kerOK h hax) (zeroOK h) m,
    crF_special shape npdfK X m (fun _ => rfl)⟩

/-- **`mathri_npdff_in` in every mode**, from the checks and the axiom's statement. -/
theorem in_spec {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell npdf Mathri.TMD.npdffDom 49 near) {H : ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : Spec32In ((⟨name, inIR shape X H npdfIR⟩ : Fn1I).runM m) := by
  rw [show (⟨name, inIR shape X H npdfIR⟩ : Fn1I).runM m =
      fun x => ((inF shape npdfK X m x).1, (inF shape npdfK X m x).2.1) from
    funext (inIR_runM shape hH npdfIR_evalM name m)]
  obtain ⟨s1, s2, s3⟩ := inF_special shape npdfK X m (fun _ => rfl)
  exact ⟨inF_enclX (fun _ => npdf_abs) (kerOK h hax) (zeroOK h) m, s1,
    by simp only [s2]; rfl, by simp only [s3]; rfl⟩

/-- **Round to nearest**: `Spec32CR`. -/
theorem spec32CR_of_RM {f : Binary32 → Binary32} (h : Spec32RM .nearest f) : Spec32CR f := by
  refine ⟨fun x hx => rn_of_isRound (npdf_pos _).le ?_ (h.1 x hx), h.2⟩
  have := npdf_le_one (F32.val x)
  rw [F32.maxR, F32.posMax_eq]
  have h2 : (1 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
  linarith only [this, h2]

end Mathri.Special.Npdf
