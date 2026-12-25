/-
The core of the binary64 `atanpi_p27` with FMA: one division, one polynomial and no table, the same
operations for every `a = |x|`:

    a ≤ 1:  z = a/1,   C = 0
    a > 1:  z = -1/a,  C = 1/2
    fma(z, F(z²), C),  F(w) ≈ arctan(√w)/(π·√w) on [0, 1]

With `c` a square below `2^-100` is `0` for `F`, whose powers of it would underflow, at a hundred cycles on
x86. `F` is the polynomial of `atan_p27` with `1/π` in the coefficients (`Mathri.Atanpi.F64.P27.AtanPoly`),
within `2^-28.9`; `foldK_ok`: within `2^27` ulp on `2^-150 ≤ a < 2^128`.
-/
module

public import Mathri.Atanpi.F64.P0.ZFn
public import Mathri.Atanpi.F64.QuickShell
public import Mathri.Atanpi.F64.P27.AtanPoly
import Mathri.Atan.F64.P27.AtanPoly
import Mathri.Atan.F64.PnAtanKer
import Mathri.Atan.F64.P27.AtanData
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.Mul
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.CR.XKerR
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Sinh FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `2^-100`. -/
def wP100 : Nat := 0x39b0000000000000

/-- `z²`, or `0`. -/
def foldW (c : Bool) (z : Binary64) : Binary64 :=
  if c && decide (z * z < d64 wP100) then d64 wZero64 else z * z

/-- The core around the polynomial `F`. -/
def foldK (c : Bool) (F : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  let hi := decide (d64 wOne64 < a)
  let z := (if hi = true then d64 wMOneW else a) / (if hi = true then a else d64 wOne64)
  ExecFloat.Binary.fma z (F (foldW c z)) (if hi = true then d64 wHalf64 else d64 wZero64)

/-- `foldK`, on `[a, …]`. -/
def foldKIR {Γ : List Ty} (c : Bool) (pB : Exp [.f64] .f64) (pname : String) : Exp (.f64 :: Γ) .f64 :=
  -- [n, a], [d, n, a], [C, d, n, a]
  .let_ (.ite (.lt64 (.f64 wOne64) (v# 0)) (.f64 wMOneW) (v# 0))
  (.let_ (.ite (.lt64 (.f64 wOne64) (v# 1)) (v# 1) (.f64 wOne64))
  (.let_ (.ite (.lt64 (.f64 wOne64) (v# 2)) (.f64 wHalf64) (.f64 wZero64))
  -- [z, C, d, n, a], [S, z, C, …]
  (.let_ (.div64 (v# 2) (v# 1))
  (.let_ (match c with
    | false => .mul64 (v# 0) (v# 0)
    | true => .let_ (.mul64 (v# 0) (v# 0)) (.ite (.lt64 (v# 0) (.f64 wP100)) (.f64 wZero64) (v# 0)))
  (.fma64 (v# 1) (.call (ps := [.f64]) pname .hot pB (.tcons (v# 0) .tnil)) (v# 2))))))

theorem foldKIR_eval {Γ : List Ty} {pB : Exp [.f64] .f64} {F : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = F w)
    (pool : Nat → Binary32) (c : Bool) (n : String) (a : Binary64) (ρ : Env Γ) :
    (foldKIR c pB n).evalP pool (.cons a ρ) = foldK c F a := by
  unfold foldKIR foldK foldW
  cases c
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hp, Bool.true_and]

/-! ## The polynomial against `arctan` -/

private theorem rn_unit {v : ℝ} (h : |v| ≤ 1) : |Formats.BinaryInterchange.Model.roundAt fmt v| ≤ 1 := by
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
  have g2 : OnGrid (-1 : ℝ) := by simpa using onGrid_of_int (-1) 0 (by norm_num) (by norm_num)
  rw [abs_le] at h ⊢
  constructor
  · rw [← roundAt_of_onGrid g2]; exact Formats.BinaryInterchange.Model.roundAt_mono fmt h.1
  · rw [← roundAt_of_onGrid g1]; exact Formats.BinaryInterchange.Model.roundAt_mono fmt h.2

private theorem rn_zero : Formats.BinaryInterchange.Model.roundAt fmt (0 : ℝ) = 0 :=
  roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))

open Mathri.Atanpi.F64.P27 in
/-- `t·F(w)` against `arctan(t)/π`, for `w` next to `t²`. -/
private theorem poly_arc {w : Binary64} (fw : Fin64 w) (w0 : 0 ≤ val w) (w1 : val w ≤ 1) {t : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (hw : |val w - t * t| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 100) :
    Fin64 (AtanPoly.pe w) ∧ |val (AtanPoly.pe w)| ≤ 1 ∧
      |t * val (AtanPoly.pe w) - 1 / Real.pi * Real.arctan t| ≤ t * (54 / 100 / 2 ^ 28) := by
  obtain ⟨fg, eg⟩ := AtanPoly.pe_err fw w0 w1
  have hn := AtanPoly.near w0 w1
  have ok := Mathri.Atan.F64.P27.AtanPoly.ok
  obtain ⟨hap, hlip, -, hP, -⟩ := ok
  have htt0 : 0 ≤ t * t := mul_self_nonneg t
  have htt : t * t ≤ 1 := (mul_le_mul t1 t1 t0 zero_le_one).trans (by norm_num)
  have hr : |t + t * val w * hb Mathri.Atan.F64.P27.AtanData.csL (val w) - Real.arctan t| ≤
      (56161129548 / 2 ^ 63 + 1 / 2 ^ 52) * t := by
    have a := hap t t0 t1
    have l := (hlip _ _ w0 w1 htt0 htt).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
    rw [show t + t ^ 3 * hb Mathri.Atan.F64.P27.AtanData.csL (t ^ 2) =
      t * (1 + t * t * hb Mathri.Atan.F64.P27.AtanData.csL (t * t)) by rw [pow_two]; ring] at a
    generalize hb Mathri.Atan.F64.P27.AtanData.csL (t * t) = P1 at *
    generalize hb Mathri.Atan.F64.P27.AtanData.csL (val w) = P2 at *
    have m := pm (abs_of_nonneg t0).le l
    rw [show t + t * val w * P2 - Real.arctan t = t * (val w * P2 - t * t * P1) -
      (Real.arctan t - t * (1 + t * t * P1)) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [m, a, t0]
  have hPv := hP _ w0 w1
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨-, vK⟩ := ipH_word
  obtain ⟨-, -, bK, bKl, hK⟩ := ap64_K
  have hq := piQ_near
  have hq1 : |(piQ : ℝ)| ≤ 32 / 100 := by
    have := abs_le_of_sub hq
    rw [abs_of_pos (by linarith only [i0] : 0 < 1 / Real.pi)] at this; linarith only [this, i1]
  have eL : hb AtanPoly.csL (val w) = val (d64 wIPh) + val w * hb AtanPoly.csT (val w) := by
    rw [vK]; show ((5734161139222659 / 2 ^ 54 : ℚ) : ℝ) + _ = _; push_cast; rfl
  rw [eL] at eg
  have hK1 : |val (d64 wIPh) - 1 / Real.pi| ≤ 1 / 2 ^ 53 := by
    rw [show val (d64 wIPh) - 1 / Real.pi =
      (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) - val (d64 wIPl) by ring]
    have := abs_sub (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) (val (d64 wIPl))
    linarith only [this, hK, bKl]
  generalize hb Mathri.Atan.F64.P27.AtanData.csL (val w) = P at *
  generalize hb AtanPoly.csT (val w) = T at *
  generalize val (AtanPoly.pe w) = x at *
  generalize val (d64 wIPh) = K at *
  have hwa : |val w| ≤ 1 := by rwa [abs_of_nonneg w0]
  have k1 := pm hwa hn
  have k2 : |(piQ - 1 / Real.pi) * (val w * P)| ≤ 1 / 2 ^ 120 * (1 * 2) :=
    pm hq (pm hwa (hPv.trans (by norm_num)))
  have e1 : x - (1 / Real.pi) * (1 + val w * P) = (x - (K + val w * T)) + val w * (T - piQ * P) +
      (piQ - 1 / Real.pi) * (val w * P) + (K - 1 / Real.pi) := by ring
  have k3 : |x - (1 / Real.pi) * (1 + val w * P)| ≤ 1 / 2 ^ 50 := by
    rw [e1]
    have := abs_add4 (x - (K + val w * T)) (val w * (T - piQ * P)) ((piQ - 1 / Real.pi) * (val w * P))
      (K - 1 / Real.pi)
    linarith only [this, eg, k1, k2, hK1]
  refine ⟨fg, ?_, ?_⟩
  · have k4 : |val w * T| ≤ 1 * (32 / 100 * (16834599 / 2 ^ 24) + 1 / 100) :=
      pm hwa (by
        have h1 := abs_le_of_sub hn
        have h2 := pm hq1 hPv
        linarith only [h1, h2, hn])
    have k5 := abs_le_of_sub eg
    have k6 := abs_add_le K (val w * T)
    linarith only [k4, k5, k6, bK, eg]
  · have m1 : |t * (x - 1 / Real.pi * (1 + val w * P))| ≤ t * (1 / 2 ^ 50) :=
      pm (abs_of_nonneg t0).le k3
    have m2 : |1 / Real.pi * (t + t * val w * P - Real.arctan t)| ≤ 319 / 1000 * _ :=
      pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1) hr
    rw [show t * x - 1 / Real.pi * Real.arctan t = t * (x - 1 / Real.pi * (1 + val w * P)) +
      1 / Real.pi * (t + t * val w * P - Real.arctan t) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [m1, m2, t0]

/-- The same for a `z` of either sign. -/
private theorem poly_arc' {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1) (c : Bool) :
    Fin64 (F64.P27.AtanPoly.pe (foldW c z)) ∧ |val (F64.P27.AtanPoly.pe (foldW c z))| ≤ 1 ∧
      |val z * val (F64.P27.AtanPoly.pe (foldW c z)) - 1 / Real.pi * Real.arctan (val z)| ≤
        |val z| * (54 / 100 / 2 ^ 28) := by
  obtain ⟨fS, eS, -⟩ := rn_mul fz fz hz hz (by norm_num)
  have vS := mul_val fS
  have hzz : |val z * val z| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul hz hz (abs_nonneg _) zero_le_one).trans (by norm_num)
  have w0 : 0 ≤ val (z * z) := by
    rw [vS, ← rn_zero]; exact Formats.BinaryInterchange.Model.roundAt_mono fmt (mul_self_nonneg _)
  have w1 : val (z * z) ≤ 1 := by rw [vS]; exact (abs_le.1 (rn_unit hzz)).2
  replace eS := weaken_η eS
  have hW : Fin64 (foldW c z) ∧ 0 ≤ val (foldW c z) ∧ val (foldW c z) ≤ 1 ∧
      |val (foldW c z) - (|val z|) * (|val z|)| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 100 := by
    rw [abs_mul_abs_self]
    unfold foldW
    split_ifs with h
    · obtain ⟨fz0, vz0⟩ := sp64_zero64
      have k : Fin64 (d64 wP100) ∧ val (d64 wP100) = 1 / 2 ^ 100 :=
        of_decodes (w := wP100) (q := 1 / 2 ^ 100) (by decide +kernel) |>.imp id
          (fun h => by rw [h]; push_cast; ring)
      have h1 := (lt_iff fS k.1).1 (decide_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2)
      rw [k.2] at h1
      refine ⟨fz0, vz0.ge, by rw [vz0]; exact zero_le_one, ?_⟩
      have e := (abs_le.1 eS).1
      rw [vz0, zero_sub, abs_neg, abs_of_nonneg (mul_self_nonneg _)] at *
      linarith only [e, h1, hzz]
    · exact ⟨fS, w0, w1, eS.trans (by linarith only [hzz])⟩
  obtain ⟨f, b, h⟩ := poly_arc hW.1 hW.2.1 hW.2.2.1 (abs_nonneg (val z)) hz hW.2.2.2
  refine ⟨f, b, ?_⟩
  rcases abs_cases (val z) with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e] at h ⊢; exact h
  · rw [e, Real.arctan_neg] at h
    rw [e]
    rw [← abs_neg]
    refine le_trans (le_of_eq (congrArg _ ?_)) h
    ring

/-! ## The core -/

private theorem vals : (Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2) ∧
    (Fin64 (d64 wMOneW) ∧ val (d64 wMOneW) = -1) :=
  ⟨of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring),
   of_decodes (w := wMOneW) (q := -1) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring)⟩

/-- The last rounding. -/
private theorem last {v f : ℝ} (hf0 : 1 / 2 ^ 160 ≤ f) (h : |v - f| ≤ f * (128 / 100 / 2 ^ 27)) :
    |Formats.BinaryInterchange.Model.roundAt fmt v - f| ≤ 2 ^ (27 : ℤ) * ulp f := by
  rw [show (2 : ℝ) ^ (27 : ℤ) = 2 ^ 27 by norm_num]
  have hf : 0 ≤ f := le_trans (by positivity) hf0
  have hu := ulp_ge f
  rw [abs_of_nonneg hf, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hr := rn_err v
  have t := abs_sub_le (Formats.BinaryInterchange.Model.roundAt fmt v) v f
  have hv := abs_le_of_sub h
  rw [abs_of_nonneg hf] at hv
  linarith only [t, hr, h, hu, hv, hf0]

/-- **The core of `atanpi_p27`** is within `2^27` ulp on `2^-150 ≤ a < 2^128`. -/
theorem foldK_ok (c : Bool) : QuickCoreOK atanpiR 0x3690000000000000#64 0x1160000000000000#64
    (foldK c F64.P27.AtanPoly.pe) 27 := by
  intro a w fa ta h0 h1 va
  have h0' : 0x3690000000000000 ≤ w := h0
  have ha0 : 1 / 2 ^ 150 ≤ val a := by
    rw [va, ← (by unfold wordAbs; norm_num : wordAbs 0x3690000000000000 = 1 / 2 ^ 150)]
    exact sp64_le (by norm_num) h0'
  have hap : 0 < val a := lt_of_lt_of_le (by positivity) ha0
  obtain ⟨⟨fh, vh⟩, ⟨fm, vm⟩⟩ := vals
  obtain ⟨fz0, vz0⟩ := sp64_zero64
  obtain ⟨fo, vo⟩ := wOne64_spec
  obtain ⟨-, i0, i1⟩ := ip_close
  have hR : atanpiR (val a) = 1 / Real.pi * Real.arctan (val a) := by unfold atanpiR; ring
  have hc : decide (d64 wOne64 < a) = true ↔ 1 < val a := by
    rw [decide_eq_true_iff, lt_iff fo fa, vo]
  unfold foldK
  by_cases h : 1 < val a
  · rw [hc.2 h]
    simp only [↓reduceIte]
    have hH : |-1 / val a| ≤ 1 := by
      rw [abs_div, abs_neg, abs_one, abs_of_pos hap, div_le_one hap]; exact h.le
    obtain ⟨gz, ez, -⟩ := rn_div fm fa (A := 1) (by rw [vm]; norm_num) (by linarith only [h])
      (by norm_num)
    have vz := div_val fa gz
    rw [vm] at ez vz
    replace ez := weaken_η ez
    have hz1 : |val (d64 wMOneW / a)| ≤ 1 := by rw [vz]; exact rn_unit hH
    generalize d64 wMOneW / a = z at *
    obtain ⟨fF, bF, hF⟩ := poly_arc' gz hz1 c
    obtain ⟨fy, -, -⟩ := rn_fma gz fF fh hz1 bF (C := 1) (by rw [vh]; norm_num) (by norm_num)
    refine ⟨fy, ?_⟩
    rw [fma_val fy, vh, hR]
    have e : Real.arctan (-1 / val a) = -(Real.pi / 2 - Real.arctan (val a)) := by
      rw [show -1 / val a = -(val a)⁻¹ by rw [neg_div, one_div], Real.arctan_neg,
        Real.arctan_inv_of_pos hap]
    have hpi : 1 / Real.pi * (Real.pi / 2) = 1 / 2 := by have := Real.pi_pos; field_simp
    have hat : |Real.arctan (val z) - Real.arctan (-1 / val a)| ≤ |val z - -1 / val a| := by
      have hn : ∀ x y : ℝ, x ≤ 0 → y ≤ 0 → |Real.arctan x - Real.arctan y| ≤ |x - y| := fun x y hx hy => by
        have h2 := mul_nonneg_of_nonpos_of_nonpos hx hy
        exact (Mathri.Real.abs_arctan_sub_le (by linarith only [h2])).trans
          (div_le_self (abs_nonneg _) (by linarith only [h2]))
      refine hn _ _ ?_ ?_
      · rw [vz]; rw [← rn_zero]; exact Formats.BinaryInterchange.Model.roundAt_mono fmt
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hap.le)
      · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hap.le
    have x1 := pm (show |1 / Real.pi| ≤ 319 / 1000 by
      rw [abs_of_pos (by linarith only [i0])]; exact i1) hat
    have hA : 1 / 4 ≤ 1 / Real.pi * Real.arctan (val a) := by
      have h1 : Real.pi / 4 ≤ Real.arctan (val a) := by
        rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone h.le
      have := mul_le_mul_of_nonneg_left h1 (by linarith only [i0] : 0 ≤ 1 / Real.pi)
      linarith only [this, hpi]
    refine last (by linarith only [hA]) ?_
    rw [show val z * val (F64.P27.AtanPoly.pe (foldW c z)) + 1 / 2 - 1 / Real.pi * Real.arctan (val a) =
      (val z * val (F64.P27.AtanPoly.pe (foldW c z)) - 1 / Real.pi * Real.arctan (val z)) +
      1 / Real.pi * (Real.arctan (val z) - Real.arctan (-1 / val a)) by rw [e, ← hpi]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hF, x1, ez, hH, hz1, hA]
  · rw [Bool.eq_false_iff.2 (mt hc.1 h)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h' := not_lt.1 h
    have hz1 : |val a| ≤ 1 := by rw [abs_of_pos hap]; exact h'
    obtain ⟨gz, vz⟩ := div_ok fa fo (by rw [vo]; norm_num) (by
      rw [vo, div_one]; exact hz1.trans (by norm_num))
    rw [vo, div_one, roundAt_of_onGrid (onGrid_val fa)] at vz
    generalize a / d64 wOne64 = z at *
    rw [← vz] at hz1
    obtain ⟨fF, bF, hF⟩ := poly_arc' gz hz1 c
    obtain ⟨fy, -, -⟩ := rn_fma gz fF fz0 hz1 bF (C := 1) (by rw [vz0]; norm_num) (by norm_num)
    refine ⟨fy, ?_⟩
    rw [fma_val fy, vz0, add_zero, hR]
    rw [vz, abs_of_pos hap] at hF
    rw [vz]
    have hA := pn_arctan_ge hap.le
    have hA2 : val a ^ 3 ≤ val a := by
      have := pow_le_one₀ (n := 2) hap.le h'
      rw [show val a ^ 3 = val a * val a ^ 2 by ring]
      exact mul_le_of_le_one_right hap.le this
    have hA' : val a * (212 / 1000) ≤ 1 / Real.pi * Real.arctan (val a) := by
      have := mul_le_mul i0 (show val a * (2 / 3) ≤ Real.arctan (val a) by linarith only [hA, hA2]) (by positivity) (by linarith only [i0])
      linarith only [this]
    refine last (by linarith only [hA', ha0]) ?_
    linarith only [hF, hA', hap]

/-- On a part of the range. -/
theorem foldK_ok_sub (c : Bool) {lo len : BitVec 64} (h0 : 0x3690000000000000 ≤ lo.toNat)
    (h1 : lo.toNat + len.toNat ≤ 0x47f0000000000000) :
    QuickCoreOK atanpiR lo len (foldK c F64.P27.AtanPoly.pe) 27 := fun a w fa ta hw0 hw1 va =>
  foldK_ok c a w fa ta (le_trans h0 hw0) (lt_of_lt_of_le hw1 h1) va

end Mathri.Atanpi
