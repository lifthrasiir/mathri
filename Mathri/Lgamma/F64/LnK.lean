/-
The natural logarithm in double-double for the binary64 `lgamma`, with FMA (`nf = false`) or
without (`nf = true`):

* `mulLn2 nf h l`: `(h + l)·log 2` as `H = RN(h·LN2H)`, `L = TwoProduct error + (h·LN2L + l·LN2H)`
  (`mulLn2_spec`);
* `lnK nf L q`: `log q` for a finite `q > 0`, the kernel of `log2` (`Mathri.Log2.l64KerN`, after
  `l64Pre`, which scales a subnormal `q`) times `log 2` (`lnK_spec`: within `2^-61·|log q|`).
-/
module

public import Mathri.Pow.F64.Ops
public import Mathri.Log2.F64.Spec
public import Mathri.Log2.F64.NoFma.Kernel
public import Mathri.Pow.F64.P0.LnFn
import Mathri.Pow.F64.P0.LnOps
import Mathri.Tgamma.F64.DD
import Mathri.F64.EFT
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow (pdTP)
open Mathri.Pow.F64.Ln (wLN2H wLN2L qLN2H qLN2L cLN2H cLN2L ln2_hl)
open Mathri.Log2 (L64Words L64Inst l64KerN l64Pre)

set_option exponentiation.threshold 2000

/-- `(h + l)·log 2` in double-double. -/
def mulLn2 (nf : Bool) (h l : Binary64) : Binary64 × Binary64 :=
  let H := h * d64 wLN2H
  (H, pdTP nf h (d64 wLN2H) H + (h * d64 wLN2L + l * d64 wLN2H))

/-- `log q`, `q > 0` finite, in double-double. -/
def lnK (nf : Bool) (L : L64Words) (q : Binary64) : Binary64 × Binary64 :=
  let r := l64KerN nf L (l64Pre q).1 (l64Pre q).2.1
  mulLn2 nf r.1 r.2

/-- **`(h + l)·log 2`**, for `2^-400 ≤ |h| ≤ 2000`, `|l| ≤ 1`. -/
theorem mulLn2_spec (nf : Bool) {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l)
    (hh0 : 1 / 2 ^ 400 ≤ |val h|) (hh : |val h| ≤ 2000) (hl : |val l| ≤ 1) :
    Fin64 (mulLn2 nf h l).1 ∧ Fin64 (mulLn2 nf h l).2 ∧
      |val (mulLn2 nf h l).1 + val (mulLn2 nf h l).2 - (val h + val l) * Real.log 2| ≤
        |val h| / 2 ^ 103 + |val l| / 2 ^ 50 + 1 / 2 ^ 190 ∧
      |val (mulLn2 nf h l).2| ≤ |val h| / 2 ^ 52 + |val l| + 1 / 2 ^ 190 ∧
      |val (mulLn2 nf h l).1| ≤ |val h| * (6932 / 10000) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
  obtain ⟨fH, vH⟩ := cLN2H
  obtain ⟨fL, vL⟩ := cLN2L
  have qH : (0 : ℝ) < qLN2H ∧ (qLN2H : ℝ) ≤ 6932 / 10000 := by unfold qLN2H; norm_num
  have qL : (0 : ℝ) < qLN2L ∧ (qLN2L : ℝ) ≤ 1 / 2 ^ 55 := by unfold qLN2L; norm_num
  have hln := ln2_hl
  have hS := abs_nonneg (val h)
  have hΛ := abs_nonneg (val l)
  have hp1 : |val h * val (d64 wLN2H)| = |val h| * qLN2H := by
    rw [abs_mul, vH, abs_of_pos qH.1]
  obtain ⟨fAh, fa1, va1⟩ := Mathri.Tgamma.tg_tp nf fh fH hh0 (hh.trans (by norm_num))
    (by rw [vH, abs_of_pos qH.1]; unfold qLN2H; norm_num)
    (by rw [vH, abs_of_pos qH.1]; linarith only [qH.2])
  have vAh := mul_val fAh
  have eAh := weaken_η (roundAt_err (val h * val (d64 wLN2H)))
  rw [← vAh] at eAh
  have ha1 : |val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H))| ≤
      |val h| * (6932 / 10000) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [va1, abs_sub_comm]
    have : |val h| * qLN2H ≤ |val h| * (6932 / 10000) := mul_le_mul_of_nonneg_left qH.2 hS
    rw [hp1] at eAh; linarith only [eAh, this]
  have hb1p : |val h * val (d64 wLN2L)| ≤ |val h| / 2 ^ 55 := by
    rw [abs_mul, vL, abs_of_pos qL.1]
    have := mul_le_mul_of_nonneg_left qL.2 hS; linarith only [this]
  have hb2p : |val l * val (d64 wLN2H)| ≤ |val l| * (6932 / 10000) := by
    rw [abs_mul, vH, abs_of_pos qH.1]; exact mul_le_mul_of_nonneg_left qH.2 hΛ
  obtain ⟨fb1, eb1, -⟩ := rn_mul fh fL (A := 2000) (B := 1) hh
    (by rw [vL, abs_of_pos qL.1]; linarith only [qL.2]) (by norm_num)
  obtain ⟨fb2, eb2, -⟩ := rn_mul fl fH (A := 1) (B := 1) hl
    (by rw [vH, abs_of_pos qH.1]; linarith only [qH.2]) (by norm_num)
  have eb1' := weaken_η eb1
  have eb2' := weaken_η eb2
  have bb1 : |val (h * d64 wLN2L)| ≤ |val h| / 2 ^ 55 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eb1'; linarith only [this, hb1p]
  have bb2 : |val (l * d64 wLN2H)| ≤ |val l| * (6932 / 10000) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eb2'; linarith only [this, hb2p]
  obtain ⟨fb3, eb3, -⟩ := rn_add fb1 fb2 (A := 1) (B := 1) (by linarith only [bb1, hh])
    (by linarith only [bb2, hl]) (by norm_num)
  have eb3' := weaken_η eb3
  have sb3 := abs_add_le (val (h * d64 wLN2L)) (val (l * d64 wLN2H))
  have bb3 : |val (h * d64 wLN2L + l * d64 wLN2H)| ≤
      (|val h| / 2 ^ 55 + |val l| * (6932 / 10000)) * (1 + 1 / 2 ^ 53) ^ 2 + 4 / 2 ^ 200 := by
    have := abs_le_of_sub eb3'; linarith only [this, sb3, bb1, bb2, hS, hΛ]
  obtain ⟨fAl, eAl, -⟩ := rn_add fa1 fb3 (A := 1) (B := 1) (by linarith only [ha1, hh])
    (by linarith only [bb3, hh, hl]) (by norm_num)
  have eAl' := weaken_η eAl
  have sAl := abs_add_le (val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H)))
    (val (h * d64 wLN2L + l * d64 wLN2H))
  refine ⟨fAh, fAl, ?_, ?_, ?_⟩
  · show |val (h * d64 wLN2H) + val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H) +
      (h * d64 wLN2L + l * d64 wLN2H)) - (val h + val l) * Real.log 2| ≤ _
    have e : val (h * d64 wLN2H) + val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H) +
        (h * d64 wLN2L + l * d64 wLN2H)) - (val h + val l) * Real.log 2 =
        (val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H) + (h * d64 wLN2L + l * d64 wLN2H)) -
          (val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H)) + val (h * d64 wLN2L + l * d64 wLN2H))) +
        (val (h * d64 wLN2L + l * d64 wLN2H) - (val (h * d64 wLN2L) + val (l * d64 wLN2H))) +
        (val (h * d64 wLN2L) - val h * val (d64 wLN2L)) +
        (val (l * d64 wLN2H) - val l * val (d64 wLN2H)) +
        (val h * ((qLN2H + qLN2L) - Real.log 2) + val l * (qLN2H - Real.log 2)) := by
      rw [va1, vH, vL]; ring
    rw [e]
    have t5 : |val h * ((qLN2H + qLN2L) - Real.log 2) + val l * (qLN2H - Real.log 2)| ≤
        |val h| / 2 ^ 110 + |val l| / 2 ^ 54 := by
      have k1 : |val h * ((qLN2H + qLN2L) - Real.log 2)| ≤ |val h| / 2 ^ 110 := by
        rw [abs_mul]; have := mul_le_mul_of_nonneg_left hln hS; linarith only [this]
      have k2 : |(qLN2H : ℝ) - Real.log 2| ≤ 1 / 2 ^ 54 := by
        have := abs_le.1 hln
        rw [abs_le]; constructor <;> linarith only [this.1, this.2, qL.1, qL.2]
      have k3 : |val l * (qLN2H - Real.log 2)| ≤ |val l| / 2 ^ 54 := by
        rw [abs_mul]; have := mul_le_mul_of_nonneg_left k2 hΛ; linarith only [this]
      exact (abs_add_le _ _).trans (by linarith only [k1, k3])
    have g := abs_add_le (val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H) +
          (h * d64 wLN2L + l * d64 wLN2H)) -
          (val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H)) + val (h * d64 wLN2L + l * d64 wLN2H)) +
        (val (h * d64 wLN2L + l * d64 wLN2H) - (val (h * d64 wLN2L) + val (l * d64 wLN2H))) +
        (val (h * d64 wLN2L) - val h * val (d64 wLN2L)) +
        (val (l * d64 wLN2H) - val l * val (d64 wLN2H)))
      (val h * ((qLN2H + qLN2L) - Real.log 2) + val l * (qLN2H - Real.log 2))
    refine g.trans ?_
    have g4 := abs_add4 (val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H) +
          (h * d64 wLN2L + l * d64 wLN2H)) -
          (val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H)) + val (h * d64 wLN2L + l * d64 wLN2H)))
      (val (h * d64 wLN2L + l * d64 wLN2H) - (val (h * d64 wLN2L) + val (l * d64 wLN2H)))
      (val (h * d64 wLN2L) - val h * val (d64 wLN2L))
      (val (l * d64 wLN2H) - val l * val (d64 wLN2H))
    have t1 : |val (h * d64 wLN2L + l * d64 wLN2H)| ≤ |val h| / 2 ^ 54 + |val l| + 1 / 2 ^ 197 := by
      linarith only [bb3, hS, hΛ]
    have t2 : |val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H))| ≤ |val h| / 2 ^ 53 + 1 / 2 ^ 200 := by
      linarith only [ha1, hS]
    linarith only [g4, t5, eAl', eb3', eb1', eb2', hb1p, hb2p, sAl, sb3, t1, t2, bb1, bb2, hS, hΛ]
  · have := abs_le_of_sub eAl'
    show |val (pdTP nf h (d64 wLN2H) (h * d64 wLN2H) + (h * d64 wLN2L + l * d64 wLN2H))| ≤ _
    linarith only [this, sAl, ha1, bb3, hS, hΛ]
  · show |val (h * d64 wLN2H)| ≤ _
    have := abs_le_of_sub eAh
    rw [hp1] at this
    have k : |val h| * qLN2H ≤ |val h| * (6932 / 10000) := mul_le_mul_of_nonneg_left qH.2 hS
    have k2 : |val h| * qLN2H * (1 / 9007199254740992) ≤ |val h| * (6932 / 10000) / 2 ^ 53 := by
      have := mul_le_mul_of_nonneg_right k (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
      linarith only [this]
    linarith only [this, k, k2]

/-- A value within `2^-54·|F|` of `F` rounds faithfully. -/
theorem rn_faith {v F : ℝ} (h : |v - F| ≤ |F| / 2 ^ 54) : |Model.roundAt fmt v - F| ≤ ulp F := by
  refine faithful (h.trans ?_)
  have := ulp_ge F
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this]

/-- The last addition of a double-double within `2^-54·|F|` of `F` is faithful. -/
theorem fin_rn {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {F : ℝ}
    (hb : |val a| + |val b| ≤ 2 ^ 64) (h : |val a + val b - F| ≤ |F| / 2 ^ 54) :
    Fin64 (a + b) ∧ |val (a + b) - F| ≤ ulp F := by
  have hf : Fin64 (a + b) := add_fin fa fb (((abs_add_le _ _).trans hb).trans two64_le)
  exact ⟨hf, by rw [add_val hf]; exact rn_faith h⟩

/-- A positive finite binary64 lies in `[2^-1074, 2^1024]`. -/
theorem pos_range {q : Binary64} (fq : Fin64 q) (hq : 0 < val q) :
    (2 : ℝ) ^ (-1074 : ℤ) ≤ val q ∧ val q ≤ 2 ^ 1024 := by
  constructor
  · obtain ⟨m, e, hv, -, he⟩ := onGrid_val fq
    rw [hv] at hq ⊢
    have h2 : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
    have hm : (0 : ℝ) < m := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h2.le; linarith only [this, hq]
    have hm1 : (1 : ℝ) ≤ m := by
      have : (0 : ℤ) < m := by exact_mod_cast hm
      exact_mod_cast this
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
    nlinarith only [this, hm1, h2]
  · have h := abs_val_le_max fq
    rw [posMax_eq] at h
    have := le_abs_self (val q)
    have e : (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) ≤ 2 ^ 1024 := by norm_num
    linarith only [h, this, e]

/-- **`log q`** for a finite `q > 0`, `q ≠ 1`: within `2^-61·|log q|`. -/
theorem lnK_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {q : Binary64} (fq : Fin64 q)
    (hq0 : 0 < val q) (hq1 : val q ≠ 1) :
    Fin64 (lnK nf L q).1 ∧ Fin64 (lnK nf L q).2 ∧
      |val (lnK nf L q).1 + val (lnK nf L q).2 - Real.log (val q)| ≤
        |Real.log (val q)| / 2 ^ 61 ∧
      |val (lnK nf L q).2| ≤ |Real.log (val q)| / 2 ^ 10 ∧
      |val (lnK nf L q).1| ≤ 2 * |Real.log (val q)| ∧
      |Real.log (val q)| / 2 ≤ |val (lnK nf L q).1| := by
  obtain ⟨fr1, fr2, er, er2, hz⟩ := Mathri.Log2.l64KerN_main nf hL fq hq0
  set r := l64KerN nf L (l64Pre q).1 (l64Pre q).2.1 with hr
  set Λ := Real.logb 2 (val q) with hΛ
  obtain ⟨hlo, hhi⟩ := pos_range fq hq0
  have hl2 : (6931471803 / 10 ^ 10 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith only [this]
  have hl2' : Real.log 2 < (6931471808 / 10 ^ 10 : ℝ) := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith only [this]
  have hLq : Real.log (val q) = Λ * Real.log 2 := by
    rw [hΛ, Real.logb, div_mul_cancel₀ _ (by linarith only [hl2] : Real.log 2 ≠ 0)]
  set ℓ := Real.log 2 with hℓ
  have hΛ0 : Λ ≠ 0 := by
    intro h0
    have : Real.log (val q) = 0 := by rw [hLq, h0, zero_mul]
    exact Real.log_ne_zero_of_pos_of_ne_one hq0 hq1 this
  have hA0 : 1 / 2 ^ 54 ≤ |Λ| := by
    rcases hz with h | h
    · exact absurd h hΛ0
    · exact h
  have hA1 : |Λ| ≤ 1075 := by
    rw [abs_le]; constructor
    · rw [hΛ, Real.le_logb_iff_rpow_le (by norm_num) hq0]
      have : (2 : ℝ) ^ (-1075 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by
        rw [show (-1075 : ℝ) = ((-1075 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this.trans hlo
    · rw [hΛ, Real.logb_le_iff_le_rpow (by norm_num) hq0]
      have : (2 : ℝ) ^ (1024 : ℕ) ≤ 2 ^ (1075 : ℝ) := by
        rw [show (1075 : ℝ) = ((1075 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact hhi.trans this
  set A := |Λ| with hAd
  have er' := abs_le.1 er
  have er2' := abs_le.1 er2
  have hs := abs_sub_abs_le_abs_sub (val r.1 + val r.2) Λ
  have hs' := abs_sub_abs_le_abs_sub Λ (val r.1 + val r.2)
  rw [abs_sub_comm] at hs'
  have h12 := abs_add_le (val r.1) (val r.2)
  have h12' : |val r.1| ≤ |val r.1 + val r.2| + |val r.2| := by
    have := abs_sub (val r.1 + val r.2) (val r.2); rwa [add_sub_cancel_right] at this
  have hr1u : |val r.1| ≤ A * (1 + 1 / 2 ^ 11) := by
    linarith only [h12', hs, er, er2, hA0]
  have hr1l : A * (1 - 1 / 2 ^ 11) ≤ |val r.1| := by
    linarith only [h12, hs', er, er2, hA0]
  obtain ⟨fH, fLo, eM, bLo, bH⟩ := mulLn2_spec nf fr1 fr2
    (by linarith only [hr1l, hA0]) (by linarith only [hr1u, hA1])
    (by linarith only [er2, hA1])
  unfold lnK
  rw [← hr]
  have hLa : |Real.log (val q)| = A * ℓ := by
    rw [hLq, abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < ℓ)]
  rw [hLa]
  have hAℓ1 : A * (6931471803 / 10 ^ 10) ≤ A * ℓ :=
    mul_le_mul_of_nonneg_left hl2.le (abs_nonneg _)
  have hAℓ2 : A * ℓ ≤ A * (6931471808 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left hl2'.le (abs_nonneg _)
  have hE : |(val r.1 + val r.2 - Λ) * ℓ| ≤ 37 / 2 ^ 69 * A * (6931471808 / 10 ^ 10) := by
    rw [abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < ℓ)]
    have := mul_le_mul er hl2'.le (by linarith only [hl2]) (by positivity)
    linarith only [this]
  refine ⟨fH, fLo, ?_, ?_, ?_, ?_⟩
  · have e : val (mulLn2 nf r.1 r.2).1 + val (mulLn2 nf r.1 r.2).2 - Real.log (val q) =
        (val (mulLn2 nf r.1 r.2).1 + val (mulLn2 nf r.1 r.2).2 - (val r.1 + val r.2) * ℓ) +
          (val r.1 + val r.2 - Λ) * ℓ := by rw [hLq]; ring
    rw [e]
    have := abs_add_le (val (mulLn2 nf r.1 r.2).1 + val (mulLn2 nf r.1 r.2).2 -
      (val r.1 + val r.2) * ℓ) ((val r.1 + val r.2 - Λ) * ℓ)
    linarith only [this, eM, hE, hAℓ1, hr1u, er2, hA0]
  · linarith only [bLo, hr1u, er2, hA0, hAℓ1]
  · linarith only [bH, hr1u, hA0, hAℓ1]
  · have e1 := abs_le_of_sub eM
    have e2 : |(val r.1 + val r.2) * ℓ| ≥ A * ℓ - 37 / 2 ^ 69 * A * (6931471808 / 10 ^ 10) := by
      have k : (val r.1 + val r.2) * ℓ = Λ * ℓ + (val r.1 + val r.2 - Λ) * ℓ := by ring
      have k2 := abs_sub_abs_le_abs_sub (Λ * ℓ) (-((val r.1 + val r.2 - Λ) * ℓ))
      rw [abs_neg, sub_neg_eq_add, ← k] at k2
      have k3 : |Λ * ℓ| = A * ℓ := by
        rw [abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < ℓ)]
      linarith only [k2, k3, hE]
    have e3 := abs_sub_abs_le_abs_sub ((val r.1 + val r.2) * ℓ)
      (val (mulLn2 nf r.1 r.2).1 + val (mulLn2 nf r.1 r.2).2)
    rw [abs_sub_comm] at e3
    have e4 := abs_add_le (val (mulLn2 nf r.1 r.2).1) (val (mulLn2 nf r.1 r.2).2)
    linarith only [e3, e4, eM, e2, bLo, hr1u, er2, hA0, hAℓ1]

end Mathri.Lgamma
