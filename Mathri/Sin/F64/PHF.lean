/-
The floating-point half of the binary64 Payne–Hanek reduction: from the chunks `c2`, `c1`, `c0`
(`d1PH_int`, each below `2^53`, so converted exactly) to `rh + rl ≈ V·π/128`,
`V = c2/2^53 - 1/2 + c1/2^105 + c0/2^157`:

    v2 = fma(c2, 2^-53, -1/2); v1 = c1·2^-105; v0 = c0·2^-157       -- exact
    sv = v2 + v1; ev = (v2 - sv) + v1                                -- Fast2Sum: sv + ev = v2 + v1
    lo = ev + v0
    rh = sv·P1; rl = fma(sv, P1, -rh) + fma(sv, P2, lo·P1)           -- P1 + P2 ≈ π/128
-/
module

public import Mathri.Sin.F64.CW
public import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem abs_add6 (a b c d e f : ℝ) : |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_add_le (a + b + c + d + e) f
  have h2 := abs_add_le (a + b + c + d) e
  have h3 := abs_add4 a b c d
  linarith

set_option maxRecDepth 10000 in
/-- The error of the floating-point steps, on real numbers: `S = v2 + v1`, `(884279719003555 / 2 ^ 55 : ℝ) = P1`, `PL = P2`,
`P = π/128`; each hypothesis is one rounding. -/
private theorem d1PHF_real {S v0 sv lo rh p2 f rl PL P : ℝ}
    (hS : |S| ≤ 1 / 2) (hv0 : |v0| ≤ 1 / 2 ^ 105)
    (hsv : |sv - S| ≤ 1 / 9007199254740992 * |S| + 1 / 2 ^ 200)
    (hlo : |lo - (S - sv + v0)| ≤ 1 / 9007199254740992 * |S - sv + v0| + 1 / 2 ^ 200)
    (hrh : |rh - sv * (884279719003555 / 2 ^ 55 : ℝ)| ≤ 1 / 9007199254740992 * |sv * (884279719003555 / 2 ^ 55 : ℝ)| + 1 / 2 ^ 200)
    (hp2 : |p2 - lo * (884279719003555 / 2 ^ 55 : ℝ)| ≤ 1 / 9007199254740992 * |lo * (884279719003555 / 2 ^ 55 : ℝ)| + 1 / 2 ^ 200)
    (hf : |f - (sv * PL + p2)| ≤ 1 / 9007199254740992 * |sv * PL + p2| + 1 / 2 ^ 200)
    (hrl : |rl - (sv * (884279719003555 / 2 ^ 55 : ℝ) - rh + f)| ≤ 1 / 9007199254740992 * |sv * (884279719003555 / 2 ^ 55 : ℝ) - rh + f| + 1 / 2 ^ 200)
    (hPL : |PL| ≤ 1 / 2 ^ 59) (hP : |(884279719003555 / 2 ^ 55 : ℝ) + PL - P| ≤ 1 / 2 ^ 113) :
    |rh + rl - (S + v0) * P| ≤ 1 / 2 ^ 108 * |S| + 1 / 2 ^ 150 ∧ |rh| ≤ 1 / 80 ∧
      |rl| ≤ 1 / 2 ^ 51 * |rh| + 1 / 2 ^ 76 := by
  have hc0 : (0 : ℝ) < (884279719003555 / 2 ^ 55 : ℝ) := by norm_num
  have hsvC : |sv * (884279719003555 / 2 ^ 55 : ℝ)| = |sv| * (884279719003555 / 2 ^ 55 : ℝ) := by rw [abs_mul, abs_of_pos hc0]
  have hloC : |lo * (884279719003555 / 2 ^ 55 : ℝ)| = |lo| * (884279719003555 / 2 ^ 55 : ℝ) := by rw [abs_mul, abs_of_pos hc0]
  rw [hsvC] at hrh
  rw [hloC] at hp2
  have hsv0 := abs_nonneg sv
  have hS0 := abs_nonneg S
  have hlo0 := abs_nonneg lo
  -- `sv` and `S`
  have bsv : |sv| ≤ |S| + 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hsv; linarith only [this]
  have bS : |S| ≤ |sv| + 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 := by
    rw [abs_sub_comm] at hsv; have := abs_le_of_sub hsv; linarith only [this]
  -- `E = S - sv + v0`, `lo`, `p2`, `f`
  set E := S - sv + v0 with hE
  have hE0 := abs_nonneg E
  have bE : |E| ≤ 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 + 1 / 2 ^ 105 := by
    have := abs_add_le (S - sv) v0
    rw [abs_sub_comm] at hsv
    linarith only [this, hsv, hv0]
  have blo : |lo| ≤ |E| + 1 / 9007199254740992 * |E| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hlo; linarith only [this]
  have bp2 : |p2| ≤ |lo| * (884279719003555 / 2 ^ 55 : ℝ) + 1 / 9007199254740992 * (|lo| * (884279719003555 / 2 ^ 55 : ℝ)) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hp2; linarith only [this, hloC]
  have bsvPL : |sv * PL| ≤ |sv| * (1 / 2 ^ 59) := pm le_rfl hPL
  have bg : |sv * PL + p2| ≤ |sv| * (1 / 2 ^ 59) + |p2| :=
    (abs_add_le _ _).trans (by linarith only [bsvPL])
  have bf : |f| ≤ |sv * PL + p2| + 1 / 9007199254740992 * |sv * PL + p2| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hf; linarith only [this]
  have bd := hrh
  rw [abs_sub_comm] at bd
  have bh : |sv * (884279719003555 / 2 ^ 55 : ℝ) - rh + f| ≤ 1 / 9007199254740992 * (|sv| * (884279719003555 / 2 ^ 55 : ℝ)) + 1 / 2 ^ 200 + |f| :=
    (abs_add_le _ _).trans (by linarith only [bd])
  have brl : |rl| ≤ |sv * (884279719003555 / 2 ^ 55 : ℝ) - rh + f| + 1 / 9007199254740992 * |sv * (884279719003555 / 2 ^ 55 : ℝ) - rh + f| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hrl; linarith only [this]
  have bsvrh : |sv| * (884279719003555 / 2 ^ 55 : ℝ) ≤ |rh| + 1 / 9007199254740992 * (|sv| * (884279719003555 / 2 ^ 55 : ℝ)) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub bd; linarith only [this, hsvC]
  refine ⟨?_, ?_, ?_⟩
  · -- the error
    have e : rh + rl - (S + v0) * P = sv * ((884279719003555 / 2 ^ 55 : ℝ) + PL - P) + E * ((884279719003555 / 2 ^ 55 : ℝ) - P) + (lo - E) * (884279719003555 / 2 ^ 55 : ℝ) +
        (p2 - lo * (884279719003555 / 2 ^ 55 : ℝ)) + (f - (sv * PL + p2)) + (rl - (sv * (884279719003555 / 2 ^ 55 : ℝ) - rh + f)) := by
      rw [hE]; ring
    have hcP : |(884279719003555 / 2 ^ 55 : ℝ) - P| ≤ 1 / 2 ^ 58 := by
      have := abs_sub ((884279719003555 / 2 ^ 55 : ℝ) + PL - P) PL
      rw [show (884279719003555 / 2 ^ 55 : ℝ) + PL - P - PL = (884279719003555 / 2 ^ 55 : ℝ) - P by ring] at this
      linarith only [this, hP, hPL]
    have t1 : |sv * ((884279719003555 / 2 ^ 55 : ℝ) + PL - P)| ≤ |sv| * (1 / 2 ^ 113) := pm le_rfl hP
    have t2 : |E * ((884279719003555 / 2 ^ 55 : ℝ) - P)| ≤ |E| * (1 / 2 ^ 58) := pm le_rfl hcP
    have t3 : |(lo - E) * (884279719003555 / 2 ^ 55 : ℝ)| ≤ (1 / 9007199254740992 * |E| + 1 / 2 ^ 200) * (884279719003555 / 2 ^ 55 : ℝ) := abs_mul_le_const hc0.le hlo
    rw [e]
    refine (abs_add6 _ _ _ _ _ _).trans ?_
    linarith only [t1, t2, t3, hp2, hf, hrl, bsv, bE, blo, bp2, bg, bf, bh, hS, hS0, hsv0, hE0, hlo0]
  · have := abs_le_of_sub hrh
    linarith only [this, bsv, hS, hsvC]
  · have hrh0 := abs_nonneg rh
    linarith only [brl, bh, bf, bg, bp2, blo, bE, bS, bsvrh, hrh0, hsv0, hS0, hE0, hlo0, hS]

/-! ## The floating-point steps -/

def wPCH : Nat := 0x3f9921fb54442d18
def wT53 : Nat := 0x3ca0000000000000
def wT105 : Nat := 0x3960000000000000
def wT157 : Nat := 0x3620000000000000
def wNH : Nat := 0xbfe0000000000000

/-- From the chunks, converted: `(rh, rl)`. -/
def d1PHF (f2 f1 f0 : Binary64) : Binary64 × Binary64 :=
  let PCH : Binary64 := ExecFloat.Binary.ofNatBits wPCH
  let PCL : Binary64 := ExecFloat.Binary.ofNatBits wP2
  let v2 := ExecFloat.Binary.fma f2 (ExecFloat.Binary.ofNatBits wT53) (ExecFloat.Binary.ofNatBits wNH)
  let v1 := f1 * (ExecFloat.Binary.ofNatBits wT105 : Binary64)
  let v0 := f0 * (ExecFloat.Binary.ofNatBits wT157 : Binary64)
  let sv := v2 + v1
  let lo := ((v2 - sv) + v1) + v0
  let rh := sv * PCH
  (rh, ExecFloat.Binary.fma sv PCH (-rh) + ExecFloat.Binary.fma sv PCL (lo * PCH))

set_option maxRecDepth 10000 in
theorem d1PHF_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wPCH : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wPCH : Binary64) = qP1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wT53 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wT53 : Binary64) = ((1 / 2 ^ 53 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wT105 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wT105 : Binary64) = ((1 / 2 ^ 105 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wT157 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wT157 : Binary64) = ((1 / 2 ^ 157 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wNH : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wNH : Binary64) = ((-1 / 2 : ℚ) : ℝ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-- `P1 + P2` against `π/128`. -/
theorem d1_P12 : |(884279719003555 / 2 ^ 55 : ℝ) + qP2 - Real.pi / 128| ≤ 1 / 2 ^ 113 := by
  have h := d1_P123
  have h3 : |(qP3 : ℝ)| ≤ 1 / 2 ^ 114 := by unfold qP3; push_cast; norm_num [abs_le]
  have e : (qP1 : ℝ) = 884279719003555 / 2 ^ 55 := by unfold qP1; push_cast; ring
  rw [e] at h
  rw [abs_le] at h h3 ⊢; constructor <;> linarith

set_option maxRecDepth 10000 in
/-- The first step of Fast2Sum for `sv = RN(v2 + v1)`: `v2` a multiple of `2^-53`, `0 ≤ v1 < 2^-53` a
multiple of `2^-105`. -/
theorem d1_f2s {v2 v1 : Binary64} (hv2f : Fin64 v2) (hv1f : Fin64 v1) {a : ℤ} {b : ℕ}
    (hv2 : val v2 = a * 2 ^ (-53 : ℤ)) (hv1 : val v1 = b * 2 ^ (-105 : ℤ)) (hb : b < 2 ^ 52)
    (hs : |val v2 + val v1| ≤ 1 / 2) :
    OnGrid (val v2 - Model.roundAt fmt (val v2 + val v1)) := by
  by_cases h1 : b = 0
  · have : val v2 + val v1 = val v2 := by rw [hv1, h1]; simp
    rw [this, roundAt_of_onGrid (onGrid_val hv2f), sub_self]; exact onGrid_zero
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
  have hb2 : (b : ℝ) < 2 ^ 52 := by exact_mod_cast hb
  have hp := two_zpow_pos (-105)
  have hv1p : 0 < val v1 := by rw [hv1]; positivity
  have hv1ne : -val v1 ≠ 0 := by linarith
  obtain ⟨E, hE1, hE2⟩ := exists_binade hv1ne
  rw [abs_neg, abs_of_pos hv1p] at hE1 hE2
  have hEu : E ≤ -54 := by
    have : (2 : ℝ) ^ E < 2 ^ (-53 : ℤ) := by
      refine hE1.trans_lt ?_
      rw [hv1, show (-53 : ℤ) = 52 + -105 by norm_num, zpow_add₀ (by norm_num)]
      have : (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 := by norm_num
      rw [this]; exact mul_lt_mul_of_pos_right hb2 hp
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hEl : -106 ≤ E := by
    have : (2 : ℝ) ^ (-106 : ℤ) < 2 ^ (E + 1) := by
      refine lt_of_lt_of_le ?_ hE2.le
      rw [hv1, show (-106 : ℤ) = -1 + -105 by norm_num, zpow_add₀ (by norm_num)]
      refine mul_lt_mul_of_pos_right ?_ hp
      have : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [this]; linarith
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have := sub_round_onGrid (a := val v2) (b := -val v1) (-53) E ⟨a, hv2⟩
    (onGrid_neg (onGrid_val hv1f)) (by rw [abs_neg, abs_of_pos hv1p]; exact hE1)
    (by rw [abs_neg, abs_of_pos hv1p]; exact hE2) (by omega)
    (by
      rw [sub_neg_eq_add, show (-53 : ℤ) + 53 = 0 by norm_num, zpow_zero]
      have := le_abs_self (val v2 + val v1); have := neg_abs_le (val v2 + val v1)
      rw [abs_lt]; constructor <;> linarith)
    (by omega)
  rwa [sub_neg_eq_add] at this

private theorem rn_le {x z B : ℝ} (h : |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200)
    (hz : |z| ≤ B) : |x| ≤ 2 * B + 1 / 2 ^ 199 := by
  have := abs_le_of_sub h; have := abs_nonneg z; nlinarith

set_option maxRecDepth 10000 in
/-- **The floating-point steps.** `f2`, `f1`, `f0` hold the chunks `n2 < 2^53`, `n1, n0 < 2^52`;
`V = n2/2^53 - 1/2 + n1/2^105 + n0/2^157`. -/
theorem d1PHF_spec {f2 f1 f0 : Binary64} {n2 n1 n0 : ℕ} (hf2 : Fin64 f2) (hf1 : Fin64 f1)
    (hf0 : Fin64 f0) (hv2 : val f2 = n2) (hv1 : val f1 = n1) (hv0 : val f0 = n0)
    (hn2 : n2 < 2 ^ 53) (hn1 : n1 < 2 ^ 52) (hn0 : n0 < 2 ^ 52) :
    Fin64 (d1PHF f2 f1 f0).1 ∧ Fin64 (d1PHF f2 f1 f0).2 ∧ |val (d1PHF f2 f1 f0).1| ≤ 1 / 80 ∧
      |val (d1PHF f2 f1 f0).2| ≤ 1 / 2 ^ 51 * |val (d1PHF f2 f1 f0).1| + 1 / 2 ^ 76 ∧
      (val (d1PHF f2 f1 f0).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (d1PHF f2 f1 f0).1|) ∧
      |val (d1PHF f2 f1 f0).1 + val (d1PHF f2 f1 f0).2 -
        ((n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157) * (Real.pi / 128)| ≤
        1 / 2 ^ 108 * |(n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157| + 1 / 2 ^ 149 := by
  obtain ⟨⟨hPHf, hPHv⟩, ⟨hT53f, hT53v⟩, ⟨hT105f, hT105v⟩, ⟨hT157f, hT157v⟩, ⟨hNHf, hNHv⟩⟩ :=
    d1PHF_consts
  obtain ⟨-, ⟨hPLf, hPLv⟩, -⟩ := d1CW_consts
  have eP1 : (qP1 : ℝ) = 884279719003555 / 2 ^ 55 := by unfold qP1; push_cast; ring
  rw [eP1] at hPHv
  push_cast at hT53v hT105v hT157v hNHv
  have hPL : |(qP2 : ℝ)| ≤ 1 / 2 ^ 59 := by unfold qP2; push_cast; norm_num [abs_le]
  have hn2' : (n2 : ℝ) < 2 ^ 53 := by exact_mod_cast hn2
  have hn1' : (n1 : ℝ) < 2 ^ 52 := by exact_mod_cast hn1
  have hn0' : (n0 : ℝ) < 2 ^ 52 := by exact_mod_cast hn0
  have hn20 : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  have hn10 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
  have hn00 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  unfold d1PHF
  simp only []
  generalize (ExecFloat.Binary.ofNatBits wPCH : Binary64) = PCH at hPHf hPHv ⊢
  generalize (ExecFloat.Binary.ofNatBits wP2 : Binary64) = PCL at hPLf hPLv ⊢
  generalize (ExecFloat.Binary.ofNatBits wT53 : Binary64) = T53 at hT53f hT53v ⊢
  generalize (ExecFloat.Binary.ofNatBits wT105 : Binary64) = T105 at hT105f hT105v ⊢
  generalize (ExecFloat.Binary.ofNatBits wT157 : Binary64) = T157 at hT157f hT157v ⊢
  generalize (ExecFloat.Binary.ofNatBits wNH : Binary64) = NH at hNHf hNHv ⊢
  -- the exact conversions
  have gv2 : OnGrid ((n2 : ℝ) / 2 ^ 53 - 1 / 2) := by
    have := onGrid_of_int ((n2 : ℤ) - 2 ^ 52) (-53) (by rw [abs_lt]; constructor <;> omega)
      (by norm_num)
    convert this using 1; push_cast
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; ring
  have hv2f : Fin64 (ExecFloat.Binary.fma f2 T53 NH) := fma_fin hf2 hT53f hNHf (by
    rw [hv2, hT53v, hNHv]; refine fin_le ?_; rw [abs_le]; constructor <;> nlinarith)
  have hv2v : val (ExecFloat.Binary.fma f2 T53 NH) = n2 / 2 ^ 53 - 1 / 2 := by
    rw [fma_exact hv2f (by rw [hv2, hT53v, hNHv]; convert gv2 using 1; ring), hv2, hT53v, hNHv]; ring
  generalize ExecFloat.Binary.fma f2 T53 NH = v2 at hv2f hv2v ⊢
  have hv1f : Fin64 (f1 * T105) := mul_fin hf1 hT105f (by
    rw [hv1, hT105v]; refine fin_le ?_; rw [abs_le]; constructor <;> nlinarith)
  have hv1v : val (f1 * T105) = n1 / 2 ^ 105 := by
    rw [mul_exact hv1f, hv1, hT105v]
    · ring
    rw [hv1, hT105v]
    have := onGrid_of_int (n1 : ℤ) (-105) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num]
  generalize f1 * T105 = v1 at hv1f hv1v ⊢
  have hv0f : Fin64 (f0 * T157) := mul_fin hf0 hT157f (by
    rw [hv0, hT157v]; refine fin_le ?_; rw [abs_le]; constructor <;> nlinarith)
  have hv0v : val (f0 * T157) = n0 / 2 ^ 157 := by
    rw [mul_exact hv0f, hv0, hT157v]
    · ring
    rw [hv0, hT157v]
    have := onGrid_of_int (n0 : ℤ) (-157) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-157 : ℤ) = 1 / 2 ^ 157 by norm_num]
  generalize f0 * T157 = v0 at hv0f hv0v ⊢
  set S := (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 with hS
  have hSb : |S| ≤ 1 / 2 := by
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
      have : (0 : ℝ) ≤ n1 / 2 ^ 105 := by positivity
      linarith
    · have : (n2 : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast (show n2 + 1 ≤ 2 ^ 53 by omega)
      have : (n1 : ℝ) / 2 ^ 105 ≤ 1 / 2 ^ 53 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
      have : (n2 : ℝ) / 2 ^ 53 ≤ (2 ^ 53 - 1) / 2 ^ 53 := by gcongr; linarith
      have e : ((2 : ℝ) ^ 53 - 1) / 2 ^ 53 = 1 - 1 / 2 ^ 53 := by norm_num
      linarith
  have hSv : val v2 + val v1 = S := by rw [hv2v, hv1v]
  -- `S` is a multiple of `2^-105`
  have hSi : S = (((n2 : ℤ) - 2 ^ 52) * 2 ^ 52 + n1 : ℤ) * (1 / 2 ^ 105) := by
    rw [hS]; push_cast; ring
  -- sv = RN(S)
  have hsvf : Fin64 (v2 + v1) := add_fin hv2f hv1f (by rw [hSv]; exact fin_le (by linarith))
  have hsvv : val (v2 + v1) = Model.roundAt fmt S := by rw [add_val hsvf, hSv]
  have hsve : |val (v2 + v1) - S| ≤ 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 := by
    rw [hsvv]; exact weaken_η (roundAt_err _)
  have hsvb := rn_le hsve hSb
  generalize v2 + v1 = sv at hsvf hsvv hsve hsvb ⊢
  -- Fast2Sum
  have hdg : OnGrid (val v2 - val sv) := by
    have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    have e105 : (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 := by norm_num
    have := d1_f2s hv2f hv1f (a := (n2 : ℤ) - 2 ^ 52) (b := n1)
      (by rw [hv2v, e53]; push_cast; ring) (by rw [hv1v, e105]; ring) hn1 (by rw [hSv]; exact hSb)
    rwa [hSv, ← hsvv] at this
  have hv2b : |val v2| ≤ 1 := by
    have h0 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
    have h1 : (n2 : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith only [hn2']
    rw [hv2v, abs_le]; constructor <;> linarith only [h0, h1]
  have hdf : Fin64 (v2 - sv) := sub_fin hv2f hsvf (fin_le (by
    have := abs_sub (val v2) (val sv)
    linarith only [this, hv2b, hsvb]))
  have hdv : val (v2 - sv) = val v2 - val sv := sub_exact hdf hdg
  generalize v2 - sv = d at hdf hdv ⊢
  have heg : OnGrid (val d + val v1) := by
    have := add_err_onGrid (onGrid_val hv2f) (onGrid_val hv1f)
    rw [hSv, ← hsvv] at this
    rw [hdv]; convert this using 1; rw [← hSv]; ring
  have hevf : Fin64 (d + v1) := add_fin hdf hv1f (fin_le (by
    rw [hdv, show val v2 - val sv + val v1 = S - val sv by rw [← hSv]; ring, abs_sub_comm]
    have := abs_nonneg S
    linarith only [hsve, hSb, this]))
  have hevv : val (d + v1) = S - val sv := by
    rw [add_exact hevf heg, hdv, ← hSv]; ring
  generalize d + v1 = ev at hevf hevv ⊢
  -- lo = RN(ev + v0)
  obtain ⟨w0, hw0⟩ : ∃ w : ℝ, w = (n0 : ℝ) / 2 ^ 157 := ⟨_, rfl⟩
  rw [← hw0] at hv0v
  have hw0b : |w0| ≤ 1 / 2 ^ 105 := by
    rw [hw0, abs_of_nonneg (by positivity), div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hn0']
  have hS0 := abs_nonneg S
  have hEb : |S - val sv + w0| ≤ 1 := by
    have := abs_add_le (S - val sv) w0
    rw [← abs_sub_comm (val sv) S] at this
    linarith only [this, hsve, hSb, hw0b, hS0]
  have hlof : Fin64 (ev + v0) := add_fin hevf hv0f (by rw [hevv, hv0v]; exact fin_le (by linarith only [hEb]))
  have hlove : |val (ev + v0) - (S - val sv + w0)| ≤
      1 / 9007199254740992 * |S - val sv + w0| + 1 / 2 ^ 200 := by
    rw [add_val hlof, hevv, hv0v]; exact weaken_η (roundAt_err _)
  have hlob := rn_le hlove hEb
  generalize ev + v0 = lo at hlof hlove hlob ⊢
  -- rh = RN(sv·P1)
  have hC0 : (0 : ℝ) < (884279719003555 / 2 ^ 55 : ℝ) := by norm_num
  have hsvC : |val sv * (884279719003555 / 2 ^ 55 : ℝ)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hC0]; nlinarith only [hsvb, abs_nonneg (val sv)]
  have hrhf : Fin64 (sv * PCH) := mul_fin hsvf hPHf (by rw [hPHv]; exact fin_le (by linarith only [hsvC]))
  have hrhv : val (sv * PCH) = Model.roundAt fmt (val sv * (884279719003555 / 2 ^ 55 : ℝ)) := by rw [mul_val hrhf, hPHv]
  have hrhe : |val (sv * PCH) - val sv * (884279719003555 / 2 ^ 55 : ℝ)| ≤ 1 / 9007199254740992 * |val sv * (884279719003555 / 2 ^ 55 : ℝ)| + 1 / 2 ^ 200 := by
    rw [hrhv]; exact weaken_η (roundAt_err _)
  have hrhb := rn_le hrhe hsvC
  -- `sv` is zero or at least `2^-106`
  have hsv0 : val sv = 0 ∨ (2 : ℝ) ^ (-106 : ℤ) ≤ |val sv| := by
    by_cases hm : ((n2 : ℤ) - 2 ^ 52) * 2 ^ 52 + n1 = 0
    · left
      have : S = 0 := by rw [hSi, hm]; simp
      rw [hsvv, this]; exact roundAt_of_onGrid onGrid_zero
    · right
      have hm1 : (1 : ℝ) ≤ |((((n2 : ℤ) - 2 ^ 52) * 2 ^ 52 + n1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
      have hS105 : 1 / 2 ^ 105 ≤ |S| := by
        rw [hSi, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 105)]
        exact le_mul_of_one_le_left (by norm_num) hm1
      rw [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num]
      rw [abs_sub_comm] at hsve
      have := abs_le_of_sub hsve
      linarith only [this, hS105, hSb]
  -- e1 = sv·P1 - rh, exactly
  have he1g : OnGrid (val sv * val PCH + val (-(sv * PCH))) := by
    rw [val_neg hrhf, hrhv, hPHv, ← sub_eq_add_neg]
    rcases hsv0 with h0 | h1
    · rw [h0, zero_mul, roundAt_of_onGrid onGrid_zero, sub_zero]; exact onGrid_zero
    have hC6 : (2 : ℝ) ^ (-6 : ℤ) ≤ |val PCH| := by
      rw [hPHv, abs_of_pos hC0]; norm_num
    have := onGrid_neg (mul_err_onGrid (onGrid_val hsvf) (onGrid_val hPHf) h1 hC6 (by norm_num))
    rw [hPHv] at this; convert this using 1; ring
  have he1f : Fin64 (ExecFloat.Binary.fma sv PCH (-(sv * PCH))) := fma_fin hsvf hPHf (neg_fin hrhf) (by
    rw [hPHv, val_neg hrhf]; refine fin_le ?_
    have := abs_sub (val sv * (884279719003555 / 2 ^ 55 : ℝ)) (val (sv * PCH))
    rw [← sub_eq_add_neg]; linarith only [this, hsvC, hrhb])
  have he1v : val (ExecFloat.Binary.fma sv PCH (-(sv * PCH))) = val sv * (884279719003555 / 2 ^ 55 : ℝ) - val (sv * PCH) := by
    rw [fma_exact he1f he1g, hPHv, val_neg hrhf]; ring
  generalize ExecFloat.Binary.fma sv PCH (-(sv * PCH)) = e1 at he1f he1v ⊢
  generalize sv * PCH = rh at hrhf hrhv hrhe hrhb he1v ⊢
  -- p2 = RN(lo·P1)
  have hloC : |val lo * (884279719003555 / 2 ^ 55 : ℝ)| ≤ 3 := by
    rw [abs_mul, abs_of_pos hC0]; nlinarith only [hlob, abs_nonneg (val lo)]
  have hp2f : Fin64 (lo * PCH) := mul_fin hlof hPHf (by rw [hPHv]; exact fin_le (by linarith only [hloC]))
  have hp2e : |val (lo * PCH) - val lo * (884279719003555 / 2 ^ 55 : ℝ)| ≤ 1 / 9007199254740992 * |val lo * (884279719003555 / 2 ^ 55 : ℝ)| + 1 / 2 ^ 200 := by
    rw [mul_val hp2f, hPHv]; exact weaken_η (roundAt_err _)
  have hp2b := rn_le hp2e hloC
  generalize lo * PCH = p2 at hp2f hp2e hp2b ⊢
  -- f = RN(sv·P2 + p2)
  have hsvPL : |val sv * qP2| ≤ 1 := by
    have := pm (le_refl |val sv|) hPL; linarith only [this, hsvb]
  have hfa : |val sv * qP2 + val p2| ≤ 10 := (abs_add_le _ _).trans (by linarith only [hsvPL, hp2b])
  have hff : Fin64 (ExecFloat.Binary.fma sv PCL p2) := fma_fin hsvf hPLf hp2f (by
    rw [hPLv]; exact fin_le (by linarith only [hfa]))
  have hfe : |val (ExecFloat.Binary.fma sv PCL p2) - (val sv * qP2 + val p2)| ≤
      1 / 9007199254740992 * |val sv * qP2 + val p2| + 1 / 2 ^ 200 := by
    rw [fma_val hff, hPLv]; exact weaken_η (roundAt_err _)
  have hfb := rn_le hfe hfa
  generalize ExecFloat.Binary.fma sv PCL p2 = f at hff hfe hfb ⊢
  -- rl = RN(e1 + f)
  have hrla : |val sv * (884279719003555 / 2 ^ 55 : ℝ) - val rh + val f| ≤ 30 := by
    have := abs_add_le (val sv * (884279719003555 / 2 ^ 55 : ℝ) - val rh) (val f)
    have := abs_sub (val sv * (884279719003555 / 2 ^ 55 : ℝ)) (val rh)
    linarith only [this, ‹|val sv * (884279719003555 / 2 ^ 55 : ℝ) - val rh + val f| ≤ _›, hsvC, hrhb, hfb]
  have hrlf : Fin64 (e1 + f) := add_fin he1f hff (by rw [he1v]; exact fin_le (by linarith only [hrla]))
  have hrle : |val (e1 + f) - (val sv * (884279719003555 / 2 ^ 55 : ℝ) - val rh + val f)| ≤
      1 / 9007199254740992 * |val sv * (884279719003555 / 2 ^ 55 : ℝ) - val rh + val f| + 1 / 2 ^ 200 := by
    rw [add_val hrlf, he1v]; exact weaken_η (roundAt_err _)
  generalize e1 + f = rl at hrlf hrle ⊢
  -- the real lemma
  obtain ⟨hA, hB, hC⟩ := d1PHF_real (S := S) (v0 := w0) (P := Real.pi / 128) hSb hw0b hsve hlove hrhe
    hp2e hfe hrle hPL d1_P12
  refine ⟨hrhf, hrlf, hB, hC, ?_, ?_⟩
  · rcases hsv0 with h0 | h1
    · left; rw [hrhv, h0, zero_mul]; exact roundAt_of_onGrid onGrid_zero
    · right
      rw [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num] at h1
      have h2 : 1 / 2 ^ 112 ≤ |val sv * (884279719003555 / 2 ^ 55 : ℝ)| := by
        rw [abs_mul, abs_of_pos hC0]; nlinarith only [h1]
      rw [abs_sub_comm] at hrhe
      have := abs_le_of_sub hrhe
      linarith only [this, h2, hsvC]
  · have eV : (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157 = S + w0 := by rw [hS, hw0]
    rw [eV]
    have := abs_sub (S + w0) w0
    rw [add_sub_cancel_right] at this
    linarith only [hA, this, hw0b]

end Mathri.Sin
