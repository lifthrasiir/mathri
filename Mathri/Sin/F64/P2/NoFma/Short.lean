/-
The kernel of the binary64 `sin` and `cos` within 4 ulps without FMA, for the shell of
`Mathri.Sin.F64.NoFma.Short`:

    r = r1 - k·M2;  z = r·r
    sn = (r·z)·(z·S5 + S3) + (r - k·M3);  q = z·(z·C6 + C4) - 1/2
    y = s + (c·sn + ((s·z)·q + sl))

Six roundings reach the result whole: of `r`, `r - k·M3`, `sn`, `c·sn`, the sum by it and the last one. Where
`sin a = 0` the last three are exact. Otherwise `|sin x| ≥ 0.0122`, and the first five err by at most
`2^-60` each, an eighth of the 4 ulps there; together with `cl·sn`, left out, that fits, but only just for a
result next to `2^-6`, from the row next to a zero (`shn_rows`), where `|ρ| ≤ 0.009` (`shn2_rho`).
-/
module

public import Mathri.Sin.F64.NoFma.ShortHigh
public import Mathri.Sin.F64.ShortRow
import Mathri.Sin.F64.ShortLow
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.P9.Kernel
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `(sn, z, q)`. -/
def shn2P (kf r1 : Binary64) : Binary64 × Binary64 × Binary64 :=
  let r := shnR kf r1
  (shnHiS r (shnR' kf r), r * r, shnHiQ r)

/-- One row. -/
def shn2Row (s sl c sn z q : Binary64) : Binary64 := s + (c * sn + (s * z * q + sl))

/-- The kernel. -/
def shn2Ker (ws : List (BitVec 64)) (i : BitVec 32) (kf r1 : Binary64) : Binary64 :=
  shn2Row (shWord ws i 0#32) (shWord ws i 1#32) (shWord ws i 2#32) (shn2P kf r1).1 (shn2P kf r1).2.1
    (shn2P kf r1).2.2

def shn2KerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Row i mod 256: s + sl ~ sin a and c ~ cos a, a = i*pi/128.") <|
  .let_ "j" (.shl (v# 2) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  -- r: [c, sl, s, j, r1, kf, i]
  (.note (.rem "r = rh - kf*M2 for the higher terms; sn ~ sin r takes kf*M3 too, and q ~ (cos r - 1)/r^2.") <|
   .let_ "r" (.sub64 (v# 4) (.mul64 (v# 5) (.f64 wM2)))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  -- sn: [z, r, c, sl, s, j, r1, kf, i]
  (.let_ "sn" (.add64 (.mul64 (.mul64 (v# 1) (v# 0)) (.add64 (.mul64 (v# 0) (.f64 wsS5)) (.f64 wsS3)))
    (.sub64 (v# 1) (.mul64 (v# 7) (.f64 wM3))))
  -- q: [q, sn, z, r, c, sl, s, …]
  (.let_ "q" (.add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.f64 wqC6)) (.f64 wqC4))) (.f64 wNH))
    (.add64 (v# 6) (.add64 (.mul64 (v# 4) (v# 1))
      (.add64 (.mul64 (.mul64 (v# 6) (v# 2)) (v# 0)) (v# 5)))))))))))

theorem shn2KerIR_eval (ws : List (BitVec 64)) : D1KerIR (shn2KerIR ws) (shn2Ker ws) := by
  intro Γ i kf r1 ρ
  simp only [shn2KerIR, Exp.evalP, Env.get, shn2Ker, shn2P, shn2Row, shnHiS, shnHiQ, shWord, shnR, shnR',
    BitVec.add_zero]

/-! ## The polynomials -/

/-- What a row asks of `sn`, relatively and absolutely. -/
structure Shn2OK (sn : Binary64) (ρ k : ℝ) : Prop where
  fs : Fin64 sn
  er : |val sn - Real.sin ρ| ≤ 363 / 10 ^ 18 * |ρ| + 48 / 10 ^ 42 * |k| + 3 / 10 ^ 38
  ea : |val sn - Real.sin ρ| ≤ 2603 / 10 ^ 21 + 2755 / 10 ^ 20 * |ρ|
  hs : |Real.sin ρ - ρ| ≤ 1 / 10 ^ 4 * |ρ| + 3 / 10 ^ 38

theorem shn2P_ok {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShInN i kf rh K k ρ) :
    Shn2OK (shn2P kf rh).1 ρ k ∧ ShnQOK (shn2P kf rh).2.1 (shn2P kf rh).2.2 ρ := by
  obtain ⟨-, -, f1, -⟩ := h.r
  obtain ⟨hn, hrb⟩ := h.r_err
  obtain ⟨-, -, f2, e2, a2⟩ := h.r'
  have hρ := h.bρ
  have ha := abs_nonneg ρ
  have hk0 := abs_nonneg (k : ℝ)
  obtain ⟨hq, T, hT, bT, hv⟩ := shnHi_ok f1 hn hrb hρ
  have b2 := abs_le_of_sub a2
  obtain ⟨fs, es, X, vX, eX⟩ := hv f2 (by linarith only [b2, hρ])
  unfold shn2P
  dsimp only
  generalize shnR kf rh = r at *
  generalize shnR' kf r = r' at *
  refine ⟨⟨fs, ?_, ?_, ?_⟩, hq⟩
  · have m := abs_add_le T (val r')
    have b2' := abs_le_of_sub e2
    rw [show val (shnHiS r r') - Real.sin ρ = (val (shnHiS r r') - (T + val r')) +
      (T - (Real.sin ρ - ρ)) + (val r' - ρ) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [es, m, hT, bT, b2', e2, ha, hk0]
  · have bX := abs_le_of_sub eX
    have m := abs_add_le X (val r')
    have hr := rn_6 (v := X + val r') (by linarith only [m, bX, bT, b2, hρ])
    rw [← vX] at hr
    rw [show val (shnHiS r r') - Real.sin ρ = (val (shnHiS r r') - (X + val r')) + (X - T) +
      ((T - (Real.sin ρ - ρ)) + (val r' - ρ)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    have m2 := abs_add_le (T - (Real.sin ρ - ρ)) (val r' - ρ)
    linarith only [hr, eX, m2, hT, bT, a2, ha]
  · rw [show Real.sin ρ - ρ = T - (T - (Real.sin ρ - ρ)) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [hT, bT, ha]

/-! ## The rows -/

/-- `|sin(Kπ/128)|` is at most `sin(π/128)`, or at least `1/32`. -/
theorem shn_rows (K : ℤ) :
    |Real.sin (K * Real.pi / 128)| ≤ 24544 / 10 ^ 6 ∨ 1 / 32 ≤ |Real.sin (K * Real.pi / 128)| := by
  obtain ⟨m, h, -⟩ := sin_ge_dist (K * Real.pi / 128)
  have hp := Real.pi_pos
  have e : K * Real.pi / 128 - m * Real.pi = ((K - 128 * m : ℤ) : ℝ) * (Real.pi / 128) := by push_cast; ring
  have hs : |Real.sin (K * Real.pi / 128)| = |Real.sin (K * Real.pi / 128 - m * Real.pi)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rcases le_or_gt |K - 128 * m| 1 with hj | hj
  · left
    have hj' : |((K - 128 * m : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hj
    rw [hs]
    refine Real.abs_sin_le_abs.trans ?_
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 128)]
    have := mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ Real.pi / 128)
    linarith only [this, Real.pi_lt_d4]
  · right
    have hj' : (2 : ℝ) ≤ |((K - 128 * m : ℤ) : ℝ)| := by exact_mod_cast hj
    refine le_trans ?_ h
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 128),
      show 2 / Real.pi * (|((K - 128 * m : ℤ) : ℝ)| * (Real.pi / 128)) = |((K - 128 * m : ℤ) : ℝ)| / 64 by
        field_simp; ring]
    linarith only [hj']

/-- A result next to `2^-6` comes from the row next to a zero, with `|ρ| ≤ 0.009`. -/
private theorem shn2_rho {S C ρ : ℝ} (h1 : S * S + C * C = 1) (hC : |C| ≤ 1) (hρ : |ρ| ≤ 12273 / 1000000)
    (hs : |Real.sin ρ - ρ| ≤ 1 / 10 ^ 4 * |ρ| + 3 / 10 ^ 38) (hS : 2453 / 100000 ≤ |S|)
    (hr : |S| ≤ 24544 / 10 ^ 6 ∨ 1 / 32 ≤ |S|) (hY : |S * Real.cos ρ + C * Real.sin ρ| < 1 / 2 ^ 6)
    (hY' : 15624 / 10 ^ 6 ≤ |S * Real.cos ρ + C * Real.sin ρ|) : |ρ| ≤ 9 / 1000 := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := ρ)
  have h2 : ρ ^ 2 ≤ 16 / 10 ^ 5 := by
    rw [← sq_abs, sq]
    exact (mul_le_mul hρ hρ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hc0 : 99992 / 10 ^ 5 ≤ Real.cos ρ := by linarith only [hc, h2]
  have hb : |C * Real.sin ρ| ≤ 12273 / 1000000 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans (Real.abs_sin_le_abs.trans hρ)
  have ha : 99992 / 10 ^ 5 * |S| ≤ |S * Real.cos ρ| := by
    rw [abs_mul, abs_of_pos (show 0 < Real.cos ρ by linarith only [hc0]), mul_comm]
    exact mul_le_mul_of_nonneg_left hc0 (abs_nonneg S)
  have ha' : |S * Real.cos ρ| ≤ |S| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hS1 : |S| ≤ 24544 / 10 ^ 6 := by
    refine hr.resolve_right fun h => ?_
    have := abs_sub_abs_le_abs_sub (S * Real.cos ρ) (-(C * Real.sin ρ))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith only [this, ha, hb, hY, h]
  have hb' : |C * Real.sin ρ| ≤ 893 / 10 ^ 5 := by
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    rcases le_total 0 (S * Real.cos ρ) with h0 | h0
    · rw [abs_of_nonneg h0] at ha ha'
      rw [abs_of_nonneg (by linarith only [ha, b1, hS])] at hY hY'
      rw [abs_le]; constructor <;> linarith only [ha, ha', hY, hY', hS, hS1]
    · rw [abs_of_nonpos h0] at ha ha'
      rw [abs_of_nonpos (by linarith only [ha, b2, hS])] at hY hY'
      rw [abs_le]; constructor <;> linarith only [ha, ha', hY, hY', hS, hS1]
  have hC1 : 999 / 1000 ≤ |C| := by
    have a := mul_le_mul hS1 hS1 (abs_nonneg _) (by norm_num)
    have b := mul_le_of_le_one_left (abs_nonneg C) hC
    have c : |S| * |S| = S * S := abs_mul_abs_self S
    have d : |C| * |C| = C * C := abs_mul_abs_self C
    linarith only [a, b, c, d, h1]
  rw [abs_mul] at hb'
  have g := mul_le_mul_of_nonneg_right hC1 (abs_nonneg (Real.sin ρ))
  have t := abs_sub_abs_le_abs_sub ρ (Real.sin ρ)
  rw [abs_sub_comm] at t
  linarith only [g, hb', t, hs, hρ]

/-- **A row**: where `S = 0`, relatively; otherwise `y = RN(v)`, `v` near `Y`. -/
private theorem shn2Row_spec {sh sl ch cl sn z q : Binary64} {S C ρ k : ℝ} (h : ShRow sh sl ch cl S C)
    (h1 : S * S + C * C = 1) (hρ : |ρ| ≤ 12273 / 1000000) (hp : Shn2OK sn ρ k) (hq : ShnQOK z q ρ) :
    Fin64 (shn2Row sh sl ch sn z q) ∧
      ((S = 0 ∧ |val (shn2Row sh sl ch sn z q) - (S * Real.cos ρ + C * Real.sin ρ)| ≤
          363 / 10 ^ 18 * |ρ| + 48 / 10 ^ 42 * |k| + 3 / 10 ^ 38) ∨
        (2454 / 100000 ≤ |val sh| ∧ ∃ v, val (shn2Row sh sl ch sn z q) = Model.roundAt fmt v ∧
            |v - (S * Real.cos ρ + C * Real.sin ρ)| ≤ 434 / 10 ^ 20 + 840 / 10 ^ 19 * |ρ| + 1 / 10 ^ 18 * |S|)) := by
  obtain ⟨fs, er, ea, hs⟩ := hp
  obtain ⟨fz, fq, bz, bq, hc⟩ := hq
  have ha := abs_nonneg ρ
  have hsρ : |Real.sin ρ| ≤ |ρ| := Real.abs_sin_le_abs
  have bsn' := abs_le_of_sub ea
  have bsn : |val sn| ≤ 12274 / 10 ^ 6 := by linarith only [bsn', hsρ, hρ]
  have bsl : |val sl| ≤ 1 := h.bsl.trans (by norm_num)
  obtain ⟨g1, e1, b1⟩ := rn_mul h.f0 fz h.bs bz (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rn_mul g1 fq b1 bq (by norm_num)
  obtain ⟨g3, e3, b3⟩ := rn_add g2 h.f1 b2 bsl (by norm_num)
  obtain ⟨g4, -, b4⟩ := rn_mul h.f2 fs h.bc (bsn.trans (show _ ≤ (1 : ℝ) by norm_num)) (by norm_num)
  obtain ⟨g5, -, b5⟩ := rn_add g4 g3 b4 b3 (by norm_num)
  obtain ⟨g6, -, -⟩ := rn_add h.f0 g5 h.bs b5 (by norm_num)
  refine ⟨g6, ?_⟩
  unfold shn2Row
  obtain ⟨c1, c2⟩ := hc _ _ (weaken_η e1)
  rcases h.pS with h0 | h0
  · left
    obtain ⟨hS, hC⟩ := h.zero h1 h0
    obtain ⟨a0, a1, a2, -⟩ := h0
    refine ⟨hS, ?_⟩
    have gz := onGrid_zero
    have v1 : val (sh * z) = 0 := by rw [mul_exact g1 (by rw [a0, zero_mul]; exact gz), a0, zero_mul]
    have v2 : val (sh * z * q) = 0 := by rw [mul_exact g2 (by rw [v1, zero_mul]; exact gz), v1, zero_mul]
    have v3 : val (sh * z * q + sl) = 0 := by
      rw [add_exact g3 (by rw [v2, a1, add_zero]; exact gz), v2, a1, add_zero]
    have gp : OnGrid (val ch * val sn) := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 a2 with hv | hv
      · rw [hv, one_mul]; exact onGrid_val fs
      · rw [hv, neg_one_mul]; exact onGrid_neg (onGrid_val fs)
    have v4 := mul_exact g4 gp
    have v5 : val (ch * sn + (sh * z * q + sl)) = val ch * val sn := by
      rw [add_exact g5 (by rw [v3, add_zero]; exact onGrid_val g4), v3, add_zero, v4]
    rw [add_exact g6 (by rw [a0, v5, zero_add]; exact gp), a0, v5, hS, hC,
      show 0 + val ch * val sn - (0 * Real.cos ρ + val ch * Real.sin ρ) = val ch * (val sn - Real.sin ρ) by
        ring, abs_mul, a2, one_mul]
    exact er
  · right
    refine ⟨h0, _, add_val g6, ?_⟩
    obtain ⟨l1, -⟩ := h.lead
    have hS0 := abs_nonneg S
    have bs := abs_le_of_sub l1
    have hsS : |val sh| ≤ 1001 / 1000 * |S| := by linarith only [bs, hS0]
    have hbS := h.bS
    have hsl : |val sl| ≤ 23 / 10 ^ 17 * |S| := by have := h.rsl; linarith only [this, hsS, hS0]
    have tC := h.tCa
    have tS := h.tS
    have hcl := h.bcl
    replace e2 := weaken_η e2; replace e3 := weaken_η e3
    have b2' := abs_le_of_sub e2
    have m3 := abs_add_le (val (sh * z * q)) (val sl)
    have b3' := abs_le_of_sub e3
    have p4 : |val ch * val sn| ≤ |val sn| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h.bc
    have e4 := rn_6 (v := val ch * val sn) (by linarith only [p4, bsn])
    rw [← mul_val g4] at e4
    have b4' := abs_le_of_sub e4
    have m5 := abs_add_le (val (ch * sn)) (val (sh * z * q + sl))
    have e5 := rn_6 (v := val (ch * sn) + val (sh * z * q + sl)) (by
      linarith only [m5, b4', p4, bsn, b3', m3, b2', c2, hsS, hsl, hbS])
    rw [← add_val g5] at e5
    have hCc : |val ch - C| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 60 := by
      have a := abs_sub (val ch + val cl - C) (val cl)
      rw [show val ch + val cl - C - val cl = val ch - C by ring] at a
      linarith only [a, hcl, tC]
    have a1 := pm hCc (show |val sn| ≤ |ρ| + 3 / 10 ^ 18 by linarith only [bsn', hsρ, hρ])
    have a2 : |C * (val sn - Real.sin ρ)| ≤ 2603 / 10 ^ 21 + 2755 / 10 ^ 20 * |ρ| := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h.bC).trans ea
    have hSc : |(val sh - S) * (Real.cos ρ - 1)| ≤ 24 / 10 ^ 21 * |S| := by
      have hc1 : |Real.cos ρ - 1| ≤ 1 / 10 ^ 4 := by
        have h2 : ρ ^ 2 ≤ 16 / 10 ^ 5 := by
          rw [← sq_abs, sq]
          exact (mul_le_mul hρ hρ (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have := Real.one_sub_sq_div_two_le_cos (x := ρ)
        rw [abs_le]; constructor <;> linarith only [this, h2, Real.cos_le_one ρ]
      have := pm l1 hc1; linarith only [this, hS0]
    generalize val (ch * sn + (sh * z * q + sl)) = M at *
    generalize val (sh * z * q + sl) = w at *
    generalize val (sh * z * q) = w2 at *
    generalize val (ch * sn) = w4 at *
    have e : val sh + M - (S * Real.cos ρ + C * Real.sin ρ) =
        ((M - (w4 + w)) + (w4 - val ch * val sn) + (w - (w2 + val sl)) + (w2 - val (sh * z) * val q)) +
          ((val (sh * z) * val q - val sh * (Real.cos ρ - 1)) + (val sh + val sl - S) +
            (val sh - S) * (Real.cos ρ - 1)) +
          ((val ch - C) * val sn + C * (val sn - Real.sin ρ)) := by ring
    rw [e]; refine (abs_add_three _ _ _).trans ?_
    have u1 := abs_add4 (M - (w4 + w)) (w4 - val ch * val sn) (w - (w2 + val sl)) (w2 - val (sh * z) * val q)
    have u2 := abs_add_three (val (sh * z) * val q - val sh * (Real.cos ρ - 1)) (val sh + val sl - S)
      ((val sh - S) * (Real.cos ρ - 1))
    have u3 := abs_add_le ((val ch - C) * val sn) (C * (val sn - Real.sin ρ))
    clear e
    linarith only [u1, u2, u3, e5, e4, e3, e2, m3, b2', c1, c2, tS, a1, a2, hSc, hsS, hsl, hS0, ha]

/-- The last rounding, against the 4 ulps. -/
private theorem shn2_end {v Y R S : ℝ} (hl : 122 / 10000 ≤ |Y|) (hYS : |S| ≤ 2011 / 1000 * |Y|)
    (hR : R ≤ 12273 / 1000000) (hR' : |Y| < 1 / 2 ^ 6 → 15624 / 10 ^ 6 ≤ |Y| → R ≤ 9 / 1000)
    (e : |v - Y| ≤ 434 / 10 ^ 20 + 840 / 10 ^ 19 * R + 1 / 10 ^ 18 * |S|) :
    |Model.roundAt fmt v - Y| ≤ 2 ^ (2 : ℤ) * ulp Y := by
  have t := abs_add_le (Model.roundAt fmt v - v) (v - Y)
  rw [sub_add_sub_cancel] at t
  have e1 := weaken_η (roundAt_err v)
  have b := abs_le_of_sub e
  have b' : |v| - |Y| ≤ |v - Y| := abs_sub_abs_le_abs_sub v Y
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  have u7 : 1 / 2 ^ 59 ≤ ulp Y := by
    have := ulp_ge_pow (v := Y) (E := -7) (by norm_num; linarith only [hl])
    norm_num at this ⊢; exact this
  by_cases hv : |v| ≤ 1 / 2 ^ 6
  · by_cases hY : |Y| ≤ 1 / 32
    · linarith only [t, rn_6 hv, e, u7, hR, hYS, hY]
    · rw [not_le] at hY; linarith only [hY, abs_sub_abs_le_abs_sub Y v, abs_sub_comm Y v, e, hv, hR, hYS, abs_nonneg Y,
        ulp_ge Y, t, rn_6 hv, half_ulp64 Y]
  · rw [not_le] at hv
    by_cases hY : |Y| < 1 / 2 ^ 6
    · have := hR' hY (by linarith only [b, hv, hR, hYS, hY])
      linarith only [t, e1, b, e, u7, this, hYS, hY]
    · rw [not_lt] at hY
      have u6 : 1 / 2 ^ 58 ≤ ulp Y := by
        have := ulp_ge_pow (v := Y) (E := -6) (by norm_num at hY ⊢; exact hY)
        norm_num at this ⊢; exact this
      linarith only [t, e1, b, e, u6, half_ulp64 Y, hR, hYS, hY]

/-- **The kernel is within 4 ulps.** -/
theorem shn2Ker_ok {T : D1Tab} (hT : ShTab T) : ShnKerOK (shn2Ker T.ws) 2 := fun {i kf rh K k ρ} h hY => by
  have R := sh_row hT h.idx
  have h1 := Real.sin_sq_add_cos_sq (K * Real.pi / 128)
  rw [sq, sq] at h1
  obtain ⟨hp, hq⟩ := shn2P_ok h
  obtain ⟨g1, g2⟩ := sh_rel K h.hρ
  have g3 := h.rel.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)) (by positivity))
  obtain ⟨f, hc⟩ := shn2Row_spec R h1 h.bρ hp hq
  have hr := shn_rows K
  rw [Real.sin_add] at hY g1 g2 g3 ⊢
  refine ⟨f, ?_⟩
  rcases hc with ⟨-, e⟩ | ⟨h0, v, hv, e⟩
  · refine ulp_of_rel64 (E := 4 / 2 ^ 53) (e.trans ?_) (by norm_num)
    linarith only [g1, g3, hY]
  · change |val (shn2Row _ _ _ _ _ _) - _| ≤ _
    rw [hv]
    refine shn2_end (R.large h0 h.bρ) g2 h.bρ (fun a b => ?_) e
    refine shn2_rho h1 R.bC h.bρ hp.hs ?_ hr a b
    obtain ⟨l1, -⟩ := R.lead
    have := abs_le_of_sub l1
    linarith only [this, h0, abs_nonneg (Real.sin (K * Real.pi / 128))]

end Mathri.Sin
