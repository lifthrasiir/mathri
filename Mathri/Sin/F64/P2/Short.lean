/-
The fast kernel of the binary64 `sin` and `cos` within 4 ulps, for the shell of `Mathri.Sin.F64.Short`:

    r = fma(k, -P2, rh);  z = r·r
    sn = fma(r·z, fma(z, S5, S3), fma(k, -P3, r))
    q = fma(z, fma(z, C6, C4), -1/2)
    y = s + fma(c, sn, fma(s·z, q, sl))

Four roundings reach the result whole: of `r`, `sn`, the `fma` by `c` and the last sum. In a row
with `sin a ≠ 0`, `|sin x| ≥ 0.0121` while the first three are of values below `2^-6`, so each errs by at most
`2^-60 = 0.65·2^-53·0.0121`; where `sin a = 0` the last two are exact.
-/
module

public import Mathri.Sin.F64.ShortHigh
public import Mathri.Sin.F64.ShortRow
import Mathri.Sin.F64.CR.QuickReal
import Mathri.Sin.F64.ShortLow
import Mathri.Sin.F64.P9.Kernel
import Mathri.Sin.F64.Core
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `(sn, z, q)`. -/
def sh2P (kf rh : Binary64) : Binary64 × Binary64 × Binary64 :=
  let r := shR1 kf rh
  let z := r * r
  (ExecFloat.Binary.fma (r * z) (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wsS5)
      (ExecFloat.Binary.ofNatBits wsS3)) (shR2 kf r), z,
    ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wqC6)
      (ExecFloat.Binary.ofNatBits wqC4)) (ExecFloat.Binary.ofNatBits wNH))

/-- One row. -/
def sh2Row (s sl c sn z q : Binary64) : Binary64 :=
  s + ExecFloat.Binary.fma c sn (ExecFloat.Binary.fma (s * z) q sl)

/-- The kernel. -/
def sh2Ker (ws : List (BitVec 64)) (i : BitVec 32) (kf rh : Binary64) : Binary64 :=
  sh2Row (shWord ws i 0#32) (shWord ws i 1#32) (shWord ws i 2#32) (sh2P kf rh).1 (sh2P kf rh).2.1
    (sh2P kf rh).2.2

def sh2KerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Row i mod 256: s + sl ~ sin a and c ~ cos a, a = i*pi/128.") <|
  .let_ "j" (.shl (v# 2) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  -- r: [r, c, sl, s, j, rh, kf, i]
  (.note (.rem "r = rh - kf*P2 for the higher terms; sn ~ sin r takes kf*P3 too, and q ~ (cos r - 1)/r^2.") <|
   .let_ "r" (.fma64 (v# 5) (.f64 wNP2) (v# 4))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  (.let_ "sn" (.fma64 (.mul64 (v# 1) (v# 0)) (.fma64 (v# 0) (.f64 wsS5) (.f64 wsS3))
    (.fma64 (v# 7) (.f64 wNP3) (v# 1)))
  -- q: [q, sn, z, r, c, sl, s, …]
  (.let_ "q" (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wqC6) (.f64 wqC4)) (.f64 wNH))
    (.add64 (v# 6) (.fma64 (v# 4) (v# 1) (.fma64 (.mul64 (v# 6) (v# 2)) (v# 0) (v# 5)))))))))))

theorem sh2KerIR_eval (ws : List (BitVec 64)) : D1KerIR (sh2KerIR ws) (sh2Ker ws) := by
  intro Γ i kf rh ρ
  simp only [sh2KerIR, Exp.evalP, Env.get, sh2Ker, sh2P, sh2Row, shWord, shR1, shR2, BitVec.add_zero]

/-! ## The polynomials -/

/-- What a row asks of `(sn, z, q)`: `sn` against `sin ρ`, relatively and absolutely, and the cosine term
for every factor `s`. -/
structure Sh2OK (sn z q : Binary64) (ρ : ℝ) : Prop where
  fs : Fin64 sn
  fz : Fin64 z
  fq : Fin64 q
  bz : |val z| ≤ 1
  bq : |val q| ≤ 1
  er : |val sn - Real.sin ρ| ≤ 363 / 10 ^ 18 * |ρ| + 3 / 10 ^ 38
  ea : |val sn - Real.sin ρ| ≤ 2076 / 10 ^ 21
  hc : ∀ s sz : ℝ, |sz - s * val z| ≤ 1 / 9007199254740992 * |s * val z| + 1 / 2 ^ 200 →
    |sz * val q - s * (Real.cos ρ - 1)| ≤ 5 / 10 ^ 20 * |s| + 1 / 2 ^ 200 ∧
      |sz * val q| ≤ 76 / 10 ^ 6 * |s| + 1 / 2 ^ 200

theorem shQ_vals :
    (Fin64 (ExecFloat.Binary.ofNatBits wqC4 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wqC4 : Binary64) = (qkC4 : ℝ) ∧
      |val (ExecFloat.Binary.ofNatBits wqC4 : Binary64)| ≤ 1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wqC6 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wqC6 : Binary64) = (qkC6 : ℝ) ∧
      |val (ExecFloat.Binary.ofNatBits wqC6 : Binary64)| ≤ 1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wNH : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 ∧
      |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wsS3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wsS3 : Binary64) = (shS3 : ℝ) ∧
      |val (ExecFloat.Binary.ofNatBits wsS3 : Binary64)| ≤ 1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wsS5 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wsS5 : Binary64) = (shS5 : ℝ) ∧
      |val (ExecFloat.Binary.ofNatBits wsS5 : Binary64)| ≤ 1) := by
  obtain ⟨⟨f4, v4⟩, ⟨f6, v6⟩⟩ := qk_coeffs
  obtain ⟨-, -, -, -, ⟨fN, vN⟩⟩ := d1PHF_consts
  obtain ⟨⟨f3, v3⟩, ⟨f5, v5⟩⟩ := shS_vals
  refine ⟨⟨f4, v4, ?_⟩, ⟨f6, v6, ?_⟩, ⟨fN, by rw [vN]; norm_num, by rw [vN]; norm_num⟩, ⟨f3, v3, ?_⟩, ⟨f5, v5, ?_⟩⟩
  · rw [v4]; unfold qkC4; push_cast; norm_num [abs_le]
  · rw [v6]; unfold qkC6; push_cast; norm_num [abs_le]
  · rw [v3]; unfold shS3; push_cast; norm_num [abs_le]
  · rw [v5]; unfold shS5; push_cast; norm_num [abs_le]

theorem sh2P_ok {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    Sh2OK (sh2P kf rh).1 (sh2P kf rh).2.1 (sh2P kf rh).2.2 ρ := by
  obtain ⟨⟨f4, v4, b4⟩, ⟨f6, v6, b6⟩, ⟨fN, vN, bN⟩, ⟨f3, v3, b3⟩, ⟨f5, v5, b5⟩⟩ := shQ_vals
  have hρ := h.bρ
  have ha := abs_nonneg ρ
  obtain ⟨f1, -⟩ := h.r1
  have e1 := h.r1_err
  have hr : ShNear (val (shR1 kf rh)) ρ := by unfold ShNear; linarith only [e1, ha]
  obtain ⟨f2, a, b, had, hva, hvb, hbd, hbr⟩ := h.r2
  have e2 := h.r2_err
  have b1 : |val (shR1 kf rh)| ≤ 1 := by have := abs_le_of_sub e1; linarith only [this, hρ]
  have b2 : |val (shR2 kf (shR1 kf rh))| ≤ 12274 / 10 ^ 6 := by
    have := abs_le_of_sub e2; linarith only [this, hρ]
  obtain ⟨fz, ez, bz⟩ := rn_mul f1 f1 b1 b1 (by norm_num)
  obtain ⟨g3, e3, c3⟩ := rn_mul f1 fz b1 bz (by norm_num)
  obtain ⟨gp, ep, cp⟩ := rn_fma fz f5 f3 bz b5 b3 (by norm_num)
  obtain ⟨gs, es, -⟩ := rn_fma g3 gp f2 c3 cp (b2.trans (show _ ≤ (1 : ℝ) by norm_num)) (by norm_num)
  obtain ⟨gc, ec, cc⟩ := rn_fma fz f6 f4 bz b6 b4 (by norm_num)
  obtain ⟨gq, eq, -⟩ := rn_fma fz gc fN bz cc bN (by norm_num)
  replace ez := weaken_η ez; replace e3 := weaken_η e3
  rw [v5, v3] at ep; rw [v6, v4] at ec; rw [vN] at eq
  obtain ⟨hs, hsb⟩ := shHi_sin hρ hr ez e3 (weaken_21 ep)
  have hc : ∀ s sz : ℝ, _ → _ := fun s sz he =>
    shHi_cos (s := s) (sz := sz) hρ hr ez e3 (weaken_21 ec) (weaken_21 eq) he
  have hsn : |val (sh2P kf rh).1 - (val (shR1 kf rh * (shR1 kf rh * shR1 kf rh)) * val (ExecFloat.Binary.fma
      (shR1 kf rh * shR1 kf rh) (ExecFloat.Binary.ofNatBits wsS5) (ExecFloat.Binary.ofNatBits wsS3)) +
      val (shR2 kf (shR1 kf rh)))| ≤ 1 / 2 ^ 60 := by
    change |val (ExecFloat.Binary.fma _ _ _) - _| ≤ _
    rw [fma_val gs]
    refine rn_6 ((abs_add_le _ _).trans ?_)
    linarith only [hsb, b2, hρ]
  have hz1 : |val (shR1 kf rh * shR1 kf rh)| ≤ 1 := by
    have := pm (abs_le_of_sub e1) (abs_le_of_sub e1)
    have h4 : (|ρ| + (1 / 9007199254740992 * |ρ| + 1001 / 1000 * (101 / 10 ^ 29))) ≤ 1 / 80 := by
      linarith only [hρ]
    have h5 := mul_le_mul h4 h4 (by positivity) (by norm_num)
    have := abs_le_of_sub ez
    linarith only [this, h5, ‹|val (shR1 kf rh) * val (shR1 kf rh)| ≤ _›]
  refine ⟨gs, fz, gq, hz1, ?_, ?_, ?_, hc⟩
  · obtain ⟨-, hq⟩ := hc 1 (Model.roundAt fmt (1 * val (shR1 kf rh * shR1 kf rh))) (weaken_η (roundAt_err _))
    change |val (ExecFloat.Binary.fma _ _ _)| ≤ 1
    have cc' : |val (ExecFloat.Binary.fma (shR1 kf rh * shR1 kf rh) (ExecFloat.Binary.ofNatBits wqC6)
        (ExecFloat.Binary.ofNatBits wqC4))| ≤ 1 / 2 := by
      have k4 : |(qkC4 : ℝ)| ≤ 1 / 10 := by unfold qkC4; push_cast; norm_num [abs_le]
      have k6 : |(qkC6 : ℝ)| ≤ 1 / 10 := by unfold qkC6; push_cast; norm_num [abs_le]
      have m := pm hz1 k6
      have m2 := abs_add_le (val (shR1 kf rh * shR1 kf rh) * (qkC6 : ℝ)) qkC4
      have := abs_le_of_sub (weaken_η ec)
      linarith only [this, m, m2, k4]
    have m := pm hz1 cc'
    have m2 := abs_add_le (val (shR1 kf rh * shR1 kf rh) * val (ExecFloat.Binary.fma
      (shR1 kf rh * shR1 kf rh) (ExecFloat.Binary.ofNatBits wqC6) (ExecFloat.Binary.ofNatBits wqC4))) (-1 / 2)
    have := abs_le_of_sub (weaken_η eq)
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num [abs_of_neg]] at m2
    have hz2 : |val (shR1 kf rh * shR1 kf rh)| ≤ 1 / 6000 := by
      have := pm (abs_le_of_sub e1) (abs_le_of_sub e1)
      have h4 : (|ρ| + (1 / 9007199254740992 * |ρ| + 1001 / 1000 * (101 / 10 ^ 29))) ≤ 12274 / 10 ^ 6 := by
        linarith only [hρ]
      have h5 := mul_le_mul h4 h4 (by positivity) (by norm_num)
      have := abs_le_of_sub ez
      linarith only [this, h5, ‹|val (shR1 kf rh) * val (shR1 kf rh)| ≤ _›]
    have m := pm hz2 cc'
    linarith only [this, m, m2]
  · -- relatively
    replace es := weaken_η es
    change |val (sh2P kf rh).1 - _| ≤ _ at es
    have m := abs_add_le (val (shR1 kf rh * (shR1 kf rh * shR1 kf rh)) * val (ExecFloat.Binary.fma
      (shR1 kf rh * shR1 kf rh) (ExecFloat.Binary.ofNatBits wsS5) (ExecFloat.Binary.ofNatBits wsS3)))
      (val (shR2 kf (shR1 kf rh)))
    generalize val (shR1 kf rh * (shR1 kf rh * shR1 kf rh)) * val (ExecFloat.Binary.fma
      (shR1 kf rh * shR1 kf rh) (ExecFloat.Binary.ofNatBits wsS5) (ExecFloat.Binary.ofNatBits wsS3)) = T at *
    have b2' := abs_le_of_sub e2
    rw [show val (sh2P kf rh).1 - Real.sin ρ = (val (sh2P kf rh).1 - (T + val (shR2 kf (shR1 kf rh)))) +
      (T - (Real.sin ρ - ρ)) + (val (shR2 kf (shR1 kf rh)) - ρ) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [es, m, hs, hsb, b2', e2, ha]
  · -- absolutely
    have hra : |Model.roundAt fmt a - a| ≤ 1 / 2 ^ 60 := rn_6 (by
      have := abs_le_of_sub had; linarith only [this, hρ])
    have e3 : |val (shR2 kf (shR1 kf rh)) - ρ| ≤ 1 / 2 ^ 60 + 1 / 2 ^ 88 := by
      rw [hvb, show Model.roundAt fmt b - ρ = (Model.roundAt fmt b - b) +
        (b - (ρ + (Model.roundAt fmt a - a))) + (Model.roundAt fmt a - a) by ring]
      refine (abs_add_three _ _ _).trans ?_
      linarith only [hbr, hbd, hra]
    generalize val (shR1 kf rh * (shR1 kf rh * shR1 kf rh)) * val (ExecFloat.Binary.fma
      (shR1 kf rh * shR1 kf rh) (ExecFloat.Binary.ofNatBits wsS5) (ExecFloat.Binary.ofNatBits wsS3)) = T at *
    rw [show val (sh2P kf rh).1 - Real.sin ρ = (val (sh2P kf rh).1 - (T + val (shR2 kf (shR1 kf rh)))) +
      (T - (Real.sin ρ - ρ)) + (val (shR2 kf (shR1 kf rh)) - ρ) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hsn, hs, e3, hρ]

/-! ## A row -/

/-- A row with `sin a = 0`: `S = 0`, and `C` is the table's `±1` exactly. -/
theorem ShRow.zero {sh sl ch cl : Binary64} {S C : ℝ} (h : ShRow sh sl ch cl S C)
    (h1 : S * S + C * C = 1) (h0 : val sh = 0 ∧ val sl = 0 ∧ |val ch| = 1 ∧ val cl = 0) :
    S = 0 ∧ C = val ch := by
  obtain ⟨a0, a1, a2, a3⟩ := h0
  have hS := h.tS
  rw [a0, a1, add_zero, zero_sub, abs_neg] at hS
  have hS0 : S = 0 := abs_eq_zero.1 (le_antisymm (by linarith only [hS, abs_nonneg S]) (abs_nonneg S))
  refine ⟨hS0, ?_⟩
  have hC := h.tCa
  rw [a3, add_zero] at hC
  rw [hS0, mul_zero, zero_add] at h1
  rcases mul_self_eq_one_iff.1 h1 with hc | hc <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 a2 with hv | hv <;> rw [hc, hv] at hC ⊢ <;>
    norm_num at hC

/-- A row with `sin a ≠ 0` has `|S| ≥ 0.02453`, and `|S·cos ρ + C·sin ρ| ≥ 0.0122`. -/
theorem ShRow.large {sh sl ch cl : Binary64} {S C ρ : ℝ} (h : ShRow sh sl ch cl S C)
    (h0 : 2454 / 100000 ≤ |val sh|) (hρ : |ρ| ≤ 12273 / 1000000) :
    122 / 10000 ≤ |S * Real.cos ρ + C * Real.sin ρ| := by
  obtain ⟨l1, -⟩ := h.lead
  have hS : 2453 / 100000 ≤ |S| := by
    have := abs_le_of_sub l1; linarith only [this, h0, abs_nonneg S]
  have hc := Real.one_sub_sq_div_two_le_cos (x := ρ)
  have h2 : ρ ^ 2 ≤ 16 / 10 ^ 5 := by
    rw [← sq_abs, sq]
    exact (mul_le_mul hρ hρ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 : |C * Real.sin ρ| ≤ 12273 / 1000000 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.bC).trans (Real.abs_sin_le_abs.trans hρ)
  have h4 : 9999 / 10000 * |S| ≤ |S * Real.cos ρ| := by
    rw [abs_mul, abs_of_pos (show 0 < Real.cos ρ by linarith only [hc, h2]), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc, h2]) (abs_nonneg S)
  have h5 := abs_sub_abs_le_abs_sub (S * Real.cos ρ) (-(C * Real.sin ρ))
  rw [abs_neg, sub_neg_eq_add] at h5
  linarith only [h3, h4, h5, hS]

/-- **A row**, against `Y = S·cos ρ + C·sin ρ`: relatively where `S = 0`; otherwise `y = RN(v)` with `v`
within `3.64e-18 + 0.96e-18·|S|` of `Y`. -/
theorem sh2Row_spec {sh sl ch cl sn z q : Binary64} {S C ρ : ℝ} (h : ShRow sh sl ch cl S C)
    (h1 : S * S + C * C = 1) (hρ : |ρ| ≤ 12273 / 1000000) (hp : Sh2OK sn z q ρ) :
    Fin64 (sh2Row sh sl ch sn z q) ∧
      ((S = 0 ∧ |val (sh2Row sh sl ch sn z q) - (S * Real.cos ρ + C * Real.sin ρ)| ≤
          363 / 10 ^ 18 * |ρ| + 3 / 10 ^ 38) ∨
        (122 / 10000 ≤ |S * Real.cos ρ + C * Real.sin ρ| ∧
          ∃ v, val (sh2Row sh sl ch sn z q) = Model.roundAt fmt v ∧
            |v - (S * Real.cos ρ + C * Real.sin ρ)| ≤ 364 / 10 ^ 20 + 96 / 10 ^ 20 * |S|)) := by
  obtain ⟨fs, fz, fq, bz, bq, er, ea, hc⟩ := hp
  have ha := abs_nonneg ρ
  have hsρ : |Real.sin ρ| ≤ |ρ| := Real.abs_sin_le_abs
  have bsn : |val sn| ≤ 12274 / 10 ^ 6 := by have := abs_le_of_sub ea; linarith only [this, hsρ, hρ]
  have bsl : |val sl| ≤ 1 := h.bsl.trans (by norm_num)
  obtain ⟨g1, e1, b1⟩ := rn_mul h.f0 fz h.bs bz (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rn_fma g1 fq h.f1 b1 bq bsl (by norm_num)
  obtain ⟨g3, e3, b3⟩ := rn_fma h.f2 fs g2 h.bc (bsn.trans (show _ ≤ (1 : ℝ) by norm_num)) b2 (by norm_num)
  obtain ⟨g4, -, -⟩ := rn_add h.f0 g3 h.bs b3 (by norm_num)
  refine ⟨g4, ?_⟩
  unfold sh2Row
  obtain ⟨c1, c2⟩ := hc _ _ (weaken_η e1)
  rcases h.pS with h0 | h0
  · -- `S = 0`: the row only multiplies `sn` by `±1`
    left
    obtain ⟨hS, hC⟩ := h.zero h1 h0
    obtain ⟨a0, a1, a2, -⟩ := h0
    refine ⟨hS, ?_⟩
    have gz : OnGrid 0 := by simpa using onGrid_int 0 (by norm_num)
    have v1 : val (sh * z) = 0 := by
      rw [mul_exact g1 (by rw [a0, zero_mul]; exact gz), a0, zero_mul]
    have v2 : val (ExecFloat.Binary.fma (sh * z) q sl) = 0 := by
      rw [fma_exact g2 (by rw [v1, a1, zero_mul, add_zero]; exact gz), v1, a1, zero_mul, add_zero]
    have gp : OnGrid (val ch * val sn) := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 a2 with hv | hv
      · rw [hv, one_mul]; exact onGrid_val fs
      · rw [hv, neg_one_mul, ← val_neg fs]; exact onGrid_val (neg_fin fs)
    have v3 : val (ExecFloat.Binary.fma ch sn (ExecFloat.Binary.fma (sh * z) q sl)) = val ch * val sn := by
      rw [fma_exact g3 (by rw [v2, add_zero]; exact gp), v2, add_zero]
    rw [add_exact g4 (by rw [a0, v3, zero_add]; exact gp), a0, v3, hS, hC,
      show 0 + val ch * val sn - (0 * Real.cos ρ + val ch * Real.sin ρ) = val ch * (val sn - Real.sin ρ) by
        ring, abs_mul, a2, one_mul]
    exact er
  · right
    refine ⟨h.large h0 hρ, _, add_val g4, ?_⟩
    obtain ⟨l1, -⟩ := h.lead
    have hS0 := abs_nonneg S
    have bs := abs_le_of_sub l1
    have hsS : |val sh| ≤ 1001 / 1000 * |S| := by linarith only [bs, hS0]
    replace e2 := weaken_η e2
    have m2 := abs_add_le (val (sh * z) * val q) (val sl)
    have hsl := h.bsl
    have tC := h.tCa
    have tS := h.tS
    have hcl := h.bcl
    have hCc : |val ch - C| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 60 := by
      have a := abs_sub (val ch + val cl - C) (val cl)
      rw [show val ch + val cl - C - val cl = val ch - C by ring] at a
      linarith only [a, hcl, tC]
    have a1 := pm hCc bsn
    have a2 : |C * (val sn - Real.sin ρ)| ≤ 2076 / 10 ^ 21 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h.bC).trans ea
    have b2' := abs_le_of_sub e2
    have hSc : |(val sh - S) * (Real.cos ρ - 1)| ≤ 24 / 10 ^ 21 * |S| := by
      have hc1 : |Real.cos ρ - 1| ≤ 1 / 10 ^ 4 := by
        have h2 : ρ ^ 2 ≤ 16 / 10 ^ 5 := by
          rw [← sq_abs, sq]
          exact (mul_le_mul hρ hρ (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have := Real.one_sub_sq_div_two_le_cos (x := ρ)
        rw [abs_le]; constructor <;> linarith only [this, h2, Real.cos_le_one ρ]
      have := pm l1 hc1; linarith only [this, hS0]
    have hm : |val ch * val sn + val (ExecFloat.Binary.fma (sh * z) q sl)| ≤ 1 / 2 ^ 6 := by
      have p : |val ch * val sn| ≤ 12274 / 10 ^ 6 := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h.bc).trans bsn
      have := abs_add_le (val ch * val sn) (val (ExecFloat.Binary.fma (sh * z) q sl))
      linarith only [this, p, b2', m2, c2, hsS, h.bS, hsl]
    have e3' := rn_6 hm
    rw [← fma_val g3] at e3'
    generalize val (ExecFloat.Binary.fma ch sn (ExecFloat.Binary.fma (sh * z) q sl)) = M at *
    generalize val (ExecFloat.Binary.fma (sh * z) q sl) = w at *
    have e : val sh + M - (S * Real.cos ρ + C * Real.sin ρ) =
        (M - (val ch * val sn + w)) + (w - (val (sh * z) * val q + val sl)) +
          (val (sh * z) * val q - val sh * (Real.cos ρ - 1)) + (val sh + val sl - S) +
          ((val sh - S) * (Real.cos ρ - 1) + (val ch - C) * val sn + C * (val sn - Real.sin ρ)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have u1 := abs_add4 (M - (val ch * val sn + w)) (w - (val (sh * z) * val q + val sl))
      (val (sh * z) * val q - val sh * (Real.cos ρ - 1)) (val sh + val sl - S)
    have u2 := abs_add_three ((val sh - S) * (Real.cos ρ - 1)) ((val ch - C) * val sn) (C * (val sn - Real.sin ρ))
    linarith only [u1, u2, e3', e2, c1, c2, m2, tS, a1, a2, hSc, hsS, hsl, hS0]

/-- **The kernel is within 4 ulps.** -/
theorem sh2Ker_ok {T : D1Tab} (hT : ShTab T) :
    ShKerOK (sh2Ker T.ws) 2 := fun {i kf rh K k ρ} h hY => by
  obtain ⟨g1, g2⟩ := sh_rel K h.hρ
  obtain ⟨f, hc⟩ := sh2Row_spec (sh_row hT h.idx) (by
    have := Real.sin_sq_add_cos_sq (K * Real.pi / 128); rw [sq, sq] at this; exact this) h.bρ (sh2P_ok h)
  rw [← Real.sin_add] at hc
  refine ⟨f, ulp_of_rel64 (E := 4 / 2 ^ 53) ?_ (by norm_num)⟩
  have h0 := abs_nonneg (Real.sin (K * Real.pi / 128 + ρ))
  rcases hc with ⟨-, e⟩ | ⟨hl, v, hv, e⟩
  · refine e.trans ?_; linarith only [g1, hY]
  · change |val (sh2Row _ _ _ _ _ _) - _| ≤ _
    have e1 := weaken_η (roundAt_err v)
    have e2 := abs_le_of_sub e
    rw [hv, show Model.roundAt fmt v - Real.sin (K * Real.pi / 128 + ρ) = (Model.roundAt fmt v - v) +
      (v - Real.sin (K * Real.pi / 128 + ρ)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e, e1, e2, g2, hl]

end Mathri.Sin
