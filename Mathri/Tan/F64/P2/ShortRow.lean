/-
The kernel of the binary64 `tan` within 4 ulps for the shell of `Mathri.Sin.F64.Short`: the quotient of the rows
`(s, sl, c)` and `(c, cl, -s)` on one set of polynomials,

    r = fma(k, -P2, rh);  z = r·r;  sn = fma(r·z, fma(z, S5, S3), -k·P3)
    q = fma(z, fma(z, C6, C4), -1/2)
    row(s, sl, c) = s + fma(c, r, fma(c, sn, fma(s·z, q, sl)))

A row has three roundings of the size of the result: `r`, the `fma` by `c·r`, the last sum
(`sh2tRow_spec`). `Mathri.Tan.F64.P2.Short` divides two.
-/
module

public import Mathri.Sin.F64.P2.Short
import Mathri.Sin.F64.CR.QuickReal
import Mathri.Sin.F64.ShortLow
import Mathri.Sin.F64.Core
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `(r, sn, z, q)`. -/
def sh2tP (kf rh : Binary64) : Binary64 × Binary64 × Binary64 × Binary64 :=
  let r := shR1 kf rh
  let z := r * r
  (r, ExecFloat.Binary.fma (r * z) (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wsS5)
      (ExecFloat.Binary.ofNatBits wsS3)) (kf * ExecFloat.Binary.ofNatBits wNP3), z,
    ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wqC6)
      (ExecFloat.Binary.ofNatBits wqC4)) (ExecFloat.Binary.ofNatBits wNH))

/-- One row. -/
def sh2tRow (s sl c r sn z q : Binary64) : Binary64 :=
  s + ExecFloat.Binary.fma c r (ExecFloat.Binary.fma c sn (ExecFloat.Binary.fma (s * z) q sl))

/-- The kernel. -/
def sh2Tan (ws : List (BitVec 64)) (i : BitVec 32) (kf rh : Binary64) : Binary64 :=
  sh2tRow (shWord ws i 0#32) (shWord ws i 1#32) (shWord ws i 2#32) (sh2tP kf rh).1 (sh2tP kf rh).2.1
      (sh2tP kf rh).2.2.1 (sh2tP kf rh).2.2.2 /
    sh2tRow (shWord ws i 2#32) (shWord ws i 3#32) (-shWord ws i 0#32) (sh2tP kf rh).1 (sh2tP kf rh).2.1
      (sh2tP kf rh).2.2.1 (sh2tP kf rh).2.2.2

def sh2TanIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Row i mod 256: s + sl ~ sin a and c + cl ~ cos a, a = i*pi/128.") <|
  .let_ "j" (.shl (v# 2) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  -- r: [r, cl, c, sl, s, j, rh, kf, i]
  (.note (.rem "r = rh - kf*P2; r + sn ~ sin r, and q ~ (cos r - 1)/r^2.") <|
   .let_ "r" (.fma64 (v# 6) (.f64 wNP2) (v# 5))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  (.let_ "sn" (.fma64 (.mul64 (v# 1) (v# 0)) (.fma64 (v# 0) (.f64 wsS5) (.f64 wsS3))
    (.mul64 (v# 8) (.f64 wNP3)))
  -- q: [q, sn, z, r, cl, c, sl, s, …]
  (.let_ "q" (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wqC6) (.f64 wqC4)) (.f64 wNH))
    (.note (.rem "The row of sin over that of cos, (c, cl, -s).") <|
     .div64
      (.add64 (v# 7) (.fma64 (v# 5) (v# 3) (.fma64 (v# 5) (v# 1) (.fma64 (.mul64 (v# 7) (v# 2)) (v# 0) (v# 6)))))
      (.add64 (v# 5) (.fma64 (.neg64 (v# 7)) (v# 3) (.fma64 (.neg64 (v# 7)) (v# 1)
        (.fma64 (.mul64 (v# 5) (v# 2)) (v# 0) (v# 4))))))))))))))

theorem sh2TanIR_eval (ws : List (BitVec 64)) : D1KerIR (sh2TanIR ws) (sh2Tan ws) := by
  intro Γ i kf rh ρ
  simp only [sh2TanIR, Exp.evalP, Env.get, sh2Tan, sh2tP, sh2tRow, shWord, shR1, BitVec.add_zero]

/-! ## The polynomials -/

/-- What a row asks of `(r, sn, z, q)`: `r + sn` against `sin ρ`, relatively and absolutely. -/
structure Sh2tOK (r sn z q : Binary64) (ρ : ℝ) : Prop where
  fr : Fin64 r
  fs : Fin64 sn
  fz : Fin64 z
  fq : Fin64 q
  bz : |val z| ≤ 1
  bq : |val q| ≤ 1
  br : |val r| ≤ 1001 / 1000 * |ρ| + 2 / 10 ^ 27
  bs : |val sn| ≤ 253 / 10 ^ 7 * |ρ| + 2 / 10 ^ 27
  er : |val r + val sn - Real.sin ρ| ≤ 1386 / 10 ^ 19 * |ρ| + 3 / 10 ^ 38
  ea : |val r + val sn - Real.sin ρ| ≤ 1206 / 10 ^ 21
  hc : ∀ s sz : ℝ, |sz - s * val z| ≤ 1 / 9007199254740992 * |s * val z| + 1 / 2 ^ 200 →
    |sz * val q - s * (Real.cos ρ - 1)| ≤ 5 / 10 ^ 20 * |s| + 1 / 2 ^ 200 ∧
      |sz * val q| ≤ 76 / 10 ^ 6 * |s| + 1 / 2 ^ 200

theorem sh2tP_ok {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    Sh2tOK (sh2tP kf rh).1 (sh2tP kf rh).2.1 (sh2tP kf rh).2.2.1 (sh2tP kf rh).2.2.2 ρ := by
  obtain ⟨-, -, -, ⟨f3, v3, b3⟩, ⟨f5, v5, b5⟩⟩ := shQ_vals
  have H := sh2P_ok h
  have hρ := h.bρ
  have ha := abs_nonneg ρ
  obtain ⟨f1, a, had, hae, hva⟩ := h.r1
  have e1 := h.r1_err
  have hr : ShNear (val (shR1 kf rh)) ρ := by unfold ShNear; linarith only [e1, ha]
  have b1 : |val (shR1 kf rh)| ≤ 1 := by have := abs_le_of_sub e1; linarith only [this, hρ]
  obtain ⟨fN, vN⟩ := wNP3_val
  have hq3 : |(-qP3 : ℝ)| ≤ 23398 / 10 ^ 39 := by unfold qP3; push_cast; norm_num [abs_le]
  have bN : |val (ExecFloat.Binary.ofNatBits wNP3 : Binary64)| ≤ 1 := by
    rw [vN]; exact hq3.trans (by norm_num)
  have bk : |val kf| ≤ 42800000 := by rw [h.vk]; exact h.bk
  obtain ⟨fk, ek, ck⟩ := rn_mul h.fk fN bk bN (by norm_num)
  obtain ⟨fz, ez, bz⟩ := rn_mul f1 f1 b1 b1 (by norm_num)
  obtain ⟨g3, e3, c3⟩ := rn_mul f1 fz b1 bz (by norm_num)
  obtain ⟨gp, ep, cp⟩ := rn_fma fz f5 f3 bz b5 b3 (by norm_num)
  obtain ⟨gs, es, -⟩ := rn_fma g3 gp fk c3 cp ck (by norm_num)
  rw [v5, v3] at ep
  obtain ⟨hs, hsb⟩ := shHi_sin hρ hr (weaken_η ez) (weaken_η e3) (weaken_21 ep)
  replace ek := weaken_η ek; replace es := weaken_η es
  have bkP := pm h.bk hq3
  rw [h.vk, vN] at ek
  have bkP' := abs_le_of_sub ek
  have h3 := pm h.bk d1_P123
  -- `r + sn` errs by the rounding of `r` and little else
  have key : |val (sh2tP kf rh).1 + val (sh2tP kf rh).2.1 - Real.sin ρ| ≤
      |Model.roundAt fmt a - a| + 2755 / 10 ^ 20 * |ρ| + 2 / 10 ^ 38 := by
    change |val (shR1 kf rh) + val (ExecFloat.Binary.fma _ _ _) - Real.sin ρ| ≤ _
    have m := abs_add_le (val (shR1 kf rh * (shR1 kf rh * shR1 kf rh)) * val (ExecFloat.Binary.fma
      (shR1 kf rh * shR1 kf rh) (ExecFloat.Binary.ofNatBits wsS5) (ExecFloat.Binary.ofNatBits wsS3)))
      (val (kf * ExecFloat.Binary.ofNatBits wNP3))
    generalize val (shR1 kf rh * (shR1 kf rh * shR1 kf rh)) * val (ExecFloat.Binary.fma
      (shR1 kf rh * shR1 kf rh) (ExecFloat.Binary.ofNatBits wsS5) (ExecFloat.Binary.ofNatBits wsS3)) = T at *
    generalize val (ExecFloat.Binary.fma (shR1 kf rh * (shR1 kf rh * shR1 kf rh)) _ _) = s at *
    generalize val (kf * ExecFloat.Binary.ofNatBits wNP3) = l at *
    have e : val (shR1 kf rh) + s - Real.sin ρ = (Model.roundAt fmt a - a) + ((s - (T + l)) +
        (T - (Real.sin ρ - ρ)) + (l - k * -qP3) + k * (Real.pi / 128 - (qP1 + qP2 + qP3))) := by
      rw [hva]; linear_combination hae
    rw [e]; refine (abs_add_le _ _).trans ?_
    have u := abs_add4 (s - (T + l)) (T - (Real.sin ρ - ρ)) (l - k * -qP3)
      (k * (Real.pi / 128 - (qP1 + qP2 + qP3)))
    linarith only [u, es, m, hs, hsb, ek, bkP, bkP', h3, ha]
  refine ⟨f1, gs, H.fz, H.fq, H.bz, H.bq, ?_, ?_, ?_, ?_, H.hc⟩
  · change |val (shR1 kf rh)| ≤ _
    have := abs_le_of_sub e1; linarith only [this, ha]
  · change |val (ExecFloat.Binary.fma _ _ _)| ≤ _
    have m := abs_add_le (val (shR1 kf rh * (shR1 kf rh * shR1 kf rh)) * val (ExecFloat.Binary.fma
      (shR1 kf rh * shR1 kf rh) (ExecFloat.Binary.ofNatBits wsS5) (ExecFloat.Binary.ofNatBits wsS3)))
      (val (kf * ExecFloat.Binary.ofNatBits wNP3))
    have := abs_le_of_sub es
    linarith only [this, m, hsb, bkP, bkP', ha]
  · refine key.trans ?_
    have h1 := weaken_η (roundAt_err a)
    have h2 := abs_le_of_sub had
    linarith only [h1, h2, ha]
  · refine key.trans ?_
    have h1 := rn_6 (v := a) (by have := abs_le_of_sub had; linarith only [this, hρ])
    linarith only [h1, hρ]

/-! ## A row -/

/-- **A row**, against `Y = S·cos ρ + C·sin ρ`: relatively where `S = 0`; otherwise `y = RN(v)` with `v`
within `2.78e-18 + 0.97e-18·|S|` of `Y`. -/
theorem sh2tRow_spec {sh sl ch cl r sn z q : Binary64} {S C ρ : ℝ} (h : ShRow sh sl ch cl S C)
    (h1 : S * S + C * C = 1) (hρ : |ρ| ≤ 12273 / 1000000) (hp : Sh2tOK r sn z q ρ) :
    Fin64 (sh2tRow sh sl ch r sn z q) ∧
      ((S = 0 ∧ |val (sh2tRow sh sl ch r sn z q) - (S * Real.cos ρ + C * Real.sin ρ)| ≤
          2499 / 10 ^ 19 * |ρ| + 5 / 10 ^ 38) ∨
        (2453 / 100000 ≤ |S| ∧ 122 / 10000 ≤ |S * Real.cos ρ + C * Real.sin ρ| ∧
          ∃ v, val (sh2tRow sh sl ch r sn z q) = Model.roundAt fmt v ∧
            |v - (S * Real.cos ρ + C * Real.sin ρ)| ≤ 278 / 10 ^ 20 + 97 / 10 ^ 20 * |S|)) := by
  obtain ⟨fr, fs, fz, fq, bz, bq, br, bs, er, ea, hc⟩ := hp
  have ha := abs_nonneg ρ
  have br1 : |val r| ≤ 12286 / 10 ^ 6 := by linarith only [br, hρ]
  have bs1 : |val sn| ≤ 32 / 10 ^ 8 := by linarith only [bs, hρ]
  have bsl : |val sl| ≤ 1 := h.bsl.trans (by norm_num)
  obtain ⟨g1, e1, b1⟩ := rn_mul h.f0 fz h.bs bz (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rn_fma g1 fq h.f1 b1 bq bsl (by norm_num)
  obtain ⟨g3, e3, b3⟩ := rn_fma h.f2 fs g2 h.bc (bs1.trans (show _ ≤ (1 : ℝ) by norm_num)) b2 (by norm_num)
  obtain ⟨g4, e4, b4⟩ := rn_fma h.f2 fr g3 h.bc (br1.trans (show _ ≤ (1 : ℝ) by norm_num)) b3 (by norm_num)
  obtain ⟨g5, -, -⟩ := rn_add h.f0 g4 h.bs b4 (by norm_num)
  refine ⟨g5, ?_⟩
  unfold sh2tRow
  obtain ⟨c1, c2⟩ := hc _ _ (weaken_η e1)
  rcases h.pS with h0 | h0
  · left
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
    replace e4 := weaken_η e4
    rw [v3, ← mul_add] at e4
    rw [add_exact g5 (by rw [a0, zero_add]; exact onGrid_val g4), a0, zero_add]
    generalize val (ExecFloat.Binary.fma ch r _) = M at *
    have m : |val ch * (val r + val sn)| ≤ 1002 / 1000 * |ρ| + 5 / 10 ^ 27 := by
      rw [abs_mul, a2, one_mul]
      have := abs_add_le (val r) (val sn); linarith only [this, br, bs, ha]
    have t : |val ch * (val r + val sn - Real.sin ρ)| ≤ 1386 / 10 ^ 19 * |ρ| + 3 / 10 ^ 38 := by
      rw [abs_mul, a2, one_mul]; exact er
    rw [show M - (S * Real.cos ρ + C * Real.sin ρ) = (M - val ch * (val r + val sn)) +
      val ch * (val r + val sn - Real.sin ρ) by rw [hS, hC]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e4, m, t, ha]
  · right
    obtain ⟨l1, -⟩ := h.lead
    have hS0 := abs_nonneg S
    have bsS := abs_le_of_sub l1
    refine ⟨by linarith only [bsS, h0, hS0], h.large h0 hρ, _, add_val g5, ?_⟩
    have hsS : |val sh| ≤ 1001 / 1000 * |S| := by linarith only [bsS, hS0]
    have hsl := h.bsl
    have tC := h.tCa
    have tS := h.tS
    have hcl := h.bcl
    have hbS := h.bS
    replace e2 := weaken_η e2; replace e3 := weaken_η e3
    have m2 := abs_add_le (val (sh * z) * val q) (val sl)
    have p3 : |val ch * val sn| ≤ |val sn| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h.bc
    have p4 : |val ch * val r| ≤ |val r| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h.bc
    have m3 := abs_add_le (val ch * val sn) (val (ExecFloat.Binary.fma (sh * z) q sl))
    have q2 := abs_le_of_sub e2
    have q3 := abs_le_of_sub e3
    have hCc : |val ch - C| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 60 := by
      have a := abs_sub (val ch + val cl - C) (val cl)
      rw [show val ch + val cl - C - val cl = val ch - C by ring] at a
      linarith only [a, hcl, tC]
    have brs : |val r + val sn| ≤ 12287 / 10 ^ 6 := by
      have := abs_add_le (val r) (val sn); linarith only [this, br1, bs1]
    have a1 := pm hCc brs
    have a2 : |C * (val r + val sn - Real.sin ρ)| ≤ 1206 / 10 ^ 21 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h.bC).trans ea
    have hSc : |(val sh - S) * (Real.cos ρ - 1)| ≤ 24 / 10 ^ 21 * |S| := by
      have hc1 : |Real.cos ρ - 1| ≤ 1 / 10 ^ 4 := by
        have h2 : ρ ^ 2 ≤ 16 / 10 ^ 5 := by
          rw [← sq_abs, sq]
          exact (mul_le_mul hρ hρ (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have := Real.one_sub_sq_div_two_le_cos (x := ρ)
        rw [abs_le]; constructor <;> linarith only [this, h2, Real.cos_le_one ρ]
      have := pm l1 hc1; linarith only [this, hS0]
    have hm : |val ch * val r + val (ExecFloat.Binary.fma ch sn (ExecFloat.Binary.fma (sh * z) q sl))| ≤
        1 / 2 ^ 6 := by
      have := abs_add_le (val ch * val r) (val (ExecFloat.Binary.fma ch sn (ExecFloat.Binary.fma (sh * z) q sl)))
      linarith only [this, p4, q3, m3, p3, q2, m2, c2, hsS, hsl, br1, bs1, hbS]
    have e4' := rn_6 hm
    rw [← fma_val g4] at e4'
    generalize val (ExecFloat.Binary.fma ch r (ExecFloat.Binary.fma ch sn
      (ExecFloat.Binary.fma (sh * z) q sl))) = M at *
    generalize val (ExecFloat.Binary.fma ch sn (ExecFloat.Binary.fma (sh * z) q sl)) = w3 at *
    generalize val (ExecFloat.Binary.fma (sh * z) q sl) = w at *
    have e : val sh + M - (S * Real.cos ρ + C * Real.sin ρ) =
        ((M - (val ch * val r + w3)) + (w3 - (val ch * val sn + w)) + (w - (val (sh * z) * val q + val sl)) +
          (val (sh * z) * val q - val sh * (Real.cos ρ - 1))) + ((val sh + val sl - S) +
          (val sh - S) * (Real.cos ρ - 1) + (val ch - C) * (val r + val sn) +
            C * (val r + val sn - Real.sin ρ)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have u1 := abs_add4 (M - (val ch * val r + w3)) (w3 - (val ch * val sn + w))
      (w - (val (sh * z) * val q + val sl)) (val (sh * z) * val q - val sh * (Real.cos ρ - 1))
    have u2 := abs_add4 (val sh + val sl - S) ((val sh - S) * (Real.cos ρ - 1))
      ((val ch - C) * (val r + val sn)) (C * (val r + val sn - Real.sin ρ))
    linarith only [u1, u2, e4', e3, e2, m3, m2, q2, p3, bs1, c1, c2, tS, a1, a2, hSc, hsS, hsl, hS0]

end Mathri.Tan
