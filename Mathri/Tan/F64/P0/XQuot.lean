/-
The quotient of two double-doubles for the faithful binary64 `tan` with FMA on the FMA-free pair
kernels (`Mathri.NoFma.nfCRKP`): as `Mathri.Tan.nfTanQ`, with the residual `sh - q·ch` from one FMA
in place of the split product. With `sh + sl ≈ S` and `ch + cl ≈ C`, each within `41·2^-64`
relative, and `|sl|`, `|cl|` no larger than `2^-10` of `|S|`, `|C|`,

    q   = sh / ch
    t   = fma(-q, ch, sh)            ≈ sh - q·ch
    t2  = (t + sl) - q·cl            ≈ T = (sh + sl) - q·(ch + cl)
    ql  = t2 / (ch + cl)

gives `q + ql` within `2^-56·|S/C|` of `S/C` (`tqf_real`, `tqf_spec`).
-/
module

import Mathri.Tan.Quot
import Mathri.Tan.F64.P0.XQuotR
public import Mathri.Sin.F64.NoFma.Kernel

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.NoFma Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient with FMA as a binary64 program: `(q, ql)`. -/
def fmTanQ (sh sl ch cl : Binary64) : Binary64 × Binary64 :=
  let q := sh / ch
  let t := ExecFloat.Binary.fma (-q) ch sh
  let t2 := (t + sl) - q * cl
  (q, t2 / (ch + cl))

set_option maxHeartbeats 1000000 in
/-- **The quotient's error with FMA**, for the binary64 program. -/
theorem tqf_spec {sh sl ch cl : Binary64} {S C : ℝ} (fsh : Fin64 sh) (fsl : Fin64 sl)
    (fch : Fin64 ch) (fcl : Fin64 cl)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |val sh + val sl - S| ≤ 41 / 2 ^ 64 * |S|) (hsl : |val sl| ≤ 1 / 2 ^ 10 * |S|)
    (hc : |val ch + val cl - C| ≤ 41 / 2 ^ 64 * |C|) (hcl : |val cl| ≤ 1 / 2 ^ 10 * |C|) :
    Fin64 (fmTanQ sh sl ch cl).1 ∧ Fin64 (fmTanQ sh sl ch cl).2 ∧
      |val (fmTanQ sh sl ch cl).1 + val (fmTanQ sh sl ch cl).2 - S / C| ≤
        1 / 2 ^ 56 * |S / C| := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  -- crude bounds, for finiteness
  have bsl : |val sl| ≤ 1 := by linarith only [hS1, hsl]
  have bcl : |val cl| ≤ 1 := by linarith only [hC1, hcl]
  have bsh : |val sh| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val sh + val sl) S
    have := abs_sub_abs_le_abs_sub (val sh) (-val sl)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have bsh0 : 1 / 2 ^ 62 ≤ |val sh| := by
    have := abs_sub_abs_le_abs_sub S (val sh + val sl)
    rw [abs_sub_comm] at this
    have := abs_add_le (val sh) (val sl)
    linarith
  have bch : |val ch| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val ch + val cl) C
    have := abs_sub_abs_le_abs_sub (val ch) (-val cl)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have bCv : 1 / 2 ^ 62 ≤ |val ch + val cl| := by
    have := abs_sub_abs_le_abs_sub C (val ch + val cl)
    rw [abs_sub_comm] at this
    linarith only [hClo, hc, this]
  have bch0 : 1 / 2 ^ 62 ≤ |val ch| := by
    have := abs_sub_abs_le_abs_sub C (val ch + val cl)
    rw [abs_sub_comm] at this
    have := abs_add_le (val ch) (val cl)
    linarith
  have hch0 : val ch ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bch0)
  have bQ : |val sh / val ch| ≤ 2 ^ 63 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bch0)]
    calc |val sh| ≤ 2 := bsh
      _ = 2 ^ 63 * (1 / 2 ^ 62) := by norm_num
      _ ≤ 2 ^ 63 * |val ch| := by gcongr
  have bQ0 : 1 / 2 ^ 63 ≤ |val sh / val ch| := by
    rw [abs_div, le_div_iff₀ (lt_of_lt_of_le (by norm_num) bch0)]
    linarith only [bsh0, bch]
  unfold fmTanQ
  dsimp only
  -- `q`
  have fq : Fin64 (sh / ch) := div_fin fsh fch hch0 (big (bQ.trans (by norm_num)))
  have eq := tq_rnd (val sh / val ch)
  rw [← div_val fch fq] at eq
  have bq1 : |val (sh / ch)| ≤ 2 ^ 64 := by
    have := abs_sub_abs_le_abs_sub (val (sh / ch)) (val sh / val ch); linarith only [bQ, eq, this]
  have bq0 : 1 / 2 ^ 64 ≤ |val (sh / ch)| := by
    have := abs_sub_abs_le_abs_sub (val sh / val ch) (val (sh / ch))
    rw [abs_sub_comm] at this
    linarith only [bQ0, eq, this]
  set q := sh / ch with hqd
  -- `t = RN(sh - q·ch)`
  have fnq := neg_fin fq
  have bt00 : |val (-q) * val ch + val sh| ≤ 2 ^ 67 := by
    rw [val_neg fq]
    have h1 := abs_add_le (-val q * val ch) (val sh)
    rw [abs_mul, abs_neg] at h1
    have h2 := mul_le_mul bq1 bch (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, bsh]
  have ft : Fin64 (ExecFloat.Binary.fma (-q) ch sh) := fma_fin fnq fch fsh (big (bt00.trans (by norm_num)))
  have et := tq_rnd (val (-q) * val ch + val sh)
  rw [← fma_val ft] at et
  have bt := rb et bt00
  rw [val_neg fq] at et
  set t := ExecFloat.Binary.fma (-q) ch sh with htd
  -- `w = t + sl`
  have bw0 : |val t + val sl| ≤ 2 ^ 71 := by
    have := abs_add_le (val t) (val sl); linarith only [bsl, bt, this]
  have fw : Fin64 (t + sl) := add_fin ft fsl (big (bw0.trans (by norm_num)))
  have ew := tq_rnd (val t + val sl)
  rw [← add_val fw] at ew
  have bw := rb ew bw0
  -- `m = q·cl`
  have bm0 : |val q * val cl| ≤ 2 ^ 64 := by
    rw [abs_mul]
    calc |val q| * |val cl| ≤ 2 ^ 64 * 1 := mul_le_mul bq1 bcl (abs_nonneg _) (by norm_num)
      _ = 2 ^ 64 := by norm_num
  have fm : Fin64 (q * cl) := mul_fin fq fcl (big (bm0.trans (by norm_num)))
  have em := tq_rnd (val q * val cl)
  rw [← mul_val fm] at em
  have bm := rb em bm0
  -- `t2 = w - m`
  have bt20 : |val (t + sl) - val (q * cl)| ≤ 2 ^ 74 := by
    have := abs_sub (val (t + sl)) (val (q * cl)); linarith only [bw, bm, this]
  have ft2 : Fin64 (t + sl - q * cl) := sub_fin fw fm (big (bt20.trans (by norm_num)))
  have et2 := tq_rnd (val (t + sl) - val (q * cl))
  rw [← sub_val ft2] at et2
  have bt2 := rb et2 bt20
  -- `d`
  have bd0 : |val ch + val cl| ≤ 3 := by
    have := abs_add_le (val ch) (val cl); linarith only [bcl, bch, this]
  have fd : Fin64 (ch + cl) := add_fin fch fcl (big (bd0.trans (by norm_num)))
  have ed := tq_rnd (val ch + val cl)
  rw [← add_val fd] at ed
  have bd1 : 1 / 2 ^ 63 ≤ |val (ch + cl)| := by
    have := abs_sub_abs_le_abs_sub (val ch + val cl) (val (ch + cl))
    rw [abs_sub_comm] at this
    linarith only [bCv, ed, this]
  have hd0 : val (ch + cl) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bd1)
  -- `ql`
  set t2 := t + sl - q * cl with ht2d
  have bql0 : |val t2 / val (ch + cl)| ≤ 2 ^ 140 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bd1)]
    calc |val t2| ≤ 2 * 2 ^ 74 + 1 := bt2
      _ ≤ 2 ^ 140 * (1 / 2 ^ 63) := by norm_num
      _ ≤ 2 ^ 140 * |val (ch + cl)| := by gcongr
  have fql : Fin64 (t2 / (ch + cl)) := div_fin ft2 fd hd0 (big (bql0.trans (by norm_num)))
  have eql := tq_rnd (val t2 / val (ch + cl))
  rw [← div_val fd fql] at eql
  obtain ⟨n1, n2⟩ := tqf_num hSlo hClo hC1 hs hsl hc hcl eq et ew em et2
  exact ⟨fq, fql, tqf_real hSlo hClo hC1 hs hsl hc hcl n1 n2 ed eql⟩

end Mathri.Tan
