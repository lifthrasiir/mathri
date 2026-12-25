/-
`log(X + T)/L` for a double-double argument and another base than `e`: the kernel of `log2p1` and
`log10p1`, on the data of the fast paths of `log2` and `log10`. With `d1 = d·(1 - v)` as in
`Mathri.Log.F64.CR.FastDD`:

    t = v·C0h
    a = fma(v, C0h, -t) + fma(v, C0l, fma(d1, C0h, lo))

`lfDDg_pre`: these are what the end of the fast path (`Mathri.Log.LFPre`) asks for, when
`|log(X + T)| ≥ 2^-24`. `lfVV`, `lfVVg`: `v²` is at most `0.017·|s + t|·L`.
-/
module

public import Mathri.Log.F64.CR.FastDD
public import Mathri.Log.F64.CR.FastLg
import Mathri.Log.F64.CR.FastDDErr
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `t = v·C0h`. -/
def lfDT (P : LFWords) (X : Binary64) : Binary64 := lfV P X * d64 P.c0h

/-- `lo` with the part of `T`: `fma(d1, C0h, lo)`. -/
def lfDLo (P : LFWords) (X T : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (lfD1 P X T) (d64 P.c0h) (lfLo P X)

/-- The rest `a`. -/
def lfDAg (P : LFWords) (X T : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (lfV P X) (d64 P.c0h) (-(lfDT P X)) +
    ExecFloat.Binary.fma (lfV P X) (d64 P.c0l) (lfDLo P X T)

/-- `d1·C0h` against `d1/L`. -/
private theorem d1_base {L c0h c0l d : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hc : |(c0h + c0l) * L - 1| ≤ 1 / 2 ^ 99) (hl : |c0l| ≤ 1 / 2 ^ 53)
    (hd : |d| ≤ 83 / 100 / 2 ^ 51) : |d * c0h - d / L| ≤ 1 / 2 ^ 102 := by
  have hL0 : 0 < L := by linarith only [hL1]
  have e : d * c0h - d / L = d * ((c0h + c0l) * L - 1 - c0l * L) / L := by field_simp; ring
  rw [e, abs_div, abs_of_pos hL0, abs_mul, div_le_iff₀ hL0]
  have h1 := abs_sub ((c0h + c0l) * L - 1) (c0l * L)
  rw [abs_mul c0l, abs_of_pos hL0] at h1
  have h2 := mul_le_mul hl hL2 hL0.le (by norm_num)
  have h3 : |(c0h + c0l) * L - 1 - c0l * L| ≤ 241 / 100 / 2 ^ 53 := by linarith only [h1, h2, hc]
  have h4 := mul_le_mul hd h3 (abs_nonneg _) (by norm_num)
  linarith only [h4, hL1]

/-- The sum of the errors: `z` is `s + t + a + G - Y`, term by term. -/
private theorem sum_real {L κ τ W e1 e2 e3 e4 M v lo' S : ℝ} (hL1 : 69 / 100 ≤ L)
    (hW : 0 ≤ W) (hS0 : 0 ≤ S) (hτκ : τ ≤ κ * L)
    (h1 : |e1| ≤ |v| / 2 ^ 97 + |lo'| / 2 ^ 50 + 1 / 2 ^ 198)
    (h2 : |e2| ≤ |lo'| / 2 ^ 52 + 1 / 2 ^ 199) (h3 : |e3| ≤ 1 / 2 ^ 102)
    (h4 : |e4| ≤ S + 1 / 2 ^ 101 + τ / 2 ^ 53 * W) (hv : |v| ≤ 23 / 4000)
    (hM : S * 2 + |lo'| / 2 ^ 49 + 3 / 2 ^ 101 ≤ 9 / 10 / 2 ^ 70 * M) :
    |e1 + e2 + e3 + e4 / L| ≤ 9 / 10 / 2 ^ 70 * M + κ / 2 ^ 53 * W := by
  have hL0 : 0 < L := by linarith only [hL1]
  have a1 := abs_add_le (e1 + e2 + e3) (e4 / L)
  have a2 := abs_add_le (e1 + e2) e3
  have a3 := abs_add_le e1 e2
  have h5 : |e4 / L| ≤ 3 / 2 * S + 3 / 2 / 2 ^ 101 + κ / 2 ^ 53 * W := by
    have hS : 0 ≤ S + 1 / 2 ^ 101 := by linarith only [hS0]
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have m1 := mul_le_mul_of_nonneg_right hτκ hW
    have m2 := mul_le_mul_of_nonneg_left hL1 hS
    linarith only [h4, m1, m2, hS]
  have l0 := abs_nonneg lo'
  linarith only [a1, a2, a3, h1, h2, h3, h5, hv, hM, l0, hS0]

/-- **The kernel in another base**: what the end of the fast path asks, for `log(X + T)/L`; and `v²`
is small against `s + t`. -/
theorem lfDDg_pre {P : LFWords} {L κ τ : ℝ} {Llo Lhi ch cl c0h c0l : ℚ}
    (hI : LFInst P L Llo Lhi ch cl c0h c0l) {X T : Binary64} (hτ : τ ≤ 13 / 4) (hτκ : τ ≤ κ * L)
    (fX : Fin64 X) (fT : Fin64 T) (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ))
    (hT : |val T| ≤ τ / 2 ^ 53 * val X) (hY0 : 1 / 2 ^ 24 ≤ |Real.log (val X + val T)|) :
    LFPre (lfG L) κ (lfV P X) (lfS P X) (lfDT P X) (lfDAg P X T) (Real.log (val X + val T) / L) ∧
      val (lfV P X) * val (lfV P X) ≤ 17 / 1000 * (|val (lfS P X) + val (lfDT P X)| * L) := by
  obtain ⟨k, r, h⟩ := lfRed_spec hI fX hX0
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, hcl, hc0, hc1⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hv := h.hv
  have fv := h.fv
  obtain ⟨fd, b1, hreal⟩ := lfD1_spec h hτ hX0 hX1 fT hT
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fc, vc⟩ := of_decodes hd.1.2
  have hlo1 : |val (lfLo P X)| ≤ 1 / 2 := by
    rcases h.hs with ⟨-, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0]; norm_num
    · linarith only [l1, h.hsb]
  -- `lo'`
  have b2 : |val (lfD1 P X T) * c0h| ≤ 125 / 100 / 2 ^ 51 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hc0] : (0 : ℝ) ≤ c0h)]
    have := mul_le_mul b1 hc1 (by linarith only [hc0]) (by norm_num); linarith only [this]
  have b3 : |val (lfD1 P X T) * c0h + val (lfLo P X)| ≤ 125 / 100 / 2 ^ 51 + |val (lfLo P X)| :=
    (abs_add_le _ _).trans (by linarith only [b2])
  have fl : Fin64 (lfDLo P X T) := fma_fin fd fc h.flo (big64 (by
    rw [vc]; exact b3.trans (by linarith only [hlo1])))
  have rl : Rnd (val (lfDLo P X T)) (val (lfD1 P X T) * c0h + val (lfLo P X)) := by
    rw [Rnd, lfDLo, fma_val fl, vc]; exact rn_err _
  obtain ⟨el, bl⟩ := rl.abs_le b3
  obtain ⟨ft, fa, rt, c1, c2, c3, c4, c5, ht0⟩ := lfLg_ops hI fv fl hv h.v0
    (by linarith only [bl, hlo1])
  have hdb := d1_base hL1 hL2 hc hcl b1
  -- `|t|·L` is about `|v|`
  have c6 : 99 / 100 * |val (lfV P X)| ≤ |val (lfV P X * d64 P.c0h)| * L + 1 / 2 ^ 198 := by
    have k1 : 1 - 1 / 2 ^ 50 ≤ c0h * L := by
      have h2 := (abs_le.1 hc).1
      have h3 := mul_le_mul_of_nonneg_right ((le_abs_self (c0l : ℝ)).trans hcl) hL0.le
      linarith only [h2, h3, hL2]
    have k2 := abs_sub_abs_le_abs_sub (val (lfV P X) * c0h) (val (lfV P X * d64 P.c0h))
    rw [abs_sub_comm] at k2
    rw [Rnd] at rt
    have k3 : |val (lfV P X) * (c0h : ℝ)| = |val (lfV P X)| * c0h := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hc0] : (0 : ℝ) ≤ c0h)]
    rw [k3] at k2 rt
    have k4 : |val (lfV P X)| * c0h * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 200 ≤
        |val (lfV P X * d64 P.c0h)| := by linarith only [k2, rt]
    have k5 := mul_le_mul_of_nonneg_right k4 hL0.le
    have k6 := mul_le_mul_of_nonneg_left k1 (abs_nonneg (val (lfV P X)))
    linarith only [k5, k6, hL2, abs_nonneg (val (lfV P X))]
  have hvv : val (lfV P X) * val (lfV P X) ≤ 23 / 4000 * |val (lfV P X)| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have hW : 0 ≤ val (lfV P X) * val (lfV P X) := mul_self_nonneg _
  have e2 : |val (lfDLo P X T) - (val (lfD1 P X T) * c0h + val (lfLo P X))| ≤
      |val (lfDLo P X T)| / 2 ^ 52 + 1 / 2 ^ 199 := by
    have h1 := abs_sub_abs_le_abs_sub (val (lfD1 P X T) * c0h + val (lfLo P X)) (val (lfDLo P X T))
    rw [abs_sub_comm] at h1
    rw [Rnd] at rl
    linarith only [rl, h1, abs_nonneg (val (lfDLo P X T))]
  have hYe : val (lfS P X) + val (lfDT P X) + val (lfDAg P X T) + lfG L (val (lfV P X)) -
      Real.log (val X + val T) / L =
      (val (lfDT P X) + val (lfDAg P X T) - (val (lfV P X) / L + val (lfDLo P X T))) +
      (val (lfDLo P X T) - (val (lfD1 P X T) * c0h + val (lfLo P X))) +
      (val (lfD1 P X T) * c0h - val (lfD1 P X T) / L) +
      (((val (lfS P X) + val (lfLo P X)) * L - (k * Real.log 2 - Real.log r)) +
        (k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X)) + val (lfD1 P X T) -
          Real.log (val X + val T))) / L := by
    rw [lfG]; field_simp; ring
  have hsum : ∀ S : ℝ, 0 ≤ S →
      |(val (lfS P X) + val (lfLo P X)) * L - (k * Real.log 2 - Real.log r)| ≤ S →
      S * 2 + |val (lfDLo P X T)| / 2 ^ 49 + 3 / 2 ^ 101 ≤
        9 / 10 / 2 ^ 70 * |val (lfS P X) + val (lfDT P X)| →
      |val (lfS P X) + val (lfDT P X) + val (lfDAg P X T) + lfG L (val (lfV P X)) -
        Real.log (val X + val T) / L| ≤ 9 / 10 / 2 ^ 70 * |val (lfS P X) + val (lfDT P X)| +
          κ / 2 ^ 53 * (val (lfV P X) * val (lfV P X)) := by
    intro S hS0 hS hM
    rw [hYe]
    exact sum_real hL1 hW hS0 hτκ c2 e2 hdb
      ((abs_add_le _ _).trans (by linarith only [hS, hreal])) hv hM
  have hlv := log_rest hv
  rcases h.hs with ⟨s0, l0, hk, -⟩ | ⟨s1, l1, e1⟩
  · -- next to `1`
    rw [l0, abs_zero] at bl
    rw [hk] at hreal
    have hv2 : 98 / 100 / 2 ^ 24 ≤ |val (lfV P X)| := by
      have e : Real.log (val X + val T) = val (lfV P X) +
          (Real.log (1 + val (lfV P X)) - val (lfV P X)) + val (lfD1 P X T) -
          (0 + Real.log (1 + val (lfV P X)) + val (lfD1 P X T) - Real.log (val X + val T)) := by ring
      rw [e] at hY0
      have a1 := abs_sub (val (lfV P X) + (Real.log (1 + val (lfV P X)) - val (lfV P X)) +
        val (lfD1 P X T)) (0 + Real.log (1 + val (lfV P X)) + val (lfD1 P X T) -
          Real.log (val X + val T))
      have a2 := abs_add_le (val (lfV P X) + (Real.log (1 + val (lfV P X)) - val (lfV P X)))
        (val (lfD1 P X T))
      have a3 := abs_add_le (val (lfV P X)) (Real.log (1 + val (lfV P X)) - val (lfV P X))
      have w1 : τ / 2 ^ 53 * (val (lfV P X) * val (lfV P X)) ≤ 1 / 2 ^ 50 := by
        have := mul_le_mul_of_nonneg_right hτ hW
        linarith only [this, hvv, hv]
      linarith only [hY0, a1, a2, a3, hreal, b1, hlv, w1]
    refine ⟨⟨fv, h.fs, ft, fa, hv, h.hsg, h.hsb, c5, ht0, ?_, ?_, hsum 0 le_rfl ?_ ?_⟩, ?_⟩
    · rw [s0, zero_add]; unfold lfDT; linarith only [c4, hv2]
    · rw [s0, zero_add]; unfold lfDT lfDAg lfDT; linarith only [c4, hv2, c1, bl]
    · rw [s0, l0, hk]; norm_num
    · rw [s0, zero_add]; unfold lfDT; linarith only [c4, hv2, bl]
    · rw [s0, zero_add]; unfold lfDT; linarith only [c6, hvv, hv2]
  · have hs2 : 32 / 10000 ≤ |val (lfS P X)| := by
      have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val (lfS P X))); linarith only [this, s1]
    have hts : |val (lfDT P X)| ≤ 3 / 4 * |val (lfS P X)| := by
      have : |val (lfDT P X)| * L ≤ 3 / 4 * |val (lfS P X)| * L := by
        unfold lfDT; linarith only [c3, hv, s1]
      exact le_of_mul_le_mul_right this hL0
    have hM0 := abs_sub_abs_le_abs_sub (val (lfS P X)) (-val (lfDT P X))
    rw [abs_neg, sub_neg_eq_add] at hM0
    have hM : |val (lfS P X)| / 4 ≤ |val (lfS P X) + val (lfDT P X)| := by
      linarith only [hM0, hts]
    refine ⟨⟨fv, h.fs, ft, fa, hv, h.hsg, h.hsb, c5, ht0, by linarith only [hM, hs2], ?_,
      hsum (|val (lfS P X)| / 2 ^ 76) (by positivity) e1 ?_⟩, ?_⟩
    · unfold lfDAg lfDT; unfold lfDT at hM; linarith only [hM, hs2, c1, bl, l1, hv]
    · linarith only [hM, hs2, bl, l1]
    · have := mul_le_mul_of_nonneg_right hM0 hL0.le
      unfold lfDT at this ⊢
      linarith only [this, c3, s1, hvv, hv]

/-- `lfDDg_pre`'s bound of `v²`, in base `e` (`t = v`). -/
theorem lfVV {P : LFWords} {X : Binary64} {k : ℤ} {r : ℝ} (h : LFRed P 1 X k r) :
    val (lfV P X) * val (lfV P X) ≤ 17 / 1000 * (|val (lfS P X) + val (lfV P X)| * 1) := by
  have hv := h.hv
  have hvv : val (lfV P X) * val (lfV P X) ≤ 23 / 4000 * |val (lfV P X)| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  rcases h.hs with ⟨s0, -⟩ | ⟨s1, -⟩
  · rw [s0, zero_add]; linarith only [hvv, abs_nonneg (val (lfV P X))]
  · have hM0 := abs_sub_abs_le_abs_sub (val (lfS P X)) (-val (lfV P X))
    rw [abs_neg, sub_neg_eq_add] at hM0
    linarith only [hM0, s1, hvv, hv]

end Mathri.Log
