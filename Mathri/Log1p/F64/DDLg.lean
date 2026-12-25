/-
`log(X + T)/L` for a double-double argument and another base than `e`: the kernel of `log2p1` and
`log10p1`, on the data of the fast paths of `log2` and `log10`. With `d1 = d·(1 - v)` as in
`Mathri.Log.F64.CR.FastDD`:

    t = v·C0h
    a = fma(v, C0h, -t) + fma(v, C0l, fma(d1, C0h, lo))

`lfDDg_pre`: these are what the end of the fast path (`Mathri.Log.LFPreF`) asks for, when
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
private theorem sum_real {L κ τ W e1 e2 e3 e4 M v lo' S S0 : ℝ} (hL1 : 69 / 100 ≤ L)
    (hW : 0 ≤ W) (hS0 : 0 ≤ S) (hτκ : τ ≤ κ * L)
    (h1 : |e1| ≤ |v| / 2 ^ 75 + |lo'| / 2 ^ 50 + 1 / 2 ^ 198)
    (h2 : |e2| ≤ |lo'| / 2 ^ 52 + 1 / 2 ^ 103 + S0) (h3 : |e3| ≤ 1 / 2 ^ 102)
    (h4 : |e4| ≤ S + 1 / 2 ^ 101 + τ / 2 ^ 53 * W)
    (hM : S * 2 + S0 + |lo'| / 2 ^ 49 + |v| / 2 ^ 75 + 3 / 2 ^ 101 ≤ 9 / 10 / 2 ^ 70 * M) :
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
  linarith only [a1, a2, a3, h1, h2, h3, h5, hM, l0, hS0]

/-- `t`, close to `v·C0h`, against `v`. -/
private theorem t_low {L c0h c0l v t : ℝ} (hL0 : 0 < L) (hL2 : L ≤ 24 / 10)
    (hc : |(c0h + c0l) * L - 1| ≤ 1 / 2 ^ 99) (hcl : |c0l| ≤ 1 / 2 ^ 53) (hc0 : 4 / 10 ≤ c0h)
    (rt : Rnd t (v * c0h)) : 99 / 100 * |v| ≤ |t| * L + 1 / 2 ^ 198 := by
  have k1 : 1 - 1 / 2 ^ 50 ≤ c0h * L := by
    have h2 := (abs_le.1 hc).1
    have h3 := mul_le_mul_of_nonneg_right ((le_abs_self c0l).trans hcl) hL0.le
    linarith only [h2, h3, hL2]
  have k2 := abs_sub_abs_le_abs_sub (v * c0h) (t)
  rw [abs_sub_comm] at k2
  rw [Rnd] at rt
  have k3 : |v * c0h| = |v| * c0h := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hc0] : (0 : ℝ) ≤ c0h)]
  rw [k3] at k2 rt
  have k4 : |v| * c0h * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 200 ≤
      |t| := by linarith only [k2, rt]
  have k5 := mul_le_mul_of_nonneg_right k4 hL0.le
  have k6 := mul_le_mul_of_nonneg_left k1 (abs_nonneg (v))
  linarith only [k5, k6, hL2, abs_nonneg (v)]

/-- **The kernel in another base**, on any `v`, `s`, `lo`, `d1`, `t`, `a` of the right values, with
`lo'` close to `d1·C0h + lo` and `t + a` close to `v/L + lo'`: what the end of the fast path asks, for
`log(X + T)/L`; `v²` is small against `s + t`. -/
theorem lfDDg_core {P : LFWords} {L κ τ Ca ρ : ℝ} {c0h c0l : ℚ} {X T v s lo lo' d1 t a : Binary64} {k : ℤ}
    {r : ℝ} (h : LFRedV P L X k r v s lo) (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hc : |((c0h : ℝ) + c0l) * L - 1| ≤ 1 / 2 ^ 99) (hcl : |(c0l : ℝ)| ≤ 1 / 2 ^ 53)
    (hτ : τ ≤ 13 / 4) (hτκ : τ ≤ κ * L)
    (b1 : |val d1| ≤ 83 / 100 / 2 ^ 51)
    (hreal : |k * Real.log 2 - Real.log r + Real.log (1 + val v) + val d1 -
      Real.log (val X + val T)| ≤ 1 / 2 ^ 101 + τ / 2 ^ 53 * (val v * val v))
    (e2 : |val lo' - (val d1 * c0h + val lo)| ≤ |val lo'| / 2 ^ 52 + 1 / 2 ^ 103)
    (bl : |val lo'| ≤ 126 / 100 / 2 ^ 51 + 101 / 100 * |val lo|)
    (ft : Fin64 t) (fa : Fin64 a) (c6 : 99 / 100 * |val v| ≤ |val t| * L + 1 / 2 ^ 198)
    (c1 : |val a| ≤ Ca * |val v| + 2 * |val lo'| + 1 / 2 ^ 198)
    (c2 : |val t + val a - (val v / L + val lo')| ≤
      |val v| / 2 ^ 75 + |val lo'| / 2 ^ 50 + 1 / 2 ^ 198)
    (c3 : |val t| * L ≤ (1 + 1 / 2 ^ 20) * |val v| + 1 / 2 ^ 198)
    (c4 : 39 / 100 * |val v| ≤ |val t| + 1 / 2 ^ 200) (c5 : |val t| ≤ 1)
    (ht0 : val t = 0 ∨ 1 / 2 ^ 100 ≤ |val t|) (hCa : 0 ≤ Ca) (hρ : Ca * 8 + 9 / 10 / 2 ^ 24 ≤ ρ)
    (hρ1 : ρ ≤ 1 / 2 ^ 20) (hY0 : 1 / 2 ^ 24 ≤ |Real.log (val X + val T)|) :
    LFPreN (lfG L) κ v s t a (Real.log (val X + val T) / L) ∧
      |val a| ≤ ρ * |val s + val t| ∧
      val v * val v ≤ 17 / 1000 * (|val s + val t| * L) := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hv := h.hv
  have fv := h.fv
  have hdb := d1_base hL1 hL2 hc hcl b1
  have hvv : val v * val v ≤ 23 / 4000 * |val v| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have hW : 0 ≤ val v * val v := mul_self_nonneg _
  have fin : ∀ {M : ℝ}, M = |val s + val t| → |val v| ≤ 8 * M → 2 * |val lo'| + 1 / 2 ^ 198 ≤
      9 / 10 / 2 ^ 24 * M → |val a| ≤ ρ * M := by
    intro M hM h1 h2
    have hM0 : 0 ≤ M := hM ▸ abs_nonneg _
    have m1 := mul_le_mul_of_nonneg_left h1 hCa
    have m2 := mul_le_mul_of_nonneg_right hρ hM0
    linarith only [c1, m1, m2, h2]
  have toN : ∀ {M : ℝ}, 0 ≤ M → |val a| ≤ ρ * M → |val a| ≤ M / 2 ^ 20 := by
    intro M hM h1
    have := mul_le_mul_of_nonneg_right hρ1 hM
    linarith only [h1, this]
  have hYe : ∀ l : ℝ, val s + val t + val a + lfG L (val v) -
      Real.log (val X + val T) / L =
      (val t + val a - (val v / L + val lo')) +
      (val lo' - (val d1 * c0h + l)) +
      (val d1 * c0h - val d1 / L) +
      (((val s + l) * L - (k * Real.log 2 - Real.log r)) +
        (k * Real.log 2 - Real.log r + Real.log (1 + val v) + val d1 -
          Real.log (val X + val T))) / L := by
    intro l; rw [lfG]; field_simp; ring
  have hsum : ∀ S S0 l : ℝ, 0 ≤ S → |val lo - l| ≤ S0 →
      |(val s + l) * L - (k * Real.log 2 - Real.log r)| ≤ S →
      S * 2 + S0 + |val lo'| / 2 ^ 49 + |val v| / 2 ^ 75 + 3 / 2 ^ 101 ≤
        9 / 10 / 2 ^ 70 * |val s + val t| →
      |val s + val t + val a + lfG L (val v) -
        Real.log (val X + val T) / L| ≤ 9 / 10 / 2 ^ 70 * |val s + val t| +
          κ / 2 ^ 53 * (val v * val v) := by
    intro S S0 l hS0 hl hS hM
    rw [hYe l]
    have e3 : |val lo' - (val d1 * c0h + l)| ≤ |val lo'| / 2 ^ 52 + 1 / 2 ^ 103 + S0 := by
      have := abs_add_le (val lo' - (val d1 * c0h + val lo)) (val lo - l)
      rw [show val lo' - (val d1 * c0h + val lo) + (val lo - l) = val lo' - (val d1 * c0h + l) by ring]
        at this
      linarith only [this, e2, hl]
    exact sum_real hL1 hW hS0 hτκ c2 e3 hdb
      ((abs_add_le _ _).trans (by linarith only [hS, hreal])) hM
  have hlv := log_rest hv
  rcases h.hs with ⟨s0, l0, hk⟩ | ⟨s1, l1, lx, e0, e1⟩
  · -- next to `1`
    rw [l0, abs_zero, mul_zero, add_zero] at bl
    rw [hk] at hreal
    have hv2 : 98 / 100 / 2 ^ 24 ≤ |val v| := by
      have e : Real.log (val X + val T) = val v +
          (Real.log (1 + val v) - val v) + val d1 -
          (0 + Real.log (1 + val v) + val d1 - Real.log (val X + val T)) := by ring
      rw [e] at hY0
      have a1 := abs_sub (val v + (Real.log (1 + val v) - val v) +
        val d1) (0 + Real.log (1 + val v) + val d1 -
          Real.log (val X + val T))
      have a2 := abs_add_le (val v + (Real.log (1 + val v) - val v))
        (val d1)
      have a3 := abs_add_le (val v) (Real.log (1 + val v) - val v)
      have w1 : τ / 2 ^ 53 * (val v * val v) ≤ 1 / 2 ^ 50 := by
        have := mul_le_mul_of_nonneg_right hτ hW
        linarith only [this, hvv, hv]
      linarith only [hY0, a1, a2, a3, hreal, b1, hlv, w1]
    have ha := fin rfl (by rw [s0, zero_add]; linarith only [c4, hv2])
      (by rw [s0, zero_add]; linarith only [c4, hv2, bl])
    refine ⟨⟨fv, h.fs, ft, fa, hv, h.hsg, h.hsb, c5, ht0, ?_, toN (abs_nonneg _) ha,
      hsum 0 0 (val lo) le_rfl (by rw [sub_self, abs_zero]) ?_ ?_⟩, ha, ?_⟩
    · rw [s0, zero_add]; linarith only [c4, hv2]
    · rw [s0, l0, hk]; norm_num
    · rw [s0, zero_add]; linarith only [c4, hv2, bl]
    · rw [s0, zero_add]; linarith only [c6, hvv, hv2]
  · have hs2 : 32 / 10000 ≤ |val s| := by
      have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val s)); linarith only [this, s1]
    have hts : |val t| ≤ 3 / 4 * |val s| := by
      have : |val t| * L ≤ 3 / 4 * |val s| * L := by
        linarith only [c3, hv, s1]
      exact le_of_mul_le_mul_right this hL0
    have hM0 := abs_sub_abs_le_abs_sub (val s) (-val t)
    rw [abs_neg, sub_neg_eq_add] at hM0
    have hM : |val s| / 4 ≤ |val s + val t| := by
      linarith only [hM0, hts]
    have hM2 : 8 / 10000 ≤ |val s + val t| := by
      have h1 := mul_le_mul_of_nonneg_right hM0 hL0.le
      have h2 := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val s + val t))
      linarith only [h1, h2, c3, s1, hv]
    have ha := fin rfl (by linarith only [hM2, hv]) (by linarith only [hM, hs2, bl, l1])
    refine ⟨⟨fv, h.fs, ft, fa, hv, h.hsg, h.hsb, c5, ht0, by linarith only [hM, hs2],
      toN (abs_nonneg _) ha, hsum (|val s| / 2 ^ 76) _ lx (by positivity) e0 e1 ?_⟩, ha, ?_⟩
    · linarith only [hM, hM2, bl, l1, hv]
    · have := mul_le_mul_of_nonneg_right hM0 hL0.le
      linarith only [this, c3, s1, hvv, hv]

/-- **The kernel in another base** with FMA. -/
theorem lfDDg_pre {P : LFWords} {L κ τ : ℝ} {Llo Lhi ch cl c0h c0l : ℚ}
    (hI : LFInst P L Llo Lhi ch cl c0h c0l) {X T : Binary64} (hτ : τ ≤ 13 / 4) (hτκ : τ ≤ κ * L)
    (fX : Fin64 X) (fT : Fin64 T) (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ))
    (hT : |val T| ≤ τ / 2 ^ 53 * val X) (hY0 : 1 / 2 ^ 24 ≤ |Real.log (val X + val T)|) :
    LFPreF (lfG L) κ (lfV P X) (lfS P X) (lfDT P X) (lfDAg P X T) (Real.log (val X + val T) / L) ∧
      val (lfV P X) * val (lfV P X) ≤ 17 / 1000 * (|val (lfS P X) + val (lfDT P X)| * L) := by
  obtain ⟨k, r, h⟩ := lfRed_spec hI fX hX0
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, hcl, hc0, hc1⟩ := lfBase_spec hI.base hI.hL
  have hv := h.hv
  have fv := h.fv
  obtain ⟨fdd, bdd, -⟩ := lfD_spec h.toV hτ hX0 (.inl hX1) fT hT
  obtain ⟨fd, hd1⟩ := lfD1_fma fv hv fdd bdd
  obtain ⟨b1, hreal⟩ := lfD1_spec h.toV hτ hX0 (.inl hX1) fT hT hd1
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
  have e2 : |val (lfDLo P X T) - (val (lfD1 P X T) * c0h + val (lfLo P X))| ≤
      |val (lfDLo P X T)| / 2 ^ 52 + 1 / 2 ^ 199 := by
    have h1 := abs_sub_abs_le_abs_sub (val (lfD1 P X T) * c0h + val (lfLo P X)) (val (lfDLo P X T))
    rw [abs_sub_comm] at h1
    rw [Rnd] at rl
    linarith only [rl, h1, abs_nonneg (val (lfDLo P X T))]
  obtain ⟨H, ha, hvv⟩ := lfDDg_core (Ca := 1 / 2 ^ 51) (ρ := 1 / 2 ^ 24) h.toV hL1 hL2 hc hcl hτ hτκ
    b1 hreal (e2.trans (by norm_num)) (by linarith only [bl, abs_nonneg (val (lfLo P X))]) ft fa
    (t_low (by linarith only [hL1]) hL2 hc hcl hc0 rt) (by linarith only [c1]) (c2.trans (by linarith only [abs_nonneg (val (lfV P X))]))
    (c3.trans (by linarith only [abs_nonneg (val (lfV P X))])) c4 c5 ht0
    (by norm_num) (by norm_num) (by norm_num) hY0
  exact ⟨⟨H.fv, H.fs, H.ft, H.fa, H.hv, H.hsg, H.hsb, H.htb, H.ht, H.hM0,
    ha.trans_eq (by unfold lfDT; ring), H.hY⟩, hvv⟩

/-- `lfDDg_pre`'s bound of `v²`, in base `e` (`t = v`). -/
theorem lfVVv {P : LFWords} {X v s lo : Binary64} {k : ℤ} {r : ℝ} (h : LFRedV P 1 X k r v s lo) :
    val v * val v ≤ 17 / 1000 * (|val s + val v| * 1) := by
  have hv := h.hv
  have hvv : val v * val v ≤ 23 / 4000 * |val v| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  rcases h.hs with ⟨s0, -⟩ | ⟨s1, -⟩
  · rw [s0, zero_add]; linarith only [hvv, abs_nonneg (val v)]
  · have hM0 := abs_sub_abs_le_abs_sub (val s) (-val v)
    rw [abs_neg, sub_neg_eq_add] at hM0
    linarith only [hM0, s1, hvv, hv]

theorem lfVV {P : LFWords} {X : Binary64} {k : ℤ} {r : ℝ} (h : LFRed P 1 X k r) :
    val (lfV P X) * val (lfV P X) ≤ 17 / 1000 * (|val (lfS P X) + val (lfV P X)| * 1) := lfVVv h.toV

end Mathri.Log
