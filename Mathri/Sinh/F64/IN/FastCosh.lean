/-
The fast paths of the binary64 `cosh_in` and the big one of `sinh_in`: the pairs of
`mathri_cosh_cr`'s middle and big paths, with the test of `Mathri.Sinh.zStepW` in place of Ziv's,
with the same widths.

- The middle path (`chMidInK`, `2^-26 ≤ a < 26`): `(s, l)` within `3·2^-64·(A + B)` of
  `A + B = cosh a` (`Mathri.Sinh.chMid_real62`), the width
  `RN(s·2^-62)`.
- The big path (`chBigInK`, `26 ≤ a` up to the overflow word): `(hi, t)` within `0.85·2^-61·T²`
  of `T²` (`Mathri.Sinh.chSq_real61`), and `T²` within `2^-74·T²` of `T' = c/2^(2·ie - 1)` for
  `c = 2^X/2 ± 2^-X/2` (`cosh` and `sinh`), the width `RN(hi·2^-61)`; the strict truncation of
  `T'` scales by the word to that of `c` (`truncOK_scale`).
-/
module

public import Mathri.Sinh.F64.IN.Near
public import Mathri.Sinh.F64.CR.FastFn
public import Mathri.Sinh.F64.Kernel
import Mathri.Sinh.F64.CR.FastBig
import Mathri.Sinh.F64.CR.Ziv
import Mathri.Exp2.F64.CR.Fast
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.Sinh.F64.CR.FastMid

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Scaling a strict truncation -/

/-- A strict truncation of `v` is at least, in magnitude, every binary64 at most `|v|`. -/
theorem truncOK_abs_ge {c : Binary64} {v : ℝ} (h : TruncOK c v) {w : Binary64} (fw : Fin64 w)
    (hw : |val w| ≤ |v|) : |val w| ≤ |val c| := by
  by_contra hc
  exact absurd (h.2.2.2.1 w fw (not_le.1 hc)) (not_lt.2 hw)

/-- **The scaling by the word keeps a strict truncation**, from a positive normal `c` up to
`2^1024`. -/
theorem truncOK_scale {c : Binary64} {v : ℝ} (h : TruncOK c v) (hc : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c)
    {k : ℤ} (hk : 0 ≤ k) (hv : v * 2 ^ k < 2 ^ (1024 : ℤ)) :
    TruncOK (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) +
      BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) (v * 2 ^ k) := by
  obtain ⟨fc, hcv, hlt, habove, hnf⟩ := h
  have hQ1 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) hk
  have hQ0 : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hc0 : 0 < val c := lt_of_lt_of_le (two_zpow_pos _) hc
  have hv0 : 0 < v := by
    by_contra hn; rw [not_lt] at hn; nlinarith only [hcv, hc0, hn]
  rw [abs_of_pos hc0, abs_of_pos hv0] at hlt
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c * 2 ^ k := le_trans hc (by nlinarith only [hQ1, hc0])
  have h3 : val c * 2 ^ k < 2 ^ (1024 : ℤ) := lt_of_le_of_lt (by nlinarith only [hlt, hQ0]) hv
  obtain ⟨fr, vr⟩ := scale_word fc k hc h2 h3
  -- a binary64 above `c·2^k` scales back to one above `c`
  have back : ∀ w : Binary64, Fin64 w → val c * 2 ^ k ≤ |val w| →
      ∃ w' : Binary64, Fin64 w' ∧ val w' = |val w| * 2 ^ (-k) := by
    intro w hw hcw
    have fa := abs_fin hw
    have va := val_abs hw
    have hQ' : (2 : ℝ) ^ (-k) * 2 ^ k = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
    have e1 : |val w| * 2 ^ (-k) ≥ val c := by
      have := mul_le_mul_of_nonneg_right hcw (two_zpow_pos (-k)).le
      rw [mul_assoc, mul_comm ((2 : ℝ) ^ k), hQ', mul_one] at this; linarith only [this]
    have hw1 : |val w| < 2 ^ (1024 : ℤ) := by
      have := (fin_iff_word64 w).1 hw
      exact abs_lt_of_word hw (T := 2047) (by norm_num) (by omega)
    obtain ⟨f', v'⟩ := scale_word fa (-k) (by rw [va]; linarith only [hcw, h2])
      (by rw [va]; linarith only [hc, e1]) (by
        rw [va]
        have : |val w| * 2 ^ (-k) ≤ |val w| := by
          have : (2 : ℝ) ^ (-k) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          nlinarith only [this, abs_nonneg (val w)]
        linarith only [this, hw1])
    exact ⟨_, f', by rw [v', va]⟩
  have hQ' : (2 : ℝ) ^ (-k) * 2 ^ k = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  refine ⟨fr, ?_, ?_, fun w hw hcw => ?_, fun w hw hwv => ?_⟩
  · rw [vr]; positivity
  · rw [vr, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact mul_lt_mul_of_pos_right hlt hQ0
  · rw [vr, abs_of_pos (by positivity)] at hcw
    obtain ⟨w', f', v'⟩ := back w hw hcw.le
    have hgt : |val c| < |val w'| := by
      rw [abs_of_pos hc0, v', abs_of_nonneg (by positivity)]
      have := mul_lt_mul_of_pos_right hcw (two_zpow_pos (-k))
      rwa [mul_assoc, mul_comm ((2 : ℝ) ^ k), hQ', mul_one] at this
    have := habove w' f' hgt
    rw [abs_of_pos hv0, v', abs_of_nonneg (by positivity)] at this
    rw [abs_of_pos (by positivity)]
    have := mul_lt_mul_of_pos_right this hQ0
    rwa [mul_assoc, hQ', mul_one] at this
  · have hw0 : 0 < val w := by rw [hwv]; positivity
    obtain ⟨w', f', v'⟩ := back w hw (by rw [abs_of_pos hw0, hwv]; nlinarith only [hlt, hQ0])
    refine hnf w' f' ?_
    rw [v', abs_of_pos hw0, hwv, mul_assoc, mul_comm ((2 : ℝ) ^ k), hQ', mul_one]

/-! ## The middle path -/

/-- The middle path of `cosh_in`, `2^-26 ≤ a < 26`: the pair of `cr` and the test with the width
`RN(s·2^-62)`. -/
noncomputable def chMidInK (ker : Ker64) (a : Binary64) : Binary64 :=
  let rp := ker a
  let rn := ker (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P + N
  zStepW (s * d64 wE62) s (chErr P N s + (rp.2.1 * qp + rn.2.1 * qn))

/-- **The middle path of `cosh_in`**, for `0 ≤ X ≤ 38`: not finite, or a strict truncation of
`2^X/2 + 2^-X/2`. -/
theorem chMidInK_spec {ker : Ker64} {a : Binary64} {X : ℝ}
    (hp : E64KerOK X (ker a)) (hn : E64KerOK (-X) (ker (-a))) (hX0 : 0 ≤ X) (hX1 : X ≤ 38) :
    ¬ Fin64 (chMidInK ker a) ∨ TruncOK (chMidInK ker a) ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) := by
  obtain ⟨f, fP, fF, hP, hf, hF⟩ := chSide hp (by linarith only [hX0]) (by linarith only [hX1])
  obtain ⟨g, fN, fG, hN, hg, hG⟩ := chSide hn (by linarith only [hX1]) (by linarith only [hX0])
  unfold chMidInK
  simp only
  set P := (ker a).1 * scaleF (d64 wHalf64) (ker a).2.2
  set N := (ker (-a)).1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  set F := (ker a).2.1 * scaleF (d64 wHalf64) (ker a).2.2
  set G := (ker (-a)).2.1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  set A := (2 : ℝ) ^ X / 2 with hAd
  set B := (2 : ℝ) ^ (-X) / 2 with hBd
  have hA1 : 1 / 2 ≤ A := by have := two_rpow_ge_one hX0; rw [hAd]; linarith only [this]
  have hA2 : A ≤ 2 ^ 37 := by
    have c1 : (2 : ℝ) ^ X ≤ 2 ^ (38 : ℤ) := two_rpow_zpow (by push_cast; exact hX1)
    have c2 : (2 : ℝ) ^ (38 : ℤ) = 2 ^ 38 := by norm_num
    rw [hAd]; linarith only [c1, c2]
  have hB0 : 0 < B := by rw [hBd]; have := Mathri.Real.two_rpow_pos (-X); linarith only [this]
  have hB1 : B ≤ 1 / 2 := by
    have c1 : (2 : ℝ) ^ (-X) ≤ 2 ^ (0 : ℤ) := two_rpow_zpow (by push_cast; linarith only [hX0])
    rw [zpow_zero] at c1
    rw [hBd]; linarith only [c1]
  have hP' := abs_le.1 hP
  have hN' := abs_le.1 hN
  have hf' := abs_le.1 hf
  have hg' := abs_le.1 hg
  have hP0 : 0 < val P := by linarith only [hP'.1, hf'.2, hA1]
  have hN0 : 0 < val N := by linarith only [hN'.1, hg'.2, hB0]
  have hPb : val P ≤ 2 ^ 39 := by linarith only [hP'.2, hf'.1, hA2]
  have hNb : val N ≤ 1 := by linarith only [hN'.2, hg'.1, hB1]
  have h1000 : (2 : ℝ) ^ 39 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 39 = 2 ^ (39 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fs, es, as⟩ := rn_add fP fN (A := 2 ^ 39) (B := 1)
    (by rw [abs_of_pos hP0]; exact hPb) (by rw [abs_of_pos hN0]; exact hNb) (by norm_num)
  obtain ⟨fe, ve⟩ := chErr_spec fP fN fs (add_val fs) hP0.le hN0.le (hPb.trans h1000)
    (hNb.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have bF : |val F| ≤ 2 ^ 26 := by
    have c1 := abs_le_of_sub hF; have c2 := abs_nonneg f; linarith only [c1, c2, hf, hA2]
  have bG : |val G| ≤ 1 := by
    have c1 := abs_le_of_sub hG; have c2 := abs_nonneg g; linarith only [c1, c2, hg, hB1]
  obtain ⟨fh, eh, ah⟩ := rn_add fF fG bF bG (by norm_num)
  have bE : |val (chErr P N (P + N))| ≤ 1 := by
    rw [ve]
    have := weaken_η es
    rw [show val P + val N - val (P + N) = -(val (P + N) - (val P + val N)) by ring, abs_neg]
    have : |val P + val N| ≤ 2 ^ 40 := by
      rw [abs_of_pos (by linarith only [hP0, hN0])]; linarith only [hPb, hNb]
    linarith
  obtain ⟨fl, el, -⟩ := rn_add fe fh bE ah (by norm_num)
  obtain ⟨key, kl⟩ := chMid_real62 (by linarith only [hA1, hB0]) hP hf hF
    hN hg hG (weaken_η es) ve (weaken_η eh) (weaken_η el)
  -- the width `RN(s·2^-62)`
  obtain ⟨fE, vE⟩ := wE62_spec
  have hs1 : (A + B) * (1 - 1 / 2 ^ 11) ≤ val (P + N) := by
    have := abs_le.1 key; have := abs_le.1 kl; linarith
  have as' : |val (P + N)| ≤ 2 ^ 40 := by
    have k1 := abs_le.1 key; have k2 := abs_le.1 kl
    rw [abs_le]; constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, hA2, hB1, hs1, hA1, hB0]
  obtain ⟨fW, eW, -⟩ := rn_mul fs fE as' (by rw [vE, abs_of_pos (by norm_num)]) (by norm_num)
  rw [vE] at eW
  have eW' := abs_le.1 (weaken_η eW)
  have hsp : 0 < val (P + N) := by linarith only [hs1, hA1, hB0]
  have hW : (1 + 1 / 2 ^ 52) * (3 * (A + B) / 2 ^ 64) + 1 / 2 ^ 190 ≤ |val ((P + N) * d64 wE62)| := by
    rw [abs_mul, abs_of_pos hsp] at eW'
    rw [abs_of_pos (by linarith only [eW'.1, hs1, hA1, hB0])]
    linarith only [eW'.1, hs1, hA1, hB0]
  have hAB : 0 < A + B := by linarith only [hA1, hB0]
  refine zStepW_ok fs fl fW (s := A + B) (B := 3 * (A + B) / 2 ^ 64) ?_ hW key ?_ ?_ ?_
  · rw [abs_of_pos hAB]; linarith only [hAB]
  · rw [abs_of_pos hAB]; linarith only [kl, hAB]
  · rw [abs_of_pos hAB]; linarith only [hA1, hB0]
  · rw [abs_of_pos hAB]; linarith only [hA2, hB1]

/-! ## The big path -/

/-- The big path of `cosh_in` and `sinh_in`, `26 ≤ a`: the pair of `cr`, the test with the width
`RN(hi·2^-61)`, and the scaling by the word. -/
noncomputable def chBigInK (ker : Ker64) (sq : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  let r := ker (a * d64 wHalf64)
  let hi := r.1 * r.1
  let lo := sq r.1
  let m := r.2.1 * (r.1 + r.1 + r.2.1)
  zStepWF (chScaleK ((r.2.2 >>> 12) <<< 52)) (hi * d64 wE61) hi (lo + m)

set_option maxRecDepth 10000 in
/-- **The big path of `cosh_in` and `sinh_in`**, for `37 ≤ X ≤ 1025 - 2^-44` and `|σ| ≤ 1`: not
finite, or a strict truncation of `2^X/2 + σ·2^-X/2`. -/
theorem chBigInK_spec {ker : Ker64} {sq : Binary64 → Binary64} (hsq : SqGood sq)
    {a : Binary64} {X σ : ℝ} (hσ : |σ| ≤ 1)
    (hp : E64KerOK (X / 2) (ker (a * d64 wHalf64))) (hX0 : 37 ≤ X)
    (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    ¬ Fin64 (chBigInK ker sq a) ∨
      TruncOK (chBigInK ker sq a) ((2 : ℝ) ^ X / 2 + σ * ((2 : ℝ) ^ (-X) / 2)) := by
  unfold chBigInK
  simp only
  generalize ker (a * d64 wHalf64) = r at hp ⊢
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hp
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  have hie1 : 18 ≤ ie := by
    have : (17 : ℝ) < ie := by linarith only [h1, hX0]
    have : (17 : ℤ) < ie := by exact_mod_cast this
    omega
  set T := (2 : ℝ) ^ (X / 2 - ie) with hTd
  have hth := abs_le.1 herr
  have hfl' := abs_le.1 hfl
  have th1 : 1 / 4 ≤ val r.1 := by linarith only [hth.1, hfl'.2, hT1]
  have th4 : val r.1 ≤ 4 := by linarith only [hth.2, hfl'.1, hT2]
  have ath : |val r.1| ≤ 4 := by rw [abs_of_pos (by linarith only [th1])]; exact th4
  have afl : |val r.2.1| ≤ 1 := by linarith only [hfl, hT2]
  obtain ⟨fhi, ehi, -⟩ := rn_mul fth fth ath ath (by norm_num)
  have ehi' := weaken_η ehi
  have bhi := abs_le.1 ehi'
  have a16 : |val r.1 * val r.1| ≤ 16 := (pm ath ath).trans (by norm_num)
  obtain ⟨flo, vlo⟩ := hsq r.1 fth th1 th4
  have alo : |val (sq r.1)| ≤ 1 := by
    rw [vlo, abs_le]; constructor <;> linarith only [bhi.1, bhi.2, a16]
  obtain ⟨fd, ed, ad⟩ := rn_add fth fth ath ath (by norm_num)
  obtain ⟨fw, ew, aw⟩ := rn_add fd ffl ad afl (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul ffl fw afl aw (by norm_num)
  obtain ⟨ft, et, -⟩ := rn_add flo fm alo am (by norm_num)
  obtain ⟨hz, hzt⟩ := chSq_real61 hT1 (by linarith only [hT2]) herr hfl vlo ehi' (weaken_η ed)
    (weaken_η ew) (weaken_η em) (weaken_η et)
  have hQ := two_zpow_pos (2 * ie)
  have hD0 := Mathri.Real.two_rpow_pos (-X)
  have hX2 : (2 : ℝ) ^ X = T ^ 2 * 2 ^ (2 * ie) := by
    rw [show X = X / 2 + X / 2 by ring, Mathri.Real.two_rpow_add, hX, two_mul,
      zpow_add₀ (by norm_num)]
    ring
  set c := (2 : ℝ) ^ X / 2 + σ * ((2 : ℝ) ^ (-X) / 2) with hcd
  have hT' : c / 2 ^ (2 * ie - 1) = T ^ 2 + σ * ((2 : ℝ) ^ (-X) / 2 ^ (2 * ie)) := by
    rw [hcd, hX2, zpow_sub_one_eq]; field_simp
  have hQ1 := two_zpow_pos (2 * ie - 1)
  have hcT : c = c / 2 ^ (2 * ie - 1) * 2 ^ (2 * ie - 1) := by rw [div_mul_cancel₀ _ hQ1.ne']
  have htail : (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) ≤ T ^ 2 / 2 ^ 74 := by
    rw [div_le_div_iff₀ hQ (by norm_num), ← hX2]; exact two_rpow_tail hX0
  have htail0 : 0 < (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) := div_pos hD0 hQ
  have hσt : |σ * ((2 : ℝ) ^ (-X) / 2 ^ (2 * ie))| ≤ T ^ 2 / 2 ^ 74 := by
    rw [abs_mul, abs_of_pos htail0]
    calc |σ| * ((2 : ℝ) ^ (-X) / 2 ^ (2 * ie)) ≤ 1 * ((2 : ℝ) ^ (-X) / 2 ^ (2 * ie)) :=
          mul_le_mul_of_nonneg_right hσ htail0.le
      _ ≤ T ^ 2 / 2 ^ 74 := by rw [one_mul]; exact htail
  have hσt' := abs_le.1 hσt
  have hc1 : c < 2 ^ (1024 : ℤ) := by
    have c1 := two_rpow_hi1025 hX1
    have c2 : (2 : ℝ) ^ (-X) ≤ 2 ^ (0 : ℤ) := two_rpow_zpow (by push_cast; linarith only [hX0])
    rw [zpow_zero] at c2
    have c3 : σ * ((2 : ℝ) ^ (-X) / 2) ≤ 1 / 2 := by
      have := abs_le.1 hσ
      have h0 : 0 < (2 : ℝ) ^ (-X) / 2 := by positivity
      nlinarith only [this.2, h0, c2]
    have : (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 < 2 ^ (1024 : ℤ) := by norm_num
    rw [hcd]; linarith only [c1, c3, this]
  have hT4 : 1 / 4 ≤ T ^ 2 := by nlinarith only [hT1]
  have hT16 : T ^ 2 ≤ 4 := by nlinarith only [hT1, hT2]
  set T' := c / 2 ^ (2 * ie - 1) with hT'd
  have hy : |val (r.1 * r.1) + val (sq r.1 +
      r.2.1 * (r.1 + r.1 + r.2.1)) - T'| ≤ T ^ 2 * (17 / 20) / 2 ^ 61 + T ^ 2 / 2 ^ 74 := by
    rw [hT']
    have := abs_le.1 hz
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hσt'.1, hσt'.2]
  have hT'0 : T ^ 2 * (1 - 1 / 2 ^ 73) ≤ T' := by rw [hT']; linarith only [hσt'.1, hT4]
  have hT'1 : T' ≤ T ^ 2 * (1 + 1 / 2 ^ 73) := by rw [hT']; linarith only [hσt'.2, hT4]
  have hT'p : 0 < T' := by linarith only [hT'0, hT4]
  -- the width `RN(hi·2^-61)`
  obtain ⟨fE, vE⟩ := wE61_spec
  have ahi : |val (r.1 * r.1)| ≤ 32 := by linarith only [ehi', a16, abs_le_of_sub ehi']
  obtain ⟨fW, eW, -⟩ := rn_mul fhi fE ahi (by rw [vE, abs_of_pos (by norm_num)]) (by norm_num)
  rw [vE] at eW
  have eW' := abs_le.1 (weaken_η eW)
  have hhi0 : T ^ 2 * (1 - 1 / 2 ^ 9) ≤ val (r.1 * r.1) := by
    have := abs_le.1 hz; have := abs_le.1 hzt; linarith
  have hhip : 0 < val (r.1 * r.1) := by linarith only [hhi0, hT4]
  rw [abs_mul, abs_of_pos hhip] at eW'
  have hW : (1 + 1 / 2 ^ 52) * (T ^ 2 * (17 / 20) / 2 ^ 61 + T ^ 2 / 2 ^ 74) + 1 / 2 ^ 190 ≤
      |val (r.1 * r.1 * d64 wE61)| := by
    rw [abs_of_pos (by linarith only [eW'.1, hhi0, hT4])]
    linarith only [eW'.1, hhi0, hT4]
  rcases zStepWF_ok (chScaleK ((r.2.2 >>> 12) <<< 52)) fhi ft fW (s := T')
      (B := T ^ 2 * (17 / 20) / 2 ^ 61 + T ^ 2 / 2 ^ 74)
      (by rw [abs_of_pos hT'p]; linarith only [hT'0, hT4]) hW hy
      (by rw [abs_of_pos hT'p]; linarith only [hzt, hT'0, hT4])
      (by rw [abs_of_pos hT'p]; linarith only [hT'0, hT4])
      (by rw [abs_of_pos hT'p]; linarith only [hT'1, hT16]) with h | ⟨z, hz', hzT⟩
  · left; rw [h]; unfold Fin64; decide
  right
  rw [hz']
  unfold chScaleK
  rw [hsb, chWord]
  -- `z ≥ 1/8`
  have o4 := of_decodes (w := 0x3fc0000000000000) (q := 1 / 8) (by decide +kernel)
  have v4 : val (ExecFloat.Binary.ofNatBits 0x3fc0000000000000 : Binary64) = 1 / 8 := by
    rw [o4.2]; norm_num
  have hz4 := truncOK_abs_ge hzT o4.1 (by
    rw [v4, abs_of_pos hT'p, abs_of_pos (by norm_num)]; linarith only [hT'0, hT4])
  rw [v4, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hz4
  have hzp : 0 < val z := by
    have := hzT.2.1
    by_contra hn; rw [not_lt] at hn; nlinarith only [this, hn, hT'p]
  rw [abs_of_pos hzp] at hz4
  have m4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 := by
    rw [show (1 : ℝ) / 8 = 2 ^ (-3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hz1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val z := le_trans m4 hz4
  have := truncOK_scale hzT hz1022 (k := 2 * ie - 1) (by omega) (by rw [← hcT]; exact hc1)
  rwa [← hcT] at this

end Mathri.Sinh
