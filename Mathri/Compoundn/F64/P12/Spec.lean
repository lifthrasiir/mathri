/-
The binary64 `compoundn` within `2^12` ulp (`Mathri.Compoundn.cqMagW`), with no axiom: `pow`'s `p12`
exponent (`pq_exp`) on `t = fma(nd, Lk, RN(nd·ck))` (`cq_t`: within `5.001u·|nd·ℓ| + 2^-1000` of
`nd·ℓ`, `ℓ = log2(1 + x)`, by `cq_t_real` and the pair of `cq_pair`), for `2^-450 ≤ |x|` and
`|n| ≤ 2^53` (`(double)n` is exact there); beyond, `compoundn_p0`'s core.
-/
module

public import Mathri.Compoundn.F64.P12.Err
public import Mathri.Compoundn.F64.P0.Spec
import Mathri.Pow.F64.P12.Core
import Mathri.Pow.F64.P12.Spec
import Mathri.Pow.F64.Core
import Mathri.Log2.F64.Spec
import Mathri.Exp2.Spec
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Exp2 (E64Words E64Inst Exp2Spec64)
open Mathri.Log2 (LQ64Words LQ64Inst L64Words L64Inst)

set_option exponentiation.threshold 2000

set_option maxRecDepth 10000 in
/-- **The exponent**: `t` within `5.001u·|X| + 2^-1000` of `X = nd·log2(1 + x)`. -/
theorem cq_t {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {x : Binary64} (hx : Fin64 x)
    (hl : -1 < val x) (ht : ¬ (absW x).toNat < wTiny) {nd : Binary64} (fn : Fin64 nd)
    (hy : |val nd| ≤ 2 ^ 53) :
    Fin64 (cqT P x nd) ∧ |val (cqT P x nd) - val nd * Mathri.Log2p1.log2p1R (val x)| ≤
      5001 / 1000 / 2 ^ 53 * |val nd * Mathri.Log2p1.log2p1R (val x)| + 1 / 2 ^ 1000 := by
  obtain ⟨fL, fq, hL, hq, hℓ⟩ := cq_pair hI hx hl ht
  set ℓ := Mathri.Log2p1.log2p1R (val x)
  set Lk := (cqLK P x).1
  set ck := (cqLK P x).2
  have hLk : |val Lk| ≤ 4096 := by
    have e : val Lk = (val Lk + val ck - ℓ) - val ck + ℓ := by ring
    have h1 := abs_add_le ((val Lk + val ck - ℓ) - val ck) ℓ
    have h2 := abs_sub (val Lk + val ck - ℓ) (val ck)
    have h3 : 40005 / 10000 / 2 ^ 53 * |ℓ| ≤ 40005 / 10000 / 2 ^ 53 * 2048 :=
      mul_le_mul_of_nonneg_left hℓ (by norm_num)
    have h6 : |ℓ| / 2 ^ 20 ≤ 2048 / 2 ^ 20 := div_le_div_of_nonneg_right hℓ (by norm_num)
    rw [e]
    linarith only [h1, h2, hL, hq, h3, h6, hℓ]
  have hnd : |val nd| ≤ 2 ^ 64 := hy.trans (by norm_num)
  have hp : |val nd * val ck| ≤ 2 ^ 64 := by
    rw [abs_mul]
    have h6 : |val ck| ≤ 1 := hq.trans (by linarith only [hℓ])
    calc |val nd| * |val ck| ≤ 2 ^ 53 * 1 := mul_le_mul hy h6 (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ 64 := by norm_num
  obtain ⟨fp, vp⟩ := mul_ok fn fq hp
  have hpe := roundAt_err (val nd * val ck)
  rw [u_eq, ← vp] at hpe
  have hpb : |val (nd * ck)| ≤ 2 ^ 65 := by
    have h1 := abs_sub_abs_le_abs_sub (val (nd * ck)) (val nd * val ck)
    have h8 : η ≤ 1 := by
      rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h9 : (2 : ℝ) ^ 64 + 1 / 9007199254740992 * 2 ^ 64 + 1 ≤ 2 ^ 65 := by norm_num
    linarith only [h1, hpe, hp, h8, h9]
  have hbig : |val nd * val Lk + val (nd * ck)| ≤ 2 ^ (1023 : ℤ) := by
    have h1 : |val nd * val Lk| ≤ 2 ^ 53 * 4096 := by
      rw [abs_mul]; exact mul_le_mul hy hLk (abs_nonneg _) (by positivity)
    have := abs_add_le (val nd * val Lk) (val (nd * ck))
    have h2 : (2 : ℝ) ^ 53 * 4096 + 2 ^ 65 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, h1, hpb, h2]
  have ft : Fin64 (cqT P x nd) := fma_fin fn fL fp hbig
  refine ⟨ft, ?_⟩
  have hv : val (cqT P x nd) = Model.roundAt fmt (val nd * val Lk + val (nd * ck)) := fma_val ft
  have ht' := roundAt_err (val nd * val Lk + val (nd * ck))
  rw [u_eq] at ht'
  refine cq_t_real (Y := val nd) (Lk := val Lk) (q := val ck) (P := val (nd * ck)) hL hq hnd
    (by convert hpe using 3; norm_num) ?_
  rw [hv]
  convert ht' using 3
  norm_num

set_option maxRecDepth 10000 in
/-- **The core below `|n| = 2^53`**: within `2^12` ulp of `(1 + x)^nd`. -/
theorem cqMagS_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1) {x : Binary64} (hx : Fin64 x) (hl : -1 < val x)
    (ht : ¬ (absW x).toNat < wTiny) {nd : Binary64} (fn : Fin64 nd) (hy : |val nd| ≤ 2 ^ 53) :
    Close64 (cqMagS P W T x nd) ((1 + val x) ^ val nd) 12 := by
  have hx1 : 0 < 1 + val x := by linarith only [hl]
  rw [pd_rpow hx1]
  obtain ⟨ft, htb⟩ := cq_t hI hx hl ht fn hy
  exact pq_exp hE ft htb

set_option maxRecDepth 100000 in
/-- **The core's word**: below `2^63` and within `2^12` ulp of `(1 + x)^n`, or `+∞` past the
largest finite value. -/
theorem cqMagW_p12 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE2 : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1)
    {L : L64Words} {c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9' : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9')
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {x : Binary64} {n : BitVec 64}
    (hd : CompoundnDom64 x n) :
    (cqMagW P W T L E x n).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (cqMagW P W T L E x n)) ((1 + val x) ^ n.toInt) 12 := by
  obtain ⟨hx, hl, hx0, hn⟩ := hd
  have hx1 : 0 < 1 + val x := by linarith only [hl]
  have hr0 : 0 < (1 + val x) ^ n.toInt := zpow_pos hx1 _
  unfold cqMagW
  by_cases hf : cqFast x n = true
  · rw [ite_eq_left hf]
    have hk : ¬ (absW x).toNat < (BitVec.ofNat 64 wTiny).toNat ∧ pqnSmall n = true := by
      unfold cqFast at hf
      by_cases ht : (absW x).toNat < (BitVec.ofNat 64 wTiny).toNat
      · rw [ite_eq_left (decide_eq_true ht)] at hf
        exact absurd hf (by decide)
      · rw [ite_eq_right (by simpa using ht)] at hf
        exact ⟨ht, hf⟩
    obtain ⟨ht, hf⟩ := hk
    have hw : (BitVec.ofNat 64 wTiny).toNat = wTiny := by decide
    rw [hw] at ht
    have hn53 := pqnSmall_spec hf
    obtain ⟨fc, vc⟩ := cvt64_spec n
    have hv : val (cvt64F n) = (n.toInt : ℝ) := by
      rw [vc, roundAt_of_onGrid]
      have := onGrid_of_int_le n.toInt 0 hn53 (by norm_num)
      simpa using this
    have h := cqMagS_spec hI hE2 hx hl ht fc (by rw [hv]; exact_mod_cast hn53)
    rw [hv, Real.rpow_intCast] at h
    refine ⟨?_, close64_absP hr0 h⟩
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  · rw [ite_eq_right hf]
    obtain ⟨hm, hc⟩ := cnMagW_p0 (nf := false) hL hE ⟨hx, hl, hx0, hn⟩
    exact ⟨hm, close64_mono hc (by norm_num)⟩

/-- **`compoundn` within `2^12` ulp**, with no axiom. -/
theorem compoundn_p12 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE2 : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1)
    {L : L64Words} {c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9' : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9')
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) :
    CompoundnSpec64 (compoundnG (cqMagW P W T L E)) 12 := by
  refine ⟨fun x n hd => ?_, compoundnG_ends _⟩
  rw [compoundnG_dom _ hd]
  exact (cqMagW_p12 hI hE2 hL hE hd).2

end Mathri.Compoundn
