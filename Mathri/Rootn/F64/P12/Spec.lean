/-
The binary64 `rootn` within `2^12` ulp (`Mathri.Rootn.rqMagW`), with no axiom: `pow`'s `p12` exponent
(`pq_t_real`, `pq_exp`) on `t = RN(log2 a / n)`, one rounding of `log2 a / n` for `|n| ≤ 2^53`
(`(double)n` is exact there); beyond, `rootn_p0`'s core.
-/
module

public import Mathri.Rootn.F64.P12.Fn
public import Mathri.Rootn.F64.P0.Spec
import Mathri.Pow.F64.P12.Core
import Mathri.Pow.F64.ShellR
import Mathri.Pow.F64.P0.Spec
public import Mathri.Log2.F64.P1.Kernel
public import Mathri.Exp2.Spec
import Mathri.Pow.F64.P12.Spec
import Mathri.Pow.F64.Core
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow

set_option exponentiation.threshold 2000
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Exp2 (E64Words E64Inst Exp2Spec64)
open Mathri.Log2 (LQ64Words LQ64Inst L64Words L64Inst)

set_option maxRecDepth 10000 in
/-- **The exponent**: `t = RN(L/n)` within `5.001u·|X| + 2^-1000` of `X = log2 a / n`. -/
theorem rq_t {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {ax : BitVec 64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) {nd : Binary64} (fn : Fin64 nd)
    (h1 : 1 ≤ |val nd|) (_hy : |val nd| ≤ 2 ^ 53) :
    Fin64 (p12Log P ax / nd) ∧ |val (p12Log P ax / nd) - 1 / val nd * Real.logb 2 (val (ofW64 ax))| ≤
      5001 / 1000 / 2 ^ 53 * |1 / val nd * Real.logb 2 (val (ofW64 ax))| + 1 / 2 ^ 1000 := by
  obtain ⟨fL, hL⟩ := pq_log hI hx hpos
  have hlog := Mathri.Log2.abs_logb2_le64 hx hpos
  set ℓ := Real.logb 2 (val (ofW64 ax))
  set L := p12Log P ax
  have hLb : |val L| ≤ 1075 := by
    have := abs_le_of_sub hL
    linarith only [this, hlog, abs_nonneg ℓ]
  have hn0 : val nd ≠ 0 := by intro h; rw [h, abs_zero] at h1; norm_num at h1
  have hq : |val L / val nd| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_div]
    have h2 : |val L| / |val nd| ≤ |val L| := div_le_self (abs_nonneg _) h1
    exact (h2.trans hLb).trans (le_trans (by norm_num : (1075 : ℝ) ≤ 2 ^ (11 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have ft : Fin64 (L / nd) := div_fin fL fn hn0 hq
  refine ⟨ft, ?_⟩
  rw [div_val fn ft]
  have he := roundAt_err (val L / val nd)
  rw [u_eq] at he
  have hY : |1 / val nd| ≤ 2 ^ 64 := by
    rw [abs_div, abs_one]
    exact (div_le_self zero_le_one h1).trans (by norm_num)
  refine pq_t_real (Y := 1 / val nd) hL hY ?_
  rw [one_div_mul_eq_div]
  convert he using 3; norm_num [one_div_mul_eq_div]

set_option maxRecDepth 10000 in
/-- **The core below `|n| = 2^53`**: within `2^12` ulp of `a^(1/n)`. -/
theorem rqMagS_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1) {ax : BitVec 64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) {nd : Binary64} (fn : Fin64 nd)
    (h1 : 1 ≤ |val nd|) (hy : |val nd| ≤ 2 ^ 53) :
    Close64 (rqMagS P W T ax nd) (val (ofW64 ax) ^ (1 / val nd)) 12 := by
  rw [pd_rpow hpos]
  obtain ⟨ft, ht⟩ := rq_t hI hx hpos fn h1 hy
  exact pq_exp hE ft ht

set_option maxRecDepth 100000 in
/-- **The core's word**: below `2^63` and within `2^12` ulp of `|x|^(1/n)`, or `+∞` past the
largest finite value. -/
theorem rqMagW_p12 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE2 : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1)
    {L : L64Words} {c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9' : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9')
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {ax : BitVec 64} {n : BitVec 64}
    (hn : n ≠ 0) (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) :
    (rqMagW P W T L E ax n).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (rqMagW P W T L E ax n)) (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt)) 12 := by
  unfold rqMagW
  by_cases hs : pqnSmall n = true
  · rw [ite_eq_left hs]
    have hn53 := pqnSmall_spec hs
    obtain ⟨fc, vc⟩ := cvt64_spec n
    have hv : val (cvt64F n) = (n.toInt : ℝ) := by
      rw [vc, roundAt_of_onGrid]
      have := onGrid_of_int_le n.toInt 0 hn53 (by norm_num)
      simpa using this
    have hn1 : 1 ≤ |(n.toInt : ℝ)| := by
      have : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by simpa using h))
      exact_mod_cast Int.one_le_abs this
    have hr0 : 0 < val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) := Real.rpow_pos_of_pos hpos _
    have h := rqMagS_spec hI hE2 hx hpos fc (by rw [hv]; exact hn1)
      (by rw [hv]; exact_mod_cast hn53)
    rw [hv] at h
    refine ⟨?_, close64_absP hr0 h⟩
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  · rw [ite_eq_right hs]
    obtain ⟨hm, hc⟩ := rtMagW_p0 (nf := false) hL hE hn hx hpos
    exact ⟨hm, close64_mono hc (by norm_num)⟩

/-- **`rootn` within `2^12` ulp**, with no axiom. -/
theorem rootn_p12 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE2 : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1)
    {L : L64Words} {c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9' : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9')
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) :
    RootnSpec64 (rootnG (rqMagW P W T L E)) 12 := by
  refine ⟨fun x n hd => ?_, rootnG_ends _⟩
  refine (rootnG_dom _ (fun z r => r ≠ 0 ∧ Close64 z r 12)
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close64_neg hm h.1 h.2⟩)
    (fun hn ax h1 h2 => ?_) hd).2
  obtain ⟨hm, hc⟩ := rqMagW_p12 hI hE2 hL hE hn h1 h2
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

end Mathri.Rootn
