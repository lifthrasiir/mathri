/-
The polynomial fast path of the binary64 `tanh_in` without FMA, on `2^-27 ≤ a < 1/8`
(`nfThPolyIn`): the pair `(a, a·(z·h₃))` of `mathri_tanh_cr`'s FMA-free path
(`Mathri.Sinh.nfThPolyCRF`), with the bounds of `Mathri.Sinh.nfThPolyCR_spec` (`nfThPolyL_pair`),
then the last step of `Mathri.Sinh.zStepTh_ok`, on the lemmas of `Mathri.Sinh.F64.NoFma.Poly`
(`Mathri.Sinh.nf_th_h5`, `Mathri.Sinh.nf_th_z`).
-/
module

public import Mathri.Sinh.F64.IN.FastThPoly
public import Mathri.Sinh.F64.NoFma.Poly
import Mathri.Sinh.F64.TanhSpec
import Mathri.Sinh.F64.CR.TanhFastPoly
import Mathri.Exp2.F64.CR.Fast
import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The low part `a·(z·h₃)` of the FMA-free polynomial path's pair, on `a`. -/
noncomputable def nfThPolyLIn (a : Binary64) : Binary64 :=
  let z := a * a
  let h3 := z * nfThH5 z + d64 wTC3
  a * (z * h3)

/-- The FMA-free polynomial fast path of `tanh_in`, on `a`. -/
noncomputable def nfThPolyIn (a : Binary64) : Binary64 :=
  zStepW (nfThPolyLIn a * d64 wEM11) a (nfThPolyLIn a)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 10000 in
/-- **The pair of the FMA-free polynomial path** on `2^-27 ≤ a < 1/8`, as in
`Mathri.Sinh.nfThPolyCR_spec`. -/
theorem nfThPolyL_pair {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8) :
    Fin64 (nfThPolyLIn a) ∧
      |val a + val (nfThPolyLIn a) - Real.tanh (val a)| ≤
        3 * (val a * val a ^ 2) / 2 ^ 53 + 1 / 2 ^ 196 ∧
      32 / 100 * (val a * val a ^ 2) ≤ -val (nfThPolyLIn a) ∧
      -val (nfThPolyLIn a) ≤ 35 / 100 * (val a * val a ^ 2) + 1 / 2 ^ 197 ∧
      1 / 2 ^ 28 ≤ Real.tanh (val a) ∧ Real.tanh (val a) ≤ 1 := by
  obtain ⟨ha0, aa, hs0, hs1, fz, ez', hz, az⟩ := nf_th_z fa h0 h1
  set s := val a ^ 2 with hsd
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  obtain ⟨f3, v3⟩ := tc3
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by rw [v3, abs_le]; constructor <;> norm_num
  obtain ⟨g5, d5, b5, a5⟩ := nf_th_h5 fz hz az hsp hs1
  simp only [nfThPolyLIn]
  obtain ⟨m3, e3, am3⟩ := rn_mul fz g5 az a5 (by norm_num)
  obtain ⟨g3, e3', -⟩ := rn_add m3 f3 am3 (c3.trans (by norm_num : (34 : ℝ) / 100 ≤ 1)) (by norm_num)
  obtain ⟨-, -, a3⟩ := nf_th_step hz hsp hs1 d5 b5 c3 (weaken_η e3) (weaken_η e3')
  obtain ⟨gw, ew, aw⟩ := rn_mul fz g3 az a3 (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_mul fa gw aa (B := 3) (by linarith only [aw]) (by norm_num)
  have e3'' := weaken_η e3'
  rw [v3] at e3''
  have d3 := nf_th_d3 ez' hsp hs1 d5 b5 (weaken_η e3) e3''
  -- `tanh a` against the exact polynomial
  have hp : |val a * (1 + val a ^ 2 * thP (val a ^ 2))| ≤ 1 := by
    have hP := abs_le.1 (thP_small (sq_nonneg (val a)) (by rw [← hsd]; exact hs1))
    rw [abs_mul, abs_of_pos ha0]
    have : |1 + val a ^ 2 * thP (val a ^ 2)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hP.1, hP.2, hs1, hsp, hsd]
    nlinarith only [this, ha0, h1, abs_nonneg (1 + val a ^ 2 * thP (val a ^ 2))]
  have g := tanh_poly_hb thR ha0.le h1.le hp (by
      rw [show val a * expSd (val a ^ 2) - val a * (1 + val a ^ 2 * thP (val a ^ 2)) *
        expCs (val a ^ 2) = val a * (expSd (val a ^ 2) - (1 + val a ^ 2 * thP (val a ^ 2)) *
        expCs (val a ^ 2)) by ring, thR_eq]
      ring) thR_abs
  rw [← hsd] at g
  have hP : -6004799503160661 / 2 ^ 54 + s * (val (d64 wTC5) + s * (val (d64 wTC7) +
      s * (val (d64 wTC9) + s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))) =
      thP s := by
    obtain ⟨-, v5⟩ := tc5
    obtain ⟨-, v7⟩ := tc7
    obtain ⟨-, v9⟩ := tc9
    obtain ⟨-, v11⟩ := tc11
    obtain ⟨-, v13⟩ := tc13
    obtain ⟨-, v15⟩ := tc15
    rw [v5, v7, v9, v11, v13, v15, thP]
  rw [← hP] at g
  push_cast at g
  have key := thCR_polyR3 h0 h1 hsd ez' b5 d3 (weaken_η ew) (weaken_η el) g
  exact ⟨gl, key⟩

/-- **The FMA-free polynomial fast path of `tanh_in`** on `2^-27 ≤ a < 1/8`: a strict truncation of
`tanh a`, or not finite. -/
theorem nfThPolyIn_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8) :
    ¬ Fin64 (nfThPolyIn a) ∨ TruncOK (nfThPolyIn a) (Real.tanh (val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hs0 : 1 / 2 ^ 54 ≤ val a ^ 2 := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ val a ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
    norm_num at this ⊢; linarith only [this]
  have hs1 : val a ^ 2 ≤ 1 / 64 := by nlinarith only [ha0, h1]
  obtain ⟨fl, k1, k2, k3, k4, k5⟩ := nfThPolyL_pair fa h0 h1
  exact zStepThPoly_ok fa fl h0 h1 hs0 hs1 k1 k2 k3 k4 k5

end Mathri.Sinh
