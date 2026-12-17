/-
The exp fast path of the binary64 `tanh_in` on `1/8 ≤ a ≤ 20` (`thExpInK`): the numerator and
denominator of `mathri_tanh_cr`'s (`Mathri.Sinh.thExpNDK`, `N/D` within `2^-61` of `tanh a ≥ 1/9`),
the pair `(q0, ql)` of the quotient with the remainder `rem nh dh q0` (`thDivPIn`), then the last
step of `Mathri.Sinh.zStepTh_ok`. `ThDivPairGood rem`: the pair is within `2^-57·T` of `T`,
`|ql| ≤ 2^-6·T`, as `Mathri.Sinh.ThDivCRGood` asks of `cr`'s quotient; with FMA, the remainder
`fma(-q0, dh, nh)` (`fmaRemIn_good`, the proof of `Mathri.Sinh.thDivCR_spec`, on `Mathri.Sinh.thCR_ql`).
-/
module

public import Mathri.Sinh.F64.IN.FastThPoly
public import Mathri.Sinh.F64.TanhKernel
import Mathri.Sinh.F64.TanhDiv
import Mathri.Sinh.F64.CR.TanhZiv
import Mathri.Exp2.F64.CR.Fast
import Mathri.Sinh.F64.CR.TanhFastExp

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The one-division quotient and `zStepW` with constant width `2^-64` (with FMA). -/
noncomputable def thDiv1In (nh nl dh dl : Binary64) : Binary64 :=
  let inv := d64 wOne64 / dh
  let q0 := nh * inv
  let ql := (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * inv
  zStepW (d64 wE64) q0 ql

/-- What the exp fast path of `tanh_in` needs of its quotient step: on `ThND`, not finite or a
strict truncation of `T`. -/
def ThDivInGood (dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ (nh nl dh dl : Binary64) (T : ℝ), ThND nh nl dh dl T → T ≤ 1 →
    ¬ Fin64 (dv nh nl dh dl) ∨ TruncOK (dv nh nl dh dl) T

/-- **The one-division quotient with FMA keeps `ThDivInGood`.** -/
theorem thDiv1In_good : ThDivInGood thDiv1In := by
  intro nh nl dh dl T hND hT1
  have hT9 := hND.2.2.2.2.2.2.2.2.2.2.2
  have hT : 0 < T := by linarith only [hT9]
  obtain ⟨fq, fql, hqT, hql, -⟩ := thDiv1Pair_spec hND
  obtain ⟨fW, vW⟩ := wE64_spec
  exact zStepW_ok fq fql fW (s := T) (B := 63 / 2 ^ 70)
    (by rw [abs_of_pos hT]; linarith only [hT9])
    (by rw [vW]; norm_num)
    hqT
    (by rw [abs_of_pos hT]; linarith only [hql, hT9])
    (by rw [abs_of_pos hT]; linarith only [hT9])
    (by rw [abs_of_pos hT]; linarith only [hT1])

/-- The exp fast path of `tanh_in` around any kernel and quotient step, on `a`. -/
noncomputable def thExpInK (ker : Ker64) (dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64)
    (a : Binary64) : Binary64 :=
  let nd := thExpNDK ker a
  dv nd.1 nd.2.1 nd.2.2.1 nd.2.2.2

/-- **The exp fast path of `tanh_in`** on `1/8 ≤ a ≤ 20`, given the kernel's promise on `-2a`: a
strict truncation of `tanh a`, or not finite. -/
theorem thExpInK_spec {ker : Ker64} {dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64}
    (hdv : ThDivInGood dv) {a : Binary64} (h0 : 1 / 8 ≤ val a) (h1 : val a ≤ 20)
    (hK : E64KerOK (-(2 * val a) / Real.log 2) (ker (-(a + a)))) :
    ¬ Fin64 (thExpInK ker dv a) ∨ TruncOK (thExpInK ker dv a) (Real.tanh (val a)) :=
  hdv _ _ _ _ _ (thExpNDK_spec h0 h1 hK) (Real.tanh_lt_one _).le

end Mathri.Sinh
