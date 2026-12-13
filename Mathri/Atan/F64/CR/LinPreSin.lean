/-
`ArcPreAsin` on `2^-26 ≤ |x| < 1` and `ArcPreAcos` on `2^-55 ≤ |x| < 1`, for data that passes
`ArcAccInst`: the angle `θ` is near `arcsin a·F` or `arccos a·F` (`arcSinTheta_lo`,
`arcSinTheta_hi`), so each shape of `V` lies in `[2^134, 2^192)`.
-/
module

public import Mathri.Atan.F64.CR.LinPre

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **`ArcPreAsin` on the domain of `asin`'s accurate path.** -/
theorem arcPreAsin_of {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) (hhi : |val x| < 1) :
    ArcPreAsin D (ExecFloat.Binary.toNatBits x) := by
  have hlo' : 1 / 2 ^ 55 ≤ |val x| := le_trans (by norm_num) hlo
  refine ⟨arcPreSin_of hD hx hlo' hhi, ?_⟩
  obtain ⟨hn, -, -, -, hA, -⟩ := arc_word hx hlo'
  have ha1 := arc_word_lt1 hx hhi hn
  obtain ⟨hw1, hw2⟩ := arc_word_isq hx
  unfold asinV arcSinTheta
  split_ifs with h
  · obtain ⟨hθ, -, h2, h3⟩ := arcSinTheta_lo hD hA hlo' (hw1 h)
    exact arc_v_id (h3 (le_trans (by norm_num) hlo)) h2 hθ
  · obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    exact arc_v_sub (le_trans (by norm_num) h1) h2 le_rfl (by linarith only [pi_pos]) hθ (arc_pi' hD).1

/-- **`ArcPreAcos` on the domain of `acos`'s accurate path.** -/
theorem arcPreAcos_of {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    ArcPreAcos D (ExecFloat.Binary.toNatBits x) := by
  refine ⟨arcPreSin_of hD hx hlo hhi, ?_⟩
  obtain ⟨hn, -, -, -, hA, -⟩ := arc_word hx hlo
  have ha1 := arc_word_lt1 hx hhi hn
  obtain ⟨hw1, hw2⟩ := arc_word_isq hx
  have hpi := arc_pi' hD
  unfold acosV arcSinTheta
  split_ifs with hs h h
  · obtain ⟨hθ, h0, h2, -⟩ := arcSinTheta_lo hD hA hlo (hw1 h)
    exact arc_v_add h0 h2 hθ hpi.1
  · obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    exact arc_v_sub (le_trans (by norm_num) h1) h2 (by linarith only [pi_pos]) le_rfl hθ hpi.2
  · obtain ⟨hθ, h0, h2, -⟩ := arcSinTheta_lo hD hA hlo (hw1 h)
    exact arc_v_sub h0 h2 le_rfl (by linarith only [pi_pos]) hθ hpi.1
  · obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    exact arc_v_id h1 h2 hθ

end Mathri.Atan
