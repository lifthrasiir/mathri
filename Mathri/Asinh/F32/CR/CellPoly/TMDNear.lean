/-
What the regions of `Mathri.Asinh.F32.CR.CellPoly.Cert` say about an input `x` whose word is not
checked directly: no point `g` of the 25-bit grid lies within `3·2^-50·F` of `F = F(x)`, as `x`
would otherwise lie within the margin of the lane `G(g)` (`hyp_far`, `tanh_far`).
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.LaneReal
public import Mathri.F32.HypPt
import Mathri.F32.Grid
import Mathri.Log.F32.CR.TMDMid

@[expose] public section

namespace Mathri.Asinh.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `x = n·2^e` with `0 < n < 2^24`. -/
private theorem nat_of_grid {x : Binary32} (hx : Fin32 x) (hy0 : 0 < val x) :
    ∃ (n : ℕ) (e : ℤ), val x = n * 2 ^ e ∧ n < 2 ^ 24 ∧ -149 ≤ e := by
  obtain ⟨m, e, hy, hm, he⟩ := onGrid_val hx
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) (zpow_pos (by norm_num) _).le
    linarith only [this, hy, hy0]
  refine ⟨m.toNat, e, ?_, by have := (abs_lt.1 hm).2; omega, he⟩
  rw [hy, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]

/-- `0 < F` from `|F - μ| ≤ 3·2^-50·F`, `0 < μ`. -/
private theorem pos_of_near {F μ : ℝ} (hμ0 : 0 < μ) (hd : |F - μ| ≤ 3 / 2 ^ 50 * F) : 0 < F := by
  obtain ⟨d1, -⟩ := abs_le.1 hd
  linarith only [d1, hμ0]

/-- **No point of a region of `sinh` or `cosh` near `F`**: `G(F) = x` with the word of `x` not
checked directly lies in no lane's margin. -/
theorem hyp_far {sg : Bool} {known : ℕ → Bool} {R : RegionH} {Km k kp kn i : ℕ}
    (hok : Cert.HypOK R sg known Km k kp kn)
    (hK : 3 * 2 ^ 10 * (if sg then 2 ^ k else 2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 32)
    (hk : k ≤ 19) (hi : i < 2 ^ 24) (hJ : i < R.nb * 2 ^ 16)
    (x : Binary32) (hx : Fin32 x) (hnk : known (ExecFloat.Binary.toNatBits x) = false)
    {F : ℝ} (hGF : hyp sg F = val x)
    (hd : |F - ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ k / 2 ^ 37| ≤ 3 / 2 ^ 50 * F) : False := by
  set μ := ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ k / 2 ^ 37 with hμdef
  have hμ0 : 0 < μ := by positivity
  have hμk : μ < 2 ^ k / 2 ^ 12 := by
    have : ((2 ^ 24 + i : ℕ) : ℝ) < 2 ^ 25 := by
      have : 2 ^ 24 + i < 2 ^ 25 := by omega
      exact_mod_cast this
    rw [hμdef, div_lt_div_iff₀ (by norm_num) (by norm_num)]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith only [this, h2k]
  have hmar := margin_lane hK hk hμ0 hμk hd
  rw [hGF] at hmar
  have hy0 : 0 < val x := hGF ▸ hyp_pos sg (pos_of_near hμ0 hd)
  obtain ⟨n, e, hn, hn24, he⟩ := nat_of_grid hx hy0
  have hc := constEnc hok
  rw [show (96 : ℕ) = R.C.P by rw [hok.P]] at hc
  have hV := region_val hok i
  rw [← hμdef] at hV
  have hmk : (Km : ℝ) / 2 ^ 60 * hyp sg μ ≤ (R.C.K : ℝ) / 2 ^ R.C.M * hyp sg μ := by
    rw [hok.K, hok.M]
  have hmx : (Km : ℝ) / 2 ^ 60 * hyp sg μ ≤ (R.Kx : ℝ) / 2 ^ R.Mx * hyp sg μ := by
    rw [hok.Kx, hok.Mx]
  rw [hn] at hmar
  by_cases hJh : i ∈ R.hard
  · obtain ⟨dd, N, E, hnear, hl⟩ := hok.near i hJh
    obtain ⟨hv', hN2, hN1⟩ := RegionH.near hok.ok hok.parts hc hnear hV hmk he hn24 hmar
    rw [← Mathri.Log.F32.CR.word_of_near x hx hy0 (hn.trans hv') hN2 hN1, hnk] at hl
    exact absurd hl (by decide)
  · exact RegionH.far hok.ok hok.pt hok.parts hc (by rwa [hok.len]) hJh hV hmk hmx he hn24 hmar

/-- **No point of a region of `tanh` near `F`**: `tanh F = x` with the word of `x` not checked
directly lies in no lane's margin. -/
theorem tanh_far {known : ℕ → Bool} {R : RegionT} {Km k i : ℕ} (hok : Cert.TanhOK R known Km k)
    (hK : 3 * 2 ^ 10 * (2 ^ 11 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 31)
    (hk : k ≤ 15) (hi : i < 2 ^ 24) (hJ : i < R.nb * 2 ^ R.cs.length)
    (x : Binary32) (hx : Fin32 x) (hnk : known (ExecFloat.Binary.toNatBits x) = false)
    {F : ℝ} (hGF : Real.tanh F = val x)
    (hd : |F - ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ k / 2 ^ 36| ≤ 3 / 2 ^ 50 * F) : False := by
  set μ := ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 with hμdef
  have hμ0 : 0 < μ := by positivity
  have hμk : μ < 2 ^ k / 2 ^ 11 := by
    have : ((2 ^ 24 + i : ℕ) : ℝ) < 2 ^ 25 := by
      have : 2 ^ 24 + i < 2 ^ 25 := by omega
      exact_mod_cast this
    rw [hμdef, div_lt_div_iff₀ (by norm_num) (by norm_num)]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith only [this, h2k]
  have hmar := margin_lane_tanh hK hk hμ0 hμk hd
  rw [hGF] at hmar
  have hy0 : 0 < val x := hGF ▸ tanh_pos_of_pos (pos_of_near hμ0 hd)
  obtain ⟨n, e, hn, hn24, he⟩ := nat_of_grid hx hy0
  have hc := constEncTanh hok
  rw [show (96 : ℕ) = R.C.P by rw [hok.P]] at hc
  have hμz : μ = 2 ^ k / 2 ^ 12 + i * (2 ^ k / 2 ^ 36) := by rw [hμdef]; push_cast; ring
  rw [hμz] at hmar
  have hmk : (Km : ℝ) / 2 ^ 60 * Real.tanh (2 ^ k / 2 ^ 12 + i * (2 ^ k / 2 ^ 36)) ≤
      (R.C.K : ℝ) / 2 ^ R.C.M * Real.tanh (2 ^ k / 2 ^ 12 + i * (2 ^ k / 2 ^ 36)) := by
    rw [hok.K, hok.M]
  have hmx : (Km : ℝ) / 2 ^ 60 * Real.tanh (2 ^ k / 2 ^ 12 + i * (2 ^ k / 2 ^ 36)) ≤
      (R.Kx : ℝ) / 2 ^ R.Mx * Real.tanh (2 ^ k / 2 ^ 12 + i * (2 ^ k / 2 ^ 36)) := by
    rw [hok.Kx, hok.Mx]
  rw [hn] at hmar
  by_cases hJh : i ∈ R.hard
  · obtain ⟨dd, N, hnear, hl⟩ := hok.near i hJh
    obtain ⟨hv', hN2, hN1⟩ := RegionT.near hok.ok hok.parts hc hnear hmk he hn24 hmar
    rw [← Mathri.Log.F32.CR.word_of_near x hx hy0 (hn.trans hv') hN2 hN1, hnk] at hl
    exact absurd hl (by decide)
  · exact RegionT.far hok.ok hok.pt hok.parts hc hJ hJh hmk hmx he hn24 hmar

end Mathri.Asinh.F32.CR.CellPoly
