/-
The product by `1/π` of the binary64 `asinpi` and `acospi` (`ap64MulS`): `ap64Mul` with the
factors of the head product swapped, `(p, e) = IPh·H`, so that `H` may reach `π`
(`Mathri.Atan.prodF_spec` splits its first factor, which must stay below `2`).
`ap64MulS_spec`: for a pair `(H, L)` within `ε·T` of `T ≤ 4`, `|L| ≤ T/16`, the double-double
`(p, s)` is within `(ε + 30·2^-60)·T/π` of `T/π`; `mulS_sum`: from the fast path's pair of
`Mathri.Atan.ZivIn`, `RN(p + s)` is within an ulp of `T/π`.
-/
module

public import Mathri.Atanpi.F64.Fn
public import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.Atanpi.F64.Mul
import Mathri.Atan.F64.Comb
import Mathri.Atan.F64.SpecKer
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.RedEFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

set_option exponentiation.threshold 2000

/-- The double-double `(p, s)`, `p + s ≈ (H + L)/π`, of `k = (H, L)`, with `(p, e) = IPh·H`. -/
def ap64MulS (fm : Bool) (k : Binary64 × Binary64) : Binary64 × Binary64 :=
  let pe := a64ProdF fm (d64 wIPh) k.1
  (pe.1, pe.2 + (k.2 * d64 wIPh + k.1 * d64 wIPl))

/-- `ap64MulS` on a pair. -/
def ap64MulSIR {Γ : List Ty} (fm : Bool) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  -- [L, H, …], then [e, p, L, H, …]
  .unpack (names := ["h", "l"]) k (.unpack (names := ["p", "e"])
    (.note (.rem "(h + l)/pi as p + s: p + e = IPh*h exactly, s = e + l*IPh + h*IPl.")
      (a64ProdFIR fm (.f64 wIPh) (v# 1)))
    (.tcons (v# 1) (.tcons (.add64 (v# 0) (.add64 (.mul64 (v# 2) (.f64 wIPh))
      (.mul64 (v# 3) (.f64 wIPl)))) .tnil)))

theorem ap64MulSIR_eval (pool : Nat → Binary32) {Γ : List Ty} (fm : Bool) (k : Exp Γ (.tup [.f64, .f64]))
    (ρ : Env Γ) {H L : Binary64} (hk : k.evalP pool ρ = (H, L, ())) :
    (ap64MulSIR fm k).evalP pool ρ = ((ap64MulS fm (H, L)).1, (ap64MulS fm (H, L)).2, ()) := by
  change (Exp.unpack _ _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; unfold ap64MulS a64ProdF a64ProdFIR; cases fm <;> rfl

/-- **The product by `1/π`**: a pair within `ε·T` of `T ≤ 4`, `|L| ≤ T/16`, gives `(p, s)` within
`(ε + 30·2^-60)·T/π` of `T/π`. -/
theorem ap64MulS_spec (fm : Bool) {k : Binary64 × Binary64} {T ε : ℝ} (fH : Fin64 k.1)
    (fL : Fin64 k.2) (hT0 : 1 / 2 ^ 60 ≤ T) (hT1 : T ≤ 4) (hH0 : 0 ≤ val k.1) (hH2 : val k.1 ≤ 4)
    (hL : |val k.2| ≤ T / 16) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 54)
    (hK : |val k.1 + val k.2 - T| ≤ ε * T) :
    Fin64 (ap64MulS fm k).1 ∧ Fin64 (ap64MulS fm k).2 ∧
      |val (ap64MulS fm k).1 + val (ap64MulS fm k).2 - T * (1 / π)| ≤
        (ε + 30 / 2 ^ 60) * (T * (1 / π)) ∧
      |val (ap64MulS fm k).1 + val (ap64MulS fm k).2| ≤ 2 := by
  rcases k with ⟨H, L⟩
  dsimp only at fH fL hH0 hH2 hL hK ⊢
  obtain ⟨fIH, vIH⟩ := ipH_word
  obtain ⟨fIL, vIL⟩ := ipL_word
  obtain ⟨hpi, hip0, hip1⟩ := ip_close
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) hT0
  have hεT : ε * T ≤ T / 2 ^ 54 := by
    have := mul_le_mul_of_nonneg_right hε hT.le; linarith only [this]
  have hεT0 : 0 ≤ ε * T := mul_nonneg hε0 hT.le
  have K' := abs_le.1 hK
  have L' := abs_le.1 hL
  have hH1 : val H ≤ T * (17 / 16 + 1 / 2 ^ 54) := by linarith only [K'.2, L'.1, hεT]
  have hHlo : T * (15 / 16 - 1 / 2 ^ 54) ≤ val H := by linarith only [K'.1, L'.2, hεT]
  have hH64 : 1 / 2 ^ 64 ≤ |val H| := by
    rw [abs_of_nonneg hH0]; linarith only [hHlo, hT0]
  obtain ⟨fp, fe, hp, he⟩ := prodF_spec fm fIH fH (by rw [vIH]; norm_num) (by rw [vIH]; norm_num)
    (Or.inr (le_trans (by norm_num) hH64)) (by rw [abs_of_nonneg hH0]; linarith only [hH2])
  rw [abs_of_nonneg hH0, vIH, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 54),
    mul_comm (5734161139222659 / 2 ^ 54 : ℝ) (val H)] at hp he
  unfold ap64MulS
  dsimp only
  set p := (a64ProdF fm (d64 wIPh) H).1
  set e := (a64ProdF fm (d64 wIPh) H).2
  -- c1 = L·IPh, c2 = H·IPl, c3 = c1 + c2, s = e + c3
  obtain ⟨f1, v1⟩ := mul_ok fL fIH (by
    rw [vIH, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 54)]
    have := mul_le_mul_of_nonneg_right hL (by norm_num : (0 : ℝ) ≤ 5734161139222659 / 2 ^ 54)
    linarith only [this, hT1])
  obtain ⟨f2, v2⟩ := mul_ok fH fIL (by
    rw [vIL, abs_mul, abs_of_nonneg hH0, abs_of_neg (by norm_num : (-3193047846271019 / 2 ^ 107 : ℝ) < 0)]
    have := mul_le_mul_of_nonneg_right hH2 (by norm_num : (0 : ℝ) ≤ -(-3193047846271019 / 2 ^ 107))
    linarith only [this])
  have r1 := rn_err (val L * val (d64 wIPh))
  have r2 := rn_err (val H * val (d64 wIPl))
  rw [← v1, vIH] at r1
  rw [← v2, vIL] at r2
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  have b1 : |val (L * d64 wIPh)| ≤ 1 / 2 := by
    have hLI : |val L * (5734161139222659 / 2 ^ 54)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 54)]
      have := mul_le_mul_of_nonneg_right hL (by norm_num : (0 : ℝ) ≤ 5734161139222659 / 2 ^ 54)
      linarith only [this, hT1]
    rw [abs_le]; constructor <;> linarith only [r1'.1, r1'.2, abs_le.1 hLI, hLI]
  have b2 : |val (H * d64 wIPl)| ≤ 1 / 2 ^ 50 := by
    have hHI : |val H * (-3193047846271019 / 2 ^ 107)| ≤ 1 / 2 ^ 52 := by
      rw [abs_mul, abs_of_nonneg hH0, abs_of_neg (by norm_num : (-3193047846271019 / 2 ^ 107 : ℝ) < 0)]
      have := mul_le_mul_of_nonneg_right hH2 (by norm_num : (0 : ℝ) ≤ -(-3193047846271019 / 2 ^ 107))
      linarith only [this]
    rw [abs_le]; constructor <;> linarith only [r2'.1, r2'.2, abs_le.1 hHI, hHI]
  obtain ⟨f3, v3⟩ := add_ok f1 f2 (by
    have := abs_add_le (val (L * d64 wIPh)) (val (H * d64 wIPl)); linarith only [this, b1, b2])
  have r3 := rn_err (val (L * d64 wIPh) + val (H * d64 wIPl))
  rw [← v3] at r3
  have b3 : |val (L * d64 wIPh + H * d64 wIPl)| ≤ 1 := by
    have := abs_add_le (val (L * d64 wIPh)) (val (H * d64 wIPl))
    have r3' := abs_le.1 r3
    rw [abs_le]; constructor <;> linarith only [r3'.1, r3'.2, this, b1, b2, abs_le.1 b1, abs_le.1 b2]
  have hp' := abs_le.1 hp
  have he' := abs_le.1 he
  have bH : val H * (5734161139222659 / 2 ^ 54) ≤ 2 := by linarith only [hH2]
  have be : |val e| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hp'.1, hp'.2, he'.1, he'.2, bH, hH0]
  obtain ⟨f4, v4⟩ := add_ok fe f3 (by
    have := abs_add_le (val e) (val (L * d64 wIPh + H * d64 wIPl)); linarith only [this, be, b3])
  have r4 := rn_err (val e + val (L * d64 wIPh + H * d64 wIPl))
  rw [← v4] at r4
  have hrest := ap64_mul_rest (ip := 1 / π) hT0 hH0 hH1 hL hpi hip0 hp he r1 r2 r3 r4
  refine ⟨fp, f4, ?_, ?_⟩
  · have hip := (show (0 : ℝ) < 1 / π by positivity)
    have hd : |(val H + val L) * (1 / π) - T * (1 / π)| ≤ ε * T * (1 / π) := by
      rw [← sub_mul, abs_mul, abs_of_pos hip]; exact mul_le_mul_of_nonneg_right hK hip.le
    have e1 : (ε + 30 / 2 ^ 60) * (T * (1 / π)) = ε * T * (1 / π) + 30 / 2 ^ 60 * (T * (1 / π)) := by ring
    have g := abs_sub_le (val p + val (e + (L * d64 wIPh + H * d64 wIPl))) ((val H + val L) * (1 / π))
      (T * (1 / π))
    rw [e1]; linarith only [g, hd, hrest]
  · have hip := (show (0 : ℝ) < 1 / π by positivity)
    have hr' := abs_le.1 hrest
    have hHL : |val H + val L| ≤ T + T / 2 ^ 54 := by
      rw [abs_le]; constructor <;> linarith only [K'.1, K'.2, hεT, hεT0, hT]
    have hTi : T * (1 / π) ≤ T * (319 / 1000) := mul_le_mul_of_nonneg_left hip1 hT.le
    have hHLi : |(val H + val L) * (1 / π)| ≤ (T + T / 2 ^ 54) * (319 / 1000) := by
      rw [abs_mul, abs_of_pos hip]
      exact mul_le_mul hHL hip1 hip.le (by positivity)
    have hHLi' := abs_le.1 hHLi
    rw [abs_le]; constructor <;> linarith only [hr'.1, hr'.2, hHLi'.1, hHLi'.2, hTi, hT1, hT0]

/-- **The last rounding**: a fast path's pair around `T`, times `1/π` and
rounded, is within an ulp of `T/π` (`2^-60 ≤ T ≤ 7/2`). -/
theorem mulS_sum (fm : Bool) {k : Binary64 × Binary64} {T : ℝ} (hz : ZivIn k T) (hT0 : 1 / 2 ^ 60 ≤ T)
    (hT1 : T ≤ 7 / 2) :
    Fin64 (a64Sum (ap64MulS fm k)) ∧ |val (a64Sum (ap64MulS fm k)) - T * (1 / π)| ≤ ulp (T * (1 / π)) := by
  obtain ⟨fH, fL, hE, hL, -, -⟩ := hz
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) hT0
  rw [abs_of_pos hT] at hE hL
  have hE' := abs_le.1 hE
  have hL' := abs_le.1 hL
  obtain ⟨f1, f2, hM, hb⟩ := ap64MulS_spec fm fH fL (ε := 37 / 2 ^ 69) hT0 (by linarith only [hT1])
    (by linarith only [hE'.1, hL'.2, hT]) (by linarith only [hE'.2, hL'.1, hT1, hT])
    (by linarith only [hL, hT]) (by norm_num) (by norm_num) hE
  obtain ⟨fs, vs⟩ := a64Sum_spec f1 f2 hb
  have hip : (0 : ℝ) ≤ T * (1 / π) := mul_nonneg hT.le (by positivity)
  refine ⟨fs, vs ▸ sp64_faith hip ?_⟩
  have : (37 / 2 ^ 69 + 30 / 2 ^ 60 : ℝ) * (T * (1 / π)) ≤ T * (1 / π) / 2 ^ 54 := by
    linarith only [hip]
  linarith only [hM, this]

end Mathri.Atanpi
