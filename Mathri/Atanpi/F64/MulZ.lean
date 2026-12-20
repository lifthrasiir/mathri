/-
The product by `1/π` of the correctly rounded binary64 `atanpi`, `asinpi`, `acospi` and `atan2pi`
(`ap64MulZ`): the fast path's pair `(H, L)` made canonical by Fast2Sum (`a64F2S`), then
`ap64MulS`. With `|L| ≤ 2^-50·T` after Fast2Sum, the product adds at most `2^-72` relative
(`ap64_mul_rest2` and `ip_close2` in `Mathri.Atanpi.F64.MulZReal`), so a pair of
`Mathri.Atan.ZivIn` around `T` (within `37·2^-69`) gives one within `37·2^-68` around `T/π`, which
Ziv's test `ziv62` takes (`mulZ_ziv`).
-/
module

public import Mathri.Atanpi.F64.MulS
import Mathri.Atanpi.F64.Mul
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.RedEFT
import Mathri.F64.Exact
import Mathri.Atanpi.F64.MulZReal

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

set_option exponentiation.threshold 2000

/-- The pair `(p, s)`, `p + s ≈ (H + L)/π`, of `k = (H, L)` made canonical first. -/
def ap64MulZ (fm : Bool) (k : Binary64 × Binary64) : Binary64 × Binary64 :=
  ap64MulS fm (a64F2S k.1 k.2)

/-- What Ziv's test `ziv62` asks of `(h, l)` around `y`. -/
def ZivIn62 (k : Binary64 × Binary64) (y : ℝ) : Prop :=
  Fin64 k.1 ∧ Fin64 k.2 ∧ |val k.1 + val k.2 - y| ≤ 37 / 2 ^ 68 * |y| ∧
    |val k.2| ≤ 1 / 2 ^ 12 * |y| ∧ 1 / 2 ^ 61 ≤ |y| ∧ |y| ≤ 2048

/-- **The product by `1/π`, canonical input**: a pair within `ε·T` of `T ≤ 4` with
`|L| ≤ T/2^50` gives `(p, s)` within `(ε + 2^-72)·T/π` of `T/π`, `|s| ≤ T/2^20`. -/
theorem ap64MulS_spec2 (fm : Bool) {k : Binary64 × Binary64} {T ε : ℝ} (fH : Fin64 k.1)
    (fL : Fin64 k.2) (hT0 : 1 / 2 ^ 60 ≤ T) (hT1 : T ≤ 7 / 2) (hH0 : 0 ≤ val k.1)
    (hH1 : val k.1 ≤ T * (1 + 1 / 2 ^ 50)) (hHlo : T / 2 ≤ val k.1)
    (hL : |val k.2| ≤ T / 2 ^ 50) (hK : |val k.1 + val k.2 - T| ≤ ε * T) :
    Fin64 (ap64MulS fm k).1 ∧ Fin64 (ap64MulS fm k).2 ∧
      |val (ap64MulS fm k).1 + val (ap64MulS fm k).2 - T * (1 / π)| ≤
        (ε + 1 / 2 ^ 72) * (T * (1 / π)) ∧
      |val (ap64MulS fm k).2| ≤ T / 2 ^ 20 := by
  rcases k with ⟨H, L⟩
  dsimp only at fH fL hH0 hH1 hHlo hL hK ⊢
  obtain ⟨fIH, vIH⟩ := ipH_word
  obtain ⟨fIL, vIL⟩ := ipL_word
  obtain ⟨-, hip0, hip1⟩ := ip_close
  have hpi := ip_close2
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) hT0
  have L' := abs_le.1 hL
  have hH2 : val H ≤ 4 := by linarith only [hH1, hT1]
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
  have hLs : |val L| ≤ 1 / 2 ^ 40 := by
    have : T / 2 ^ 50 ≤ 1 / 2 ^ 40 := by linarith only [hT1]
    linarith only [hL, this]
  obtain ⟨f1, v1⟩ := mul_ok fL fIH (by
    rw [vIH, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 54)]
    have := mul_le_mul_of_nonneg_right hLs (by norm_num : (0 : ℝ) ≤ 5734161139222659 / 2 ^ 54)
    linarith only [this])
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
  have b1 : |val (L * d64 wIPh)| ≤ 1 / 2 ^ 40 := by
    have hLI : |val L * (5734161139222659 / 2 ^ 54)| ≤ 1 / 2 ^ 41 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 54)]
      have := mul_le_mul_of_nonneg_right hLs (by norm_num : (0 : ℝ) ≤ 5734161139222659 / 2 ^ 54)
      linarith only [this]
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
  have hrest := ap64_mul_rest2 (ip := 1 / π) hT0 hH0 hH1 hL hpi hip0 hp he r1 r2 r3 r4
  refine ⟨fp, f4, ?_, ?_⟩
  · have hip := (show (0 : ℝ) < 1 / π by positivity)
    have hd : |(val H + val L) * (1 / π) - T * (1 / π)| ≤ ε * T * (1 / π) := by
      rw [← sub_mul, abs_mul, abs_of_pos hip]; exact mul_le_mul_of_nonneg_right hK hip.le
    have e1 : (ε + 1 / 2 ^ 72) * (T * (1 / π)) = ε * T * (1 / π) + 1 / 2 ^ 72 * (T * (1 / π)) := by ring
    have g := abs_sub_le (val p + val (e + (L * d64 wIPh + H * d64 wIPl))) ((val H + val L) * (1 / π))
      (T * (1 / π))
    rw [e1]; linarith only [g, hd, hrest]
  · -- `|s| ≤ (|e| + |c3|)(1 + 2^-53) + 2^-200`, `|e| ≤ 2^-22·H`, `|c3|` tiny
    have bE : |val e| ≤ T / 2 ^ 22 := by
      rw [abs_le]; constructor <;> linarith only [hp'.1, hp'.2, he'.1, he'.2, hH0, hH1, hT0, hT1]
    have bE' := abs_le.1 bE
    have hLI : |val L * (5734161139222659 / 2 ^ 54)| ≤ T / 2 ^ 51 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 54)]
      have := mul_le_mul_of_nonneg_right hL (by norm_num : (0 : ℝ) ≤ 5734161139222659 / 2 ^ 54)
      linarith only [this, hT]
    have hHI : |val H * (-3193047846271019 / 2 ^ 107)| ≤ T / 2 ^ 54 := by
      rw [abs_mul, abs_of_nonneg hH0, abs_of_neg (by norm_num : (-3193047846271019 / 2 ^ 107 : ℝ) < 0)]
      have := mul_le_mul_of_nonneg_right hH1 (by norm_num : (0 : ℝ) ≤ -(-3193047846271019 / 2 ^ 107))
      linarith only [this, hT]
    have a1 := abs_sub_abs_le_abs_sub (val (L * d64 wIPh)) (val L * (5734161139222659 / 2 ^ 54))
    have a2 := abs_sub_abs_le_abs_sub (val (H * d64 wIPl)) (val H * (-3193047846271019 / 2 ^ 107))
    have bc1 : |val (L * d64 wIPh)| ≤ T / 2 ^ 50 := by linarith only [a1, r1, hLI, hT0]
    have bc2 : |val (H * d64 wIPl)| ≤ T / 2 ^ 53 := by linarith only [a2, r2, hHI, hT0]
    have g12 := abs_add_le (val (L * d64 wIPh)) (val (H * d64 wIPl))
    have a3 := abs_sub_abs_le_abs_sub (val (L * d64 wIPh + H * d64 wIPl))
      (val (L * d64 wIPh) + val (H * d64 wIPl))
    have bc3 : |val (L * d64 wIPh + H * d64 wIPl)| ≤ T / 2 ^ 48 := by
      linarith only [a3, r3, g12, bc1, bc2, hT0]
    have gec := abs_add_le (val e) (val (L * d64 wIPh + H * d64 wIPl))
    have a4 := abs_sub_abs_le_abs_sub (val (e + (L * d64 wIPh + H * d64 wIPl)))
      (val e + val (L * d64 wIPh + H * d64 wIPl))
    linarith only [a4, r4, gec, bE, bc3, hT0]

/-- **The fast path's pair times `1/π`, for Ziv's test**: a pair of `ZivIn` around `T`,
`2^-59 ≤ T ≤ 7/2`, gives through `ap64MulZ` a pair of `ZivIn62` around `T/π`. -/
theorem mulZ_ziv (fm : Bool) {k : Binary64 × Binary64} {T : ℝ} (hz : ZivIn k T)
    (hT0 : 1 / 2 ^ 59 ≤ T) (hT1 : T ≤ 7 / 2) : ZivIn62 (ap64MulZ fm k) (T * (1 / π)) := by
  obtain ⟨fH, fL, hE, hL, -, -⟩ := hz
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) hT0
  rw [abs_of_pos hT] at hE hL
  have hE' := abs_le.1 hE
  have hL' := abs_le.1 hL
  have hH0 : T * (1 - 1 / 2 ^ 11) ≤ val k.1 := by linarith only [hE'.1, hL'.2, hT]
  obtain ⟨fh, fl, vh, vs⟩ := f2s_spec fH fL (by linarith only [hH0, hT0])
    (by linarith only [hE'.2, hL'.1, hT1]) (by rw [abs_le]; constructor <;> linarith only [hL'.1, hL'.2, hH0, hT])
  set h := (a64F2S k.1 k.2).1
  set l := (a64F2S k.1 k.2).2
  have rs := rn_err (val k.1 + val k.2)
  rw [← vh] at rs
  have rs' := abs_le.1 rs
  have hsum : |val k.1 + val k.2| ≤ T * (1 + 1 / 2 ^ 60) := by
    rw [abs_le]; constructor <;> linarith only [hE'.1, hE'.2, hT]
  have hl : |val l| ≤ T / 2 ^ 50 := by
    have : val l = val k.1 + val k.2 - val h := by linarith only [vs]
    rw [this, abs_sub_comm]; linarith only [rs, hsum, hT0]
  have hl' := abs_le.1 hl
  have hh1 : val h ≤ T * (1 + 1 / 2 ^ 50) := by linarith only [rs'.2, hsum, hE'.2, hT0]
  have hh2 : T / 2 ≤ val h := by linarith only [hl'.2, vs, hE'.1, hT]
  have hK : |val h + val l - T| ≤ 37 / 2 ^ 69 * T := by rw [vs]; exact hE
  obtain ⟨f1, f2, hM, hs⟩ := ap64MulS_spec2 fm fh fl (by linarith only [hT0]) hT1
    (by linarith only [hh2, hT]) hh1 hh2 hl hK
  have hip0 : (318 / 1000 : ℝ) ≤ 1 / π := ip_close.2.1
  have hip1 : 1 / π ≤ (319 / 1000 : ℝ) := ip_close.2.2
  have hY : 0 < T * (1 / π) := mul_pos hT (by positivity)
  have hY0 : 318 / 1000 * T ≤ T * (1 / π) := by
    have := mul_le_mul_of_nonneg_left hip0 hT.le; linarith only [this]
  have hY1 : T * (1 / π) ≤ 319 / 1000 * T := by
    have := mul_le_mul_of_nonneg_left hip1 hT.le; linarith only [this]
  unfold ap64MulZ
  refine ⟨f1, f2, ?_, ?_, ?_, ?_⟩ <;> rw [abs_of_pos hY]
  · have : (37 / 2 ^ 69 + 1 / 2 ^ 72 : ℝ) * (T * (1 / π)) ≤ 37 / 2 ^ 68 * (T * (1 / π)) := by
      nlinarith only [hY]
    linarith only [hM, this]
  · linarith only [hs, hY0, hT]
  · linarith only [hY0, hT0]
  · linarith only [hY1, hT1]

end Mathri.Atanpi
