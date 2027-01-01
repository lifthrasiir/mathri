/-
The kernel of `mathri_rsqrt_cr` with FMA (`Mathri.Rsqrt.F64.fastLetsIR`) in any rounding mode, on
`2^-960 ≤ x ≤ 2^1020`: its model (`mP`, `mTl`), the error of `p + tl`, within `2^-100/√x` (`fast_errM`), and the
test on the word of `tl` after which `p + tl` and `1/√x` lie in one open cell of the 54-bit grid (`fast_cells`), so that
they round alike in every mode:

    ((bits(tl) + 1024) mod 2^48 - 2048) | (bits(|tl|) - (1446·2^52 - bits(x)/2))  has its sign bit clear

The first half is `Mathri.Rsqrt.F64.mantOkM`. The second bounds `|tl|` from below by about `2^-88/√x`, by the exponents
alone: a smaller `tl` does not tell on which side of `p` the value is, which the directed modes need.
-/
module

public import Mathri.Rsqrt.F64.CR.Fast
public import Mathri.Rsqrt.F64.CR.MantM
public import Mathri.Rsqrt.Spec
public import Mathri.IR.Mode64
import Mathri.Rsqrt.F64.CR.ModeReal
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `t = 1/x`. -/
def mT (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.div (d64 wOne64) x m
/-- `s = √x`. -/
def mS (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.sqrt x m
/-- `p = s·t`. -/
def mP (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.mul (mS m x) (mT m x) m
/-- `sg ≈ s² - x`. -/
def mSg (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.fma (mS m x) (mS m x) (-x) m
/-- `ta = t·x - 1`. -/
def mTa (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.fma (mT m x) x (d64 wNegOne) m
/-- `pe = s·t - p`. -/
def mPe (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.fma (mS m x) (mT m x) (-mP m x) m
/-- `q = sg·(t/2) + ta`. -/
def mQ (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (mSg m x) (ExecFloat.Binary.mul (d64 wHalf) (mT m x) m) (mTa m x) m
/-- `tl = pe - p·q`. -/
def mTl (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.fma (-mP m x) (mQ m x) (mPe m x) m

/-- The word test of the range `[2^-960, 2^1020)`. -/
def mRange (x : Binary64) : Prop :=
  (bits64 x - 0x03f0000000000000#64).toNat < (0x7bc0000000000000#64).toNat

/-- The test of `tl` for `x`, its sign bit clear where it passes. -/
def mTest (x tl : Binary64) : BitVec 64 :=
  (((bits64 tl + 1024#64) &&& 0xffffffffffff#64) - 2048#64) |||
    ((bits64 tl &&& 0x7fffffffffffffff#64) - (0x5a60000000000000#64 - (bits64 x >>> 1)))

/-- The test passes. -/
def mOk (x tl : Binary64) : Prop := (mTest x tl).toNat < (0x8000000000000000#64).toNat

instance (x : Binary64) : Decidable (mRange x) := inferInstanceAs (Decidable (_ < _))
instance (x tl : Binary64) : Decidable (mOk x tl) := inferInstanceAs (Decidable (_ < _))

/-- The test on `tl`, `w` the word of `x`. -/
def mOkIR {Γ : List Ty} (w : Exp Γ .u64) (tl : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.or (.isub (.and (.iadd (.bits64 tl) (.word 1024#64)) (.word 0xffffffffffff#64)) (.word 2048#64))
    (.isub (.and (.bits64 tl) (.word 0x7fffffffffffffff#64)) (.isub (.word 0x5a60000000000000#64) (.shr w 1))))
    (.word 0x8000000000000000#64)

/-! ## The error -/

private theorem wHalfM : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2 := by
  have := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wNegOneM : Fin64 (d64 wNegOne) ∧ val (d64 wNegOne) = -1 := by
  have := of_decodes (w := wNegOne) (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wOneM : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Half of a binary64 from `2^-1021` up. -/
private theorem half_grid {t : ℝ} (ht : OnGrid t) (h : (2 : ℝ) ^ (-1021 : ℤ) ≤ |t|) : OnGrid (1 / 2 * t) := by
  obtain ⟨m, e, rfl, hm, he⟩ := ht
  have he' : -1073 ≤ e := by
    by_contra hc
    have he0 : e = -1074 := by omega
    rw [he0, abs_mul, abs_of_pos (two_zpow_pos _)] at h
    have hm' : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    have := mul_lt_mul_of_pos_right hm' (two_zpow_pos (-1074))
    rw [show (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ 53 * 2 ^ (-1074 : ℤ) by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num] at h
    exact absurd h (not_le.2 this)
  refine ⟨m, e - 1, ?_, hm, by omega⟩
  rw [zpow_sub_one₀ (by norm_num)]; ring

/-- `√X` for `2^-960 ≤ X ≤ 2^1020`. -/
theorem root_rangeM {X : ℝ} (h1 : (2 : ℝ) ^ (-960 : ℤ) ≤ X) (h2 : X ≤ 2 ^ (1020 : ℤ)) :
    (2 : ℝ) ^ (-480 : ℤ) ≤ Real.sqrt X ∧ Real.sqrt X ≤ 2 ^ (510 : ℤ) := by
  have h0 : 0 < X := (two_zpow_pos _).trans_le h1
  constructor
  · rw [Real.le_sqrt (two_zpow_pos _).le h0.le, sq, ← zpow_add₀ (by norm_num)]; exact h1
  · rw [Real.sqrt_le_left (two_zpow_pos _).le, sq, ← zpow_add₀ (by norm_num)]; exact h2

private theorem V_lt : V ≤ 1 / 2 ^ 20 := by norm_num [V]
private theorem V_eq : 2 * u = V := by norm_num [u, V]

/-- The root and the reciprocal. -/
private theorem st_spec (m : Mode) {x : Binary64} {a : ℝ} (fx : Fin64 x) (ha0 : 0 < a) (haX : a * a = val x)
    (a1 : (2 : ℝ) ^ (-480 : ℤ) ≤ a) (h1 : (2 : ℝ) ^ (-960 : ℤ) ≤ val x) (h2 : val x ≤ 2 ^ (1020 : ℤ)) :
    ∃ α β : ℝ, |α| ≤ V ∧ |β| ≤ V ∧ Fin64 (mS m x) ∧ Fin64 (mT m x) ∧ val (mS m x) = a * (1 + α) ∧
      val (mT m x) = 1 / val x * (1 + β) ∧ OnGrid (val (mT m x) * val x - 1) := by
  have hX0 : 0 < val x := (two_zpow_pos _).trans_le h1
  have ea : Real.sqrt (val x) = a := by rw [← haX]; exact Real.sqrt_mul_self ha0.le
  obtain ⟨fs, vs⟩ := sqrtM_spec m fx hX0.le
  rw [ea] at vs
  obtain ⟨α, hα, bα⟩ := rm_rel m (z := a) ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans a1)
  have r1 : (2 : ℝ) ^ (-1020 : ℤ) ≤ 1 / val x := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le hX0 h2
  have r2 : 1 / val x ≤ 2 ^ (960 : ℤ) := by
    rw [show (960 : ℤ) = - -960 by norm_num, zpow_neg _ (-960), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) h1
  obtain ⟨f1, v1⟩ := wOneM
  obtain ⟨ft, vt⟩ := divM_spec m f1 fx hX0.ne' (by
    rw [v1, abs_of_pos (by positivity)]
    exact r2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [v1] at vt
  obtain ⟨β, hβ, bβ⟩ := rm_rel m ((zpow_le_zpow_right₀ (by norm_num) (by norm_num) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1020 : ℤ)).trans r1)
  have gt := div_residM m (onGrid_val fx) hX0 h2
  rw [← vt] at gt
  exact ⟨α, β, bα, bβ, fs, ft, vs.trans hα, vt.trans hβ, gt⟩

/-- **The correction `q`.** -/
private theorem mQ_err (m : Mode) {x : Binary64} {a α β : ℝ} (fx : Fin64 x) (haX : a * a = val x)
    (h1 : (2 : ℝ) ^ (-960 : ℤ) ≤ val x) (h2 : val x ≤ 2 ^ (1020 : ℤ)) (bα : |α| ≤ V) (bβ : |β| ≤ V)
    (fs : Fin64 (mS m x)) (ft : Fin64 (mT m x)) (hα : val (mS m x) = a * (1 + α))
    (hβ : val (mT m x) = 1 / val x * (1 + β)) (gt : OnGrid (val (mT m x) * val x - 1)) :
    Fin64 (mQ m x) ∧ |val (mQ m x) - (α + β + α * β + (1 + β) * (α ^ 2 / 2))| ≤ 304 / 100 * (V * V) := by
  have hX0 : 0 < val x := (two_zpow_pos _).trans_le h1
  have hV := V_lt
  have V0 : 0 ≤ V := by norm_num [V]
  have VV : V * V ≤ 1 / 2 ^ 20 * V := mul_le_mul_of_nonneg_right hV V0
  have VV0 := mul_nonneg V0 V0
  have b20 : ∀ {z : ℝ}, |z| ≤ V → |z| ≤ 1 / 2 ^ 20 := fun h => h.trans hV
  have r1 : (2 : ℝ) ^ (-1020 : ℤ) ≤ 1 / val x := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le hX0 h2
  have r2 : 1 / val x ≤ 2 ^ (960 : ℤ) := by
    rw [show (960 : ℤ) = - -960 by norm_num, zpow_neg _ (-960), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) h1
  have hr0 : 0 < 1 / val x := by positivity
  have hβ' := abs_le.1 (b20 bβ)
  have mαα : |α * α| ≤ V * V := pm bα bα
  have hκ : |2 * α + α * α| ≤ 2001 / 1000 * V := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; norm_num at VV; linarith only [bα, mαα, VV, V0]
  have hκ1 : |2 * α + α * α| ≤ 1 := hκ.trans (by norm_num [V])
  -- `sg`
  have esg : val (mS m x) * val (mS m x) + val (-x) = val x * (2 * α + α * α) := by
    rw [val_neg fx, hα, ← haX]; ring
  have zsg : |val x * (2 * α + α * α)| ≤ val x * (2001 / 1000 * V) := by
    rw [abs_mul, abs_of_pos hX0]; exact mul_le_mul_of_nonneg_left hκ hX0.le
  obtain ⟨fsg, vsg⟩ := fmaM_val m fs fs (neg_fin fx) (by
    rw [esg, abs_mul, abs_of_pos hX0]
    exact (mul_le_of_le_one_right hX0.le hκ1).trans (h2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  rw [esg] at vsg
  change Fin64 (mSg m x) at fsg
  change val (mSg m x) = _ at vsg
  have dsg := roundAtM_err m (val x * (2 * α + α * α))
  rw [← vsg, V_eq] at dsg
  have hη : 2 * η ≤ val x * (1 / 1000 * (V * V)) := by
    have : 2 * η ≤ 2 ^ (-960 : ℤ) * (1 / 1000 * (V * V)) := by norm_num [η, V]
    exact this.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have dsg' : |val (mSg m x) - val x * (2 * α + α * α)| ≤ val x * (2002 / 1000 * (V * V)) := by
    have := mul_le_mul_of_nonneg_left zsg V0
    have e : V * (val x * (2001 / 1000 * V)) = val x * (2001 / 1000 * (V * V)) := by ring
    have e' : val x * (2002 / 1000 * (V * V)) =
      val x * (2001 / 1000 * (V * V)) + val x * (1 / 1000 * (V * V)) := by ring
    exact dsg.trans ((add_le_add this hη).trans (by rw [e, e']))
  -- `ta`
  obtain ⟨fn, vn⟩ := wNegOneM
  have hta : val (mT m x) * val x - 1 = β := by rw [hβ]; field_simp; ring
  have eta' : val (mT m x) * val x + val (d64 wNegOne) = val (mT m x) * val x - 1 := by rw [vn]; ring
  obtain ⟨fta, vta⟩ := fmaM_val m ft fx fn (by
    rw [eta', hta]; exact (b20 bβ).trans (by norm_num))
  rw [eta', roundAtM_of_onGrid m gt, hta] at vta
  -- `t/2`
  obtain ⟨fh, vh⟩ := wHalfM
  have ht1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val (mT m x)| := by
    rw [hβ, abs_mul, abs_of_pos hr0, abs_of_pos (by linarith only [hβ'.1] : 0 < 1 + β)]
    rw [show (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (-1020 : ℤ) * (1 / 2) by norm_num]
    exact mul_le_mul r1 (by linarith only [hβ'.1]) (by norm_num) hr0.le
  have vht0 : val (d64 wHalf) * val (mT m x) = 1 / 2 * (1 / val x * (1 + β)) := by rw [vh, hβ]
  obtain ⟨fht, vht⟩ := mulM_exact m fh ft (by
    rw [vht0, abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos (by linarith only [hβ'.1] : 0 < 1 + β)]
    have := mul_le_mul r2 (show 1 + β ≤ 2 by linarith only [hβ'.2]) (by linarith only [hβ'.1])
      (two_zpow_pos _).le
    refine (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num) (by rw [vh]; exact half_grid (onGrid_val ft) ht1)
  rw [vht0] at vht
  -- `q`
  obtain ⟨d, hd⟩ : ∃ d, d = val (mSg m x) - val x * (2 * α + α * α) := ⟨_, rfl⟩
  rw [← hd] at dsg'
  have hθ : val (mSg m x) * val (ExecFloat.Binary.mul (d64 wHalf) (mT m x) m) + val (mTa m x) =
      (α + β + α * β + (1 + β) * (α ^ 2 / 2)) + d / val x * ((1 + β) / 2) := by
    unfold mTa
    rw [vht, vta, show val (mSg m x) = val x * (2 * α + α * α) + d by rw [hd]; ring]; field_simp; ring
  have hdX : |d / val x| ≤ 2002 / 1000 * (V * V) := by
    rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0]; linarith only [dsg']
  have hδ : |d / val x * ((1 + β) / 2)| ≤ 1002 / 1000 * (V * V) := by
    have : |(1 + β) / 2| ≤ 5001 / 10000 := by
      norm_num at hβ'
      rw [abs_le]; constructor <;> linarith only [hβ'.1, hβ'.2]
    exact (pm hdX this).trans (by linarith only [VV0])
  have mαβ : |α * β| ≤ V * V := pm bα bβ
  have m3 : |(1 + β) * (α ^ 2 / 2)| ≤ V * V := by
    have : |(1 + β) / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hβ'.1, hβ'.2]
    rw [show (1 + β) * (α ^ 2 / 2) = (1 + β) / 2 * (α * α) by ring]
    exact (pm this mαα).trans (by rw [one_mul])
  have hθ1 : |(α + β + α * β + (1 + β) * (α ^ 2 / 2)) + d / val x * ((1 + β) / 2)| ≤ 2001 / 1000 * V := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add4 _ _ _ _) hδ).trans ?_)
    norm_num at VV; linarith only [bα, bβ, mαβ, m3, VV, V0]
  obtain ⟨fq, vq⟩ := fmaM_val m fsg fht fta (by
    change |val (mSg m x) * _ + val (mTa m x)| ≤ _
    rw [hθ]; exact hθ1.trans (by norm_num [V]))
  refine ⟨fq, ?_⟩
  change val (mQ m x) = Model.roundAt fmt (val (mSg m x) * _ + val (mTa m x)) m at vq
  rw [hθ] at vq
  have eq := roundAtM_err m ((α + β + α * β + (1 + β) * (α ^ 2 / 2)) + d / val x * ((1 + β) / 2))
  rw [← vq, V_eq] at eq
  have e1 := mul_le_mul_of_nonneg_left hθ1 V0
  have hη2 : 2 * η ≤ 1 / 1000 * (V * V) := by norm_num [η, V]
  have tri := abs_add_le (val (mQ m x) - ((α + β + α * β + (1 + β) * (α ^ 2 / 2)) + d / val x * ((1 + β) / 2)))
    (d / val x * ((1 + β) / 2))
  rw [show val (mQ m x) - ((α + β + α * β + (1 + β) * (α ^ 2 / 2)) + d / val x * ((1 + β) / 2)) +
    d / val x * ((1 + β) / 2) = val (mQ m x) - (α + β + α * β + (1 + β) * (α ^ 2 / 2)) by ring] at tri
  have e2 : V * (2001 / 1000 * V) = 2001 / 1000 * (V * V) := by ring
  linarith only [tri, eq, e1, hη2, hδ, e2, VV0]

/-- **The error of the fast path** in any mode. -/
theorem fast_errM (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-960 : ℤ) ≤ val x)
    (h2 : val x ≤ 2 ^ (1020 : ℤ)) :
    Fin64 (mP m x) ∧ Fin64 (mTl m x) ∧
      |val (mP m x) + val (mTl m x) - rsqrtR (val x)| ≤ 1 / 2 ^ 100 * rsqrtR (val x) ∧
      |val (mTl m x)| ≤ 32 / 10 / 2 ^ 52 * rsqrtR (val x) ∧
      |val (mP m x) - rsqrtR (val x)| ≤ 32 / 10 / 2 ^ 52 * rsqrtR (val x) := by
  obtain ⟨a1, a2⟩ := root_rangeM h1 h2
  have hX0 : 0 < val x := (two_zpow_pos _).trans_le h1
  unfold rsqrtR
  have haX : Real.sqrt (val x) * Real.sqrt (val x) = val x := Real.mul_self_sqrt hX0.le
  have ha0 : 0 < Real.sqrt (val x) := (two_zpow_pos _).trans_le a1
  generalize Real.sqrt (val x) = a at *
  obtain ⟨α, β, bα, bβ, fs, ft, hα, hβ, gt⟩ := st_spec m fx ha0 haX a1 h1 h2
  have V0 : 0 ≤ V := by norm_num [V]
  have b8 : ∀ {z : ℝ}, |z| ≤ V → |z| ≤ 1 / 8 := fun h => h.trans (by norm_num [V])
  have hα' := abs_le.1 (b8 bα)
  have hβ' := abs_le.1 (b8 bβ)
  have hst : val (mS m x) * val (mT m x) = (1 + α) * (1 + β) * (1 / a) := by
    rw [hα, hβ, ← haX]; field_simp
  have y1 : (2 : ℝ) ^ (-510 : ℤ) ≤ 1 / a := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le ha0 a2
  have y2 : 1 / a ≤ 2 ^ (480 : ℤ) := by
    rw [show (480 : ℤ) = - -480 by norm_num, zpow_neg _ (-480), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) a1
  have hy0 : 0 < 1 / a := by positivity
  have hk1 : 3 / 4 ≤ (1 + α) * (1 + β) :=
    le_trans (by norm_num) (mul_le_mul (show 7 / 8 ≤ 1 + α by linarith only [hα'.1])
      (show 7 / 8 ≤ 1 + β by linarith only [hβ'.1]) (by norm_num) (by linarith only [hα'.1]))
  have hk2 : (1 + α) * (1 + β) ≤ 3 / 2 :=
    (mul_le_mul (show 1 + α ≤ 9 / 8 by linarith only [hα'.2]) (show 1 + β ≤ 9 / 8 by linarith only [hβ'.2])
      (by linarith only [hβ'.1]) (by norm_num)).trans (by norm_num)
  have p1 := mul_le_mul_of_nonneg_right hk1 hy0.le
  have p2 := mul_le_mul_of_nonneg_right hk2 hy0.le
  rw [← hst] at p1 p2
  have big : ∀ {v : ℝ}, |v| ≤ 16 * (1 / a) → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    refine (mul_le_mul_of_nonneg_left y2 (by norm_num)).trans ?_; norm_num)
  -- `p`
  obtain ⟨fp, vp⟩ := mulM_spec m fs ft (big (by
    rw [abs_of_nonneg (by linarith only [p1, hy0])]; linarith only [p2, hy0]))
  change Fin64 (mP m x) at fp
  change val (mP m x) = _ at vp
  obtain ⟨γ, hγ, bγ⟩ := rm_rel m (z := val (mS m x) * val (mT m x)) (by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 3 / 4 * 2 ^ (-510 : ℤ) := by norm_num
    exact this.trans ((mul_le_mul_of_nonneg_left y1 (by norm_num)).trans p1))
  rw [← vp] at hγ
  have hγ' := abs_le.1 (b8 bγ)
  have hPa : val (mP m x) * a = (1 + α) * (1 + β) * (1 + γ) := by rw [hγ, hst]; field_simp
  have hP0 : 0 ≤ val (mP m x) := by
    rw [hγ]; exact mul_nonneg (by linarith only [p1, hy0]) (by linarith only [hγ'.1])
  have hP2 : val (mP m x) ≤ 2 * (1 / a) := by
    rw [hγ]
    have := mul_le_mul p2 (show 1 + γ ≤ 9 / 8 by linarith only [hγ'.2]) (by linarith only [hγ'.1])
      (by positivity)
    linarith only [this, hy0]
  -- `pe`
  have epe : val (mS m x) * val (mT m x) + val (-mP m x) = val (mS m x) * val (mT m x) - val (mP m x) := by
    rw [val_neg fp]; ring
  have gpe : OnGrid (val (mS m x) * val (mT m x) - val (mP m x)) := by
    obtain ⟨A, A1, A2⟩ := exists_binade ((show 0 < val (mS m x) by
      rw [hα]; exact mul_pos ha0 (by linarith only [hα'.1])).ne')
    obtain ⟨B, B1, B2⟩ := exists_binade ((show 0 < val (mT m x) by
      rw [hβ]; exact mul_pos (by positivity) (by linarith only [hβ'.1])).ne')
    have hAB : -513 < A + B := by
      have h3 : (2 : ℝ) ^ (-511 : ℤ) < 2 ^ (A + 1 + (B + 1)) := by
        rw [zpow_add₀ (by norm_num) (A + 1)]
        refine lt_of_le_of_lt ?_ (mul_lt_mul'' A2 B2 (abs_nonneg _) (abs_nonneg _))
        rw [← abs_mul]
        refine le_trans ?_ (p1.trans (le_abs_self _))
        refine le_trans ?_ (mul_le_mul_of_nonneg_left y1 (by norm_num : (0 : ℝ) ≤ 3 / 4))
        norm_num
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
      omega
    have := onGrid_neg (mul_err_onGridM m (onGrid_val fs) (onGrid_val ft) A1 B1 (by omega))
    rwa [neg_sub, ← vp] at this
  obtain ⟨fpe, vpe⟩ := fmaM_val m fs ft (neg_fin fp) (big (by
    rw [epe, abs_le]; constructor <;> linarith only [p1, p2, hP0, hP2, hy0]))
  rw [epe, roundAtM_of_onGrid m gpe] at vpe
  change Fin64 (mPe m x) at fpe
  change val (mPe m x) = _ at vpe
  -- `q`, `tl`
  obtain ⟨fq, eq⟩ := mQ_err m fx haX h1 h2 bα bβ fs ft hα hβ gt
  have hq2 : |val (mQ m x)| ≤ 1 := by
    have m1 : |α * β| ≤ 1 / 8 * (1 / 8) := pm (b8 bα) (b8 bβ)
    have m2 : |(1 + β) * (α * α / 2)| ≤ 2 * (1 / 8 * (1 / 8) / 2) := by
      refine pm (abs_le.2 ⟨by linarith only [hβ'.1], by linarith only [hβ'.2]⟩) ?_
      rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (pm (b8 bα) (b8 bα)) (by norm_num)
    have := abs_le_of_sub eq
    have t := abs_add4 α β (α * β) ((1 + β) * (α ^ 2 / 2))
    rw [show (1 + β) * (α ^ 2 / 2) = (1 + β) * (α * α / 2) by ring] at t this
    have v : 304 / 100 * (V * V) ≤ 1 / 8 := by norm_num [V]
    linarith only [this, t, m1, m2, v, b8 bα, b8 bβ]
  have ez : val (-mP m x) * val (mQ m x) + val (mPe m x) =
      val (mS m x) * val (mT m x) - val (mP m x) - val (mP m x) * val (mQ m x) := by rw [val_neg fp, vpe]; ring
  obtain ⟨ftl, vtl⟩ := fmaM_val m (neg_fin fp) fq fpe (big (by
    have := abs_le.1 (pm (abs_le.2 ⟨by linarith only [hP0, hy0], hP2⟩ : |val (mP m x)| ≤ 2 * (1 / a)) hq2)
    rw [ez, abs_le]; constructor <;> linarith only [this.1, this.2, p1, p2, hP0, hP2, hy0]))
  change Fin64 (mTl m x) at ftl
  change val (mTl m x) = _ at vtl
  rw [ez] at vtl
  have etl := roundAtM_err m (val (mS m x) * val (mT m x) - val (mP m x) - val (mP m x) * val (mQ m x))
  rw [← vtl, V_eq] at etl
  have hza : (val (mS m x) * val (mT m x) - val (mP m x) - val (mP m x) * val (mQ m x)) * a =
      (1 + α) * (1 + β) - val (mP m x) * a - val (mP m x) * a * val (mQ m x) := by
    rw [hst]; field_simp
  have hηa : 2 * η * a ≤ 1 / 2 ^ 200 := by
    refine (mul_le_mul_of_nonneg_left a2 (by norm_num [η])).trans ?_; norm_num [η]
  have hT : |val (mTl m x) * a - ((1 + α) * (1 + β) - val (mP m x) * a - val (mP m x) * a * val (mQ m x))| ≤
      V * |(1 + α) * (1 + β) - val (mP m x) * a - val (mP m x) * a * val (mQ m x)| + 1 / 2 ^ 200 := by
    rw [← hza, ← sub_mul, abs_mul, abs_mul, abs_of_pos ha0]
    refine (mul_le_mul_of_nonneg_right etl ha0.le).trans ?_
    rw [add_mul, mul_assoc]
    exact add_le_add_right hηa _
  obtain ⟨n1, n2, n3⟩ := fast_normM bα bβ bγ hPa eq hT
  have hya : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0.ne'
  have conv : ∀ {v c : ℝ}, |v * a| ≤ c → |v| ≤ c * a⁻¹ := fun {v c} h => by
    rw [abs_mul, abs_of_pos ha0] at h
    rwa [← div_eq_mul_inv, le_div_iff₀ ha0]
  exact ⟨fp, ftl, conv (by rwa [sub_mul, add_mul, hya]), conv n2, conv (by rwa [sub_mul, hya])⟩

/-! ## The test -/

/-- The range test holds on finite `x` with `2^-960 ≤ x ≤ 2^1020` only. -/
theorem mRange_spec {x : Binary64} (h : mRange x) :
    Fin64 x ∧ (2 : ℝ) ^ (-960 : ℤ) ≤ val x ∧ val x ≤ 2 ^ (1020 : ℤ) ∧
      ExecFloat.Binary.toNatBits x < 2043 * 2 ^ 52 ∧
      (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ val x := by
  have hw := toNatBits_lt64 x
  unfold mRange at h
  have hb : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [bits64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  rw [BitVec.toNat_sub, hb, show (0x03f0000000000000#64).toNat = 63 * 2 ^ 52 from rfl,
    show (0x7bc0000000000000#64).toNat = 1980 * 2 ^ 52 from rfl] at h
  have h1 : 63 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 2043 * 2 ^ 52 := by omega
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have h63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  have hv := val_word fx (by omega)
  rw [ite_eq_left h63, one_mul, Nat.mod_eq_of_lt h63] at hv
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits x)
  rw [← hv] at b1 b2
  exact ⟨fx, (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans b1,
    b2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)), h1.2, b1⟩

/-- What the test says of the words. -/
private theorem mOk_words {W w : ℕ} (hW : W < 2 ^ 64) (hw : w < 2043 * 2 ^ 52)
    (h : ((((BitVec.ofNat 64 W + 1024#64) &&& 0xffffffffffff#64) - 2048#64) |||
      ((BitVec.ofNat 64 W &&& 0x7fffffffffffffff#64) - (0x5a60000000000000#64 - (BitVec.ofNat 64 w >>> 1)))).toNat <
        2 ^ 63) :
    2048 ≤ (W + 1024) % 2 ^ 48 ∧ 1446 * 2 ^ 52 - w / 2 ≤ W % 2 ^ 63 := by
  have eW : (BitVec.ofNat 64 W).toNat = W := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW]
  have ew : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or] at h
  have ha := Nat.left_le_or.trans_lt h
  have hb := Nat.right_le_or.trans_lt h
  rw [BitVec.toNat_sub, BitVec.toNat_and, show (0xffffffffffff#64).toNat = 2 ^ 48 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, eW, show (1024#64).toNat = 1024 from rfl,
    show (2048#64).toNat = 2048 from rfl] at ha
  rw [BitVec.toNat_sub, BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, eW, BitVec.toNat_sub, BitVec.toNat_ushiftRight, ew,
    show (0x5a60000000000000#64).toNat = 1446 * 2 ^ 52 from rfl, Nat.shiftRight_eq_div_pow] at hb
  clear h eW ew
  constructor <;> omega

/-- `1/√x` on the range. -/
theorem y_range {X : ℝ} (h1 : (2 : ℝ) ^ (-960 : ℤ) ≤ X) (h2 : X ≤ 2 ^ (1020 : ℤ)) :
    (2 : ℝ) ^ (-510 : ℤ) ≤ rsqrtR X ∧ rsqrtR X ≤ 2 ^ (480 : ℤ) := by
  obtain ⟨a1, a2⟩ := root_rangeM h1 h2
  have ha0 : 0 < Real.sqrt X := (two_zpow_pos _).trans_le a1
  constructor
  · rw [rsqrtR, zpow_neg]; exact inv_anti₀ ha0 a2
  · rw [rsqrtR, show (480 : ℤ) = - -480 by norm_num, zpow_neg _ (-480)]
    exact inv_anti₀ (two_zpow_pos _) a1

/-- **The test puts `p + tl` and `1/√x` in one open cell.** -/
theorem fast_cells (m : Mode) {x : Binary64} (hr : mRange x) (hc : mOk x (mTl m x)) :
    ∃ c : ℕ, g54 c < val (mP m x) + val (mTl m x) ∧ val (mP m x) + val (mTl m x) < g54 (c + 1) ∧
      g54 c < rsqrtR (val x) ∧ rsqrtR (val x) < g54 (c + 1) := by
  obtain ⟨fx, h1, h2, hwx, hxB⟩ := mRange_spec hr
  obtain ⟨fp, ft, e1, e2, e3⟩ := fast_errM m fx h1 h2
  have hX0 : 0 < val x := (two_zpow_pos _).trans_le h1
  have ha0 : 0 < Real.sqrt (val x) := Real.sqrt_pos.2 hX0
  have y1 := (y_range h1 h2).1
  obtain ⟨ok1, ok2⟩ := mOk_words (toNatBits_lt64 (mTl m x)) hwx hc
  -- `|tl| ≥ 2^-90/√x`
  have hlow : 1 / 2 ^ 90 * rsqrtR (val x) ≤ |val (mTl m x)| := by
    obtain ⟨B, hB⟩ : ∃ B, B = ExecFloat.Binary.toNatBits x / 2 ^ 52 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = ExecFloat.Binary.toNatBits (mTl m x) % 2 ^ 63 / 2 ^ 52 := ⟨_, rfl⟩
    have hBD : 2890 ≤ 2 * D + B := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (mTl m x) % 2 ^ 63 := by omega
    have hv := (word_cmp ft hn).2.1 rfl
    have b1 := (wordAbs_bounds (ExecFloat.Binary.toNatBits (mTl m x) % 2 ^ 63)).1
    rw [← hv, ← hD] at b1
    rw [← hB] at hxB
    refine le_trans ?_ b1
    rw [rsqrtR, ← div_eq_mul_inv, div_le_iff₀ ha0]
    have hT := two_zpow_pos ((D : ℤ) - 1023)
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hX0.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hxB (sq_nonneg _))
    rw [sq ((2 : ℝ) ^ ((D : ℤ) - 1023)), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
      show (1 / 2 ^ 90 : ℝ) ^ 2 = 2 ^ (-180 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  generalize rsqrtR (val x) = y at *
  have hy0 : 0 < y := (two_zpow_pos _).trans_le y1
  have e3' := abs_le.1 e3
  have hyp : y ≤ 1001 / 1000 * val (mP m x) := by linarith only [e3'.1, hy0]
  have hpy : val (mP m x) ≤ 1001 / 1000 * y := by linarith only [e3'.2, hy0]
  have hp0 : 0 < val (mP m x) := by linarith only [hyp, hy0]
  obtain ⟨E, E1, E2⟩ := exists_binade hp0.ne'
  rw [abs_of_pos hp0] at E1 E2
  have hE : -900 ≤ E := by
    have h3 : (2 : ℝ) ^ (-511 : ℤ) < 2 ^ (E + 1) := by
      have : (2 : ℝ) ^ (-511 : ℤ) = 1 / 2 * 2 ^ (-510 : ℤ) := by norm_num
      rw [this]
      generalize (2 : ℝ) ^ (-510 : ℤ) = q at y1
      linarith only [y1, hyp, E2, hp0]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega
  have g0 := two_zpow_pos (E - 98)
  have g1 : (2 : ℝ) ^ (E + 1) = 2 ^ 99 * 2 ^ (E - 98) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have g2 : (2 : ℝ) ^ (E - 49) = 2 ^ 49 * 2 ^ (E - 98) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have g3 : (2 : ℝ) ^ (E - 97) = 2 * 2 ^ (E - 98) := by
    rw [show E - 97 = E - 98 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have g4 : (2 : ℝ) ^ E = 2 ^ 98 * 2 ^ (E - 98) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  refine mant_cellsM hE (onGrid_val fp) E1 ft ?_ ?_ ?_ ok1
  · rw [g2]; rw [g1] at E2; norm_num at E2 e2 ⊢; linarith only [e2, hyp, E2, g0]
  · rw [g3]; rw [g4] at E1; norm_num at E1 hlow ⊢; linarith only [hlow, hpy, E1, g0]
  · rw [g1] at E2; norm_num at E2 e1 ⊢; linarith only [e1, hyp, E2, g0]

/-- **The fast path rounds correctly in every mode** when its test passes. -/
theorem fast_rm (m : Mode) {x : Binary64} (hr : mRange x) (hc : mOk x (mTl m x)) :
    Fin64 (ExecFloat.Binary.add (mP m x) (mTl m x) m) ∧
      val (ExecFloat.Binary.add (mP m x) (mTl m x) m) = Model.roundAt fmt (rsqrtR (val x)) m := by
  obtain ⟨c, c1, c2, c3, c4⟩ := fast_cells m hr hc
  obtain ⟨fx, h1, h2, -, -⟩ := mRange_spec hr
  obtain ⟨fp, ft, e1, -, -⟩ := fast_errM m fx h1 h2
  obtain ⟨y0, y2⟩ := y_range h1 h2
  obtain ⟨f, v⟩ := addM_spec m fp ft (by
    have a := abs_le_of_sub e1
    have : (4 : ℝ) * 2 ^ (480 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    rw [abs_of_pos ((two_zpow_pos _).trans_le y0)] at a
    linarith only [a, y2, this, (two_zpow_pos _).trans_le y0])
  exact ⟨f, v.trans (roundAt_eq_of_cell m c c1 c2 c3 c4)⟩

end Mathri.Rsqrt.F64
