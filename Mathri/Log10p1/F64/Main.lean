/-
**The main path of the binary64 `log10p1`** (`mainT_spec`): for `|x| ≥ 2^-30`, `rh + tl` within
`80·2^-69·|F|` of `F = log10(1 + x)`, `|tl| ≤ 2^-11·|F|`, with or without FMA.

With `X + T = 1 + x` exactly and `ε = T/X` (`|ε| ≤ 2^-52`), `F = log10 2·log2 X + log(1 + ε)/ln 10`.
The kernel gives `h + l` within `37·2^-69·|log2 X|` (`Mathri.Log2.L64MainOK`); the product by
`LH + LL` costs `l·(LH - log10 2)`, about `1.4·2^-69·|F|`, and the two roundings of the tail
(`l·LH` and the sum) `16·2^-69·|F|` each; `c = RN(ε)` against `log(1 + ε)` and the other roundings
stay below `2^-104`, against `|F| ≥ 2^-31.25` (`main_real`).
-/
module

public import Mathri.Log10p1.F64.Small
public import Mathri.Log1p.F64.P0.Red
import Mathri.Log10p1.F64.Err
import Mathri.Real.Log2
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Log2 Mathri.Log1p FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `|log(1 + x)| ≥ 2^-30·(1 - 2^-30)` for `x > -1`, `|x| ≥ 2^-30`. -/
theorem log1p_ge30 {x : ℝ} (h1 : -1 < x) (h30 : 1 / 2 ^ 30 ≤ |x|) :
    1 / 2 ^ 30 * (1 - 1 / 2 ^ 30) ≤ |Real.log (1 + x)| := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at h30
    have hp : 0 < 1 + x := by linarith only [h0]
    have k := Real.one_sub_inv_le_log_of_pos hp
    have hl : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [h0])
    rw [abs_of_nonneg hl]
    have : 1 / 2 ^ 30 * (1 - 1 / 2 ^ 30) ≤ 1 - (1 + x)⁻¹ := by
      rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring, le_div_iff₀ hp]
      nlinarith only [h30]
    linarith only [this, k]
  · rw [abs_of_neg h0] at h30
    have hp : 0 < 1 + x := by linarith only [h1]
    have k := Real.log_le_sub_one_of_pos hp
    rw [abs_of_neg (by linarith only [k, h0])]
    nlinarith only [k, h30]

/-- The kernel's arguments at a normal `X > 0`. -/
theorem l64Pre_norm {X : Binary64} (hX : Fin64 X) (h : 1 / 2 ^ 1000 ≤ val X) :
    l64Pre X = (X, d64 w1024, 0#64) := by
  have hb : ¬ ExecFloat.Binary.toNatBits X < 2 ^ 52 := by
    intro k
    have hw := (word_cmp hX (c := 2 ^ 52) le_rfl).1 (lt_of_le_of_lt (Nat.mod_le _ _) k)
    have : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
    rw [this] at hw
    have hw' : |val X| < 1 / 2 ^ 1000 :=
      lt_of_lt_of_le hw (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 1000)
    have := le_abs_self (val X)
    linarith only [hw', this, h]
  unfold l64Pre
  have : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)).toNat < wMinN.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 X)]
    unfold wMinN; simpa using hb
  simp only [this, ↓reduceIte]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- **The main path**, on finite `x ≥ -1 + 2^-53`, `|x| ≥ 2^-30`. -/
theorem mainT_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h30 : 1 / 2 ^ 30 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (mainT nf W x).1 ∧ Fin64 (mainT nf W x).2 ∧
      |val (mainT nf W x).1 + val (mainT nf W x).2 - l10p1 (val x)| ≤
        80 / 2 ^ 69 * |l10p1 (val x)| ∧
      |val (mainT nf W x).2| ≤ |l10p1 (val x)| / 2 ^ 11 ∧
      1 / 2 ^ 32 ≤ |l10p1 (val x)| ∧ |l10p1 (val x)| ≤ 330 := by
  obtain ⟨⟨f1h, v1h⟩, ⟨f1l, v1l⟩, -, -, ⟨fLH, vLH⟩, ⟨fLL, vLL⟩⟩ := consts_spec
  have hη := η_small
  have hc := c_mem
  have hΛ := lg_mem
  have c1 := c1_near
  have lgn := lg_near
  push_cast at c1 lgn
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := log1pT_spec hx h1 hn
  unfold mainT
  dsimp only
  set X := (log1pT x).1
  set T := (log1pT x).2
  have hXp : 0 < val X := lt_of_lt_of_le (by norm_num) hX0
  set ε := val T / val X with hεd
  have hε : |ε| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  obtain ⟨fc, vc⟩ := div_ok fT fX hXp.ne' (by rw [← hεd]; linarith only [hε])
  have ec := roundAt_err ε
  rw [← vc, u_val] at ec
  -- the function
  have hε1 : 0 < 1 + ε := by have := abs_le.1 hε; linarith only [this.1]
  have hx1 : -1 < val x := by linarith only [h1]
  have hF : l10p1 (val x) = Real.logb 10 2 * Real.logb 2 (val X) +
      1 / Real.log 10 * Real.log (1 + ε) := by
    unfold l10p1
    rw [← hsum, show val X + val T = val X * (1 + ε) by rw [hεd]; field_simp,
      Real.logb_mul hXp.ne' hε1.ne']
    unfold Real.logb; field_simp
  have hF0 : 1 / 2 ^ 32 ≤ |l10p1 (val x)| := by
    rw [l10p1_eq', abs_mul, abs_of_pos (show (0 : ℝ) < 1 / Real.log 10 by linarith only [hc.1])]
    have := log1p_ge30 hx1 h30
    nlinarith only [this, hc.1, abs_nonneg (Real.log (1 + val x))]
  -- the kernel
  have hX1000 : 1 / 2 ^ 1000 ≤ val X := le_trans (by norm_num) hX0
  obtain ⟨fh, fl, ek, el, -⟩ := l64KerN_main nf hI fX hXp
  rw [l64Pre_norm fX hX1000] at fh fl ek el
  dsimp only at fh fl ek el
  set h := (l64KerN nf W X (d64 w1024)).1
  set l := (l64KerN nf W X (d64 w1024)).2
  set y := Real.logb 2 (val X)
  have hy1 := abs_logb2_le64 fX hXp
  have hδ : |1 / Real.log 10 * Real.log (1 + ε)| ≤ 1 / 2 ^ 52 := by
    have hl := Mathri.Real.log_one_add_taylor (w := ε) (by linarith only [hε]) 0
    simp only [Finset.sum_range_zero, sub_zero, zero_add, pow_one] at hl
    have k : |ε| / (1 - |ε|) ≤ 2 / 2 ^ 52 := by
      rw [div_le_iff₀ (by linarith only [hε])]; nlinarith only [hε, abs_nonneg ε]
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / Real.log 10 by linarith only [hc.1])]
    nlinarith only [hl.trans k, hc.2, abs_nonneg (Real.log (1 + ε))]
  have hFy : |l10p1 (val x)| ≤ 30104 / 100000 * |y| + 1 / 2 ^ 52 := by
    rw [hF]
    have := abs_add_le (Real.logb 10 2 * y) (1 / Real.log 10 * Real.log (1 + ε))
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < Real.logb 10 2 by linarith only [hΛ.1])] at this
    nlinarith only [this, hδ, hΛ.2, abs_nonneg y]
  have hyl : 1 / 2 ^ 34 ≤ |y| := by
    have : 30104 / 100000 * |y| ≥ 1 / 2 ^ 32 - 1 / 2 ^ 52 := by linarith only [hFy, hF0]
    nlinarith only [this]
  have bh : |val h| ≤ 1100 ∧ 1 / 2 ^ 35 ≤ |val h| := by
    have a1 := abs_sub_abs_le_abs_sub (val h + val l) y
    have a2 := abs_sub_abs_le_abs_sub y (val h + val l)
    have a3 := abs_add_le (val h) (val l)
    have a4 := abs_sub_abs_le_abs_sub (val h) (-(val l))
    rw [sub_neg_eq_add, abs_neg] at a4
    rw [abs_sub_comm] at a2
    constructor <;> nlinarith only [a1, a2, a3, a4, ek, el, hy1, hyl, abs_nonneg y]
  -- the products
  have z484 : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by norm_num
  have z500 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_num
  have z1000 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_num
  have vLH' : val (d64 wLH) = 5422874305198591 / 2 ^ 54 := by rw [vLH]; push_cast; ring
  have bLH : |val (d64 wLH)| ≤ 31 / 100 := by rw [vLH', abs_of_pos (by norm_num)]; norm_num
  have bLL : |val (d64 wLL)| ≤ 1 / 2 ^ 58 := by rw [vLL, abs_le]; push_cast; constructor <;> norm_num
  have bC1h : |val (d64 wC1h)| ≤ 44 / 100 := by rw [v1h, abs_le]; push_cast; constructor <;> norm_num
  have bhLH : |val h * val (d64 wLH)| ≤ 400 := by
    have := pm bh.1 bLH; linarith only [this]
  obtain ⟨frh, ffm, vfm⟩ := fmsN_spec nf fh fLH
    (by rw [z484]; exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 484 ≤ 1 / 2 ^ 35) bh.2)
    (by rw [z500]; exact bh.1.trans (by norm_num : (1100 : ℝ) ≤ 2 ^ 500))
    (by rw [z484, vLH', abs_of_pos (by norm_num)]
        exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 484 ≤ 1 / 4) (by norm_num))
    (by rw [z500, vLH', abs_of_pos (by norm_num)]
        exact le_trans (by norm_num : (5422874305198591 : ℝ) / 2 ^ 54 ≤ 1) (by norm_num))
    (by rw [z1000]; linarith only [bhLH])
  have erh := roundAt_err (val h * val (d64 wLH))
  rw [← mul_val frh, u_val] at erh
  obtain ⟨fa1, ea1⟩ := rmul fh fLL ((pm bh.1 bLL).trans (by norm_num))
  rw [u_val] at ea1
  have b64 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a + b| ≤ 2 ^ 64 := fun {a b} ha hb => by
    have := abs_add_le a b; linarith only [this, ha, hb]
  have bfm : |val (fmsN nf h (d64 wLH) (h * d64 wLH))| ≤ 1 := by
    rw [vfm, abs_sub_comm]; linarith only [erh, bhLH, hη]
  have ba1 : |val (h * d64 wLL)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (h * d64 wLL)) (val h * val (d64 wLL))
    have k := pm bh.1 bLL
    linarith only [this, ea1, k, hη]
  obtain ⟨ft, et⟩ := radd ffm fa1 (b64 bfm ba1)
  rw [vfm, u_val] at et
  have bc : |val (T / X)| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub (val (T / X)) ε; linarith only [this, ec, hε, hη]
  obtain ⟨fq, eq⟩ := rmul fc f1h ((pm bc bC1h).trans (by norm_num))
  rw [u_val] at eq
  have bt : |val (fmsN nf h (d64 wLH) (h * d64 wLH) + h * d64 wLL)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (fmsN nf h (d64 wLH) (h * d64 wLH) + h * d64 wLL))
      (val h * val (d64 wLH) - val (h * d64 wLH) + val (h * d64 wLL))
    have k : |val h * val (d64 wLH) - val (h * d64 wLH) + val (h * d64 wLL)| ≤ 2 := by
      have := abs_add_le (val (fmsN nf h (d64 wLH) (h * d64 wLH))) (val (h * d64 wLL))
      rw [vfm] at this bfm
      linarith only [this, bfm, ba1]
    linarith only [this, et, k, hη]
  have bq : |val (T / X * d64 wC1h)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (T / X * d64 wC1h)) (val (T / X) * val (d64 wC1h))
    have k := pm bc bC1h
    linarith only [this, eq, k, hη]
  obtain ⟨fm, em⟩ := radd ft fq (by
    have := abs_add_le (val (fmsN nf h (d64 wLH) (h * d64 wLH) + h * d64 wLL)) (val (T / X * d64 wC1h))
    linarith only [this, bt, bq])
  rw [u_val] at em
  have bm : |val (fmsN nf h (d64 wLH) (h * d64 wLH) + h * d64 wLL + T / X * d64 wC1h)| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub
      (val (fmsN nf h (d64 wLH) (h * d64 wLH) + h * d64 wLL + T / X * d64 wC1h))
      (val (fmsN nf h (d64 wLH) (h * d64 wLH) + h * d64 wLL) + val (T / X * d64 wC1h))
    have k := abs_add_le (val (fmsN nf h (d64 wLH) (h * d64 wLH) + h * d64 wLL))
      (val (T / X * d64 wC1h))
    linarith only [this, em, k, bt, bq, hη]
  have blLH : |val l * val (d64 wLH)| ≤ 2 ^ 64 := by
    have := pm (el.trans (show 1 / 2 ^ 12 * |y| ≤ 1 by nlinarith only [hy1])) bLH
    linarith only [this]
  obtain ⟨ftl, P, eP, etl⟩ := fmaN_spec nf fl fLH fm
    (by rw [z1000]; linarith only [blLH]) (by rw [z1000]; linarith only [bm])
  rw [u_val] at eP etl
  refine ⟨frh, ftl, ?_⟩
  have hC1 : |val (d64 wC1h) - 1 / Real.log 10| ≤ 1 / 2 ^ 56 := by
    rw [v1h]; push_cast
    rw [abs_le] at c1 ⊢
    constructor <;> linarith only [c1.1, c1.2]
  have hLHLL : |val (d64 wLH) + val (d64 wLL) - Real.logb 10 2| ≤ 1 / 2 ^ 108 := by
    rw [abs_sub_comm, vLH, vLL]; push_cast; convert lgn using 2; ring
  have hFy' : |l10p1 (val x)| ≤ 330 := by linarith only [hFy, hy1]
  obtain ⟨r1, r2⟩ := main_real hΛ.1 hΛ.2 hc.1 hc.2 hF hF0 hε hη hLHLL bLL bLH hC1 bC1h ek el ec
    erh ea1 et eq em eP etl
  exact ⟨r1, r2, hF0, hFy'⟩

end Mathri.Log10p1
