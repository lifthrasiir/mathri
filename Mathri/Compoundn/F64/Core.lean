/-
The core of the binary64 `compoundn` on any pair `hn + ln ≈ L` (`CnPair`): `pown`'s (`Mathri.Pow.pnMag`)
with `hn + ln` in place of the kernel's `log2 a`. For `hn + ln` within `κ·|L|`, `κ = 1185·2^-74`
(`37·2^-69` and a little), and renormalized as `pown`'s pair (`Mathri.Pow.pd_hn`):

* `gt0`: `th0 + tl0` within `κ·|nh·L| + 2^-90` of `nh·L` (`Mathri.Pow.pd_t`'s steps);
* `gt`: with `c = nl·hn`, `th + tl` within `κ·|n·L| + 2^-80` of `n·L` for `|th| ≤ 1075`, and
  `|tl| ≤ 4208·2^-53` (`Mathri.Pow.pn_t`'s);
* `gcrude`: `th` within `2^-40·|th| + 2^-90` of `n·L`, for any `th` (`Mathri.Pow.pn_crude`'s);
* `gMag_spec`: so `2^(th + tl)` is within an ulp of `2^(n·L)`, or `+∞` beyond the largest finite
  value, as `Mathri.Pow.pnMag_spec`: `κ·(1075 + 2^-39) + 2^-80 ≤ 39850·2^-69` (`Mathri.Pow.pd_main`).
-/
module

public import Mathri.Pow.F64.CoreN
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Err
import Mathri.Exp2.F64.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow
open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E64Words E64Inst)

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-! ## The generic core -/

/-- `th0 = nh·hn`. -/
def gTh0 (hn nh : Binary64) : Binary64 := nh * hn

/-- `tl0 = pdTP(nh, hn, th0) + nh·ln`. -/
def gTl0 (nf : Bool) (hn ln nh : Binary64) : Binary64 := pdTP nf nh hn (nh * hn) + nh * ln

/-- `c = nl·hn`. -/
def gC (hn nl : Binary64) : Binary64 := nl * hn

/-- `th = th0 + c`. -/
def gTh (hn nh nl : Binary64) : Binary64 := gTh0 hn nh + gC hn nl

/-- `tl = tl0 + ((th0 - th) + c)`. -/
def gTl (nf : Bool) (hn ln nh nl : Binary64) : Binary64 :=
  gTl0 nf hn ln nh + ((gTh0 hn nh - gTh hn nh nl) + gC hn nl)

/-- The core on the pair `(hn, ln)`. -/
def gMag (nf : Bool) (E : E64Words) (hn ln nh nl : Binary64) : Binary64 :=
  if decide (gTh hn nh nl < d64 w1024q) then
    (if decide (d64 wM1075 < gTh hn nh nl) then pdScale nf E (gTh hn nh nl) (gTl nf hn ln nh nl)
      else ofW64 0#64)
  else ofW64 0x7ff0000000000000#64

/-- **The pair**: `hn + ln` within `1185·2^-74·|L|` of `L`, renormalized, as `Mathri.Pow.pd_hn`. -/
def CnPair (hn ln : Binary64) (Lg : ℝ) : Prop :=
  Fin64 hn ∧ Fin64 ln ∧ |val hn + val ln - Lg| ≤ 1185 / 2 ^ 74 * |Lg| ∧
    |val ln| ≤ 1 / 9007199254740992 * |val hn + val ln| + η ∧
    |val hn + val ln| ≤ 1100 ∧ |val ln| ≤ 1 ∧ |val hn| ≤ 1101

/-- **Renormalization**: `(h + l, (h - (h + l)) + l)` is a pair (`CnPair`) for `h + l` within
`1185·2^-74·|L|` of `L`, `|l| ≤ |h|/4` and `h` zero or not tiny (`Mathri.Pow.pd_hn`'s steps). -/
theorem cn_renorm {h l : Binary64} {Lg : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hK : |val h + val l - Lg| ≤ 1185 / 2 ^ 74 * |Lg|) (hl4 : |val l| ≤ |val h| / 4)
    (hh0 : val h = 0 ∨ 1 / 2 ^ 1000 ≤ |val h|) (hLb : |Lg| ≤ 1099) :
    CnPair (h + l) ((h - (h + l)) + l) Lg := by
  have hu := u_eq
  have hη := η_le
  have hhb : |val h| ≤ 2 ^ 20 := by
    have g1 := abs_le_of_sub hK
    have g2 := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [sub_neg_eq_add, abs_neg] at g2
    linarith only [g1, g2, hl4, hLb, abs_nonneg Lg]
  obtain ⟨fhn, fln, hsum, vhn⟩ := pd_renorm fh fl hl4 hh0 hhb
  refine ⟨fhn, fln, ?_⟩
  rw [hsum]
  set H := val h + val l with hHd
  clear_value H
  have hln : |val ((h - (h + l)) + l)| ≤ 1 / 9007199254740992 * |H| + η := by
    have e : val ((h - (h + l)) + l) = -(val (h + l) - H) := by linarith only [hsum]
    rw [e, abs_neg, vhn, ← hu]; exact roundAt_err _
  have hHb : |H| ≤ 1100 := by
    have := abs_le_of_sub hK; linarith only [this, hLb]
  have hlnb : |val ((h - (h + l)) + l)| ≤ 1 := by linarith only [hln, hHb, hη, abs_nonneg H]
  have hhnb : |val (h + l)| ≤ 1101 := by
    have e : val (h + l) = H - val ((h - (h + l)) + l) := by linarith only [hsum]
    rw [e]; have := abs_sub H (val ((h - (h + l)) + l)); linarith only [this, hHb, hlnb]
  exact ⟨hK, hln, hHb, hlnb, hhnb⟩

/-! ## The errors on reals -/

/-- `c` against `nl·L`, on reals: `c ≈ nl·hn` and `hn ≈ L` (`Mathri.Pow`'s `pn_real_c`). -/
private theorem g_real_c {c nl nh hn ln Lg η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 200)
    (hnl : |nl| ≤ 2 ^ 10) (hrel : |nl| ≤ 1 / 2 ^ 43 * |nh|) (hX : |nh * Lg| ≤ 1078)
    (hK : |hn + ln - Lg| ≤ 1185 / 2 ^ 74 * |Lg|)
    (hln : |ln| ≤ 1 / 9007199254740992 * |hn + ln| + η) (hQ : |nl * hn| ≤ 1 / 2 ^ 32)
    (ec : |c - nl * hn| ≤ 1 / 9007199254740992 * |nl * hn| + η) :
    |c - nl * Lg| ≤ 1 / 2 ^ 83 := by
  have f1 : |hn + ln| ≤ |Lg| + 1185 / 2 ^ 74 * |Lg| := by
    have := abs_sub_abs_le_abs_sub (hn + ln) Lg; linarith only [this, hK]
  have f2 : |hn - Lg| ≤ |hn + ln - Lg| + |ln| := by
    have e : hn - Lg = (hn + ln - Lg) - ln := by ring
    rw [e]; exact abs_sub _ _
  have hd : |hn - Lg| ≤ 1 / 2 ^ 52 * |Lg| + 2 * η := by
    linarith only [f2, hK, hln, f1, hη0, abs_nonneg Lg]
  have hnL : |nl| * |Lg| ≤ 1078 / 2 ^ 43 := by
    have h1 := mul_le_mul_of_nonneg_right hrel (abs_nonneg Lg)
    have e : 1 / 2 ^ 43 * |nh| * |Lg| = 1 / 2 ^ 43 * |nh * Lg| := by rw [abs_mul]; ring
    linarith only [h1, e, hX]
  have hm : |nl * (hn - Lg)| ≤ 1 / 2 ^ 84 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hd (abs_nonneg nl)
    have h2 : |nl| * (2 * η) ≤ 2 ^ 10 * (2 * η) := mul_le_mul_of_nonneg_right hnl (by positivity)
    have e : |nl| * (1 / 2 ^ 52 * |Lg| + 2 * η) = 1 / 2 ^ 52 * (|nl| * |Lg|) + |nl| * (2 * η) := by ring
    rw [e] at h1
    linarith only [h1, h2, hnL, hη]
  have e : c - nl * Lg = (c - nl * hn) + nl * (hn - Lg) := by ring
  rw [e]
  have := abs_add_le (c - nl * hn) (nl * (hn - Lg))
  linarith only [this, ec, hQ, hm, hη]

/-! ## The errors in binary64 -/

section
variable {hn ln : Binary64} {Lg : ℝ} (hP : CnPair hn ln Lg)
include hP

/-- `th0 = RN(y·hn)` is finite, for `|y| ≤ 2^64`. -/
private theorem g_th_fin {y : Binary64} (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64) : Fin64 (gTh0 hn y) := by
  obtain ⟨fhn, -, -, -, -, -, hhnb⟩ := hP
  have hp : |val y * val hn| ≤ 2 ^ 64 * 1101 := by
    rw [abs_mul]; exact mul_le_mul hy hhnb (abs_nonneg _) (by positivity)
  exact mul_fin fy fhn (hp.trans (by norm_num))

set_option maxRecDepth 10000 in
/-- **`th0`, coarsely**: within `2^-50·|th0| + 2^-100` of `y·L`, for any `th0` (`Mathri.Pow.pd_crude`). -/
private theorem g_crude0 {y : Binary64} (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64) :
    Fin64 (gTh0 hn y) ∧ |val y * Lg - val (gTh0 hn y)| ≤ 1 / 2 ^ 50 * |val (gTh0 hn y)| + 1 / 2 ^ 100 := by
  have fth := g_th_fin hP fy hy
  obtain ⟨fhn, fln, hK, hln, hHb, hlnb, hhnb⟩ := hP
  refine ⟨fth, ?_⟩
  have ethd : gTh0 hn y = y * hn := rfl
  rw [ethd] at fth ⊢
  set H := val hn + val ln with hHd
  clear_value H
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set th := y * hn
  have eth : |val th - val y * val hn| ≤ 1 / 9007199254740992 * |val y * val hn| + η := by
    rw [mul_val fth, ← hu]; exact roundAt_err _
  have hE : |val y * Lg| = |val y| * |Lg| := abs_mul _ _
  have hP' : |val y| * |H| ≤ |val y * Lg| * (1 + 1185 / 2 ^ 74) := by
    rw [hE]
    have h1 : |H| ≤ |Lg| * (1 + 1185 / 2 ^ 74) := by
      have := abs_le_of_sub hK; linarith only [this]
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (val y)); linarith only [this]
  have hyl : |val y * val ln| ≤ 1 / 9007199254740992 * (|val y| * |H|) + 2 ^ 64 * (1 / 2 ^ 200) := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hln (abs_nonneg (val y))
    have h3 : |val y| * η ≤ 2 ^ 64 * (1 / 2 ^ 200) := mul_le_mul hy hη hη0 (by positivity)
    have h4 : |val y| * (1 / 9007199254740992 * |H| + η) =
        1 / 9007199254740992 * (|val y| * |H|) + |val y| * η := by ring
    rw [h4] at h1; linarith only [h1, h3]
  have hZ : |val y * val hn| ≤ |val y| * |H| + |val y * val ln| := by
    have e : val y * val hn = val y * H - val y * val ln := by rw [hHd]; ring
    rw [e]; have := abs_sub (val y * H) (val y * val ln); rw [abs_mul (val y) H] at this
    exact this
  have hyH : |val y * H - val y * Lg| ≤ 1185 / 2 ^ 74 * |val y * Lg| := by
    rw [← mul_sub, abs_mul, hE, mul_comm (1185 / 2 ^ 74 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hK) (abs_nonneg _)
  have e : val y * Lg - val th = (val y * Lg - val y * H) + val y * val ln + (val y * val hn - val th) := by
    rw [hHd]; ring
  have hD : |val y * Lg - val th| ≤ 1185 / 2 ^ 74 * |val y * Lg| + |val y * val ln| +
      (1 / 9007199254740992 * |val y * val hn| + η) := by
    rw [e]
    have h1 := abs_add_le ((val y * Lg - val y * H) + val y * val ln) (val y * val hn - val th)
    have h2 := abs_add_le (val y * Lg - val y * H) (val y * val ln)
    rw [abs_sub_comm (val y * Lg)] at h2
    rw [abs_sub_comm (val y * val hn)] at h1
    linarith only [h1, h2, hyH, eth]
  have hEt : |val y * Lg| ≤ |val th| + |val y * Lg - val th| := by
    have := abs_sub_abs_le_abs_sub (val y * Lg) (val th); linarith only [this]
  linarith only [hD, hEt, hP', hyl, hZ, hη, abs_nonneg (val y * Lg)]

set_option maxRecDepth 10000 in
/-- **`th0 + tl0`**: within `κ·|y·L| + 2^-90` of `y·L`, for `|th0| ≤ 1076` (`Mathri.Pow.pd_t`). -/
private theorem g_t0 {y : Binary64} (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64)
    (hth : |val (gTh0 hn y)| ≤ 1076) :
    Fin64 (gTh0 hn y) ∧ Fin64 (gTl0 nf hn ln y) ∧ |val (gTl0 nf hn ln y)| ≤ 3129 / 2 ^ 53 ∧
      |val (gTh0 hn y) + val (gTl0 nf hn ln y) - val y * Lg| ≤
        1185 / 2 ^ 74 * |val y * Lg| + 1 / 2 ^ 90 := by
  have fth := g_th_fin hP fy hy
  obtain ⟨fhn, fln, hK, hln, hHb, hlnb, hhnb⟩ := hP
  have ethd : gTh0 hn y = y * hn := rfl
  have etld : gTl0 nf hn ln y = pdTP nf y hn (y * hn) + y * ln := rfl
  rw [etld, ethd]
  rw [ethd] at hth fth
  set H := val hn + val ln with hHd
  clear_value H
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have eth : |val (y * hn) - val y * val hn| ≤
      1 / 9007199254740992 * |val y * val hn| + η := by rw [mul_val fth, ← hu]; exact roundAt_err _
  have hZ : |val y * val hn| ≤ 1077 := by
    have := abs_sub_abs_le_abs_sub (val y * val hn) (val (y * hn))
    rw [abs_sub_comm (val y * val hn)] at this
    linarith only [this, eth, hth, hη]
  have hyln : |val y * val ln| ≤ 1 / 2 ^ 42 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hln (abs_nonneg (val y))
    have h2 : |val y| * |H| ≤ |val y| * |val hn| + |val y| * |val ln| := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [hHd]; exact abs_add_le _ _
    have h3 : |val y| * η ≤ 2 ^ 64 * (1 / 2 ^ 200) := mul_le_mul hy hη hη0 (by positivity)
    have hZ' : |val y| * |val hn| ≤ 1077 := by rw [← abs_mul]; exact hZ
    have h4 : |val y| * (1 / 9007199254740992 * |H| + η) =
        1 / 9007199254740992 * (|val y| * |H|) + |val y| * η := by ring
    rw [h4] at h1
    linarith only [h1, h2, h3, hZ']
  obtain ⟨ftl, htl, etl⟩ := pd_tl (nf := nf) fy fhn fln hy (hhnb.trans (by norm_num)) hlnb hyln fth hth
  refine ⟨fth, ftl, htl, ?_⟩
  have e : val (y * hn) + val (pdTP nf y hn (y * hn) + y * ln) -
      val y * Lg = (val (y * hn) + val (pdTP nf y hn (y * hn) + y * ln) -
        (val y * val hn + val y * val ln)) + val y * (H - Lg) := by
    rw [hHd]; ring
  rw [e]
  have h1 := abs_add_le (val (y * hn) + val (pdTP nf y hn (y * hn) + y * ln) -
        (val y * val hn + val y * val ln)) (val y * (H - Lg))
  have h2 : |val y * (H - Lg)| ≤ 1185 / 2 ^ 74 * |val y * Lg| := by
    rw [abs_mul, abs_mul, ← mul_assoc, mul_comm (1185 / 2 ^ 74 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hK (abs_nonneg _)
  linarith only [h1, h2, etl]

variable {nh nl : Binary64} (fh : Fin64 nh) (fl : Fin64 nl) (hnh : |val nh| ≤ 2 ^ 63)
  (hnl : |val nl| ≤ 2 ^ 10)
include fh fl hnh hnl

/-- `th0`, `c` and `th` are finite, with their rounding errors (`Mathri.Pow`'s `pn_th`). -/
private theorem g_th :
    Fin64 (gTh0 hn nh) ∧ Fin64 (gC hn nl) ∧ Fin64 (gTh hn nh nl) ∧
      |val (gTh0 hn nh) - val nh * val hn| ≤ 1 / 9007199254740992 * |val nh * val hn| + η ∧
      |val (gC hn nl) - val nl * val hn| ≤ 1 / 9007199254740992 * |val nl * val hn| + η ∧
      |val (gTh hn nh nl) - (val (gTh0 hn nh) + val (gC hn nl))| ≤
        1 / 9007199254740992 * |val (gTh0 hn nh) + val (gC hn nl)| + η := by
  have fth0 := g_th_fin hP fh (hnh.trans (by norm_num))
  obtain ⟨fhn, -, -, -, -, -, hhnb⟩ := hP
  have hu := u_eq
  have hη := η_le
  have hP' : |val nh * val hn| ≤ 2 ^ 63 * 1101 := by
    rw [abs_mul]; exact mul_le_mul hnh hhnb (abs_nonneg _) (by positivity)
  have hQ : |val nl * val hn| ≤ 2 ^ 10 * 1101 := by
    rw [abs_mul]; exact mul_le_mul hnl hhnb (abs_nonneg _) (by positivity)
  have fc : Fin64 (gC hn nl) := mul_fin fl fhn (hQ.trans (by norm_num))
  have e0 : |val (gTh0 hn nh) - val nh * val hn| ≤ 1 / 9007199254740992 * |val nh * val hn| + η := by
    have := roundAt_err (val nh * val hn)
    rw [← mul_val (show Fin64 (nh * hn) from fth0), hu] at this; exact this
  have ec : |val (gC hn nl) - val nl * val hn| ≤ 1 / 9007199254740992 * |val nl * val hn| + η := by
    have := roundAt_err (val nl * val hn)
    rw [← mul_val (show Fin64 (nl * hn) from fc), hu] at this; exact this
  have b0 : |val (gTh0 hn nh)| ≤ 2 ^ 75 := by
    have := abs_sub_abs_le_abs_sub (val (gTh0 hn nh)) (val nh * val hn)
    linarith only [this, e0, hP', hη]
  have bc : |val (gC hn nl)| ≤ 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub (val (gC hn nl)) (val nl * val hn)
    linarith only [this, ec, hQ, hη]
  have fth : Fin64 (gTh hn nh nl) := add_fin fth0 fc (by
    have := abs_add_le (val (gTh0 hn nh)) (val (gC hn nl))
    exact this.trans (by linarith only [b0, bc]))
  refine ⟨fth0, fc, fth, e0, ec, ?_⟩
  have := roundAt_err (val (gTh0 hn nh) + val (gC hn nl))
  rw [← add_val (show Fin64 (gTh0 hn nh + gC hn nl) from fth), hu] at this; exact this

set_option maxRecDepth 10000 in
/-- **The exponent, coarsely**: `th` within `2^-40·|th| + 2^-90` of `n·L`, for any `th`. -/
theorem gcrude (hrel : |val nl| ≤ 1 / 2 ^ 43 * |val nh|) :
    Fin64 (gTh hn nh nl) ∧
      |(val nh + val nl) * Lg - val (gTh hn nh nl)| ≤ 1 / 2 ^ 40 * |val (gTh hn nh nl)| + 1 / 2 ^ 90 := by
  obtain ⟨-, -, fth, e0, ec, eth⟩ := g_th hP fh fl hnh hnl
  obtain ⟨-, h0⟩ := g_crude0 hP fh (hnh.trans (by norm_num))
  refine ⟨fth, ?_⟩
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hQ : |val nl * val hn| ≤ 1 / 2 ^ 43 * |val nh * val hn| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hrel (abs_nonneg _)
  have h1 : |val nl * Lg| ≤ 1 / 2 ^ 43 * |val nh * Lg| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hrel (abs_nonneg _)
  rw [add_mul]
  exact pn_real_crude hη0 hη hQ e0 ec eth h0 h1

set_option maxRecDepth 10000 in
/-- **The exponent**: `th + tl` near `n·L`, for `|th| ≤ 1075` (`Mathri.Pow.pn_t`). -/
theorem gt (hrel : |val nl| ≤ 1 / 2 ^ 43 * |val nh|) (hth : |val (gTh hn nh nl)| ≤ 1075) :
    Fin64 (gTh hn nh nl) ∧ Fin64 (gTl nf hn ln nh nl) ∧ |val (gTl nf hn ln nh nl)| ≤ 4208 / 2 ^ 53 ∧
      |val (gTh hn nh nl) + val (gTl nf hn ln nh nl) - (val nh + val nl) * Lg| ≤
        1185 / 2 ^ 74 * |(val nh + val nl) * Lg| + 1 / 2 ^ 80 := by
  obtain ⟨fth0, fc, fth, e0, ec, eth⟩ := g_th hP fh fl hnh hnl
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hQ : |val nl * val hn| ≤ 1 / 2 ^ 43 * |val nh * val hn| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hrel (abs_nonneg _)
  obtain ⟨-, hth0, hQb, hd0, heth⟩ := pn_real_a hη hQ e0 ec eth hth
  obtain ⟨-, ftl0, htl0, het0⟩ := g_t0 (nf := nf) hP fh (hnh.trans (by norm_num)) hth0
  obtain ⟨-, -, hK, hln, -, -, -⟩ := hP
  set th0 := gTh0 hn nh
  set th := gTh hn nh nl
  set c := gC hn nl
  set tl0 := gTl0 nf hn ln nh
  -- `d = th0 - th`, `e2 = d + c`, `tl = tl0 + e2`
  have fd : Fin64 (th0 - th) := sub_fin fth0 fth (by
    have := abs_sub (val th0) (val th)
    exact this.trans (by linarith only [hth0, hth]))
  have ed : |val (th0 - th) - (val th0 - val th)| ≤
      1 / 9007199254740992 * |val th0 - val th| + η := by
    rw [sub_val fd, ← hu]; exact roundAt_err _
  have bd : |val (th0 - th)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (th0 - th)) (val th0 - val th)
    linarith only [this, ed, hd0, hη]
  have bc : |val c| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val c) (val nl * val hn)
    linarith only [this, ec, hQb, hη]
  have fe : Fin64 ((th0 - th) + c) := add_fin fd fc (by
    have := abs_add_le (val (th0 - th)) (val c)
    exact this.trans (by linarith only [bd, bc]))
  have ee : |val ((th0 - th) + c) - (val (th0 - th) + val c)| ≤
      1 / 9007199254740992 * |val (th0 - th) + val c| + η := by
    rw [add_val fe, ← hu]; exact roundAt_err _
  have be : |val ((th0 - th) + c)| ≤ 3 := by
    have g1 := abs_sub_abs_le_abs_sub (val ((th0 - th) + c)) (val (th0 - th) + val c)
    have g2 := abs_add_le (val (th0 - th)) (val c)
    linarith only [g1, g2, ee, bd, bc, hη]
  have ftl : Fin64 (gTl nf hn ln nh nl) := add_fin ftl0 fe (by
    have := abs_add_le (val tl0) (val ((th0 - th) + c))
    exact this.trans (by linarith only [htl0, be]))
  have et : |val (gTl nf hn ln nh nl) - (val tl0 + val ((th0 - th) + c))| ≤
      1 / 9007199254740992 * |val tl0 + val ((th0 - th) + c)| + η := by
    have := roundAt_err (val tl0 + val ((th0 - th) + c))
    rw [← add_val (show Fin64 (tl0 + ((th0 - th) + c)) from ftl), hu] at this; exact this
  obtain ⟨htl, hsum⟩ := pn_real_b hη hd0 heth ed ee htl0 et
  refine ⟨fth, ftl, htl, ?_⟩
  have hX0 : |val nh * Lg| ≤ 1078 := by
    have g1 := abs_sub_abs_le_abs_sub (val nh * Lg) (val th0 + val tl0)
    rw [abs_sub_comm] at g1
    have g2 := abs_add_le (val th0) (val tl0)
    have g3 : 1185 / 2 ^ 74 * |val nh * Lg| ≤ 1 / 2 ^ 50 * |val nh * Lg| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [g1, g2, g3, het0, hth0, htl0]
  have hc := g_real_c hη0 hη hnl hrel hX0 hK hln hQb ec
  have h1 : |val nl * Lg| ≤ 1078 / 2 ^ 43 := by
    have g := mul_le_mul_of_nonneg_right hrel (abs_nonneg Lg)
    have e : 1 / 2 ^ 43 * |val nh| * |Lg| = 1 / 2 ^ 43 * |val nh * Lg| := by rw [abs_mul]; ring
    rw [← abs_mul] at g
    linarith only [g, e, hX0]
  have hXX : |val nh * Lg| ≤ |(val nh + val nl) * Lg| + |val nl * Lg| := by
    have e : val nh * Lg = (val nh + val nl) * Lg - val nl * Lg := by ring
    rw [e]; exact abs_sub _ _
  have e : val th + val (gTl nf hn ln nh nl) - (val nh + val nl) * Lg =
      (val th + val (gTl nf hn ln nh nl) - (val th0 + val tl0 + val c)) +
      (val th0 + val tl0 - val nh * Lg) + (val c - val nl * Lg) := by
    ring
  rw [e]
  have g1 := abs_add_le ((val th + val (gTl nf hn ln nh nl) - (val th0 + val tl0 + val c)) +
      (val th0 + val tl0 - val nh * Lg)) (val c - val nl * Lg)
  have g2 := abs_add_le (val th + val (gTl nf hn ln nh nl) - (val th0 + val tl0 + val c))
      (val th0 + val tl0 - val nh * Lg)
  linarith only [g1, g2, hsum, het0, hc, hXX, h1]

end

set_option maxRecDepth 100000 in
/-- **The core on a pair**: within one ulp of `2^(n·L)`, or `+∞` beyond the largest finite value
(`Mathri.Pow.pnMag_spec`). -/
theorem gMag_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {hn ln : Binary64}
    {Lg : ℝ} (hP : CnPair hn ln Lg) {nh nl : Binary64} (fh : Fin64 nh) (fl : Fin64 nl)
    (hnh : |val nh| ≤ 2 ^ 63) (hnl : |val nl| ≤ 2 ^ 10) (hrel : |val nl| ≤ 1 / 2 ^ 43 * |val nh|) :
    Close64 (gMag nf E hn ln nh nl) ((2 : ℝ) ^ ((val nh + val nl) * Lg)) 0 := by
  obtain ⟨fth, hcr⟩ := gcrude hP fh fl hnh hnl hrel
  set X := (val nh + val nl) * Lg with hXd
  obtain ⟨fc, vc⟩ := w1024q_spec
  obtain ⟨fd, vd⟩ := wM1075_spec
  have hr0 := Mathri.Real.two_rpow_pos X
  unfold gMag
  by_cases c1 : val (gTh hn nh nl) < 1024 + 1 / 2 ^ 40
  · rw [ite_eq_left ((lt_dec fth fc).2 (by rw [vc]; exact c1))]
    by_cases c2 : -1075 < val (gTh hn nh nl)
    · rw [ite_eq_left ((lt_dec fd fth).2 (by rw [vd]; exact c2))]
      obtain ⟨-, ftl, htl, het⟩ := gt (nf := nf) hP fh fl hnh hnl hrel
        (by rw [abs_le]; constructor <;> linarith only [c1, c2])
      rw [← hXd] at het
      have hXb : |X| ≤ 1075 + 1 / 2 ^ 39 := by
        have := abs_le_of_sub (show |X - (val (gTh hn nh nl) + val (gTl nf hn ln nh nl))| ≤
          1185 / 2 ^ 74 * |X| + 1 / 2 ^ 80 by rwa [abs_sub_comm])
        have h2 : |val (gTh hn nh nl) + val (gTl nf hn ln nh nl)| ≤ 1075 + 1 / 2 ^ 40 := by
          rw [abs_le]; obtain ⟨a, b⟩ := abs_le.1 htl; constructor <;> linarith only [a, b, c1, c2]
        linarith only [this, h2]
      have hd : 1185 / 2 ^ 74 * |X| ≤ 1185 / 2 ^ 74 * (1075 + 1 / 2 ^ 39) :=
        mul_le_mul_of_nonneg_left hXb (by norm_num)
      exact pd_main hE fth ftl c2 c1 (htl.trans (by norm_num)) (het.trans (by linarith only [hd]))
    · rw [ite_eq_right (fun h => c2 (by have := (lt_dec fd fth).1 h; rwa [vd] at this))]
      have hX : X ≤ -1074 := by
        have h1 : |val (gTh hn nh nl)| = -val (gTh hn nh nl) := abs_of_neg (by linarith only [c2])
        rw [h1] at hcr
        have := (abs_le.1 hcr).2
        linarith only [this, c2]
      have h0 : Fin64 (ofW64 0#64) ∧ val (ofW64 0#64) = 0 := zero64_spec
      refine Or.inl ⟨h0.1, ?_⟩
      rw [h0.2, zero_sub, abs_neg, abs_of_pos hr0, zpow_zero, one_mul]
      exact (Mathri.Exp2.two_rpow_zpow (k := -1074) (by exact_mod_cast hX)).trans (ulp64_ge_min _)
  · rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fc).1 h; rwa [vc] at this))]
    push Not at c1
    have hX : 1024 ≤ X := by
      by_cases c3 : 1025 ≤ val (gTh hn nh nl)
      · have h1 : |val (gTh hn nh nl)| = val (gTh hn nh nl) := abs_of_pos (by linarith only [c3])
        rw [h1] at hcr
        have := (abs_le.1 hcr).1
        linarith only [this, c3]
      · push Not at c3
        obtain ⟨-, -, htl, het⟩ := gt (nf := nf) hP fh fl hnh hnl hrel
          (by rw [abs_le]; constructor <;> linarith only [c1, c3])
        rw [← hXd] at het
        have hXb : |X| ≤ 1026 := by
          have := abs_le_of_sub (show |X - (val (gTh hn nh nl) + val (gTl nf hn ln nh nl))| ≤
            1185 / 2 ^ 74 * |X| + 1 / 2 ^ 80 by rwa [abs_sub_comm])
          have h2 : |val (gTh hn nh nl) + val (gTl nf hn ln nh nl)| ≤ 1025.5 := by
            rw [abs_le]; obtain ⟨a, b⟩ := abs_le.1 htl; constructor <;> linarith only [a, b, c1, c3]
          linarith only [this, h2]
        obtain ⟨a, -⟩ := abs_le.1 htl
        obtain ⟨-, b⟩ := abs_le.1 het
        linarith only [a, b, c1, hXb]
    refine Or.inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 hr0.le)]; rfl
    · rw [abs_of_pos hr0, zpow_zero, one_mul, max64_def]
      have := Mathri.Exp2.zpow_two_rpow (k := 1024) (by exact_mod_cast hX)
      have hu : 0 ≤ ulp ((2 : ℝ) ^ X) := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
      have h2 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_cast
      have h3 : (0 : ℝ) < 2 ^ 971 := by positivity
      linarith only [this, hu, h2, h3]

end Mathri.Compoundn
