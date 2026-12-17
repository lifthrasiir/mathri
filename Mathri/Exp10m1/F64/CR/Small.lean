/-
What the two small paths of the correctly rounded binary64 `exp10m1` share: `z = x·log 10` as
`zh + zl` (`zPair_spec`: `zh = RN(x·C1H)`, `zl = RN(zlo + RN(x·C1L))` with the exact error `zlo` of
`x·C1H`, by FMA or by Dekker's product, `ZloGood`), within `2^-103·|x|` of `x·log 10` from
`|x| ≥ 2^-480` up; and Ziv's test with relative errors only (`smZiv_spec`: the slack is `2^-1000`,
not `expm1`'s `2^-200`, since the width `|zh|·2^-100` may lie near `2^-579`).
-/
module

public import Mathri.Exp10m1.F64.CR.Fn
public import Mathri.F64.TwoProd
import Mathri.Expm1.F64.Ziv
import Mathri.Exp10.Real
import Mathri.Exp2.F64.CR.Fast
import Mathri.F64.FmaN
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (emZiv le_2_1023'')

set_option exponentiation.threshold 2000

/-! ## The constants -/

set_option maxRecDepth 10000 in
theorem wL10H_spec : Fin64 (d64 wL10H) ∧ val (d64 wL10H) = 2592480341699211 / 2 ^ 50 := by
  have := of_decodes (w := wL10H) (q := 2592480341699211 / 2 ^ 50) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 10000 in
theorem wL10L_spec : Fin64 (d64 wL10L) ∧ val (d64 wL10L) = -8805633374462953 / 2 ^ 105 := by
  have := of_decodes (w := wL10L) (q := -8805633374462953 / 2 ^ 105) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 10000 in
theorem wK100_spec : Fin64 (d64 wK100) ∧ val (d64 wK100) = 2 ^ (-100 : ℤ) := by
  have := of_decodes (w := wK100) (q := 1 / 2 ^ 100) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `C1H + C1L` is within `2^-106` of `log 10`. -/
theorem l10_err :
    |Real.log 10 - ((2592480341699211 : ℝ) / 2 ^ 50 + -8805633374462953 / 2 ^ 105)| ≤ 1 / 2 ^ 106 := by
  obtain ⟨h1, h2⟩ := Exp10.ln10_mem
  have k1 : ((Exp10.ln10Lo : ℚ) : ℝ) = 783529105480883066805338482703447369890 / 2 ^ 128 := by
    unfold Exp10.ln10Lo; push_cast; ring
  have k2 : ((Exp10.ln10Hi : ℚ) : ℝ) = 783529105480883066805338482703447369893 / 2 ^ 128 := by
    unfold Exp10.ln10Hi; push_cast; ring
  rw [k1] at h1; rw [k2] at h2
  rw [abs_le]; constructor <;> linarith only [h1, h2]

theorem η_le1000 : η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-! ## `zl`, the exact error of `x·C1H` -/

/-- What the small paths need of `zlo`: `x·C1H - RN(x·C1H)`, exactly. -/
def ZloGood (zlo : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 480 ≤ |val x| → |val x| ≤ 1 →
    Fin64 (zlo x (x * d64 wL10H)) ∧
      val (zlo x (x * d64 wL10H)) = val x * val (d64 wL10H) - val (x * d64 wL10H)

set_option maxRecDepth 8000 in
private theorem zlo_good_N (nf : Bool) : ZloGood (fun x zh => fmsN nf x (d64 wL10H) zh) := by
  intro x hx h0 h1
  obtain ⟨fC, vC⟩ := wL10H_spec
  have aC : |val (d64 wL10H)| = 2592480341699211 / 2 ^ 50 := by rw [vC]; norm_num
  have p484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 480 := by
    rw [show (1 : ℝ) / 2 ^ 480 = 2 ^ (-480 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g1 : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have g4 : (4 : ℝ) ≤ 2 ^ (500 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g2 : (4 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨-, f, v⟩ := fmsN_spec nf hx fC (p484.trans h0) (h1.trans g1)
    (by rw [aC]; exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by norm_num))
    (by rw [aC]; exact le_trans (by norm_num) g4)
    (by rw [abs_mul, aC]; nlinarith only [h1, g2])
  exact ⟨f, v⟩

/-- The exact error by FMA. -/
theorem zlo_good_fma : ZloGood (fun x zh => ExecFloat.Binary.fma x (d64 wL10H) (-zh)) :=
  zlo_good_N false

/-- The exact error by Dekker's product. -/
theorem zlo_good_dk : ZloGood (fun x zh => dkP x (d64 wL10H) zh) :=
  zlo_good_N true

/-! ## `zh + zl` -/

set_option maxHeartbeats 1000000 in
/-- **`zh + zl` against `x·log 10`.** -/
theorem zPair_spec {zlo : Binary64 → Binary64 → Binary64} (hZ : ZloGood zlo) {x : Binary64}
    (hx : Fin64 x) {a : ℝ} (ha : |val x| = a) (ha0 : 1 / 2 ^ 480 ≤ a) (ha1 : a ≤ 1 / 32) :
    Fin64 (zPair zlo x).1 ∧ Fin64 (zPair zlo x).2 ∧
      a * 2.3 ≤ |val (zPair zlo x).1| ∧ |val (zPair zlo x).1| ≤ a * 2.31 ∧
      |val (zPair zlo x).1 + val (zPair zlo x).2 - val x * Real.log 10| ≤ a / 2 ^ 103 ∧
      |val (zPair zlo x).2| ≤ a / 2 ^ 50 := by
  obtain ⟨fC, vC⟩ := wL10H_spec
  obtain ⟨fL, vL⟩ := wL10L_spec
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hη : η ≤ a / 2 ^ 500 := η_le1000.trans (by linarith only [ha0])
  have hu := u_val
  -- `zh`
  have aC : |val (d64 wL10H)| = 2592480341699211 / 2 ^ 50 := by rw [vC]; norm_num
  obtain ⟨fz, ez, -⟩ := rn_mul hx fC (le_of_eq ha) (le_of_eq aC) (by nlinarith only [ha1, hpos])
  have hxC : |val x * val (d64 wL10H)| = a * (2592480341699211 / 2 ^ 50) := by rw [abs_mul, ha, aC]
  rw [hxC, hu] at ez
  set zh := x * d64 wL10H
  have bz := abs_le.1 ez
  -- `zlo`
  obtain ⟨fo, vo⟩ := hZ x hx (by rw [ha]; exact ha0) (by rw [ha]; linarith only [ha1])
  set zo := zlo x zh
  have ao : |val zo| ≤ a * 2.31 / 2 ^ 53 := by
    rw [vo, abs_sub_comm]; linarith only [ez, hη, hpos]
  -- `t = RN(x·C1L)`
  have aL : |val (d64 wL10L)| = 8805633374462953 / 2 ^ 105 := by rw [vL]; norm_num
  obtain ⟨ft, et, -⟩ := rn_mul hx fL (le_of_eq ha) (le_of_eq aL) (by nlinarith only [ha1, hpos])
  have hxL : |val x * val (d64 wL10L)| = a * (8805633374462953 / 2 ^ 105) := by rw [abs_mul, ha, aL]
  rw [hxL, hu] at et
  set t := x * d64 wL10L
  have at' : |val t| ≤ a * 1.96 / 2 ^ 53 := by
    have := abs_le_of_sub et; rw [hxL] at this; linarith only [this, hη, hpos]
  -- `zl = RN(zo + t)`
  obtain ⟨fl, el, -⟩ := rn_add fo ft ao at' (by linarith only [ha1, hpos])
  have hot : |val zo + val t| ≤ a * 4.27 / 2 ^ 53 :=
    (abs_add_le _ _).trans (by linarith only [ao, at'])
  rw [hu] at el
  have el' : |val (zo + t) - (val zo + val t)| ≤ a * 4.27 / 2 ^ 106 + η := by
    have := mul_le_mul_of_nonneg_left hot (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [el, this]
  have hzp : zPair zlo x = (zh, zo + t) := rfl
  rw [hzp]
  -- `|zh|`
  have hzh1 : a * 2.3 ≤ |val zh| := by
    have := abs_sub_abs_le_abs_sub (val x * val (d64 wL10H)) (val zh)
    rw [abs_sub_comm (val x * val (d64 wL10H)), hxC] at this
    linarith only [this, ez, hη, hpos]
  have hzh2 : |val zh| ≤ a * 2.31 := by
    have := abs_le_of_sub ez; rw [hxC] at this; linarith only [this, hη, hpos]
  -- the error
  have hl10 : |val x * (val (d64 wL10H) + val (d64 wL10L) - Real.log 10)| ≤ a / 2 ^ 106 := by
    rw [abs_mul, ha, vC, vL, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left l10_err hpos.le).trans (le_of_eq (by ring))
  have et' : |val t - val x * val (d64 wL10L)| ≤ a * 0.98 / 2 ^ 105 + η := by
    linarith only [et, hpos]
  have e : val zh + val (zo + t) - val x * Real.log 10 = (val (zo + t) - (val zo + val t)) +
      (val t - val x * val (d64 wL10L)) +
      val x * (val (d64 wL10H) + val (d64 wL10L) - Real.log 10) := by rw [vo]; ring
  refine ⟨fz, fl, hzh1, hzh2, ?_, ?_⟩
  · rw [e]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [el', et', hl10, hη, hpos]
  · have := abs_le_of_sub el'; linarith only [this, hot, hη, hpos]

/-! ## Ziv's test with relative errors -/

set_option maxHeartbeats 1000000 in
/-- **Ziv's rounding test** (`Mathri.Expm1.zivE` with the slack `2^-1000`). -/
theorem zivR {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 4) (hl : |val l| ≤ 2 ^ 50)
    (hH : |val h| ≤ 2 ^ 60) (hm : δ + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 1000 ≤ val e)
    (heq : val (h + (l - e)) = val (h + (l + e))) :
    Fin64 (h + (l - e)) ∧ val (h + (l - e)) = Model.roundAt fmt y := by
  have hu := u_val
  have hη := η_le1000
  set H := val h with hHd
  set L := val l with hLd
  set ev := val e with hev
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  have f1 : Fin64 (l - e) := sub_fin fl fe (le_2_1023'' (by
    have := abs_sub L ev; rw [abs_of_nonneg he0] at this; linarith only [this, hl, he1]))
  have f2 : Fin64 (l + e) := add_fin fl fe (le_2_1023'' (by
    have := abs_add_le L ev; rw [abs_of_nonneg he0] at this; linarith only [this, hl, he1]))
  have e1 : |val (l - e) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + e) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  rw [abs_of_nonneg he0] at a1 a2
  have b1 : |val (l - e)| ≤ 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (val (l - e)) (L - ev)
    linarith only [this, e1, a1, hl, he1, hη]
  have b2 : |val (l + e)| ≤ 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (val (l + e)) (L + ev)
    linarith only [this, e2, a2, hl, he1, hη]
  have g1 : Fin64 (h + (l - e)) := add_fin fh f1 (le_2_1023'' (by
    have := abs_add_le H (val (l - e)); linarith only [this, b1, hH]))
  have g2 : Fin64 (h + (l + e)) := add_fin fh f2 (le_2_1023'' (by
    have := abs_add_le H (val (l + e)); linarith only [this, b2, hH]))
  refine ⟨g1, ?_⟩
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  have c1 : H + val (l - e) ≤ y := by
    linarith only [h1b2, a1, hyb2, hm, hη, he0, abs_nonneg (L - ev)]
  have c2 : y ≤ H + val (l + e) := by
    linarith only [h2b1, a2, hyb1, hm, hη, he0, abs_nonneg (L + ev)]
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← add_val g1] at m1
  rw [← add_val g2, ← heq] at m2
  exact le_antisymm m1 m2

/-- **The test in the small paths**: the accurate path, or `RN(y)`. -/
theorem smZiv_spec {acc : BitVec 64 → Binary64} {u : BitVec 64}
    {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 4) (hl : |val l| ≤ 2 ^ 50)
    (hH : |val h| ≤ 2 ^ 60) (hm : δ + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 1000 ≤ val e) :
    emZiv id acc u h l e = acc u ∨
      (Fin64 (emZiv id acc u h l e) ∧ val (emZiv id acc u h l e) = Model.roundAt fmt y) := by
  unfold emZiv
  simp only
  split_ifs with hb
  · exact Or.inl rfl
  · have heq := Mathri.Exp2.eq_of_xor hb
    obtain ⟨g, v⟩ := zivR fh fl fe hy he0 he1 hl hH hm (by rw [heq])
    exact Or.inr ⟨g, v⟩

/-! ## What the small paths give -/

/-- What a small path's triple `(s, l, w)` gives against `y = 10^x - 1`: Ziv's test of `cr` with
the slack `2^-1000` (`smZiv_of_ok`), and the step toward zero of `_in`, for which `w`, `|l|` and the
error lie far below `|y|`. -/
def SmOK (s l w : Binary64) (y : ℝ) : Prop :=
  Fin64 s ∧ Fin64 l ∧ Fin64 w ∧ 0 ≤ val w ∧ val w ≤ 4 ∧ |val l| ≤ 2 ^ 50 ∧ |val s| ≤ 2 ^ 60 ∧
    (∃ δ : ℝ, |val s + val l - y| ≤ δ ∧ δ + (|val l| + val w) / 2 ^ 53 + 1 / 2 ^ 1000 ≤ val w) ∧
    |val l| ≤ |y| / 8 ∧ val w ≤ |y| / 2 ^ 56 ∧ 1 / 2 ^ 900 ≤ |y| ∧ |y| ≤ 2 ^ 62

/-- **Ziv's test on a small path.** -/
theorem smZiv_of_ok {acc : BitVec 64 → Binary64} {u : BitVec 64} {s l w : Binary64} {y : ℝ}
    (h : SmOK s l w y) :
    emZiv id acc u s l w = acc u ∨
      (Fin64 (emZiv id acc u s l w) ∧ val (emZiv id acc u s l w) = Model.roundAt fmt y) := by
  obtain ⟨fs, fl, fw, hw0, hw4, hl, hs, ⟨δ, hd, hm⟩, -⟩ := h
  exact smZiv_spec fs fl fw hd hw0 hw4 hl hs hm

/-- `y` against `s + l` within `δ`. -/
theorem abs_near {s l y δ : ℝ} (h : |s + l - y| ≤ δ) : |s| - |l| - δ ≤ |y| ∧ |y| ≤ |s| + |l| + δ := by
  have k1 := abs_add_le s l
  have k2 := abs_sub (s + l) (s + l - y)
  have k3 := abs_sub y l
  have k4 := abs_add_le (y - l) (s + l - y)
  rw [show s + l - (s + l - y) = y by ring] at k2
  rw [show y - l + (s + l - y) = s by ring] at k4
  constructor <;> linarith only [k1, k2, k3, k4, h]

end Mathri.Exp10m1
