/-
The kernel of `Mathri.Atanpi.F64.AnyMode.QuickFn` in the directed modes: `σ` is `±2^-54` against the
mode (`qkSg_spec`), and `s` plus the low part is the value `f = C + M·S(z)` moved by `σ·s`, with an error
below that (`qkLow_err`), so its last rounding is faithful (`qkKer_faithful`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.QuickFn
public import Mathri.Atanpi.F64.ArcKer
public import Mathri.Atanpi.F64.AnyMode.Spec
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.Mul
import Mathri.Atanpi.F64.MulReal
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atan.F64.P0.SqApprox
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.ModeAbs
import Mathri.F64.ModeDD
import Mathri.F64.Split
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Sinh
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

/-- **The polynomial in every mode**: within `0.731·2^-56` of `S(z) - RN(1/π)`. -/
theorem qk_gok (m : Mode) : ArcGOK (AsinPoly.peM m) (731 / 1000 / 2 ^ 56) (1 / 2 ^ 58) := by
  intro w z ω hw
  have hzz : z * z ≤ 1 / 2 * (1 / 2) := mul_le_mul hw.z1 hw.z1 hw.z0.le (by norm_num)
  have hzz0 : 0 ≤ z * z := mul_self_nonneg z
  obtain ⟨fg, eg⟩ := AsinPoly.peM_err m hw.fw hw.w0 hw.w1
  have hn := P0.AsinPoly.near hw.w0 hw.w1
  have hPv := sqP_le hw.w0 hw.w1
  have hPZ := sqP_le hzz0 (by linarith only [hzz])
  have hap := sq_approx (z := z) (by rw [abs_of_pos hw.z0]; exact hw.z1)
  rw [abs_of_pos hw.z0, sq] at hap
  obtain ⟨-, -, -, bKl, hK⟩ := ap64_K
  have vL : val (d64 wIPl) = ((-3193047846271019 / 2 ^ 107 : ℚ) : ℝ) :=
    (of_decodes (w := wIPl) (q := -3193047846271019 / 2 ^ 107) (by decide +kernel)).2
  have eL : hb P0.AsinPoly.csL (val w) = val (d64 wIPl) + val w * hb P0.AsinPoly.csT (val w) := by
    rw [vL]; rfl
  rw [eL] at eg
  refine ⟨fg, ?_, ?_⟩
  · have hq1 : |(piQ : ℝ)| ≤ 32 / 100 := by
      have := abs_le_of_sub piQ_near
      obtain ⟨-, i0, i1⟩ := ip_close
      rw [abs_of_pos (by linarith only [i0] : 0 < 1 / Real.pi)] at this; linarith only [this, i1]
    have k1 := pm hq1 hPv
    have k2 := abs_le_of_sub hn
    have k3 : |val w * hb P0.AsinPoly.csT (val w)| ≤ 1 / 4 * (32 / 100 * (19 / 100) + 5777795 / 2 ^ 82) :=
      pm (by rw [abs_of_nonneg hw.w0]; exact hw.w1) (k2.trans (by linarith only [k1]))
    have k4 := abs_add_le (val (d64 wIPl)) (val w * hb P0.AsinPoly.csT (val w))
    have k5 := abs_le_of_sub eg
    linarith only [k3, k4, k5, bKl]
  · refine (arc_poly (EH := 1 / 2 ^ 100) hw.z0 hw.z1 hw.w0 hw.w1 hw.ω0 hw.hw eg hn
      (sq_lip4 hw.w0 hw.w1 hzz0 (by linarith only [hzz])) (hPZ.trans (by norm_num)) hK hap).trans ?_
    norm_num

/-- `1/π ≤ S(z)`. -/
theorem arcS_low {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1 / 2) : 318 / 1000 ≤ arcS z ∧ 0 < arcS z := by
  have a1 := arc_le_arc z0.le (by linarith only [z1])
  have e : arcS z * z = Real.arcsin z / Real.pi := by unfold arcS; field_simp
  rw [← e] at a1
  have : 1 * z ≤ 3142 / 1000 * arcS z * z := by linarith only [a1]
  have := le_of_mul_le_mul_right this z0
  constructor <;> linarith only [this]

/-! ## The move -/

/-- **`σ`** is `-2^-54(1 - 2^-52)` in round-up and `2^-54` in the other directed modes. -/
theorem qkSg_spec {m : Mode} (hm : IvDir m) {w : Binary64} (fw : Fin64 w) (h0 : 0 < val w) (h1 : val w ≤ 1) :
    Fin64 (qkSg m w) ∧ (m = .up → val (qkSg m w) = -(1 / 2 ^ 54 - 1 / 2 ^ 106)) ∧
      (m ≠ .up → val (qkSg m w) = 1 / 2 ^ 54) := by
  obtain ⟨fo, vo⟩ := wOne64_spec
  obtain ⟨fh, vh⟩ := sq_half
  have big : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f6, v6⟩ : Fin64 (d64 wQk60) ∧ val (d64 wQk60) = 1 / 2 ^ 60 := by
    have a := of_decodes (w := wQk60) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  obtain ⟨fc, vc⟩ : Fin64 (d64 wQkC) ∧ val (d64 wQkC) = -(1 / 2 - 1 / 2 ^ 54) := by
    have a := of_decodes (w := wQkC) (q := -(1 / 2 - 1 / 2 ^ 54)) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  have z1 : 1 < val w * (1 / 2 ^ 60) + 1 := by linarith only [h0]
  have z2 : val w * (1 / 2 ^ 60) + 1 ≤ 1 + 1 / 2 ^ 60 := by linarith only [h1]
  obtain ⟨fd, vd⟩ := fmaM_val m fw f6 fo (by
    rw [v6, vo, abs_of_pos (by linarith only [z1])]; linarith only [z2, big])
  rw [v6, vo] at vd
  have gt : OnGrid ((1 : ℝ) + 1 / 2 ^ 52) := by
    have := onGrid_of_int (2 ^ 52 + 1) (-52) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have bt := roundAtM_between m onGrid_one gt z1.le (z2.trans (by norm_num))
  rw [← vd] at bt
  -- `d` is `1` or `1 + 2^-52`
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fd) 0 (by
    rw [zpow_zero, abs_of_pos (by linarith only [bt.1])]; exact bt.1)
  have e52 : (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 := by norm_num
  rw [e52] at hn
  have hd : val (ExecFloat.Binary.fma w (d64 wQk60) (d64 wOne64) m) = if m = .up then 1 + 1 / 2 ^ 52 else 1 := by
    have n1 : (2 : ℤ) ^ 52 ≤ n := by
      have : (2 : ℝ) ^ 52 ≤ n := by linarith only [bt.1, hn]
      exact_mod_cast this
    have n2 : n ≤ 2 ^ 52 + 1 := by
      have : (n : ℝ) ≤ 2 ^ 52 + 1 := by linarith only [bt.2, hn]
      exact_mod_cast this
    split_ifs with h
    · have k : val w * (1 / 2 ^ 60) + 1 ≤ val (ExecFloat.Binary.fma w (d64 wQk60) (d64 wOne64) m) := by
        rw [vd, h]
        exact (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) _).2.1
      have n3 : (2 : ℤ) ^ 52 < n := by
        have : (2 : ℝ) ^ 52 < n := by linarith only [k, z1, hn]
        exact_mod_cast this
      have : n = 2 ^ 52 + 1 := by omega
      rw [hn, this]; push_cast; norm_num
    · have k : val (ExecFloat.Binary.fma w (d64 wQk60) (d64 wOne64) m) ≤ val w * (1 / 2 ^ 60) + 1 := by
        rw [vd]
        rcases hm with c | c | c
        · rw [c]; exact (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) _).2.1
        · exact absurd c h
        · rw [c]
          exact ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) _).1
            (by linarith only [z1])).2.1
      have n3 : n < 2 ^ 52 + 1 := by
        have : (n : ℝ) < 2 ^ 52 + 1 := by linarith only [k, z2, hn]
        exact_mod_cast this
      have : n = 2 ^ 52 := by omega
      rw [hn, this]; push_cast; norm_num
  have gs : OnGrid ((1 : ℝ) / 2 ^ 54) ∧ OnGrid (-((1 : ℝ) / 2 ^ 54 - 1 / 2 ^ 106)) := by
    have a := onGrid_of_int 1 (-54) (by norm_num) (by norm_num)
    have b := onGrid_of_int (-(2 ^ 52 - 1)) (-106) (by norm_num) (by norm_num)
    constructor
    · convert a using 1; norm_num
    · convert b using 1; norm_num
  obtain ⟨fs, vs⟩ := fmaM_val m fd fc fh (by
    rw [hd, vc, vh]
    split_ifs <;> refine le_trans ?_ big <;> rw [abs_le] <;> constructor <;> norm_num)
  rw [hd, vc, vh] at vs
  refine ⟨fs, fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left h, show (1 + 1 / 2 ^ 52) * -(1 / 2 - 1 / 2 ^ 54) + 1 / 2 =
      (-(1 / 2 ^ 54 - 1 / 2 ^ 106) : ℝ) by norm_num, roundAtM_of_onGrid m gs.2] at vs
    exact vs
  · rw [ite_eq_right h, show 1 * -(1 / 2 - 1 / 2 ^ 54) + 1 / 2 = (1 / 2 ^ 54 : ℝ) by norm_num,
      roundAtM_of_onGrid m gs.1] at vs
    exact vs

/-! ## The sum -/

/-- **The error on real numbers**, `X` the value, `N` the size of `M` and `X`: the sum of `s` and the low
part `r3` against `X + σ·s`. -/
theorem qk_sum {mm ml M C K K' g S σ p pl s q r1 e r2 r3 X d : ℝ}
    (hX : X = C + M * S) (X1 : 1 / 2 ^ 60 ≤ X) (hM : |M| ≤ 3142 / 1000 * X) (hC : |C| ≤ 2 * X)
    (hmm : |mm + ml - M| ≤ |M| / 2 ^ 90) (hml : |ml| ≤ |M| * (1001 / 1000 / 2 ^ 52))
    (hK : |K| ≤ 3184 / 10000) (hK' : |K'| ≤ 1 / 3) (hg : |g| ≤ 1 / 64) (hS : |K + g - S| ≤ d)
    (hd : d ≤ 1 / 2 ^ 54) (hSK : |K' - S| ≤ 83 / 10000) (hσ : |σ| ≤ 1 / 2 ^ 54)
    (ep : |p - mm * K| ≤ |mm * K| / 2 ^ 52 + 1 / 2 ^ 1000)
    (epl : |pl - (mm * K - p)| ≤ |mm * K - p| / 2 ^ 52 + 1 / 2 ^ 1000)
    (es : |s - (C + p)| ≤ |C + p| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eq : |q - (σ * s + pl)| ≤ |σ * s + pl| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er1 : |r1 - (ml * K' + q)| ≤ |ml * K' + q| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ee : |e - (C - s + p)| ≤ |C - s + p| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er2 : |r2 - (r1 + e)| ≤ |r1 + e| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er3 : |r3 - (mm * g + r2)| ≤ |mm * g + r2| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |s + r3 - (X + σ * s)| ≤ |M| * (10001 / 10000 * d + 383 / 1000 / 2 ^ 56) + X / 2 ^ 90 ∧
      |s - X| ≤ |M| * (1 / 60) + X / 2 ^ 45 ∧ |r2| ≤ X ∧ |r3| ≤ X := by
  have M0 := abs_nonneg M
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) X1
  have η0 : (1 : ℝ) / 2 ^ 1000 ≤ X / 2 ^ 900 := by
    have h := div_le_div_of_nonneg_right X1 (show (0 : ℝ) ≤ 2 ^ 900 by positivity)
    exact le_trans (by norm_num) h
  have d0 : 0 ≤ d := (abs_nonneg _).trans hS
  generalize (1 : ℝ) / 2 ^ 1000 = t at *
  have hη : t ≤ X / 2 ^ 200 := η0.trans (by
    refine div_le_div_of_nonneg_left X0.le (by norm_num) ?_
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  clear η0
  have bS : |S| ≤ 34 / 100 := by
    have h := abs_sub_abs_le_abs_sub S (K + g)
    rw [abs_sub_comm] at h
    have := abs_add_le K g
    linarith only [h, this, hS, hd, hK, hg]
  have bm : |mm| ≤ |M| * (100001 / 100000) := by
    have h1 := abs_add_le (mm + ml - M) (M - ml)
    rw [show mm + ml - M + (M - ml) = mm by ring] at h1
    have h2 := abs_sub M ml
    linarith only [h1, h2, hmm, hml, M0]
  have a1 := pm bm hK
  have a2 : |mm * K - p| ≤ X * (11 / 10 / 2 ^ 52) := by
    rw [abs_sub_comm]; linarith only [ep, a1, hη, hM, X0]
  have a3 : |pl| ≤ X * (12 / 10 / 2 ^ 52) := by
    have := abs_le_of_sub epl; linarith only [this, a2, hη, X0]
  have b1 : |p| ≤ X * (11 / 10) := by
    have := abs_le_of_sub ep; linarith only [this, a1, hη, hM, X0]
  have b2 := abs_add_le C p
  have b3 : |s| ≤ X * 4 := by
    have := abs_le_of_sub es; linarith only [this, b1, b2, hC, hη, X0]
  have b4 : |C - s + p| ≤ X * (4 / 2 ^ 52) := by
    rw [show C - s + p = -(s - (C + p)) by ring, abs_neg]; linarith only [es, b1, b2, hC, hη, X0]
  have b5 : |e| ≤ X * (5 / 2 ^ 52) := by
    have := abs_le_of_sub ee; linarith only [this, b4, hη, X0]
  have c1 := pm hσ b3
  have c2 := abs_add_le (σ * s) pl
  have c3 : |q| ≤ X * (4 / 2 ^ 52) := by
    have := abs_le_of_sub eq; linarith only [this, c1, c2, a3, hη, X0]
  have c4 := pm hml hK'
  have c5 := abs_add_le (ml * K') q
  have c6 : |r1| ≤ X * (6 / 2 ^ 52) := by
    have := abs_le_of_sub er1; linarith only [this, c4, c5, c3, hM, hη, X0]
  have c7 := abs_add_le r1 e
  have c8 : |r2| ≤ X * (12 / 2 ^ 52) := by
    have := abs_le_of_sub er2; linarith only [this, c7, c6, b5, hη, X0]
  have c9 := pm bm hg
  have c10 := abs_add_le (mm * g) r2
  have c11 : |r3| ≤ X := by
    have := abs_le_of_sub er3; linarith only [this, c9, c10, c8, hM, hη, X0]
  -- the sum
  have f1 := pm bm hS
  have f2 := pm hmm bS
  have f3 := pm hml hSK
  have id1 : s + r3 - (X + σ * s) = ((r3 - (mm * g + r2)) + (r2 - (r1 + e)) + (e - (C - s + p)) +
      (r1 - (ml * K' + q))) + ((q - (σ * s + pl)) + (pl - (mm * K - p))) +
      (mm * (K + g - S) + (mm + ml - M) * S + ml * (K' - S)) := by rw [hX]; ring
  have g1 := abs_add4 (r3 - (mm * g + r2)) (r2 - (r1 + e)) (e - (C - s + p)) (r1 - (ml * K' + q))
  have g2 := abs_add_le (q - (σ * s + pl)) (pl - (mm * K - p))
  have g3 := abs_add_three (mm * (K + g - S)) ((mm + ml - M) * S) (ml * (K' - S))
  have g4 := abs_add_three ((r3 - (mm * g + r2)) + (r2 - (r1 + e)) + (e - (C - s + p)) +
    (r1 - (ml * K' + q))) ((q - (σ * s + pl)) + (pl - (mm * K - p)))
    (mm * (K + g - S) + (mm + ml - M) * S + ml * (K' - S))
  rw [← id1] at g4
  have k1 : |M| * (100001 / 100000) * d ≤ |M| * (10001 / 10000 * d) := by
    have := mul_nonneg M0 d0; linarith only [this]
  refine ⟨?_, ?_, by linarith only [c8, X0], c11⟩
  · linarith only [g1, g2, g3, g4, f1, f2, f3, k1, er3, er2, ee, er1, eq, epl, c10, c9, c8, c7, c6, b5, b4,
      c5, c4, c3, c2, c1, a3, a2, hη, X0, M0, hM]
  · have h1 : s - X = (s - (C + p)) + (p - mm * K) + (mm * (K + g - S) - mm * g) + (mm + ml - M) * S - ml * S := by
      rw [hX]; ring
    have h2 := abs_sub ((s - (C + p)) + (p - mm * K) + (mm * (K + g - S) - mm * g) + (mm + ml - M) * S) (ml * S)
    have h3 := abs_add4 (s - (C + p)) (p - mm * K) (mm * (K + g - S) - mm * g) ((mm + ml - M) * S)
    have h4 := abs_sub (mm * (K + g - S)) (mm * g)
    have h5 := pm hml bS
    have h6 : |M| * (10001 / 10000 * d) ≤ |M| * (10001 / 10000 * (1 / 2 ^ 54)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd]) M0
    rw [h1]
    linarith only [h2, h3, h4, h5, h6, k1, f1, f2, es, ep, a1, b1, b2, hC, c9, hη, X0, M0, hM]

/-- **The kernel is faithful** for `X = C + M·S(z)`, `0 < X ≤ 1`, where `C = 0` and `w` is exact, or `C ≥ 1/2`
and `|M| ≤ 3/2·X`. -/
theorem qkKer_faithful {m : Mode} (hm : IvDir m) {w mm ml C : Binary64} {z ω M : ℝ} (hw : ArcNear w z ω)
    (wp : 0 < val w) (fm : Fin64 mm) (fml : Fin64 ml) (fC : Fin64 C) (hM1 : |M| ≤ 1)
    (hmm : |val mm + val ml - M| ≤ |M| / 2 ^ 90) (hml : |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 52))
    (X1 : 1 / 2 ^ 60 ≤ val C + M * arcS z)
    (h : (val C = 0 ∧ ω = 0 ∧ |M| ≤ 3142 / 1000 * (val C + M * arcS z)) ∨
      (1 / 2 ≤ val C ∧ val C ≤ 1 ∧ val C ≤ 2 * (val C + M * arcS z) ∧
        |M| ≤ 3 / 2 * (val C + M * arcS z))) :
    Fin64 (qkKer m w mm ml C) ∧
      |val (qkKer m w mm ml C) - (val C + M * arcS z)| ≤ F64.ulp (val C + M * arcS z) := by
  obtain ⟨fσ, σu, σd⟩ := qkSg_spec hm hw.fw wp (hw.w1.trans (by norm_num))
  obtain ⟨fg, bg, eg⟩ := qk_gok m w z ω hw
  unfold qkKer
  generalize qkSg m w = sg at *
  generalize AsinPoly.peM m w = g at *
  obtain ⟨fK, vK⟩ := ipH_word
  have bK : |val (d64 wIPh)| ≤ 3184 / 10000 := by rw [vK, abs_of_pos (by norm_num)]; norm_num
  have lK : 3183 / 10000 ≤ val (d64 wIPh) := by rw [vK]; norm_num
  obtain ⟨fK', vK'⟩ : Fin64 (d64 wQkK) ∧ val (d64 wQkK) = 2669 / 2 ^ 13 := by
    have a := of_decodes (w := wQkK) (q := 2669 / 2 ^ 13) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  have X0 : 0 < val C + M * arcS z := lt_of_lt_of_le (by positivity) X1
  have hω1 := hw.ω1
  have hω0 := hw.ω0
  have M0 := abs_nonneg M
  have hC0 : 0 ≤ val C ∧ val C ≤ 1 ∧ |val C| ≤ 2 * (val C + M * arcS z) ∧
      |M| ≤ 3142 / 1000 * (val C + M * arcS z) := by
    rcases h with ⟨a, -, b⟩ | ⟨a, b, c, d⟩
    · exact ⟨a.ge, by rw [a]; norm_num, by rw [a] at X0 ⊢; rw [abs_zero]; linarith only [X0], b⟩
    · exact ⟨by linarith only [a], b, by rw [abs_of_nonneg (by linarith only [a])]; exact c,
        by linarith only [d, X0]⟩
  obtain ⟨C0, C1, hCX, hMX⟩ := hC0
  have bC : |val C| ≤ 1 := by rw [abs_of_nonneg C0]; exact C1
  have sgb : |val sg| ≤ 1 / 2 ^ 54 := by
    by_cases c : m = .up
    · rw [σu c, abs_le]; constructor <;> norm_num
    · rw [σd c, abs_of_pos (by positivity)]
  have bml : |val ml| ≤ 1 := by linarith only [hml, hM1]
  have bmM : |val mm| ≤ |M| * (100001 / 100000) := by
    have h1 := abs_add_le (val mm + val ml - M) (M - val ml)
    rw [show val mm + val ml - M + (M - val ml) = val mm by ring] at h1
    have h2 := abs_sub M (val ml)
    linarith only [h1, h2, hmm, hml, M0]
  have bm : |val mm| ≤ 2 := by linarith only [bmM, hM1]
  -- `p`, `pl`, `s`
  obtain ⟨fp, ep, bp⟩ := rm_mul m fm fK bm (bK.trans (by norm_num : (3184 : ℝ) / 10000 ≤ 1)) (by norm_num)
  have bnp : |val (-(ExecFloat.Binary.mul mm (d64 wIPh) m))| ≤ 5 := by
    rw [val_neg fp, abs_neg]; exact bp.trans (by norm_num)
  obtain ⟨fpl, epl, bpl⟩ := rm_fma m fm fK (neg_fin fp) bm
    (bK.trans (by norm_num : (3184 : ℝ) / 10000 ≤ 1)) bnp (by norm_num)
  rw [val_neg fp, ← sub_eq_add_neg] at epl
  have pC : val C = 0 ∨ (1 / 2 ≤ val C ∧ |val (ExecFloat.Binary.mul mm (d64 wIPh) m)| ≤ |val C|) := by
    refine h.imp (·.1) fun h => ⟨h.1, ?_⟩
    have k1 := abs_le_of_sub (am_weaken ep)
    have k2 := pm bmM bK
    rw [abs_of_nonneg C0]
    linarith only [k1, k2, hM1, h.1]
  unfold qkLow
  dsimp only
  generalize ExecFloat.Binary.fma mm (d64 wIPh) (-(ExecFloat.Binary.mul mm (d64 wIPh) m)) m = pl at *
  generalize ExecFloat.Binary.mul mm (d64 wIPh) m = p at *
  have big : (700 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (show (10 : ℤ) ≤ 1023 by norm_num))
    norm_num
  have bp5 : |val p| ≤ 5 := bp.trans (by norm_num)
  obtain ⟨fs, vs⟩ := addM_spec m fC fp (by
    have := abs_add_le (val C) (val p); linarith only [this, bC, bp5, big])
  have es := roundAtM_err m (val C + val p)
  rw [← vs] at es
  have bs := (rm_add m fC fp bC bp5 (by norm_num)).2.2
  have gd : OnGrid (val C - val (ExecFloat.Binary.add C p m)) := by
    rcases pC with c | ⟨c1, c2⟩
    · rw [c, zero_sub]; exact onGrid_neg (onGrid_val fs)
    · rw [vs]
      refine f2s_first_onGrid m (onGrid_val fC) (onGrid_val fp) c2 ?_
      rw [abs_of_nonneg C0]
      refine le_trans ?_ c1
      exact (zpow_le_zpow_right₀ (by norm_num) (show (-1000 : ℤ) ≤ -1 by norm_num)).trans (by norm_num)
  generalize ExecFloat.Binary.add C p m = s at *
  have bs' : |val s| ≤ 13 := bs.trans (by norm_num)
  have bd : |val C - val s| ≤ 14 := (abs_sub _ _).trans (by linarith only [bC, bs'])
  obtain ⟨fd, vd⟩ := subM_exact m fC fs (bd.trans (by linarith only [big])) gd
  obtain ⟨fq, eq, bq⟩ := rm_fma m fσ fs fpl (sgb.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1)) bs' bpl
    (by norm_num)
  have bK'1 : |val (d64 wQkK)| ≤ 1 := by rw [vK', abs_of_pos (by norm_num)]; norm_num
  obtain ⟨f1, e1, b1⟩ := rm_fma m fml fK' fq bml bK'1 bq (by norm_num)
  obtain ⟨fe, ee, be⟩ := rm_add m (A := 14) fd fp (by rw [vd]; exact bd) bp5 (by norm_num)
  rw [vd] at ee
  obtain ⟨f2, e2, b2⟩ := rm_add m f1 fe b1 be (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rm_fma m fm fg f2 bm (bg.trans (by norm_num : (1 : ℝ) / 64 ≤ 1)) b2 (by norm_num)
  obtain ⟨r0, r1⟩ := arcS_low hw.z0 hw.z1
  have hd : 731 / 1000 / 2 ^ 56 + ω * (1 / 2 ^ 58) ≤ 1 / 2 ^ 54 := by linarith only [hω1]
  have hSK : |val (d64 wQkK) - arcS z| ≤ 83 / 10000 := by
    have k1 := (abs_le.1 eg).1
    have k2 := (abs_le.1 bg).2
    have k3 := (abs_le.1 bK).2
    rw [vK', abs_le]
    constructor <;> linarith only [k1, k2, k3, hd, r0]
  obtain ⟨E, sX, -, r3X⟩ := qk_sum (X := val C + M * arcS z) rfl X1 hMX hCX hmm hml bK
    (by rw [vK', abs_of_pos (by norm_num)]; norm_num) bg eg hd hSK sgb (am_weaken ep) (am_weaken epl)
    (am_weaken es) (am_weaken eq) (am_weaken e1) (am_weaken ee) (am_weaken e2) (am_weaken e3)
  generalize ExecFloat.Binary.fma mm g _ m = r3 at *
  obtain ⟨fy, vy⟩ := addM_spec m fs f3 (by
    have := abs_add_le (val s) (val r3)
    have k := b3.trans (show _ ≤ (680 : ℝ) by norm_num)
    linarith only [this, bs', k, big])
  refine ⟨fy, ?_⟩
  rw [vy]
  clear ep epl es eq e1 ee e2 e3 bq b1 b2 be b3 vs vd bd gd
  have hE : |M| * (10001 / 10000 * (731 / 1000 / 2 ^ 56 + ω * (1 / 2 ^ 58)) + 383 / 1000 / 2 ^ 56) ≤
      (val C + M * arcS z) * (88 / 100 / 2 ^ 54) := by
    rcases h with ⟨-, c, d⟩ | ⟨-, -, -, d⟩
    · rw [c]; linarith only [d, X0]
    · have k := mul_le_mul_of_nonneg_left hω1 M0
      linarith only [k, d, X0]
  have ul := ulp_ge (val C + M * arcS z)
  rw [abs_of_pos X0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at ul
  generalize val C + M * arcS z = X at *
  obtain ⟨s1, s2⟩ := abs_le.1 sX
  obtain ⟨E1, E2⟩ := abs_le.1 E
  refine dir_faithful hm X0 (fun c => ?_) (fun c => ?_)
  · rw [σu c] at E1 E2
    constructor <;> linarith only [E1, E2, s1, s2, hE, hMX, X0, ul]
  · rw [σd c] at E1 E2
    constructor <;> linarith only [E1, E2, s1, s2, hE, hMX, X0, ul]

end Mathri.Atanpi.F64.AnyMode
