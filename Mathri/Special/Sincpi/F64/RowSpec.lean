/-
`sincpi` in binary64 with FMA keeps its promise (`rowSincFn_spec`): `Mathri.Special.Sincpi.F64.RowFn` is within an ulp
of `sin(πx)/(πx)`, with no axiom.
-/
module

public import Mathri.Special.Sincpi.F64.RowFn
import Mathri.Pi.F64.RowShell
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.ModeDD
import Mathri.Real.PiBounds
import Mathri.Pi.F64.AnyMode.Red

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F64

open Mathri.IR Mathri.F64 Mathri.Pi Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The reciprocal -/

/-- The reciprocal on reals: `D + D'` near `P`, `R` near `1/D`, `G` near `1 - R·(D + D')`. -/
private theorem rec_real {P D D' R e G R' β : ℝ} (hD : 1 / 2 ^ 27 ≤ |D|) (hD2 : |D| ≤ 2 ^ 45) (hβ : β ≤ 1 / 2 ^ 1000)
    (h1 : |D + D' - P| ≤ 1 / 2 ^ 96 * |D|) (h2 : |D'| ≤ 1 / 2 ^ 51 * |D|)
    (hR : |R * D - 1| ≤ 1 / 2 ^ 52) (he : |e - (-R * D + 1)| ≤ 1 / 2 ^ 53 * |-R * D + 1| + β)
    (hG : |G - (-R * D' + e)| ≤ 1 / 2 ^ 53 * |-R * D' + e| + β) (hR' : |R' - R * G| ≤ 1 / 2 ^ 53 * |R * G| + β) :
    |R * P - 1| ≤ 1 / 2 ^ 49 ∧ |R' * P| ≤ 1 / 2 ^ 49 ∧ |(R + R') * P - 1| ≤ 1 / 2 ^ 90 := by
  have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have D0 := abs_nonneg D
  -- `R` against `1/D`
  have rd : |R * D| ≤ 1 + 1 / 2 ^ 52 := by
    have := abs_le_of_sub hR; rwa [abs_one] at this
  have r28 : |R| ≤ 2 ^ 28 := by
    by_contra hc
    have hc := not_le.1 hc
    have := mul_le_mul hc.le hD (by positivity) (abs_nonneg R)
    rw [← abs_mul] at this
    norm_num at this rd; linarith only [this, rd]
  have sc : ∀ {z c : ℝ}, |z| ≤ c * |D| → 0 ≤ c → |R * z| ≤ c * (1 + 1 / 2 ^ 52) := by
    intro z c hz hc
    rw [abs_mul]
    have h3 := mul_le_mul_of_nonneg_left hz (abs_nonneg R)
    have h4 : |R| * (c * |D|) = c * |R * D| := by rw [abs_mul]; ring
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left rd hc)
  have w1 := sc h2 (by positivity)
  have w2 := sc h1 (by positivity)
  have e1 : |e| ≤ 1 / 2 ^ 51 := by
    have a := abs_le_of_sub he
    have b : |-R * D + 1| ≤ 1 / 2 ^ 52 := by rw [show -R * D + 1 = -(R * D - 1) by ring, abs_neg]; exact hR
    linarith only [a, b, hβ, small]
  have e2 : |e - (-R * D + 1)| ≤ 1 / 2 ^ 104 := by
    have b : |-R * D + 1| ≤ 1 / 2 ^ 52 := by rw [show -R * D + 1 = -(R * D - 1) by ring, abs_neg]; exact hR
    linarith only [he, b, hβ, small]
  have w1' : |-R * D'| ≤ 1 / 2 ^ 50 := by rw [neg_mul, abs_neg]; linarith only [w1]
  have g1 : |-R * D' + e| ≤ 1 / 2 ^ 49 := (abs_add_le _ _).trans (by linarith only [w1', e1])
  have g2 : |G - (1 - R * (D + D'))| ≤ 1 / 2 ^ 101 := by
    rw [show G - (1 - R * (D + D')) = (G - (-R * D' + e)) + (e - (-R * D + 1)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hG, g1, e2, hβ, small]
  have g3 : |G| ≤ 1 / 2 ^ 48 := by
    have := abs_le_of_sub hG; linarith only [this, g1, hβ, small]
  -- the products by `P`
  have pd : |P| ≤ 2 * |D| := by
    have a := abs_sub_abs_le_abs_sub P (D + D')
    rw [abs_sub_comm] at a
    have b := abs_add_le D D'
    linarith only [a, b, h1, h2, D0]
  have rp : |R * P| ≤ 2 * (1 + 1 / 2 ^ 52) := sc pd (by norm_num)
  have a1 : |R * P - 1| ≤ 1 / 2 ^ 50 + 1 / 2 ^ 60 := by
    rw [show R * P - 1 = (R * D - 1) + R * D' - R * (D + D' - P) by ring]
    have k1 := abs_sub (R * D - 1 + R * D') (R * (D + D' - P))
    have k2 := abs_add_le (R * D - 1) (R * D')
    linarith only [k1, k2, hR, w1, w2]
  have rg : |R * G| ≤ 2 ^ 28 * (1 / 2 ^ 48) := pm r28 g3
  have b0 : |(R' - R * G) * P| ≤ 1 / 2 ^ 99 := by
    have k := mul_le_mul_of_nonneg_right hR' (abs_nonneg P)
    rw [← abs_mul, add_mul, mul_assoc, ← abs_mul] at k
    have k1 : |R * G * P| ≤ 2 * (1 + 1 / 2 ^ 52) * (1 / 2 ^ 48) := by
      rw [show R * G * P = R * P * G by ring]; exact pm rp g3
    have k2 : β * |P| ≤ 1 / 2 ^ 1000 * 2 ^ 46 := mul_le_mul hβ (by linarith only [pd, hD2]) (abs_nonneg _) (by positivity)
    have k3 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 46 ≤ 1 / 2 ^ 200 := by norm_num
    linarith only [k, k1, k2, k3]
  have b1 : |(R + R') * P - 1| ≤ 1 / 2 ^ 90 := by
    rw [show (R + R') * P - 1 = (R' - R * G) * P + R * P * (G - (1 - R * (D + D'))) - R * (D + D' - P) +
      (R * P - 1) * (1 - R * (D + D')) + 0 by ring]
    have q1 := pm rp g2
    have q2 : |1 - R * (D + D')| ≤ 1 / 2 ^ 49 := by
      rw [show 1 - R * (D + D') = -(R * D - 1) - R * D' by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]; linarith only [hR, w1]
    have q3 := pm a1 q2
    have k1 := abs_add_le ((R' - R * G) * P + R * P * (G - (1 - R * (D + D'))) - R * (D + D' - P)) ((R * P - 1) * (1 - R * (D + D')))
    have k2 := abs_sub ((R' - R * G) * P + R * P * (G - (1 - R * (D + D')))) (R * (D + D' - P))
    have k3 := abs_add_le ((R' - R * G) * P) (R * P * (G - (1 - R * (D + D'))))
    rw [add_zero]
    linarith only [k1, k2, k3, b0, q1, q3, w2]
  refine ⟨a1.trans (by norm_num), ?_, b1⟩
  rw [show R' * P = ((R + R') * P - 1) - (R * P - 1) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [b1, a1]

private theorem one_dec : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at this; exact this

private theorem w200 {z y : ℝ} (h : |y - z| ≤ u * |z| + η) : |y - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := by
  have h2 : η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  rw [u_eq] at h
  rw [show (1 : ℝ) / 2 ^ 53 = 1 / 9007199254740992 by norm_num]
  linarith only [h, h2]

/-- One rounded FMA whose sum is known to be small. -/
private theorem fma_small {a b c : Binary64} {M : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ M) (hM : M ≤ 2 ^ 64) : Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 53 * |val a * val b + val c| + 1 / 2 ^ 1000 := by
  have hf : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin ha hb hc (h.trans (hM.trans two64_le))
  exact ⟨hf, w200 (by rw [fma_val hf]; exact roundAt_err _)⟩

/-- `d + d'` near `πx`. -/
private theorem recD_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 43)
    {d d' : Binary64} (ed0 : d = x * d64 wPI)
    (ed1 : d' = ExecFloat.Binary.fma x (d64 wPI2) (ExecFloat.Binary.fma x (d64 wPI) (-d))) :
    Fin64 d ∧ Fin64 d' ∧ 3 * |val x| ≤ |val d| ∧ |val d| ≤ 4 * |val x| ∧ |val d'| ≤ 1 / 2 ^ 50 * |val x| ∧
      |val d + val d' - Real.pi * val x| ≤ 1 / 2 ^ 97 * |val x| := by
  subst ed1 ed0
  have hP := of_decodes (w := wPI) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
  have hL := of_decodes (w := wPI2) (q := 4967757600021511 / 2 ^ 105) (by decide +kernel)
  push_cast at hP hL
  change Fin64 (d64 wPI) ∧ val (d64 wPI) = _ at hP
  change Fin64 (d64 wPI2) ∧ val (d64 wPI2) = _ at hL
  have sp := pi_split
  have X0 := abs_nonneg (val x)
  have bx : |val x| ≤ 2 ^ 43 := hhi.le
  have bP : |val (d64 wPI)| ≤ 4 := by rw [hP.2, abs_of_pos (by positivity)]; norm_num
  have bL : |val (d64 wPI2)| ≤ 1 := by rw [hL.2, abs_of_pos (by positivity)]; norm_num
  -- `d`
  obtain ⟨fd, ed, bd⟩ := rn_mul hx hP.1 bx bP (by norm_num)
  have ed := w200 ed
  rw [hP.2] at ed
  set d := x * d64 wPI
  have a1 : |val x * (884279719003555 / 2 ^ 48)| ≤ 315 / 100 * |val x| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (by rw [abs_of_pos (by positivity)]; norm_num) X0
  have a2 : 314 / 100 * |val x| ≤ |val x * (884279719003555 / 2 ^ 48)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (by rw [abs_of_pos (by positivity)]; norm_num) X0
  have a3 : |val x * (4967757600021511 / 2 ^ 105)| ≤ 1 / 2 ^ 52 * |val x| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (by rw [abs_of_pos (by positivity)]; norm_num) X0
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * |val x| := by
    have h1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 27) := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
  have d1 : 3 * |val x| ≤ |val d| := by
    have := abs_sub_abs_le_abs_sub (val x * (884279719003555 / 2 ^ 48)) (val d)
    rw [abs_sub_comm] at this
    linarith only [this, ed, a1, a2, tiny, X0]
  have d2 : |val d| ≤ 4 * |val x| := by
    have := abs_le_of_sub ed
    linarith only [this, a1, tiny, X0]
  -- `d'`
  have fnd : Fin64 (-d) := neg_fin fd
  have bnd : |val (-d)| ≤ 2 ^ 46 := by rw [val_neg fd, abs_neg]; linarith only [d2, bx]
  obtain ⟨fe, ee, be⟩ := rn_fma hx hP.1 fnd bx bP bnd (by norm_num)
  have ee := w200 ee
  rw [hP.2, val_neg fd] at ee
  have e0 : |val x * (884279719003555 / 2 ^ 48) + -val d| ≤ 4 / 5 / 2 ^ 51 * |val x| := by
    rw [← sub_eq_add_neg, abs_sub_comm]; linarith only [ed, a1, tiny, X0]
  have be' : |val (ExecFloat.Binary.fma x (d64 wPI) (-d))| ≤ 1 / 2 ^ 51 * |val x| := by
    have := abs_le_of_sub ee; linarith only [this, e0, tiny, X0]
  have be2 : |val (ExecFloat.Binary.fma x (d64 wPI) (-d))| ≤ 2 ^ 43 := by linarith only [be', bx, X0]
  obtain ⟨fd', ed', -⟩ := rn_fma hx hL.1 fe bx bL be2 (by norm_num)
  have ed' := w200 ed'
  rw [hL.2] at ed'
  generalize hf : val (ExecFloat.Binary.fma x (d64 wPI) (-d)) = f at *
  set d' := ExecFloat.Binary.fma x (d64 wPI2) (ExecFloat.Binary.fma x (d64 wPI) (-d))
  have c1 : |val x * (4967757600021511 / 2 ^ 105) + f| ≤ 3 / 2 ^ 52 * |val x| := by
    refine (abs_add_le _ _).trans ?_; linarith only [a3, be', X0]
  have h2 : |val d'| ≤ 1 / 2 ^ 50 * |val x| := by
    have := abs_le_of_sub ed'; linarith only [this, c1, tiny, X0]
  have h1 : |val d + val d' - Real.pi * val x| ≤ 1 / 2 ^ 97 * |val x| := by
    have h3 : |val x * (Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105))| ≤ 1 / 2 ^ 100 * |val x| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right sp X0
    rw [show val d + val d' - Real.pi * val x = (val d' - (val x * (4967757600021511 / 2 ^ 105) + f)) +
      (f - (val x * (884279719003555 / 2 ^ 48) + -val d)) -
        val x * (Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105)) by ring]
    have k1 := abs_sub ((val d' - (val x * (4967757600021511 / 2 ^ 105) + f)) +
      (f - (val x * (884279719003555 / 2 ^ 48) + -val d)))
      (val x * (Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105)))
    have k2 := abs_add_le (val d' - (val x * (4967757600021511 / 2 ^ 105) + f))
      (f - (val x * (884279719003555 / 2 ^ 48) + -val d))
    linarith only [k1, k2, h3, ed', c1, ee, e0, tiny, X0]
  exact ⟨fd, fd', d1, d2, h2, h1⟩

/-- **The reciprocal of `πx`.** -/
theorem recPi_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 43) :
    Fin64 (recPi x).1 ∧ Fin64 (recPi x).2 ∧ |val (recPi x).1| ≤ 2 ^ 28 ∧ |val (recPi x).2| ≤ 2 ^ 28 ∧
      |val (recPi x).1 * (Real.pi * val x) - 1| ≤ 1 / 2 ^ 49 ∧ |val (recPi x).2 * (Real.pi * val x)| ≤ 1 / 2 ^ 49 ∧
      |(val (recPi x).1 + val (recPi x).2) * (Real.pi * val x) - 1| ≤ 1 / 2 ^ 90 := by
  have X0 := abs_nonneg (val x)
  have bx : |val x| ≤ 2 ^ 43 := hhi.le
  obtain ⟨f1, v1⟩ := one_dec
  unfold recPi
  dsimp only
  obtain ⟨fd, fd', d1, d2, h2, h1⟩ := recD_spec hx hlo hhi rfl rfl
  set d := x * d64 wPI
  set d' := ExecFloat.Binary.fma x (d64 wPI2) (ExecFloat.Binary.fma x (d64 wPI) (-d))
  -- `R`
  have dlo : 1 / 2 ^ 27 ≤ |val d| := by linarith only [d1, hlo, X0]
  have dhi : |val d| ≤ 2 ^ 45 := by linarith only [d2, bx]
  have d0 : val d ≠ 0 := fun h => by rw [h, abs_zero] at dlo; norm_num at dlo
  have q0 : |val (d64 0x3ff0000000000000) / val d| ≤ 2 ^ 27 := by
    rw [v1, abs_div, abs_one, div_le_iff₀ (lt_of_lt_of_le (by positivity) dlo)]
    have := mul_le_mul_of_nonneg_left dlo (by positivity : (0 : ℝ) ≤ 2 ^ 27)
    norm_num at this ⊢; exact this
  have fR : Fin64 (d64 0x3ff0000000000000 / d) := div_fin f1 fd d0 (q0.trans (by
    rw [show (2 : ℝ) ^ 27 = 2 ^ (27 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have eR := w200 (by rw [div_val fd fR]; exact roundAt_err _ :
    |val (d64 0x3ff0000000000000 / d) - val (d64 0x3ff0000000000000) / val d| ≤ _)
  rw [v1] at eR q0
  set R := d64 0x3ff0000000000000 / d
  have hR : |val R * val d - 1| ≤ 1 / 2 ^ 52 := by
    rw [show val R * val d - 1 = (val R - 1 / val d) * val d by field_simp, abs_mul]
    have k := mul_le_mul_of_nonneg_right eR (abs_nonneg (val d))
    have k1 : |1 / val d| * |val d| = 1 := by rw [← abs_mul, one_div_mul_cancel d0, abs_one]
    rw [add_mul, mul_assoc, k1] at k
    have k2 : (1 : ℝ) / 2 ^ 1000 * |val d| ≤ 1 / 2 ^ 1000 * 2 ^ 45 := mul_le_mul_of_nonneg_left dhi (by positivity)
    have k3 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 45 ≤ 1 / 2 ^ 200 := by norm_num
    linarith only [k, k2, k3]
  have bR : |val R| ≤ 2 ^ 28 := by
    have := abs_le_of_sub eR
    have k3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [this, q0, k3]
  have fnR : Fin64 (-R) := neg_fin fR
  have hR1 : |-val R * val d + 1| ≤ 1 / 2 ^ 52 := by
    rw [show -val R * val d + 1 = -(val R * val d - 1) by ring, abs_neg]; exact hR
  obtain ⟨fg, eg⟩ := fma_small (M := 1) fnR fd f1 (by
    rw [val_neg fR, v1]; exact hR1.trans (by norm_num)) (by norm_num)
  rw [val_neg fR, v1] at eg
  set g := ExecFloat.Binary.fma (-R) d (d64 0x3ff0000000000000)
  have g0 : |val g| ≤ 1 := by
    have := abs_le_of_sub eg
    have k3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 := by norm_num
    linarith only [this, hR1, k3]
  have rd' : |-val R * val d'| ≤ 1 / 2 := by
    rw [neg_mul, abs_neg, abs_mul]
    have r1 : |val R| * |val d| ≤ 1 + 1 / 2 ^ 52 := by
      rw [← abs_mul]; have := abs_le_of_sub hR; rwa [abs_one] at this
    have r2 : |val d'| ≤ 1 / 2 ^ 49 * |val d| := by linarith only [h2, d1, X0]
    have r3 := mul_le_mul_of_nonneg_left r2 (abs_nonneg (val R))
    have r4 : |val R| * (1 / 2 ^ 49 * |val d|) = 1 / 2 ^ 49 * (|val R| * |val d|) := by ring
    rw [r4] at r3
    linarith only [r1, r3]
  obtain ⟨fG, eG⟩ := fma_small (M := 2) fnR fd' fg (by
    rw [val_neg fR]; have := abs_add_le (-val R * val d') (val g); linarith only [this, rd', g0]) (by norm_num)
  rw [val_neg fR] at eG
  set G := ExecFloat.Binary.fma (-R) d' g
  have bG2 : |val G| ≤ 4 := by
    have a := abs_le_of_sub eG
    have b := abs_add_le (-val R * val d') (val g)
    have k3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 := by norm_num
    linarith only [a, b, rd', g0, k3]
  obtain ⟨fR', eR', bR'⟩ := rn_mul fR fG bR bG2 (by norm_num)
  have eR' := w200 eR'
  obtain ⟨p1, p2, p3⟩ := rec_real (P := Real.pi * val x) dlo dhi le_rfl
    (h1.trans (by linarith only [d1, X0])) (h2.trans (by linarith only [d1, X0])) hR eg eG eR'
  refine ⟨fR, fR', bR, ?_, p1, p2, p3⟩
  -- `R'` is small: `|R'·πx| ≤ 2^-49` and `|πx| ≥ 2^-27`
  by_contra hc
  have hc := not_le.1 hc
  have px : 1 / 2 ^ 27 ≤ |Real.pi * val x| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le X0
    linarith only [this, hlo, X0]
  have := mul_le_mul hc.le px (by positivity) (abs_nonneg _)
  rw [← abs_mul] at this
  norm_num at this p2; linarith only [this, p2]

/-! ## The product -/

private theorem mul_real {S P H L R R' N M β : ℝ} (hS : 1 / 2 ^ 61 ≤ |S|) (hP : |P| ≤ 2 ^ 45)
    (hβ : β ≤ 1 / 2 ^ 1000) (h1 : |H + L - S| ≤ 168 / 2 ^ 69 * |S|) (h2 : |L| ≤ 1 / 4000 * |S|)
    (r1 : |R * P - 1| ≤ 1 / 2 ^ 49) (r2 : |R' * P| ≤ 1 / 2 ^ 49) (r3 : |(R + R') * P - 1| ≤ 1 / 2 ^ 90)
    (hN : |N - L * R| ≤ 1 / 2 ^ 53 * |L * R| + β) (hM : |M - (H * R' + N)| ≤ 1 / 2 ^ 53 * |H * R' + N| + β) :
    |(H * R + M) * P - S| ≤ 1 / 2 ^ 58 * |S| := by
  have S0 := abs_nonneg S
  have P0 := abs_nonneg P
  have tb : β * |P| ≤ 1 / 2 ^ 200 * |S| := by
    have k1 : β * |P| ≤ 1 / 2 ^ 1000 * 2 ^ 45 := mul_le_mul hβ hP P0 (by positivity)
    have k2 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 45 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 61) := by norm_num
    exact k1.trans (k2.trans (mul_le_mul_of_nonneg_left hS (by positivity)))
  have hH : |H| ≤ 1001 / 1000 * |S| := by
    have a := abs_le_of_sub h1
    have b := abs_sub (H + L) L
    rw [add_sub_cancel_right] at b
    linarith only [a, b, h2, S0]
  have rp : |R * P| ≤ 2 := by
    have := abs_le_of_sub r1; rw [abs_one] at this; linarith only [this]
  have lr : |L * R * P| ≤ 1 / 2000 * |S| := by
    rw [mul_assoc]; have := pm h2 rp; linarith only [this]
  have hr : |H * R' * P| ≤ 1 / 2 ^ 48 * |S| := by
    rw [mul_assoc]; have := pm hH r2; linarith only [this, S0]
  have n1 : |(N - L * R) * P| ≤ 1 / 2 ^ 63 * |S| + 1 / 2 ^ 200 * |S| := by
    rw [abs_mul]
    have k := mul_le_mul_of_nonneg_right hN P0
    rw [add_mul, mul_assoc, ← abs_mul (L * R) P] at k
    linarith only [k, lr, tb, S0]
  have np : |(H * R' + N) * P| ≤ 1 / 1999 * |S| := by
    rw [show (H * R' + N) * P = H * R' * P + ((N - L * R) * P + L * R * P) by ring]
    have k1 := abs_add_le (H * R' * P) ((N - L * R) * P + L * R * P)
    have k2 := abs_add_le ((N - L * R) * P) (L * R * P)
    linarith only [k1, k2, hr, n1, lr, S0]
  have m1 : |(M - (H * R' + N)) * P| ≤ 1 / 2 ^ 63 * |S| + 1 / 2 ^ 200 * |S| := by
    rw [abs_mul]
    have k := mul_le_mul_of_nonneg_right hM P0
    rw [add_mul, mul_assoc, ← abs_mul (H * R' + N) P] at k
    linarith only [k, np, tb, S0]
  have q1 := pm hH r3
  have q2 := pm h2 r1
  rw [show (H * R + M) * P - S = (H + L - S) + H * ((R + R') * P - 1) + L * (R * P - 1) + (N - L * R) * P +
    (M - (H * R' + N)) * P by ring]
  have k1 := abs_add_le ((H + L - S) + H * ((R + R') * P - 1) + L * (R * P - 1) + (N - L * R) * P) ((M - (H * R' + N)) * P)
  have k2 := abs_add_le ((H + L - S) + H * ((R + R') * P - 1) + L * (R * P - 1)) ((N - L * R) * P)
  have k3 := abs_add_le ((H + L - S) + H * ((R + R') * P - 1)) (L * (R * P - 1))
  have k4 := abs_add_le (H + L - S) (H * ((R + R') * P - 1))
  linarith only [k1, k2, k3, k4, h1, q1, q2, n1, m1, S0]

/-- **The quotient** `(h + l)/(πx)`, rounded once. -/
theorem recMul_spec {x h l : Binary64} {S : ℝ} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 43)
    (fh : Fin64 h) (fl : Fin64 l) (hS : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1)
    (h1 : |val h + val l - S| ≤ 168 / 2 ^ 69 * |S|) (h2 : |val l| ≤ 1 / 4000 * |S|) :
    Fin64 (recMul h l (recPi x).1 (recPi x).2) ∧
      |val (recMul h l (recPi x).1 (recPi x).2) - S / (Real.pi * val x)| ≤ ulp (S / (Real.pi * val x)) := by
  obtain ⟨f1, f2, b1, b2, r1, r2, r3⟩ := recPi_spec hx hlo hhi
  generalize (recPi x).1 = R at *
  generalize (recPi x).2 = R' at *
  have bl : |val l| ≤ 1 := by linarith only [h2, hS1]
  have bh : |val h| ≤ 2 := by
    have a := abs_le_of_sub h1
    have b := abs_sub (val h + val l) (val l)
    rw [add_sub_cancel_right] at b
    linarith only [a, b, h2, hS1]
  unfold recMul
  obtain ⟨fN, eN, bN⟩ := rn_mul fl f1 bl b1 (by norm_num)
  obtain ⟨fM, eM, bM⟩ := rn_fma fh f2 fN bh b2 bN (by norm_num)
  obtain ⟨fy, -, -⟩ := rn_fma fh f1 fM bh b1 bM (by norm_num)
  refine ⟨fy, ?_⟩
  rw [fma_val fy]
  have hpi := Real.pi_pos
  have x0 : val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have P0 : Real.pi * val x ≠ 0 := mul_ne_zero hpi.ne' x0
  have hP : |Real.pi * val x| ≤ 2 ^ 45 := by
    rw [abs_mul, abs_of_pos hpi]
    exact (mul_le_mul Real.pi_lt_four.le hhi.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have key := mul_real hS hP le_rfl h1 h2 r1 r2 r3 (w200 eN) (w200 eM)
  have q : |val h * val R + val (ExecFloat.Binary.fma h R' (l * R)) - S / (Real.pi * val x)| ≤
      1 / 2 ^ 58 * |S / (Real.pi * val x)| := by
    have pp := abs_pos.2 P0
    rw [abs_div, ← mul_div_assoc, le_div_iff₀ pp, ← abs_mul, sub_mul, div_mul_cancel₀ _ P0]
    exact key
  refine faithful (q.trans ?_)
  have h5 := ulp_ge (S / (Real.pi * val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h5
  have h6 := abs_nonneg (S / (Real.pi * val x))
  linarith only [h5, h6]

/-! ## The main path -/

variable {W : List (BitVec 64)}

/-- **The value on `2^-27 ≤ |x| < 2^43`.** -/
theorem sincMain_spec (hk : RowOK (rowKer W) 168) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hhi : |val x| < 2 ^ 43) :
    Fin64 (sincMain W x) ∧ |val (sincMain W x) - sincpiR (val x)| ≤ ulp (sincpiR (val x)) ∧
      ∀ n : ℤ, val x = n → val (sincMain W x) = 0 := by
  have hlo60 : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| := le_trans (by norm_num) hlo
  obtain ⟨K, -, hidx, hft, htv, hT, hz⟩ := ppRed45_spec hx hlo60 hhi
  unfold sincMain
  dsimp only
  set t := (ppRed45 x).1
  set i := ppIdx (ppRed45 x).2
  have key : pdInt t i ↔ ∃ n : ℤ, val x = n := by
    rw [pdInt_iff]
    constructor
    · rintro ⟨h0, h128⟩
      have hv := (zero_of_magword (x := t) h0).2
      rw [hv] at htv
      obtain ⟨j, hj⟩ : ∃ j, K = 128 * j := ⟨K / 128, by omega⟩
      refine ⟨j, ?_⟩
      rw [hj] at htv; push_cast at htv ⊢; linarith only [htv]
    · rintro ⟨n, hn⟩
      rw [hn] at htv
      have hT0 : 128 * n - K = 0 := by
        have hT' : |((128 * n - K : ℤ) : ℝ)| < 1 := by
          push_cast
          rw [show (128 : ℝ) * n - K = 128 * val t by rw [htv]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
          linarith only [hT]
        have : |128 * n - K| < 1 := by exact_mod_cast hT'
        exact Int.abs_lt_one_iff.1 this
      have hv : val t = 0 := by
        rw [htv, show K = 128 * n by omega]; push_cast; ring
      exact ⟨word_zero hft hv, by omega⟩
  by_cases hi : pdInt t i
  · obtain ⟨n, hn⟩ := key.1 hi
    rw [ite_eq_left hi]
    have hn0 : n ≠ 0 := by
      rintro rfl; rw [hn] at hlo; norm_num at hlo
    refine ⟨zero64_spec.1, ?_, fun _ _ => zero64_spec.2⟩
    change |val zero64 - _| ≤ _
    rw [zero64_spec.2, hn, sincpi_int hn0, sub_self, abs_zero]
    exact le_trans (by positivity) (ulp64_ge_min 0)
  · have hn : ∀ n : ℤ, val x ≠ n := fun n h => hi (key.2 ⟨n, h⟩)
    rw [ite_eq_right hi]
    have hS := sin_pi_lower64_signed (onGrid_val hx) hlo60 hn
    obtain ⟨f1, f2, e1, e2⟩ := hk (v := Real.sin (Real.pi * val x)) hidx hft hT hz
      (by congr 1; rw [htv]; ring) hS
    obtain ⟨f, e⟩ := recMul_spec hx hlo hhi f1 f2 hS (Real.abs_sin_le_one _) e1 e2
    have x0 : val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
    have hq : sincpiR (val x) = Real.sin (Real.pi * val x) / (Real.pi * val x) := by
      unfold sincpiR
      rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero x0)]
    rw [hq]
    exact ⟨f, e, fun n h => absurd h (hn n)⟩

/-! ## The program -/

/-- The value off the main path and `slow`. -/
private def sincFar (w : BitVec 64) : Binary64 :=
  if (0x7ff0000000000000#64).toNat < w.toNat then d64 (0x7ff8000000000000#64).toNat
  else d64 (if w.toNat < wSincLo.toNat then 0x3ff0000000000000#64 else 0#64).toNat

private theorem sincQuotIR_eval (r1 r d1 d : Binary64) (i : BitVec 32) (t kf x : Binary64) :
    (sincQuotIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons r1 (.cons r (.cons d1 (.cons d (.cons i (.cons t (.cons kf (.cons x .nil)))))))) =
      recMul (rowKer W i t).1 (rowKer W i t).2 r r1 := by
  have h : (Exp.call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_row" .hot (rowKerIR W)
      (.tcons (v# 4) (.tcons (v# 5) .tnil)) :
        Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .f64] (.tup [.f64, .f64])).evalP
          (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons r1 (.cons r (.cons d1 (.cons d (.cons i (.cons t (.cons kf (.cons x .nil)))))))) =
      ((rowKer W i t).1, (rowKer W i t).2, ()) := rowKerIR_eval W i t
  unfold sincQuotIR
  rw [Mathri.Sin.unpack2_eval, h]
  rfl

set_option maxRecDepth 20000 in
private theorem sincMainIR_eval (x : Binary64) :
    (sincMainIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = sincMain W x := by
  unfold sincMainIR
  simp only [Exp.evalP, Env.get, sincQuotIR_eval, decide_eq_true_eq]
  exact if_congr Iff.rfl rfl rfl

set_option maxRecDepth 20000 in
private theorem rowSincFn_run (slow : Fn1D) (sname name : String) (x : Binary64) :
    (rowSincFn W slow sname name).run x =
      if ((bits64 x &&& 0x7fffffffffffffff#64) - wSincLo).toNat < (wSincHi - wSincLo).toNat then sincMain W x
      else if ((bits64 x &&& 0x7fffffffffffffff#64) - wSincHi).toNat < (wSincInt - wSincHi).toNat then slow.run x
      else sincFar (bits64 x &&& 0x7fffffffffffffff#64) := by
  unfold Fn1D.run Exp.eval rowSincFn sincFar
  simp only [Exp.evalP, Env.get, Env.pushT, sincAx, sincMainIR_eval, decide_eq_true_eq]
  refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_))
  split_ifs <;> rfl

private theorem nan_word {x : Binary64} (hn : ExecFloat.Binary.isNaN x = true) :
    0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  by_contra hc
  rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
  · exact nan_not_fin hn (fin_of_magword h)
  · rw [(inf_of_magword h).2] at hn; exact Bool.noConfusion hn

private theorem magword_lt {x : Binary64} (hx : Fin64 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
  have := (fin_iff_word64 x).1 hx
  omega

/-- The ways out by the word of `|x|`. -/
private theorem rowSincFn_cases (slow : Fn1D) (sname name : String) (x : Binary64) :
    (0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x42a0000000000000 ∧
      (rowSincFn W slow sname name).run x = sincMain W x) ∨
    (rowSincFn W slow sname name).run x = slow.run x ∨
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 ∧ (rowSincFn W slow sname name).run x = one64) ∨
    (0x4330000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x7ff0000000000000 ∧ (rowSincFn W slow sname name).run x = zero64) ∨
    (0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      (rowSincFn W slow sname name).run x = d64 0x7ff8000000000000) := by
  have hw := word64_abs_toNat x
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  rw [rowSincFn_run]
  generalize bits64 x &&& 0x7fffffffffffffff#64 = w at *
  rw [← hw] at hlt ⊢
  have e1 : wSincLo.toNat = 0x3e40000000000000 := rfl
  have e2 : wSincHi.toNat = 0x42a0000000000000 := rfl
  have e3 : (wSincHi - wSincLo).toNat = 0x0460000000000000 := rfl
  have e4 : (wSincInt - wSincHi).toNat = 0x0090000000000000 := rfl
  have e5 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  unfold sincFar
  rw [BitVec.toNat_sub w wSincLo, BitVec.toNat_sub w wSincHi, e1, e2, e3, e4, e5]
  generalize w.toNat = n at *
  clear hw e1 e2 e3 e4 e5
  by_cases h1 : (2 ^ 64 - 0x3e40000000000000 + n) % 2 ^ 64 < 0x0460000000000000
  · rw [ite_eq_left h1]; exact .inl ⟨by omega, by omega, rfl⟩
  rw [ite_eq_right h1]
  by_cases h2 : (2 ^ 64 - 0x42a0000000000000 + n) % 2 ^ 64 < 0x0090000000000000
  · rw [ite_eq_left h2]; exact .inr (.inl rfl)
  rw [ite_eq_right h2]
  by_cases h3 : 0x7ff0000000000000 < n
  · rw [ite_eq_left h3]; exact .inr (.inr (.inr (.inr ⟨h3, rfl⟩)))
  rw [ite_eq_right h3]
  by_cases h4 : n < 0x3e40000000000000
  · rw [ite_eq_left h4]; exact .inr (.inr (.inl ⟨h4, rfl⟩))
  · rw [ite_eq_right h4]; exact .inr (.inr (.inr (.inl ⟨by omega, by omega, rfl⟩)))

/-- **`sincpi` within an ulp**, from a kernel of the sine and an older program for `2^43 ≤ |x| < 2^52`. -/
theorem rowSincFn_spec (hk : RowOK (rowKer W) 168) {slow : Fn1D} (hs : SincpiSpec64 slow.run 0) (sname name : String) :
    SincpiSpec64 (rowSincFn W slow sname name).run 0 := by
  have key := rowSincFn_cases (W := W) slow sname name
  generalize (rowSincFn W slow sname name).run = f at key ⊢
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have wLo : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
  have wHi : wordAbs 0x42a0000000000000 = 2 ^ 43 := by unfold wordAbs; norm_num
  have wIn : wordAbs 0x4330000000000000 = 2 ^ 52 := by unfold wordAbs; norm_num
  have main : ∀ {x : Binary64}, Fin64 x → 0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x42a0000000000000 → _ := fun {x} hx h1 h2 =>
    sincMain_spec hk hx (by rw [← wLo]; exact word_ge hx (by norm_num) (not_lt.2 h1))
      (by rw [← wHi]; exact (word_cmp hx (by norm_num)).1 h2)
  have big : ∀ {x : Binary64}, Fin64 x → 0x4330000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      sincpiR (val x) = 0 := by
    intro x hx h
    have hge := word_ge hx (c := 0x4330000000000000) (by norm_num) (not_lt.2 h)
    rw [wIn] at hge
    obtain ⟨n, hv⟩ := exists_int_of_le (onGrid_val hx) 52 (by norm_num at hge ⊢; exact hge)
    rw [show (52 - 52 : ℤ) = 0 by norm_num, zpow_zero, mul_one] at hv
    have hn0 : n ≠ 0 := by
      rintro rfl; rw [hv] at hge; norm_num at hge
    rw [hv, sincpi_int hn0]
  have i1 : ExecFloat.Binary.toNatBits inf64 % 2 ^ 63 = 0x7ff0000000000000 := by decide +kernel
  have i2 : ExecFloat.Binary.toNatBits ninf64 % 2 ^ 63 = 0x7ff0000000000000 := by decide +kernel
  have atInf : ∀ {x : Binary64}, ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 → slow.run x = zero64 →
      f x = zero64 := by
    intro x h hs
    rcases key x with ⟨-, h2, -⟩ | h1 | ⟨h2, -⟩ | ⟨-, -, h1⟩ | ⟨h2, -⟩
    · omega
    · rw [h1, hs]
    · omega
    · exact h1
    · omega
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, atInf i1 s3, atInf i2 s4, fun x hx n hn hv => ?_, fun x hx => ?_⟩
  · rcases key x with ⟨h1, h2, h⟩ | h | ⟨h1, h⟩ | ⟨h1, -, h⟩ | ⟨h1, -⟩
    · rw [h, zpow_zero, one_mul]; exact ⟨(main hx h1 h2).1, (main hx h1 h2).2.1⟩
    · rw [h]; exact s1 x hx
    · rw [h, zpow_zero, one_mul]
      exact small_spec (by rw [← wLo]; exact (word_cmp hx (by norm_num)).1 h1)
    · rw [h, zpow_zero, one_mul, big hx h1, zero64_spec.2, sub_self, abs_zero]
      exact ⟨zero64_spec.1, le_trans (by positivity) (ulp64_ge_min 0)⟩
    · exact absurd (magword_lt hx) (by omega)
  · have h3 := sp64_zero hx h0
    rcases key x with ⟨h1, -⟩ | h | ⟨-, h⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · omega
    · rw [h]; exact s2 x hx h0
    · exact h
    · omega
    · omega
  · rcases key x with ⟨h1, h2, h⟩ | h | ⟨h1, -⟩ | ⟨-, -, h⟩ | ⟨h1, -⟩
    · rw [h]; exact (main hx h1 h2).2.2 n hv
    · rw [h]; exact s5 x hx n hn hv
    · exfalso
      have h2 := (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 h1
      have h3 : (1 : ℝ) ≤ |val x| := by rw [hv]; exact_mod_cast Int.one_le_abs hn
      rw [wLo] at h2
      norm_num at h2
      linarith only [h2, h3]
    · rw [h]; exact zero64_spec.2
    · exact absurd (magword_lt hx) (by omega)
  · have h3 := nan_word hx
    rcases key x with ⟨-, h1, -⟩ | h | ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h⟩
    · omega
    · rw [h]; exact s6 x hx
    · omega
    · omega
    · rw [h]; decide +kernel

end Mathri.Special.Sincpi.F64
