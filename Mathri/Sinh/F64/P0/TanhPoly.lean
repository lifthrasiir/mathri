/-
The polynomial path of the binary64 `tanh`'s `p0` with one division (`Mathri.Sinh.thPolyEF`) on
`2^-27 ≤ a < 1/8`, Estrin's scheme on the Taylor polynomial `P(s) = C3 + C5·s + … + C15·s⁶`,
`s = a²`, with absolute errors:

    z     within 2^-58 of s           z2 = z·z      within 2^-62 of s²     z4 = z2·z2  2^-72 of s⁴
    p0 = fma(z, C5, C3)    within 2^-54 of C3 + s·C5
    p1 = fma(z, C9, C7)    within 2^-57 of C7 + s·C9
    p2 = fma(z, C13, C11)  within 2^-59 of C11 + s·C13
    p3 = fma(z2, C15, p2)  within 2^-58 of that + s²·C15
    u  = fma(z2, p1, p0)   within 2^-53 of (C3 + s·C5) + s²·(C7 + s·C9)
    h  = fma(z4, p3, u)    within 2^-52 of P(s)

and `az = RN(a·z)` within `a·s·2^-50.9` of `a·s`, so `az·h` is within `a·s·2^-50` of `a·s·P(s)`.
The last FMA, `a + az·h`, then rounds faithfully as `Mathri.Sinh.thPoly_spec` does
(`thPolyE_spec`).
-/
module

public import Mathri.Sinh.F64.P0.TanhFn
public import Mathri.Sinh.F64.TanhSpec
import Mathri.Real.Tanh
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- One rounded FMA `r = RN(x·y + c)` against `X·Y + C`, with absolute errors; and `|r|`. -/
private theorem e_fma {x X y Y c C r ex ey ec Ax Ay Ac Bx : ℝ}
    (hx : |x - X| ≤ ex) (hy : |y - Y| ≤ ey) (hc : |c - C| ≤ ec) (hX : |X| ≤ Bx)
    (ax : |x| ≤ Ax) (ay : |y| ≤ Ay) (ac : |c| ≤ Ac)
    (hr : |r - (x * y + c)| ≤ 1 / 9007199254740992 * |x * y + c| + 1 / 2 ^ 200) :
    |r - (X * Y + C)| ≤ ex * Ay + Bx * ey + ec + (Ax * Ay + Ac) / 9007199254740992 + 1 / 2 ^ 200 ∧
      |r| ≤ (Ax * Ay + Ac) * (1 + 1 / 9007199254740992) + 1 / 2 ^ 200 := by
  have d : x * y + c - (X * Y + C) = (x - X) * y + X * (y - Y) + (c - C) := by ring
  have k1 := pm hx ay
  have k2 := pm hX hy
  have k3 : |x * y + c| ≤ Ax * Ay + Ac := (abs_add_le _ _).trans (add_le_add (pm ax ay) ac)
  have k4 : |x * y + c - (X * Y + C)| ≤ ex * Ay + Bx * ey + ec := by
    rw [d]; exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) hc)
  have := abs_sub_le r (x * y + c) (X * Y + C)
  have k5 := abs_le_of_sub hr
  constructor
  · linarith only [this, hr, k3, k4]
  · linarith only [k5, hr, k3]

/-- One rounded product `r = RN(x·y)` against `X·Y`, with absolute errors; and `|r|`. -/
private theorem e_mul {x X y Y r ex ey Ax Ay Bx : ℝ}
    (hx : |x - X| ≤ ex) (hy : |y - Y| ≤ ey) (hX : |X| ≤ Bx) (ax : |x| ≤ Ax) (ay : |y| ≤ Ay)
    (hr : |r - x * y| ≤ 1 / 9007199254740992 * |x * y| + 1 / 2 ^ 200) :
    |r - X * Y| ≤ ex * Ay + Bx * ey + Ax * Ay / 9007199254740992 + 1 / 2 ^ 200 ∧
      |r| ≤ Ax * Ay * (1 + 1 / 9007199254740992) + 1 / 2 ^ 200 := by
  have hr' : |r - (x * y + 0)| ≤ 1 / 9007199254740992 * |x * y + 0| + 1 / 2 ^ 200 := by
    rw [add_zero]; exact hr
  have := e_fma (c := 0) (C := 0) (ec := 0) (Ac := 0) hx hy (by simp) hX ax ay (by simp) hr'
  simp only [add_zero] at this
  exact this

/-- `az·h` against `a·s·H`, relative to `a·s`. -/
private theorem th_azh {a s z w h H : ℝ} (ha0 : 0 < a) (ha : 1 / 2 ^ 27 ≤ a)
    (hz : |z - s| ≤ s / 2 ^ 52) (hs0 : 1 / 2 ^ 54 ≤ s)
    (e : |w - a * z| ≤ 1 / 9007199254740992 * |a * z| + 1 / 2 ^ 200)
    (hh : |h - H| ≤ 1 / 2 ^ 52) (ah : |h| ≤ 36 / 100) :
    |w * h - a * (s * H)| ≤ a * (s / 2 ^ 50) := by
  have hs : 0 ≤ s := le_trans (by norm_num) hs0
  set P := a * s with hPd
  have hP : 1 / 2 ^ 81 ≤ P := by
    calc (1 : ℝ) / 2 ^ 81 = 1 / 2 ^ 27 * (1 / 2 ^ 54) := by norm_num
      _ ≤ a * s := mul_le_mul ha hs0 (by norm_num) ha0.le
  have k1 : |a * z - P| ≤ P / 2 ^ 52 := by
    rw [hPd, ← mul_sub, abs_mul, abs_of_pos ha0, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hz ha0.le
  have k1' := abs_le.1 k1
  have k2 : |a * z| ≤ P + P / 2 ^ 52 := by
    have := abs_le_of_sub k1; rwa [abs_of_nonneg (by positivity : 0 ≤ P)] at this
  have e' := abs_le.1 e
  have kw : |w - P| ≤ 3 * P / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, k1'.1, k1'.2, k2, hP, abs_nonneg (a * z)]
  have t1 : |(w - P) * h| ≤ 3 * P / 2 ^ 52 * (36 / 100) := pm kw ah
  have t2 : |P * (h - H)| ≤ P * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ P)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have d : w * h - a * (s * H) = (w - P) * h + P * (h - H) := by rw [hPd]; ring
  rw [d, show a * (s / 2 ^ 50) = P / 2 ^ 50 by rw [hPd]; ring]
  have := abs_add_le ((w - P) * h) (P * (h - H))
  linarith only [this, t1, t2, hP]

set_option maxRecDepth 10000 in
/-- Estrin's scheme on `z = RN(s)`: `h` within `2^-52` of `P(s)`, and `|h| ≤ 0.36`. -/
private theorem th_estrin {a : Binary64} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 64)
    (fz : Fin64 (a * a)) (hz : |val (a * a) - s| ≤ 1 / 2 ^ 58) :
    let z := a * a
    let z2 := z * z
    let h := ExecFloat.Binary.fma (z2 * z2)
      (ExecFloat.Binary.fma z2 (d64 wTC15) (ExecFloat.Binary.fma z (d64 wTC13) (d64 wTC11)))
      (ExecFloat.Binary.fma z2 (ExecFloat.Binary.fma z (d64 wTC9) (d64 wTC7))
        (ExecFloat.Binary.fma z (d64 wTC5) (d64 wTC3)))
    Fin64 h ∧ |val h - thP s| ≤ 1 / 2 ^ 52 ∧ |val h| ≤ 36 / 100 := by
  intro z z2 h
  obtain ⟨f3, v3⟩ := tc3
  obtain ⟨f5, v5⟩ := tc5
  obtain ⟨f7, v7⟩ := tc7
  obtain ⟨f9, v9⟩ := tc9
  obtain ⟨f11, v11⟩ := tc11
  obtain ⟨f13, v13⟩ := tc13
  obtain ⟨f15, v15⟩ := tc15
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by rw [v3, abs_le]; constructor <;> norm_num
  have c5 : |val (d64 wTC5)| ≤ 14 / 100 := by rw [v5, abs_le]; constructor <;> norm_num
  have c7 : |val (d64 wTC7)| ≤ 6 / 100 := by rw [v7, abs_le]; constructor <;> norm_num
  have c9 : |val (d64 wTC9)| ≤ 3 / 100 := by rw [v9, abs_le]; constructor <;> norm_num
  have c11 : |val (d64 wTC11)| ≤ 1 / 100 := by rw [v11, abs_le]; constructor <;> norm_num
  have c13 : |val (d64 wTC13)| ≤ 4 / 1000 := by rw [v13, abs_le]; constructor <;> norm_num
  have c15 : |val (d64 wTC15)| ≤ 2 / 1000 := by rw [v15, abs_le]; constructor <;> norm_num
  have ex0 : ∀ c : Binary64, |val c - val c| ≤ 0 := fun c => by simp
  have as : |s| ≤ 1 / 64 := by rw [abs_of_nonneg hs0]; exact hs1
  have as2 : |s * s| ≤ 1 / 4096 := by
    have := pm as as; norm_num at this ⊢; exact this
  have as4 : |s * s * (s * s)| ≤ 1 / 2 ^ 24 := by
    have := pm as2 as2; norm_num at this ⊢; exact this
  have az : |val z| ≤ 1 / 60 := by
    have := abs_le_of_sub hz; linarith only [this, as]
  -- the powers
  obtain ⟨g2, e2, -⟩ := rn_mul fz fz (A := 1) (B := 1) (az.trans (by norm_num)) (az.trans (by norm_num))
    (by norm_num)
  obtain ⟨d2, b2⟩ := e_mul hz hz as az az (weaken_η e2)
  replace d2 : |val z2 - s * s| ≤ 1 / 2 ^ 62 := d2.trans (by norm_num)
  replace b2 : |val z2| ≤ 1 / 3000 := b2.trans (by norm_num)
  obtain ⟨g4, e4, -⟩ := rn_mul g2 g2 (A := 1) (B := 1) (b2.trans (by norm_num)) (b2.trans (by norm_num))
    (by norm_num)
  obtain ⟨d4, b4⟩ := e_mul d2 d2 as2 b2 b2 (weaken_η e4)
  replace d4 : |val (z2 * z2) - s * s * (s * s)| ≤ 1 / 2 ^ 72 := d4.trans (by norm_num)
  replace b4 : |val (z2 * z2)| ≤ 1 / 2 ^ 23 := b4.trans (by norm_num)
  -- the first FMAs
  obtain ⟨gp0, ep0, -⟩ := rn_fma fz f5 f3 (az.trans (by norm_num : (1 : ℝ) / 60 ≤ 1))
    (c5.trans (by norm_num : (14 : ℝ) / 100 ≤ 1)) (c3.trans (by norm_num : (34 : ℝ) / 100 ≤ 1))
    (by norm_num)
  obtain ⟨dp0, bp0⟩ := e_fma hz (ex0 _) (ex0 _) as az c5 c3 (weaken_η ep0)
  replace dp0 := dp0.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 54)
  replace bp0 := bp0.trans (by norm_num : _ ≤ (35 : ℝ) / 100)
  obtain ⟨gp1, ep1, -⟩ := rn_fma fz f9 f7 (az.trans (by norm_num : (1 : ℝ) / 60 ≤ 1))
    (c9.trans (by norm_num : (3 : ℝ) / 100 ≤ 1)) (c7.trans (by norm_num : (6 : ℝ) / 100 ≤ 1))
    (by norm_num)
  obtain ⟨dp1, bp1⟩ := e_fma hz (ex0 _) (ex0 _) as az c9 c7 (weaken_η ep1)
  replace dp1 := dp1.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 57)
  replace bp1 := bp1.trans (by norm_num : _ ≤ (61 : ℝ) / 1000)
  obtain ⟨gp2, ep2, -⟩ := rn_fma fz f13 f11 (az.trans (by norm_num : (1 : ℝ) / 60 ≤ 1))
    (c13.trans (by norm_num : (4 : ℝ) / 1000 ≤ 1)) (c11.trans (by norm_num : (1 : ℝ) / 100 ≤ 1))
    (by norm_num)
  obtain ⟨dp2, bp2⟩ := e_fma hz (ex0 _) (ex0 _) as az c13 c11 (weaken_η ep2)
  replace dp2 := dp2.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 59)
  replace bp2 := bp2.trans (by norm_num : _ ≤ (11 : ℝ) / 1000)
  -- the second level
  obtain ⟨gp3, ep3, -⟩ := rn_fma g2 f15 gp2 (b2.trans (by norm_num : (1 : ℝ) / 3000 ≤ 1))
    (c15.trans (by norm_num : (2 : ℝ) / 1000 ≤ 1)) (bp2.trans (by norm_num : (11 : ℝ) / 1000 ≤ 1))
    (by norm_num)
  obtain ⟨dp3, bp3⟩ := e_fma d2 (ex0 _) dp2 as2 b2 c15 bp2 (weaken_η ep3)
  replace dp3 := dp3.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 58)
  replace bp3 := bp3.trans (by norm_num : _ ≤ (12 : ℝ) / 1000)
  obtain ⟨gu, eu, -⟩ := rn_fma g2 gp1 gp0 (b2.trans (by norm_num : (1 : ℝ) / 3000 ≤ 1))
    (bp1.trans (by norm_num : (61 : ℝ) / 1000 ≤ 1)) (bp0.trans (by norm_num : (35 : ℝ) / 100 ≤ 1))
    (by norm_num)
  obtain ⟨du, bu⟩ := e_fma d2 dp1 dp0 as2 b2 bp1 bp0 (weaken_η eu)
  replace du := du.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 53)
  replace bu := bu.trans (by norm_num : _ ≤ (351 : ℝ) / 1000)
  -- the last level
  obtain ⟨gh, eh, -⟩ := rn_fma g4 gp3 gu (b4.trans (by norm_num : (1 : ℝ) / 2 ^ 23 ≤ 1))
    (bp3.trans (by norm_num : (12 : ℝ) / 1000 ≤ 1)) (bu.trans (by norm_num : (351 : ℝ) / 1000 ≤ 1))
    (by norm_num)
  obtain ⟨dh, bh⟩ := e_fma d4 dp3 du as4 b4 bp3 bu (weaken_η eh)
  replace dh := dh.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 52)
  replace bh := bh.trans (by norm_num : _ ≤ (36 : ℝ) / 100)
  have hP : s * s * (s * s) * (s * s * val (d64 wTC15) + (s * val (d64 wTC13) + val (d64 wTC11))) +
      (s * s * (s * val (d64 wTC9) + val (d64 wTC7)) + (s * val (d64 wTC5) + val (d64 wTC3))) =
      thP s := by
    rw [v3, v5, v7, v9, v11, v13, v15, thP]; ring
  rw [hP] at dh
  exact ⟨gh, dh, bh⟩

/-- **The polynomial path with Estrin's scheme is faithful** on `2^-27 ≤ a < 1/8`. -/
theorem thPolyE_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8) :
    Fin64 (thPolyEF a) ∧ |val (thPolyEF a) - Real.tanh (val a)| ≤ ulp (Real.tanh (val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have aa : |val a| ≤ 1 / 8 := by rw [abs_of_pos ha0]; exact h1.le
  set s := val a ^ 2 with hsd
  have hs0 : 1 / 2 ^ 54 ≤ s := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ val a ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hs1 : s ≤ 1 / 64 := by rw [hsd]; nlinarith only [ha0, h1]
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  -- `z`
  obtain ⟨fz, ez, -⟩ := rn_mul fa fa aa aa (by norm_num)
  have ez' := weaken_η ez
  rw [← sq, ← hsd, abs_of_nonneg hsp] at ez'
  have hz : |val (a * a) - s| ≤ s / 2 ^ 52 := by
    have := abs_le.1 ez'
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs0]
  obtain ⟨gh, dh, bh⟩ := th_estrin hsp hs1 fz (hz.trans (by linarith only [hs1]))
  have az : |val (a * a)| ≤ 1 := by
    have := abs_le.1 hz; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs1, hsp]
  simp only [thPolyEF]
  generalize ExecFloat.Binary.fma (a * a * (a * a) * (a * a * (a * a))) _ _ = h at gh dh bh
  obtain ⟨gw, ew, aw⟩ := rn_mul fa fz aa az (by norm_num)
  have dw := th_azh ha0 h0 hz hs0 (weaken_η ew) dh bh
  obtain ⟨fy, -, -⟩ := rn_fma gw gh fa aw (bh.trans (by norm_num : (36 : ℝ) / 100 ≤ 1)) aa
    (by norm_num)
  refine ⟨fy, ?_⟩
  rw [fma_val fy]
  apply faithful
  -- `a + az·h` against `tanh a`
  have tp := tanh_poly ha0.le h1.le
  rw [← hsd] at tp
  have ks : val a * (s / 2 ^ 50) ≤ val a / 2 ^ 56 := by
    rw [show val a / 2 ^ 56 = val a * (1 / 64 / 2 ^ 50) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs1]) ha0.le
  have m : |val a * (s * thP s)| ≤ val a * (s * (1 / 2)) := by
    rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left (thP_small hsp hs1) ha0.le
  have m2 : val a * (s * (1 / 2)) ≤ val a * (1 / 128) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs1]) ha0.le
  have m' := abs_le.1 m
  have k' := abs_le.1 dw
  rw [show val a * (1 + s * thP s) = val a + val a * (s * thP s) by ring] at tp
  have tp' := abs_le.1 tp
  have hu := ulp_ge (Real.tanh (val a))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hT := le_abs_self (Real.tanh (val a))
  rw [abs_le]; constructor <;>
    linarith only [m'.1, m'.2, m2, k'.1, k'.2, ks, tp'.1, tp'.2, hu, hT, ha0]

/-- The polynomial path keeps `ThPolyGood`. -/
theorem thPolyEF_good : ThPolyGood thPolyEF := fun _ fa h0 h1 => thPolyE_spec fa h0 h1

end Mathri.Sinh
