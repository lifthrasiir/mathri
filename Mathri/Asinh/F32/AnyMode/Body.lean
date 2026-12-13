/-
The body of the FMA-free binary64 `log2` kernel in any rounding mode (`l64nBodyM`): `h + l` within
`2^-48` of `s0 + ll + log2(z·R)`, absolutely. Without the error-free steps of round-to-nearest the
bound is coarse: its main term is `c1·(wh - w)`, from the reduction (`l64nRedM_spec`), far below
what a faithful binary32 result needs.
-/
module

public import Mathri.Asinh.F32.AnyMode.Poly

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The polynomial `w·(c1 + w·P(w))` is `1.46`-Lipschitz on `|w| ≤ 1/128`. -/
private theorem hornDiff {x w c1 c2 c3 c4 c5 c6 c7 : ℝ} (hx : |x| ≤ 1 / 128) (hw : |w| ≤ 1 / 128)
    (h1 : |c1| ≤ 1444 / 1000) (h2 : |c2| ≤ 3 / 4) (h3 : |c3| ≤ 1 / 2) (h4 : |c4| ≤ 1 / 2)
    (h5 : |c5| ≤ 1 / 2) (h6 : |c6| ≤ 1 / 2) (h7 : |c7| ≤ 1 / 2) :
    |x * (c1 + x * (c2 + x * (c3 + x * (c4 + x * (c5 + x * (c6 + x * c7)))))) -
      w * (c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * (c6 + w * c7))))))| ≤
        146 / 100 * |x - w| := by
  have hC : ∀ c ∈ [c3, c4, c5, c6, c7], |c| ≤ 1 / 2 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;> rw [h]
    exacts [h3, h4, h5, h6, h7]
  have hR := hornR_le hx _ hC
  have hRR := hornR_lip hx hw _ hC
  simp only [hornR, mul_zero, add_zero] at hR hRR
  set Rx := c3 + x * (c4 + x * (c5 + x * (c6 + x * c7)))
  set Rw := c3 + w * (c4 + w * (c5 + w * (c6 + w * c7)))
  set d := x - w
  have e : x * (c1 + x * (c2 + x * Rx)) - w * (c1 + w * (c2 + w * Rw)) =
      d * c1 + d * (x + w) * (c2 + x * Rx) + w * w * (d * Rx + w * (Rx - Rw)) := by ring
  rw [e]
  have hd := abs_nonneg d
  have hP : |c2 + x * Rx| ≤ 3 / 4 + 1 / 128 * (51 / 100) := by
    have := abs_add_le c2 (x * Rx); have := pm hx hR; linarith only [this, ‹|c2 + x * Rx| ≤ _›, h2]
  have hxw : |x + w| ≤ 1 / 64 := by have := abs_add_le x w; linarith only [this, hx, hw]
  have t1 : |d * c1| ≤ |d| * (1444 / 1000) := pm le_rfl h1
  have t2 : |d * (x + w) * (c2 + x * Rx)| ≤ |d| * (1 / 64) * (3 / 4 + 1 / 128 * (51 / 100)) :=
    pm (pm le_rfl hxw) hP
  have hww : |w * w| ≤ 1 / 128 * (1 / 128) := pm hw hw
  have t3a : |d * Rx| ≤ |d| * (51 / 100) := pm le_rfl hR
  have t3b : |w * (Rx - Rw)| ≤ 1 / 128 * (52 / 100 * |d|) := pm hw hRR
  have t3 : |d * Rx + w * (Rx - Rw)| ≤ |d| * (51 / 100) + 1 / 128 * (52 / 100 * |d|) := by
    have := abs_add_le (d * Rx) (w * (Rx - Rw)); linarith only [this, t3a, t3b]
  have t3' : |w * w * (d * Rx + w * (Rx - Rw))| ≤
      1 / 128 * (1 / 128) * (|d| * (51 / 100) + 1 / 128 * (52 / 100 * |d|)) := pm hww t3
  have s1 := abs_add_le (d * c1 + d * (x + w) * (c2 + x * Rx)) (w * w * (d * Rx + w * (Rx - Rw)))
  have s2 := abs_add_le (d * c1) (d * (x + w) * (c2 + x * Rx))
  linarith only [s1, s2, t1, t2, t3', hd]

set_option maxRecDepth 8000 in
/-- **The body after the reduction, in any mode**, on the reduced `wh` within `2^-50` of
`w = z·R - 1`. -/
theorem bodyCoreM (m : Mode) {wh zl c1 cl C1h C1l C2 C3 C4 C5 C6 C7 s0 ll w1 wd th t1 w2 m3 a1 m5
      a2 m7 a3 n1 bq n2 q m0 mm f g g2 m1 b lo h d e f1 f2 l : Binary64} {w : ℝ}
    (fwh : Fin64 wh) (fzl : Fin64 zl) (fc1 : Fin64 c1) (fcl : Fin64 cl) (f1h : Fin64 C1h)
    (fC2 : Fin64 C2) (fC3 : Fin64 C3) (fC4 : Fin64 C4) (fC5 : Fin64 C5) (fC6 : Fin64 C6)
    (fC7 : Fin64 C7) (fs0 : Fin64 s0) (fll : Fin64 ll)
    (hw : |w| ≤ 1 / 256) (hwh : |val wh - w| ≤ 1 / 2 ^ 50) (hzl : |val zl| ≤ 1 / 2 ^ 58)
    (hwh0 : val wh = 0 ∨ 1 / 2 ^ 81 ≤ |val wh|)
    (hc1lo : 1 / 2 ≤ val c1) (hc1hi : val c1 ≤ 1443 / 1000) (bcl : |val cl| ≤ 1 / 2 ^ 20)
    (rcl : RE (val cl) (val C1h - val c1 + val C1l))
    (hK : |val C1h - val c1 + val C1l| ≤ 1 / 2 ^ 21)
    (b1h : |val C1h| ≤ 1443 / 1000) (b1l : |val C1l| ≤ 1 / 2 ^ 54)
    (b2 : |val C2| ≤ 3 / 4) (b3 : |val C3| ≤ 1 / 2) (b4 : |val C4| ≤ 1 / 2)
    (b5 : |val C5| ≤ 1 / 2) (b6 : |val C6| ≤ 1 / 2) (b7 : |val C7| ≤ 1 / 2)
    (hsb : |val s0| ≤ 1100) (hll : |val ll| ≤ 1 / 2 ^ 43)
    (hA : |w * (val C1h + val C1l + w * (val C2 + w * (val C3 + w * (val C4 + w * (val C5 +
      w * (val C6 + w * val C7)))))) - Real.logb 2 (1 + w)| ≤ 3 / 2 ^ 57 * |w|)
    (dw1 : hi wh 27 = w1) (dwd : ExecFloat.Binary.sub wh w1 m = wd)
    (dth : ExecFloat.Binary.mul w1 c1 m = th) (dt1 : ExecFloat.Binary.mul wd c1 m = t1)
    (dw2 : ExecFloat.Binary.mul wh wh m = w2) (dm3 : ExecFloat.Binary.mul wh C3 m = m3)
    (da1 : ExecFloat.Binary.add m3 C2 m = a1)
    (dm5 : ExecFloat.Binary.mul wh C5 m = m5) (da2 : ExecFloat.Binary.add m5 C4 m = a2)
    (dm7 : ExecFloat.Binary.mul wh C7 m = m7) (da3 : ExecFloat.Binary.add m7 C6 m = a3)
    (dn1 : ExecFloat.Binary.mul w2 a3 m = n1) (dbq : ExecFloat.Binary.add n1 a2 m = bq)
    (dn2 : ExecFloat.Binary.mul w2 bq m = n2) (dq : ExecFloat.Binary.add n2 a1 m = q)
    (dm0 : ExecFloat.Binary.mul wh cl m = m0) (dm : ExecFloat.Binary.mul zl C1h m = mm)
    (df : ExecFloat.Binary.add m0 mm m = f) (dg : ExecFloat.Binary.add zl zl m = g)
    (dg2 : ExecFloat.Binary.add wh g m = g2) (dm1 : ExecFloat.Binary.mul wh g2 m = m1)
    (db : ExecFloat.Binary.mul m1 q m = b) (dlo : ExecFloat.Binary.add f b m = lo)
    (dh : ExecFloat.Binary.add s0 th m = h) (dd : ExecFloat.Binary.sub s0 h m = d)
    (de : ExecFloat.Binary.add d th m = e) (df1 : ExecFloat.Binary.add e t1 m = f1)
    (df2 : ExecFloat.Binary.add f1 lo m = f2) (dl : ExecFloat.Binary.add f2 ll m = l) :
    Fin64 h ∧ Fin64 l ∧
      |val h + val l - (val s0 + val ll + Real.logb 2 (1 + w))| ≤ 1 / 2 ^ 48 ∧
      |val h - val s0| ≤ 1 / 64 ∧ |val l| ≤ 1 / 64 ∧
      (val wh = 0 → val zl = 0 → val h = val s0 ∧ val l = val ll) := by
  set x := val wh with hxd
  have hx : |x| ≤ 1 / 128 := by
    have := abs_sub_abs_le_abs_sub x w; linarith only [this, hwh, hw]
  have hc1 : |val c1| ≤ 1443 / 1000 := abs_le.2 ⟨by linarith only [hc1lo], hc1hi⟩
  -- `w1 = hi(wh, 27)`, `wd = wh - w1` exact
  obtain ⟨fw1, -, gw, hwl, hw1⟩ := hi_spec fwh (hwh0.imp_right (le_trans (by norm_num)))
    27 ⟨by norm_num, by norm_num⟩
  rw [dw1] at fw1 gw hwl hw1
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hwl
  have hwd : |x - val w1| ≤ 1 / 2 ^ 32 := by linarith only [hwl, hx]
  obtain ⟨fwd, vwd⟩ := subE m fwh fw1 (by linarith only [hwd]) gw
  rw [dwd] at fwd vwd
  have hw1' : |val w1| ≤ 1 / 128 := hw1.trans hx
  -- `th`, `t1`
  obtain ⟨fth, eth⟩ := mulA m fw1 fc1 (ex0 w1) hw1' (ex0 c1) hc1 (S := 1 / 64) (by norm_num)
    (by norm_num)
  rw [dth] at fth eth
  have hwd' : |val wd| ≤ 1 / 2 ^ 32 := by rw [vwd]; exact hwd
  obtain ⟨ft1, et1⟩ := mulA m fwd fc1 (ex0 wd) hwd' (ex0 c1) hc1 (S := 1 / 2 ^ 31) (by norm_num)
    (by norm_num)
  rw [dt1] at ft1 et1
  have pth : |val w1 * val c1| ≤ 1 / 128 * (1443 / 1000) := pm hw1' hc1
  have pt1 : |val wd * val c1| ≤ 1 / 2 ^ 32 * (1443 / 1000) := pm hwd' hc1
  have hth : |val th| ≤ 1 / 88 := by
    have := abs_sub_abs_le_abs_sub (val th) (val w1 * val c1); linarith only [this, eth, pth]
  have ht1 : |val t1| ≤ 1 / 2 ^ 31 := by
    have := abs_sub_abs_le_abs_sub (val t1) (val wd * val c1); linarith only [this, et1, pt1]
  -- `q`, `lo`
  obtain ⟨fq, eq⟩ := estrinM m fwh fC2 fC3 fC4 fC5 fC6 fC7 hx b2 b3 b4 b5 b6 b7 dw2 dm3 da1 dm5 da2 dm7
    da3 dn1 dbq dn2 dq
  set P := val C2 + x * (val C3 + x * (val C4 + x * (val C5 + x * (val C6 + x * val C7))))
    with hPd
  have hP : |P| ≤ 76 / 100 := by
    have hC : ∀ c ∈ [val C3, val C4, val C5, val C6, val C7], |c| ≤ 1 / 2 := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h | h <;> rw [h]
      exacts [b3, b4, b5, b6, b7]
    have hR := hornR_le hx _ hC
    simp only [hornR, mul_zero, add_zero] at hR
    have k1 := abs_add_le (val C2) (x * (val C3 + x * (val C4 + x * (val C5 + x * (val C6 +
      x * val C7)))))
    have k2 := pm hx hR
    linarith only [k1, k2, b2]
  obtain ⟨flo, elo, blo, zlo⟩ := loM m fwh fzl fcl f1h fq hx hzl bcl b1h eq hP dm0 dm df dg dg2 dm1
    db dlo
  -- `h`, `e = (s0 - h) + th`
  obtain ⟨fh, eh, -⟩ := addS m fs0 fth (S := 1101) (by
    have := abs_add_le (val s0) (val th); linarith only [this, hsb, hth]) (by norm_num)
  rw [dh] at fh eh
  have hsh : |val s0 - val h| ≤ 1 / 64 := by
    have k : val s0 - val h = -(val h - (val s0 + val th)) - val th := by ring
    rw [k]; have := abs_sub (-(val h - (val s0 + val th))) (val th)
    rw [abs_neg] at this; linarith only [this, eh, hth]
  obtain ⟨fd, ed, -⟩ := subS m fs0 fh hsh (by norm_num)
  rw [dd] at fd ed
  have hdt : |val d + val th| ≤ 1 / 2 ^ 40 := by
    have k : val d + val th = (val d - (val s0 - val h)) - (val h - (val s0 + val th)) := by ring
    rw [k]; have := abs_sub (val d - (val s0 - val h)) (val h - (val s0 + val th))
    linarith only [this, ed, eh]
  obtain ⟨fe, ee, be⟩ := addS m fd fth hdt (by norm_num)
  rw [de] at fe ee be
  -- `l = ((e + t1) + lo) + ll`
  have he1 : |val e + val t1| ≤ 1 / 2 ^ 30 := by
    have := abs_add_le (val e) (val t1); linarith only [this, be, ht1]
  obtain ⟨ff1, ef1, bf1⟩ := addS m fe ft1 he1 (by norm_num)
  rw [df1] at ff1 ef1 bf1
  have he2 : |val f1 + val lo| ≤ 1 / 2 ^ 11 := by
    have := abs_add_le (val f1) (val lo); linarith only [this, bf1, blo]
  obtain ⟨ff2, ef2, bf2⟩ := addS m ff1 flo he2 (by norm_num)
  rw [df2] at ff2 ef2 bf2
  have he3 : |val f2 + val ll| ≤ 1 / 2 ^ 10 := by
    have := abs_add_le (val f2) (val ll); linarith only [this, bf2, hll]
  obtain ⟨fl, el, bl⟩ := addS m ff2 fll he3 (by norm_num)
  rw [dl] at fl el bl
  refine ⟨fh, fl, ?_, by linarith only [hsh, abs_sub_comm (val h) (val s0)],
    by linarith only [bl], ?_⟩
  · -- the sum
    have hD := hornDiff (c1 := val C1h + val C1l) hx (hw.trans (by norm_num))
      (by have := abs_add_le (val C1h) (val C1l); linarith only [this, b1h, b1l]) b2 b3 b4 b5 b6 b7
    set Hx := x * (val C1h + val C1l + x * (val C2 + x * (val C3 + x * (val C4 + x * (val C5 +
      x * (val C6 + x * val C7)))))) with hHx
    set Hw := w * (val C1h + val C1l + w * (val C2 + w * (val C3 + w * (val C4 + w * (val C5 +
      w * (val C6 + w * val C7)))))) with hHw
    set K := val C1h - val c1 + val C1l with hKd
    have hHP : Hx = x * (val c1 + K) + x * x * P := by rw [hHx, hPd, hKd]; ring
    -- the remainder of `lo`
    have r1 : |x * (val cl - K)| ≤ 1 / 128 * (1 / 9007199254740992 * (1 / 2 ^ 21) + 1 / 2 ^ 200) := by
      refine pm hx ?_; unfold RE at rcl; linarith only [rcl, hK]
    have r2 : |val zl * val C1h| ≤ 1 / 2 ^ 58 * (1443 / 1000) := pm hzl b1h
    have r3 : |2 * x * val zl * P| ≤ 2 * (1 / 128) * (1 / 2 ^ 58) * (76 / 100) := by
      rw [show 2 * x * val zl * P = 2 * (x * val zl * P) by ring, abs_mul, abs_two]
      have := pm (pm hx hzl) hP
      linarith only [this]
    have k : val h + val l - (val s0 + val ll + Real.logb 2 (1 + w)) =
        (val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)) + (val f1 - (val e + val t1)) +
        (val e - (val d + val th)) + (val d - (val s0 - val h)) + (val t1 - val wd * val c1) +
        (val th - val w1 * val c1) +
        (val lo - (x * val cl + val zl * val C1h + x * (x + 2 * val zl) * P)) +
        (x * (val cl - K) + val zl * val C1h + 2 * x * val zl * P) + (Hx - Hw) +
        (Hw - Real.logb 2 (1 + w)) := by
      rw [hHP, vwd]; ring
    rw [k]
    have a1 := abs_add_le ((val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)) +
        (val f1 - (val e + val t1)) + (val e - (val d + val th)) + (val d - (val s0 - val h)) +
        (val t1 - val wd * val c1) + (val th - val w1 * val c1) +
        (val lo - (x * val cl + val zl * val C1h + x * (x + 2 * val zl) * P)) +
        (x * (val cl - K) + val zl * val C1h + 2 * x * val zl * P) + (Hx - Hw))
      (Hw - Real.logb 2 (1 + w))
    have a2 := abs_add_le ((val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)) +
        (val f1 - (val e + val t1)) + (val e - (val d + val th)) + (val d - (val s0 - val h)) +
        (val t1 - val wd * val c1) + (val th - val w1 * val c1) +
        (val lo - (x * val cl + val zl * val C1h + x * (x + 2 * val zl) * P)) +
        (x * (val cl - K) + val zl * val C1h + 2 * x * val zl * P)) (Hx - Hw)
    have a3 := abs_add_le ((val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)) +
        (val f1 - (val e + val t1)) + (val e - (val d + val th)) + (val d - (val s0 - val h)) +
        (val t1 - val wd * val c1) + (val th - val w1 * val c1) +
        (val lo - (x * val cl + val zl * val C1h + x * (x + 2 * val zl) * P)))
      (x * (val cl - K) + val zl * val C1h + 2 * x * val zl * P)
    have a4 := abs_add_le ((val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)) +
        (val f1 - (val e + val t1)) + (val e - (val d + val th)) + (val d - (val s0 - val h)) +
        (val t1 - val wd * val c1) + (val th - val w1 * val c1))
      (val lo - (x * val cl + val zl * val C1h + x * (x + 2 * val zl) * P))
    have a5 := abs_add_le ((val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)) +
        (val f1 - (val e + val t1)) + (val e - (val d + val th)) + (val d - (val s0 - val h)) +
        (val t1 - val wd * val c1)) (val th - val w1 * val c1)
    have a6 := abs_add_le ((val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)) +
        (val f1 - (val e + val t1)) + (val e - (val d + val th)) + (val d - (val s0 - val h)))
      (val t1 - val wd * val c1)
    have a7 := abs_add_le ((val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)) +
        (val f1 - (val e + val t1)) + (val e - (val d + val th))) (val d - (val s0 - val h))
    have a8 := abs_add_le ((val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)) +
        (val f1 - (val e + val t1))) (val e - (val d + val th))
    have a9 := abs_add_le ((val l - (val f2 + val ll)) + (val f2 - (val f1 + val lo)))
      (val f1 - (val e + val t1))
    have a10 := abs_add_le (val l - (val f2 + val ll)) (val f2 - (val f1 + val lo))
    have a11 := abs_add_le (x * (val cl - K) + val zl * val C1h) (2 * x * val zl * P)
    have a12 := abs_add_le (x * (val cl - K)) (val zl * val C1h)
    linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, r1, r2, r3, hD, hA, hwh,
      hw, el, ef2, ef1, ee, ed, et1, eth, elo]
  · -- `wh = zl = 0`
    intro hx0 hy0
    replace hx0 : val wh = 0 := hx0
    have g0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
    have b1023 : ∀ {t : ℝ}, |t| ≤ 2 ^ 64 → |t| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
    have vw1 : val w1 = 0 := by
      have := hw1; rw [hx0, abs_zero] at this; exact abs_nonpos_iff.1 this
    have vth : val th = 0 := by
      rw [← dth, (mulM_spec m fw1 fc1 (b1023 (by linarith only [pth]))).2, vw1, zero_mul, g0]
    have vt1 : val t1 = 0 := by
      rw [← dt1, (mulM_spec m fwd fc1 (b1023 (by linarith only [pt1]))).2, vwd, hx0, vw1,
        sub_zero, zero_mul, g0]
    have vh : val h = val s0 := by
      rw [← dh, (addM_spec m fs0 fth (b1023 (by rw [vth, add_zero]; linarith only [hsb]))).2,
        vth, add_zero, roundAtM_of_onGrid m (onGrid_val fs0)]
    have vd : val d = 0 := by
      rw [← dd, (subM_spec m fs0 fh (b1023 (by rw [vh, sub_self]; norm_num))).2, vh, sub_self, g0]
    have ve : val e = 0 := by
      rw [← de, (addM_spec m fd fth (b1023 (by rw [vd, vth]; norm_num))).2, vd, vth, add_zero, g0]
    have vf1 : val f1 = 0 := by
      rw [← df1, (addM_spec m fe ft1 (b1023 (by rw [ve, vt1]; norm_num))).2, ve, vt1, add_zero, g0]
    have vlo := zlo hx0 hy0
    have vf2 : val f2 = 0 := by
      rw [← df2, (addM_spec m ff1 flo (b1023 (by rw [vf1, vlo]; norm_num))).2, vf1, vlo, add_zero,
        g0]
    refine ⟨vh, ?_⟩
    rw [← dl, (addM_spec m ff2 fll (b1023 (by rw [vf2, zero_add]; linarith only [hll]))).2, vf2,
      zero_add, roundAtM_of_onGrid m (onGrid_val fll)]

end Mathri.Asinh
