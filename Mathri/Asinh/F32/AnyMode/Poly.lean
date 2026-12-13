/-
Parts of the body of the FMA-free binary64 `log2` kernel in any rounding mode: Estrin's scheme for
the polynomial after `C1` (`estrinM`, within `2^-50`) and the low part `lo` (`loM`, within
`2^-60`). Every step is bounded by one rounding of at most `2^-52` relatively
(`Mathri.Asinh.addA`, `mulA`).
-/
module

public import Mathri.Asinh.F32.AnyMode.Red
public import Mathri.Log2.F64.P0.NoFma.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **Estrin's scheme in any mode**: `q` within `2^-50` of the polynomial after `C1`. -/
theorem estrinM (m : Mode) {wh C2 C3 C4 C5 C6 C7 w2 m3 a1 m5 a2 m7 a3 n1 bq n2 q : Binary64}
    (fwh : Fin64 wh) (f2 : Fin64 C2) (f3 : Fin64 C3) (f4 : Fin64 C4) (f5 : Fin64 C5)
    (f6 : Fin64 C6) (f7 : Fin64 C7) (hw : |val wh| ≤ 1 / 128)
    (b2 : |val C2| ≤ 3 / 4) (b3 : |val C3| ≤ 1 / 2) (b4 : |val C4| ≤ 1 / 2)
    (b5 : |val C5| ≤ 1 / 2) (b6 : |val C6| ≤ 1 / 2) (b7 : |val C7| ≤ 1 / 2)
    (dw2 : ExecFloat.Binary.mul wh wh m = w2) (dm3 : ExecFloat.Binary.mul wh C3 m = m3)
    (da1 : ExecFloat.Binary.add m3 C2 m = a1)
    (dm5 : ExecFloat.Binary.mul wh C5 m = m5) (da2 : ExecFloat.Binary.add m5 C4 m = a2)
    (dm7 : ExecFloat.Binary.mul wh C7 m = m7) (da3 : ExecFloat.Binary.add m7 C6 m = a3)
    (dn1 : ExecFloat.Binary.mul w2 a3 m = n1) (dbq : ExecFloat.Binary.add n1 a2 m = bq)
    (dn2 : ExecFloat.Binary.mul w2 bq m = n2) (dq : ExecFloat.Binary.add n2 a1 m = q) :
    Fin64 q ∧ |val q - (val C2 + val wh * (val C3 + val wh * (val C4 + val wh * (val C5 +
      val wh * (val C6 + val wh * val C7)))))| ≤ 1 / 2 ^ 50 := by
  set x := val wh
  have hxx : |x * x| ≤ 1 / 128 * (1 / 128) := pm hw hw
  obtain ⟨fw2, ew2⟩ := mulA m fwh fwh (ex0 wh) hw (ex0 wh) hw (S := 1 / 2 ^ 14) (by norm_num)
    (by norm_num)
  rw [dw2] at fw2 ew2
  -- `a3 = wh·C7 + C6`
  obtain ⟨fm7, em7⟩ := mulA m fwh f7 (ex0 wh) hw (ex0 C7) b7 (S := 1 / 2 ^ 8) (by norm_num)
    (by norm_num)
  rw [dm7] at fm7 em7
  have h7 : |x * val C7| ≤ 1 / 128 * (1 / 2) := pm hw b7
  obtain ⟨fa3, ea3⟩ := addA m fm7 f6 em7 (ex0 C6) (S := 1) (by
    norm_num at h7 b6 ⊢; linarith only [h7, b6]) (by norm_num)
  rw [da3] at fa3 ea3
  have hA3 : |x * val C7 + val C6| ≤ 1 / 2 + 1 / 256 := by
    have := abs_add_le (x * val C7) (val C6); linarith only [this, h7, b6]
  obtain ⟨fn1, en1⟩ := mulA m fw2 fa3 ew2 hxx ea3 hA3 (S := 1 / 2 ^ 13) (by norm_num)
    (by norm_num)
  rw [dn1] at fn1 en1
  -- `a2 = wh·C5 + C4`
  obtain ⟨fm5, em5⟩ := mulA m fwh f5 (ex0 wh) hw (ex0 C5) b5 (S := 1 / 2 ^ 8) (by norm_num)
    (by norm_num)
  rw [dm5] at fm5 em5
  have h5 : |x * val C5| ≤ 1 / 128 * (1 / 2) := pm hw b5
  obtain ⟨fa2, ea2⟩ := addA m fm5 f4 em5 (ex0 C4) (S := 1) (by
    norm_num at h5 b4 ⊢; linarith only [h5, b4]) (by norm_num)
  rw [da2] at fa2 ea2
  have hA2 : |x * val C5 + val C4| ≤ 1 / 2 + 1 / 256 := by
    have := abs_add_le (x * val C5) (val C4); linarith only [this, h5, b4]
  -- `bq = n1 + a2`
  have hN1 : |x * x * (x * val C7 + val C6)| ≤ 1 / 128 * (1 / 128) * (1 / 2 + 1 / 256) :=
    pm hxx hA3
  obtain ⟨fbq, ebq⟩ := addA m fn1 fa2 en1 ea2 (S := 1) (by
    norm_num at hN1 hA2 ⊢; linarith only [hN1, hA2]) (by norm_num)
  rw [dbq] at fbq ebq
  have hBQ : |x * x * (x * val C7 + val C6) + (x * val C5 + val C4)| ≤ 52 / 100 := by
    have := abs_add_le (x * x * (x * val C7 + val C6)) (x * val C5 + val C4)
    norm_num at hN1 hA2 this ⊢; linarith only [this, hN1, hA2]
  obtain ⟨fn2, en2⟩ := mulA m fw2 fbq ew2 hxx ebq hBQ (S := 1 / 2 ^ 13) (by norm_num)
    (by norm_num)
  rw [dn2] at fn2 en2
  -- `a1 = wh·C3 + C2`
  obtain ⟨fm3, em3⟩ := mulA m fwh f3 (ex0 wh) hw (ex0 C3) b3 (S := 1 / 2 ^ 8) (by norm_num)
    (by norm_num)
  rw [dm3] at fm3 em3
  have h3 : |x * val C3| ≤ 1 / 128 * (1 / 2) := pm hw b3
  obtain ⟨fa1, ea1⟩ := addA m fm3 f2 em3 (ex0 C2) (S := 1) (by
    norm_num at h3 b2 ⊢; linarith only [h3, b2]) (by norm_num)
  rw [da1] at fa1 ea1
  have hA1 : |x * val C3 + val C2| ≤ 3 / 4 + 1 / 256 := by
    have := abs_add_le (x * val C3) (val C2); linarith only [this, h3, b2]
  have hN2 : |x * x * (x * x * (x * val C7 + val C6) + (x * val C5 + val C4))| ≤
      1 / 128 * (1 / 128) * (52 / 100) := pm hxx hBQ
  obtain ⟨fq, eq⟩ := addA m fn2 fa1 en2 ea1 (S := 1) (by
    norm_num at hN2 hA1 ⊢; linarith only [hN2, hA1]) (by norm_num)
  rw [dq] at fq eq
  refine ⟨fq, ?_⟩
  rw [show val C2 + x * (val C3 + x * (val C4 + x * (val C5 + x * (val C6 + x * val C7)))) =
    x * x * (x * x * (x * val C7 + val C6) + (x * val C5 + val C4)) + (x * val C3 + val C2) by
    ring]
  norm_num at eq ⊢
  linarith only [eq]

set_option maxRecDepth 4000 in
/-- **`lo` in any mode**: within `2^-60` of `wh·cl + zl·C1h + wh·(wh + 2zl)·P`. -/
theorem loM (m : Mode) {wh zl cl C1h q m0 mm f g g2 m1 b lo : Binary64} {P : ℝ}
    (fwh : Fin64 wh) (fzl : Fin64 zl) (fcl : Fin64 cl) (f1h : Fin64 C1h) (fq : Fin64 q)
    (hw : |val wh| ≤ 1 / 128) (hzl : |val zl| ≤ 1 / 2 ^ 58) (hcl : |val cl| ≤ 1 / 2 ^ 20)
    (h1h : |val C1h| ≤ 1443 / 1000) (hq : |val q - P| ≤ 1 / 2 ^ 50) (hP : |P| ≤ 76 / 100)
    (dm0 : ExecFloat.Binary.mul wh cl m = m0) (dm : ExecFloat.Binary.mul zl C1h m = mm)
    (df : ExecFloat.Binary.add m0 mm m = f) (dg : ExecFloat.Binary.add zl zl m = g)
    (dg2 : ExecFloat.Binary.add wh g m = g2) (dm1 : ExecFloat.Binary.mul wh g2 m = m1)
    (db : ExecFloat.Binary.mul m1 q m = b) (dlo : ExecFloat.Binary.add f b m = lo) :
    Fin64 lo ∧
      |val lo - (val wh * val cl + val zl * val C1h + val wh * (val wh + 2 * val zl) * P)| ≤
        1 / 2 ^ 60 ∧ |val lo| ≤ 1 / 2 ^ 12 ∧
      (val wh = 0 → val zl = 0 → val lo = 0) := by
  set x := val wh
  set y := val zl
  obtain ⟨fm0, em0⟩ := mulA m fwh fcl (ex0 wh) hw (ex0 cl) hcl (S := 1 / 2 ^ 27) (by norm_num)
    (by norm_num)
  rw [dm0] at fm0 em0
  obtain ⟨fm, em⟩ := mulA m fzl f1h (ex0 zl) hzl (ex0 C1h) h1h (S := 1 / 2 ^ 57) (by norm_num)
    (by norm_num)
  rw [dm] at fm em
  have p0 : |x * val cl| ≤ 1 / 128 * (1 / 2 ^ 20) := pm hw hcl
  have p1 : |y * val C1h| ≤ 1 / 2 ^ 58 * (1443 / 1000) := pm hzl h1h
  obtain ⟨ff, ef⟩ := addA m fm0 fm em0 em (S := 1 / 2 ^ 26) (by
    norm_num at p0 p1 ⊢; linarith only [p0, p1]) (by norm_num)
  rw [df] at ff ef
  obtain ⟨fg, eg⟩ := addA m fzl fzl (ex0 zl) (ex0 zl) (S := 1 / 2 ^ 57) (by
    norm_num at hzl ⊢; linarith only [hzl]) (by norm_num)
  rw [dg] at fg eg
  obtain ⟨fg2, eg2⟩ := addA m fwh fg (ex0 wh) eg (S := 1 / 2 ^ 6) (by
    have := abs_add_le y y
    norm_num at hzl hw this ⊢; linarith only [hzl, hw, this]) (by norm_num)
  rw [dg2] at fg2 eg2
  have hB : |x + (y + y)| ≤ 1 / 128 + 1 / 2 ^ 57 := by
    have k1 := abs_add_le x (y + y); have k2 := abs_add_le y y
    norm_num at hzl ⊢; linarith only [k1, k2, hw, hzl]
  obtain ⟨fm1, em1⟩ := mulA m fwh fg2 (ex0 wh) hw eg2 hB (S := 1 / 2 ^ 13) (by norm_num)
    (by norm_num)
  rw [dm1] at fm1 em1
  have hM1 : |x * (x + (y + y))| ≤ 1 / 128 * (1 / 128 + 1 / 2 ^ 57) := pm hw hB
  obtain ⟨fb, eb⟩ := mulA m fm1 fq em1 hM1 hq hP (S := 1 / 2 ^ 13) (by norm_num) (by norm_num)
  rw [db] at fb eb
  have hF : |x * val cl + y * val C1h| ≤ 1 / 2 ^ 26 := by
    have := abs_add_le (x * val cl) (y * val C1h)
    linarith only [this, p0, p1]
  have hBB : |x * (x + (y + y)) * P| ≤ 1 / 2 ^ 13 := by
    have := pm hM1 hP; norm_num at this ⊢; linarith only [this]
  obtain ⟨flo, elo⟩ := addA m ff fb ef eb (S := 1 / 2 ^ 12) (by
    norm_num at hF hBB ⊢; linarith only [hF, hBB]) (by norm_num)
  rw [dlo] at flo elo
  have e2 : x * val cl + y * val C1h + x * (x + 2 * y) * P =
      x * val cl + y * val C1h + x * (x + (y + y)) * P := by ring
  rw [e2]
  have elo' : |val lo - (x * val cl + y * val C1h + x * (x + (y + y)) * P)| ≤ 1 / 2 ^ 60 := by
    norm_num at elo ⊢; linarith only [elo]
  have b1023 : ∀ {t : ℝ}, |t| ≤ 1 → |t| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  refine ⟨flo, elo', ?_, ?_⟩
  · have k1 := abs_sub_abs_le_abs_sub (val lo) (x * val cl + y * val C1h + x * (x + (y + y)) * P)
    have k2 := abs_add_le (x * val cl + y * val C1h) (x * (x + (y + y)) * P)
    linarith only [k1, k2, elo', hF, hBB]
  · intro hx0 hy0
    have g0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
    have vm0 : val m0 = 0 := by
      rw [← dm0, (mulM_spec m fwh fcl (b1023 (by linarith only [p0]))).2]
      rw [show val wh = x from rfl, hx0, zero_mul, g0]
    have vm : val mm = 0 := by
      rw [← dm, (mulM_spec m fzl f1h (b1023 (by linarith only [p1]))).2]
      rw [show val zl = y from rfl, hy0, zero_mul, g0]
    have vf : val f = 0 := by
      rw [← df, (addM_spec m fm0 fm (b1023 (by rw [vm0, vm]; norm_num))).2, vm0, vm, add_zero, g0]
    have vg : val g = 0 := by
      rw [← dg, (addM_spec m fzl fzl (b1023 (by rw [show val zl = y from rfl, hy0]; norm_num))).2]
      rw [show val zl = y from rfl, hy0, add_zero, g0]
    have vg2 : val g2 = 0 := by
      rw [← dg2, (addM_spec m fwh fg (b1023 (by rw [vg, show val wh = x from rfl, hx0]; norm_num))).2]
      rw [vg, show val wh = x from rfl, hx0, add_zero, g0]
    have vm1 : val m1 = 0 := by
      rw [← dm1, (mulM_spec m fwh fg2 (b1023 (by rw [vg2]; norm_num))).2, vg2, mul_zero, g0]
    have vb : val b = 0 := by
      rw [← db, (mulM_spec m fm1 fq (b1023 (by rw [vm1]; norm_num))).2, vm1, zero_mul, g0]
    rw [← dlo, (addM_spec m ff fb (b1023 (by rw [vf, vb]; norm_num))).2, vf, vb, add_zero, g0]

end Mathri.Asinh
