/-
Parts of the body of the binary64 `log2` kernel with FMA in any rounding mode: Estrin's scheme for
the polynomial after `C1` with an FMA at each step (`estrinFmaM`, within `2^-50`) and the low part
`lo` with two FMAs (`loFmaM`, within `2^-60`), as `Mathri.Asinh.estrinM` and `Mathri.Asinh.loM`
have them without FMA:

    a3 = fma(wh, C7, C6),  a2 = fma(wh, C5, C4),  a1 = fma(wh, C3, C2),  w2 = wh·wh
    q  = fma(w2, fma(w2, a3, a2), a1)
    lo = fma(wh·(wh + (zl + zl)), q, fma(wh, cl, zl·C1h))

`fmaA`: one FMA on approximations, one rounding of at most `2^-52` relatively.
-/
module

public import Mathri.Asinh.F32.AnyMode.Poly
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- An FMA in the mode `m` up to `2^1023`: finite, the rounding in `m` of `a·b + c`. -/
theorem fmaM_spec (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (fma64M m a b c) ∧
      val (fma64M m a b c) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal fma64M
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

/-- **One FMA on approximations** in the mode `m`. -/
private theorem fmaA (m : Mode) {a b c : Binary64} {A B C ea eb ec MA MB S : ℝ}
    (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) (ha : |val a - A| ≤ ea) (hA : |A| ≤ MA)
    (hb : |val b - B| ≤ eb) (hB : |B| ≤ MB) (hc : |val c - C| ≤ ec)
    (hS : (MA + ea) * (MB + eb) + (|C| + ec) ≤ S) (h64 : S ≤ 2 ^ 1000) :
    Fin64 (fma64M m a b c) ∧
      |val (fma64M m a b c) - (A * B + C)| ≤
        ea * (MB + eb) + MA * eb + ec + S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 : |val a| ≤ MA + ea := by
    have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, ha, hA]
  have h2 : |val b| ≤ MB + eb := by
    have := abs_sub_abs_le_abs_sub (val b) B; linarith only [this, hb, hB]
  have h3 : |val c| ≤ |C| + ec := by
    have := abs_sub_abs_le_abs_sub (val c) C; linarith only [this, hc]
  have hp := pm h1 h2
  have hs : |val a * val b + val c| ≤ S := by
    have := abs_add_le (val a * val b) (val c); linarith only [this, hp, h3, hS]
  obtain ⟨f, v⟩ := fmaM_spec m fa fb fc (hs.trans (h64.trans (by norm_num)))
  refine ⟨f, ?_⟩
  have e := roundAtM_err m (val a * val b + val c)
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu, ← v] at e
  have p1 : |(val a - A) * val b| ≤ ea * (MB + eb) := pm ha h2
  have p2 : |A * (val b - B)| ≤ MA * eb := pm hA hb
  have k : val (fma64M m a b c) - (A * B + C) =
      (val (fma64M m a b c) - (val a * val b + val c)) +
        ((val a - A) * val b + A * (val b - B)) + (val c - C) := by ring
  rw [k]
  have k1 := abs_add_le ((val (fma64M m a b c) - (val a * val b + val c)) +
    ((val a - A) * val b + A * (val b - B))) (val c - C)
  have k2 := abs_add_le (val (fma64M m a b c) - (val a * val b + val c))
    ((val a - A) * val b + A * (val b - B))
  have k3 := abs_add_le ((val a - A) * val b) (A * (val b - B))
  have hS' : 1 / 2 ^ 52 * |val a * val b + val c| ≤ S / 2 ^ 52 := by linarith only [hs]
  linarith only [k1, k2, k3, e, hS', hη, p1, p2, hc]

/-- **Estrin's scheme with FMA in any mode**: `q` within `2^-50` of the polynomial after `C1`. -/
theorem estrinFmaM (m : Mode) {wh C2 C3 C4 C5 C6 C7 w2 a1 a2 a3 bq q : Binary64}
    (fwh : Fin64 wh) (f2 : Fin64 C2) (f3 : Fin64 C3) (f4 : Fin64 C4) (f5 : Fin64 C5)
    (f6 : Fin64 C6) (f7 : Fin64 C7) (hw : |val wh| ≤ 1 / 128)
    (b2 : |val C2| ≤ 3 / 4) (b3 : |val C3| ≤ 1 / 2) (b4 : |val C4| ≤ 1 / 2)
    (b5 : |val C5| ≤ 1 / 2) (b6 : |val C6| ≤ 1 / 2) (b7 : |val C7| ≤ 1 / 2)
    (dw2 : ExecFloat.Binary.mul wh wh m = w2) (da1 : fma64M m wh C3 C2 = a1)
    (da2 : fma64M m wh C5 C4 = a2) (da3 : fma64M m wh C7 C6 = a3)
    (dbq : fma64M m w2 a3 a2 = bq) (dq : fma64M m w2 bq a1 = q) :
    Fin64 q ∧ |val q - (val C2 + val wh * (val C3 + val wh * (val C4 + val wh * (val C5 +
      val wh * (val C6 + val wh * val C7)))))| ≤ 1 / 2 ^ 50 := by
  set x := val wh
  have hxx : |x * x| ≤ 1 / 128 * (1 / 128) := pm hw hw
  obtain ⟨fw2, ew2⟩ := mulA m fwh fwh (ex0 wh) hw (ex0 wh) hw (S := 1 / 2 ^ 14) (by norm_num)
    (by norm_num)
  rw [dw2] at fw2 ew2
  -- `a3 = fma(wh, C7, C6)`, `a2`, `a1`
  obtain ⟨fa3, ea3⟩ := fmaA m fwh f7 f6 (ex0 wh) hw (ex0 C7) b7 (ex0 C6) (S := 1) (by
    norm_num at b6 ⊢; linarith only [b6]) (by norm_num)
  rw [da3] at fa3 ea3
  have h7 : |x * val C7| ≤ 1 / 128 * (1 / 2) := pm hw b7
  have hA3 : |x * val C7 + val C6| ≤ 1 / 2 + 1 / 256 := by
    have := abs_add_le (x * val C7) (val C6); linarith only [this, h7, b6]
  obtain ⟨fa2, ea2⟩ := fmaA m fwh f5 f4 (ex0 wh) hw (ex0 C5) b5 (ex0 C4) (S := 1) (by
    norm_num at b4 ⊢; linarith only [b4]) (by norm_num)
  rw [da2] at fa2 ea2
  have h5 : |x * val C5| ≤ 1 / 128 * (1 / 2) := pm hw b5
  have hA2 : |x * val C5 + val C4| ≤ 1 / 2 + 1 / 256 := by
    have := abs_add_le (x * val C5) (val C4); linarith only [this, h5, b4]
  obtain ⟨fa1, ea1⟩ := fmaA m fwh f3 f2 (ex0 wh) hw (ex0 C3) b3 (ex0 C2) (S := 1) (by
    norm_num at b2 ⊢; linarith only [b2]) (by norm_num)
  rw [da1] at fa1 ea1
  have h3 : |x * val C3| ≤ 1 / 128 * (1 / 2) := pm hw b3
  have hA1 : |x * val C3 + val C2| ≤ 3 / 4 + 1 / 256 := by
    have := abs_add_le (x * val C3) (val C2); linarith only [this, h3, b2]
  -- `bq = fma(w2, a3, a2)`
  obtain ⟨fbq, ebq⟩ := fmaA m fw2 fa3 fa2 ew2 hxx ea3 hA3 ea2 (S := 1) (by
    norm_num at hA2 ⊢; linarith only [hA2]) (by norm_num)
  rw [dbq] at fbq ebq
  have hN1 : |x * x * (x * val C7 + val C6)| ≤ 1 / 128 * (1 / 128) * (1 / 2 + 1 / 256) :=
    pm hxx hA3
  have hBQ : |x * x * (x * val C7 + val C6) + (x * val C5 + val C4)| ≤ 52 / 100 := by
    have := abs_add_le (x * x * (x * val C7 + val C6)) (x * val C5 + val C4)
    norm_num at hN1 hA2 this ⊢; linarith only [this, hN1, hA2]
  -- `q = fma(w2, bq, a1)`
  obtain ⟨fq, eq⟩ := fmaA m fw2 fbq fa1 ew2 hxx ebq hBQ ea1 (S := 1) (by
    norm_num at hA1 ⊢; linarith only [hA1]) (by norm_num)
  rw [dq] at fq eq
  refine ⟨fq, ?_⟩
  rw [show val C2 + x * (val C3 + x * (val C4 + x * (val C5 + x * (val C6 + x * val C7)))) =
    x * x * (x * x * (x * val C7 + val C6) + (x * val C5 + val C4)) + (x * val C3 + val C2) by
    ring]
  norm_num at eq ⊢
  linarith only [eq]

set_option maxRecDepth 4000 in
/-- **`lo` with FMA in any mode**: within `2^-60` of `wh·cl + zl·C1h + wh·(wh + 2zl)·P`. -/
theorem loFmaM (m : Mode) {wh zl cl C1h q mm f g g2 m1 lo : Binary64} {P : ℝ}
    (fwh : Fin64 wh) (fzl : Fin64 zl) (fcl : Fin64 cl) (f1h : Fin64 C1h) (fq : Fin64 q)
    (hw : |val wh| ≤ 1 / 128) (hzl : |val zl| ≤ 1 / 2 ^ 58) (hcl : |val cl| ≤ 1 / 2 ^ 20)
    (h1h : |val C1h| ≤ 1443 / 1000) (hq : |val q - P| ≤ 1 / 2 ^ 50) (hP : |P| ≤ 76 / 100)
    (dm : ExecFloat.Binary.mul zl C1h m = mm) (df : fma64M m wh cl mm = f)
    (dg : ExecFloat.Binary.add zl zl m = g)
    (dg2 : ExecFloat.Binary.add wh g m = g2) (dm1 : ExecFloat.Binary.mul wh g2 m = m1)
    (dlo : fma64M m m1 q f = lo) :
    Fin64 lo ∧
      |val lo - (val wh * val cl + val zl * val C1h + val wh * (val wh + 2 * val zl) * P)| ≤
        1 / 2 ^ 60 ∧ |val lo| ≤ 1 / 2 ^ 12 ∧
      (val wh = 0 → val zl = 0 → val lo = 0) := by
  set x := val wh
  set y := val zl
  obtain ⟨fm, em⟩ := mulA m fzl f1h (ex0 zl) hzl (ex0 C1h) h1h (S := 1 / 2 ^ 57) (by norm_num)
    (by norm_num)
  rw [dm] at fm em
  have p0 : |x * val cl| ≤ 1 / 128 * (1 / 2 ^ 20) := pm hw hcl
  have p1 : |y * val C1h| ≤ 1 / 2 ^ 58 * (1443 / 1000) := pm hzl h1h
  obtain ⟨ff, ef⟩ := fmaA m fwh fcl fm (ex0 wh) hw (ex0 cl) hcl em (S := 1 / 2 ^ 26) (by
    norm_num at p1 ⊢; linarith only [p1]) (by norm_num)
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
  have hF : |x * val cl + y * val C1h| ≤ 1 / 2 ^ 26 := by
    have := abs_add_le (x * val cl) (y * val C1h)
    linarith only [this, p0, p1]
  obtain ⟨flo, elo⟩ := fmaA m fm1 fq ff em1 hM1 hq hP ef (S := 1 / 2 ^ 12) (by
    norm_num at hF ⊢; linarith only [hF]) (by norm_num)
  rw [dlo] at flo elo
  have hBB : |x * (x + (y + y)) * P| ≤ 1 / 2 ^ 13 := by
    have := pm hM1 hP; norm_num at this ⊢; linarith only [this]
  have e2 : x * val cl + y * val C1h + x * (x + 2 * y) * P =
      x * (x + (y + y)) * P + (x * val cl + y * val C1h) := by ring
  rw [e2]
  have elo' : |val lo - (x * (x + (y + y)) * P + (x * val cl + y * val C1h))| ≤ 1 / 2 ^ 60 := by
    norm_num at elo ⊢; linarith only [elo]
  have b1023 : ∀ {t : ℝ}, |t| ≤ 1 → |t| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  refine ⟨flo, elo', ?_, ?_⟩
  · have k1 := abs_sub_abs_le_abs_sub (val lo) (x * (x + (y + y)) * P + (x * val cl + y * val C1h))
    have k2 := abs_add_le (x * (x + (y + y)) * P) (x * val cl + y * val C1h)
    linarith only [k1, k2, elo', hF, hBB]
  · intro hx0 hy0
    have g0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
    have vm : val mm = 0 := by
      rw [← dm, (mulM_spec m fzl f1h (b1023 (by linarith only [p1]))).2]
      rw [show val zl = y from rfl, hy0, zero_mul, g0]
    have vf : val f = 0 := by
      have hz : |val wh * val cl + val mm| ≤ 1 := by
        rw [vm, show val wh = x from rfl, hx0]; norm_num
      rw [← df, (fmaM_spec m fwh fcl fm (b1023 hz)).2, vm, show val wh = x from rfl, hx0,
        zero_mul, add_zero, g0]
    have vg : val g = 0 := by
      rw [← dg, (addM_spec m fzl fzl (b1023 (by rw [show val zl = y from rfl, hy0]; norm_num))).2]
      rw [show val zl = y from rfl, hy0, add_zero, g0]
    have vg2 : val g2 = 0 := by
      have hz : |val wh + val g| ≤ 1 := by rw [vg, show val wh = x from rfl, hx0]; norm_num
      rw [← dg2, (addM_spec m fwh fg (b1023 hz)).2]
      rw [vg, show val wh = x from rfl, hx0, add_zero, g0]
    have vm1 : val m1 = 0 := by
      rw [← dm1, (mulM_spec m fwh fg2 (b1023 (by rw [vg2]; norm_num))).2, vg2, mul_zero, g0]
    rw [← dlo, (fmaM_spec m fm1 fq ff (b1023 (by rw [vm1, vf]; norm_num))).2, vm1, vf, zero_mul,
      add_zero, g0]

end Mathri.Asinh
