/-
The binary32 rows (`Mathri.Erf.Row32`) as tiers of `erff` (docs/erff.md): the checks of a table
(`ErffRowOK`) give `ErfSpec32 _ p` with no axiom (`erffRow_spec`):

* a cell away from zero by `Mathri.Erf.cell32OK`;
* the row at zero, `-0, c1, -2^-100, c3` or `-0, c1`, relative to `|x|` down to the least subnormal
  (`cub0_spec`, `lin0_spec`); its first word gives `±0` at `±0`;
* from `|x| = 125/32` on `±1`, and NaN for NaN (`erffTail`).
-/
module

public import Mathri.Erf.F32.Row.Cell
public import Mathri.Erf.F32.Row.Fn
public import Mathri.Erf.Spec
public import Mathri.Real.Erf
import Mathri.Erf.F32.CR.Estrin.Row0
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.Real Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

/-! ## The cells -/

/-- The center of the cell `i`. -/
def cen32 (J i : ℕ) : ℚ := ((i : ℤ) - J : ℤ) / 16

/-- The check of a cell of `κ + σ·erf` for the scheme `t` on `n` words. -/
def row32OK (W : Row32) (t : Tr) (n : ℕ) (κ σ ρ : ℚ) (low : ℚ → ℚ → ℚ → ℚ) (i : ℕ) (C : CellC) : Bool :=
  tayOK (cen32 W.J i) (1 / 32) 10 60 C.S (1 / 2 ^ 40) &&
    cell32OK t κ σ ρ (low (cen32 W.J i)) (W.row n (BitVec.ofNat 32 i)) C (1 / 2 ^ 40) (1 / 32)

/-- **A cell**, on the reduced argument. -/
theorem row32_cell (f : Bool) {W : Row32} {t : Tr} {n : ℕ} {κ σ ρ : ℚ} {low : ℚ → ℚ → ℚ → ℚ}
    (ht : ∀ (h : ℝ) (ws : List ℕ), ws.length = n → t.real h (ws.map dq32) = pv (ws.map dq32) h)
    (hw : W.w = 4) (hJ : W.J ≤ 2 ^ 10) (hN : W.N ≤ 2 ^ 11) {x : Binary32} (hi : (magI 4 W.J x).toNat < W.N) {C : CellC}
    (hC : row32OK W t n κ σ ρ low (magI 4 W.J x).toNat C = true) :
    Fin32 (W.ker f t n x) ∧ ∃ a b : ℚ, a ≤ val x - cen32 W.J (magI 4 W.J x).toNat ∧
      val x - cen32 W.J (magI 4 W.J x).toNat ≤ b ∧
      |val (W.ker f t n x) - (κ + σ * erf (val x))| ≤ ρ * low (cen32 W.J (magI 4 W.J x).toNat) a b := by
  obtain ⟨-, -, -, hd, hf, hv⟩ := magic_red (Or.inr (Or.inl rfl)) hJ hN hi
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hC
  have hib : magI 4 W.J x = BitVec.ofNat 32 (magI 4 W.J x).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc : ((((magI 4 W.J x).toNat : ℤ) - W.J : ℤ) : ℝ) / 2 ^ 4 =
      (cen32 W.J (magI 4 W.J x).toNat : ℝ) := by
    unfold cen32; push_cast; norm_num
  rw [hc] at hd hv
  unfold Row32.ker
  rw [hw]
  rw [← hib] at h2
  obtain ⟨yf, a, b, ha, hb, hy⟩ := cell32OK_spec f (fun h => ht h _ (by simp [Row32.row])) h1 h2 hf
    (by rw [hv]; push_cast; exact hd.trans (by norm_num))
  rw [hv] at ha hb hy
  rw [add_sub_cancel] at hy
  exact ⟨yf, a, b, ha, hb, hy⟩

/-! ## The row at zero -/

/-- `-0` and `-2^-100`. -/
def wNZ32 : ℕ := 0x80000000
def wNT32 : ℕ := 0x8d800000

/-- The check of the row at zero. -/
def zero32OK (c1 c3 : ℕ) (N n m : ℕ) : Bool :=
  isFinW32 c1 && isFinW32 c3 && decide (0 < m) && decide (1128 / 1000 ≤ dq32 c1) &&
    decide (dq32 c1 ≤ 112838 / 100000) && decide (|dq32 c3| ≤ 1 / 2) &&
    decide (erfSmallErr [dq32 c1, dq32 c3] (1 / 1024) N n m ≤ 103 / 100 / 2 ^ 24)

private theorem mul_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem erf_low {x Q e : ℝ} (hQ : 11275 / 10000 ≤ Q) (he : e ≤ 103 / 100 / 2 ^ 24)
    (h : |x * Q - erf x| ≤ e * |x|) : 1127 / 1000 * |x| ≤ |erf x| := by
  have h1 := abs_sub_abs_le_abs_sub (x * Q) (erf x)
  rw [abs_mul, abs_of_pos (by linarith only [hQ] : 0 < Q)] at h1
  have h2 := mul_le_mul_of_nonneg_left hQ (abs_nonneg x)
  have h3 := mul_le_mul_of_nonneg_right he (abs_nonneg x)
  linarith only [h1, h2, h3, h, abs_nonneg x]

/-- `4` ulps of `f` hold a relative error of `33/10·2^-24·X`, `|f| ≥ 1127/1000·X`, and `21/10·2^-150`. -/
private theorem four_ulp {f X d : ℝ} (hf : 1127 / 1000 * X ≤ |f|)
    (hd : d ≤ 33 / 10 * u * X + 21 / 10 * η) : d ≤ 4 * ulp f := by
  have u1 := ulp_ge f
  obtain ⟨c, hc, hu, -, -⟩ := ulp_spec f
  have u2 : (2 : ℝ) ^ (-149 : ℤ) ≤ ulp f := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  have hη : (2 : ℝ) ^ (-149 : ℤ) = 2 * η := by rw [η_eq]; norm_num
  have h24 : (2 : ℝ) ^ (-24 : ℤ) = u := by rw [u_eq]; norm_num
  rw [h24] at u1
  rw [hη] at u2
  have h1 := mul_le_mul_of_nonneg_left hf (by rw [u_eq]; norm_num : (0 : ℝ) ≤ u)
  have hη0 : 0 ≤ η := by rw [η_eq]; norm_num
  generalize ulp f = U at *
  generalize u = v at *
  generalize η = w at *
  linarith only [hd, u1, u2, h1, hη0]

set_option maxHeartbeats 400000 in
/-- **The row at zero, degree 3**: within `4` ulp. -/
theorem cub0_spec (f : Bool) {c1 c3 N n m : ℕ} (hok : zero32OK c1 c3 N n m = true) {h : Binary32} (hf : Fin32 h)
    (h0 : val h ≠ 0) (h1 : |val h| ≤ 1 / 32) :
    Fin32 (Tr.cub.flt32 f h [wNZ32, c1, wNT32, c3]) ∧
      |val (Tr.cub.flt32 f h [wNZ32, c1, wNT32, c3]) - erf (val h)| ≤ 4 * ulp (erf (val h)) := by
  simp only [zero32OK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨d1, d3⟩, hm⟩, b1⟩, b1'⟩, b3⟩, hE⟩ := hok
  obtain ⟨f1, v1⟩ := F32.of_decodes (decodes_dq32 d1)
  obtain ⟨f3, v3⟩ := F32.of_decodes (decodes_dq32 d3)
  obtain ⟨fz, vz⟩ := F32.of_decodes (w := wNZ32) (q := 0) (by decide +kernel)
  obtain ⟨ft, vt⟩ := F32.of_decodes (w := wNT32) (q := -1 / 2 ^ 100) (by decide +kernel)
  have b1r := (Rat.cast_le (K := ℝ)).2 b1
  have b1r' := (Rat.cast_le (K := ℝ)).2 b1'
  have b3r := (Rat.cast_le (K := ℝ)).2 b3
  have hEr := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at b1r b1r' b3r vz vt
  have key := erf_quot (N := N) (n := n) (qs := [dq32 c1, dq32 c3]) (W := 1 / 1024) hm h0 (by
    rw [← sq_abs]; push_cast
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num))
  change Fin32 (fmaF32 f h (fmaF32 f h (fmaF32 f h (f32w c3) (f32w wNT32))
      (f32w c1)) (f32w wNZ32)) ∧
    |val (fmaF32 f h (fmaF32 f h (fmaF32 f h (f32w c3) (f32w wNT32))
      (f32w c1)) (f32w wNZ32)) - _| ≤ _
  change Fin32 (f32w c1) at f1
  change Fin32 (f32w c3) at f3
  change Fin32 (f32w wNZ32) at fz
  change Fin32 (f32w wNT32) at ft
  change val (f32w c1) = _ at v1
  change val (f32w c3) = _ at v3
  change val (f32w wNZ32) = _ at vz
  change val (f32w wNT32) = _ at vt
  generalize f32w c1 = C1 at *
  generalize f32w c3 = C3 at *
  generalize f32w wNZ32 = Z at *
  generalize f32w wNT32 = T at *
  have x0 : 0 < |val h| := abs_pos.2 h0
  have hu := u_eq
  have hη : η ≤ 1 / 2 ^ 149 := by rw [η_eq]; norm_num
  have hη0 : 0 ≤ η := by rw [η_eq]; norm_num
  have hc : (4 : ℝ) ≤ 2 ^ 40 := by norm_num
  have p2 := mul_abs_le h1 h1
  -- `c3·h - 2^-100`
  have p3 := mul_abs_le (le_refl |val h|) (v3 ▸ b3r : |val C3| ≤ 1 / 2)
  have s3 : |val h * val C3 + val T| ≤ |val h| * (1 / 2) + 1 / 2 ^ 100 := by
    refine (abs_add_le _ _).trans (add_le_add p3 (le_of_eq ?_))
    rw [vt, abs_div]; norm_num
  obtain ⟨fa, pa, ep, ea⟩ := fmaF32_rn f hf f3 ft (p3.trans (by linarith only [h1, hc])) (by rw [vt]; norm_num)
  generalize fmaF32 f h C3 T = A at *
  rw [hu] at ea ep
  -- the product
  have a1 : |val A - val h * val C3| ≤ 1 / 2 ^ 98 + 11 / 10 * |val h| / 2 ^ 24 := by
    have hT : |val T| = 1 / 2 ^ 100 := by rw [vt, abs_div]; norm_num
    have k1 := abs_add_le (val A - (pa + val T)) (pa - val h * val C3)
    have k2 := abs_add_le (val A - (pa + val T) + (pa - val h * val C3)) (val T)
    rw [show val A - (pa + val T) + (pa - val h * val C3) + val T = val A - val h * val C3 by ring, hT] at k2
    have k3 := abs_add_le pa (val T)
    have k4 := abs_sub_abs_le_abs_sub pa (val h * val C3)
    rw [hT] at k3
    linarith only [k1, k2, k3, k4, ea, ep, p3, hη, x0, h1]
  have a2 : |val A| ≤ 1 / 60 := by
    have := abs_sub_abs_le_abs_sub (val A) (val h * val C3)
    linarith only [this, a1, p3, h1]
  -- `c1 + h·A`
  have p1 : |val C1| ≤ 112838 / 100000 := by rw [v1, abs_of_nonneg (by linarith only [b1r])]; exact b1r'
  have q1 := mul_abs_le (le_refl |val h|) a2
  have s1 : |val h * val A + val C1| ≤ 112891 / 100000 := by
    have := abs_add_le (val h * val A) (val C1)
    linarith only [this, q1, p1, h1]
  obtain ⟨fb, pb, eq, eb⟩ := fmaF32_rn f hf fa f1 (q1.trans (by linarith only [h1, hc]))
    (p1.trans (by norm_num))
  generalize fmaF32 f h A C1 = B at *
  rw [hu] at eb eq
  -- the sum within a rounding and a little of `h·A + C1`
  replace eb : |val B - (val h * val A + val C1)| ≤ 1 / 2 ^ 24 * |val h * val A + val C1| + 1 / 1000 / 2 ^ 24 := by
    have k1 := abs_add_le (val B - (pb + val C1)) (pb - val h * val A)
    rw [show val B - (pb + val C1) + (pb - val h * val A) = val B - (val h * val A + val C1) by ring] at k1
    have k2 := abs_add_le (pb - val h * val A) (val h * val A + val C1)
    rw [show pb - val h * val A + (val h * val A + val C1) = pb + val C1 by ring] at k2
    linarith only [k1, k2, eb, eq, q1, h1, hη, show (1 : ℝ) / 2 ^ 149 ≤ 1 / 10 ^ 6 / 2 ^ 24 by norm_num]
  have hB : |val B - (val C1 + val h * val h * val C3)| ≤ 1132 / 1000 / 2 ^ 24 := by
    have q2 := mul_abs_le (le_refl |val h|) a1
    have t := abs_add_le (val B - (val h * val A + val C1)) (val h * (val A - val h * val C3))
    rw [show val B - (val h * val A + val C1) + val h * (val A - val h * val C3) =
      val B - (val C1 + val h * val h * val C3) by ring] at t
    have h2 := mul_le_mul_of_nonneg_left h1 x0.le
    linarith only [t, q2, eb, s1, h1, h2, x0, hη, show (1 : ℝ) / 32 * (11 / 10 * (1 / 32) / 2 ^ 24) + 1 / 32 * (1 / 2 ^ 98) +
      1 / 2 ^ 149 ≤ 2 / 1000 / 2 ^ 24 by norm_num]
  have hB2 : |val B| ≤ 113 / 100 := by
    have t := abs_sub_abs_le_abs_sub (val B) (val h * val A + val C1)
    linarith only [t, eb, s1, hη, show (1 : ℝ) / 2 ^ 149 + 1 / 2 ^ 20 ≤ 1 / 10000 by norm_num]
  have q3 := mul_abs_le (le_refl |val h|) hB2
  obtain ⟨fy, ey⟩ := fmaF32_zero f hf fb fz (q3.trans (by linarith only [h1, hc])) vz
  refine ⟨fy, ?_⟩
  generalize fmaF32 f h B Z = Y at *
  have hq : pv [dq32 c1, dq32 c3] (val h ^ 2) = val C1 + val h * val h * val C3 := by
    simp only [pv_cons, pv_nil]; rw [v1, v3]; ring
  rw [hq] at key
  have hEr' : ((erfSmallErr [dq32 c1, dq32 c3] (1 / 1024) N n m : ℚ) : ℝ) ≤ 103 / 100 / 2 ^ 24 := by
    push_cast at hEr ⊢; exact hEr
  have hQ : 11275 / 10000 ≤ val C1 + val h * val h * val C3 := by
    have := (abs_le.1 (mul_abs_le p2 (v3 ▸ b3r : |val C3| ≤ 1 / 2))).1
    rw [v1] at *
    linarith only [this, b1r]
  refine four_ulp (erf_low hQ hEr' key) ?_
  have key' := key.trans (mul_le_mul_of_nonneg_right hEr' x0.le)
  have t1 := abs_sub_le (val Y) (val h * val B) (erf (val h))
  have t2 := abs_sub_le (val h * val B) (val h * (val C1 + val h * val h * val C3)) (erf (val h))
  have t3 := mul_abs_le (le_refl |val h|) hB
  rw [mul_sub] at t3
  rw [hu] at ey ⊢
  linarith only [t1, t2, t3, ey, q3, key', x0, hη0]

/-- **The row at zero, degree 1**: within `2^16` ulp. -/
theorem lin0_spec (f : Bool) {c1 c3 N n m : ℕ} (hok : zero32OK c1 c3 N n m = true) {h : Binary32} (hf : Fin32 h)
    (h0 : val h ≠ 0) (h1 : |val h| ≤ 1 / 32) :
    Fin32 (Tr.lin.flt32 f h [wNZ32, c1]) ∧
      |val (Tr.lin.flt32 f h [wNZ32, c1]) - erf (val h)| ≤ 2 ^ 16 * ulp (erf (val h)) := by
  simp only [zero32OK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨d1, d3⟩, hm⟩, b1⟩, b1'⟩, b3⟩, hE⟩ := hok
  obtain ⟨f1, v1⟩ := F32.of_decodes (decodes_dq32 d1)
  obtain ⟨fz, vz⟩ := F32.of_decodes (w := wNZ32) (q := 0) (by decide +kernel)
  have b1r := (Rat.cast_le (K := ℝ)).2 b1
  have b1r' := (Rat.cast_le (K := ℝ)).2 b1'
  have b3r := (Rat.cast_le (K := ℝ)).2 b3
  have hEr := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at b1r b1r' b3r vz
  have hw : val h ^ 2 ≤ 1 / 1024 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num)
  have key := erf_quot (N := N) (n := n) (qs := [dq32 c1, dq32 c3]) (W := 1 / 1024) hm h0
    (by push_cast; exact hw)
  change Fin32 (fmaF32 f h (f32w c1) (f32w wNZ32)) ∧
    |val (fmaF32 f h (f32w c1) (f32w wNZ32)) - _| ≤ _
  change Fin32 (f32w c1) at f1
  change Fin32 (f32w wNZ32) at fz
  change val (f32w c1) = _ at v1
  change val (f32w wNZ32) = _ at vz
  generalize f32w c1 = C1 at *
  generalize f32w wNZ32 = Z at *
  have x0 : 0 < |val h| := abs_pos.2 h0
  have hη0 : 0 ≤ η := by rw [η_eq]; norm_num
  have p1 := mul_abs_le (le_refl |val h|) (show |val C1| ≤ 112838 / 100000 by
    rw [v1, abs_of_nonneg (by linarith only [b1r])]; exact b1r')
  obtain ⟨fb, eb⟩ := fmaF32_zero f hf f1 fz (p1.trans (by linarith only [h1, show (4 : ℝ) ≤ 2 ^ 40 by norm_num])) vz
  refine ⟨fb, ?_⟩
  generalize fmaF32 f h C1 Z = B at *
  have hEr' : ((erfSmallErr [dq32 c1, dq32 c3] (1 / 1024) N n m : ℚ) : ℝ) ≤ 103 / 100 / 2 ^ 24 := by
    push_cast at hEr ⊢; exact hEr
  have hq : pv [dq32 c1, dq32 c3] (val h ^ 2) = val C1 + val h ^ 2 * dq32 c3 := by
    simp only [pv_cons, pv_nil]; rw [v1]; ring
  rw [hq] at key
  have hc : |val h ^ 2 * (dq32 c3 : ℝ)| ≤ 1 / 1024 * (1 / 2) :=
    mul_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact hw) b3r
  have hlow := erf_low (by rw [v1]; linarith only [(abs_le.1 hc).1, b1r]) hEr' key
  have key' := key.trans (mul_le_mul_of_nonneg_right hEr' x0.le)
  have hd : |val h * (val C1 + val h ^ 2 * dq32 c3) - val h * val C1| ≤ |val h| * (1 / 1024 * (1 / 2)) := by
    rw [show val h * (val C1 + val h ^ 2 * dq32 c3) - val h * val C1 = val h * (val h ^ 2 * dq32 c3) by ring]
    exact mul_abs_le le_rfl hc
  have t1 := abs_sub_le (val B) (val h * val C1) (erf (val h))
  have t2 := abs_sub_le (val h * val C1) (val h * (val C1 + val h ^ 2 * dq32 c3)) (erf (val h))
  rw [abs_sub_comm (val h * val C1) (val h * (val C1 + val h ^ 2 * dq32 c3))] at t2
  have u1 := ulp_ge (erf (val h))
  obtain ⟨c, hc', hu', -, -⟩ := ulp_spec (erf (val h))
  have u2 : (2 : ℝ) ^ (-149 : ℤ) ≤ ulp (erf (val h)) := by
    rw [hu']; exact zpow_le_zpow_right₀ (by norm_num) hc'
  have hη : (2 : ℝ) ^ (-149 : ℤ) = 2 * η := by rw [η_eq]; norm_num
  rw [u_eq] at eb
  rw [hη] at u2
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u1
  generalize ulp (erf (val h)) = U at *
  generalize η = w at *
  generalize |val B - erf (val h)| = d at *
  linarith only [t1, t2, eb, p1, key', hd, hlow, u1, u2, hη0, x0]

/-! ## From `125/32` on -/

private theorem rn_le {g z : ℝ} (hg : OnGrid g) (h : z ≤ g) : Model.roundAt fmt z ≤ g := by
  have := Model.roundAt_mono fmt h; rwa [roundAt_of_onGrid hg] at this

private theorem rn_ge {g z : ℝ} (hg : OnGrid g) (h : g ≤ z) : g ≤ Model.roundAt fmt z := by
  have := Model.roundAt_mono fmt h; rwa [roundAt_of_onGrid hg] at this

/-- **The cells cover** `|x| < 125/32`. -/
theorem magic_lt {x : Binary32} (hx : Fin32 x) (h : |val x| < 125 / 32) : (magI 4 62 x).toNat < 125 := by
  obtain ⟨fM, vM⟩ := F32.of_decodes (w := magW 4) (q := 786432) (by decide +kernel)
  change Fin32 (magM 4) at fM
  change val (magM 4) = _ at vM
  push_cast at vM
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have g : ∀ i : ℤ, |i| < 2 ^ 24 → OnGrid ((i : ℝ) / 16) := fun i hi => by
    have := onGrid_of_int i (-4) hi (by norm_num)
    rwa [show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num, ← div_eq_mul_one_div] at this
  have fs : Fin32 (magS 4 x) := add_fin hx fM (by
    rw [vM, two_127, abs_le]; constructor <;> linarith only [h1, h2])
  have vs : val (magS 4 x) = Model.roundAt fmt (val x + 786432) := by
    rw [← vM]; exact add_val fs
  have r1 : val (magS 4 x) ≤ 786432 + 62 / 16 := by
    by_contra hc
    push Not at hc
    have n1 := round_nearest (g 12582974 (by norm_num)) (val x + 786432)
    have n2 := round_nearest (g 12582975 (by norm_num)) (val x + 786432)
    rw [← vs] at n1 n2
    push_cast at n1 n2
    rcases lt_or_ge (val x) (62 / 16) with k | k
    · have := rn_le (g 12582974 (by norm_num)) (z := val x + 786432) (by push_cast; linarith only [k])
      rw [← vs] at this; push_cast at this; linarith only [this, hc]
    · rw [abs_of_nonpos (by linarith only [k] : 12582974 / 16 - (val x + 786432) ≤ 0)] at n1
      have hge : (786432 : ℝ) + 63 / 16 ≤ val (magS 4 x) := by
        obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fs) 19 (by
          rw [abs_of_pos (by linarith only [hc])]; norm_num; linarith only [hc])
        norm_num at hm
        rw [hm] at hc ⊢
        have : (12582974 : ℝ) < m := by linarith only [hc]
        have : 12582975 ≤ m := by exact_mod_cast this
        have : (12582975 : ℝ) ≤ m := by exact_mod_cast this
        linarith only [this]
      have := le_abs_self (val (magS 4 x) - (val x + 786432))
      linarith only [this, n1, hge, h2]
  have r2 : 786432 - 62 / 16 ≤ val (magS 4 x) := by
    by_contra hc
    push Not at hc
    have n1 := round_nearest (g 12582850 (by norm_num)) (val x + 786432)
    rw [← vs] at n1
    push_cast at n1
    rcases lt_or_ge (-(62 / 16)) (val x) with k | k
    · have := rn_ge (g 12582850 (by norm_num)) (z := val x + 786432) (by push_cast; linarith only [k])
      rw [← vs] at this; push_cast at this; linarith only [this, hc]
    · rw [abs_of_nonneg (by linarith only [k] : 0 ≤ 12582850 / 16 - (val x + 786432))] at n1
      have hge : val (magS 4 x) ≤ 786432 - 63 / 16 := by
        have hlo : (524288 : ℝ) ≤ val (magS 4 x) := by
          have := rn_ge (g 8388608 (by norm_num)) (z := val x + 786432) (by push_cast; linarith only [h1])
          rw [← vs] at this; push_cast at this; linarith only [this]
        obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fs) 19 (by
          rw [abs_of_pos (by linarith only [hlo])]; norm_num; linarith only [hlo])
        norm_num at hm
        rw [hm] at hc ⊢
        have : (m : ℝ) < 12582850 := by linarith only [hc]
        have : m ≤ 12582849 := by have : m < 12582850 := by exact_mod_cast this
                                  omega
        have : (m : ℝ) ≤ 12582849 := by exact_mod_cast this
        linarith only [this]
      have := neg_abs_le (val (magS 4 x) - (val x + 786432))
      linarith only [this, n1, hge, h1]
  -- the word
  have hw := bits32_lt (magS 4 x)
  have hp : 0 < val (magS 4 x) := by linarith only [r2]
  have hsg : ExecFloat.Binary.toNatBits (magS 4 x) < 2 ^ 31 := by
    by_contra hc
    exact absurd ((val_word_sign _ fs).2.1 (by omega)) (not_le.2 hp)
  have e1 : wordAbs32 (magW 4 - 62) = 786432 - 62 / 16 := by unfold wordAbs32 magW; norm_num
  have e2 : wordAbs32 (magW 4 + 62) = 786432 + 62 / 16 := by unfold wordAbs32 magW; norm_num
  have c1 := word_cmp32 fs (c := magW 4 - 62) (by unfold magW; norm_num)
  have c2 := word_cmp32 fs (c := magW 4 + 62) (by unfold magW; norm_num)
  rw [Nat.mod_eq_of_lt hsg, abs_of_pos hp] at c1 c2
  rw [e1] at c1
  rw [e2] at c2
  have w1 : magW 4 - 62 ≤ ExecFloat.Binary.toNatBits (magS 4 x) := by
    by_contra hc; have := c1.1 (not_le.1 hc); linarith only [this, r2]
  have w2 : ExecFloat.Binary.toNatBits (magS 4 x) ≤ magW 4 + 62 := by
    by_contra hc; have := c2.2.2 (not_le.1 hc); linarith only [this, r1]
  unfold magI
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold magW at w1 w2 ⊢
  omega

end Mathri.Erf
