/-
`L(u)` of the FMA-free `<f>_p2` (`Mathri.Asinh.a2nL`) within `2^-26·log(1 + u)` of `log(1 + u)`,
for `0 ≤ u ≤ 2^33` with `log(1 + u) ≥ 2^-13` (`a2nL_spec`), with no axiom.

With `X = 1 + u` and `s = RN32(RN(X))`, `|s - X| ≤ (2^-24 + 2^-48)·X`, so `D = (X - s)/s` is at most
`2^-23` and `log X = log s + log(1 + D)`, `|log(1 + D) - D| ≤ 2D²`. The kernel of `logf_p0` is
within `0.6·2^-26` of `log2 s` (`Mathri.Log2.l2nKer_spec`); `d = ((1 - s) + u)/s` is within `2^-51`
of `D`, and the other roundings are relative within `2^-53`. Everything absolute is at most
`2^-44.9`, below `2^-31.9·log X`.
-/
module

public import Mathri.Asinh.F32.P2.NoFma.Fn
public import Mathri.Log2.F32.P0.Fn
import Mathri.F64.Err
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.Real.Log2
import Mathri.Asinh.F32.Red
import Mathri.Log.F32.Spec
import Mathri.Asinh.F32.P2.KerReal

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `s = RN32(RN(X))` is within `(2^-24 + 2^-48)·X` of `X ≥ 1`. -/
private theorem a2n_s {X v s ε η : ℝ} (hε : ε = 1 / 2 ^ 53) (hη : η ≤ 1 / 2 ^ 200)
    (hX : 1 ≤ X) (hv : |v - X| ≤ ε * |X| + η) (hs : |s - v| ≤ 1 / 2 ^ 24 * |v| + 1 / 2 ^ 150) :
    |s - X| ≤ (1 / 2 ^ 24 + 1 / 2 ^ 48) * X := by
  rw [abs_of_nonneg (show (0 : ℝ) ≤ X by linarith only [hX])] at hv
  subst hε
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have hv0 : 0 ≤ v := by linarith only [v1, hX, hη]
  rw [abs_of_nonneg hv0] at hs
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  rw [abs_le]; constructor <;> linarith only [v1, v2, s1, s2, hX, hη]

/-- `D = (X - s)/s`: at most `2^-23`, and `log X = log s + log(1 + D)`. -/
private theorem a2n_D {X s : ℝ} (hX : 1 ≤ X) (hs : |s - X| ≤ (1 / 2 ^ 24 + 1 / 2 ^ 48) * X) :
    (1 - 1 / 2 ^ 23) * X ≤ s ∧ |(X - s) / s| ≤ 1 / 2 ^ 23 ∧
      Real.log X = Real.log s + Real.log (1 + (X - s) / s) := by
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hs0 : (1 - 1 / 2 ^ 23) * X ≤ s := by linarith only [s1, hX]
  have hsp : 0 < s := by linarith only [hs0, hX]
  refine ⟨hs0, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp, abs_le]
    constructor <;> linarith only [s1, s2, hs0, hX]
  · have e : 1 + (X - s) / s = X / s := by field_simp; ring
    rw [e, Real.log_div (by linarith only [hX]) hsp.ne']
    ring

/-- The product by `RN(log 2)`: `k` within `0.6·2^-26·|ℓ/Λ| + E` of `ℓ/Λ` (`ℓ = log s`,
`Λ = log 2`), times `L`, within `2^-54` of `Λ`. -/
private theorem a2n_kL {k ℓ L Λ E : ℝ} (hΛ1 : 6931 / 10000 < Λ) (hΛ2 : Λ < 6932 / 10000)
    (hL : |L - Λ| ≤ 1 / 2 ^ 54) (hE : 0 ≤ E)
    (hk : |k - ℓ / Λ| ≤ 6 / 10 / 2 ^ 26 * |ℓ / Λ| + E) :
    |k * L - ℓ| ≤ (6 / 10 / 2 ^ 26 + 1 / 2 ^ 52) * |ℓ| + E := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  set q := ℓ / Λ with hqd
  have hqΛ : q * Λ = ℓ := by rw [hqd]; field_simp
  have hqa : |q| * Λ = |ℓ| := by rw [← hqΛ, abs_mul, abs_of_pos hΛ0]
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  have hL0 : 0 < L := by linarith only [l1, hΛ1]
  have e : k * L - ℓ = (k - q) * L + q * (L - Λ) := by rw [← hqΛ]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hL0]
  have hq0 := abs_nonneg q
  have h1 : |k - q| * L ≤ (6 / 10 / 2 ^ 26 * |q| + E) * L :=
    mul_le_mul_of_nonneg_right hk hL0.le
  have h2 : |q| * |L - Λ| ≤ |q| * (1 / 2 ^ 54) := mul_le_mul_of_nonneg_left hL hq0
  have h3 : |q| * L ≤ |q| * Λ + |q| * (1 / 2 ^ 54) := by
    have := mul_le_mul_of_nonneg_left l2 hq0; linarith only [this]
  have h4 : |q| * (6931 / 10000) ≤ |ℓ| := by
    rw [← hqa]; exact mul_le_mul_of_nonneg_left hΛ1.le hq0
  have h5 : E * L ≤ E := by
    have := mul_le_mul_of_nonneg_left (show L ≤ 1 by linarith only [l2, hΛ2]) hE; linarith only [this]
  have e2 : (6 / 10 / 2 ^ 26 * |q| + E) * L = 6 / 10 / 2 ^ 26 * (|q| * L) + E * L := by ring
  rw [e2] at h1
  have h6 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 6 / 10 / 2 ^ 26)
  linarith only [h1, h2, h4, h5, h6, hqa, hq0]

/-- `d = ((1 - s) + u)/s`, each operation rounded, within `2^-51` of `D = (X - s)/s`. -/
private theorem a2n_d {X W s e1 e2 d ε η : ℝ} (hε : ε = 1 / 2 ^ 53)
    (hη : η ≤ 1 / 2 ^ 200) (hX : 1 ≤ X) (hXW : X = 1 + W)
    (hs : |s - X| ≤ (1 / 2 ^ 24 + 1 / 2 ^ 48) * X) (hs0 : (1 - 1 / 2 ^ 23) * X ≤ s)
    (he1 : |e1 - (1 - s)| ≤ ε * |1 - s| + η) (he2 : |e2 - (e1 + W)| ≤ ε * |e1 + W| + η)
    (hd : |d - e2 / s| ≤ ε * |e2 / s| + η) :
    |d - (X - s) / s| ≤ 1 / 2 ^ 51 := by
  subst hε
  have hsp : 0 < s := by linarith only [hs0, hX]
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have h1s : |1 - s| ≤ 1 + s := by
    rw [abs_le]; constructor <;> linarith only [hsp]
  have hE1 : |e1 - (1 - s)| ≤ 1 / 2 ^ 53 * (1 + s) + η := by
    have := mul_le_mul_of_nonneg_left h1s (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53); linarith only [this, he1]
  -- `e1 + W = (X - s) + (e1 - (1 - s))`
  have hsum : |e1 + W| ≤ (1 / 2 ^ 24 + 1 / 2 ^ 48) * X + (1 / 2 ^ 53 * (1 + s) + η) := by
    have e : e1 + W = (X - s) + (e1 - (1 - s)) := by rw [hXW]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : |X - s| ≤ (1 / 2 ^ 24 + 1 / 2 ^ 48) * X := by rw [abs_sub_comm]; exact hs
    linarith only [this, hE1]
  have hE2 : |e2 - (X - s)| ≤ 3 / 2 ^ 53 * X := by
    have e : e2 - (X - s) = (e2 - (e1 + W)) + (e1 - (1 - s)) := by rw [hXW]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [he2, hE1, this, s2, hX, hη]
  -- divide by `s ≥ (1 - 2^-23)·X`
  have hq : |e2 / s - (X - s) / s| ≤ 31 / 10 / 2 ^ 53 := by
    rw [← sub_div, abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
    linarith only [hE2, hs0, hX]
  have hD : |(X - s) / s| ≤ 1 / 2 ^ 23 := by
    rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp, abs_le]
    constructor <;> linarith only [s1, s2, hs0, hX]
  have hq2 : |e2 / s| ≤ 1 / 2 ^ 23 + 31 / 10 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (e2 / s) ((X - s) / s); linarith only [this, hq, hD]
  have e : d - (X - s) / s = (d - e2 / s) + (e2 / s - (X - s) / s) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_left hq2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [hd, hq, this, hη]

/-- The sum: `y = RN(p + d)`, `p = RN(k·L)`, against `log X = ℓ + log(1 + D)`. -/
private theorem a2n_sum {Lx ℓ D lD kL p d y ε η A : ℝ} (hε : ε = 1 / 2 ^ 53)
    (hη : η ≤ 1 / 2 ^ 200) (hLx : 1 / 2 ^ 13 ≤ Lx) (hLxe : Lx = ℓ + lD)
    (hD : |D| ≤ 1 / 2 ^ 23) (hlD : |lD - D| ≤ 1 / 2 ^ 45)
    (hA : A = (6 / 10 / 2 ^ 26 + 1 / 2 ^ 52) * |ℓ| + 8 * η) (hkL : |kL - ℓ| ≤ A)
    (hp : |p - kL| ≤ ε * |kL| + η) (hd : |d - D| ≤ 1 / 2 ^ 51)
    (hy : |y - (p + d)| ≤ ε * |p + d| + η) :
    |y - Lx| ≤ 1 / 2 ^ 26 * Lx := by
  subst hε hA
  -- `|ℓ| ≤ Lx + 2^-22`
  have hl : |ℓ| ≤ Lx + 1 / 2 ^ 22 := by
    have e : ℓ = Lx - lD := by rw [hLxe]; ring
    rw [e]; refine (abs_sub _ _).trans ?_
    have := abs_sub_abs_le_abs_sub lD D
    rw [abs_of_nonneg (by linarith only [hLx] : 0 ≤ Lx)]
    linarith only [this, hlD, hD]
  have hkLb : |kL| ≤ |ℓ| + ((6 / 10 / 2 ^ 26 + 1 / 2 ^ 52) * |ℓ| + 8 * η) := by
    have := abs_sub_abs_le_abs_sub kL ℓ; linarith only [this, hkL]
  have hpb : |p| ≤ 2 * |ℓ| + 1 := by
    have := abs_sub_abs_le_abs_sub p kL
    have h0 := abs_nonneg ℓ
    have h1 := abs_nonneg kL
    have h2 : 1 / 2 ^ 53 * |kL| ≤ |kL| := by linarith only [h1]
    linarith only [this, hp, hkLb, h0, h2, hη]
  have hdb : |d| ≤ 1 / 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub d D; linarith only [this, hd, hD]
  have hpd : |p + d| ≤ 2 * |ℓ| + 2 := by
    have := abs_add_le p d; linarith only [this, hpb, hdb]
  have e : y - Lx = (y - (p + d)) + (p - kL) + (kL - ℓ) + (d - D) + (D - lD) := by
    rw [hLxe]; ring
  rw [e]
  have h4 := abs_add4 (y - (p + d)) (p - kL) (kL - ℓ) (d - D)
  have h45 := abs_add_le ((y - (p + d)) + (p - kL) + (kL - ℓ) + (d - D)) (D - lD)
  have h5 : |D - lD| ≤ 1 / 2 ^ 45 := by rw [abs_sub_comm]; exact hlD
  have h0 := abs_nonneg ℓ
  have hk1 : 1 / 2 ^ 53 * |kL| ≤ 1 / 2 ^ 53 * (|ℓ| + ((6 / 10 / 2 ^ 26 + 1 / 2 ^ 52) * |ℓ| + 8 * η)) :=
    mul_le_mul_of_nonneg_left hkLb (by norm_num)
  have hy1 : 1 / 2 ^ 53 * |p + d| ≤ 1 / 2 ^ 53 * (2 * |ℓ| + 2) :=
    mul_le_mul_of_nonneg_left hpd (by norm_num)
  linarith only [h4, h45, hy, hp, hkL, hd, h5, hk1, hy1, hl, hLx, hη, h0]

/-- **`L(u)`** within `2^-26·log(1 + u)` of `log(1 + u)`. -/
theorem a2nL_spec {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {w : Binary64} (fw : Fin64 w)
    (hw0 : 0 ≤ val w) (hw1 : val w ≤ 2 ^ 33) (hL : 1 / 2 ^ 13 ≤ Real.log (1 + val w)) :
    Fin64 (a2nL W q1 q2 q3 w) ∧
      |val (a2nL W q1 q2 q3 w) - Real.log (1 + val w)| ≤ 1 / 2 ^ 26 * Real.log (1 + val w) := by
  unfold a2nL
  obtain ⟨f1, v1⟩ := wOne_spec
  obtain ⟨fL, hLn⟩ := Log.ln2w_spec
  have hη0 : (0 : ℝ) ≤ η := by unfold η; positivity
  have hη := η_le
  have hε : u = 1 / 2 ^ 53 := u_val
  set X := 1 + val w with hXd
  have hX1 : 1 ≤ X := by linarith only [hw0]
  -- `v = RN(1 + w)`
  obtain ⟨fv, ev, bv⟩ := rn_add f1 fw (A := 1) (B := 2 ^ 33) (by rw [v1, abs_one])
    (by rw [abs_of_nonneg hw0]; exact hw1) (by norm_num)
  rw [v1] at ev
  set v := f64w wOne + w with hvd
  -- `s = RN32(v)`
  obtain ⟨fs, vs⟩ := rnd_spec fv (bv.trans (by norm_num))
  have es := Mathri.F32.round_err (val v)
  rw [Mathri.F32.u_eq, Mathri.F32.η_eq, ← vs] at es
  set s := rndF v with hsd
  have hsX := a2n_s hε hη hX1 ev (by
    have : (1 : ℝ) / 1427247692705959881058285969449495136382746624 = 1 / 2 ^ 150 := by norm_num
    rw [show (1 : ℝ) / 16777216 = 1 / 2 ^ 24 by norm_num, this] at es; exact es)
  obtain ⟨hs0, hD, hlogX⟩ := a2n_D hX1 hsX
  have hsp : 0 < Mathri.F32.val s := by linarith only [hs0, hX1]
  obtain ⟨fsd, vsd⟩ := ext_spec fs
  set sd := extF s with hsdd
  have hsb : Mathri.F32.val s ≤ 2 ^ 34 := by
    obtain ⟨-, s2⟩ := abs_le.1 hsX; linarith only [s2, hw1]
  -- the kernel
  obtain ⟨fk, ek⟩ := l2nKer_spec htab hI fs hsp
  set k := l2nKerF W q1 q2 q3 s with hkd
  rw [show Real.logb 2 (Mathri.F32.val s) = Real.log (Mathri.F32.val s) / Real.log 2 from rfl] at ek
  have hkL := a2n_kL Mathri.Real.log2_gt Mathri.Real.log2_lt hLn (by linarith only [hη0]) ek
  have hlsb : |Real.log (Mathri.F32.val s)| ≤ 24 := by
    have h1 := Real.one_sub_inv_le_log_of_pos hsp
    have hs2 : 1 / 2 ≤ Mathri.F32.val s := by linarith only [hs0, hX1]
    have h1' : -1 ≤ 1 - (Mathri.F32.val s)⁻¹ := by
      have : (Mathri.F32.val s)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hsp (by norm_num)]; linarith only [hs2]
      linarith only [this]
    have h2 : Real.log (Mathri.F32.val s) ≤ Real.log (2 ^ 34) := Real.log_le_log hsp hsb
    rw [Real.log_pow] at h2
    have := Mathri.Real.log2_lt
    push_cast at h2
    rw [abs_le]; constructor <;> linarith only [h1, h1', h2, this]
  have hkb : |val k| ≤ 40 := by
    have := abs_sub_abs_le_abs_sub (val k * val (f64w Log.wLn2)) (Real.log (Mathri.F32.val s))
    have hLv : 6930 / 10000 ≤ val (f64w Log.wLn2) := by
      have := Mathri.Real.log2_gt; linarith only [(abs_le.1 hLn).1, this]
    have h2 : |val k| * (6930 / 10000) ≤ |val k * val (f64w Log.wLn2)| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < val (f64w Log.wLn2) by linarith only [hLv])]
      exact mul_le_mul_of_nonneg_left hLv (abs_nonneg _)
    have h3 := η_le
    have h4 : (6 / 10 / 2 ^ 26 + 1 / 2 ^ 52) * |Real.log (Mathri.F32.val s)| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlsb (by norm_num : (0 : ℝ) ≤ 6 / 10 / 2 ^ 26 + 1 / 2 ^ 52)
      linarith only [this]
    linarith only [this, hkL, h2, hlsb, h3, h4]
  have hL1 : |val (f64w Log.wLn2)| ≤ 1 := by
    have g1 := Mathri.Real.log2_lt; have g2 := Mathri.Real.log2_gt
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hLn).1, (abs_le.1 hLn).2, g1, g2]
  obtain ⟨fp, ep, bp⟩ := rn_mul fk fL hkb hL1 (by norm_num)
  -- `d`
  have hsd1 : 1 / 2 ≤ val sd := by rw [vsd]; linarith only [hs0, hX1]
  obtain ⟨fe1, ee1, be1⟩ := rn_sub f1 fsd (A := 1) (B := 2 ^ 34) (by rw [v1, abs_one])
    (by rw [vsd, abs_of_pos hsp]; exact hsb) (by norm_num)
  obtain ⟨fe2, ee2, be2⟩ := rn_add fe1 fw be1 (B := 2 ^ 33)
    (by rw [abs_of_nonneg hw0]; exact hw1) (by norm_num)
  obtain ⟨fd, ed, bd⟩ := rn_div fe2 fsd be2 hsd1 (by norm_num)
  have hdD := a2n_d hε hη hX1 hXd hsX hs0 (by rw [v1, vsd] at ee1; exact ee1) ee2
    (by rw [vsd] at ed; exact ed)
  -- `y`
  have hdb : |val ((f64w wOne - sd + w) / sd)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val ((f64w wOne - sd + w) / sd)) ((X - Mathri.F32.val s) /
      Mathri.F32.val s)
    linarith only [this, hdD, hD]
  have hpb : |val (k * f64w Log.wLn2)| ≤ 2 ^ 7 := bp.trans (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_add fp fd hpb hdb (by norm_num)
  refine ⟨fy, ?_⟩
  have hlD := log_one_add_sub_self (hD.trans (by norm_num))
  have hlD' : |Real.log (1 + (X - Mathri.F32.val s) / Mathri.F32.val s) -
      (X - Mathri.F32.val s) / Mathri.F32.val s| ≤ 1 / 2 ^ 45 := by
    refine hlD.trans ?_
    have : ((X - Mathri.F32.val s) / Mathri.F32.val s) ^ 2 ≤ (1 / 2 ^ 23) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    linarith only [this]
  exact a2n_sum hε hη hL hlogX hD hlD' rfl hkL ep hdD ey
