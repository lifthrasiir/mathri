/-
The argument of the fast path of the binary64 correctly rounded `atanh`: `X + T ≈ (1 + x)/(1 - x)` for
`2^-26 ≤ |x| < 1`, `x` of either sign (`atX_spec`):

    n = 1 + x,  nl = x - (n - 1)          n + nl = 1 + x exactly
    D = 1 - x,  dl = -x - (D - 1)         D + dl = 1 - x exactly
    X = n/D,  i = (X + 1)/2 ≈ 1/D          as (1 + x)/(1 - x) + 1 = 2/(1 - x): one division
    T = (fma(-X, D, n) + fma(-X, dl, nl))·i

The quotient has the right side of `1`, so its logarithm has the sign of `x`.
-/
module

public import Mathri.Asinh.F64.CR.FastSum
public import Mathri.Asinh.F64.CR.FastSqrt
public import Mathri.Log.F64.CR.FastDDFn
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(X, T)`. -/
def atX (x : Binary64) : Binary64 × Binary64 :=
  let n := lfOnePlus x
  let D := lfOnePlus (-x)
  let X := n.1 / D.1
  (X, (ExecFloat.Binary.fma (-X) D.1 n.1 + ExecFloat.Binary.fma (-X) D.2 n.2) *
    ExecFloat.Binary.fma (d64 wHalfFs) X (d64 wHalfFs))

/-- The quotient on real numbers: `N = n + nl`, `M = D + dl`, `j = 1/D`. -/
private theorem quot_real {n nl D dl N M j q a b c i T : ℝ} (hD0 : 1 / 2 ^ 54 ≤ D) (hD1 : D ≤ 4)
    (hn0 : 1 / 2 ^ 54 ≤ n) (hn1 : n ≤ 4) (hN : N = n + nl) (hM : M = D + dl)
    (hnl : |nl| ≤ 1001 / 1000 / 2 ^ 53 * n) (hdl : |dl| ≤ 1001 / 1000 / 2 ^ 53 * D) (hj : j * D = 1)
    (hq : Rnd q (n * j)) (ha : Rnd a (-q * D + n)) (hb : Rnd b (-q * dl + nl)) (hc : Rnd c (a + b))
    (hi : |i - j| ≤ 4 / 2 ^ 53 * j) (hT : Rnd T (c * i)) :
    |T| ≤ 13 / 4 / 2 ^ 53 * q ∧ |q + T - N / M| ≤ N / M / 2 ^ 99 ∧ 0 < q ∧ q ≤ 2 ^ 57 := by
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) hD0
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hn0
  have hj0 : 0 < j := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hD.le; linarith only [this, hj]
  have hj1 : j ≤ 2 ^ 54 := by
    have := mul_le_mul_of_nonneg_left hD0 hj0.le; linarith only [this, hj]
  have hj4 : 1 / 4 ≤ j := by
    have := mul_le_mul_of_nonneg_left hD1 hj0.le; linarith only [this, hj]
  -- everything over `n`: `p = n·j`, `p·D = n`
  set p := n * j with hp
  have hpD : p * D = n := by rw [hp, mul_assoc, hj, mul_one]
  have hp0 : 1 / 2 ^ 56 ≤ p := by
    have := mul_le_mul hn0 hj4 (by norm_num) hn.le; linarith only [this]
  have hp1 : p ≤ 2 ^ 56 := by
    have := mul_le_mul hn1 hj1 hj0.le (by norm_num); linarith only [this]
  have hpp : 0 < p := lt_of_lt_of_le (by norm_num) hp0
  rw [Rnd, abs_of_pos hpp] at hq
  have eq : |q - p| ≤ 1001 / 1000 / 2 ^ 53 * p := by linarith only [hq, hp0]
  obtain ⟨q1, q2⟩ := abs_le.1 eq
  have hqD : |-q * D + n| ≤ 1001 / 1000 / 2 ^ 53 * n := by
    rw [show -q * D + n = -((q - p) * D) by rw [sub_mul, hpD]; ring, abs_neg, abs_mul, abs_of_pos hD]
    have := mul_le_mul_of_nonneg_right eq hD.le
    rw [mul_assoc, hpD] at this; exact this
  have hqdl : |q * dl| ≤ 1002 / 1000 / 2 ^ 53 * n := by
    rw [abs_mul, abs_of_pos (by linarith only [q1, hpp] : 0 < q)]
    have h1 := mul_le_mul (show q ≤ (1 + 1 / 2 ^ 52) * p by linarith only [q2, hpp]) hdl (abs_nonneg _)
      (by positivity)
    have h2 : (1 + 1 / 2 ^ 52) * p * (1001 / 1000 / 2 ^ 53 * D) =
        (1 + 1 / 2 ^ 52) * (1001 / 1000 / 2 ^ 53) * n := by rw [← hpD]; ring
    rw [h2] at h1; linarith only [h1, hn]
  have hbb : |-q * dl + nl| ≤ 2004 / 1000 / 2 ^ 53 * n := by
    have := abs_add_le (-q * dl) nl
    rw [show -q * dl = -(q * dl) by ring, abs_neg] at this
    rw [show -q * dl + nl = -(q * dl) + nl by ring]; linarith only [this, hqdl, hnl, hn]
  obtain ⟨e1, -⟩ := ha.abs_le hqD
  obtain ⟨e2, -⟩ := hb.abs_le hbb
  -- `t = N - q·M`
  set t := N - q * M with ht
  have e3 : a + b - t = (a - (-q * D + n)) + (b - (-q * dl + nl)) := by rw [ht, hN, hM]; ring
  have d3 : |a + b - t| ≤ 301 / 100 / 2 ^ 106 * n := by
    rw [e3]; have := abs_add_le (a - (-q * D + n)) (b - (-q * dl + nl))
    linarith only [this, e1, e2, hn0]
  have bt : |t| ≤ 301 / 100 / 2 ^ 53 * n := by
    rw [show t = (-q * D + n) + (-q * dl + nl) by rw [ht, hN, hM]; ring]
    have := abs_add_le (-q * D + n) (-q * dl + nl); linarith only [this, hqD, hbb, hn]
  have bab : |a + b| ≤ 302 / 100 / 2 ^ 53 * n := by
    have := abs_sub_abs_le_abs_sub (a + b) t; linarith only [this, d3, bt, hn]
  obtain ⟨e4, b4⟩ := hc.abs_le bab
  have b4' : |c| ≤ 303 / 100 / 2 ^ 53 * n := by linarith only [b4, hn0]
  have d4 : |c - t| ≤ 604 / 100 / 2 ^ 106 * n := by
    have := abs_sub_le c (a + b) t; linarith only [this, e4, d3, hn0]
  have d5 : |c * i - t * j| ≤ 1817 / 100 / 2 ^ 106 * p := by
    have e : c * i - t * j = c * (i - j) + (c - t) * j := by ring
    rw [e]
    have h1 := abs_add_le (c * (i - j)) ((c - t) * j)
    rw [abs_mul, abs_mul, abs_of_pos hj0] at h1
    have m1 := mul_le_mul b4' hi (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right d4 hj0.le
    have h2 : 303 / 100 / 2 ^ 53 * n * (4 / 2 ^ 53 * j) + 604 / 100 / 2 ^ 106 * n * j =
        (303 / 100 * 4 + 604 / 100) / 2 ^ 106 * p := by rw [hp]; ring
    linarith only [h1, m1, m2, h2, hpp]
  have btj : |t * j| ≤ 301 / 100 / 2 ^ 53 * p := by
    rw [abs_mul, abs_of_pos hj0]
    have := mul_le_mul_of_nonneg_right bt hj0.le
    rw [mul_assoc] at this; exact this
  have bci : |c * i| ≤ 302 / 100 / 2 ^ 53 * p := by
    have := abs_sub_abs_le_abs_sub (c * i) (t * j); linarith only [this, d5, btj, hpp]
  obtain ⟨e6, b6⟩ := hT.abs_le bci
  refine ⟨by linarith only [b6, q1, hp0], ?_, by linarith only [q1, hpp], by linarith only [q2, hp1]⟩
  -- `N/M - q = t/M`
  have hM0 : 0 < M := by linarith only [(abs_le.1 hdl).1, hM, hD]
  have hMD : |M - D| ≤ 1001 / 1000 / 2 ^ 53 * D := by
    rw [show M - D = dl by rw [hM]; ring]; exact hdl
  set Z := N / M with hZ
  have hZM : Z * M = N := by rw [hZ]; field_simp
  have eZ : Z = q + t / M := by rw [ht, sub_div, mul_div_assoc, div_self hM0.ne']; ring
  have e7 : t * j - t / M = t * j * ((M - D) / M) := by
    have : t / M = t * (j * D) / M := by rw [hj, mul_one]
    rw [this]; field_simp
  have h8 : |(M - D) / M| ≤ 1002 / 1000 / 2 ^ 53 := by
    rw [abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
    linarith only [hMD, (abs_le.1 hMD).1, hD]
  have d7 : |t * j - t / M| ≤ 303 / 100 / 2 ^ 106 * p := by
    rw [e7, abs_mul]
    have := mul_le_mul btj h8 (abs_nonneg _) (by positivity); linarith only [this, hpp]
  have hsum : |q + T - Z| ≤ 25 / 2 ^ 106 * p := by
    rw [eZ, show q + T - (q + t / M) = (T - c * i) + (c * i - t * j) + (t * j - t / M) by ring]
    have a1 := abs_add_le ((T - c * i) + (c * i - t * j)) (t * j - t / M)
    have a2 := abs_add_le (T - c * i) (c * i - t * j)
    linarith only [a1, a2, e6, d5, d7, hp0]
  have hZp : 1 / 2 * p ≤ Z := by
    linarith only [(abs_le.1 hsum).2, b6, q1, hp0, neg_abs_le T]
  linarith only [hsum, hZp, hpp]

/-- `(q + 1)/2` against `j = 1/D`, for `q ≈ n/D` and `n + D ≈ 2`. -/
private theorem half_real {n nl D dl j q i : ℝ} (hD0 : 1 / 2 ^ 54 ≤ D) (hD1 : D ≤ 4) (hn0 : 0 < n)
    (hs : n + nl + (D + dl) = 2) (hnl : |nl| ≤ 1001 / 1000 / 2 ^ 53 * n)
    (hdl : |dl| ≤ 1001 / 1000 / 2 ^ 53 * D) (hj : j * D = 1) (hq : Rnd q (n * j))
    (hi : Rnd i (1 / 2 * q + 1 / 2)) : |i - j| ≤ 4 / 2 ^ 53 * j := by
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) hD0
  have hj0 : 0 < j := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hD.le; linarith only [this, hj]
  have hj4 : 1 / 4 ≤ j := by
    have := mul_le_mul_of_nonneg_left hD1 hj0.le; linarith only [this, hj]
  obtain ⟨n1, n2⟩ := abs_le.1 hnl
  obtain ⟨d1, d2⟩ := abs_le.1 hdl
  have hnD : n + D ≤ 201 / 100 := by linarith only [n1, d1, hs]
  have hp0 : 0 < n * j := mul_pos hn0 hj0
  have hp : n * j + 1 ≤ 201 / 100 * j := by
    have := mul_le_mul_of_nonneg_right hnD hj0.le
    linarith only [this, hj]
  rw [Rnd, abs_of_pos hp0] at hq
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  -- `(n·j + 1)/2 - j = -(nl + dl)/2·j`
  have e : 1 / 2 * (n * j) + 1 / 2 - j = -(1 / 2 * ((nl + dl) * j)) := by
    have h1 : (n + nl + (D + dl)) * j = 2 * j := by rw [hs]
    linarith only [h1, hj]
  have h2 : |(nl + dl) * j| ≤ 1001 / 1000 / 2 ^ 53 * (201 / 100 * j) := by
    rw [abs_mul, abs_of_pos hj0]
    have h3 := mul_le_mul_of_nonneg_right ((abs_add_le nl dl).trans (add_le_add hnl hdl)) hj0.le
    have h4 := mul_le_mul_of_nonneg_right hnD hj0.le
    linarith only [h3, h4]
  obtain ⟨k1, k2⟩ := abs_le.1 h2
  have b : |1 / 2 * q + 1 / 2| ≤ 102 / 100 * j := by
    rw [abs_le]; constructor <;> linarith only [q1, q2, hp, hp0, hj4, hj0]
  obtain ⟨i1, i2⟩ := abs_le.1 (hi.abs_le b).1
  rw [abs_le]; constructor <;> linarith only [i1, i2, q1, q2, hp, e, k1, k2, hj4]

/-- **The argument.** -/
theorem atX_spec {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 26 ≤ |val x|)
    (h1 : |val x| ≤ 1 - 1 / 2 ^ 53) : FsArgS (atX x).1 (atX x).2 ((1 + val x) / (1 - val x)) := by
  obtain ⟨x1, x2⟩ := abs_le.1 h1
  have fnx := neg_fin fx
  have h0' : 1 / 2 ^ 1000 ≤ |val x| := le_trans (by norm_num) h0
  have h53 : |val x| < 2 ^ 53 := by linarith only [h1]
  obtain ⟨fn, fnl, vn, hn⟩ := lfOnePlus_spec fx h53 h0'
  obtain ⟨fD, fdl, vD, hD⟩ := lfOnePlus_spec fnx (by rw [val_neg fx, abs_neg]; exact h53)
    (by rw [val_neg fx, abs_neg]; exact h0')
  rw [val_neg fx, ← sub_eq_add_neg] at vD hD
  -- one side: `RN(N)` and `N - RN(N)`
  have side : ∀ {N m l : ℝ}, 1 / 2 ^ 53 ≤ N → N ≤ 2 → m = Model.roundAt fmt N → m + l = N →
      1 / 2 ^ 54 ≤ m ∧ m ≤ 4 ∧ |l| ≤ 1001 / 1000 / 2 ^ 53 * m := by
    intro N m l hN hN2 hm hl
    have e := rn_err N
    rw [← hm, abs_of_pos (lt_of_lt_of_le (by norm_num) hN)] at e
    obtain ⟨e1, e2⟩ := abs_le.1 e
    refine ⟨by linarith only [e1, hN], by linarith only [e2, hN2], ?_⟩
    rw [show l = -(m - N) by linarith only [hl], abs_neg]
    linarith only [e, e1, hN]
  obtain ⟨n0, n1, bnl⟩ := side (by linarith only [x1]) (by linarith only [x2]) vn hn
  obtain ⟨D0, D1, bdl⟩ := side (by linarith only [x2]) (by linarith only [x1]) vD hD
  set n := (lfOnePlus x).1
  set nl := (lfOnePlus x).2
  set D := (lfOnePlus (-x)).1
  set dl := (lfOnePlus (-x)).2
  have hDp : 0 < val D := lt_of_lt_of_le (by norm_num) D0
  have hnp : 0 < val n := lt_of_lt_of_le (by norm_num) n0
  -- `X`, `i`
  have bj : (val D)⁻¹ ≤ 2 ^ 54 := by
    rw [inv_le_comm₀ hDp (by norm_num)]; linarith only [D0]
  have bj0 : 0 < (val D)⁻¹ := inv_pos.2 hDp
  have bnj : val n * (val D)⁻¹ ≤ 2 ^ 56 := by
    have := mul_le_mul n1 bj bj0.le (by norm_num); linarith only [this]
  have bnj0 : 0 < val n * (val D)⁻¹ := mul_pos hnp bj0
  obtain ⟨fX, vX⟩ := div_ok fn fD hDp.ne' (by
    rw [div_eq_mul_inv, abs_of_pos bnj0]; linarith only [bnj])
  obtain ⟨f1, v1⟩ := of_decodes (w := wHalfFs) (q := 1 / 2) (by decide +kernel)
  push_cast at v1
  rw [div_eq_mul_inv] at vX
  have rX := rn_err (val n * (val D)⁻¹)
  rw [← vX] at rX
  have bX : |val (n / D)| ≤ 2 ^ 57 := by
    have := (Rnd.abs_le (X := 2 ^ 56) rX (by rw [abs_of_pos bnj0]; exact bnj)).2
    linarith only [this]
  have bi0 : |1 / 2 * val (n / D) + 1 / 2| ≤ 2 ^ 57 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 bX).1, (abs_le.1 bX).2]
  have fi : Fin64 (ExecFloat.Binary.fma (d64 wHalfFs) (n / D) (d64 wHalfFs)) :=
    fma_fin f1 fX f1 (big64 (by rw [v1]; exact bi0.trans (by norm_num)))
  have ri : Rnd (val (ExecFloat.Binary.fma (d64 wHalfFs) (n / D) (d64 wHalfFs)))
      (1 / 2 * val (n / D) + 1 / 2) := by rw [Rnd, fma_val fi, v1]; exact rn_err _
  have bi : |val (ExecFloat.Binary.fma (d64 wHalfFs) (n / D) (d64 wHalfFs))| ≤ 2 ^ 58 := by
    have := (ri.abs_le bi0).2; linarith only [this]
  have fnX := neg_fin fX
  -- the FMAs
  have aD : |val D| ≤ 4 := by rw [abs_of_pos hDp]; exact D1
  have an : |val n| ≤ 4 := by rw [abs_of_pos hnp]; exact n1
  have adl : |val dl| ≤ 4 := by linarith only [bdl, D1]
  have anl : |val nl| ≤ 4 := by linarith only [bnl, n1]
  have fm : ∀ {b c : Binary64}, Fin64 b → Fin64 c → |val b| ≤ 4 → |val c| ≤ 4 →
      Fin64 (ExecFloat.Binary.fma (-(n / D)) b c) ∧
        Rnd (val (ExecFloat.Binary.fma (-(n / D)) b c)) (-val (n / D) * val b + val c) ∧
        |val (ExecFloat.Binary.fma (-(n / D)) b c)| ≤ 2 ^ 61 := by
    intro b c fb fc hb hc
    have h2 := abs_add_le (-val (n / D) * val b) (val c)
    rw [abs_mul, abs_neg] at h2
    have h3 := mul_le_mul bX hb (abs_nonneg _) (by norm_num)
    have h4 : |-val (n / D) * val b + val c| ≤ 2 ^ 60 := by linarith only [h2, h3, hc]
    have f := fma_fin fnX fb fc (big64 (by rw [val_neg fX]; linarith only [h4]))
    have r : Rnd (val (ExecFloat.Binary.fma (-(n / D)) b c)) (-val (n / D) * val b + val c) := by
      rw [Rnd, fma_val f, val_neg fX]; exact rn_err _
    exact ⟨f, r, by have := (r.abs_le h4).2; linarith only [this]⟩
  obtain ⟨fa, ra, ba⟩ := fm fD fn aD an
  obtain ⟨fb, rb, bb⟩ := fm fdl fnl adl anl
  set a := ExecFloat.Binary.fma (-(n / D)) D n
  set b := ExecFloat.Binary.fma (-(n / D)) dl nl
  have hab : |val a + val b| ≤ 2 ^ 62 := by
    have := abs_add_le (val a) (val b); linarith only [this, ba, bb]
  obtain ⟨fc, vc⟩ := add_ok fa fb (hab.trans (by norm_num))
  have rc := rn_err (val a + val b)
  rw [← vc] at rc
  have bc : |val (a + b)| ≤ 2 ^ 63 := by
    have := (Rnd.abs_le rc hab).2; linarith only [this]
  have fT : Fin64 ((a + b) * ExecFloat.Binary.fma (d64 wHalfFs) (n / D) (d64 wHalfFs)) := mul_fin fc fi (by
    rw [abs_mul]
    refine (mul_le_mul bc bi (abs_nonneg _) (by norm_num)).trans ?_
    exact le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (121 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have rT : Rnd (val ((a + b) * ExecFloat.Binary.fma (d64 wHalfFs) (n / D) (d64 wHalfFs))) (val (a + b) * val (ExecFloat.Binary.fma (d64 wHalfFs) (n / D) (d64 wHalfFs))) := by
    rw [Rnd, mul_val fT]; exact rn_err _
  obtain ⟨k1, k2, k3, k4⟩ := quot_real D0 D1 n0 n1 hn.symm hD.symm bnl bdl
    (inv_mul_cancel₀ hDp.ne') rX ra rb rc (half_real D0 D1 hnp (by rw [hn, hD]; ring) bnl bdl
      (inv_mul_cancel₀ hDp.ne') rX ri) rT
  have hXlo : 1 / 2 ^ 60 ≤ val (n / D) := by
    have h2 : 1 / 2 ^ 56 ≤ val n * (val D)⁻¹ := by
      have h4 : 1 / 4 ≤ (val D)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hDp D1
      have := mul_le_mul n0 h4 (by norm_num) hnp.le; linarith only [this]
    rw [abs_of_pos bnj0] at rX
    linarith only [(abs_le.1 rX).1, h2]
  suffices h : val (n / D) ≤ 2 ^ (1020 : ℤ) from ⟨⟨fX, fT, hXlo, .inl h, k1, k2⟩, h⟩
  exact k4.trans (le_trans (le_of_eq (by norm_num : (2 : ℝ) ^ 57 = 2 ^ (57 : ℤ)))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

end Mathri.Asinh
