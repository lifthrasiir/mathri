/-
The tiny arguments of the FMA-free rounded `sinpi` and `tanpi` (`Mathri.Pi.piTinyR`): below `2^-60`
the double-double `π·x·2^560` is rounded in the mode, or the result is NaN, without a TMD axiom.
The faithful programs need only the truncated product by π rounded up.
-/
module

public import Mathri.Pi.F64.AnyMode.NoFma.Fn
public import Mathri.Pi.F64.AnyMode.Prom
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.ModeZiv
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Rounding -/

theorem pnf_one_le_maxR : (1 : ℝ) ≤ maxR := by
  rw [maxR, posMax_eq]
  have h : (1 : ℝ) ≤ 2 ^ (971 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  linarith only [h]

theorem pnf_tiny_fn {F : ℝ → ℝ} (hneg : ∀ y, F (-y) = -F y)
    (hF : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 ^ 55 → |F y - y| ≤ y * y ^ 2) {y : ℝ} (h0 : y ≠ 0)
    (h : |y| ≤ 1 / 2 ^ 55) : |F y - y| ≤ 1 / 2 ^ 100 * |y| := by
  have key : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 ^ 55 → |F y - y| ≤ 1 / 2 ^ 100 * y := by
    intro y h0 h1
    have y2 : y ^ 2 ≤ 1 / 2 ^ 100 := by
      calc y ^ 2 ≤ (1 / 2 ^ 55) ^ 2 := pow_le_pow_left₀ h0.le h1 2
        _ ≤ _ := by norm_num
    calc |F y - y| ≤ y * y ^ 2 := hF y h0 h1
      _ ≤ y * (1 / 2 ^ 100) := mul_le_mul_of_nonneg_left y2 h0.le
      _ = _ := by ring
  rcases lt_or_gt_of_ne h0 with hn | hp
  · rw [abs_of_neg hn] at h ⊢
    have := key (-y) (neg_pos.2 hn) h
    rwa [hneg, show -F y - -y = -(F y - y) by ring, abs_neg] at this
  · rw [abs_of_pos hp] at h ⊢
    exact key y hp h

theorem pnf_sin_near (y : ℝ) (h0 : 0 < y) (_h1 : y ≤ 1 / 2 ^ 55) :
    |Real.sin y - y| ≤ y * y ^ 2 := by
  have a := Real.sin_le h0.le
  have b := Real.sin_ge_sub_cube h0.le
  have c : 0 ≤ y * y ^ 2 := by positivity
  have d : y ^ 3 = y * y ^ 2 := by ring
  rw [abs_sub_comm, abs_of_nonneg (by linarith only [a])]
  linarith only [b, c, d]

theorem pnf_tan_near (y : ℝ) (h0 : 0 < y) (h1 : y ≤ 1 / 2 ^ 55) :
    |Real.tan y - y| ≤ y * y ^ 2 := by
  have y1 : y ≤ 1 := h1.trans (by norm_num)
  have s2 := Real.sin_le h0.le
  have c1 := Real.one_sub_sq_div_two_le_cos (x := y)
  have y2 : y ^ 2 ≤ 1 := pow_le_one₀ h0.le y1
  have c0 : 0 < Real.cos y := by linarith only [c1, y2]
  have t1 : y < Real.tan y :=
    Real.lt_tan h0 (by have := Real.pi_gt_three; linarith only [this, y1])
  have t3 : Real.tan y * Real.cos y = Real.sin y := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ c0.ne']
  rw [abs_of_nonneg (by linarith only [t1])]
  have m1 := mul_le_mul_of_nonneg_left c1 (h0.trans t1).le
  have le : Real.tan y * (1 - y ^ 2 / 2) ≤ y := by linarith only [m1, t3, s2]
  have p : 0 ≤ (Real.tan y - y) * (1 - y ^ 2) := mul_nonneg (by linarith only [t1]) (by
    linarith only [y2])
  have q : 0 ≤ y * y ^ 2 := by positivity
  nlinarith only [le, p, q, t1, y2, h0]

/-- The double-double `π·x·2^560` of a tiny `x`, near `F(πx)·2^560`. -/
theorem pnf_tinyDD (m : Mode) (w : ℕ) {e : ℝ} (hE : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64))
    (hv : val (ExecFloat.Binary.ofNatBits w : Binary64) = e) (he1 : e ≤ 1 / 2 ^ 54)
    (he : 1 / 2 ^ 63 ≤ e) {F : ℝ → ℝ} (hneg : ∀ y, F (-y) = -F y)
    (hF : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 ^ 55 → |F y - y| ≤ y * y ^ 2) {x : Binary64} (hx : Fin64 x)
    (hlo : 2 ^ (-1022 : ℤ) ≤ |val x|) (hhi : |val x| < 1 / 2 ^ 60) (f : Bool) :
    NearDD (ExecFloat.Binary.ofNatBits w) (piTinyH m (piUp m x)) (piTinyL m (piUp m x) f)
      (F (Real.pi * val x) * 2 ^ (560 : ℤ)) e (1 / 2 ^ 90) ∧
      2 ^ (-1022 : ℤ) ≤ |F (Real.pi * val x)| ∧ |F (Real.pi * val x)| ≤ 1 ∧
      |val (piTinyL m (piUp m x) f)| ≤ 1 / 2 ^ 48 * |F (Real.pi * val x) * 2 ^ (560 : ℤ)| := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have x0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos (-1022)).trans_le hlo)
  set y := Real.pi * val x with hy
  have y0 : y ≠ 0 := mul_ne_zero hpi0.ne' x0
  have ya : |y| = Real.pi * |val x| := by rw [hy, abs_mul, abs_of_pos hpi0]
  have y55 : |y| ≤ 1 / 2 ^ 55 := by
    rw [ya]
    exact (mul_le_mul hpi4 hhi.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ylo : 3 * |val x| ≤ |y| := by
    rw [ya]; exact mul_le_mul_of_nonneg_right hpi3.le (abs_nonneg _)
  have Fy := pnf_tiny_fn hneg hF y0 y55
  have F1 := abs_sub_abs_le_abs_sub y (F y)
  rw [abs_sub_comm] at F1
  have F2 := abs_sub_abs_le_abs_sub (F y) y
  have Flo : 2 * |val x| ≤ |F y| := by
    have h1 := abs_nonneg (val x)
    linarith only [F1, Fy, ylo, h1]
  have Fhi : |F y| ≤ 2 * |y| := by linarith only [F2, Fy, abs_nonneg y]
  -- the scaled argument
  set X := piUp m x with hX
  have c512 := of_decodes (w := wPiNfUp) (q := 2 ^ 560) (by decide +kernel)
  push_cast at c512
  have xg : OnGrid (val x * 2 ^ 560) := by
    obtain ⟨M, k, hM, hMb, hk⟩ := onGrid_val hx
    exact ⟨M, k + 560, by rw [hM, zpow_add₀ (by norm_num), mul_assoc,
      show (2 : ℝ) ^ (560 : ℤ) = 2 ^ 560 by norm_cast], hMb, by omega⟩
  have xb : |val x * 2 ^ 560| ≤ 2 ^ 500 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 560)]
    exact (mul_le_mul_of_nonneg_right hhi.le (by positivity)).trans (by norm_num)
  have big : (2 : ℝ) ^ 600 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p500 : (2 : ℝ) ^ 500 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fX, vX⟩ := mulM_spec m hx c512.1 (by rw [c512.2]; exact xb.trans (p500.trans big))
  rw [c512.2, roundAtM_of_onGrid m xg] at vX
  change Fin64 X at fX
  change val X = val x * 2 ^ 560 at vX
  have Xlo : 1 / 2 ^ 462 ≤ |val X| := by
    rw [vX, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 560)]
    have := mul_le_mul_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ 2 ^ 560)
    refine le_trans (le_of_eq ?_) this
    rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
      show (1022 : ℕ) = 462 + 560 by norm_num, pow_add]
    field_simp
  have Xhi : |val X| ≤ 2 ^ 500 := by rw [vX]; exact xb
  have X0 : 0 < |val X| := lt_of_lt_of_le (by positivity) Xlo
  -- the product
  obtain ⟨⟨fh, vh⟩, ⟨fg, vg⟩⟩ :
      (Fin64 (ExecFloat.Binary.ofNatBits wAnPIh : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits wAnPIh : Binary64) = 884279719003555 / 2 ^ 48) ∧
      (Fin64 (ExecFloat.Binary.ofNatBits wAnPIl : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits wAnPIl : Binary64) = 4967757600021511 / 2 ^ 105) := by
    have a := of_decodes (w := wAnPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
    have b := of_decodes (w := wAnPIl) (q := 4967757600021511 / 2 ^ 105) (by decide +kernel)
    push_cast at a b
    exact ⟨a, b⟩
  have H4 : |(884279719003555 / 2 ^ 48 : ℝ)| ≤ 4 := by rw [abs_of_pos (by positivity)]; norm_num
  have G4 : |(4967757600021511 / 2 ^ 105 : ℝ)| ≤ 1 / 2 ^ 52 := by
    rw [abs_of_pos (by positivity)]; norm_num
  have XH : |val X * (884279719003555 / 2 ^ 48)| ≤ |val X| * 4 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left H4 (abs_nonneg _)
  have XG : |val X * (4967757600021511 / 2 ^ 105)| ≤ |val X| * (1 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left G4 (abs_nonneg _)
  have X4 : |val X| * 4 ≤ 2 ^ 600 :=
    (mul_le_mul_of_nonneg_right Xhi (by norm_num)).trans (by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have η0 : 2 * η ≤ 1 / 2 ^ 110 * |val X| := by
    have h1 : 2 * η ≤ 1 / 2 ^ 110 * (1 / 2 ^ 462) := by unfold η; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left Xlo (by positivity))
  have uu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  obtain ⟨f1, v1⟩ := mulM_spec m fX fh (by rw [vh]; exact XH.trans (X4.trans big))
  rw [vh] at v1
  have e1 := roundAtM_err m (val X * (884279719003555 / 2 ^ 48))
  rw [← v1, uu] at e1
  have low : ∀ {z : ℝ}, 1 / 2 ^ 462 ≤ |z| → (2 : ℝ) ^ (-484 : ℤ) ≤ |z| := fun h => by
    refine le_trans ?_ h
    rw [show (1 : ℝ) / 2 ^ 462 = 2 ^ (-462 : ℤ) by rw [zpow_neg]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p500 : ∀ {z : ℝ}, z ≤ 2 ^ 500 → z ≤ 2 ^ (500 : ℤ) := fun h => by
    refine h.trans ?_
    rw [show (2 : ℝ) ^ 500 = 2 ^ (500 : ℤ) by norm_cast]
  obtain ⟨-, f2, v2⟩ := peM_spec m f fX fh (.inr (low Xlo)) (p500 Xhi)
    (.inr (low (by rw [vh, abs_of_pos (by positivity)]; norm_num)))
    (p500 (by rw [vh, abs_of_pos (by positivity)]; norm_num))
  rw [vh] at v2
  change Fin64 (piTinyH m X) at f1
  change val (piTinyH m X) = _ at v1
  change |val (piTinyH m X) - val X * (884279719003555 / 2 ^ 48)| ≤ _ at e1
  change Fin64 (peM m f X (ExecFloat.Binary.ofNatBits wAnPIh) (piTinyH m X)) at f2
  change val (peM m f X (ExecFloat.Binary.ofNatBits wAnPIh) (piTinyH m X)) =
    val X * (884279719003555 / 2 ^ 48) - val (piTinyH m X) at v2
  set th := piTinyH m X with hth
  set er := peM m f X (ExecFloat.Binary.ofNatBits wAnPIh) th with her
  have erb : |val er| ≤ 1 / 2 ^ 49 * |val X| := by
    rw [v2, abs_sub_comm]
    have h1 := abs_nonneg (val X)
    linarith only [e1, XH, η0, h1]
  have XGb : |val X * (4967757600021511 / 2 ^ 105)| ≤ 2 ^ (1023 : ℤ) := by
    refine XG.trans (le_trans ?_ (X4.trans big))
    exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  have X1 : 1 / 2 ^ 48 * |val X| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ (X4.trans big)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  -- the low part, by one rounding or two
  obtain ⟨f4, e34⟩ : Fin64 (piTinyL m X f) ∧
      |val (piTinyL m X f) - (val X * (4967757600021511 / 2 ^ 105) + val er)| ≤ 1 / 2 ^ 99 * |val X| := by
    have h1 := abs_nonneg (val X)
    cases f with
    | true =>
      have b1 : |val X * (4967757600021511 / 2 ^ 105) + val er| ≤ 1 / 2 ^ 48 * |val X| := by
        have := abs_add_le (val X * (4967757600021511 / 2 ^ 105)) (val er)
        linarith only [this, XG, erb, h1]
      obtain ⟨g, v⟩ := fmaM_val m fX fg f2 (by rw [vg]; exact b1.trans X1)
      rw [vg] at v
      have e := roundAtM_err m (val X * (4967757600021511 / 2 ^ 105) + val er)
      rw [← v, uu] at e
      refine ⟨g, ?_⟩
      change |val (ExecFloat.Binary.fma X (ExecFloat.Binary.ofNatBits wAnPIl) er m) - _| ≤ _
      linarith only [e, b1, η0, h1]
    | false =>
      obtain ⟨f3, v3⟩ := mulM_spec m fX fg (by rw [vg]; exact XGb)
      rw [vg] at v3
      have e3 := roundAtM_err m (val X * (4967757600021511 / 2 ^ 105))
      rw [← v3, uu] at e3
      have pb : |val (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m)| ≤ 1 / 2 ^ 50 * |val X| := by
        have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m))
          (val X * (4967757600021511 / 2 ^ 105))
        linarith only [this, e3, XG, η0, h1]
      have pe : |val (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) + val er| ≤ 1 / 2 ^ 48 * |val X| := by
        have := abs_add_le (val (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m)) (val er)
        linarith only [this, pb, erb, h1]
      obtain ⟨g, v4⟩ := addM_spec m f3 f2 (pe.trans X1)
      have e4 := roundAtM_err m (val (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) + val er)
      rw [← v4, uu] at e4
      refine ⟨g, ?_⟩
      change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) er m) - _| ≤ _
      have := abs_add_le (val (ExecFloat.Binary.add (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) er m) -
        (val (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) + val er))
        (val (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) - val X * (4967757600021511 / 2 ^ 105))
      rw [show val (ExecFloat.Binary.add (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) er m) -
        (val X * (4967757600021511 / 2 ^ 105) + val er) =
        (val (ExecFloat.Binary.add (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) er m) -
          (val (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) + val er)) +
        (val (ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIl) m) -
          val X * (4967757600021511 / 2 ^ 105)) by ring]
      linarith only [this, e3, e4, pe, XG, η0, h1]
  set tl := piTinyL m X f with htl
  have tlb : |val tl| ≤ 1 / 2 ^ 47 * |val X| := by
    have := abs_sub_abs_le_abs_sub (val tl) (val X * (4967757600021511 / 2 ^ 105) + val er)
    have h2 := abs_add_le (val X * (4967757600021511 / 2 ^ 105)) (val er)
    have h1 := abs_nonneg (val X)
    linarith only [this, h2, e34, XG, erb, h1]
  have split := pi_split
  have sum : |val th + val tl - Real.pi * val X| ≤ 1 / 2 ^ 98 * |val X| := by
    have id : val th + val tl - Real.pi * val X =
        (val tl - (val X * (4967757600021511 / 2 ^ 105) + val er)) -
          val X * (Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105)) := by
      rw [v2]; ring
    have h3 : |val X * (Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105))| ≤
        |val X| * (1 / 2 ^ 100) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left split (abs_nonneg _)
    rw [id]
    refine (abs_sub _ _).trans ?_
    have h1 := abs_nonneg (val X)
    linarith only [h3, e34, h1]
  have S : (2 : ℝ) ^ (560 : ℤ) = 2 ^ 560 := by norm_cast
  have S0 : (0 : ℝ) < 2 ^ (560 : ℤ) := two_zpow_pos _
  have va : |F y * 2 ^ (560 : ℤ)| = |F y| * 2 ^ 560 := by rw [abs_mul, abs_of_pos S0, S]
  have Xa : |val X| = |val x| * 2 ^ 560 := by
    rw [vX, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 560)]
  have vlo : 2 * |val X| ≤ |F y * 2 ^ (560 : ℤ)| := by
    rw [va, Xa, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right Flo (by positivity)
  have piX : Real.pi * val X = y * 2 ^ (560 : ℤ) := by rw [vX, hy, S]; ring
  have dv : |Real.pi * val X - F y * 2 ^ (560 : ℤ)| ≤ 1 / 2 ^ 97 * |val X| := by
    rw [piX, ← sub_mul, abs_mul, abs_of_pos S0, abs_sub_comm, S, Xa]
    have h1 : |F y - y| ≤ 1 / 2 ^ 97 * |val x| := by
      refine Fy.trans ?_
      have h2 : |y| ≤ 4 * |val x| := by
        rw [ya]; exact mul_le_mul_of_nonneg_right hpi4 (abs_nonneg _)
      have h3 := abs_nonneg (val x)
      linarith only [h2, h3]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have err : |val th + val tl - F y * 2 ^ (560 : ℤ)| ≤ 1 / 2 ^ 96 * |val X| := by
    have := abs_sub_le (val th + val tl) (Real.pi * val X) (F y * 2 ^ (560 : ℤ))
    have h1 := abs_nonneg (val X)
    exact this.trans ((add_le_add sum dv).trans (by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) h1))
  have F1022 : 2 ^ (-1022 : ℤ) ≤ |F y| := by
    have h1 := abs_nonneg (val x)
    linarith only [hlo, Flo, h1]
  have F1' : |F y| ≤ 1 := by linarith only [Fhi, y55]
  have tl48 : |val tl| ≤ 1 / 2 ^ 48 * |F y * 2 ^ (560 : ℤ)| :=
    tlb.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left vlo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)))
  refine ⟨⟨f1, f4, hE, hv, he1, by positivity, ?_, ?_, ?_, ?_, ?_⟩, F1022, F1', tl48⟩
  · have : (1 : ℝ) / 2 ^ 90 + 36 / 2 ^ 69 ≤ 998 / 1000 * (1 / 2 ^ 63) := by norm_num
    exact this.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  · refine err.trans (le_trans ?_ (mul_le_mul_of_nonneg_left vlo (by positivity)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · refine tlb.trans (le_trans ?_ (mul_le_mul_of_nonneg_left vlo (by positivity)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · rw [va]
    have h1 := mul_le_mul_of_nonneg_right F1022 (by positivity : (0 : ℝ) ≤ 2 ^ 560)
    refine le_trans ?_ h1
    rw [show (-900 : ℤ) = -((900 : ℕ) : ℤ) by norm_num,
      show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast, show (1022 : ℕ) = 462 + 560 by norm_num, pow_add, mul_inv, mul_assoc,
      inv_mul_cancel₀ (by positivity), mul_one]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · rw [va]
    refine (mul_le_mul_of_nonneg_right F1' (by positivity)).trans ?_
    rw [one_mul, show (2 : ℝ) ^ 560 = 2 ^ (560 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **The tiny arguments**, rounded in the mode or NaN. -/
theorem pnf_tinyR {m : Mode} {w : ℕ} {e : ℝ}
    (hE : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64))
    (hv : val (ExecFloat.Binary.ofNatBits w : Binary64) = e) (he1 : e ≤ 1 / 2 ^ 54)
    (he : 1 / 2 ^ 63 ≤ e) {F : ℝ → ℝ} (hneg : ∀ y, F (-y) = -F y)
    (hF : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 ^ 55 → |F y - y| ≤ y * y ^ 2) {x : Binary64} (hx : Fin64 x)
    (hlo : 2 ^ (-1022 : ℤ) ≤ |val x|) (hhi : |val x| < 1 / 2 ^ 60) (f : Bool := false) :
    piTinyR m w x f = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (F (Real.pi * val x)) (piTinyR m w x f) := by
  obtain ⟨H, F1022, F1, -⟩ := pnf_tinyDD m w hE hv he1 he hneg hF hx hlo hhi f
  have c := of_decodes (w := wPiNfDown) (q := (2 ^ 560)⁻¹) (by decide +kernel)
  push_cast at c
  unfold piTinyR
  rcases zivDDN_spec m H with h | h <;> [left; right]
  · rw [h]
    cases m <;> decide +kernel
  set r := zivDDN m (ExecFloat.Binary.ofNatBits w) (piTinyH m (piUp m x)) (piTinyL m (piUp m x) f)
  set v := F (Real.pi * val x) with hvd
  have S0 : (0 : ℝ) < 2 ^ (560 : ℤ) := two_zpow_pos _
  have m1022 : ∀ {z : ℝ}, 2 ^ (-1022 : ℤ) ≤ |z| → (2 : ℝ) ^ (-1022 : ℤ) ≤ |z| := fun h =>
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h
  have lift : |v| ≤ |v * 2 ^ (560 : ℤ)| := by
    rw [abs_mul, abs_of_pos S0]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_zpow₀ (by norm_num) (by norm_num))
  have sc : Model.roundAt fmt v m = Model.roundAt fmt (v * 2 ^ (560 : ℤ)) m * 2 ^ (-560 : ℤ) := by
    rw [roundAtM_mul_two_zpow m 560 (m1022 F1022) (m1022 (F1022.trans lift)), mul_assoc,
      ← zpow_add₀ (by norm_num), show (560 : ℤ) + -560 = 0 by norm_num, zpow_zero, mul_one]
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
  have gm1 : OnGrid (-1 : ℝ) := onGrid_neg g1
  have vb : |Model.roundAt fmt v m| ≤ 1 :=
    abs_le.2 (roundAtM_between m gm1 g1 (abs_le.1 F1).1 (abs_le.1 F1).2)
  have e2 : Model.roundAt fmt (v * 2 ^ (560 : ℤ)) m = Model.roundAt fmt v m * 2 ^ (560 : ℤ) :=
    roundAtM_mul_two_zpow m 560 (m1022 F1022) (m1022 (F1022.trans lift))
  have big : |Model.roundAt fmt (v * 2 ^ (560 : ℤ)) m| ≤ maxR := by
    rw [e2, abs_mul, abs_of_pos S0]
    refine (mul_le_mul_of_nonneg_right vb S0.le).trans ?_
    rw [one_mul, maxR, posMax_eq]
    have h1 : (2 : ℝ) ^ (560 : ℤ) ≤ 2 ^ (971 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 := two_zpow_pos (971 : ℤ)
    linarith only [h1, h2]
  unfold IsRound at h
  rw [ite_eq_left big] at h
  obtain ⟨fr, vr, -⟩ := h
  have pv : val r * val (ExecFloat.Binary.ofNatBits wPiNfDown : Binary64) =
      Model.roundAt fmt v m := by
    rw [vr, c.2, sc, show (2 : ℝ) ^ (-560 : ℤ) = (2 ^ 560)⁻¹ by rw [zpow_neg]; norm_cast]
  have le1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨fo, vo⟩ := mulM_spec m fr c.1 (by rw [pv]; exact vb.trans le1)
  rw [pv] at vo
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Model.roundAt fmt v m| := by
    have g1022 : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by
      simpa using onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
    rcases le_total 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at F1022 F1
      exact le_trans (roundAtM_between m g1022 g1 F1022 F1).1 (le_abs_self _)
    · rw [abs_of_nonpos hv0] at F1022 F1
      have := (roundAtM_between m gm1 (onGrid_neg g1022) (z := v) (by linarith only [F1])
        (by linarith only [F1022])).2
      exact le_trans (le_neg.1 this) (neg_le_abs _)
  -- the value is on the grid: it is a large enough binary64 scaled down
  have again : Model.roundAt fmt (Model.roundAt fmt v m) m = Model.roundAt fmt v m := by
    refine roundAtM_of_onGrid m ?_
    have vr' : val r = Model.roundAt fmt v m * 2 ^ (560 : ℤ) := by rw [vr, e2]
    obtain ⟨M, k, hM, hMb, -⟩ := onGrid_val fr
    have rv : Model.roundAt fmt v m = M * 2 ^ (k - 560) := by
      rw [zpow_sub₀ (by norm_num), ← mul_div_assoc, ← hM, vr', mul_div_cancel_right₀ _ S0.ne']
    refine ⟨M, k - 560, rv, hMb, ?_⟩
    have hb : (2 : ℝ) ^ (-1022 : ℤ) < 2 ^ (53 + (k - 560)) := by
      refine low.trans_lt ?_
      rw [rv, abs_mul, abs_of_pos (two_zpow_pos _), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      refine mul_lt_mul_of_pos_right ?_ (two_zpow_pos _)
      exact_mod_cast hMb
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hb
    omega
  rw [again] at vo
  unfold IsRound
  rw [ite_eq_left (vb.trans pnf_one_le_maxR)]
  refine ⟨fo, vo, fun h0 => absurd h0 ?_⟩
  intro h0
  rw [h0, abs_zero] at low
  exact absurd low (not_le.2 (two_zpow_pos _))

/-! ## A truncated product for the faithful programs -/

/-- Below `2^-60`, the upward approximation to π more than covers the cubic
correction of either function, and the exact product is within one ulp. -/
theorem piNfSmall_spec {F : ℝ → ℝ} (hneg : ∀ y, F (-y) = -F y)
    (hF : ∀ {y : ℝ}, 0 < y → y < Real.pi / 2 ^ 60 → |F y - y| ≤ y / 2 ^ 118)
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) (hs : |val x| < 1 / 2 ^ 60) :
    Fin64 (piNfSmall m x) ∧ |val (piNfSmall m x) - F (Real.pi * val x)| ≤
      ulp (F (Real.pi * val x)) := by
  have ha := abs_pos.2 h0
  have hv := hF (mul_pos Real.pi_pos ha)
    (by rw [← mul_one_div]; exact mul_lt_mul_of_pos_left hs Real.pi_pos)
  have c := of_decodes (w := wPiNfAbove) (q := 7074237752028441 / 2 ^ 51) (by decide +kernel)
  push_cast at c
  refine truncMul_spec (F := fun y => F (Real.pi * y))
    (fun y => by rw [mul_neg, hneg]) hm c.1 hx ?_ ?_ ?_ ?_ <;> rw [c.2]
  · positivity
  · exact le_trans (b := 1) (by linarith only [hs]) (by norm_num)
  · linarith only [mul_lt_mul_of_pos_right Real.pi_lt_d20 ha, (abs_le.1 hv).2, ha]
  · have pl := mul_lt_mul_of_pos_right Real.pi_gt_d20 ha
    have g := ulp_ge (F (Real.pi * |val x|))
    rw [abs_of_pos (by linarith only [(abs_le.1 hv).1, pl, ha] : 0 < F (Real.pi * |val x|)),
      show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at g
    linarith only [pl, (abs_le.1 hv).1, g, ha]

theorem piNfSmall_zero {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) (m : Mode) :
    ExecFloat.Binary.toNatBits (piNfSmall m x) = zeroOf64 x := by
  rw [piNfSmall, truncMul, abs_eq_word, sp64_zero hx h0]
  unfold a64Sgn
  rw [piNfProduct_zero, BitVec.zero_xor]
  exact piZero_word x

end Mathri.Pi
