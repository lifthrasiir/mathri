/-
The paths of `sinh(a)/a`, `a = |x|`, within an ulp, without FMA, around the kernel of `exp`
(`Mathri.Exp2.E64KerOK`):

* `a < 1/8` (`shcPoly_spec`): `1 + a²·p(a²)`, from Taylor's series of `sinh`;
* `1/8 ≤ a < 26` (`shcMid_spec`): `sinh`'s middle path, before its last addition, is a pair within
  `9·2^-59` of `sinh a`, which `dqPair` divides by `a`;
* `26 ≤ a` (`shcBig_spec`): `sinh`'s big path as a pair for `sinh(a)/2^k`, divided by `a`, then
  scaled by `2^k` through its word.
-/
module

public import Mathri.Sinh.F64.SinhFn
public import Mathri.Sinh.F64.Fn
public import Mathri.Sinh.F64.Kernel
public import Mathri.Special.Sinc.F64.Quot
import Mathri.Sinh.F64.SinhKernel
import Mathri.F64.Err
import Mathri.Special.F64.CallD
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Sinh

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinhc.F64.P0

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sinh Mathri.Special.Sinc FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The polynomial -/

/-- `1 + w·(1/6 + w·(1/120 + w·(1/5040 + w/362880)))`, `w = a²`. -/
def shcPoly (a : Binary64) : Binary64 :=
  let w := a * a
  d64 0x3ff0000000000000 + w * (d64 0x3fc5555555555555 + w * (d64 0x3f81111111111111 +
    w * (d64 0x3f2a01a01a01a01a + w * d64 0x3ec71de3a556c734)))

/-- One step of the polynomial, on reals. -/
theorem step_real {W A Q q C c p s : ℝ} (hW : |W - A| ≤ 1 / 2 ^ 58) (hA0 : 0 ≤ A) (hA1 : A ≤ 1 / 64)
    (hq : |q - Q| ≤ 1 / 2 ^ 54) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 5) (hc : |c - C| ≤ 1 / 2 ^ 56)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 6)
    (hp : |p - W * q| ≤ 1 / 9007199254740992 * |W * q| + 1 / 2 ^ 200)
    (hs : |s - (c + p)| ≤ 1 / 9007199254740992 * |c + p| + 1 / 2 ^ 200) :
    |p - A * Q| ≤ 1 / 2 ^ 58 ∧ |s - (C + A * Q)| ≤ 1 / 2 ^ 54 ∧ 0 ≤ C + A * Q ∧ C + A * Q ≤ 1 / 5 := by
  have aQ0 : 0 ≤ A * Q := mul_nonneg hA0 hQ0
  have aQ1 : A * Q ≤ 1 / 320 := by
    calc A * Q ≤ 1 / 64 * (1 / 5) := mul_le_mul hA1 hQ hQ0 (by norm_num)
      _ = 1 / 320 := by norm_num
  have aW : |W| ≤ 1 / 63 := by
    have := abs_le_of_sub hW; rw [abs_of_nonneg hA0] at this; linarith only [this, hA1]
  have k1 : |W * (q - Q)| ≤ 1 / 63 * (1 / 2 ^ 54) := pm aW hq
  have k2 : |(W - A) * Q| ≤ 1 / 2 ^ 58 * (1 / 5) := pm hW (by rw [abs_of_nonneg hQ0]; exact hQ)
  have dW : |W * q - A * Q| ≤ 1 / 32 / 2 ^ 54 := by
    rw [show W * q - A * Q = W * (q - Q) + (W - A) * Q by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [k1, k2]
  have bW : |W * q| ≤ 1 / 300 := by
    have := abs_le_of_sub dW; rw [abs_of_nonneg aQ0] at this; linarith only [this, aQ1]
  have dp : |p - A * Q| ≤ 1 / 16 / 2 ^ 54 := by
    have := abs_sub_le p (W * q) (A * Q); linarith only [this, hp, bW, dW]
  have dcp : |c + p - (C + A * Q)| ≤ 5 / 16 / 2 ^ 54 := by
    rw [show c + p - (C + A * Q) = (c - C) + (p - A * Q) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hc, dp]
  have bcp : |c + p| ≤ 1 / 5 := by
    have := abs_le_of_sub dcp
    rw [abs_of_nonneg (add_nonneg hC0 aQ0)] at this; linarith only [this, aQ1, hC]
  refine ⟨by linarith only [dp], ?_, add_nonneg hC0 aQ0, by linarith only [aQ1, hC]⟩
  have := abs_sub_le s (c + p) (C + A * Q); linarith only [this, hs, bcp, dcp]

/-- One step of the polynomial. -/
theorem step_spec {w c q : Binary64} {A Q C : ℝ} (fw : Fin64 w) (fc : Fin64 c) (fq : Fin64 q)
    (hW : |val w - A| ≤ 1 / 2 ^ 58) (hA0 : 0 ≤ A) (hA1 : A ≤ 1 / 64)
    (hq : |val q - Q| ≤ 1 / 2 ^ 54) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 5) (hc : |val c - C| ≤ 1 / 2 ^ 56)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 6) :
    Fin64 (w * q) ∧ |val (w * q) - A * Q| ≤ 1 / 2 ^ 58 ∧ Fin64 (c + w * q) ∧
      |val (c + w * q) - (C + A * Q)| ≤ 1 / 2 ^ 54 ∧ 0 ≤ C + A * Q ∧ C + A * Q ≤ 1 / 5 := by
  have bw : |val w| ≤ 1 := by
    have := abs_le_of_sub hW; rw [abs_of_nonneg hA0] at this; linarith only [this, hA1]
  have bq : |val q| ≤ 1 := by
    have := abs_le_of_sub hq; rw [abs_of_nonneg hQ0] at this; linarith only [this, hQ]
  have bc : |val c| ≤ 1 := by
    have := abs_le_of_sub hc; rw [abs_of_nonneg hC0] at this; linarith only [this, hC]
  obtain ⟨fp, ep, ap⟩ := rn_mul fw fq bw bq (by norm_num)
  obtain ⟨fs, es, -⟩ := rn_add fc fp bc ap (by norm_num)
  obtain ⟨h1, h2⟩ := step_real hW hA0 hA1 hq hQ0 hQ hc hC0 hC (weaken_η ep) (weaken_η es)
  exact ⟨fp, h1, fs, h2⟩

/-- Taylor's polynomial of `sinh(a)/a`. -/
theorem poly_trunc {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 8) :
    |1 + a * a * (1 / 6 + a * a * (1 / 120 + a * a * (1 / 5040 + a * a * (1 / 362880)))) -
      Real.sinh a / a| ≤ 1 / 2 ^ 55 := by
  have h := Mathri.Real.sinh_taylor9 h0.le (by linarith only [h1])
  have p10 : a ^ 10 ≤ 1 / 2 ^ 30 := by
    calc a ^ 10 ≤ (1 / 8) ^ 10 := pow_le_pow_left₀ h0.le h1 10
      _ = 1 / 2 ^ 30 := by norm_num
  rw [show 1 + a * a * (1 / 6 + a * a * (1 / 120 + a * a * (1 / 5040 + a * a * (1 / 362880)))) -
      Real.sinh a / a = -(Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880)) / a
    by field_simp; ring, abs_div, abs_neg, abs_of_pos h0, div_le_iff₀ h0]
  refine h.trans ?_
  have : a ^ 10 * a ≤ 1 / 2 ^ 30 * a := mul_le_mul_of_nonneg_right p10 h0.le
  linarith only [this]

/-- Half an ulp is `2^-55` relatively, or more. -/
theorem half_ulp (v : ℝ) : 1 / 2 ^ 55 * |v| ≤ ulp v / 2 := by
  have hu := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  linarith only [hu, abs_nonneg v]

/-- **The polynomial** is within an ulp on `[0, 1/8]`. -/
theorem shcPoly_spec {a : Binary64} (fa : Fin64 a) (h0 : 0 < val a) (h1 : val a ≤ 1 / 8) :
    Fin64 (shcPoly a) ∧ |val (shcPoly a) - Real.sinh (val a) / val a| ≤
      ulp (Real.sinh (val a) / val a) := by
  obtain ⟨f1, e1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨f6, e6⟩ := of_decodes (w := 0x3fc5555555555555) (q := 6004799503160661 / 2 ^ 55)
    (by decide +kernel)
  obtain ⟨f120, e120⟩ := of_decodes (w := 0x3f81111111111111) (q := 4803839602528529 / 2 ^ 59)
    (by decide +kernel)
  obtain ⟨f5040, e5040⟩ := of_decodes (w := 0x3f2a01a01a01a01a) (q := 7320136537186330 / 2 ^ 65)
    (by decide +kernel)
  obtain ⟨f9, e9⟩ := of_decodes (w := 0x3ec71de3a556c734) (q := 6506788033054516 / 2 ^ 71)
    (by decide +kernel)
  push_cast at e1 e6 e120 e5040 e9
  have ab : |val a| ≤ 1 / 8 := by rw [abs_of_pos h0]; exact h1
  obtain ⟨fw, ew, -⟩ := rn_mul fa fa ab ab (by norm_num)
  have ew := weaken_η ew
  have A0 : 0 ≤ val a * val a := mul_nonneg h0.le h0.le
  have A1 : val a * val a ≤ 1 / 64 := by
    calc val a * val a ≤ 1 / 8 * (1 / 8) := mul_le_mul h1 h1 h0.le (by norm_num)
      _ = 1 / 64 := by norm_num
  have dw : |val (a * a) - val a * val a| ≤ 1 / 2 ^ 58 := by
    rw [abs_of_nonneg A0] at ew; linarith only [ew, A1]
  obtain ⟨-, -, g3, d3, p3, q3⟩ := step_spec (Q := 1 / 362880) (C := 1 / 5040) fw f5040 f9 dw A0 A1
    (by rw [e9]; norm_num [abs_le]) (by norm_num) (by norm_num) (by rw [e5040]; norm_num [abs_le])
    (by norm_num) (by norm_num)
  obtain ⟨-, -, g2, d2, p2, q2⟩ := step_spec (C := 1 / 120) fw f120 g3 dw A0 A1 d3 p3 q3
    (by rw [e120]; norm_num [abs_le]) (by norm_num) (by norm_num)
  obtain ⟨-, -, g1, dd1, p1, q1⟩ := step_spec (C := 1 / 6) fw f6 g2 dw A0 A1 d2 p2 q2
    (by rw [e6]; norm_num [abs_le]) (by norm_num) (by norm_num)
  obtain ⟨g0, d0, -⟩ := step_spec (C := 1 / 6) fw f6 g1 dw A0 A1 dd1 p1 q1
    (by rw [e6]; norm_num [abs_le]) (by norm_num) (by norm_num)
  have bp : |val (a * a * (d64 0x3fc5555555555555 + a * a * (d64 0x3f81111111111111 +
      a * a * (d64 0x3f2a01a01a01a01a + a * a * d64 0x3ec71de3a556c734))))| ≤ 1 := by
    have k1 := abs_le_of_sub d0
    have k2 : |val a * val a * (1 / 6 + val a * val a * (1 / 120 + val a * val a *
        (1 / 5040 + val a * val a * (1 / 362880))))| ≤ 1 / 64 * (1 / 5) :=
      pm (by rw [abs_of_nonneg A0]; exact A1) (by rw [abs_of_nonneg p1]; exact q1)
    linarith only [k1, k2]
  obtain ⟨fz, -, -⟩ := rn_add f1 g0 (A := 1) (B := 1) (by rw [e1]; norm_num) bp (by norm_num)
  unfold shcPoly
  refine ⟨fz, ?_⟩
  rw [add_val fz, e1]
  have t := poly_trunc h0 h1
  have v1 : 1 ≤ Real.sinh (val a) / val a := by
    rw [le_div_iff₀ h0, one_mul]; exact Real.self_le_sinh_iff.2 h0.le
  apply faithful
  have hu := ulp_ge (Real.sinh (val a) / val a)
  rw [abs_of_pos (by linarith only [v1]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have t1 := abs_le.1 t
  have t2 := abs_le.1 d0
  rw [abs_le]
  constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, hu, v1]

/-! ## The middle path -/

/-- `sinh`'s middle path as a pair, divided by `a`. -/
def shcMid (ker : Ker64) (a : Binary64) : Binary64 :=
  let rp := ker a
  let rn := ker (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P - N
  dqPair s ((P - s) - N + (rp.2.1 * qp - rn.2.1 * qn)) a

/-- The low part of the pair is small. -/
theorem mid_low {A B P N f g s l : ℝ} (h1 : 1 / 2 ≤ A + B) (h9 : A + B ≤ 9 * (A - B))
    (hP : |P + f - A| ≤ 44 / 2 ^ 69 * A) (hf : |f| ≤ A / 2 ^ 12)
    (hN : |N + g - B| ≤ 44 / 2 ^ 69 * B) (hg : |g| ≤ B / 2 ^ 12)
    (hs : |s - (P - N)| ≤ 1 / 9007199254740992 * |P - N| + 1 / 2 ^ 200)
    (hl : |s + l - (A - B)| ≤ (A + B) / 2 ^ 59) : |l| ≤ 1 / 2 ^ 8 * (A - B) := by
  have a1 := abs_le.1 hP
  have a2 := abs_le.1 hf
  have a3 := abs_le.1 hN
  have a4 := abs_le.1 hg
  have bP : |P - N| ≤ 2 * (A + B) := by rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4]
  have a5 := abs_le.1 hs
  have a6 := abs_le.1 hl
  rw [abs_le]
  constructor <;> linarith only [a1, a2, a3, a4, a5, a6, bP, h1, h9]

/-- **The middle path** is within an ulp of `(2^X/2 - 2^-X/2)/a`, for `0 ≤ X ≤ 38`, `4^X ≥ 5/4`. -/
theorem shcMid_spec {ker : Ker64} {a : Binary64} {X : ℝ} (fa : Fin64 a) (ha0 : 1 / 8 ≤ val a)
    (ha1 : val a ≤ 26) (hp : E64KerOK X (ker a))
    (hn : E64KerOK (-X) (ker (-a))) (hX0 : 0 ≤ X) (hX1 : X ≤ 38)
    (hX2 : 5 / 4 ≤ (2 : ℝ) ^ X * 2 ^ X) :
    Fin64 (shcMid ker a) ∧
      |val (shcMid ker a) - ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) / val a| ≤
        ulp (((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) / val a) := by
  obtain ⟨f, fP, fF, hP, hf, hF⟩ := chSide hp (by linarith only [hX0]) (by linarith only [hX1])
  obtain ⟨g, fN, fG, hN, hg, hG⟩ := chSide hn (by linarith only [hX1]) (by linarith only [hX0])
  simp only [shcMid]
  set P := (ker a).1 * scaleF (d64 wHalf64) (ker a).2.2
  set N := (ker (-a)).1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  set F := (ker a).2.1 * scaleF (d64 wHalf64) (ker a).2.2
  set G := (ker (-a)).2.1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  have hAB : (2 : ℝ) ^ X / 2 * ((2 : ℝ) ^ (-X) / 2) = 1 / 4 := by
    have := two_rpow_mul_neg X; field_simp; linarith only [this]
  have h4A : 4 * ((2 : ℝ) ^ X / 2) * ((2 : ℝ) ^ X / 2) = (2 : ℝ) ^ X * 2 ^ X := by ring
  set A := (2 : ℝ) ^ X / 2 with hAd
  set B := (2 : ℝ) ^ (-X) / 2 with hBd
  have hA1 : 1 / 2 ≤ A := by have := two_rpow_ge_one hX0; rw [hAd]; linarith only [this]
  have hA2 : A ≤ 2 ^ 37 := by
    have c1 : (2 : ℝ) ^ X ≤ 2 ^ (38 : ℤ) := two_rpow_zpow (by push_cast; exact hX1)
    have c2 : (2 : ℝ) ^ (38 : ℤ) = 2 ^ 38 := by norm_num
    rw [hAd]; linarith only [c1, c2]
  have hB0 : 0 < B := by rw [hBd]; have := Mathri.Real.two_rpow_pos (-X); linarith only [this]
  have hB1 : B ≤ 1 / 2 := by
    have c1 : (2 : ℝ) ^ (-X) ≤ 2 ^ (0 : ℤ) := two_rpow_zpow (by push_cast; linarith only [hX0])
    rw [zpow_zero] at c1
    rw [hBd]; linarith only [c1]
  -- `4·A ≥ 5·B`
  have h45 : 5 * B ≤ 4 * A := by
    have c : 5 * B * A ≤ 4 * A * A := by linarith only [hAB, h4A, hX2]
    exact le_of_mul_le_mul_right c (by linarith only [hA1])
  have hP' := abs_le.1 hP
  have hN' := abs_le.1 hN
  have hf' := abs_le.1 hf
  have hg' := abs_le.1 hg
  have hP0 : 1 / 4 ≤ val P := by linarith only [hP'.1, hf'.2, hA1]
  have hN0 : 0 < val N := by linarith only [hN'.1, hg'.2, hB0]
  have hNP : val N ≤ val P := by linarith only [hP'.1, hf'.2, hN'.2, hg'.1, h45, hB0]
  have hPb : val P ≤ 2 ^ 39 := by linarith only [hP'.2, hf'.1, hA2]
  have hNb : val N ≤ 1 := by linarith only [hN'.2, hg'.1, hB1]
  have h1000 : (2 : ℝ) ^ 39 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 39 = 2 ^ (39 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fs, es, -⟩ := F64.rn_sub fP fN (A := 2 ^ 39) (B := 1)
    (by rw [abs_of_pos (by linarith only [hP0])]; exact hPb) (by rw [abs_of_pos hN0]; exact hNb)
    (by norm_num)
  obtain ⟨fe, ve⟩ := shErr_spec fP fN fs (sub_val fs) hN0.le hNP hP0 (hPb.trans h1000)
  have bF : |val F| ≤ 2 ^ 26 := by
    have c1 := abs_le_of_sub hF; have c2 := abs_nonneg f; linarith only [c1, c2, hf, hA2]
  have bG : |val G| ≤ 1 := by
    have c1 := abs_le_of_sub hG; have c2 := abs_nonneg g; linarith only [c1, c2, hg, hB1]
  obtain ⟨fh, eh, ah⟩ := F64.rn_sub fF fG bF bG (by norm_num)
  have bPN : |val P - val N| ≤ 2 ^ 40 := by
    rw [abs_of_nonneg (by linarith only [hNP])]; linarith only [hPb, hN0]
  have bE : |val (P - (P - N) - N)| ≤ 1 := by
    rw [ve]
    have := weaken_η es
    rw [show val P - val N - val (P - N) = -(val (P - N) - (val P - val N)) by ring, abs_neg]
    linarith
  obtain ⟨fl, el, al⟩ := rn_add fe fh bE ah (by norm_num)
  have key := shMid_real (by linarith only [hA1, hB0]) hP hf hF
    hN hg hG (weaken_η es) ve (weaken_η eh) (weaken_η el)
  have hc0 : 0 < A - B := by linarith only [h45, hB0]
  have h9 : A + B ≤ 9 * (A - B) := by linarith only [h45]
  have ac : |A - B| = A - B := abs_of_pos hc0
  have low := mid_low (by linarith only [hA1, hB0]) h9 hP hf hN hg
    (weaken_η es) key
  obtain ⟨fz, z, vz, hz⟩ := dqPair_wide (S := A - B) fs fl fa
    (by rw [ac]; linarith only [h9, hA1, hB0]) (by rw [ac]; linarith only [hA2, hB0])
    (by rw [ac]; linarith only [key, h9]) (by rw [ac]; exact low)
    (le_trans (by norm_num) ha0) (ha1.trans (by norm_num))
  refine ⟨fz, ?_⟩
  rw [vz]
  exact faithful (hz.trans (half_ulp _))

/-! ## The big path -/

/-- `sinh`'s big path as a pair, divided by `a`, then scaled. -/
def shcBig (ker : Ker64) (sq : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  let r := ker (a * d64 wHalf64)
  let hi := r.1 * r.1
  let lo := sq r.1
  let m := r.2.1 * (r.1 + r.1 + r.2.1)
  let K := (r.2.2 >>> 12) <<< 52
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (dqPair hi (lo + m) a)) + K + K +
      0xfff0000000000000#64).toNat

set_option maxRecDepth 10000 in
/-- The end of the big path: `RN(z)` with `z` within `2^-55` of `T' = c/2^k`, scaled by `2^k`
through the word, is within an ulp of `c`, below the overflow threshold. -/
theorem shcFinal {y : Binary64} {z T' c : ℝ} {k : ℤ} (fy : Fin64 y)
    (vy : val y = Model.roundAt fmt z) (hT1 : 1 / 2 ^ 20 ≤ T') (hz : |z - T'| ≤ 1 / 2 ^ 55 * T')
    (hk : 0 ≤ k) (hc : c = T' * 2 ^ k) (hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 44)) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) - c| ≤ ulp c := by
  have hQ := two_zpow_pos k
  have hQ1 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) hk
  have hv : |z - T'| ≤ ulp T' / 2 := by
    have hu := ulp_ge T'
    rw [abs_of_pos (by linarith only [hT1]),
      show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    linarith only [hz, hu, hT1]
  have hf := faithful hv
  rw [← vy] at hf
  have hη := η_le
  have e1 := roundAt_err z
  have hz' := abs_le.1 hz
  rw [u_val, abs_of_pos (show 0 < z by linarith only [hz'.1, hT1])] at e1
  have e1' := abs_le.1 e1
  have hy0 : 1 / 2 ^ 21 ≤ val y := by rw [vy]; linarith only [e1'.1, hz'.2, hz'.1, hT1, hη]
  have hrv : val y ≤ T' * (1 + 1 / 2 ^ 51) := by
    rw [vy]; linarith only [e1'.2, hz'.2, hT1, hη]
  have hK : (2 : ℝ) ^ 60 ≤ 2 ^ (1024 : ℤ) :=
    le_of_eq_of_le (by norm_num : (2 : ℝ) ^ 60 = 2 ^ (60 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have m21 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 21 := le_trans m1022_le (by norm_num)
  obtain ⟨fr, vr⟩ := scale_word fy k (m21.trans hy0)
    (m21.trans (hy0.trans (le_mul_of_one_le_right (by linarith only [hy0]) hQ1)))
    (by
      calc val y * 2 ^ k ≤ T' * (1 + 1 / 2 ^ 51) * 2 ^ k := mul_le_mul_of_nonneg_right hrv hQ.le
        _ = c * (1 + 1 / 2 ^ 51) := by rw [hc]; ring
        _ < 2 ^ (1024 : ℤ) := by
            generalize (2 : ℝ) ^ (1024 : ℤ) = K at hc1 hK ⊢
            linarith only [hc1, hK])
  refine ⟨fr, ?_⟩
  have hT'0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T'| := by
    rw [abs_of_pos (by linarith only [hT1])]
    exact m21.trans (by linarith only [hT1])
  have hc0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T' * 2 ^ k| := by
    rw [abs_mul, abs_of_pos hQ]
    exact hT'0.trans (le_mul_of_one_le_right (abs_nonneg _) hQ1)
  rw [vr, hc, ← sub_mul, abs_mul, abs_of_pos hQ, ulp_mul_two_zpow k hT'0 hc0]
  exact mul_le_mul_of_nonneg_right hf hQ.le

/-- The low part of the pair is small. -/
theorem big_low {T th fl hi t T' : ℝ} (hT1 : 1 / 2 ≤ T) (hv : |th + fl - T| ≤ 44 / 2 ^ 69 * T)
    (hfl : |fl| ≤ T / 2 ^ 12)
    (hhi : |hi - th * th| ≤ 1 / 9007199254740992 * |th * th| + 1 / 2 ^ 200)
    (hz : |hi + t - T ^ 2| ≤ T ^ 2 / 2 ^ 58) (hT' : T ^ 2 / 2 ≤ T') : |t| ≤ 1 / 2 ^ 8 * T' := by
  have hv' := abs_le.1 hv
  have hfl' := abs_le.1 hfl
  have T0 : 0 ≤ T := by linarith only [hT1]
  have hd : |th - T| ≤ 1 / 2 ^ 11 * T := by
    rw [abs_le]; constructor <;> linarith only [hv'.1, hv'.2, hfl'.1, hfl'.2, T0]
  have k1 : |(th - T) * (th + T)| ≤ 1 / 2 ^ 11 * T * (3 * T) := by
    refine pm hd ?_
    have := abs_le.1 hd
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, T0]
  have hT4 : 1 / 4 ≤ T ^ 2 := by nlinarith only [hT1]
  have k2 := abs_le.1 k1
  have b1 : |th * th| ≤ 2 * T ^ 2 := by
    rw [abs_le]; constructor <;> linarith only [k2.1, k2.2, hT4]
  have k3 := abs_le.1 hhi
  have k4 := abs_le.1 hz
  rw [abs_le]
  constructor <;> linarith only [k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, b1, hT4, hT']

set_option maxRecDepth 10000 in
/-- **The big path** is within an ulp of `(2^X/2 - 2^-X/2)/a`, for `37 ≤ X`, from the
kernel on `a/2` (`2^(X/2)`), around any kernel and any exact square error `sq`. -/
theorem shcBig_spec {ker : Ker64} {sq : Binary64 → Binary64} (hsq : SqGood sq) {a : Binary64}
    {X : ℝ} (hp : E64KerOK (X / 2) (ker (a * d64 wHalf64))) (hX0 : 37 ≤ X)
    (fa : Fin64 a) (ha0 : 1 ≤ val a) (ha1 : val a ≤ 1024)
    (hc1 : ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) / val a ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 44)) :
    Fin64 (shcBig ker sq a) ∧
      |val (shcBig ker sq a) - ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) / val a| ≤
        ulp (((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) / val a) := by
  simp only [shcBig]
  generalize ker (a * d64 wHalf64) = r at hp ⊢
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hp
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  have hie1 : 18 ≤ ie := by
    have : (17 : ℝ) < ie := by linarith only [h1, hX0]
    have : (17 : ℤ) < ie := by exact_mod_cast this
    omega
  set T := (2 : ℝ) ^ (X / 2 - ie) with hTd
  have hth := abs_le.1 herr
  have hfl' := abs_le.1 hfl
  have th1 : 1 / 4 ≤ val r.1 := by linarith only [hth.1, hfl'.2, hT1]
  have th4 : val r.1 ≤ 4 := by linarith only [hth.2, hfl'.1, hT2]
  have ath : |val r.1| ≤ 4 := by rw [abs_of_pos (by linarith only [th1])]; exact th4
  have afl : |val r.2.1| ≤ 1 := by linarith only [hfl, hT2]
  -- `hi`, and `lo` exactly
  obtain ⟨fhi, ehi, -⟩ := rn_mul fth fth ath ath (by norm_num)
  have ehi' := weaken_η ehi
  have bhi := abs_le.1 ehi'
  have a16 : |val r.1 * val r.1| ≤ 16 := (pm ath ath).trans (by norm_num)
  obtain ⟨flo, vlo⟩ := hsq r.1 fth th1 th4
  have alo : |val (sq r.1)| ≤ 1 := by
    rw [vlo, abs_le]; constructor <;> linarith only [bhi.1, bhi.2, a16]
  -- `m = fl·((th + th) + fl)`, `t = lo + m`, `z = hi + t`
  obtain ⟨fd, ed, ad⟩ := rn_add fth fth ath ath (by norm_num)
  obtain ⟨fw, ew, aw⟩ := rn_add fd ffl ad afl (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul ffl fw afl aw (by norm_num)
  obtain ⟨ft, et, at'⟩ := rn_add flo fm alo am (by norm_num)
  have hz := chSq_real hT1 (by linarith only [hT2]) herr hfl vlo ehi' (weaken_η ed) (weaken_η ew)
    (weaken_η em) (weaken_η et)
  rw [hsb, chWord]
  -- `c = T'·2^(2·ie - 1)` with `T'` just below `T²`
  have hQ := two_zpow_pos (2 * ie)
  have hD0 := Mathri.Real.two_rpow_pos (-X)
  have hX2 : (2 : ℝ) ^ X = T ^ 2 * 2 ^ (2 * ie) := by
    rw [show X = X / 2 + X / 2 by ring, Mathri.Real.two_rpow_add, hX, two_mul,
      zpow_add₀ (by norm_num)]
    ring
  set c := (2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2 with hcd
  have hT' : c / 2 ^ (2 * ie - 1) = T ^ 2 - (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) := by
    rw [hcd, hX2, zpow_sub_one_eq]; field_simp
  have hQ1 := two_zpow_pos (2 * ie - 1)
  have hcT : c = c / 2 ^ (2 * ie - 1) * 2 ^ (2 * ie - 1) := by rw [div_mul_cancel₀ _ hQ1.ne']
  have htail : (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) ≤ T ^ 2 / 2 ^ 74 := by
    rw [div_le_div_iff₀ hQ (by norm_num), ← hX2]; exact two_rpow_tail hX0
  have htail0 : 0 ≤ (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) := (div_pos hD0 hQ).le
  have hT4 : 1 / 4 ≤ T ^ 2 := by nlinarith only [hT1]
  have hT5 : T ^ 2 ≤ 4 := by nlinarith only [hT1, hT2]
  have hz2 := abs_le.1 hz
  have a0 : 0 < val a := by linarith only [ha0]
  set T' := c / 2 ^ (2 * ie - 1) with hTd'
  have hT0 : 1 / 8 ≤ T' := by rw [hT']; linarith only [hT4, htail]
  have aT : |T'| = T' := abs_of_pos (by linarith only [hT0])
  obtain ⟨fy, z, vy, hy⟩ := dqPair_wide (S := T') fhi ft fa (by rw [aT]; linarith only [hT0])
    (by rw [aT, hT']; linarith only [hT5, htail0])
    (by
      rw [aT, hT', abs_le]
      constructor <;> linarith only [hz2.1, hz2.2, htail, htail0, hT4])
    (by
      rw [aT]
      exact big_low hT1 herr hfl ehi' hz (by rw [hT']; linarith only [htail, hT4]))
    (le_trans (by norm_num) ha0) (ha1.trans (by norm_num))
  have hW : 1 / 2 ^ 20 ≤ T' / val a := by
    rw [le_div_iff₀ a0]; linarith only [hT0, ha1]
  rw [abs_of_pos (lt_of_lt_of_le (by positivity) hW)] at hy
  exact shcFinal fy vy hW hy (by omega) (by rw [div_mul_eq_mul_div, ← hcT]) hc1

end Mathri.Special.Sinhc.F64.P0
