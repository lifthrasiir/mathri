/-
Proof of the first stage of the correctly rounded binary64 `tanh` (`Mathri.Sinh.tqFn`): it returns
`RN(tanh x)` whenever its rounding test passes, with no axiom (`tqFn_spec`, given a correctly rounded
second stage). `x = σ·c + r` (`tqRed`); the program rounds `σ·l`, the correction of `tq_err` for
`R = σ·r`, and adds it to `σ·T`.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickFn
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Real.Tanh
import Mathri.Sinh.F64.CR.TanhQuickErr
import Mathri.Sinh.F64.CR.TanhQuickRed
import Mathri.Sinh.F64.CR.TanhQuickTest

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The unit of the relative errors. -/
local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

/-! ## The constants -/

theorem tqW_spec : (Fin64 (d64 tqW1) ∧ |val (d64 tqW1) - 2 / 21| ≤ 1 / 2 ^ 56) ∧
    (Fin64 (d64 tqW2) ∧ |val (d64 tqW2) - 1 / 105| ≤ 1 / 2 ^ 58) ∧
    (Fin64 (d64 tqW3) ∧ |val (d64 tqW3) - 3 / 7| ≤ 1 / 2 ^ 54) ∧
    (Fin64 (d64 tqW4) ∧ |val (d64 tqW4) + 1 / 105| ≤ 1 / 2 ^ 58) ∧
    (Fin64 (d64 tqW5) ∧ |val (d64 tqW5) + 1 / 3| ≤ 1 / 2 ^ 54) ∧
    Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have h1 := of_decodes (w := tqW1) (q := 6862628003612184 / 2 ^ 56) (by decide +kernel)
  have h2 := of_decodes (w := tqW2) (q := 5490102402889748 / 2 ^ 59) (by decide +kernel)
  have h3 := of_decodes (w := tqW3) (q := 7720456504063707 / 2 ^ 54) (by decide +kernel)
  have h4 := of_decodes (w := tqW4) (q := -5490102402889748 / 2 ^ 59) (by decide +kernel)
  have h5 := of_decodes (w := tqW5) (q := -6004799503160661 / 2 ^ 54) (by decide +kernel)
  have h6 := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at h1 h2 h3 h4 h5 h6
  refine ⟨⟨h1.1, ?_⟩, ⟨h2.1, ?_⟩, ⟨h3.1, ?_⟩, ⟨h4.1, ?_⟩, ⟨h5.1, ?_⟩, h6⟩
  · rw [h1.2, abs_le]; norm_num
  · rw [h2.2, abs_le]; norm_num
  · rw [h3.2, abs_le]; norm_num
  · rw [h4.2, abs_le]; norm_num
  · rw [h5.2, abs_le]; norm_num

/-! ## The quotient -/

/-- Rounding below `2`. -/
private theorem rnd_two {v : ℝ} (h : |v| ≤ 2) :
    |Model.roundAt fmt v - v| ≤ e₅₃ * (1001 / 1000) := by
  have h1 := rnd_binade v 0 (by norm_num) (by norm_num; exact h)
  have h2 := η_le
  norm_num at h1 h2 ⊢; linarith only [h1, h2]

private theorem rnd_m {v : ℝ} (m : ℕ) (hm : m ≤ 1000) (h : |v| ≤ 1 / 2 ^ m) {B : ℝ}
    (hB : 1 / 2 ^ (m + 54) + 1 / 2 ^ 200 ≤ B) : |Model.roundAt fmt v - v| ≤ B :=
  (rnd_lt m hm h).trans hB

private theorem tqGF_spec {w v : Binary64} {T R : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 32)
    (fw : Fin64 w) (fv : Fin64 v) (ew : |val w - R ^ 2| ≤ e₅₃ / 1000)
    (ev : |val v - T * R| ≤ e₅₃ / 31) :
    Fin64 (tqGF w v) ∧ |val (tqGF w v) - tqG T R| ≤ e₅₃ * (212 / 1000) := by
  obtain ⟨⟨f1, k1⟩, ⟨f2, k2⟩, ⟨f3, k3⟩, ⟨f4, k4⟩, ⟨f5, k5⟩, fo, vo⟩ := tqW_spec
  have hR2 : |R ^ 2| ≤ 1 / 1024 := by
    rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg R) hR 2; norm_num at this ⊢; exact this
  have hw : |val w| ≤ 1 / 1023 := by have := abs_le_of_sub ew; linarith only [this, hR2]
  have hv : |val v| ≤ 1 / 31 := by
    have h1 := abs_le_of_sub ev
    have h2 : |T * R| ≤ 1 * (1 / 32) := pm (by rw [abs_of_nonneg hT0]; exact hT1) hR
    linarith only [h1, h2]
  have b1 : |val (d64 tqW1)| ≤ 1 / 10 := by
    have := abs_le_of_sub k1; rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 21)] at this
    exact this.trans (by norm_num)
  have b2 : |val (d64 tqW2)| ≤ 1 / 100 := by
    have := abs_le_of_sub k2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at this
    exact this.trans (by norm_num)
  have b3 : |val (d64 tqW3)| ≤ 43 / 100 := by
    have := abs_le_of_sub k3; rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 7)] at this
    exact this.trans (by norm_num)
  have b4 : |val (d64 tqW4)| ≤ 1 / 100 := by
    have := abs_add_le (val (d64 tqW4) + 1 / 105) (-(1 / 105))
    rw [add_neg_cancel_right, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at this
    exact this.trans ((add_le_add_left k4 _).trans (by norm_num))
  have b5 : |val (d64 tqW5)| ≤ 34 / 100 := by
    have := abs_add_le (val (d64 tqW5) + 1 / 3) (-(1 / 3))
    rw [add_neg_cancel_right, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at this
    exact this.trans ((add_le_add_left k5 _).trans (by norm_num))
  have bo : |val (d64 wOne64)| ≤ 1 := by rw [vo, abs_one]
  -- `P`
  obtain ⟨fP, -, -⟩ := rn_fma fw f1 fo hw b1 bo (by norm_num)
  have eP := rnd_two (v := val w * val (d64 tqW1) + val (d64 wOne64))
    ((abs_add_le _ _).trans ((add_le_add (pm hw b1) bo).trans (by norm_num)))
  rw [← fma_val fP] at eP
  have hP : |val (ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64))| ≤ 1001 / 1000 := by
    have h1 := abs_le_of_sub eP
    have h2 := (abs_add_le _ _).trans (add_le_add (pm hw b1) bo)
    linarith only [h1, h2]
  -- `Q`
  obtain ⟨fq, -, -⟩ := rn_fma fw f2 f3 hw b2 b3 (by norm_num)
  have hq0 := (abs_add_le _ _).trans (add_le_add (pm hw b2) b3)
  have eq := rnd_m 1 (by norm_num) (hq0.trans (by norm_num)) (B := e₅₃) (by norm_num)
  rw [← fma_val fq] at eq
  have hq : |val (ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3))| ≤ 1 / 2 := by
    have := abs_le_of_sub eq; linarith only [this, hq0]
  obtain ⟨fQ, -, -⟩ := rn_fma fw fq fo hw hq bo (by norm_num)
  have hQ0 := (abs_add_le _ _).trans (add_le_add (pm hw hq) bo)
  have eQ := rnd_two (hQ0.trans (by norm_num))
  rw [← fma_val fQ] at eQ
  -- `h`
  obtain ⟨fh1, -, -⟩ := rn_fma fw f4 f5 hw b4 b5 (by norm_num)
  have hh0 := (abs_add_le _ _).trans (add_le_add (pm hw b4) b5)
  have e1 := rnd_m 1 (by norm_num) (hh0.trans (by norm_num)) (B := e₅₃) (by norm_num)
  rw [← fma_val fh1] at e1
  have hh1 : |val (ExecFloat.Binary.fma w (d64 tqW4) (d64 tqW5))| ≤ 35 / 100 := by
    have := abs_le_of_sub e1; linarith only [this, hh0]
  obtain ⟨fh, -, -⟩ := rn_mul fw fh1 hw hh1 (by norm_num)
  have eh := rnd_m 11 (by norm_num) ((pm hw hh1).trans (by norm_num)) (B := e₅₃ / 1000) (by norm_num)
  rw [← mul_val fh] at eh
  have hh : |val (w * ExecFloat.Binary.fma w (d64 tqW4) (d64 tqW5))| ≤ 36 / 100 / 1023 := by
    have h1 := abs_le_of_sub eh
    have h2 := pm hw hh1
    linarith only [h1, h2]
  unfold tqGF
  dsimp only
  set P := ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64)
  set q := ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3)
  set Q := ExecFloat.Binary.fma w q (d64 wOne64)
  set h1 := ExecFloat.Binary.fma w (d64 tqW4) (d64 tqW5)
  set h := w * h1
  have hQ : |val Q| ≤ 1001 / 1000 := by
    have := abs_le_of_sub eQ; linarith only [this, hQ0]
  have hQl : 999 / 1000 ≤ val Q := by
    have h1 := (abs_le.1 eQ).1
    have h2 := (abs_le.1 (pm hw hq)).1
    rw [vo] at h1
    linarith only [h1, h2]
  -- the quotient
  have fnv := neg_fin fv
  have hnv : |val (-v)| ≤ 1 / 31 := by rw [val_neg fv, abs_neg]; exact hv
  obtain ⟨fn, -, -⟩ := rn_fma fnv fP fh hnv hP hh (by norm_num)
  have hn0 := (abs_add_le _ _).trans (add_le_add (pm hnv hP) hh)
  have en := rnd_m 4 (by norm_num) (hn0.trans (by norm_num)) (B := e₅₃ / 31) (by norm_num)
  rw [← fma_val fn] at en
  obtain ⟨fD, -, -⟩ := rn_fma fv fP fQ hv hP hQ (by norm_num)
  have eD := rnd_two ((abs_add_le _ _).trans ((add_le_add (pm hv hP) hQ).trans (by norm_num)))
  rw [← fma_val fD] at eD
  set n := ExecFloat.Binary.fma (-v) P h
  set D := ExecFloat.Binary.fma v P Q
  have hn : |val n| ≤ 33 / 1000 := by have := abs_le_of_sub en; linarith only [this, hn0]
  have hD : 96 / 100 ≤ val D := by
    have h1 := (abs_le.1 eD).1
    have h2 := (abs_le.1 (pm hv hP)).1
    linarith only [h1, h2, hQl]
  obtain ⟨fg, -, -⟩ := rn_div fn fD hn (by linarith only [hD]) (by norm_num)
  have hg0 : |val n / val D| ≤ 1 / 2 ^ 4 := by
    have hD0 : 0 < val D := by linarith only [hD]
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; linarith only [hn, hD]
  have eg := rnd_m 4 (by norm_num) hg0 (B := e₅₃ / 29) (by norm_num)
  rw [← div_val fD fg] at eg
  rw [vo] at eP eQ
  rw [val_neg fv] at en
  exact ⟨fg, tq_g hT0 hT1 hR k1 k2 k3 k4 k5 ew eP eq eQ e1 eh ev en eD eg⟩

/-! ## The table and the signs -/

theorem tqTabF_eq {T : List (BitVec 64)} (hl : T.length = 2048) {x : Binary64} {i : ℕ}
    (hi : i < 264) (h : ((absW x >>> 47) - 0x7f60#64).toNat = i) (k : ℕ) (hk : k < 4) :
    tqTabF T x (BitVec.ofNat 64 k) = tqE T i k := by
  unfold tqTabF tqE
  generalize (absW x >>> 47) - 0x7f60#64 = b at h
  have : ((b <<< 2 + BitVec.ofNat 64 k).setWidth 32).toNat % T.length = 4 * i + k := by
    rw [hl, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, h, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  rw [this]

theorem sgn_spec {σ : ℝ} {x b : Binary64} (hb : Fin64 b)
    (hσ : σ = 1 ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 ∨
      σ = -1 ∧ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    Fin64 (a64Sgn b x) ∧ val (a64Sgn b x) = σ * val b := by
  rw [sp64_sgn]
  rcases hσ with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp only [h, ite_true, one_mul]; exact ⟨hb, trivial⟩
  · simp only [h, ite_false]; exact ⟨neg_fin hb, by rw [val_neg hb]; ring⟩

/-- `|σ·a - b| = |a - σ·b|`. -/
theorem sgn_abs {σ a b : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ * a - b| = |a - σ * b| := by
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [show -1 * a - b = -(a - -1 * b) by ring, abs_neg]

/-! ## The function -/

/-- `tanh` moves by at most a 60th of itself within a row. -/
private theorem tanh_row {c R : ℝ} (hc0 : 0 < c) (hR : |R| ≤ c / 65) (hR2 : |R| ≤ 1 / 32) :
    |Real.tanh (c + R) - Real.tanh c| ≤ Real.tanh c / 60 := by
  have p1 := Real.cosh_pos c
  have p2 := Real.cosh_pos (c + R)
  have p3 := Real.cosh_pos R
  have e : Real.tanh (c + R) - Real.tanh c =
      Real.tanh R * (Real.cosh R / Real.cosh (c + R)) / Real.cosh c := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    have h := Real.sinh_sub (c + R) c
    rw [add_sub_cancel_left] at h
    field_simp
    linarith only [h]
  have h1 : Real.cosh R / Real.cosh (c + R) ≤ 1 := by
    rw [div_le_one p2, Real.cosh_le_cosh]
    obtain ⟨r1, -⟩ := abs_le.1 hR
    exact le_trans (by linarith only [r1, hR, hc0]) (le_abs_self (c + R))
  have h2 : |Real.tanh R| ≤ 101 / 100 * |R| := by
    have h3 := tanh_tiny (x := R) (hR2.trans (by norm_num))
    have h4 := abs_sub_abs_le_abs_sub (Real.tanh R) R
    have h5 : |R| ^ 3 / 2 ≤ 1 / 100 * |R| := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg R) hR2 2) (abs_nonneg R)
      rw [show |R| ^ 3 = |R| * |R| ^ 2 by ring]
      norm_num at this ⊢; linarith only [this, abs_nonneg R]
    linarith only [h3, h4, h5]
  have h6 : c ≤ Real.sinh c := Real.self_le_sinh_iff.2 hc0.le
  rw [e, abs_div, abs_mul, abs_of_pos p1, abs_of_pos (div_pos p3 p2),
    Real.tanh_eq_sinh_div_cosh c, div_right_comm]
  refine div_le_div_of_nonneg_right ?_ p1.le
  have := mul_le_mul h2 h1 (div_pos p3 p2).le (by positivity)
  linarith only [this, hR, h6, hc0]

/-- **The kernel** on the first stage's range: `Ts + l ≈ tanh x`. -/
theorem tqV {T : List (BitVec 64)} (hT : tqTabOK T = true) {x : Binary64} (hx : Fin64 x)
    (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 4) :
    Fin64 (a64Sgn (tqTabF T x 0#64) x) ∧ Fin64 (tqLF T x) ∧
      1 / 20 ≤ |val (a64Sgn (tqTabF T x 0#64) x)| ∧ |val (a64Sgn (tqTabF T x 0#64) x)| ≤ 1 ∧
      |val (tqLF T x)| ≤ 34 / 1000 ∧
      |val (a64Sgn (tqTabF T x 0#64) x) + val (tqLF T x) - Real.tanh (val x)| ≤
        1 / 9007199254740992 * (145 / 100) * |val (tqLF T x)| + 1 / 2 ^ 101 ∧
      |val (tqLF T x)| ≤ |val (a64Sgn (tqTabF T x 0#64) x)| / 50 := by
  obtain ⟨i, σ, hi, hidx, hσb, fr, hr, hrc, hxe⟩ := tqRed hx h1 h2
  obtain ⟨hlen, htab⟩ := tqTab_spec hT
  obtain ⟨fT, fTl, fA, fAl, t0, t1, tl, a0, a1, al, tT, tA⟩ := htab i hi
  have hσ : σ = 1 ∨ σ = -1 := hσb.imp And.left And.left
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  unfold tqLF
  dsimp only
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    tqTabF_eq hlen (hi.trans (by norm_num)) hidx 0 (by norm_num), tqTabF_eq hlen (hi.trans (by norm_num)) hidx 1 (by norm_num),
    tqTabF_eq hlen (hi.trans (by norm_num)) hidx 2 (by norm_num), tqTabF_eq hlen (hi.trans (by norm_num)) hidx 3 (by norm_num)]
  set T0 := tqE T i 0
  set Tl := tqE T i 1
  set A := tqE T i 2
  set Al := tqE T i 3
  set r := x - tqMid x
  set c : ℝ := (tqM i : ℝ) / 1024 with hcd
  set R : ℝ := σ * val r with hRd
  have hR : |R| ≤ 1 / 32 := by rw [hRd, abs_mul, hσa, one_mul]; exact hr
  have t1' : val T0 ≤ 1 := t1.trans (by norm_num)
  have t0' : 0 ≤ val T0 := by linarith only [t0]
  have bT : |val T0| ≤ 1 := by rw [abs_of_nonneg t0']; exact t1'
  have bA : |val A| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have bAl : |val Al| ≤ 1 / 2 ^ 53 := al.trans (div_le_div_of_nonneg_right a1 (by positivity))
  obtain ⟨fTs, vTs⟩ := sgn_spec fT hσb
  obtain ⟨fTls, vTls⟩ := sgn_spec fTl hσb
  obtain ⟨frs, vrs⟩ := sgn_spec fr hσb
  rw [← hRd] at vrs
  have bTls : |val (a64Sgn Tl x)| ≤ 1 / 2 ^ 54 := by rw [vTls, abs_mul, hσa, one_mul]; exact tl
  -- `w` and `v`
  obtain ⟨fw, -, -⟩ := rn_mul fr fr hr hr (by norm_num)
  have ew := rnd_m 10 (by norm_num) ((pm hr hr).trans (by norm_num)) (B := e₅₃ / 1000) (by norm_num)
  rw [← mul_val fw, show val r * val r = R ^ 2 by
    rw [hRd, show (σ * val r) ^ 2 = σ * σ * (val r * val r) by ring, hσ2, one_mul]] at ew
  have hrs : |val (a64Sgn r x)| ≤ 1 / 32 := by rw [vrs]; exact hR
  obtain ⟨fv, -, -⟩ := rn_mul fT frs bT hrs (by norm_num)
  have ev := rnd_m 5 (by norm_num) ((pm bT hrs).trans (by norm_num)) (B := e₅₃ / 31) (by norm_num)
  rw [← mul_val fv, vrs] at ev
  obtain ⟨fg, eg⟩ := tqGF_spec t0' t1' hR fw fv ew ev
  set g := tqGF (r * r) (T0 * a64Sgn r x)
  -- `z`, `i`, `j` and `l`
  obtain ⟨fz, -, bz⟩ := rn_mul fA fr bA hr (by norm_num)
  have ez := weaken_η (roundAt_err (val A * val r))
  rw [← mul_val fz] at ez
  have bg : |val g| ≤ 1 := by
    have h1 := tq_G_le t0' t1' hR
    have h2 := abs_le_of_sub eg
    linarith only [h1, h2]
  obtain ⟨fi, -, bi⟩ := rn_fma fr fAl fTls hr bAl bTls (by norm_num)
  have ei := rnd_m 53 (by norm_num) ((abs_add_le _ _).trans ((add_le_add (pm hr bAl) bTls).trans
    (by norm_num))) (B := 1 / 2 ^ 106) (by norm_num)
  rw [← fma_val fi] at ei
  set ii := ExecFloat.Binary.fma r Al (a64Sgn Tl x)
  obtain ⟨fj, -, bj⟩ := rn_fma fz fg fi bz bg bi (by norm_num)
  have ej := weaken_η (roundAt_err (val (A * r) * val g + val ii))
  rw [← fma_val fj] at ej
  set j := ExecFloat.Binary.fma (A * r) g ii
  obtain ⟨fl, -, -⟩ := rn_fma fA fr fj bA hr bj (by norm_num)
  have el := weaken_η (roundAt_err (val A * val r + val j))
  rw [← fma_val fl] at el
  set l := ExecFloat.Binary.fma A r j
  -- on the side of `|x|`
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  obtain ⟨H1, H2⟩ := tq_err (z := σ * val (A * r)) (i := σ * val ii) (j := σ * val j)
    (l := σ * val l) t0 t1' hR tl a0 a1 al tT tA eg
    (by rw [show σ * val (A * r) - val A * R = σ * (val (A * r) - val A * val r) by rw [hRd]; ring,
          show val A * R = σ * (val A * val r) by rw [hRd]; ring, s1, s1]; exact ez)
    (by rw [sgn_abs hσ, show σ * (R * val Al + val Tl) = σ * σ * (val r * val Al) + σ * val Tl by
          rw [hRd]; ring, hσ2, one_mul, ← vTls]; exact ei)
    (by rw [show σ * val j - (σ * val (A * r) * val g + σ * val ii) =
          σ * (val j - (val (A * r) * val g + val ii)) by ring,
          show σ * val (A * r) * val g + σ * val ii = σ * (val (A * r) * val g + val ii) by ring,
          s1, s1]; exact ej)
    (by rw [show σ * val l - (val A * R + σ * val j) = σ * (val l - (val A * val r + val j)) by
          rw [hRd]; ring,
          show val A * R + σ * val j = σ * (val A * val r + val j) by rw [hRd]; ring,
          s1, s1]; exact el)
  rw [s1] at H1 H2
  have hY : Real.tanh (val x) = σ * Real.tanh (c + R) := by
    have : val x = σ * (c + R) := by
      rw [hxe, hRd, mul_add, ← mul_assoc, hσ2, one_mul]
    rw [this]
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  refine ⟨fTs, fl, ?_, ?_, H2, ?_, ?_⟩
  · rw [vTs, s1, abs_of_nonneg t0']; exact t0
  · rw [vTs, s1]; exact bT
  · rw [vTs, hY, show σ * val T0 + val l - σ * Real.tanh (c + R) =
      σ * (val T0 + σ * val l - Real.tanh (c + R)) - (σ * σ - 1) * val l by ring, hσ2, sub_self,
      zero_mul, sub_zero, s1]
    exact H1
  · have hc0 : 0 < c := by
      have : 0 < tqM i := by unfold tqM; positivity
      rw [hcd]; positivity
    have h3 := tanh_row (R := R) hc0 (by
      rw [hRd, s1, hcd]; have := tqM_ge i; linarith only [this, hrc]) hR
    have h4 := abs_sub_abs_le_abs_sub (σ * val l) (Real.tanh (c + R) - Real.tanh c)
    rw [show σ * val l - (Real.tanh (c + R) - Real.tanh c) = (val T0 + σ * val l - Real.tanh (c + R)) -
      ((val T0 + val Tl - Real.tanh c) - val Tl) by ring, s1] at h4
    have h5 := abs_sub (val T0 + σ * val l - Real.tanh (c + R)) ((val T0 + val Tl - Real.tanh c) - val Tl)
    have h6 := abs_sub (val T0 + val Tl - Real.tanh c) (val Tl)
    have h7 := (abs_le.1 tT).1
    have h8 := (abs_le.1 tl).2
    rw [vTs, s1, abs_of_nonneg t0']
    norm_num at H1 H2 tT tl h7 h8 ⊢
    linarith only [H1, H2, tT, tl, h3, h4, h5, h6, h7, h8, t0]

/-- **The first stage** on its range. -/
theorem tqFast_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) {x z : Binary64} (hx : Fin64 x)
    (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 4)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt (Real.tanh (val x))) :
    Fin64 (tqEndF (a64Sgn (tqTabF T x 0#64) x) (tqLF T x) z) ∧
      val (tqEndF (a64Sgn (tqTabF T x 0#64) x) (tqLF T x) z) =
        Model.roundAt fmt (Real.tanh (val x)) := by
  obtain ⟨fT, fl, t0, t1, l1, hV, -⟩ := tqV hT hx h1 h2
  exact tqEnd_spec fT fl t0 t1 l1 hV hz

/-- **`tanh` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem tqFn_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) {slow : Fn1D}
    (hS : TanhSpec64CR slow.run) (slowName name : String) :
    TanhSpec64CR (tqFn T slow slowName name).run := by
  rw [funext (tqFn_run T slow slowName name)]
  obtain ⟨hcr, hinf, hninf, hnan, h0⟩ := hS
  have wL : wordAbs wQuickLoT.toNat = 1 / 16 := by
    rw [show wQuickLoT.toNat = 0x3fb0000000000000 from rfl]; unfold wordAbs; norm_num
  have wH : wordAbs wQuickHiT.toNat = 4 := by
    rw [show wQuickHiT.toNat = 0x4010000000000000 from rfl]; unfold wordAbs; norm_num
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 4 ≤ |val x|) →
      tqF T slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · unfold tqF
    rcases quickShell_ge (lo := wQuickLoT) (by decide) (by decide) (by decide) wL wH
      (fun x => tqEndF (a64Sgn (tqTabF T x 0#64) x) (tqLF T x) (slow.run x)) slow.run x with
      ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact tqFast_spec hT hx hxl hxa (hcr x hx)
    · rw [he]; exact hcr x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

end Mathri.Sinh
