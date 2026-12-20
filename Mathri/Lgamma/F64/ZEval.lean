/-
The bound of a zero cell of the binary64 `lgamma` (`Mathri.Lgamma.zEv`): faithful, from the checks
`ZCert.cok` (the certificate) and `ZCert.wok` (the evaluation).
-/
module

public import Mathri.Lgamma.F64.ZCell
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real Mathri.F64 Mathri.Tgamma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Pow (pdTP)

set_option exponentiation.threshold 2000

private theorem b64 {v : ℝ} (h : |v| ≤ 2 ^ 64) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

private theorem qc {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

/-- A rounded operation: `2^-53` relative and `2^-1000` absolute. -/
private theorem rn {r : Binary64} {z : ℝ} (h : val r = Model.roundAt fmt z) :
    |val r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := h ▸ rerr z

private theorem rn_abs {r : Binary64} {z : ℝ} (h : val r = Model.roundAt fmt z) :
    |val r| ≤ 2 * |z| + 1 / 2 ^ 1000 := by
  have e := rn h
  have h1 := abs_sub_abs_le_abs_sub (val r) z
  have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 53 ≤ 1 by norm_num) (abs_nonneg z)
  linarith only [e, h1, h2]

set_option maxHeartbeats 400000 in
/-- **The last roundings**: `p + ((e + u·al) + (σ·ah + kw))`, with `p + e = u·ah` exactly, within
`Ku·B·H/2^101 + 3·2^-53·W + 6·2^-1000` of `u·(ah + al) + σ·ah + kw` before its last rounding. -/
theorem zTail (nf : Bool) {u sg ah al kw : Binary64} (fu : Fin64 u) (fsg : Fin64 sg) (fah : Fin64 ah)
    (fal : Fin64 al) (fkw : Fin64 kw) {H Ku B W : ℝ} (hu : |val u| ≤ Ku * H)
    (hu0 : 1 / 2 ^ 400 ≤ |val u|) (hKuH : Ku * H ≤ 1) (hsg : |val sg| ≤ Ku * H / 2 ^ 52)
    (hah : |val ah| ≤ B) (hah0 : 1 / 2 ^ 400 ≤ |val ah|) (hB : B ≤ 2 ^ 10)
    (hal : |val al| ≤ B / 2 ^ 53) (hkw : |val kw| ≤ W) (hW : W ≤ 1) :
    Fin64 (u * ah) ∧
      Fin64 ((pdTP nf u ah (u * ah) + u * al) + (sg * ah + kw)) ∧
      |val (u * ah) + val ((pdTP nf u ah (u * ah) + u * al) + (sg * ah + kw)) -
          (val u * (val ah + val al) + val sg * val ah + val kw)| ≤
        Ku * B * H / 2 ^ 101 + 3 / 2 ^ 53 * W + 6 / 2 ^ 1000 ∧
      |val (u * ah) + val ((pdTP nf u ah (u * ah) + u * al) + (sg * ah + kw))| ≤ 2 ^ 12 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hah
  have hW0 : 0 ≤ W := (abs_nonneg _).trans hkw
  have hKH0 : 0 ≤ Ku * H := (abs_nonneg _).trans hu
  have hu1 : |val u| ≤ 1 := hu.trans hKuH
  obtain ⟨fp, fe, ve⟩ := tg_tp nf fu fah hu0 (hu1.trans (by norm_num)) hah0
    (hah.trans (hB.trans (by norm_num)))
  set p := u * ah with hpd
  set e := pdTP nf u ah p with hed
  -- |u·ah|, |u·al|, |σ·ah|
  have hUA : |val u * val ah| ≤ Ku * H * B := by
    rw [abs_mul]; exact mul_le_mul hu hah (abs_nonneg _) hKH0
  have hUl : |val u * val al| ≤ Ku * H * B / 2 ^ 53 := by
    rw [abs_mul, mul_div_assoc]; exact mul_le_mul hu hal (abs_nonneg _) hKH0
  have hSA : |val sg * val ah| ≤ Ku * H * B / 2 ^ 52 := by
    rw [abs_mul]
    calc |val sg| * |val ah| ≤ Ku * H / 2 ^ 52 * B := mul_le_mul hsg hah (abs_nonneg _) (by positivity)
      _ = Ku * H * B / 2 ^ 52 := by ring
  have hKHB : Ku * H * B ≤ 2 ^ 10 := by
    have := mul_le_mul hKuH hB hB0 zero_le_one; linarith only [this]
  have hKHB0 : 0 ≤ Ku * H * B := mul_nonneg hKH0 hB0
  -- p and e
  have ep := rn (mul_val fp)
  have hpe : |val e| ≤ 1 / 2 ^ 53 * (Ku * H * B) + 1 / 2 ^ 1000 := by
    rw [ve, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left hUA (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [ep, this]
  -- m0 = u·al
  have fm0 : Fin64 (u * al) := mul_fin fu fal (b64 (by
    linarith only [hUl, hKHB, abs_nonneg (val u * val al)]))
  have e0 := rn (mul_val fm0)
  have hm0 := rn_abs (mul_val fm0)
  -- m3 = e + m0
  have fm3 : Fin64 (e + u * al) := add_fin fe fm0 (b64 (by
    have := abs_add_le (val e) (val (u * al)); linarith only [this, hpe, hm0, hUl, hKHB, hKHB0]))
  have e3 := rn (add_val fm3)
  have hm3 := rn_abs (add_val fm3)
  -- m1 = σ·ah
  have fm1 : Fin64 (sg * ah) := mul_fin fsg fah (b64 (by
    linarith only [hSA, hKHB, abs_nonneg (val sg * val ah)]))
  have e1 := rn (mul_val fm1)
  have hm1 := rn_abs (mul_val fm1)
  -- m2 = m1 + kw
  have fm2 : Fin64 (sg * ah + kw) := add_fin fm1 fkw (b64 (by
    have := abs_add_le (val (sg * ah)) (val kw); linarith only [this, hm1, hSA, hKHB, hkw, hW, hKHB0]))
  have e2 := rn (add_val fm2)
  have hm2 := rn_abs (add_val fm2)
  -- w = m3 + m2
  have hs3 := abs_add_le (val e) (val (u * al))
  have hs2 := abs_add_le (val (sg * ah)) (val kw)
  have fw : Fin64 ((e + u * al) + (sg * ah + kw)) := add_fin fm3 fm2 (b64 (by
    have := abs_add_le (val (e + u * al)) (val (sg * ah + kw))
    linarith only [this, hm3, hm2, hs3, hs2, hpe, hm0, hUl, hm1, hSA, hKHB, hKHB0, hkw, hW]))
  have ew := rn (add_val fw)
  refine ⟨fp, fw, ?_, ?_⟩
  · have hid : val p + val ((e + u * al) + (sg * ah + kw)) -
        (val u * (val ah + val al) + val sg * val ah + val kw) =
        (val ((e + u * al) + (sg * ah + kw)) - (val (e + u * al) + val (sg * ah + kw))) +
        (val (e + u * al) - (val e + val (u * al))) + (val (u * al) - val u * val al) +
        (val (sg * ah + kw) - (val (sg * ah) + val kw)) + (val (sg * ah) - val sg * val ah) := by
      rw [ve]; ring
    rw [hid]
    have a1 := abs_add_le ((val ((e + u * al) + (sg * ah + kw)) - (val (e + u * al) +
      val (sg * ah + kw))) + (val (e + u * al) - (val e + val (u * al))) +
      (val (u * al) - val u * val al) + (val (sg * ah + kw) - (val (sg * ah) + val kw)))
      (val (sg * ah) - val sg * val ah)
    have a2 := abs_add_le ((val ((e + u * al) + (sg * ah + kw)) - (val (e + u * al) +
      val (sg * ah + kw))) + (val (e + u * al) - (val e + val (u * al))) +
      (val (u * al) - val u * val al)) (val (sg * ah + kw) - (val (sg * ah) + val kw))
    have a3 := abs_add_le ((val ((e + u * al) + (sg * ah + kw)) - (val (e + u * al) +
      val (sg * ah + kw))) + (val (e + u * al) - (val e + val (u * al))))
      (val (u * al) - val u * val al)
    have a4 := abs_add_le (val ((e + u * al) + (sg * ah + kw)) - (val (e + u * al) +
      val (sg * ah + kw))) (val (e + u * al) - (val e + val (u * al)))
    have hw2 := abs_add_le (val (e + u * al)) (val (sg * ah + kw))
    -- the roundings, each `2^-53·|·| + 2^-1000`
    have k1 : 1 / 2 ^ 53 * |val (e + u * al) + val (sg * ah + kw)| ≤
        1 / 2 ^ 53 * (2 * (1 / 2 ^ 53 * (Ku * H * B) + 1 / 2 ^ 1000 +
          (2 * (Ku * H * B / 2 ^ 53) + 1 / 2 ^ 1000)) + 1 / 2 ^ 1000 +
          (2 * (2 * (Ku * H * B / 2 ^ 52) + 1 / 2 ^ 1000 + W) + 1 / 2 ^ 1000)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith only [hw2, hm3, hm2, hs3, hs2, hpe, hm0, hUl, hm1, hSA, hkw]
    have k2 : 1 / 2 ^ 53 * |val e + val (u * al)| ≤
        1 / 2 ^ 53 * (1 / 2 ^ 53 * (Ku * H * B) + 1 / 2 ^ 1000 +
          (2 * (Ku * H * B / 2 ^ 53) + 1 / 2 ^ 1000)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith only [hs3, hpe, hm0, hUl]
    have k3 : 1 / 2 ^ 53 * |val u * val al| ≤ 1 / 2 ^ 53 * (Ku * H * B / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left hUl (by norm_num)
    have k4 : 1 / 2 ^ 53 * |val (sg * ah) + val kw| ≤
        1 / 2 ^ 53 * (2 * (Ku * H * B / 2 ^ 52) + 1 / 2 ^ 1000 + W) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith only [hs2, hm1, hSA, hkw]
    have k5 : 1 / 2 ^ 53 * |val sg * val ah| ≤ 1 / 2 ^ 53 * (Ku * H * B / 2 ^ 52) :=
      mul_le_mul_of_nonneg_left hSA (by norm_num)
    linarith only [a1, a2, a3, a4, ew, e3, e0, e2, e1, k1, k2, k3, k4, k5, hKHB0, hW0]
  · have := abs_add_le (val p) (val ((e + u * al) + (sg * ah + kw)))
    have hp := rn_abs (mul_val fp)
    have hw' := rn_abs (add_val fw)
    have hw2 := abs_add_le (val (e + u * al)) (val (sg * ah + kw))
    linarith only [this, hp, hw', hw2, hm3, hm2, hs3, hs2, hpe, hm0, hUl, hm1, hSA, hkw, hW, hUA,
      hKHB, hKHB0]

/-! ## The cell -/

/-- `P(y) = y·A(y)`. -/
private theorem pP_eq (z : ZCert) {wh wl : ℕ} (hq : dq wh + dq wl = dq (z.ws.getD 2 0))
    (hlen : 2 < z.ws.length) (y : ℝ) : pv z.P y = y * pv (z.dc wh wl).P y := by
  have hd : z.ws.drop 2 = z.ws.getD 2 0 :: z.ws.drop 3 := by
    rw [List.getD_eq_getElem _ _ hlen]; exact List.drop_eq_getElem_cons hlen
  have hq' : ((dq (z.ws.getD 2 0) : ℚ) : ℝ) = (dq wh : ℝ) + dq wl := by rw [← hq]; push_cast; ring
  simp only [ZCert.P, ZCert.a1, ZCert.qs, hd, DCell.P, DCell.w, DCell.qs, ZCert.dc, List.map_cons,
    pv_cons]
  simp only [List.cons_append, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
    List.drop_zero, List.nil_append]
  push_cast
  rw [hq']
  ring

set_option maxHeartbeats 1000000 in
/-- **A zero cell is faithful**: on `|x - ch| ≤ ρ` (and `x ≠ ch` when `cl = 0`), the cell is within
one ulp of `log |Γ(x)|`. -/
theorem zEv_spec (nf : Bool) (z : ZCert) {wh wl : ℕ} (hc : z.cok = true) (hw : z.wok wh wl = true)
    {x : Binary64} (fx : Fin64 x) (hin : |val x - dq z.ch| ≤ dq z.rw)
    (hne : dq z.cl = 0 → val x ≠ dq z.ch) :
    Fin64 (zEv nf (f64w z.ch) (f64w z.cl) (f64w z.Sw) (f64w z.kw) (z.dc wh wl) x) ∧
      |val (zEv nf (f64w z.ch) (f64w z.cl) (f64w z.Sw) (f64w z.kw) (z.dc wh wl) x) -
        lgam (val x)| ≤ ulp (lgam (val x)) := by
  obtain ⟨hok, hE1, hKb, hM, hkw⟩ := ZCert.cok_spec z hc
  obtain ⟨hdok, hq, hlen, hSw, hfkw, -, -, -, -, hdm, -, -, hLA, -, hC1, hC0, hAhB, hKW⟩ :=
    ZCert.wok_parts hw
  obtain ⟨fs, vs, fe, hsum, hHlo, hHhi⟩ := z_split z hc hw fx hin hne
  set e := z.dc wh wl with hed
  set h := val x - z.c with hhd
  set H := |h| with hHd
  -- constants
  have hS : (z.S : ℝ) = 2 ^ z.s := by unfold ZCert.S; push_cast; ring
  obtain ⟨fS, vS⟩ := of_decodes hSw
  rw [hS] at vS
  obtain ⟨fkw, vkw⟩ := of_decodes (decodes_dq hfkw)
  have hS1 : (1 : ℝ) ≤ 2 ^ z.s := one_le_pow₀ (by norm_num)
  have hdm' := qc hdm; push_cast at hdm'
  have hH0 : 1 / 2 ^ 300 ≤ H := hdm'.trans hHlo
  have hR0 : (0 : ℝ) ≤ z.R := (abs_nonneg _).trans hHhi
  have hRu : (e.R : ℝ) = 2 ^ z.s * (1 + 1 / 2 ^ 52) * z.R := by
    rw [hed]; unfold ZCert.dc; push_cast [hS]; ring
  have hRu' : (z.Ru : ℝ) = e.R := by rw [hRu]; unfold ZCert.Ru ZCert.Ku; push_cast [hS]; ring
  have hRle : (e.R : ℝ) ≤ 1 / 2 := by
    simp only [DCell.ok, Bool.and_eq_true, decide_eq_true_eq] at hdok
    exact qc hdok.2 |>.trans (by norm_num)
  -- hs, h2: |h2| ≤ 2^-52·H, |hs| ≤ (1 + 2^-52)·H, |hs| ≥ H/2
  set h1 := x - f64w z.ch
  set hs := h1 - f64w z.cl with hsd
  set h2 := (h1 - hs) - f64w z.cl with h2d
  have ehs := rn vs
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ H / 2 ^ 600 := by
    have : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 300 / 2 ^ 700 := by norm_num
    rw [this]; linarith only [hH0]
  have hh2 : |val h2| ≤ H / 2 ^ 52 := by
    have : val h2 = -(val hs - h) := by linarith only [hsum]
    rw [this, abs_neg]; linarith only [ehs, hη]
  have hhs : |val hs| ≤ (1 + 1 / 2 ^ 52) * H := by
    have := abs_sub_abs_le_abs_sub (val hs) h; linarith only [this, ehs, hη]
  have hhs0 : H / 2 ≤ |val hs| := by
    have := abs_sub_abs_le_abs_sub h (val hs); rw [abs_sub_comm h (val hs)] at this
    linarith only [this, ehs, hη]
  -- u = S·hs, σ = S·h2
  have hHR : (1 + 1 / 2 ^ 52) * H ≤ 1 := by
    have : (2 : ℝ) ^ z.s * (1 + 1 / 2 ^ 52) * H ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hHhi (by positivity : (0 : ℝ) ≤ 2 ^ z.s * (1 + 1 / 2 ^ 52))
      rw [← hRu] at this; linarith only [this, hRle]
    have h3 : (1 + 1 / 2 ^ 52) * H ≤ 2 ^ z.s * (1 + 1 / 2 ^ 52) * H := by
      have := mul_le_mul_of_nonneg_right hS1 (by positivity : (0 : ℝ) ≤ (1 + 1 / 2 ^ 52) * H)
      linarith only [this]
    linarith only [this, h3]
  obtain ⟨fu, vu⟩ := mul_pow2 fs fS vS (by
    have : |val hs| * 2 ^ z.s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hhs (by positivity : (0 : ℝ) ≤ 2 ^ z.s)
      have h5 : (2 : ℝ) ^ z.s * (1 + 1 / 2 ^ 52) * H ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hHhi (by positivity : (0 : ℝ) ≤ 2 ^ z.s * (1 + 1 / 2 ^ 52))
        rw [← hRu] at this; linarith only [this, hRle]
      linarith only [this, h5]
    linarith only [this])
  obtain ⟨fsg, vsg⟩ := mul_pow2 fe fS vS (by
    have := mul_le_mul_of_nonneg_right hh2 (by positivity : (0 : ℝ) ≤ 2 ^ z.s)
    have h5 : (2 : ℝ) ^ z.s * (1 + 1 / 2 ^ 52) * H ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hHhi (by positivity : (0 : ℝ) ≤ 2 ^ z.s * (1 + 1 / 2 ^ 52))
      rw [← hRu] at this; linarith only [this, hRle]
    have h6 : 0 ≤ (2 : ℝ) ^ z.s * H := by positivity
    nlinarith only [this, h5, h6])
  set u := hs * f64w z.Sw with hud
  set Ku : ℝ := 2 ^ z.s * (1 + 1 / 2 ^ 52) with hKud
  have hu : |val u| ≤ Ku * H := by
    rw [vu, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ z.s), hKud]
    have := mul_le_mul_of_nonneg_right hhs (by positivity : (0 : ℝ) ≤ 2 ^ z.s); linarith only [this]
  have hu0 : 2 ^ z.s * H / 2 ≤ |val u| := by
    rw [vu, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ z.s)]
    have := mul_le_mul_of_nonneg_right hhs0 (by positivity : (0 : ℝ) ≤ 2 ^ z.s); linarith only [this]
  have hSH : H / 2 ≤ 2 ^ z.s * H / 2 := by
    have := mul_le_mul_of_nonneg_right hS1 (abs_nonneg h); linarith only [this]
  have hu400 : 1 / 2 ^ 400 ≤ |val u| := by
    have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 300 / 2 := by norm_num
    linarith only [this, hH0, hSH, hu0]
  have huR : |val u| ≤ e.R := by
    calc |val u| ≤ Ku * H := hu
      _ ≤ Ku * z.R := mul_le_mul_of_nonneg_left hHhi (by positivity)
      _ = e.R := by rw [hRu, hKud]
  have hsg : |val (h2 * f64w z.Sw)| ≤ Ku * H / 2 ^ 52 := by
    rw [vsg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ z.s)]
    have := mul_le_mul_of_nonneg_right hh2 (by positivity : (0 : ℝ) ≤ 2 ^ z.s)
    have h7 : (2 : ℝ) ^ z.s * H / 2 ^ 52 ≤ Ku * H / 2 ^ 52 := by
      rw [hKud]; have : 0 ≤ (2 : ℝ) ^ z.s * H := by positivity
      nlinarith only [this]
    linarith only [this, h7]
  have hY : val u + val (h2 * f64w z.Sw) = 2 ^ z.s * h := by rw [vu, vsg, ← hsum]; ring
  -- the double-double `A(u)`
  obtain ⟨fa1, fa2, eA, hlA⟩ := DCell.ok_spec hdok .nearest fu huR (Or.inr (by
    rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 by norm_num]; exact hu400))
  set a := e.eval .nearest u with had
  set A := pv e.P (val u) with hAd
  have hAB : |A| ≤ pabs e.P e.R := abs_pv_le huR _
  have hAlo : (z.Alo wh wl : ℝ) ≤ |A| := by
    have hP : e.P = (dq (e.w 0) + dq (e.w 1)) :: (e.P.drop 1) := rfl
    have h0 : (dq (e.w 0) : ℚ) = dq (z.ws.getD 0 0) := rfl
    have h1' : (dq (e.w 1) : ℚ) = dq (z.ws.getD 1 0) := rfl
    have hq := abs_pv_le huR (e.P.drop 1)
    rw [hAd, hP, pv_cons]
    have hRq : z.Ru = e.R := by rw [hed]; rfl
    unfold ZCert.Alo; rw [← hed, hRq]; push_cast; rw [← h0, ← h1']
    set T := val u * pv (e.P.drop 1) (val u)
    have k1 := abs_sub_abs_le_abs_sub ((dq (e.w 0) : ℝ) + dq (e.w 1)) (-T)
    simp only [abs_neg, sub_neg_eq_add] at k1
    have k2 : |T| ≤ e.R * pabs (e.P.drop 1) e.R := by
      rw [abs_mul]; exact mul_le_mul huR hq (abs_nonneg _) ((abs_nonneg _).trans huR)
    have k4 := abs_sub ((dq (e.w 0) : ℝ) + dq (e.w 1)) (dq (e.w 1))
    rw [add_sub_cancel_right] at k4
    linarith only [k1, k2, k4]
  -- normalization: ah + al = a.1 + a.2
  have eA' : |val a.1 + val a.2 - A| ≤ (e.E : ℝ) := eA
  have hLA' := qc hLA; push_cast at hLA'
  have hE0 : (0 : ℝ) ≤ e.E := (abs_nonneg _).trans eA'
  have hL0 : (0 : ℝ) ≤ e.L := (abs_nonneg _).trans hlA
  have hs1 : (e.L : ℝ) + 1 / 2 ^ 300 ≤ |val a.1| := by
    have k1 := abs_sub_abs_le_abs_sub (val a.1 + val a.2) (val a.2)
    rw [add_sub_cancel_right] at k1
    have k2 := abs_sub_abs_le_abs_sub A (val a.1 + val a.2)
    rw [abs_sub_comm A] at k2
    linarith only [k1, k2, eA', hlA, hLA', hAlo]
  have hAB' : |val a.1 + val a.2| ≤ pabs e.P e.R + e.E := by
    have := abs_sub_abs_le_abs_sub (val a.1 + val a.2) A; linarith only [this, eA', hAB]
  have hAhB' := qc hAhB; push_cast at hAhB'
  have hAhBd : ((z.AhB wh wl : ℚ) : ℝ) = 2 * (pabs e.P e.R + e.E) := by
    have hRq : z.Ru = e.R := by rw [hed]; rfl
    unfold ZCert.AhB ZCert.AB; rw [← hed, hRq]; push_cast; ring
  have hABlo : (1 : ℝ) / 2 ^ 300 ≤ pabs e.P e.R := by linarith only [hAB, hAlo, hLA', hL0, hE0]
  obtain ⟨fah, vah, fal, val'⟩ := tg_f2s fa1 fa2 (by
    have := abs_sub_abs_le_abs_sub (val a.1) (val a.1 + val a.2)
    rw [show val a.1 - (val a.1 + val a.2) = -val a.2 by ring, abs_neg] at this
    linarith only [this, hlA, hAB', hAhB', hAhBd, hLA', hAlo, hAB, hE0])
    (by linarith only [hs1, hlA]) (by linarith only [hs1, hL0])
  set ah := a.1 + a.2 with hahd
  set al := (a.1 - ah) + a.2 with hald
  have eah := rn vah
  have hal : |val al| ≤ (z.AhB wh wl : ℝ) / 2 ^ 53 := by
    rw [val', hAhBd, abs_sub_comm]
    have : (1 : ℝ) / 2 ^ 1000 ≤ (pabs e.P e.R + e.E) / 2 ^ 53 := by
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 / 2 ^ 53 := by norm_num
      linarith only [this, hABlo, hE0]
    have k := mul_le_mul_of_nonneg_left hAB' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [eah, k, this]
  have hah : |val ah| ≤ (z.AhB wh wl : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val ah) (val a.1 + val a.2)
    rw [hAhBd]; linarith only [this, eah, hAB', hABlo, hE0]
  have hah0 : 1 / 2 ^ 400 ≤ |val ah| := by
    have k1 := abs_sub_abs_le_abs_sub (val a.1 + val a.2) (val ah)
    rw [abs_sub_comm] at k1
    have k2 := abs_sub_abs_le_abs_sub A (val a.1 + val a.2)
    rw [abs_sub_comm A] at k2
    have k3 : 1 / 2 ^ 53 * |val a.1 + val a.2| ≤ 1 / 2 ^ 53 * 2 ^ 10 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith only [hAhB', hAhBd, hAB']
    linarith only [k1, k2, k3, eah, eA', hLA', hAlo, hL0]
  -- the last roundings
  have hKuH : Ku * H ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hHhi (by positivity : (0 : ℝ) ≤ Ku)
    rw [hRu] at hRle; linarith only [this, hRle]
  have hkwB : |val (f64w z.kw)| ≤ (z.kbb + z.ekb : ℚ) := by
    rw [vkw]; push_cast
    have := abs_sub_abs_le_abs_sub (dq z.kw : ℝ) (lgam z.c)
    have k := ZCert.kb_spec z hok
    have k1 := qc hKb
    linarith only [this, hkw, k, k1]
  have hKW' : ((z.kbb + z.ekb : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hKW
  obtain ⟨fp, fw, ew, hv12⟩ := zTail nf fu fsg fah fal fkw hu hu400 hKuH hsg hah hah0 hAhB' hal hkwB
    hKW'
  -- the value
  unfold zEv
  dsimp only
  rw [← hsd, ← h2d, ← hud, ← had, ← hahd, ← hald]
  set w := (pdTP nf u ah (u * ah) + u * al) + ((h2 * f64w z.Sw) * ah + f64w z.kw) with hwd
  have fy : Fin64 (u * ah + w) := add_fin fp fw (b64 (hv12.trans (by norm_num)))
  refine ⟨fy, ?_⟩
  rw [add_val fy]
  apply faithful
  -- |v - f| ≤ C1·H + C0
  set sg := h2 * f64w z.Sw
  have hSh : (z.S : ℝ) * h = val u + val sg := by rw [hS, hY]
  have hxc : val x = z.c + h := by rw [hhd]; ring
  have htm := ZCert.tm_spec z hok hHhi
  have hms := ZCert.m_spec z hHhi
  rw [hSh] at htm hms
  rw [pP_eq z hq hlen] at htm hms
  rw [← hed] at htm hms
  have hYR : |val u + val sg| ≤ e.R := by
    rw [← hSh, hS, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ z.s)]
    have := mul_le_mul_of_nonneg_left hHhi (by positivity : (0 : ℝ) ≤ 2 ^ z.s)
    have k : (2 : ℝ) ^ z.s * z.R ≤ e.R := by
      rw [hRu, hKud]
      have h0 : 0 ≤ (2 : ℝ) ^ z.s * z.R := by positivity
      have : (2 : ℝ) ^ z.s * (1 + 1 / 2 ^ 52) * z.R = 2 ^ z.s * z.R + 2 ^ z.s * z.R / 2 ^ 52 := by ring
      linarith only [this, h0]
    linarith only [this, k]
  have hlip := abs_pv_sub_le hYR huR e.P
  rw [add_sub_cancel_left] at hlip
  set AY := pv e.P (val u + val sg)
  have hplip0 : (0 : ℝ) ≤ plip e.P e.R := by
    exact_mod_cast plip_nonneg (by exact_mod_cast (abs_nonneg _).trans huR) e.P
  have hsum2 : val ah + val al = val a.1 + val a.2 := by rw [val']; ring
  -- the pieces
  have hKu0 : 0 ≤ Ku := by positivity
  have t1 : |val u * (val a.1 + val a.2 - A)| ≤ Ku * H * e.E := by
    rw [abs_mul]; exact mul_le_mul hu eA' (abs_nonneg _) (by positivity)
  have t2 : |val sg * (val ah - A)| ≤ Ku * H / 2 ^ 52 * (e.E + z.AhB wh wl / 2 ^ 53) := by
    rw [abs_mul]
    have : |val ah - A| ≤ e.E + z.AhB wh wl / 2 ^ 53 := by
      have e1 : val ah - A = (val a.1 + val a.2 - A) - val al := by rw [← hsum2]; ring
      rw [e1]; have := abs_sub (val a.1 + val a.2 - A) (val al); linarith only [this, eA', hal]
    exact mul_le_mul hsg this (abs_nonneg _) (by positivity)
  have t3 : |(val u + val sg) * (AY - A)| ≤ e.R * (plip e.P e.R * (Ku * H / 2 ^ 52)) := by
    rw [abs_mul]
    refine mul_le_mul hYR (hlip.trans ?_) (abs_nonneg _) ((abs_nonneg _).trans huR)
    exact mul_le_mul_of_nonneg_left hsg hplip0
  have hE1' := qc hE1
  have t5 : (z.E1 : ℝ) * H ≤ z.e1b * H := mul_le_mul_of_nonneg_right hE1' (abs_nonneg _)
  have hid : val (u * ah) + val w - lgam (val x) =
      (val (u * ah) + val w - (val u * (val ah + val al) + val sg * val ah + val (f64w z.kw))) +
        val u * (val a.1 + val a.2 - A) + val sg * (val ah - A) - (val u + val sg) * (AY - A) +
        (val (f64w z.kw) - lgam z.c) - (lgam (z.c + h) - lgam z.c - (val u + val sg) * AY) := by
    rw [hsum2, hxc]; ring
  have hfin : |val (u * ah) + val w - lgam (val x)| ≤
      Ku * H * e.E + Ku * H / 2 ^ 52 * (e.E + z.AhB wh wl / 2 ^ 53) +
        e.R * (plip e.P e.R * (Ku * H / 2 ^ 52)) + z.e1b * H +
        (Ku * z.AhB wh wl * H / 2 ^ 101 + 3 / 2 ^ 53 * (z.kbb + z.ekb : ℚ) + 6 / 2 ^ 1000) +
        z.ekb := by
    rw [hid]
    have a1 := abs_add_le ((val (u * ah) + val w - (val u * (val ah + val al) + val sg * val ah +
      val (f64w z.kw))) + val u * (val a.1 + val a.2 - A) + val sg * (val ah - A) -
      (val u + val sg) * (AY - A) + (val (f64w z.kw) - lgam z.c))
      (-(lgam (z.c + h) - lgam z.c - (val u + val sg) * AY))
    rw [← sub_eq_add_neg, abs_neg] at a1
    have a2 := abs_add_le ((val (u * ah) + val w - (val u * (val ah + val al) + val sg * val ah +
      val (f64w z.kw))) + val u * (val a.1 + val a.2 - A) + val sg * (val ah - A) -
      (val u + val sg) * (AY - A)) (val (f64w z.kw) - lgam z.c)
    have a3 := abs_sub ((val (u * ah) + val w - (val u * (val ah + val al) + val sg * val ah +
      val (f64w z.kw))) + val u * (val a.1 + val a.2 - A) + val sg * (val ah - A))
      ((val u + val sg) * (AY - A))
    have a4 := abs_add_le ((val (u * ah) + val w - (val u * (val ah + val al) + val sg * val ah +
      val (f64w z.kw))) + val u * (val a.1 + val a.2 - A)) (val sg * (val ah - A))
    have a5 := abs_add_le (val (u * ah) + val w - (val u * (val ah + val al) + val sg * val ah +
      val (f64w z.kw))) (val u * (val a.1 + val a.2 - A))
    have hkw' : |val (f64w z.kw) - lgam z.c| ≤ z.ekb := by rw [vkw]; exact hkw
    have htm' : |lgam (z.c + h) - lgam z.c - (val u + val sg) * AY| ≤ z.E1 * H := htm
    linarith only [a1, a2, a3, a4, a5, ew, t1, t2, t3, t5, hkw', htm']
  -- the budget: `2^-54·|log |Γ(x)||`
  have hC1' := qc hC1; have hC0' := qc hC0
  have hRq : (z.Ru : ℝ) = e.R := hRu'
  have hC1e : ((z.C1 wh wl : ℚ) : ℝ) * H = Ku * H * e.E + Ku * H / 2 ^ 52 * e.E +
      e.R * (plip e.P e.R * (Ku * H / 2 ^ 52)) + z.e1b * H + Ku * z.AhB wh wl * H / 2 ^ 100 := by
    have hRq' : z.Ru = e.R := by rw [hed]; rfl
    unfold ZCert.C1; rw [← hed, hRq']; push_cast
    rw [show ((z.Ku : ℚ) : ℝ) = Ku by unfold ZCert.Ku; push_cast [hS]; rfl]
    ring
  set K : ℝ := (((z.M - z.e1b) / 2 ^ 54 : ℚ) : ℝ) with hKd
  have hKC : (z.C1 wh wl : ℝ) ≤ K := hC1'
  have hdK : (z.dmin : ℝ) * (K - z.C1 wh wl) ≤ H * (K - z.C1 wh wl) :=
    mul_le_mul_of_nonneg_right hHlo (by linarith only [hKC])
  have hC0e : ((z.C0 + z.kbb / 2 ^ 54 : ℚ) : ℝ) ≤ (z.dmin : ℝ) * (K - z.C1 wh wl) := by
    rw [hKd]; push_cast at hC0' ⊢; exact hC0'
  have hC0d : ((z.C0 + z.kbb / 2 ^ 54 : ℚ) : ℝ) =
      7 / 2 ^ 1000 + 3 / 2 ^ 53 * ((z.kbb + z.ekb : ℚ) : ℝ) + z.ekb + z.kbb / 2 ^ 54 := by
    unfold ZCert.C0; push_cast; ring
  have hAhB0 : (0 : ℝ) ≤ z.AhB wh wl := (abs_nonneg _).trans hah
  have hextra : Ku * H / 2 ^ 52 * (z.AhB wh wl / 2 ^ 53) + Ku * z.AhB wh wl * H / 2 ^ 101 ≤
      Ku * z.AhB wh wl * H / 2 ^ 100 := by
    have : 0 ≤ Ku * z.AhB wh wl * H := by positivity
    have e1 : Ku * H / 2 ^ 52 * (z.AhB wh wl / 2 ^ 53) = Ku * z.AhB wh wl * H / 2 ^ 105 := by ring
    rw [e1]; linarith only [this]
  have hpart : |val (u * ah) + val w - lgam (val x)| ≤ K * H - z.kbb / 2 ^ 54 := by
    have e2 : Ku * H / 2 ^ 52 * (e.E + z.AhB wh wl / 2 ^ 53) =
        Ku * H / 2 ^ 52 * e.E + Ku * H / 2 ^ 52 * (z.AhB wh wl / 2 ^ 53) := by ring
    have e3 : (z.kbb / 2 ^ 54 : ℝ) = ((z.kbb : ℚ) : ℝ) / 2 ^ 54 := rfl
    linarith only [hfin, e2, hextra, hC1e, hdK, hC0e, hC0d]
  -- |f| ≥ (M - e1b)·H - kbb
  have hkb := ZCert.kb_spec z hok
  have hKb' := qc hKb
  have hf : (z.M : ℝ) * H - z.E1 * H - z.Kb ≤ |lgam (val x)| := by
    rw [hxc]
    have k1 := abs_sub_abs_le_abs_sub ((val u + val sg) * AY) ((val u + val sg) * AY - lgam (z.c + h))
    rw [sub_sub_cancel] at k1
    have k2 := abs_sub (-(lgam (z.c + h) - lgam z.c - (val u + val sg) * AY)) (lgam z.c)
    rw [abs_neg, show -(lgam (z.c + h) - lgam z.c - (val u + val sg) * AY) - lgam z.c =
      (val u + val sg) * AY - lgam (z.c + h) by ring] at k2
    have htm' : |lgam (z.c + h) - lgam z.c - (val u + val sg) * AY| ≤ z.E1 * H := htm
    linarith only [k1, k2, hms, htm', hkb]
  have hKe : K * H - z.kbb / 2 ^ 54 ≤ |lgam (val x)| / 2 ^ 54 := by
    rw [hKd]; push_cast
    have : ((z.M : ℝ) - z.e1b) / 2 ^ 54 * H = ((z.M : ℝ) * H - z.e1b * H) / 2 ^ 54 := by ring
    rw [this]
    have : ((z.M : ℝ) * H - z.e1b * H - z.kbb) / 2 ^ 54 ≤ |lgam (val x)| / 2 ^ 54 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith only [hf, t5, hKb']
    linarith only [this]
  have hulp := ulp_ge (lgam (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hulp
  linarith only [hpart, hKe, hulp]

end Mathri.Lgamma
