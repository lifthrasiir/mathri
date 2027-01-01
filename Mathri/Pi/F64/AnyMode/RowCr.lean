/-
`mathri_sinpi_cr` and `mathri_cospi_cr` in the directed modes with FMA: the programs of `Mathri.Pi.F64.AnyMode.RowFn`
with `Mathri.F64.zivDD` as the last step, the value rounded in the mode or NaN, on every finite `x` (`sinpi`: from
`2^-1022`). Below `2^-60`, `sinpi` is `fma(x, πh, x·πl)`, if the rounding test of `π·(x·2^560)` as a double-double passes:
the test is off the path of the result. Below `2^-960`, where `x·πl` would be subnormal, the rounded double-double is
scaled back (`Mathri.Pi.piTinyR`). From `2^53` on `x` is an even integer. No axiom. `sinCrRow_spec` holds in round-to-nearest too, where the far path of `_cr`
uses it (`Mathri.Pi.F64.RowFar`).
-/
module

public import Mathri.Pi.F64.AnyMode.RowSpec
public import Mathri.Pi.F64.AnyMode.NoFma.Tiny
public import Mathri.Sin.F64.AnyMode.NoFma.Spec
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.ModeZiv

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The ends -/

/-- `|x|` below `2^-60`, on `x`. -/
def rowIsTinyIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.and (.bits64 x) (.word 0x7fffffffffffffff#64)) (.word wAnPiTiny)

/-- `2^-960`. -/
def wRowSub : BitVec 64 := 0x03f0000000000000#64

/-- `x` below `2^-60`, else the zero of its sign. -/
def rowA (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    (if alt64Cond wAnPiTiny x then 0xffffffffffffffff#64 else 0x8000000000000000#64)).toNat

/-- `π·a`, rounded once in effect. -/
def rowPiA (m : Mode) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.fma a (ExecFloat.Binary.ofNatBits wAnPIh) (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wAnPIl) m) m

/-- The rounding test of `π·a`. -/
def rowPiOK (m : Mode) (a : Binary64) : Prop :=
  zivEq m (ExecFloat.Binary.mul (piTinyH m (piUp m a)) (ExecFloat.Binary.ofNatBits wAnE) m) (piTinyH m (piUp m a))
    (piTinyL m (piUp m a) true)

noncomputable instance (m : Mode) (a : Binary64) : Decidable (rowPiOK m a) := by unfold rowPiOK; infer_instance

/-- `sin(πx)` rounded in the mode or NaN, outside `[2^-60, 2^53)`. -/
noncomputable def sinCrEnds (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wRowSub x then piTinyR m wAnE x true
  else if rowPiOK m (rowA x) then rowPiA m (rowA x)
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `sinCrEnds`. -/
def sinCrEndsIR : Exp [.f64] .f64 :=
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wRowSub)) false)
    (piNfTiny (.bconst true) (v# 0) (.let_ "z" (zivDDNIR wAnE) (.mul64 (v# 0) (.f64 wPiNfDown))) true) <|
  .note (.rem "Below 2^-60, sin(pi*x) rounds as pi*x. From 2^53 on x is an even integer: pi times the zero of its sign.") <|
  .let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.ite (rowIsTinyIR (v# 0)) (.word 0xffffffffffffffff#64)
    (.word 0x8000000000000000#64)))) <|
  .let_ "y" (.fma64 (v# 0) (.f64 wAnPIh) (.mul64 (v# 0) (.f64 wAnPIl))) <|
  .note (.rem "The rounding test, on th + tl = pi*a*2^560, where no part is subnormal.") <|
  .let_ "X" (.mul64 (v# 1) (.f64 wPiNfUp)) <|
  .let_ "th" (.mul64 (v# 0) (.f64 wAnPIh)) <|
  .let_ "tl" (.fma64 (v# 1) (.f64 wAnPIl) (.fma64 (v# 1) (.f64 wAnPIh) (.neg64 (v# 0)))) <|
  .let_ "w" (.mul64 (v# 1) (.f64 wAnE)) <|
  .ite (.expect (.eq (.bits64 (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))) (.bits64 (.add64 (v# 2) (.add64 (v# 1) (v# 0))))) true)
    (v# 4) (.ofBits64 (.word 0x7ff8000000000000#64))

theorem sinCrEndsIR_evalM (m : Mode) (x : Binary64) :
    sinCrEndsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = sinCrEnds m x := by
  have e1 : ∀ x : Binary64, (piNfTiny (.bconst true) (v# 0) (.let_ "z" (zivDDNIR wAnE) (.mul64 (v# 0) (.f64 wPiNfDown))) true :
      Exp [.f64] .f64).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = piTinyR m wAnE x true := fun x => by
    simp only [piNfTiny, Exp.evalM, Env.get, maIR_evalM, peIR_evalM, zivDDNIR_evalM,
      ite_true, piTinyR, piTinyH, piTinyL, piUp]
  unfold sinCrEnds
  simp only [sinCrEndsIR, rowIsTinyIR, Exp.evalM, Env.get, decide_eq_true_eq, e1]
  rfl

/-- `cos(πx)` rounded in a directed mode outside `[2^-30, 2^53)`: `1`, or `1 - 2^-60` for a tiny `x ≠ 0`. -/
def cosCrEnds (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wAnOne)
    (if (piAx x - 1#64).toNat < (wAnCosTiny - 1#64).toNat then ExecFloat.Binary.ofNatBits wAnEps
      else ExecFloat.Binary.ofNatBits 0) m

/-- `cosCrEnds`. -/
def cosCrEndsIR : Exp [.f64] .f64 :=
  .note (.rem "From 2^53 on and at 0 the value is 1. Below 2^-30 it is just below 1: 1 - 2^-60 rounds alike.") <|
  .sub64 (.f64 wAnOne) (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
    (.word (wAnCosTiny - 1#64))) (.f64 wAnEps) (.f64 0))

theorem cosCrEndsIR_evalM (m : Mode) (x : Binary64) :
    cosCrEndsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = cosCrEnds m x := by
  simp only [cosCrEndsIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-! ## The last step -/

private theorem wE_val : Fin64 (ExecFloat.Binary.ofNatBits wAnE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wAnE : Binary64) = 384 / 2 ^ 69 := by
  have := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

private theorem ziv_near (m : Mode) {h l : Binary64} {v : ℝ} (H : RowNear h l v) :
    zivDD m (ExecFloat.Binary.ofNatBits wAnE) h l = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m v (zivDD m (ExecFloat.Binary.ofNatBits wAnE) h l) := by
  refine zivDD_spec m H.fh H.fl wE_val.1 wE_val.2 (by norm_num) (B := 336 / 2 ^ 69) (by norm_num) (by norm_num)
    H.err H.hl (le_trans ?_ H.lo) (H.hi.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-! ## The programs -/

/-- `sinpi` rounded in the mode or NaN. -/
def sinCrRowFn (W : List (BitVec 64)) (name : String) : Fn1D := sinpiRowFn W (zivDDIR wAnE) sinCrEndsIR name
/-- `cospi` rounded in a directed mode or NaN. -/
def cosCrRowFn (W : List (BitVec 64)) (name : String) : Fn1D := cospiRowFn W (zivDDIR wAnE) cosCrEndsIR name

private theorem rowA_zero (m : Mode) : ∀ w : ℕ, w = 0 ∨ w = 2 ^ 63 →
    ExecFloat.Binary.toNatBits (rowPiA m (ExecFloat.Binary.ofNatBits w : Binary64)) = w := by
  unfold rowPiA
  rintro w (rfl | rfl) <;> cases m <;> decide +kernel

/-- Where the test passes, every real close to `h + l` rounds to the same number. -/
private theorem ziv_pass {m : Mode} {h l : Binary64} {v e B : ℝ}
    (H : NearDD (ExecFloat.Binary.ofNatBits wAnE) h l v e B)
    (hc : zivEq m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wAnE) m) h l) :
    val (lbDD m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wAnE) m) h l) = Model.roundAt fmt v m := by
  have big : 16 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g900 : OnGrid ((2 : ℝ) ^ (900 : ℤ)) := by simpa using onGrid_of_int 1 900 (by norm_num) (by norm_num)
  have p1 : (1 : ℝ) ≤ 2 ^ (900 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have rb : |Model.roundAt fmt v m| ≤ 2 ^ (900 : ℤ) := by
    have b := abs_le.1 H.h2
    exact abs_le.2 (roundAtM_between m (onGrid_neg g900) g900 b.1 b.2)
  have rM : |Model.roundAt fmt v m| ≤ maxR := by
    refine rb.trans ?_
    rw [maxR, posMax_eq]
    have h1 : (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 := two_zpow_pos (971 : ℤ)
    linarith only [h1, h2]
  have hv := H.hv
  have hl := H.hl
  have h2 := H.h2
  have hB : B ≤ 1 := by
    have := H.hBe; have := H.he1; linarith only [H.hBe, H.he1]
  have v0 := abs_nonneg v
  have hB' := mul_le_mul_of_nonneg_right hB v0
  have l1 : |val l| ≤ 2 ^ (900 : ℤ) := by linarith only [hl, h2, v0]
  have h1 : |val h| ≤ 3 * 2 ^ (900 : ℤ) := by
    have a := abs_le_of_sub hv
    have b := abs_sub (val h + val l) (val l)
    rw [add_sub_cancel_right] at b
    linarith only [a, b, hB', l1, h2]
  have hE := wE_val
  have wb : |val h * val (ExecFloat.Binary.ofNatBits wAnE : Binary64)| ≤ 2 ^ (900 : ℤ) := by
    rw [hE.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 384 / 2 ^ 69)]
    linarith only [h1, p1]
  have near : ∀ {z : ℝ} {c : ℝ}, 1 ≤ c → |z| ≤ c * 2 ^ (900 : ℤ) → |Model.roundAt fmt z m| ≤ 2 * (c * 2 ^ (900 : ℤ)) := by
    intro z c hc' hz
    have a := abs_le_of_sub (weakenM (roundAtM_err m z))
    have z0 := abs_nonneg z
    have c1 : 2 ^ (900 : ℤ) ≤ c * 2 ^ (900 : ℤ) := le_mul_of_one_le_left (two_zpow_pos _).le hc'
    generalize (2 : ℝ) ^ (900 : ℤ) = M at hz c1 p1 ⊢
    linarith only [a, z0, hz, c1, p1]
  obtain ⟨fw, vw⟩ := mulM_spec m H.fh hE.1 (wb.trans (by linarith only [big, p1]))
  have bw := near (c := 1) le_rfl (by rw [one_mul]; exact wb)
  rw [← vw] at bw
  have s1 : |val l - val (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wAnE) m)| ≤ 3 * 2 ^ (900 : ℤ) := by
    refine (abs_sub _ _).trans ?_; linarith only [l1, bw]
  obtain ⟨fs, vs⟩ := subM_spec m H.fl fw (s1.trans (by linarith only [big, p1]))
  have bs := near (c := 3) (by norm_num) s1
  rw [← vs] at bs
  obtain ⟨fl, -⟩ := addM_spec m H.fh fs (by
    refine (abs_add_le _ _).trans ?_; linarith only [h1, bs, big, p1])
  change Fin64 (lbDD m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wAnE) m) h l) at fl
  have z := zivDDN_spec m H
  unfold zivDDN at z
  rw [ite_eq_left hc] at z
  have z' := z.resolve_left fun e => by rw [e] at fl; exact absurd fl (by decide +kernel)
  unfold IsRound at z'
  rw [ite_eq_left rM] at z'
  exact z'.2.1

/-- `π·x` rounded once in effect, for a tiny `x` that passes the test. -/
private theorem rowPiA_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-960 : ℤ) ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 60) (ht : rowPiOK m x) : IsRound m (Real.sin (Real.pi * val x)) (rowPiA m x) := by
  have hl' : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x| := (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hlo
  obtain ⟨H, F1022, F1, htl⟩ := pnf_tinyDD m wAnE wE_val.1 wE_val.2 (by norm_num) (by norm_num) Real.sin_neg pnf_sin_near
    hx hl' hhi true
  have hP := of_decodes (w := wAnPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
  have hL := of_decodes (w := wAnPIl) (q := 4967757600021511 / 2 ^ 105) (by decide +kernel)
  push_cast at hP hL
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have t := tiny_sin hhi
  have sp := pi_split
  have a0 := abs_nonneg (val x)
  have x0 : 0 < |val x| := (two_zpow_pos _).trans_le hlo
  have ya : |Real.pi * val x| = Real.pi * |val x| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have y3 : 3 * |val x| ≤ |Real.pi * val x| := by rw [ya]; exact mul_le_mul_of_nonneg_right hpi.le a0
  have y4 : |Real.pi * val x| ≤ 4 * |val x| := by rw [ya]; exact mul_le_mul_of_nonneg_right hpi4.le a0
  -- `p = x·πl`
  have le1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have bL : |val x * (4967757600021511 / 2 ^ 105)| ≤ |val x| * (1 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [abs_of_pos (by positivity)]; norm_num) a0
  obtain ⟨fp, vp⟩ := mulM_spec m hx hL.1 (by rw [hL.2]; linarith only [bL, hhi, le1])
  rw [hL.2] at vp
  have ep := roundAtM_err m (val x * (4967757600021511 / 2 ^ 105))
  rw [← vp] at ep
  have hη : 2 * η ≤ 1 / 2 ^ 114 * |val x| := by
    have h1 : 2 * η = 1 / 2 ^ 114 * 2 ^ (-960 : ℤ) := by
      unfold η
      rw [show (1 : ℝ) / 2 ^ 114 = 2 ^ (-114 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [h1]; exact mul_le_mul_of_nonneg_left hlo (by positivity)
  rw [u_eq] at ep
  generalize hpd : val (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wAnPIl) m) = p at *
  set w := val x * (884279719003555 / 2 ^ 48) + p with hw
  set s := Real.sin (Real.pi * val x) with hsd
  have ws : |w - s| ≤ 1 / 2 ^ 97 * |val x| := by
    have h3 : |val x * (Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105))| ≤ |val x| * (1 / 2 ^ 100) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left sp a0
    rw [show w - s = (p - val x * (4967757600021511 / 2 ^ 105)) -
      val x * (Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105)) - (s - Real.pi * val x) by rw [hw]; ring]
    have k1 := abs_sub (p - val x * (4967757600021511 / 2 ^ 105) -
      val x * (Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105))) (s - Real.pi * val x)
    have k2 := abs_sub (p - val x * (4967757600021511 / 2 ^ 105))
      (val x * (Real.pi - (884279719003555 / 2 ^ 48 + 4967757600021511 / 2 ^ 105)))
    linarith only [k1, k2, h3, ep, hη, bL, t, y4, a0]
  have sx : 2 * |val x| ≤ |s| := by
    have := abs_sub_abs_le_abs_sub (Real.pi * val x) s
    rw [abs_sub_comm] at this
    linarith only [this, t, y3, y4, a0]
  have wl : (1 - 1 / 2 ^ 97) * |s| ≤ |w| := by
    have := abs_sub_abs_le_abs_sub s w
    rw [abs_sub_comm] at this
    linarith only [this, ws, sx, a0]
  have wu : |w| ≤ 2 := by
    have := abs_le_of_sub ws; linarith only [this, F1, hhi]
  have S0 : (0 : ℝ) < 2 ^ (560 : ℤ) := two_zpow_pos _
  have sc : ∀ z : ℝ, |z * 2 ^ (560 : ℤ)| = |z| * 2 ^ (560 : ℤ) := fun z => by rw [abs_mul, abs_of_pos S0]
  have s900 := H.h1
  rw [sc] at s900 htl
  have H2 : NearDD (ExecFloat.Binary.ofNatBits wAnE) (piTinyH m (piUp m x)) (piTinyL m (piUp m x) true)
      (w * 2 ^ (560 : ℤ)) (384 / 2 ^ 69) (1 / 2 ^ 89) := by
    have ms := mul_nonneg (abs_nonneg s) S0.le
    have wlS := mul_le_mul_of_nonneg_right wl S0.le
    refine ⟨H.fh, H.fl, wE_val.1, wE_val.2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · have k := abs_sub_le (val (piTinyH m (piUp m x)) + val (piTinyL m (piUp m x) true)) (s * 2 ^ (560 : ℤ)) (w * 2 ^ (560 : ℤ))
      have k1 := H.hv
      rw [← sub_mul s w, sc (s - w), abs_sub_comm s w] at k
      have k2 := mul_le_mul_of_nonneg_right (ws.trans (by linarith only [sx, a0] : _ ≤ 1 / 2 ^ 98 * |s|)) S0.le
      rw [sc] at k1 ⊢
      generalize (2 : ℝ) ^ (560 : ℤ) = M at k k1 k2 wlS ms ⊢
      linarith only [k, k1, k2, wlS, ms]
    · rw [sc]; linarith only [htl, wlS, ms]
    · rw [sc]
      have h9 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-390 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have k1 := mul_le_mul_of_nonneg_right hlo S0.le
      rw [← zpow_add₀ (by norm_num), show (-960 : ℤ) + 560 = -400 by norm_num] at k1
      have k2 := mul_le_mul_of_nonneg_right sx S0.le
      have h10 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-400 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [h10, k1, k2, wlS, ms]
    · rw [sc]
      have := mul_le_mul_of_nonneg_right wu S0.le
      refine this.trans ?_
      rw [show (2 : ℝ) * 2 ^ (560 : ℤ) = 2 ^ (561 : ℤ) by rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have r1 := ziv_pass H ht
  have r2 := ziv_pass H2 ht
  have w1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |w| := by
    have h10 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-960 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h10, hlo, sx, wl, a0]
  have lift : ∀ {z : ℝ}, (2 : ℝ) ^ (-1022 : ℤ) ≤ |z| → (2 : ℝ) ^ (-1022 : ℤ) ≤ |z * 2 ^ (560 : ℤ)| := fun {z} h => by
    rw [sc]; exact h.trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_zpow₀ (by norm_num) (by norm_num)))
  have er : Model.roundAt fmt w m = Model.roundAt fmt s m := by
    have := r2.symm.trans r1
    rw [roundAtM_mul_two_zpow m 560 w1022 (lift w1022), roundAtM_mul_two_zpow m 560 F1022 (lift F1022)] at this
    exact mul_right_cancel₀ S0.ne' this
  obtain ⟨fy, vy⟩ := fmaM_val m hx hP.1 fp (by
    rw [hP.2, hpd]; refine wu.trans ?_
    simpa using zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show (1 : ℤ) ≤ 1023 by norm_num))
  rw [hP.2, hpd] at vy
  change Fin64 (rowPiA m x) at fy
  change val (rowPiA m x) = Model.roundAt fmt w m at vy
  rw [er] at vy
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
  have g1022 : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by simpa using onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
  have vb : |Model.roundAt fmt s m| ≤ 1 := abs_le.2 (roundAtM_between m (onGrid_neg g1) g1 (abs_le.1 F1).1 (abs_le.1 F1).2)
  unfold IsRound
  rw [ite_eq_left (vb.trans pnf_one_le_maxR)]
  refine ⟨fy, vy, fun h0 => absurd h0 fun h0 => ?_⟩
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Model.roundAt fmt s m| := by
    rcases le_total 0 s with hv0 | hv0
    · rw [abs_of_nonneg hv0] at F1022 F1
      exact le_trans (roundAtM_between m g1022 g1 F1022 F1).1 (le_abs_self _)
    · rw [abs_of_nonpos hv0] at F1022 F1
      have := (roundAtM_between m (onGrid_neg g1) (onGrid_neg g1022) (z := s) (by linarith only [F1])
        (by linarith only [F1022])).2
      exact le_trans (le_neg.1 this) (neg_le_abs _)
  rw [h0, abs_zero] at low
  exact absurd low (not_le.2 (two_zpow_pos _))

/-- From `2^53` on, `π` times the zero of `x`'s sign is that zero. -/
private theorem rowPiA_far (m : Mode) {x : Binary64} (ht : ¬alt64Cond wAnPiTiny x) :
    rowPiA m (rowA x) = ExecFloat.Binary.ofNatBits (zeroOf64 x) := by
  have hz : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat = 0 ∨
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat = 2 ^ 63 := by
    rw [pnf_zeroW]; unfold zeroOf64; have := toNatBits_lt64 x; omega
  have e2 := rowA_zero m _ hz
  have ea : rowA x = ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat := by
    unfold rowA; rw [ite_eq_right ht]
  rw [← ea, pnf_zeroW] at e2
  rw [← e2, ExecFloat.Binary.ofNatBits_toNatBits]

/-- The ends of `sinpi`. -/
theorem sinCrEnds_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hl : ¬alt64Cond wPiNfLo x)
    (h : alt64Cond wAnPiTiny x ∨ ¬alt64Cond wPiNfAll x) :
    sinCrEnds m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.sin (Real.pi * val x)) (sinCrEnds m x) ∨
      (sinpiSpecial x = some (sinCrEnds m x) ∧ ∃ n : ℤ, val x = n) := by
  unfold sinCrEnds
  by_cases hs : alt64Cond wRowSub x
  · rw [ite_eq_left hs]
    have ht : alt64Cond wAnPiTiny x := lt_trans hs (by decide +kernel)
    exact Or.imp_right Or.inl (pnf_tinyR wE_val.1 wE_val.2 (by norm_num) (by norm_num) Real.sin_neg pnf_sin_near hx
      (pnf_lo hx hl) ((piTiny_cond hx).1 ht) true)
  rw [ite_eq_right hs]
  by_cases hok : rowPiOK m (rowA x)
  swap
  · left; exact ite_eq_right hok
  rw [ite_eq_left hok]
  right
  by_cases ht : alt64Cond wAnPiTiny x
  · left
    have ea : rowA x = x := by
      unfold rowA
      rw [ite_eq_left ht, show 0xffffffffffffffff#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]
    rw [ea] at hok ⊢
    refine rowPiA_spec m hx ?_ ((piTiny_cond hx).1 ht) hok
    have hw := toNatBits_lt64 x
    unfold alt64Cond at hs
    rw [word64_abs_toNat, show wRowSub.toNat = 63 * 2 ^ 52 from rfl] at hs
    have := (le_abs_of_word hx (T := 63) (by norm_num) (by omega)).1
    rwa [show ((63 : ℕ) : ℤ) - 1023 = -960 by norm_num] at this
  · obtain ⟨j, hj⟩ := pnf_even hx (h.resolve_left ht)
    right
    have hi : val x = ((2 * j : ℤ) : ℝ) := by rw [hj]; push_cast; ring
    exact ⟨by rw [rowPiA_far m ht]; exact sinpiSpecial_int hx hi, _, hi⟩

/-- From `2^53` on, a decided `sinCrEnds` is the zero of `x`'s sign. -/
theorem sinCrEnds_zero (m : Mode) {x : Binary64} (_hx : Fin64 x) (ht : ¬alt64Cond wAnPiTiny x)
    (_h : ¬alt64Cond wPiNfAll x) (hd : alt64Cond wAnInf (sinCrEnds m x)) :
    ExecFloat.Binary.toNatBits (sinCrEnds m x) = zeroOf64 x := by
  unfold sinCrEnds at hd ⊢
  have hs : ¬alt64Cond wRowSub x := fun h => ht (lt_trans h (by decide +kernel))
  rw [ite_eq_right hs] at hd ⊢
  by_cases hok : rowPiOK m (rowA x)
  · rw [ite_eq_left hok, rowPiA_far m ht]
    exact toNatBits_ofNatBits64 _ (by unfold zeroOf64; have := toNatBits_lt64 x; omega)
  · rw [ite_eq_right hok] at hd; exact absurd hd (by decide +kernel)

/-- **`sinpi`** rounded in any mode, the signed zero at the integers, or NaN, from `2^-1022`. -/
theorem sinCrRow_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hl : ¬alt64Cond wPiNfLo x) (name : String) :
    (sinCrRowFn W name).runM m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.sin (Real.pi * val x)) ((sinCrRowFn W name).runM m x) ∨
      sinpiSpecial x = some ((sinCrRowFn W name).runM m x) := by
  unfold sinCrRowFn
  rw [sinpiRowFn_runM W (Z := zivDD m (ExecFloat.Binary.ofNatBits wAnE))
    (fun pool h l ρ => zivDDIR_evalM m pool wAnE h l ρ), sinCrEndsIR_evalM]
  by_cases hc : ¬alt64Cond wAnPiTiny x ∧ alt64Cond wPiNfAll x
  · rw [ite_eq_left hc]
    rcases sinRow_out hok hcr hW m (zivDD m (ExecFloat.Binary.ofNatBits wAnE)) hx ((piTiny_cond hx).2 hc.1) rfl with
      ⟨n, hn, e⟩ | ⟨-, fr, n, e, ev⟩ | ⟨-, h, l, e, H⟩
    · right; right
      rw [e, pnf_zeroW]; exact sinpiSpecial_int hx hn
    · right; left
      rw [ev]; exact pnf_oneR fr e
    · rw [e]; exact Or.imp_right Or.inl (ziv_near m H)
  · rw [ite_eq_right hc]
    exact (sinCrEnds_spec m hx hl (by
      by_cases ht : alt64Cond wAnPiTiny x
      · exact .inl ht
      · exact .inr fun h => hc ⟨ht, h⟩)).imp_right fun h => h.imp_right And.left

/-- **`cospi`** rounded in a directed mode, or NaN. -/
theorem cosCrRow_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) (name : String) :
    (cosCrRowFn W name).runM m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.cos (Real.pi * val x)) ((cosCrRowFn W name).runM m x) := by
  unfold cosCrRowFn
  rw [cospiRowFn_runM W (Z := zivDD m (ExecFloat.Binary.ofNatBits wAnE))
    (fun pool h l ρ => zivDDIR_evalM m pool wAnE h l ρ), cosCrEndsIR_evalM]
  by_cases hc : ¬alt64Cond wAnCosTiny x ∧ alt64Cond wPiNfAll x
  · rw [ite_eq_left hc]
    rcases cosRow_out hok hcr hW m (zivDD m (ExecFloat.Binary.ofNatBits wAnE)) hx
        (le_trans (by norm_num) ((piCos_cond hx).2 hc.1)) rfl with
      ⟨n, hn, e⟩ | ⟨-, fr, n, e, ev⟩ | ⟨-, h, l, e, H⟩
    · right
      have c0 : Real.cos (Real.pi * val x) = 0 := by
        rw [hn, show Real.pi * ((n : ℝ) + 1 / 2) = Real.pi / 2 + n * Real.pi by ring,
          Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
      rw [e, c0]; exact pnf_zeroR m
    · right; rw [ev]; exact pnf_oneR fr e
    · rw [e]; exact ziv_near m H
  · rw [ite_eq_right hc]
    unfold cosCrEnds
    have pa : (piAx x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat _
    have pw : (piAx x - 1#64).toNat < (wAnCosTiny - 1#64).toNat ↔ piAx x ≠ 0#64 ∧ alt64Cond wAnCosTiny x := by
      have hlt : (piAx x).toNat < 2 ^ 63 := by rw [pa]; exact Nat.mod_lt _ (by norm_num)
      have e0 : piAx x ≠ 0#64 ↔ (piAx x).toNat ≠ 0 := by rw [Ne, ← BitVec.toNat_inj]; rfl
      rw [e0, show alt64Cond wAnCosTiny x ↔ (piAx x).toNat < 0x3e10000000000000 from Iff.rfl,
        show (wAnCosTiny - 1#64).toNat = 0x3e10000000000000 - 1 from rfl, BitVec.toNat_sub,
        show (1#64).toNat = 1 from rfl]
      omega
    by_cases ht : alt64Cond wAnCosTiny x
    · have := cospiNfCR_spec hok hcr hm hx
      unfold cospiNfCR at this
      rw [ite_eq_left ht] at this
      unfold piNfEps at this
      by_cases h0 : piAx x = 0#64
      · rw [ite_eq_left h0] at this
        rwa [ite_eq_right (fun h => (pw.1 h).1 h0)]
      · rw [ite_eq_right h0] at this
        rwa [ite_eq_left (pw.2 ⟨h0, ht⟩)]
    · right
      rw [ite_eq_right (fun h => ht (pw.1 h).2)]
      obtain ⟨j, hj⟩ := pnf_even hx fun h => hc ⟨ht, h⟩
      have z := of_decodes (w := 0) (q := 0) (by decide +kernel)
      push_cast at z
      have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
      obtain ⟨f, v⟩ := subM_exact m pi_one.1 z.1 (by
        rw [pi_one.2, z.2]; simpa using (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (1023 : ℤ)))
        (by rw [pi_one.2, z.2, sub_zero]; exact g1)
      rw [pi_one.2, z.2, sub_zero] at v
      rw [hj, show Real.pi * (2 * (j : ℝ)) = 0 + j * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_zero]
      exact pnf_exactR f v g1 (by norm_num) (fun h => absurd h one_ne_zero)

end Mathri.Pi
