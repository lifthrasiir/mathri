/-
The programs of `Mathri.Tan.F64.AnyMode.Wide` in every rounding mode, on every finite `x`: `q0 + t` is within
`832·2^-69` of `tan x` from `2^-27` (`tanW_near`), so `tanWF` is faithful in the directed modes
(`tanWF_spec`), `tanWNear` is within four ulps (`tanWNear_spec`), and `tanWCR` is NaN or `tan x` rounded in the
mode from `2^-1020` (`tanWCR_spec`).
-/
module

public import Mathri.Tan.F64.AnyMode.Wide
public import Mathri.Tan.F64.AnyMode.NoFma.Spec
import Mathri.Tan.F64.TableRot
import Mathri.Cos.F64.Fn
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

private theorem word_neg (w : BitVec 64) :
    (ExecFloat.Binary.ofNatBits (w ^^^ 0x8000000000000000#64).toNat : Binary64) =
      -ExecFloat.Binary.ofNatBits w.toNat := by
  have h := sp64_xor_neg (ExecFloat.Binary.ofNatBits w.toNat)
  rwa [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by exact w.isLt), BitVec.ofNat_toNat,
    BitVec.setWidth_eq] at h

/-- The high part of a row against its value. -/
theorem tw_hi {a b A : ℝ} (hb : |b| ≤ 1 / 2 ^ 52 * |a|) (h : |a + b - A| ≤ 1 / 2 ^ 100 * |A|) :
    |a - A| ≤ 1 / 2 ^ 51 * |A| := by
  have h1 := abs_le_of_sub h
  have h2 : |a| ≤ |a + b| + |b| := by have := abs_sub (a + b) b; rwa [add_sub_cancel_right] at this
  rw [show a - A = (a + b - A) - b by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [h, h1, h2, hb, abs_nonneg a, abs_nonneg A]

/-- An approximation, relative to its value `s = sin(Kπ/128 + r)`. -/
private theorem tw_apx {A S ρ r s P : ℝ} (hA : |A - P| ≤ 5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |S| + 1 / 2 ^ 180)
    (hP : |P - s| ≤ |ρ - r|) (hS : |S| ≤ |s| + |r|) (hge : 99 / 100 * |r| ≤ |s|)
    (hred : |ρ - r| ≤ 8 / 2 ^ 69 * |s|) (hlow : 1 / 2 ^ 70 ≤ |s|) : |A - s| ≤ 53 / 10 ^ 12 * |s| := by
  have h1 := abs_le_of_sub hred
  rw [show A - s = (A - P) + (P - s) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [hA, hP, hS, hge, hred, hlow, h1]

/-- From the bounds of the reduction: **The kernel in any mode**, for a reduction `R` near `X - Kπ/128`. -/
theorem tqKerM_near_of {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (m : Mode)
    {R : BitVec 32 × Binary64 × Binary64} {X : ℝ} {K : ℤ} (hidx : (R.1.toNat : ℤ) % 256 = K % 256)
    (frh : Fin64 R.2.1) (frl : Fin64 R.2.2) (hr : |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hh : |val R.2.1| ≤ 1 / 80) (hrh0 : val R.2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val R.2.1|)
    (hρ1 : |val R.2.1 + val R.2.2| ≤ 1 / 81)
    (hs1 : 1 / 2 ^ 61 ≤ |Real.sin X|) (hc1 : 1 / 2 ^ 61 ≤ |Real.cos X|)
    (sR : |val R.2.1 + val R.2.2 - (X - K * Real.pi / 128)| ≤ 8 / 2 ^ 69 * |Real.sin X|)
    (sL : |val R.2.2| ≤ 1 / 2 ^ 15 * |Real.sin X|)
    (cR : |val R.2.1 + val R.2.2 - (X - K * Real.pi / 128)| ≤ 8 / 2 ^ 69 * |Real.cos X|)
    (cL : |val R.2.2| ≤ 1 / 2 ^ 15 * |Real.cos X|) :
    let q := tqKerM T.ws m R.1 R.2.1 R.2.2 (ExecFloat.Binary.add R.2.1 R.2.2 m)
    Fin64 q.1 ∧ Fin64 (ExecFloat.Binary.mul q.2.1 q.2.2 m) ∧
      |val q.1 + val (ExecFloat.Binary.mul q.2.1 q.2.2 m) - Real.tan X| ≤ 832 / 2 ^ 69 * |Real.tan X| ∧
      |val (ExecFloat.Binary.mul q.2.1 q.2.2 m)| ≤ 1 / 2 ^ 32 * |Real.tan X| ∧ Fin64 q.2.1 ∧ Fin64 q.2.2 ∧
      |val q.1 + val q.2.1 * val q.2.2 - Real.tan X| ≤ 832 / 2 ^ 69 * |Real.tan X| ∧
      |val q.2.1 * val q.2.2| ≤ 1 / 2 ^ 32 * |Real.tan X| := by
  obtain ⟨i, rh, rl⟩ := R
  dsimp only at hidx frh frl hh hrh0 hρ1 sR sL cR cL ⊢
  set r := X - K * Real.pi / 128 with hrd
  have le70 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61 := by norm_num
  have eS : Real.sin X = Real.sin (K * Real.pi / 128 + r) := by congr 1; rw [hrd]; ring
  have eC : Real.cos X = Real.cos (K * Real.pi / 128 + r) := by congr 1; rw [hrd]; ring
  have e64 : ((K + 64 : ℤ) : ℝ) * Real.pi / 128 = K * Real.pi / 128 + Real.pi / 2 := by push_cast; ring
  have eC' : Real.cos X = Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + r) := by
    rw [e64, show K * Real.pi / 128 + Real.pi / 2 + r = K * Real.pi / 128 + r + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, eC]
  have gS := qk_sin_ge K hr
  rw [← eS] at gS
  have gC := qk_sin_ge (K + 64) hr
  rw [← eC'] at gC
  have hi64 := Mathri.Cos.idx_add64 hidx
  obtain ⟨a1, a2, a3, a4⟩ := anKer_near hok hcr m true hidx frh frl eS hr hh hrh0 hρ1 sR sL (le70.trans hs1)
  obtain ⟨b1, b2, b3, b4⟩ := anKer_near hok hcr m true hi64 frh frl eC' hr hh hrh0 hρ1 cR cL (le70.trans hc1)
  -- the rows
  obtain ⟨sh, sl, ch, cl, ⟨w0, w1, w2, w3⟩, ⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, -, -⟩, -, tS, -⟩ := qk_row hok hcr hidx
  obtain ⟨sh', sl', _, _, ⟨u0, u1, -, -⟩, -, ⟨hCH, hCL, -, -⟩, -, tC, -⟩ := qk_row hok hcr hi64
  obtain ⟨t0, t1, t2, t3⟩ := tabRot_get hw i
  have v0 := u0
  have v1 := u1
  rw [t0, w2] at v0; rw [t1, w3] at v1
  rw [e64, Real.sin_add_pi_div_two, ← v0, ← v1] at tC
  rw [← v0] at hCH; rw [← v0, ← v1] at hCL
  have hrot : anKer T.ws m true (i + 64#32) rh rl = anSide m true ch cl (-sh) (-sl) rh
      (anPoly m true (ExecFloat.Binary.add rh rl m) rl).1 (anPoly m true (ExecFloat.Binary.add rh rl m) rl).2 := by
    unfold anKer
    rw [t0, t1, t2, t3, word_neg, word_neg, w0, w1, w2, w3]
  have hker : anKer T.ws m true i rh rl = anSide m true sh sl ch cl rh
      (anPoly m true (ExecFloat.Binary.add rh rl m) rl).1 (anPoly m true (ExecFloat.Binary.add rh rl m) rl).2 := by
    unfold anKer
    rw [w0, w1, w2, w3]
  rw [hrot] at b1 b2 b3 b4
  rw [hker] at a1 a2 a3 a4
  -- the approximations
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  obtain ⟨fr, vr⟩ := addM_err m frh frl (by linarith only [hρ1, big])
  have hrr : |val (ExecFloat.Binary.add rh rl m) - (val rh + val rl)| ≤
      3 / 2 * (1 / 4503599627370496) * |val rh + val rl| + 1 / 2 ^ 190 := by
    have := weakenM vr; linarith only [this, abs_nonneg (val rh + val rl)]
  have hiS := tw_hi hSL tS
  have hiC := tw_hi hCL tC
  have bS := Real.abs_sin_le_one (K * Real.pi / 128)
  have bC := Real.abs_cos_le_one (K * Real.pi / 128)
  obtain ⟨fsA, hsA⟩ := tqApxM_spec m f0 f2 fr hSH hCH hiS (hiC.trans (by linarith only [bC])) hρ1 hrr
  obtain ⟨fcA, hcA⟩ := tqApxM_spec m f2 (neg_fin f0) fr hCH (by rwa [val_neg f0, abs_neg]) hiC
    (Cr := -Real.sin (K * Real.pi / 128)) (by
      rw [val_neg f0, show -val sh - -Real.sin (K * Real.pi / 128) =
        -(val sh - Real.sin (K * Real.pi / 128)) by ring, abs_neg]
      exact hiS.trans (by linarith only [bS])) hρ1 hrr
  have hds := Real.abs_sin_sub_sin_le (K * Real.pi / 128 + (val rh + val rl)) (K * Real.pi / 128 + r)
  have hdc := Real.abs_cos_sub_cos_le (K * Real.pi / 128 + (val rh + val rl)) (K * Real.pi / 128 + r)
  rw [← eS, show K * Real.pi / 128 + (val rh + val rl) - (K * Real.pi / 128 + r) =
    val rh + val rl - r by ring, Real.sin_add] at hds
  rw [← eC, show K * Real.pi / 128 + (val rh + val rl) - (K * Real.pi / 128 + r) =
    val rh + val rl - r by ring, Real.cos_add, sub_eq_add_neg (Real.cos _ * Real.cos _), ← neg_mul] at hdc
  have hSs : |Real.sin (K * Real.pi / 128)| ≤ |Real.sin X| + |r| := by
    have a := Real.abs_sin_sub_sin_le (K * Real.pi / 128) (K * Real.pi / 128 + r)
    rw [← eS, show K * Real.pi / 128 - (K * Real.pi / 128 + r) = -r by ring, abs_neg] at a
    have b := abs_sub_abs_le_abs_sub (Real.sin (K * Real.pi / 128)) (Real.sin X)
    linarith only [a, b]
  have hCc : |Real.cos (K * Real.pi / 128)| ≤ |Real.cos X| + |r| := by
    have a := Real.abs_cos_sub_cos_le (K * Real.pi / 128) (K * Real.pi / 128 + r)
    rw [← eC, show K * Real.pi / 128 - (K * Real.pi / 128 + r) = -r by ring, abs_neg] at a
    have b := abs_sub_abs_le_abs_sub (Real.cos (K * Real.pi / 128)) (Real.cos X)
    linarith only [a, b]
  have as := tw_apx hsA hds hSs gS sR (le70.trans hs1)
  have ac := tw_apx hcA hdc hCc gC cR (le70.trans hc1)
  have h11 : Real.sin X * Real.sin X + Real.cos X * Real.cos X = 1 := by
    rw [← sq, ← sq]; exact Real.sin_sq_add_cos_sq X
  have q := tqMQ_spec m fsA fcA a1 a2 b1 b2 h11 hs1 hc1 as ac a3 a4 b3 b4
  rw [← Real.tan_eq_sin_div_cos] at q
  unfold tqKerM
  dsimp only
  rw [w0, w1, w2, w3]
  exact q

/-- **The kernel in any mode**, for a reduction `R` near `X - Kπ/128`. -/
theorem tqKerM_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (m : Mode)
    {R : BitVec 32 × Binary64 × Binary64} {X : ℝ} {K : ℤ} (H : WRed R X K)
    (hs1 : 1 / 2 ^ 61 ≤ |Real.sin X|) (hc1 : 1 / 2 ^ 61 ≤ |Real.cos X|)
    (hs2 : |X| < 2 ^ 29 → |X| ≤ 2 ^ 84 * |Real.sin X|) (hc2 : |X| < 2 ^ 29 → |X| ≤ 2 ^ 84 * |Real.cos X|) :
    let q := tqKerM T.ws m R.1 R.2.1 R.2.2 (ExecFloat.Binary.add R.2.1 R.2.2 m)
    Fin64 q.1 ∧ Fin64 (ExecFloat.Binary.mul q.2.1 q.2.2 m) ∧
      |val q.1 + val (ExecFloat.Binary.mul q.2.1 q.2.2 m) - Real.tan X| ≤ 832 / 2 ^ 69 * |Real.tan X| ∧
      |val (ExecFloat.Binary.mul q.2.1 q.2.2 m)| ≤ 1 / 2 ^ 32 * |Real.tan X| ∧ Fin64 q.2.1 ∧ Fin64 q.2.2 ∧
      |val q.1 + val q.2.1 * val q.2.2 - Real.tan X| ≤ 832 / 2 ^ 69 * |Real.tan X| ∧
      |val q.2.1 * val q.2.2| ≤ 1 / 2 ^ 32 * |Real.tan X| := by
  obtain ⟨hidx, frh, frl, hr, hh, hrh0, hρ1, hrel⟩ := H
  have le70 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61 := by norm_num
  have gS := qk_sin_ge K hr
  rw [show K * Real.pi / 128 + (X - K * Real.pi / 128) = X by ring] at gS
  have gC := qk_sin_ge (K + 64) hr
  rw [show ((K + 64 : ℤ) : ℝ) * Real.pi / 128 + (X - K * Real.pi / 128) = X + Real.pi / 2 by push_cast; ring,
    Real.sin_add_pi_div_two] at gC
  obtain ⟨sR, sL⟩ := hrel _ gS (le70.trans hs1) hs2 (fun _ => hs1)
  obtain ⟨cR, cL⟩ := hrel _ gC (le70.trans hc1) hc2 (fun _ => hc1)
  exact tqKerM_near_of hok hcr hw m hidx frh frl hr hh hrh0 hρ1 hs1 hc1 sR sL cR cL

private theorem wTanWE_val : Fin64 (ExecFloat.Binary.ofNatBits wTanWE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wTanWE : Binary64) = 896 / 2 ^ 69 := by
  have := of_decodes (w := wTanWE) (q := 896 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- `|x|` beside `|sin x|` and `|cos x|`, below `2^29`. -/
theorem tw_rel {x : ℝ} (hg : OnGrid x) (hlo : 1 / 2 ^ 27 ≤ |x|) (hhi : |x| < 2 ^ 29) :
    |x| ≤ 2 ^ 84 * |Real.sin x| ∧ |x| ≤ 2 ^ 84 * |Real.cos x| :=
  ⟨(sc_low hg hlo hhi).1.2, (sc_low hg hlo hhi).2.2⟩

/-- **`q0 + t` in any mode**, against `tan x`. -/
theorem tanW_near (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (m : Mode)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wTanWE) (tanWQT vec T.ws m x).1 (tanWQT vec T.ws m x).2
      (Real.tan (val x)) (896 / 2 ^ 69) (832 / 2 ^ 69) := by
  obtain ⟨K, H⟩ := wRedM_ok vec m hx hlo
  have s1 := tnSin_low hx hlo
  have c1 := Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have rel := tw_rel (onGrid_val hx) hlo
  obtain ⟨fq, ft, e1, e2, -⟩ := tqKerM_near hok hcr hw m H s1 c1 (fun h => (rel h).1) (fun h => (rel h).2)
  obtain ⟨y1, y2⟩ := tnTan_range hx hlo
  obtain ⟨fE, vE⟩ := wTanWE_val
  refine ⟨fq, ft, fE, vE, by norm_num, by norm_num, by norm_num, e1,
    e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), le_trans ?_ y1, y2.trans ?_⟩
  · rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) ^ 61 = 2 ^ (61 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `x` itself below `2^-27`, within an ulp. -/
theorem tw_tiny {x : Binary64} (hx : Fin64 x) (h : alt64Cond wAnLo x) :
    |val x - Real.tan (val x)| ≤ ulp (Real.tan (val x)) := by
  have hb := ((anLo_cond hx).1 h).le.trans (by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 ^ 26)
  refine le_trans ?_ (ulp_ge _)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  rcases le_total 0 (val x) with h0 | h0
  · rw [abs_of_nonneg h0] at hb
    obtain ⟨t1, t2⟩ := tn_tan_near h0 hb
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [t1]), abs_of_nonneg (h0.trans t1)]
    exact t2
  · rw [abs_of_nonpos h0] at hb
    obtain ⟨t1, t2⟩ := tn_tan_near (neg_nonneg.2 h0) hb
    rw [Real.tan_neg] at t1 t2
    rw [abs_of_nonneg (by linarith only [t1]), abs_of_nonpos (by linarith only [t1, h0])]
    linarith only [t2]

/-- **Faithful in the directed modes**; `x` itself at `±0`. -/
theorem tanWF_spec (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    Fin64 (tanWF vec T.ws m x) ∧
      |val (tanWF vec T.ws m x) - Real.tan (val x)| ≤ ulp (Real.tan (val x)) ∧
      (val x = 0 → tanWF vec T.ws m x = x) := by
  unfold tanWF
  split_ifs with h
  · exact ⟨hx, tw_tiny hx h, fun _ => rfl⟩
  · have hlo := (anLo_cond hx).2 h
    obtain ⟨h1, h2⟩ := (tanW_near vec hok hcr hw m hx hlo).faithful (by norm_num) hm
    refine ⟨h1, h2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

/-- **Within four ulps in any mode**; `x` itself at `±0`. -/
theorem tanWNear_spec (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (m : Mode)
    {x : Binary64} (hx : Fin64 x) :
    Fin64 (tanWNear vec T.ws m x) ∧
      |val (tanWNear vec T.ws m x) - Real.tan (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.tan (val x)) ∧
      (val x = 0 → tanWNear vec T.ws m x = x) := by
  unfold tanWNear
  have hu : ulp (Real.tan (val x)) ≤ 2 ^ (2 : ℤ) * ulp (Real.tan (val x)) :=
    le_mul_of_one_le_left ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)) (by norm_num)
  split_ifs with h
  · exact ⟨hx, (tw_tiny hx h).trans hu, fun _ => rfl⟩
  have hlo := (anLo_cond hx).2 h
  obtain ⟨K, H⟩ := wRedM_ok vec m hx hlo
  have c1 := Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have rel := tw_rel (onGrid_val hx) hlo
  obtain ⟨fq, -, -, -, fr, fi, e1, e2⟩ :=
    tqKerM_near hok hcr hw m H (tnSin_low hx hlo) c1 (fun h => (rel h).1) (fun h => (rel h).2)
  obtain ⟨y1, y2⟩ := tnTan_range hx hlo
  unfold tanWQ
  generalize tqKerM T.ws m (wRedM vec m x).1 (wRedM vec m x).2.1 (wRedM vec m x).2.2
    (ExecFloat.Binary.add (wRedM vec m x).2.1 (wRedM vec m x).2.2 m) = q at fq fr fi e1 e2 ⊢
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hy0 := abs_nonneg (Real.tan (val x))
  have b := abs_le_of_sub e1
  rw [add_comm] at b
  obtain ⟨f, v⟩ := fmaM_val m fr fi fq (by linarith only [b, y2, big])
  have ev := weakenM (roundAtM_err m (val q.2.1 * val q.2.2 + val q.1))
  rw [← v] at ev
  refine ⟨f, ?_, fun h0 => ?_⟩
  · have hU := ulp_ge (Real.tan (val x))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hU
    rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num,
      show val (ExecFloat.Binary.fma q.2.1 q.2.2 q.1 m) - Real.tan (val x) =
        (val (ExecFloat.Binary.fma q.2.1 q.2.2 q.1 m) - (val q.2.1 * val q.2.2 + val q.1)) +
          (val q.1 + val q.2.1 * val q.2.2 - Real.tan (val x)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ev, b, e1, hU, y1, hy0]
  · rw [h0, abs_zero] at hlo; norm_num at hlo

/-- **`tan` in the directed modes**, rounded in the mode or NaN, from `2^-1020`. -/
theorem tanWCR_spec (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hl : ¬ alt64Cond wTanNfLo x) :
    tanWCR vec T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.tan (val x)) (tanWCR vec T.ws m x) := by
  unfold tanWCR
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4⟩ := tnTiny_step hx hl h
    exact .inr (fmaStepSide_isRound hm hx h1 h2 h3 h4)
  · have hlo := (anLo_cond hx).2 h
    have e : tanNfArg x = x := by unfold tanNfArg; exact ite_eq_right h
    rw [e]
    have H := tanW_near vec hok hcr hw m hx hlo
    exact zivDD_spec m H.fh H.fl H.fE H.hE H.he1 H.hB0 (by norm_num) H.hv H.hl H.h1 H.h2

/-- A program of `tan` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `tanWFn` on every finite `x`
(`Mathri.AltMode64`). -/
theorem tanW_alt64_spec (vec : Bool) {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TanSpec64 f.run p) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (hw : tabRot T.ws = true) (name : String) (m : Mode) (hm : m.InC) :
    TanSpec64 (f.runAlt64 (tanWFn vec T.ws name) wAnInf m) p :=
  tan_alt64_of hf m hm fun hd x hx => by
    rw [tanWFn_runM]
    obtain ⟨g1, g2, g3⟩ := tanWF_spec vec hok hcr hw hd hx
    exact ⟨g1, g2.trans (ulp_le_zpow_mul hp _), g3⟩

/-- The same with `tanWNearFn`, for `p ≥ 2`. -/
theorem tanWNear_alt64_spec (vec : Bool) {f : Fn1D} {p : ℤ} (hp : 2 ≤ p) (hf : TanSpec64 f.run p) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (hw : tabRot T.ws = true) (name : String) (m : Mode) (hm : m.InC) :
    TanSpec64 (f.runAlt64 (tanWNearFn vec T.ws name) wAnInf m) p :=
  tan_alt64_of hf m hm fun _ x hx => by
    rw [tanWNearFn_runM]
    obtain ⟨g1, g2, g3⟩ := tanWNear_spec vec hok hcr hw m hx
    exact ⟨g1, g2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
      ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _))), g3⟩

/-- **`tan_in` in every mode with FMA** (axiom `Mathri.TMD.tan_in_tmd`). -/
theorem tanWIn_spec (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (name : String)
    (m : Mode) : TanSpec64In ((tanInFnM (tanWQTIR vec T.ws) wTanWE name).runM m) :=
  tanInFnM_spec (tanWQTIR_evalM vec T.ws m) (tanW_near vec hok hcr hw m) name

end Mathri.Tan
