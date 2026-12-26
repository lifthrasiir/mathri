/-
`sinhc` in binary64 without FMA (`shcFn`), within an ulp. With `a = |x|`:

    a < 2^-26                         1
    a < 1/8                           1 + a²·p(a²)                      (`shcPoly`)
    a < 26                            (s + l)/a, s + l ≈ sinh a         (`shcMid`)
    a < the word 0x408668687662925c   2^k·((hi + t)/a), hi + t ≈ sinh(a)/2^k   (`shcBig`)
    otherwise                         +∞
-/
module

public import Mathri.Special.Sinhc.F64.P0.Paths
public import Mathri.Special.Sinhc.Spec
public import Mathri.Special.F64.WideShell
public import Mathri.Sinh.F64.NoFma.Fn
public import Mathri.Sinh.F64.Spec
import Mathri.Sinh.F64.SinhSpec
import Mathri.Special.Sinhc.F64.Ovf
import Mathri.Special.Sinhc.Real
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Dekker

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinhc.F64.P0

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sinh Mathri.Special.Sinc Mathri.NoFma
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `shcPoly` on `a` on top of the context. -/
def shcPolyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (v# 0) (v# 0))
    (.add64 (.f64 0x3ff0000000000000) (.mul64 (v# 0) (.add64 (.f64 0x3fc5555555555555)
      (.mul64 (v# 0) (.add64 (.f64 0x3f81111111111111) (.mul64 (v# 0)
        (.add64 (.f64 0x3f2a01a01a01a01a) (.mul64 (v# 0) (.f64 0x3ec71de3a556c734)))))))))

/-- `shcMid` on `a` on top of the context. -/
def shcMidIR (En : E64enWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .unpack (names := ["thp", "flp", "sbp"]) (efnKer64IR En)
  -- [na, sbp, flp, thp, a, …]
  (.let_ "na" (.neg64 (v# 3))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["thn", "fln", "sbn"]) (efnKer64IR En)
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qp" (scaleIR (.f64 wHalf64) (v# 4))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qn" (scaleIR (.f64 wHalf64) (v# 1))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "P" (.mul64 (v# 8) (v# 1))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "N" (.mul64 (v# 5) (v# 1))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "s" (.sub64 (v# 1) (v# 0))
  -- [l, h, d, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["d", "h", "l"]) (ts := [.f64, .f64, .f64]) (.tcons (v# 12) (.tcons (v# 0) (.tcons
      (.add64 (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1))
        (.sub64 (.mul64 (v# 10) (v# 4)) (.mul64 (v# 6) (v# 3)))) .tnil)))
    dqPairIR))))))))

/-- `shcBig`, its square's error by Dekker's, on `a` on top of the context. -/
def shcBigIR (En : E64enWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [h, a, …]
  .let_ "h" (.mul64 (v# 0) (.f64 wHalf64))
  -- [sb, fl, th, h, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (efnKer64IR En)
  -- [hi, sb, fl, th, h, a, …]
  (.let_ "hi" (.mul64 (v# 2) (v# 2))
  -- [lo, hi, sb, fl, th, h, a, …]
  (.let_ "lo" (nfDkCall (v# 3) (v# 0))
  -- [m, lo, hi, sb, fl, th, h, a, …]
  (.let_ "m" (.mul64 (v# 3) (.add64 (.add64 (v# 4) (v# 4)) (v# 3)))
  -- [K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ "K" (.shl (.shr (v# 3) 12) 52)
  (.ofBits64 (.iadd (.iadd (.iadd (.bits64
      (.unpack (names := ["d", "h", "l"]) (ts := [.f64, .f64, .f64]) (.tcons (v# 8) (.tcons (v# 3) (.tcons
        (.add64 (v# 2) (v# 1)) .tnil))) dqPairIR)) (v# 0)) (v# 0))
    (.word 0xfff0000000000000#64))))))))

theorem shcPolyIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (shcPolyIR (Γ := Γ)).evalP pool (.cons a ρ) = shcPoly a := by
  simp only [shcPolyIR, Exp.evalP, Env.get]
  rfl

theorem shcMidIR_eval (En : E64enWords) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (shcMidIR En).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      shcMid (efnKer64 En) a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  simp only [shcMidIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get, dqPairIR_eval]
  rfl

theorem shcBigIR_eval (En : E64enWords) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (shcBigIR En).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      shcBig (efnKer64 En) dkE a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  simp only [shcBigIR, nfDkCall, nfDkIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get,
    dqPairIR_eval]
  rfl

/-- The arms on `a = |x|`, in the context `[|x|'s word, x]`. -/
def shcK (En : E64enWords) : Exp [.u64, .f64] .f64 :=
  .let_ "" (.ofBits64 (v# 0))
  (.ite (.ult (v# 1) (.word (0x3fc0000000000000#64))) shcPolyIR
  (.ite (.ult (v# 1) (.word (0x403a000000000000#64))) (shcMidIR En)
  (.ite (.ult (v# 1) (.word (0x408668687662925c#64))) (shcBigIR En)
    (.ofBits64 (.word (0x7ff0000000000000#64))))))

/-- The model of `shcK`. -/
def shcKF (ker : Ker64) (sq : Binary64 → Binary64) (w : BitVec 64) : Binary64 :=
  if w.toNat < (0x3fc0000000000000#64).toNat then shcPoly (d64 w.toNat)
  else if w.toNat < (0x403a000000000000#64).toNat then shcMid ker (d64 w.toNat)
  else if w.toNat < (0x408668687662925c#64).toNat then shcBig ker sq (d64 w.toNat)
  else inf64

/-- The program. -/
def shcFn (En : E64enWords) (name : String) : Fn1D :=
  ⟨name, shellIR (0x3e50000000000000#64) (0x7ff0000000000000#64) (.f64 0x3ff0000000000000) (shcK En)⟩

theorem shcFn_run (En : E64enWords) (name : String) : (shcFn En name).run =
    shellF (0x3e50000000000000#64) (0x7ff0000000000000#64) (fun _ _ => one64)
      (fun w _ => shcKF (efnKer64 En) dkE w) := by
  refine shellIR_run _ _ _ _ _ _ _ (fun w x => rfl) (fun w x => ?_)
  unfold shcK shcKF
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · exact shcPolyIR_eval _ _ _
  · exact shcMidIR_eval _ _ _
  · exact shcBigIR_eval _ _ _
  · rfl

/-! ## The promise -/

/-- `1` below `2^-26`. -/
theorem small_spec {v : ℝ} (h : |v| < 1 / 2 ^ 26) :
    Fin64 one64 ∧ |val one64 - sinhcR v| ≤ ulp (sinhcR v) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at e
  refine ⟨f, ?_⟩
  rw [one64, e]
  have h1 := sinhc_small (h.le.trans (by norm_num))
  have h2 := mul_self_le_mul_self (abs_nonneg _) h.le
  rw [← sq_abs] at h1
  have h3 := ulp_ge (sinhcR v)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h3
  have h4 := one_le_sinhcR v
  rw [abs_of_pos (by linarith only [h4] : 0 < sinhcR v)] at h3
  norm_num at h1 h2 h3 ⊢
  linarith only [h1, h2, h3, h4]

/-- The arms on a finite `a` below the overflow word. -/
theorem arms_spec {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker) (hsq : SqGood sq)
    {a : Binary64} (fa : Fin64 a) (h0 : 0 < val a) :
    (val a ≤ 1 / 8 → Fin64 (shcPoly a) ∧
      |val (shcPoly a) - Real.sinh (val a) / val a| ≤ ulp (Real.sinh (val a) / val a)) ∧
    (1 / 8 ≤ val a → val a ≤ 26 → Fin64 (shcMid ker a) ∧
      |val (shcMid ker a) - Real.sinh (val a) / val a| ≤ ulp (Real.sinh (val a) / val a)) ∧
    (26 ≤ val a → val a ≤ 6307247359693403 / 2 ^ 43 → Fin64 (shcBig ker sq a) ∧
      |val (shcBig ker sq a) - Real.sinh (val a) / val a| ≤ ulp (Real.sinh (val a) / val a)) := by
  have hL1 := chLog2_gt
  have hL2 := chLog2_lt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  refine ⟨shcPoly_spec fa h0, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have kp := hK _ fa (by nlinarith only [h0, hL0]) (by nlinarith only [h2, hL1])
    have kn := hK _ (neg_fin fa) (by rw [val_neg fa]; nlinarith only [h2, hL1])
      (by rw [val_neg fa]; nlinarith only [h0, hL0])
    rw [val_neg fa, neg_div] at kn
    rw [sinh_two]
    refine shcMid_spec fa h1 h2 kp kn (div_nonneg h0.le hL0.le) ?_ ?_
    · rw [div_le_iff₀ hL0]; linarith only [h2, hL1]
    · rw [← Mathri.Real.exp_eq_two_rpow, ← Real.exp_add]
      have := Real.add_one_le_exp (val a + val a)
      linarith only [this, h1]
  · have h718 : val a ≤ 718 := h2.trans (by norm_num)
    obtain ⟨fh2, vh2⟩ := half64_spec
    have hb1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a| := by
      rw [abs_of_pos h0]; exact le_trans m1022_le (by linarith only [h1])
    have hb2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a * 2 ^ (-1 : ℤ)| := by
      rw [abs_of_pos (mul_pos h0 (two_zpow_pos _))]
      exact le_trans m1022_le (by norm_num; linarith only [h1])
    have fh : Fin64 (a * d64 wHalf64) := mul_fin fa fh2 (by
      rw [vh2, abs_of_pos (by linarith only [h0])]
      refine le_trans ?_ (show (2 : ℝ) ^ 10 ≤ 2 ^ (1023 : ℤ) from le_of_eq_of_le (by norm_num)
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (10 : ℤ) ≤ 1023)))
      norm_num; linarith only [h718])
    have vh : val (a * d64 wHalf64) = val a / 2 := by
      rw [mul_val fh, vh2, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num,
        roundAt_mul_two_zpow (-1) hb1 hb2, roundAt_of_onGrid (onGrid_val fa)]
      norm_num; ring
    have kp := hK _ fh (by rw [vh]; nlinarith only [h0, hL0]) (by rw [vh]; nlinarith only [h718, hL1])
    rw [vh, div_right_comm] at kp
    have ov := ovf_lo64 h0 h2
    rw [sinh_two] at ov ⊢
    refine shcBig_spec hsq kp ?_ fa (by linarith only [h1]) (by linarith only [h718])
      (ov.trans (le_of_eq (by norm_cast)))
    rw [le_div_iff₀ hL0]; nlinarith only [h1, hL2]

theorem ovfW : wordAbs 0x408668687662925c = 6307247359693404 / 2 ^ 43 := by
  unfold wordAbs; norm_num

theorem ovfW' : wordAbs 0x408668687662925b = 6307247359693403 / 2 ^ 43 := by
  unfold wordAbs; norm_num

/-- From the overflow word on, `sinhc x ≥ 2^1024`. -/
theorem ovf_ge {x : Binary64} (hx : Fin64 x)
    (hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408668687662925c) : 2 ^ 1024 ≤ sinhcR (val x) := by
  have h := word_ge hx (c := 0x408668687662925c) (by norm_num) hw
  rw [ovfW] at h
  have ha : 0 < |val x| := lt_of_lt_of_le (by norm_num) h
  rw [← sinhcR_abs, sinhcR_of_ne ha.ne']
  exact ovf_hi64 h

/-- Below the overflow word. -/
theorem le_of_lt_word {x : Binary64} (hx : Fin64 x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408668687662925c) :
    |val x| ≤ 6307247359693403 / 2 ^ 43 := by
  obtain ⟨h1, h2, -⟩ := word_cmp hx (c := 0x408668687662925b) (by norm_num)
  rw [ovfW'] at h1 h2
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with h | h
  · exact (h1 h).le
  · exact (h2 h).le

/-- **`sinhc` within an ulp** on every finite input whose result is finite. -/
theorem shcFn_spec {En : E64enWords} (hK : ChKerGood (efnKer64 En)) (hsq : SqGood dkE)
    (name : String) : SinhcSpec64 (shcFn En name).run 0 := by
  have eT : (0x3e50000000000000#64).toNat = 0x3e50000000000000 := rfl
  have eP : (0x3fc0000000000000#64).toNat = 0x3fc0000000000000 := rfl
  have eM : (0x403a000000000000#64).toNat = 0x403a000000000000 := rfl
  have eO : (0x408668687662925c#64).toNat = 0x408668687662925c := rfl
  have wT : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
  have wP : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num
  have wM : wordAbs 0x403a000000000000 = 26 := by unfold wordAbs; norm_num
  rw [shcFn_run]
  refine ⟨fun x hx hl => ?_, fun x hx h0 => ?_, shellF_inf.1, shellF_inf.2, fun x hx hl => ?_,
    fun x hx => shellF_nan hx⟩
  · rw [zpow_zero, one_mul]
    by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
    · rw [shellF_small hx (by rw [eT]; exact h)]
      have h1 := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 h
      rw [wT] at h1
      exact small_spec h1
    · rw [shellF_fin hx (by rw [eT]; exact h)]
      have h1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) h
      rw [wT] at h1
      have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408668687662925c := by
        by_contra hw
        exact absurd hl (not_lt.2 (ovf_ge hx hw))
      have h2 := le_of_lt_word hx hw
      obtain ⟨fa, -, e1, e3⟩ := sp64_abs hx (word_normal (le_trans (by norm_num) h1))
      rw [← e3] at e1
      have h0 : 0 < val (d64 (absW x).toNat) := by
        rw [e1]; exact lt_of_lt_of_le (by positivity) h1
      obtain ⟨s1, s2, s3⟩ := arms_spec hK hsq fa h0
      rw [e1, ← sinhcR_of_ne (e1 ▸ h0.ne'), sinhcR_abs] at s1 s2 s3
      unfold shcKF
      rw [word64_abs_toNat, eP, eM, eO, ite_eq_left hw, ← sp64_absW]
      rw [← sp64_absW] at hw
      split_ifs with c1 c2
      · rw [sp64_absW] at c1
        have := (word_cmp hx (c := 0x3fc0000000000000) (by norm_num)).1 c1
        rw [wP] at this
        exact s1 this.le
      · rw [sp64_absW] at c1 c2
        have k1 := word_ge hx (c := 0x3fc0000000000000) (by norm_num) c1
        have k2 := (word_cmp hx (c := 0x403a000000000000) (by norm_num)).1 c2
        rw [wP] at k1
        rw [wM] at k2
        exact s2 k1 k2.le
      · rw [sp64_absW] at c2
        have k1 := word_ge hx (c := 0x403a000000000000) (by norm_num) c2
        rw [wM] at k1
        exact s3 k1 h2
  · exact shellF_small hx (by rw [sp64_zero hx h0, eT]; norm_num)
  · have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408668687662925c := by
      intro hw
      have h2 := le_of_lt_word hx hw
      by_cases hv0 : val x = 0
      · rw [hv0, sinhcR, ite_eq_left rfl] at hl
        exact absurd hl (not_le.2 (one_lt_pow₀ (by norm_num) (by norm_num)))
      have ha : 0 < |val x| := abs_pos.2 hv0
      have h3 := ovf_lo64 ha h2
      rw [← sinhcR_of_ne ha.ne', sinhcR_abs] at h3
      have hP : (0 : ℝ) < 2 ^ 1024 := by positivity
      generalize (2 : ℝ) ^ 1024 = P at *
      norm_num at h3
      linarith only [h3, hl, hP]
    rw [shellF_fin hx (by rw [eT]; omega)]
    unfold shcKF
    rw [word64_abs_toNat, eP, eM, eO, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right hw]

end Mathri.Special.Sinhc.F64.P0
