/-
The two-stage correctly rounded binary64 `tanpi`: the fast shell (`fastTanIR`: the exact reduction and
the exact results on `2^-60 ≤ |x| < 2^43`) with the kernel of `tan`'s first stage (`tqKer`) on
`rh + rl = t·π` and `r = rh`, and its rounding test. The reduction is relatively accurate, so there is
no gate. The second stage is a whole program of its own, called cold.
-/
module

public import Mathri.Pi.F64.FastTan
public import Mathri.Pi.F64.CR.Quick
public import Mathri.Tan.F64.CR.QuickFn

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `(q0, rr, inv)` of the first stage. -/
def tpHL (ws : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 × Binary64 × Binary64 :=
  tqKer ws i (ppRH128 t) (ppRL128 t) (ppRH128 t)

/-- **The first stage is correct where its test passes.** -/
theorem tp_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {i : BitVec 32} {K : ℤ} {t : Binary64} {X : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256)
    (ft : Fin64 t) (htb : |val t| ≤ 1 / 256) (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ))
    (hX : X = K * Real.pi / 128 + val t * Real.pi)
    (hs0 : 1 / 2 ^ 61 ≤ |Real.sin X|) (hc0 : 1 / 2 ^ 61 ≤ |Real.cos X|)
    (htest : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wtE)
        (tpHL T.ws i t).1 ((tpHL T.ws i t).2.1 * (tpHL T.ws i t).2.2))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wtE)
        (tpHL T.ws i t).1 ((tpHL T.ws i t).2.1 * (tpHL T.ws i t).2.2)))) :
    Fin64 (ExecFloat.Binary.fma (tpHL T.ws i t).2.1 (tpHL T.ws i t).2.2 (tpHL T.ws i t).1) ∧
      val (ExecFloat.Binary.fma (tpHL T.ws i t).2.1 (tpHL T.ws i t).2.2 (tpHL T.ws i t).1) =
        Model.roundAt fmt (Real.tan X) := by
  obtain ⟨frh, frl, hh, -, hrh0, hred⟩ := ppDD128_spec ft htb hz
  have hrl := qp_rl ft htb frh
  change Fin64 (ppRH128 t) at frh
  change Fin64 (ppRL128 t) at frl
  change |val (ppRH128 t)| ≤ _ at hh
  change |val (ppRH128 t) + val (ppRL128 t) - _| ≤ _ at hred
  change val (ppRH128 t) = 0 ∨ _ at hrh0
  obtain ⟨sh, sl, ch, cl, hK, ⟨f0, f1, f2, f3⟩, hS, hC, tS, tC⟩ := tq_row hok hcr hw hi
  have hrb : |val t * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right htb Real.pi_pos.le
    linarith only [this, Real.pi_pos]
  have hr1 : |val t * Real.pi| ≤ 12273 / 1000000 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul htb Real.pi_lt_d4.le Real.pi_pos.le (by norm_num)
    linarith only [this]
  obtain ⟨hrm, -, -, -, h1le⟩ := tq_cell K hrb rfl rfl (congrArg Real.sin hX) (congrArg Real.cos hX)
    rfl rfl
  have hm : 1 / 2 ^ 62 ≤ |Real.sin X| * |Real.cos X| := by
    rcases le_total |Real.sin X| (1 / 2) with h | h
    · have := mul_le_mul hs0 (show 1 / 2 ≤ |Real.cos X| by linarith only [h, h1le]) (by norm_num)
        (abs_nonneg _)
      exact le_trans (by norm_num) this
    · have := mul_le_mul h hc0 (by norm_num) (abs_nonneg _)
      exact le_trans (by norm_num) this
  have hρ := abs_le_of_sub hred
  have hH : |val (ppRH128 t)| ≤ |val (ppRH128 t) + val (ppRL128 t)| + |val (ppRL128 t)| := by
    have := abs_sub (val (ppRH128 t) + val (ppRL128 t)) (val (ppRL128 t))
    rwa [add_sub_cancel_right] at this
  have hL0 := abs_nonneg (val (ppRL128 t))
  have hρ0 := abs_nonneg (val (ppRH128 t) + val (ppRL128 t))
  have hD : |val (ppRH128 t) + val (ppRL128 t) - val t * Real.pi| ≤
      9 / 2 ^ 69 * (|Real.sin X| * |Real.cos X|) := by linarith only [hred, hrm, hm]
  have H : TqIn sh sl ch cl (ppRH128 t) (ppRL128 t) (ppRH128 t) K X (val t * Real.pi) :=
    { fsh := f0, fsl := f1, fch := f2, fcl := f3, frh := frh, frl := frl, fr := frh, rowS := hS,
      rowC := hC, tS := tS, tC := tC, hh := hh, hrh0 := hrh0,
      hρ1 := by linarith only [hρ, hr1],
      hl := by linarith only [hrl, hh],
      hr := by
        rw [show val (ppRH128 t) - (val (ppRH128 t) + val (ppRL128 t)) = -val (ppRL128 t) by ring,
          abs_neg]
        linarith only [hrl, hH, hL0, hρ0]
      hr0 := hrb, hsX := congrArg Real.sin hX, hcX := congrArg Real.cos hX, hs0 := hs0, hc0 := hc0,
      hD := by linarith only [hD, hm] }
  obtain ⟨fq, frm, fi, -, -, hstrong⟩ := tqQ_spec H
  unfold tpHL at *
  rw [hK] at *
  generalize tqQ sh sl ch cl (ppRH128 t) (ppRL128 t) (ppRH128 t) = q at *
  obtain ⟨r1, r2⟩ := hstrong hD (by linarith only [hrl, hH, hρ, hrm, hm, hL0])
  have hcp : 0 < |Real.cos X| := lt_of_lt_of_le (by norm_num) hc0
  rw [← Real.tan_eq_sin_div_cos] at r1 r2
  have ht : |Real.tan X| * |Real.cos X| = |Real.sin X| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_mul_cancel₀ _ hcp.ne']
  have ht0 := abs_nonneg (Real.tan X)
  refine tq_test fq frm fi r1 r2 ?_ ?_ htest
  · have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one X) ht0
    linarith only [this, ht, hs0]
  · have := mul_le_mul_of_nonneg_left hc0 ht0
    linarith only [this, ht, Real.abs_sin_le_one X]

/-! ## The program -/

/-- The result `RN(rr·inv + q0)` where the test passes, else `s`. -/
def tpSel (q0 rr inv s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wtE) q0 (rr * inv))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wtE) q0 (rr * inv))) then
    ExecFloat.Binary.fma rr inv q0
  else s

/-- The rest of the main path: the first stage's value where its test passes, else the second
stage's. -/
def tpRest (ws : List (BitVec 64)) (slow : Fn1D) (ux : BitVec 64) (i : BitVec 32) (t : Binary64) :
    Binary64 :=
  tpSel (tpHL ws i t).1 (tpHL ws i t).2.1 (tpHL ws i t).2.2
    (slow.run (ExecFloat.Binary.ofNatBits ux.toNat))

/-- `tpSel`, in the context `[inv, rr, q0, rl, rh, i, t, kf, ax, ux, x]`. -/
def tpSelIR (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "The quotient is q0 + p with p = rr*inv. Rounding test: lo and hi are q0 + p with") <|
  .note (.rem "the error bound taken off and added. If they agree, v is correctly rounded.") <|
  .let_ "v" (.fma64 (v# 1) (v# 0) (v# 2))
  (.let_ "p" (.mul64 (v# 2) (v# 1))
  (.let_ "lo" (.add64 (v# 4) (.fma64 (v# 4) (.neg64 (.f64 wtE)) (v# 0)))
  (.let_ "hi" (.add64 (v# 5) (.fma64 (v# 5) (.f64 wtE) (v# 1)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      (v# 3) (qkSlow sname slow (.ofBits64 (v# 13)))))))

private theorem tpSelIR_eval (sname : String) (slow : Exp [.f64] .f64) (inv rr q0 rl rh : Binary64)
    (i : BitVec 32) (t kf : Binary64) (ax ux : BitVec 64) (x : Binary64) :
    (tpSelIR sname slow).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons inv (.cons rr (.cons q0 (.cons rl (.cons rh (.cons i (.cons t (.cons kf (.cons ax
        (.cons ux (.cons x .nil))))))))))) =
      tpSel q0 rr inv (slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (ExecFloat.Binary.ofNatBits ux.toNat) .nil)) := by
  simp only [tpSelIR, Exp.evalP, Env.get, qkSlow_eval, decide_eq_true_eq]
  rfl

/-- `tpRest`, in the context `[i, t, kf, ax, ux, x]`. -/
def tpRestIR (ws : List (BitVec 64)) (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "First stage: t*pi as rh + rl, then the tan kernel at i.") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wPI))
  (.let_ "rl" (.fma64 (v# 2) (.f64 wPI2) (.fma64 (v# 2) (.f64 wPI) (.neg64 (v# 0))))
  (unpack3 (tqCall ws (v# 2) (v# 1) (v# 0) (v# 1)) (tpSelIR sname slow)))

private theorem tpRestIR_ok (ws : List (BitVec 64)) (sname : String) (slow : Fn1D) :
    FastRestOK (tpRestIR ws sname slow.body) (tpRest ws slow) := by
  intro i t kf ax ux x
  have hK : tqKer ws i (ppRH128 t) (ppRL128 t) (ppRH128 t) = tpHL ws i t := (rfl)
  simp only [ppRL128, ppRH128] at hK
  rw [tpRestIR]
  simp only [Exp.evalP, Env.get, unpack3_eval]
  rw [tqCall_eval (q := tpHL ws i t) (hq := by simpa only [Exp.evalP, Env.get] using hK)]
  simp only [tpSelIR_eval, tpRest, Fn1D.run, Exp.eval]

/-- The function: `slow` is the second stage, and the program outside `2^-60 ≤ |x| < 2^43`. -/
def tpFn (ws : List (BitVec 64)) (slow : Fn1D) (name sname : String) : Fn1D :=
  ⟨name, fastTanIR (tpRestIR ws sname slow.body) sname slow.body⟩

/-- **The two-stage `tanpi`**, over a correctly rounded second stage, is correctly rounded. -/
theorem tpFn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    (slow : Fn1D) (hslow : PiSpec64 .tan slow.run none) (name sname : String) :
    PiSpec64 .tan (tpFn T.ws slow name sname).run none := by
  refine fastTan_spec (tpRestIR_ok T.ws sname slow) ?_ slow hslow name sname
  intro x hx hlo hhi hn2
  have hux : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat : Binary64) = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
  unfold tpRest tpSel
  rw [hux]
  split_ifs with h
  · exact tp_ok hok hcr hw hidx ft htb hz (X := Real.pi * val x) (by rw [vt]; ring)
      (sin_pi_lower64_signed (onGrid_val hx) hlo
        (fun n h => hn2 (2 * n) (by rw [h]; push_cast; ring)))
      (cos_pi_lower64_signed (onGrid_val hx)
        (fun n h => hn2 (2 * n + 1) (by rw [h]; push_cast; ring))) h
  · exact hslow.1 x hx hn2

end Mathri.Pi
