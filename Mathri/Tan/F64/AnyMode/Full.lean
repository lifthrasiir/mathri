/-
The binary64 `tan` of the SPMD versions on the inputs their short path leaves, in round-to-nearest with FMA: the
programs of the directed modes on the wide reduction (`Mathri.Tan.tanWNearFn`, `Mathri.Tan.tanLowFn`), which
take every finite `x` on one path whose Payne–Hanek is in binary64 (`Mathri.Sin.phFM`), and NaN elsewhere.
-/
module

public import Mathri.Tan.F64.AnyMode.Low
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

/-- `g` on the finite `x`, `x` itself with its flag where it is tiny. -/
def tanFullFn (name : String) (g : Fn1D) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64))) (.word wAnInf))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64))) (.word wAnLo))
      (.note (.rem "|x| < 2^-27: the result rounds to x.") (.flag .underflow (v# 0) (v# 0))) g.body)
    (.note (.rem "Inf or NaN.") (.flag .invalid (v# 0) (.ofBits64 (.word (0x7ff8000000000000#64)))))⟩

theorem tanFullFn_run (name : String) (g : Fn1D) (x : Binary64) : (tanFullFn name g).run x =
    if alt64Cond wAnInf x then (if alt64Cond wAnLo x then x else g.run x)
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  unfold tanFullFn Fn1D.run Exp.eval alt64Cond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

private theorem anInf_cond_iff (x : Binary64) : alt64Cond wAnInf x ↔ Fin64 x := by
  refine ⟨anInf_cond, fun h => ?_⟩
  have h := (fin_iff_word64 x).1 h
  have hw := toNatBits_lt64 x
  unfold alt64Cond
  rw [word64_abs_toNat, show wAnInf.toNat = 2047 * 2 ^ 52 from rfl]
  omega

/-- **The full function within `2^p` ulp** for a program that is so in round-to-nearest from `2^-27` up. -/
theorem tanFullFn_spec {g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hg : ∀ x, Fin64 x → ¬ alt64Cond wAnLo x →
      Fin64 (g.runM .nearest x) ∧ |val (g.runM .nearest x) - Real.tan (val x)| ≤ 2 ^ p * ulp (Real.tan (val x)))
    (name : String) : TanSpec64 (tanFullFn name g).run p := by
  have inf : ∀ x, Fin64 x → alt64Cond wAnInf x := fun x hx => (anInf_cond_iff x).2 hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [tanFullFn_run, ite_eq_left (inf x hx)]
    split_ifs with h
    · exact ⟨hx, (tw_tiny hx h).trans (ulp_le_zpow_mul hp _)⟩
    · have := hg x hx h; rwa [Fn1D.runM_nearest] at this
  · rw [tanFullFn_run, ite_eq_right (fun h => hx ((anInf_cond_iff x).1 h))]
    decide +kernel
  · rw [tanFullFn_run, ite_eq_left (inf x hx)]
    have : alt64Cond wAnLo x := by
      by_contra h
      have := (anLo_cond hx).2 h
      rw [h0, abs_zero] at this; norm_num at this
    exact ite_eq_left this

/-- **Faithful in round-to-nearest**: one rounding of `q0 + rr·inv`. -/
theorem tanWNear_nearest (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {x : Binary64} (hx : Fin64 x) (h : ¬ alt64Cond wAnLo x) :
    Fin64 (tanWNear vec T.ws .nearest x) ∧
      |val (tanWNear vec T.ws .nearest x) - Real.tan (val x)| ≤ ulp (Real.tan (val x)) := by
  unfold tanWNear
  rw [ite_eq_right h]
  have hlo := (anLo_cond hx).2 h
  obtain ⟨K, H⟩ := wRedM_ok vec .nearest hx hlo
  have c1 := Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have rel := tw_rel (onGrid_val hx) hlo
  obtain ⟨fq, -, -, -, fr, fi, e1, e2⟩ :=
    tqKerM_near hok hcr hw .nearest H (tnSin_low hx hlo) c1 (fun h => (rel h).1) (fun h => (rel h).2)
  obtain ⟨y1, y2⟩ := tnTan_range hx hlo
  unfold tanWQ
  generalize tqKerM T.ws .nearest (wRedM vec .nearest x).1 (wRedM vec .nearest x).2.1 (wRedM vec .nearest x).2.2
    (ExecFloat.Binary.add (wRedM vec .nearest x).2.1 (wRedM vec .nearest x).2.2 .nearest) = q at fq fr fi e1 e2 ⊢
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hy0 := abs_nonneg (Real.tan (val x))
  have b := abs_le_of_sub e1
  rw [add_comm] at b
  obtain ⟨f, v⟩ := fmaM_val .nearest fr fi fq (by linarith only [b, y2, big])
  refine ⟨f, ?_⟩
  rw [v, add_comm]
  refine faithful (e1.trans ?_)
  have h2 := ulp_ge (Real.tan (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h2
  linarith only [h2, hy0]

/-- `tanWNearFn` as the full function, `p ≥ 0`. -/
theorem tanWNearFull_spec {p : ℤ} (hp : 0 ≤ p) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (vec : Bool)
    (name n : String) : TanSpec64 (tanFullFn name (tanWNearFn vec T.ws n)).run p :=
  tanFullFn_spec hp (fun x hx h => by
    rw [tanWNearFn_runM]
    obtain ⟨a, b⟩ := tanWNear_nearest vec hok hcr hw hx h
    exact ⟨a, b.trans (ulp_le_zpow_mul hp _)⟩) name

/-- `tanLowFn` as the full function, `p ≥ 10`. -/
theorem tanLowFull_spec {p : ℤ} (hp : 10 ≤ p) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (vec : Bool)
    (name n : String) : TanSpec64 (tanFullFn name (tanLowFn vec T.ws n)).run p :=
  tanFullFn_spec (by omega) (fun x hx _ => by
    rw [tanLowFn_runM]
    obtain ⟨a, b, -⟩ := tanLowF_spec vec hok hcr hw .nearest hx
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
      ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)))⟩) name

end Mathri.Tan
