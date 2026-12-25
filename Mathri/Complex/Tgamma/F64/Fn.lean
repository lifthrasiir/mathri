/-
The binary64 `ctgamma` keeps the promise `CtgammaSpec64` within `256·(1 + κ)` ulp of the modulus
(`core_spec`).
-/
module

public import Mathri.Complex.Tgamma.F64.Prog
public import Mathri.Complex.Tgamma.Spec
public import Mathri.Complex.Exp.Spec
public import Mathri.Sinh.Spec
public import Mathri.Log.Spec
public import Mathri.Pi.Spec
import Mathri.Complex.Tgamma.F64.Large
import Mathri.Complex.Tgamma.F64.Small
import Mathri.Complex.Tgamma.F64.Pole
import Mathri.Complex.Tgamma.F64.Refl
import Mathri.Complex.Tgamma.F64.Far
import Mathri.Complex.Tgamma.F64.Ends
import Mathri.F64.Result
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Log (CLogSpec64)
open _root_.Mathri.Tgamma (Reg TgammaSpec64CR)

/-- A correctly rounded real part and an exact zero. -/
private theorem nclose_real {r : Binary64 × Binary64} {v e : ℝ} (h : F64.RN64 r.1 v) (hy : Fin64 r.2)
    (h0 : val r.2 = 0) (he : 1 ≤ e) : NClose64 r (v : ℂ) e := by
  have u0 := ulp64_nonneg v
  have hu : F64.ulp ‖(v : ℂ)‖ = F64.ulp v := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases abs_choice v with h | h
    · rw [h]
    · rw [h, F64.ulp_neg]
  have hm : 2 ^ (0 : ℤ) * F64.ulp v ≤ e * F64.ulp v :=
    mul_le_mul_of_nonneg_right (by rw [zpow_zero]; exact he) u0
  have h3 : 0 ≤ e * F64.ulp v := mul_nonneg (zero_le_one.trans he) u0
  refine ⟨?_, .inl ⟨hy, ?_⟩⟩
  · rw [hu, Complex.ofReal_re]
    rcases h.close le_rfl with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨a, b.trans hm⟩
    · unfold F64.infOf64 at a
      by_cases hv : v < 0
      · rw [ite_eq_left hv] at a
        rw [abs_of_neg hv] at b
        exact .inr (.inr ⟨a, by linarith only [b, hm]⟩)
      · rw [ite_eq_right hv] at a
        rw [abs_of_nonneg (not_lt.1 hv)] at b
        exact .inr (.inl ⟨a, by linarith only [b, hm]⟩)
  · rw [hu, Complex.ofReal_im, h0, sub_zero, abs_zero]; exact h3

private theorem norm_12 {x y : Binary64} (h : ¬ (|val y| < 12 ∧ val x < 12)) : 12 ≤ ‖c64 (x, y)‖ := by
  by_cases hy : |val y| < 12
  · exact (not_lt.1 fun k => h ⟨hy, k⟩).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm (c64 (x, y))))
  · exact (not_lt.1 hy).trans (Complex.abs_im_le_norm (c64 (x, y)))

theorem core_spec (name : String) {lg ex : Fn2DI} {r : Fns} (hl : CLogSpec64 false 1 lg.run 3)
    (he : Exp.CexpSpec64 ex.run 3) (hn : Mathri.Log.LogSpec64CR r.ln.run)
    (hsp : Mathri.Pi.SinPiSpec64 r.sp.run none) (hcp : Mathri.Pi.CosPiSpec64 r.cp.run none)
    (hsh : Mathri.Sinh.SinhSpec64CR r.sh.run) (hch : Mathri.Sinh.CoshSpec64CR r.ch.run)
    (hg : TgammaSpec64CR r.tg.run) : CtgammaSpec64 (tgFn name lg ex r).run 8 := by
  have hR := core_real (name := name) (lg := lg) (ex := ex) hg
  refine ⟨fun x y hx hy hr hκ => ?_, hR, core_ends hg⟩
  have he' : ExpOk ex.run := fun a b fa fb => he.1 _ _ fa fb
  by_cases h0 : val y = 0
  · obtain ⟨a, b⟩ := (hR x y hy h0).1 hx (hr h0)
    have e : c64 (x, y) = ((val x : ℝ) : ℂ) := Complex.ext rfl h0
    rw [e, Complex.Gamma_ofReal, ← e]
    refine nclose_real a (by rw [b]; exact hy) (by rw [b]; exact h0) ?_
    have := kap_nonneg (c64 (x, y))
    norm_num; linarith only [this]
  have hp := fun h => pole_ok (x := x) (y := y) hsp hcp hsh hch hx hy h h0
  rcases le_or_gt (1 / 2) (val x) with h1 | h1
  · by_cases h2 : |val y| < 12 ∧ val x < 12
    · rw [run_small hx hy h0 h1 h2.1 h2.2]
      exact small_close hl he' hx hy h0 h1 h2.1 h2.2
    · rw [run_large hx hy h0 h1 h2]
      exact large_close hl he' hx hy h0 h1 (norm_12 h2) hκ
  · rcases lt_or_ge |val y| 12 with h2 | h2
    · rcases lt_or_ge (-11) (val x) with h3 | h3
      · rw [run_rsmall hx hy h0 h1 h2 h3]
        exact rsmall_close hl he' hx hy h0 h1.le h2 h3 (hp h2.le)
      · rw [run_rpole hx hy h0 h3 h2]
        exact rpole_close hl he' hn hx hy h0 h3 h2 (hp h2.le) hκ
    · rw [run_rhigh hx hy h0 h1 h2]
      exact rhigh_close hl he' hx hy h1.le h2 hκ

end Mathri.Complex.Tgamma.F64
