/-
The cells of degree 7 of `mathri_erff_cr` and `mathri_erfcf_cr` (`Mathri.Erf.F32.CR.Estrin.Fn`) on a
binary64 argument: the programs of `erf_p4` and `erfc_p5` with FMA (docs/erf.md, docs/erfc.md). The
tables are those of the binary32 functions.

    s = x + 1.5·2^(52-k),   i = word(s) - (word(1.5·2^(52-k)) - J)
    i < N and 2^-149 ≤ |x|:  h = x - (s - 1.5·2^(52-k)),  Σ T[8i + n]·hⁿ, n = 0 … 7     Estrin's scheme
    otherwise                a whole program of the family, a function of its own
-/
module

public import Mathri.Erf.F32.CR.Estrin.Fn
public import Mathri.Erf.F64.MagicRed
public import Mathri.Erf.F64.CR.Row.Dir
public import Mathri.Erf.F64.Row.Fn
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of `2^-149`. -/
def wE149 : ℕ := 0x36a0000000000000

/-- The kernel. -/
def est64Ker (W : EstW) (x : Binary64) : Binary64 :=
  Tr.est8.flt (x - mag64T W.k x) (rowOf W.T ((mag64I W.k W.J x).setWidth 32))

/-- The model, `g` the other program. -/
def est64F (W : EstW) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (mag64I W.k W.J x).toNat < W.N then
    if (absW x).toNat < wE149 then g x else est64Ker W x
  else g x

/-- The body, from the words `M` of the addend and `I` of the first cell. -/
def est64Body (M I N : ℕ) (T : List (BitVec 64)) (g : Fn1D) (slow : String) : Exp [.f64] .f64 :=
  .let_ (.add64 (v# 0) (.f64 M)) <|
  .let_ (.isub (.bits64 (v# 0)) (.word (BitVec.ofNat 64 I))) <|
  -- [i, s, x]
  .ite (.expect (.ult (v# 0) (.word (BitVec.ofNat 64 N))) true)
    (.ite (.expect (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
        (.word (BitVec.ofNat 64 wE149))) false)
      (dirCall g slow (v# 2))
      (.let_ (.trunc (v# 0)) <|
       .let_ (.sub64 (v# 3) (.sub64 (v# 2) (.f64 M))) (estIR T)))
    (dirCall g slow (v# 2))

/-- The program. -/
def est64Fn (W : EstW) (g : Fn1D) (slow name : String) : Fn1D :=
  ⟨name, est64Body (mag64W W.k) (mag64W W.k - W.J) W.N W.T g slow⟩

theorem est64Body_evalP (M I N : ℕ) (T : List (BitVec 64)) (g : Fn1D) (slow : String) (x : Binary64) :
    (est64Body M I N T g slow).evalP rwPool (Env.cons (t := .f64) x .nil) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + f64w M)) - BitVec.ofNat 64 I).toNat <
          (BitVec.ofNat 64 N).toNat then
        if (absW x).toNat < (BitVec.ofNat 64 wE149).toNat then g.run x
        else Tr.est8.flt (x - (x + f64w M - f64w M)) (rowOf T
          ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + f64w M)) - BitVec.ofNat 64 I).setWidth 32))
      else g.run x := by
  unfold est64Body
  rw [let_eval, let_eval]
  refine ite_eval rfl ?_ rfl
  refine ite_eval rfl rfl ?_
  rw [let_eval, let_eval]
  exact estIR_evalP T rwPool _ _ _

private theorem est64_run (M I N : ℕ) (T : List (BitVec 64)) (g : Fn1D) (slow name : String)
    (x : Binary64) : Fn1D.run ⟨name, est64Body M I N T g slow⟩ x =
      (est64Body M I N T g slow).evalP rwPool (Env.cons (t := .f64) x .nil) := rfl

/-- **The program is its model.** -/
theorem est64Fn_run (W : EstW) (hN : W.N < 2 ^ 64) (g : Fn1D) (slow name : String) (x : Binary64) :
    (est64Fn W g slow name).run x = est64F W g.run x := by
  have eN : (BitVec.ofNat 64 W.N).toNat = W.N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  have e149 : (BitVec.ofNat 64 wE149).toNat = wE149 := by decide
  unfold est64Fn
  rw [est64_run, est64Body_evalP, eN, e149]
  unfold est64F est64Ker mag64I mag64T mag64S mag64M f64w
  generalize mag64W W.k = M
  rfl

/-- `|x|` from its word. -/
theorem est64_ge {x : Binary64} (hx : Fin64 x) (h : ¬ (absW x).toNat < wE149) :
    1 / 2 ^ 149 ≤ |val x| := by
  rw [sp64_absW] at h
  have := word_ge hx (c := wE149) (by unfold wE149; norm_num) h
  refine le_trans (le_of_eq ?_) this
  unfold wordAbs wE149; norm_num

/-- From a relative error to ulps. -/
theorem to_ulp64 {ρ : ℝ} {p : ℕ} (h : ρ * 2 ^ 53 ≤ 2 ^ p) (h0 : 0 ≤ ρ) {E d : ℝ} (hd : d ≤ ρ * |E|) :
    d ≤ 2 ^ (p : ℤ) * F64.ulp E := by
  have u1 := F64.ulp_ge E
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have hu : 0 ≤ F64.ulp E := le_trans (by positivity) u1
  have e1 : |E| ≤ 2 ^ 53 * F64.ulp E := by linarith only [u1]
  have e2 := mul_le_mul_of_nonneg_left e1 h0
  have e3 := mul_le_mul_of_nonneg_right h hu
  rw [zpow_natCast]
  linarith only [hd, e2, e3]

end Mathri.Erf
