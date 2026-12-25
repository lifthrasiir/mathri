/-
The binary64 `entr` around a kernel on finite `x > 0`: a NaN gives NaN, `±0` give `+0`, and every
other
input `-∞` (`shell_ends`).
-/
module

public import Mathri.Special.Entr.Spec
public import Mathri.Special.F64.XLogFn
import Mathri.Special.F64.XLogSpec
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Entr.F64

open Mathri.IR Mathri.F64 Mathri.F64.Pair Mathri.F64.XLog FloatLib.Floats

/-- The whole function: the words `1` to `0x7fefffffffffffff` are the finite `x > 0`. -/
def shell (kr : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if decide ((wd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then kr x
  else if decide ((0x7ff0000000000000#64).toNat < (wAbs x).toNat) then qnan
  else if decide (wAbs x = 0#64) then ExecFloat.Binary.ofNatBits (0#64).toNat
  else ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat

/-- The program around a kernel. -/
def shellIR (sfx : String) (kr : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.ult (.isub (.bits64 (v# 0)) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    (.call (ps := [.f64]) ("entr_ker" ++ sfx) .hot kr (.tcons (v# 0) .tnil))
    (.ite (.ult (.word 0x7ff0000000000000#64) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.word 0x7ff8000000000000#64))
      (.ite (.eq (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64))
          (.ofBits64 (.word 0#64))
        (.ofBits64 (.word 0xfff0000000000000#64))))

/-- The function around a kernel, a program on `[x]`. -/
def krFn (sfx : String) (kr : Exp [.f64] .f64) (name : String) : Fn1D := ⟨name, shellIR sfx kr⟩

private theorem ite_eval {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ)
    {c' : Bool} {a' b' : t.denote} (hc : c.eval ρ = c') (ha : a.eval ρ = a') (hb : b.eval ρ = b') :
    (Exp.ite c a b).eval ρ = if c' then a' else b' := by
  subst hc ha hb; rfl

theorem krFn_run (sfx : String) {kr : Exp [.f64] .f64} {f : Binary64 → Binary64} (name : String)
    (x : Binary64) (hk : kr.eval (.cons x .nil) = f x) : (krFn sfx kr name).run x = shell f x := by
  rw [Fn1D.run, show (krFn sfx kr name).body = shellIR sfx kr from rfl]
  unfold shellIR shell
  exact ite_eval _ _ _ _ rfl hk (ite_eval _ _ _ _ rfl rfl (ite_eval _ _ _ _ rfl rfl rfl))

/-- The main path is on the finite `x > 0`. -/
theorem main_iff' (x : Binary64) :
    (wd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔ Fin64 x ∧ 0 < val x := by
  have hw := toNatBits_lt64 x
  have e : (wd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔
      0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by
    rw [BitVec.toNat_sub, wd_toNat]; simp only [BitVec.toNat_ofNat]; omega
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    have f := fin_of_magword (x := x) (by omega)
    obtain ⟨a, -, b, -⟩ := val_word_sign x f
    exact ⟨f, lt_of_le_of_ne (a (by omega)) (b (by omega)).symm⟩
  · rintro ⟨f, h⟩
    have h1 := word_fin f
    have h2 := word_nonzero f h.ne'
    have h3 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (val_word_sign x f).2.1 (not_lt.1 hc)
      linarith only [this, h]
    omega

private theorem shell_off {x : Binary64} (kr : Binary64 → Binary64) (h : ¬ (Fin64 x ∧ 0 < val x))
    (hn : ExecFloat.Binary.isNaN x = false) :
    shell kr x = if wAbs x = 0#64 then zero64 else ninf64 := by
  unfold shell
  rw [ite_eq_right (fun k => h ((main_iff' x).1 (of_decide_eq_true k))),
    ite_eq_right (fun k => by
      rw [(nan_iff_wAbs x).2 (of_decide_eq_true k)] at hn; exact Bool.noConfusion hn)]
  simp only [decide_eq_true_eq]
  rfl

theorem shell_ends (kr : Binary64 → Binary64) : EntrEnds64 (shell kr) := by
  refine ⟨fun x h => ?_, fun x f h => ?_, fun x f h => ?_, ?_, ?_⟩
  · unfold shell
    rw [ite_eq_right (fun k => nan_not_fin h ((main_iff' x).1 (of_decide_eq_true k)).1),
      ite_eq_left (decide_eq_true
        (show (0x7ff0000000000000#64).toNat < (wAbs x).toNat from (nan_iff_wAbs x).1 h))]
    decide
  · rw [shell_off kr (fun k => k.2.ne' h) (not_nan_of_fin f), ite_eq_left]
    apply BitVec.eq_of_toNat_eq
    rw [wAbs_toNat, word_zero f h]; rfl
  · rw [shell_off kr (fun k => lt_asymm k.2 h) (not_nan_of_fin f), ite_eq_right]
    intro k
    have h1 := congrArg BitVec.toNat k
    rw [wAbs_toNat] at h1
    exact h.ne (zero_of_magword h1).2
  · rw [shell_off kr (fun k => absurd k.1 (by decide)) (by decide), ite_eq_right (by decide)]
  · rw [shell_off kr (fun k => absurd k.1 (by decide)) (by decide), ite_eq_right (by decide)]

end Mathri.Special.Entr.F64
