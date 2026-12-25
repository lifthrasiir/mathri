/-
**The binary64 `entr` is within 4 ulp** (`entr_spec`), as the binary64 `xlogy`, whose logarithm and
signed product it runs, at `(-x, x)`.
-/
module

public import Mathri.Entr.F64.P2.Fn
public import Mathri.Xlogy.F64.P2.Spec
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Entr.F64

open Mathri.F64 Mathri.F64.Pair Mathri.F64.XLog FloatLib.Floats

/-- The main path is on the finite `x > 0`. -/
private theorem main_iff' (x : Binary64) :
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

private theorem shell_ends (kr : Binary64 → Binary64) : EntrEnds64 (shell kr) := by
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

/-- **The binary64 `entr`**, around a binary64 `log` within one ulp. -/
theorem entr_spec (nm sfx : String) {l : IR.Fn1D} (h : Log.LogSpec64 l.run 0) (name : String) :
    EntrSpec64 (entrFn sfx (Xlogy.F64.lnIR nm l.body) name).run 2 := by
  rw [show (entrFn sfx (Xlogy.F64.lnIR nm l.body) name).run =
    shell (fun x => sprod (-x) ((Xlogy.F64.lnIR nm l.body).eval (.cons x .nil))) from
      funext fun x => entrFn_run sfx _ name x]
  refine ⟨fun x fx hx => ?_, shell_ends _⟩
  unfold shell
  rw [ite_eq_left (decide_eq_true ((main_iff' x).2 ⟨fx, hx⟩))]
  obtain ⟨f, e⟩ := Xlogy.F64.isLog nm h x fx hx
  have := sprod_spec (neg_fin fx) f (by rw [val_neg fx]; linarith only [hx]) e
  rwa [val_neg fx, neg_mul] at this

end Mathri.Entr.F64
