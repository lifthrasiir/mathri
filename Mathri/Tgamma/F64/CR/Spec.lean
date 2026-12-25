/-
**`tgCrFn` rounds `Γ(x)` to nearest** (`Mathri.Tgamma.TgammaSpec64CR`), on the axiom
`Mathri.TMD.tgamma_tmd`:

* `tgCrProg_eval`: the program as a case distinction on the word of `x`;
* `tg_acc`: the accurate path's value is `RN(Γ x)` on its domain;
* `tgCr_spec`.
-/
module

public import Mathri.Tgamma.F64.CR.Fn
public import Mathri.Tgamma.Spec
import Mathri.Tgamma.F64.CR.FastSpec
import Mathri.Tgamma.F64.CR.Int
import Mathri.Tgamma.F64.CR.Bounds
import Mathri.Real.GammaBounds
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Word
import Mathri.Pow.F64.Shell
import Mathri.F64.Sign
import Mathri.F64.Word
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow Mathri.IR Mathri.Lgamma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Tgamma.F64.CR.IntData (tgInt)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The program -/

/-- The accurate path's program on `x`. -/
def tgCrAccP (x : Binary64) : Binary64 :=
  tgCrAcc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- The word of `x`. -/
abbrev tgB (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- The word of `|x|`. -/
abbrev tgA (x : Binary64) : BitVec 64 := tgB x &&& 0x7fffffffffffffff#64

/-- The program's value. -/
noncomputable def tgCrW (nf : Bool) (x : Binary64) : Binary64 :=
  if (tgA x).toNat < 0x7ff0000000000000 then
    if tgA x = 0#64 then
      ExecFloat.Binary.ofNatBits
        (0x7ff0000000000000#64 ||| (tgB x &&& 0x8000000000000000#64)).toNat
    else if decide (x < fw 0x406573fae561f648) then
      if yNotIntD (tgA x) then
        if (tgA x).toNat < 0x3950000000000000 then
          ExecFloat.Binary.ofNatBits
            (tgRnW (tgB x &&& 0x8000000000000000#64) (tgTinyW x)).toNat
        else if decide (fw 0xc067000000000000 < x) then tgCrM nf x (tgCrAccP x)
        else ExecFloat.Binary.ofNatBits (tgUnderW (tgA x)).toNat
      else if (tgB x).toNat < 0x8000000000000000 then
        ExecFloat.Binary.ofNatBits (tgRnW 0#64
          ((tgTableIR (Γ := [.f64]) (v# 0)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
            (.cons x .nil))).toNat
      else ExecFloat.Binary.ofNatBits 0x7ff8000000000000
    else ExecFloat.Binary.ofNatBits 0x7ff0000000000000
  else if tgB x = 0xfff0000000000000#64 then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else x + x

theorem tgCrProg_eval (nf : Bool) (x : Binary64) : (tgCrFn nf).run x = tgCrW nf x := by
  have e : (tgCrFn nf).run x =
      (tgCrProg nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := rfl
  rw [e]
  have eflag : ∀ {Γ : List Ty} {s t : Ty} (k : Flag) (a : Exp Γ s) (c : Exp Γ t) (σ : Env Γ)
      (q : Nat → Binary32), (Exp.flag k a c).evalP q σ = c.evalP q σ := fun _ _ _ _ _ => by
    simp only [Exp.evalP]
  have eor : ∀ {Γ : List Ty} (a c : Exp Γ .u64) (σ : Env Γ) (q : Nat → Binary32),
      (Exp.or a c).evalP q σ = a.evalP q σ ||| c.evalP q σ := fun _ _ _ _ => by
    simp only [Exp.evalP]
  have rn : ∀ (s : Exp [.u64, .u64, .u64, .f64] .u64) (n : Exp [.u64, .u64, .f64] .u64)
      (σ : Env [.u64, .u64, .f64]) (q : Nat → Binary32) (v : BitVec 64),
      s.evalP q (.cons (n.evalP q σ) σ) = v →
      (tgRnIR s n).evalP q σ = tgRnW v (n.evalP q σ) := fun s n σ q v h =>
    tgRnIR_eval s n q σ h
  have tb : (tgTableIR (Γ := [.u64, .u64, .f64]) (v# 2)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (tgA x) (.cons (tgB x) (.cons x .nil))) =
      (tgTableIR (Γ := [.f64]) (v# 0)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil) := by
    simp only [tgTableIR, Exp.evalP, Env.get]
  have eb : (Exp.bits64 (v# 0) : Exp [.f64] .u64).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = tgB x := by rw [ev_bits, ev_var, get0]
  have ea : (Exp.and (v# 0) (.word 0x7fffffffffffffff#64) : Exp [.u64, .f64] .u64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (tgB x) (.cons x .nil)) = tgA x := by
    rw [ev_and, ev_var, get0, ev_word]
  unfold tgCrProg tgCrW
  rw [ev_note, ev_note, ev_note, ev_let, eb, ev_let, ea]
  simp only [ev_note, ev_ite, ev_ult, ev_eq, ev_word, ev_var, get0, getS, ev_lt, ev_f64, eflag,
    ev_ofBits, eor, ev_and, ev_add, ev_call1, yNotIntDIR_eval, tgCrIR_eval, tgUnderIR_eval,
    tgBadIR, tgTinyFlagIR_eval, decide_eq_true_eq]
  rw [rn _ _ _ _ (tgB x &&& 0x8000000000000000#64) (by rw [ev_and, ev_var, getS, getS, get0,
      ev_word]),
    rn _ _ _ _ 0#64 (by rw [ev_word]), tgTinyIR_eval, tb, ev_var, getS, getS, get0]
  rfl

/-! ## The accurate path -/

private theorem top_spec : Fin64 (fw 0x406573fae561f648) ∧
    val (fw 0x406573fae561f648) = TMD.tgammaTop := by
  have h : Fin64 (fw 0x406573fae561f648) ∧
      val (fw 0x406573fae561f648) = (6038495938344520 / 2 ^ 45 : ℚ) :=
    of_decodes (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; unfold TMD.tgammaTop; push_cast; rfl⟩

private theorem low_spec : Fin64 (fw 0xc067000000000000) ∧
    val (fw 0xc067000000000000) = -184 := by
  have h : Fin64 (fw 0xc067000000000000) ∧ val (fw 0xc067000000000000) = (-184 : ℚ) :=
    of_decodes (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; push_cast; rfl⟩

/-- **The accurate path's words.** -/
theorem tg_acc_words {x : Binary64} (fx : Fin64 x)
    (h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|) (hlo : -184 < val x) (hhi : val x < TMD.tgammaTop)
    (hni : ∀ j : ℤ, val x ≠ j) :
    tgCellBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      (tgSgn x, (ow (tgAccN x), ())) := by
  obtain ⟨hin, hV, -⟩ := acc_data fx h106 hlo hhi hni
  exact tgCellBody_eval x hin hV

private theorem x50 {x : Binary64} (hlo : -184 < val x) (hhi : val x < TMD.tgammaTop) :
    |val x| ≤ 2 ^ 50 := by
  have htop : TMD.tgammaTop ≤ 184 := by unfold TMD.tgammaTop; norm_num
  have : |val x| ≤ 184 := abs_le.2 ⟨hlo.le, hhi.le.trans htop⟩
  exact this.trans (by norm_num)

/-- The sign word of the accurate path. -/
theorem tg_sign {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 2 ^ 50)
    (hni : ∀ j : ℤ, val x ≠ j) :
    tgSgn x = sgw (decide (Real.Gamma (val x) < 0)) ∧
      (Real.Gamma (val x) < 0 ↔ decide (Real.Gamma (val x) < 0) = true) :=
  ⟨(sgn_spec fx h (.inr hni)).2, by rw [decide_eq_true_eq]⟩

-- The body is a variable: `simp` must not unfold the accurate program.
private theorem cr_call (B : Exp [.f64] (.tup [.u64, .u64])) (x : Binary64) (s n : BitVec 64)
    (h : B.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (s, (n, ()))) :
    (Exp.unpack (names := ["s", "n"])
        (.call (ps := [.f64]) (params := ["x"]) "tgamma_cell" .cold B (.tcons (v# 0) .tnil))
        (.let_ "s" (v# 1) tgCrFin)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ExecFloat.Binary.ofNatBits (tgRnW s n).toNat := by
  simp only [tgCrFin, tgRnW, Exp.evalP, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  exact ite_self _

/-- **The accurate path rounds `Γ x`.** -/
theorem tg_acc {x : Binary64} (fx : Fin64 x) (h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|)
    (hlo : -184 < val x) (hhi : val x < TMD.tgammaTop) (hni : ∀ j : ℤ, val x ≠ j) :
    RN64 (tgCrAccP x) (Real.Gamma (val x)) := by
  have v : tgCrAccP x =
      ExecFloat.Binary.ofNatBits (tgRnW (tgSgn x) (ow (tgAccN x))).toNat :=
    cr_call tgCellBody x _ _ (tg_acc_words fx h106 hlo hhi hni)
  obtain ⟨s, hs⟩ := tg_sign fx (x50 hlo hhi) hni
  rw [v, s]
  exact rn64_cell _ hs (acc_cellOK fx h106 hlo hhi hni)

/-! ## Words of `x` -/

private theorem a_toNat (x : Binary64) : (tgA x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  ax_toNatD x

private theorem b_toNat (x : Binary64) : (tgB x).toNat = ExecFloat.Binary.toNatBits x :=
  ux_toNatD x

private theorem a_fin {x : Binary64} (fx : Fin64 x) : (tgA x).toNat < 0x7ff0000000000000 := by
  rw [a_toNat]
  exact (sp64_fin_lt fx).trans_le (by norm_num)

private theorem a_ne {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0) : ¬ tgA x = 0#64 := by
  intro c
  have := congrArg BitVec.toNat c
  rw [a_toNat] at this
  exact h0 ((val_word_sign x fx).2.2.2 this)

/-- `yNotIntD` on the word of a nonzero finite `x`. -/
theorem tg_notInt {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0) :
    yNotIntD (tgA x) = true ↔ ∀ j : ℤ, val x ≠ j := by
  have h := isInt_valD_iff fx h0 _ (a_toNat x)
  rw [yNotIntD_eq]
  constructor
  · intro c j hj
    rw [h.2 ⟨j, hj⟩] at c
    exact Bool.false_ne_true c
  · intro c
    cases e : yIntD (tgA x)
    · rfl
    · obtain ⟨j, hj⟩ := h.1 e
      exact absurd hj (c j)

/-- `|x| < 2^-106` from the word. -/
theorem tg_small {x : Binary64} (fx : Fin64 x) :
    (tgA x).toNat < 0x3950000000000000 ↔ |val x| < 2 ^ (-106 : ℤ) := by
  have h : Fin64 (fw 0x3950000000000000) ∧
      val (fw 0x3950000000000000) = (1 / 2 ^ 106 : ℚ) := of_decodes (by decide +kernel)
  have v : val (fw 0x3950000000000000) = 2 ^ (-106 : ℤ) := by
    rw [h.2]; norm_num [zpow_neg]
  have b : ExecFloat.Binary.toNatBits (fw 0x3950000000000000) = 0x3950000000000000 :=
    bits_lt64 _ (by norm_num)
  have fa := abs_fin fx
  have ea : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := toNatBits_abs64 x
  rw [a_toNat, ← ea, ← val_abs fx, ← v,
    val_eq_wordVal fa (by rw [ea]; exact Nat.mod_lt _ (by norm_num)),
    val_eq_wordVal h.1 (by rw [b]; norm_num), b]
  constructor
  · exact wordVal_lt
  · intro c
    by_contra d
    exact absurd (wordVal_le (not_lt.1 d)) (not_le.2 c)

/-! ## The special cases -/

private theorem gamma_pos_cell {v : ℝ} (G0 : 0 < v) (h : v < 2 ^ 1024) {k : ℕ}
    (hk : k < 2047 * 2 ^ 53) (c : g54 k < v ∧ v < g54 (k + 1)) : CellOK64 |v| k := by
  rw [abs_of_pos G0]
  exact ⟨fun _ => c, fun d => absurd d (not_le.2 h), fun d => absurd d hk.ne⟩

/-- `x ≥ tgammaTop` overflows. -/
theorem tg_over {x : Binary64} (h : TMD.tgammaTop ≤ val x) :
    RN64 (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) (Real.Gamma (val x)) := by
  have G := gamma_overflow h
  have G0 : 0 < Real.Gamma (val x) := lt_of_lt_of_le (by positivity) G
  have o : ovf64 < 2 ^ 1024 := by
    rw [ovf64_def]
    have : (0 : ℝ) < 2 ^ 970 := by positivity
    linarith only [this]
  refine ⟨fun c => ?_, fun _ => ?_⟩
  · rw [abs_of_pos G0] at c
    exact absurd (c.trans o) (not_lt.2 G)
  · unfold infOf64
    rw [ite_eq_right (not_lt.2 G0.le)]

/-- A positive integer below `tgammaTop`: the table. -/
theorem tg_table {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (hhi : val x < TMD.tgammaTop)
    {j : ℤ} (hj : val x = j) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 171 ∧ val x = n ∧
      (tgTableIR (Γ := [.f64]) (v# 0)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil) = ow (tgInt.getD (n - 1) 0) := by
  have htop : TMD.tgammaTop < 172 := by unfold TMD.tgammaTop; norm_num
  have j0 : 0 < j := by exact_mod_cast (hj ▸ h0)
  have j1 : j < 172 := by
    have : (j : ℝ) < 172 := by rw [← hj]; exact hhi.trans htop
    exact_mod_cast this
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
  have hv : val x = n := by rw [hj]; norm_cast
  have n1 : 1 ≤ n := by omega
  have n2 : n ≤ 171 := by omega
  refine ⟨n, n1, n2, hv, ?_⟩
  have ex : (v# 0 : Exp [.f64] .f64).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = x := by rw [ev_var, get0]
  exact tgTableIR_eval (v# 0) _ (.cons x .nil) n1 n2 (by rw [ex]; exact fx) (by rw [ex]; exact hv)

/-- **The table's cell** of `(n - 1)!`. -/
theorem tg_int_cell {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 171) :
    let k := tgInt.getD (n - 1) 0
    k < 2047 * 2 ^ 53 ∧ 0 < Real.Gamma n ∧
      ((n ≤ 23 ∧ |Real.Gamma n| = g54 k ∧ k % 2 = 0) ∨
        (23 < n ∧ CellOK64 |Real.Gamma n| k)) := by
  intro k
  obtain ⟨hk, ex, ne⟩ := tgInt_spec h1 h2
  have G0 : 0 < Real.Gamma n := Real.Gamma_pos_of_pos (by exact_mod_cast h1)
  refine ⟨hk, G0, ?_⟩
  by_cases c : n ≤ 23
  · obtain ⟨a, b⟩ := ex c
    exact .inl ⟨c, by rw [abs_of_pos G0]; exact a.symm, b⟩
  · have d := ne (not_le.1 c)
    refine .inr ⟨not_le.1 c, gamma_pos_cell G0 ?_ hk d⟩
    refine d.2.trans_le ?_
    rw [← g54_top]
    exact g54_mono.monotone (by omega)

/-- `|x| < 2^-106`: the sign of `Γ x` is that of `x`. -/
theorem tg_tiny_sign {x : Binary64} (h0 : val x ≠ 0) (hx : |val x| < 2 ^ (-106 : ℤ)) :
    (Real.Gamma (val x) < 0 ↔ val x < 0) := by
  have q : |val x| ≤ 1 / 4 := hx.le.trans (by norm_num [zpow_neg])
  obtain ⟨l, u⟩ := abs_le.1 q
  rcases lt_or_gt_of_ne h0 with h | h
  · have g := (Mathri.Real.gamma_small_neg h (by linarith only [l])).2
    have p : 0 < 1 / -val x := one_div_pos.2 (neg_pos.2 h)
    exact ⟨fun _ => h, fun _ => by linarith only [g, p]⟩
  · have g := Real.Gamma_pos_of_pos h
    exact ⟨fun c => absurd c (not_lt.2 g.le), fun c => absurd c (not_lt.2 h.le)⟩

private theorem top_bit {n : ℕ} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 0x8000000000000000#64 =
      if n < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
  have q : n.testBit 63 = decide (¬n < 2 ^ 63) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    omega
  apply BitVec.eq_of_toNat_eq
  have m : (0x8000000000000000#64).toNat = 2 ^ 63 := BitVec.toNat_ofNat _ _
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, m, Nat.and_two_pow, q]
  by_cases h : n < 2 ^ 63
  · rw [ite_eq_left h, decide_eq_false (not_not_intro h), Bool.toNat_false, Nat.zero_mul,
      BitVec.toNat_ofNat, Nat.zero_mod]
  · rw [ite_eq_right h, decide_eq_true h, Bool.toNat_true, Nat.one_mul, m]

/-- The sign word of a finite `x`. -/
theorem tg_signbit {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0) :
    tgB x &&& 0x8000000000000000#64 = sgw (decide (val x < 0)) := by
  have hw := toNatBits_lt64 x
  have s := val_word_sign x fx
  have key : tgB x &&& 0x8000000000000000#64 =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else 0x8000000000000000#64 :=
    top_bit hw
  rw [key]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have : ¬ val x < 0 := not_lt.2 (s.1 h)
    rw [ite_eq_left h, decide_eq_false this]; rfl
  · have : val x < 0 := lt_of_le_of_ne (s.2.1 (not_lt.1 h)) h0
    rw [ite_eq_right h, decide_eq_true this]; rfl

/-- `x ≤ -184`: `|Γ x|` is below the least subnormal's half, in the cell `0`. -/
theorem tg_under_cell {x : Binary64} (fx : Fin64 x) (hlo : val x ≤ -184)
    (hni : ∀ j : ℤ, val x ≠ j) : CellOK64 |Real.Gamma (val x)| 0 := by
  have G := gamma_underflow (onGrid_val fx) hlo hni
  have G0 : Real.Gamma (val x) ≠ 0 :=
    Real.Gamma_ne_zero fun m h => hni (-(m : ℤ)) (by rw [h]; push_cast; ring)
  have g1 : g54 1 = 2 ^ (-1075 : ℤ) := by
    unfold g54
    rw [ite_eq_left (by norm_num), Nat.cast_one, one_mul]
  refine ⟨fun _ => ⟨by rw [g54_zero]; exact abs_pos.2 G0, by rw [g1]; exact G⟩,
    fun d => ?_, fun d => absurd d (by norm_num)⟩
  have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ 1024 := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  exact absurd (lt_of_le_of_lt d G) (not_lt.2 this)

/-! ## The specification -/

/-- **`RN(Γ x)`** on every finite `x` that is no pole. -/
theorem tgCr_round (nf : Bool) {x : Binary64} (fx : Fin64 x) (reg : Reg (val x)) :
    RN64 ((tgCrFn nf).run x) (Real.Gamma (val x)) := by
  rw [tgCrProg_eval]
  have h0 : val x ≠ 0 := by
    have := reg 0
    rwa [Nat.cast_zero, neg_zero] at this
  unfold tgCrW
  rw [ite_eq_left (a_fin fx), ite_eq_right (a_ne fx h0)]
  have dt := lt_dec fx top_spec.1
  rw [top_spec.2] at dt
  by_cases ht : decide (x < fw 0x406573fae561f648) = true
  swap
  · rw [ite_eq_right ht]
    exact tg_over (not_lt.1 (mt dt.2 ht))
  rw [ite_eq_left ht]
  have hhi := dt.1 ht
  by_cases hi : yNotIntD (tgA x) = true
  swap
  · rw [ite_eq_right hi]
    obtain ⟨j, hj⟩ : ∃ j : ℤ, val x = j := by
      have := mt (tg_notInt fx h0).2 hi
      push Not at this
      exact this
    have pos : 0 < val x := by
      rcases lt_or_gt_of_ne h0 with h | h
      · have j0 : j < 0 := by exact_mod_cast (hj ▸ h)
        refine absurd ?_ (reg (-j).toNat)
        have e : (((-j).toNat : ℕ) : ℤ) = -j := Int.toNat_of_nonneg (by omega)
        have e' : (((-j).toNat : ℕ) : ℝ) = -(j : ℝ) := by exact_mod_cast e
        rw [e', neg_neg, hj]
      · exact h
    have sb : (tgB x).toNat < 0x8000000000000000 := by
      rw [b_toNat]
      by_contra c
      exact absurd ((val_word_sign x fx).2.1 (not_lt.1 c)) (not_le.2 pos)
    rw [ite_eq_left sb]
    obtain ⟨n, n1, n2, hv, et⟩ := tg_table fx pos hhi hj
    obtain ⟨hk, G0, cases⟩ := tg_int_cell n1 n2
    have s : Real.Gamma n < 0 ↔ false = true :=
      ⟨fun c => absurd c (not_lt.2 G0.le), fun c => absurd c Bool.false_ne_true⟩
    rw [et, hv, show (0#64 : BitVec 64) = sgw false from rfl]
    rcases cases with ⟨-, g, ev⟩ | ⟨-, c⟩
    · exact rn64_exact false s hk ev g
    · exact rn64_cell false s c
  rw [ite_eq_left hi]
  have hni := (tg_notInt fx h0).1 hi
  by_cases hs : (tgA x).toNat < 0x3950000000000000
  · rw [ite_eq_left hs]
    have small := (tg_small fx).1 hs
    obtain ⟨n, en, c⟩ := tgTinyW_ok fx h0 small
    have s : Real.Gamma (val x) < 0 ↔ decide (val x < 0) = true := by
      rw [decide_eq_true_eq]; exact tg_tiny_sign h0 small
    rw [tg_signbit fx h0, en]
    exact rn64_cell _ s c
  rw [ite_eq_right hs]
  have h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x| := not_lt.1 (mt (tg_small fx).2 hs)
  have dl := lt_dec low_spec.1 fx
  rw [low_spec.2] at dl
  by_cases hl : decide (fw 0xc067000000000000 < x) = true
  · rw [ite_eq_left hl]
    have hlo := dl.1 hl
    exact tgCrM_spec nf fx h106 hlo hhi hni (tg_acc fx h106 hlo hhi hni)
  rw [ite_eq_right hl]
  have hlo : val x ≤ -184 := not_lt.1 (mt dl.2 hl)
  have s : Real.Gamma (val x) < 0 ↔ decide (Real.Gamma (val x) < 0) = true := by
    rw [decide_eq_true_eq]
  have c := tg_under_cell fx hlo hni
  have r := rn64_cell (decide (Real.Gamma (val x) < 0)) s c
  have e0 : ∀ s : BitVec 64, tgRnW s (ow 0) = s := fun s => by
    unfold tgRnW
    rw [show ow 0 = 0#64 from rfl, BitVec.zero_and, BitVec.add_zero, BitVec.zero_ushiftRight,
      BitVec.zero_add]
  have u : tgUnderW (tgA x) = sgw (decide (Real.Gamma (val x) < 0)) := by
    have : tgA x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      apply BitVec.eq_of_toNat_eq
      rw [a_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num))
        (by norm_num))]
    rw [this]
    exact tgUnder_sign fx hlo hni
  rwa [e0, ← u] at r

/-! ## The special values -/

private theorem add_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (x + x) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isNaN_add_of_isNaN (Or.inl hx) _

private theorem quiet_nan :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7ff8000000000000 : Binary64) =
      true := by
  decide +kernel

theorem tgCr_spec (nf : Bool) : TgammaSpec64CR (tgCrFn nf).run := by
  refine ⟨fun x fx reg => tgCr_round nf fx reg, fun x hx => ?_, ?_, ?_, ?_, ?_,
    fun x fx n hn hv => ?_⟩
  all_goals rw [tgCrProg_eval]
  · have hw := sp64_nan_word hx
    unfold tgCrW
    rw [ite_eq_right (by rw [a_toNat]; omega)]
    have hne : ¬ tgB x = 0xfff0000000000000#64 := fun h => by
      have e : (0xfff0000000000000#64 &&& 0x7fffffffffffffff#64).toNat = 0x7ff0000000000000 := by
        decide
      have c : tgA x = 0xfff0000000000000#64 &&& 0x7fffffffffffffff#64 := by
        unfold tgA; rw [h]
      rw [← c, a_toNat] at e
      omega
    rw [ite_eq_right hne]
    exact add_nan hx
  · unfold tgCrW
    rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    decide +kernel
  · unfold tgCrW
    rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    decide +kernel
  · unfold tgCrW
    rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
    decide +kernel
  · unfold tgCrW
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
    exact quiet_nan
  · have h1 : (1 : ℝ) ≤ |val x| := by
      rw [hv, abs_neg, Nat.abs_cast]; exact_mod_cast hn
    have h0 : val x ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith only [h1]
    have neg : val x < 0 := by
      rw [hv, neg_lt_zero]; exact_mod_cast hn
    have htop : (0 : ℝ) < TMD.tgammaTop := by unfold TMD.tgammaTop; norm_num
    have dt := lt_dec fx top_spec.1
    rw [top_spec.2] at dt
    have hi : ¬ yNotIntD (tgA x) = true := fun c =>
      (tg_notInt fx h0).1 c (-(n : ℤ)) (by rw [hv]; push_cast; ring)
    have sb : ¬ (tgB x).toNat < 0x8000000000000000 := fun c => by
      rw [b_toNat] at c
      exact absurd ((val_word_sign x fx).1 c) (not_le.2 neg)
    unfold tgCrW
    rw [ite_eq_left (a_fin fx), ite_eq_right (a_ne fx h0),
      ite_eq_left (dt.2 (neg.trans htop)), ite_eq_right hi, ite_eq_right sb]
    exact quiet_nan

end Mathri.Tgamma
