/-
The front of `mathri_logitf_cr` and of the round-to-nearest program of `mathri_logitf_in`:
`z = log(y/(1 - y))` with `y = (double)x`, by the fast path of the binary64 `log_p20` (`lnZ`, with
FMA or without), and a test on the word of `z`. Where `|z| ≥ 2^-11`, `z` is within `T·2^-53` of
`logit x`, relatively (`lz_rel`), so that it rounds as `logit x` where it is not within `T` of its
last places of a binary32 or a midpoint (`_cr`), and its ends are those of `logit x` where it is not
within `T` of a binary32 (`_in`). Every other input goes on to the program `old`, a C function of
its own. `T = 0x220000`: about one input in 60 (`_cr`) or 120 (`_in`) takes it. No axiom is needed here.
-/
module

public import Mathri.Special.Logistic.F32.Fn
public import Mathri.Log.F64.P20.Data
public import Mathri.Log.F64.NoFma.PnData
public import Mathri.Log.F64.PnKer
public import Mathri.Log.F64.NoFma.PnKer
public import Mathri.F32.TruncEnds
public import Mathri.Special.Logistic.Promise
import Mathri.Special.Logistic.F32.Shell
import Mathri.F32.CellReal
import Mathri.F32.CellNeg
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Dual
import Mathri.F64.Exact
import Mathri.F64.EndsZ
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.IR.Mode64
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (truncF truncIR)

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- The fast path of the binary64 `log_p20`, with FMA (`f`) or without. -/
def lnZ (f : Bool) (q : Binary64) : Binary64 :=
  if f then lnFast Mathri.Log.F64.P20.Data.P Mathri.Log.F64.P20.Data.Q q
  else Mathri.Log.lnFastN Mathri.Log.F64.NoFma.PnData.P Mathri.Log.F64.NoFma.PnTab.C
    Mathri.Log.F64.NoFma.PnData.Q20 q

/-- `log(y/(1 - y))`. -/
def lz (f : Bool) (y : Binary64) : Binary64 := lnZ f (y / (f64w wOne64 - y))

/-- `|z| < 2^-11`, on the word. -/
def lzSmall (z : Binary64) : Bool :=
  decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) <<< 1 < 0x7e80000000000000#64)

/-- The margin of the tests, in units of the last place. -/
def lzT : BitVec 32 := 0x220000#32

/-- `|z| ≥ 2^-11` and not within `lzT` of a binary32 or a midpoint. -/
def lzOK (z : Binary64) : Bool :=
  decide ((lzT + lzT - 1#32).toNat <
    (if lzSmall z then 0#32
     else ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)).setWidth 32 + lzT) &&&
       0x0fffffff#32).toNat)

/-- The word of `x` is that of a number in `(0, 1)`. -/
def ltDom (x : Binary32) : Bool :=
  decide ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x3f7fffff#32).toNat)

/-- `logit`, correctly rounded: `rnd z` where the test passes, else `old`. -/
def ltFrontCR (f : Bool) (old : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ltDom x then (if lzOK (lz f (extF x)) then F64.rndM .nearest (lz f (extF x)) else old x)
  else old x

/-- The ends of `logit`: those of `z` where the test passes, else `old`. -/
def ltFrontIn (f : Bool) (old : Binary32 → Binary32 × Binary32) (x : Binary32) :
    Binary32 × Binary32 :=
  if ltDom x then
    truncF lzT (if lzSmall (lz f (extF x)) then f64w 0 else lz f (extF x)) (old x)
  else old x

/-! ## The programs -/

/-- `lnZ`, in the context `[q, …]`. -/
def lnZIR (f : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  match f with
  | true => lnFastIR Mathri.Log.F64.P20.Data.P Mathri.Log.F64.P20.Data.Q
  | false => Mathri.Log.lnFastNIR Mathri.Log.F64.NoFma.PnData.P Mathri.Log.F64.NoFma.PnTab.C
      Mathri.Log.F64.NoFma.PnData.Q20

/-- The C function `name` of `old`. -/
def oldCall {t : Ty} (name : String) (old : Exp [.f32] t) {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ t :=
  .call (ps := [.f32]) (params := ["x"]) name .cold old (.tcons x .tnil)

/-- `ltFrontCR`, in the context `[x]`. -/
def ltFrontCRIR (ker : Exp [.f64, .f64, .u32, .f32] .f64) (name : String)
    (old : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x3f7fffff#32)) true)
    -- y: [y, ux, x]; q: [q, y, ux, x]
    (.let_ "y" (.ext (v# 1))
    (.note (.rem "z = log(y/(1 - y)), within 2^-32 of logit x, relatively, from |z| >= 2^-11 on.") <|
    .let_ "q" (.div64 (v# 0) (.sub64 (.f64 0x3ff0000000000000) (v# 0)))
    (.let_ "z" ker
    -- b: [b, z, q, y, ux, x]
    (.note (.rem "z rounds as logit x unless it is near a float or a midpoint, or |z| < 2^-11.") <|
    .let_ "b" (.bits64 (v# 0))
    (.ite (.expect (.ult (.word (lzT + lzT - 1#32))
        (.ite (.ult (.shl (v# 0) 1) (.word 0x7e80000000000000#64)) (.word 0#32)
          (.and (.iadd (.trunc (v# 0)) (.word lzT)) (.word 0x0fffffff#32)))) true)
      (.rnd (v# 1))
      (oldCall name old (v# 5)))))))
    (oldCall name old (v# 1)))

/-- `ltFrontIn`, in the context `[x]`. -/
def ltFrontInIR (ker : Exp [.f64, .f64, .u32, .f32] .f64) (name : String)
    (old : Exp [.f32] (.tup [.f32, .f32])) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x3f7fffff#32)) true)
    -- y: [y, ux, x]; q: [q, y, ux, x]; z: [z, q, y, ux, x]
    (.let_ "y" (.ext (v# 1))
    (.note (.rem "z = log(y/(1 - y)), within 2^-32 of logit x, relatively, from |z| >= 2^-11 on.") <|
    .let_ "q" (.div64 (v# 0) (.sub64 (.f64 0x3ff0000000000000) (v# 0)))
    (.let_ "z" ker
      (truncIR lzT
        (.ite (.ult (.shl (.bits64 (v# 0)) 1) (.word 0x7e80000000000000#64)) (.f64 0) (v# 0))
        (oldCall name old (v# 5))))))
    (oldCall name old (v# 1)))

private theorem lnFastNIR_evalP (P : LR64Words) (C : List (BitVec 64)) (Q : LRQ)
    (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (Mathri.Log.lnFastNIR P C Q).evalP pool (.cons x ρ) = Mathri.Log.lnFastN P C Q x := by
  unfold Mathri.Log.lnFastNIR
  have hc : ∀ {Γ' : List Ty} (c : Prop) [Decidable c] (a b : Exp Γ' .f64) (ρ' : Env Γ'),
      (if c then a else b).evalP pool ρ' = if c then a.evalP pool ρ' else b.evalP pool ρ' := by
    intro Γ' c _ a b ρ'; split_ifs <;> rfl
  simp only [Exp.evalP, Mathri.Log2.l64TabIR, hc, Env.get, Q.eval]
  rfl

private theorem oldCall_evalM {t : Ty} (name : String) (old : Exp [.f32] t) {Γ : List Ty}
    (x : Exp Γ .f32) (pool : Nat → Binary32) (ρ : Env Γ) :
    (oldCall name old x).evalM .nearest pool ρ =
      old.evalM .nearest pool (.cons (x.evalM .nearest pool ρ) .nil) := rfl

theorem ltFrontCRIR_evalM (f : Bool) {ker : Exp [.f64, .f64, .u32, .f32] .f64}
    {K : Binary64 → Binary64}
    (hK : ∀ q ρ, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ) = K q)
    (hf : lnZ f = K) (name : String) (old : Exp [.f32] .f32) (x : Binary32) :
    (ltFrontCRIR ker name old).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil) =
      ltFrontCR f (fun x => old.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil)) x := by
  simp only [ltFrontCRIR, Exp.evalM, oldCall_evalM, hK, Env.get, decide_eq_true_eq]
  unfold ltFrontCR ltDom lzOK lzSmall lz
  rw [hf]
  simp only [decide_eq_true_eq]
  rfl

set_option maxRecDepth 8000 in
theorem ltFrontInIR_evalM (f : Bool) {ker : Exp [.f64, .f64, .u32, .f32] .f64}
    {K : Binary64 → Binary64}
    (hK : ∀ q ρ, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ) = K q)
    (hf : lnZ f = K) (name : String) (old : Exp [.f32] (.tup [.f32, .f32]))
    (oldF : Binary32 → Binary32 × Binary32)
    (hold : ∀ x, old.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((oldF x).1, (oldF x).2, ())) (x : Binary32) :
    (ltFrontInIR ker name old).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil) = ((ltFrontIn f oldF x).1, (ltFrontIn f oldF x).2, ()) := by
  unfold ltFrontInIR ltFrontIn ltDom lz
  rw [hf]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  have e : ∀ {y : Exp [.f64, .f64, .f64, .u32, .f32] .f64}
      {slow : Exp [.u64, .f64, .f64, .f64, .u32, .f32] (.tup [.f32, .f32])}
      {ρ : Env [.f64, .f64, .f64, .u32, .f32]} {v : Binary64}
      (_ : y.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = v)
      (_ : ∀ b, slow.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons b ρ) =
        ((oldF x).1, (oldF x).2, ())),
      (truncIR lzT y slow).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ((truncF lzT v (oldF x)).1, (truncF lzT v (oldF x)).2, ()) :=
    fun hy hz => Mathri.F32.truncIR_evalM .nearest _ lzT hy hz
  generalize hv : (if lzSmall (K (extF x / (f64w wOne64 - extF x))) = true then f64w 0
    else K (extF x / (f64w wOne64 - extF x))) = v
  split_ifs with h
  · refine e (v := v) ?_ (fun _ => hold x)
    rw [← hv]
    simp only [Exp.evalM, Env.get, hK, lzSmall, decide_eq_true_eq]
    rfl
  · exact hold x

theorem lnZIR_evalM (f : Bool) (pool : Nat → Binary32) {Γ : List Ty} (q : Binary64)
    (ρ : Env Γ) : (lnZIR f).evalM .nearest pool (.cons q ρ) = lnZ f q := by
  rw [Exp.evalM_nearest]
  cases f
  · simp only [lnZIR, lnZ, lnFastNIR_evalP, Bool.false_eq_true, ite_false]
  · simp only [lnZIR, lnZ, lnFastIR_eval, ite_true]

/-! ## The functions -/

/-- `mathri_logitf_cr` with FMA (`f`) or without: the front, then `old` as the function `slow`. -/
def logitFrontCRFn (f : Bool) (slow : String) (old : Fn1) : Fn1 :=
  ⟨"mathri_logitf_cr", ltFrontCRIR (lnZIR f) slow old.body⟩

/-- The same for `mathri_logitf_in`. -/
def logitFrontInFn (f : Bool) (slow : String) (old : Fn1I) : Fn1I :=
  ⟨"mathri_logitf_in", ltFrontInIR (lnZIR f) slow old.body⟩

theorem logitFrontCRFn_run (f : Bool) (slow : String) (old : Fn1) :
    (logitFrontCRFn f slow old).run = ltFrontCR f old.run := by
  have h := ltFrontCRIR_evalM f (ker := lnZIR f) (K := lnZ f)
    (fun q ρ => lnZIR_evalM f _ q ρ) rfl slow old.body
  have e : old.run = fun x => old.body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) := (funext (Fn1.runM_nearest old)).symm
  rw [e]
  exact (funext (Fn1.runM_nearest (logitFrontCRFn f slow old))).symm.trans (funext h)

theorem logitFrontInFn_run (f : Bool) (slow : String) (old : Fn1I) :
    (logitFrontInFn f slow old).run = ltFrontIn f old.run := by
  have hold : ∀ x, old.body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = ((old.run x).1, (old.run x).2, ()) := fun x => by
    rw [← old.runM_nearest]; rfl
  have h := ltFrontInIR_evalM f (ker := lnZIR f) (K := lnZ f)
    (fun q ρ => lnZIR_evalM f _ q ρ) rfl slow old.body old.run hold
  rw [← (logitFrontInFn f slow old).runM_nearest]
  funext x
  unfold Fn1I.runM logitFrontInFn
  simp only [h x]

/-! ## The error of `z` -/

private theorem lnZ_spec (f : Bool) {q : Binary64} (hq : Fin64 q)
    (hn : 2 ^ (-1022 : ℤ) ≤ val q) :
    Fin64 (lnZ f q) ∧
      |val (lnZ f q) - Real.log (val q)| ≤ 2 ^ 20 * ulp (Real.log (val q)) := by
  cases f
  · have h := Mathri.Log.lnFastN_spec Mathri.Log.F64.NoFma.PnData.inst20 Mathri.Log.F64.NoFma.PnData.one20
      hq hn
    rw [div_one] at h
    exact h
  · have h := lnFast_spec Mathri.Log.F64.P20.Data.inst Mathri.Log.F64.P20.Data.one hq hn
    rw [div_one] at h
    exact h

private theorem ulp_le_abs (v : ℝ) : ulp v ≤ |v| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h4 := halfUlp_le v
  have h5 : Model.halfUlpAt F64.fmt v = ulp v / 2 := by unfold Model.halfUlpAt ulp; ring
  have e : u * |v| = |v| / 2 ^ 52 / 2 := by rw [show u = 1 / 2 ^ 53 by norm_num [u]]; ring
  have t : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  rw [h5, e] at h4
  linarith only [h4, t]

/-- A rounding within `2^-52` relatively, from `2^-150` on. -/
private theorem rn_rel {z : ℝ} (h : 1 / 2 ^ 150 ≤ z) :
    |Model.roundAt F64.fmt z - z| ≤ z / 2 ^ 52 := by
  have z0 : 0 ≤ z := le_trans (by positivity) h
  have e := round_rel (z := z) (by
    rw [abs_of_nonneg z0]
    refine le_trans ?_ h
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [abs_of_nonneg z0] at e
  exact e.trans ((mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 2 ^ 52)
    z0).trans (le_of_eq (by ring)))

/-- The quotient `y/(1 - y)`: its logarithm is within `2^-49` of `logit t`. -/
private theorem quot {y : Binary64} {t : ℝ} (fy : Fin64 y) (vy : val y = t)
    (t0 : 1 / 2 ^ 149 ≤ t) (t1 : t ≤ 1 - 1 / 2 ^ 24) :
    Fin64 (y / (f64w wOne64 - y)) ∧ 1 / 2 ^ 151 ≤ val (y / (f64w wOne64 - y)) ∧
      |Real.log (val (y / (f64w wOne64 - y))) - logit t| ≤ 1 / 2 ^ 49 := by
  obtain ⟨o1, o2⟩ := Mathri.F64.of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  have o1' : Fin64 (f64w wOne64) := o1
  have o2' : val (f64w wOne64) = 1 := by
    change val (d64 wOne64) = _
    rw [o2]; norm_num
  have tpos : 0 < t := lt_of_lt_of_le (by positivity) t0
  have s0 : 1 / 2 ^ 24 ≤ 1 - t := by linarith only [t1]
  have s1 : 1 - t ≤ 1 := by linarith only [tpos]
  have spos : 0 < 1 - t := lt_of_lt_of_le (by positivity) s0
  have big : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) := by
    rw [two_1023]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have fd : Fin64 (f64w wOne64 - y) := sub_fin o1' fy (by
    rw [o2', vy, abs_of_pos spos]
    exact s1.trans ((one_le_pow₀ (by norm_num)).trans big))
  have vd := sub_val fd
  rw [o2', vy] at vd
  set d := f64w wOne64 - y
  have ed := rn_rel (z := 1 - t) (le_trans (by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)) s0)
  rw [← vd] at ed
  obtain ⟨d1, d2⟩ := abs_le.1 ed
  have dl : (1 - t) * (1 - 1 / 2 ^ 52) ≤ val d := by linarith only [d1]
  have du : val d ≤ (1 - t) * (1 + 1 / 2 ^ 52) := by linarith only [d2]
  have dpos : 0 < val d := lt_of_lt_of_le (mul_pos spos (by norm_num)) dl
  have d2u : val d ≤ 2 := du.trans ((mul_le_mul s1
    (show (1 : ℝ) + 1 / 2 ^ 52 ≤ 2 by norm_num) (by positivity) zero_le_one).trans (by norm_num))
  have dlow : 1 / 2 ^ 25 ≤ val d := by
    refine le_trans ?_ dl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right s0 (by norm_num))
    norm_num
  set r := t / val d with hr
  have rl : 1 / 2 ^ 150 ≤ r := by
    rw [hr, le_div_iff₀ dpos]
    refine le_trans (mul_le_mul_of_nonneg_left d2u (by positivity)) (le_trans (le_of_eq ?_) t0)
    rw [show (2 : ℝ) ^ 150 = 2 ^ 149 * 2 by rw [← pow_succ]]
    ring
  have ru : r ≤ 2 ^ 25 := by
    rw [hr, div_le_iff₀ dpos]
    have k := mul_le_mul_of_nonneg_left dlow (show (0 : ℝ) ≤ 2 ^ 25 by positivity)
    have e : (2 : ℝ) ^ 25 * (1 / 2 ^ 25) = 1 := by norm_num
    have t2 : (0 : ℝ) ≤ 1 / 2 ^ 24 := by positivity
    linarith only [k, e, t1, t2]
  have rpos : 0 < r := lt_of_lt_of_le (by positivity) rl
  have fq : Fin64 (y / d) := div_fin fy fd dpos.ne' (by
    rw [vy, ← hr, abs_of_pos rpos]
    exact ru.trans ((pow_le_pow_right₀ (by norm_num) (by norm_num)).trans big))
  have vq := div_val fd fq
  rw [vy, ← hr] at vq
  have eq := rn_rel rl
  rw [← vq] at eq
  obtain ⟨q1, q2⟩ := abs_le.1 eq
  set q := y / d
  have ql : r * (1 - 1 / 2 ^ 52) ≤ val q := by linarith only [q1]
  have qu : val q ≤ r * (1 + 1 / 2 ^ 52) := by linarith only [q2]
  have qpos : 0 < val q := lt_of_lt_of_le (mul_pos rpos (by norm_num)) ql
  refine ⟨fq, le_trans ?_ ql, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right rl (by norm_num))
    norm_num
  · set G := t / (1 - t) with hG
    have Gpos : 0 < G := div_pos tpos spos
    have rd : r * val d = t := div_mul_cancel₀ t dpos.ne'
    have Gs : G * (1 - t) = t := div_mul_cancel₀ t spos.ne'
    have Gl : G * (1 - 1 / 2 ^ 50) ≤ val q := by
      refine le_trans ?_ ql
      refine le_of_mul_le_mul_right ?_ dpos
      have e : r * (1 - 1 / 2 ^ 52) * val d = t * (1 - 1 / 2 ^ 52) := by rw [← rd]; ring
      rw [e]
      refine le_trans (mul_le_mul_of_nonneg_left du (mul_nonneg Gpos.le (by norm_num))) ?_
      have e2 : G * (1 - 1 / 2 ^ 50) * ((1 - t) * (1 + 1 / 2 ^ 52)) =
          t * ((1 - 1 / 2 ^ 50) * (1 + 1 / 2 ^ 52)) := by
        linear_combination (1 - 1 / 2 ^ 50) * (1 + 1 / 2 ^ 52) * Gs
      rw [e2]
      exact mul_le_mul_of_nonneg_left (by norm_num) tpos.le
    have Gu : val q ≤ G * (1 + 1 / 2 ^ 50) := by
      refine le_trans qu ?_
      refine le_of_mul_le_mul_right ?_ dpos
      have e : r * (1 + 1 / 2 ^ 52) * val d = t * (1 + 1 / 2 ^ 52) := by rw [← rd]; ring
      rw [e]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left dl (mul_nonneg Gpos.le (by norm_num)))
      have e2 : G * (1 + 1 / 2 ^ 50) * ((1 - t) * (1 - 1 / 2 ^ 52)) =
          t * ((1 + 1 / 2 ^ 50) * (1 - 1 / 2 ^ 52)) := by
        linear_combination (1 + 1 / 2 ^ 50) * (1 - 1 / 2 ^ 52) * Gs
      rw [e2]
      exact mul_le_mul_of_nonneg_left (by norm_num) tpos.le
    have hF : logit t = Real.log G := rfl
    rw [hF, abs_le]
    have a := Real.log_le_log qpos Gu
    have b := Real.log_le_log (mul_pos Gpos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 50)) Gl
    rw [Real.log_mul Gpos.ne' (by norm_num)] at a b
    have a' := Real.log_le_sub_one_of_pos (x := 1 + 1 / 2 ^ 50) (by norm_num)
    have b' := Real.one_sub_inv_le_log_of_pos (x := 1 - 1 / 2 ^ 50) (by norm_num)
    have n1 : (1 : ℝ) + 1 / 2 ^ 50 - 1 ≤ 1 / 2 ^ 49 := by norm_num
    have n2 : -(1 / 2 ^ 49 : ℝ) ≤ 1 - (1 - 1 / 2 ^ 50)⁻¹ := by norm_num
    constructor <;> linarith only [a, b, a', b', n1, n2]

/-- **`z` is within `lzT·2^-53` of `logit x`**, relatively, where `|z| ≥ 2^-11`. -/
theorem lz_rel (f : Bool) {y : Binary64} {t : ℝ} (fy : Fin64 y) (vy : val y = t)
    (t0 : 1 / 2 ^ 149 ≤ t) (t1 : t ≤ 1 - 1 / 2 ^ 24) (hz : 1 / 2 ^ 11 ≤ |val (lz f y)|) :
    Fin64 (lz f y) ∧ |val (lz f y) - logit t| ≤ 2228224 / 2 ^ 53 * |val (lz f y)| ∧
      |val (lz f y)| ≤ 250 := by
  obtain ⟨fq, ql, hq⟩ := quot fy vy t0 t1
  obtain ⟨fz, ez⟩ := lnZ_spec f fq (le_trans (by
    have e : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by rw [zpow_neg, one_div]; norm_cast
    rw [e]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    ql)
  change Fin64 (lz f y) at fz
  change |val (lz f y) - _| ≤ _ at ez
  -- `|logit t|` is at most `210`
  have tpos : 0 < t := lt_of_lt_of_le (by positivity) t0
  have spos : 0 < 1 - t := lt_of_lt_of_le (by positivity) (show 1 / 2 ^ 24 ≤ 1 - t by
    linarith only [t1])
  have hF : |logit t| ≤ 210 := by
    have hl : ∀ a : ℝ, a ∈ Set.Icc (1 / 2 ^ 149 : ℝ) 1 → |Real.log a| ≤ 104 := by
      intro a ⟨a0, a1⟩
      have apos : 0 < a := lt_of_lt_of_le (by positivity) a0
      rw [abs_of_nonpos (Real.log_nonpos apos.le a1)]
      have h := Real.log_le_log (by positivity) a0
      rw [one_div, Real.log_inv, Real.log_pow] at h
      have hl2 := Real.log_two_lt_d9
      push_cast at h
      linarith only [h, hl2]
    have h1 := hl t ⟨t0, le_trans t1 (by
      have : (0 : ℝ) ≤ 1 / 2 ^ 24 := by positivity
      linarith only [this])⟩
    have h2 := hl (1 - t) ⟨le_trans (by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by norm_num))
      (show 1 / 2 ^ 24 ≤ 1 - t by linarith only [t1]), by linarith only [tpos]⟩
    unfold logit
    rw [Real.log_div tpos.ne' spos.ne']
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  set Y := Real.log (val (y / (f64w wOne64 - y))) with hY
  set z := val (lz f y)
  have eu := ulp_le_abs Y
  have e1 : |z - Y| ≤ |Y| / 2 ^ 32 + 1 / 2 ^ 980 := by
    refine ez.trans ((mul_le_mul_of_nonneg_left eu (by positivity)).trans (le_of_eq ?_))
    rw [mul_add, show (2 : ℝ) ^ 980 = 2 ^ 1000 / 2 ^ 20 by norm_num,
      show (2 : ℝ) ^ 52 = 2 ^ 20 * 2 ^ 32 by rw [← pow_add]]
    field_simp
  have tiny : (1 : ℝ) / 2 ^ 980 ≤ 1 / 2 ^ 60 := by
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hYF := abs_sub_abs_le_abs_sub Y (logit t)
  have Yb : |Y| ≤ 211 := by
    have : (1 : ℝ) / 2 ^ 49 ≤ 1 := by norm_num
    linarith only [hYF, hq, hF, this]
  have hzY := abs_sub_abs_le_abs_sub z Y
  have zb : |z| ≤ 250 := by
    have k : |Y| / 2 ^ 32 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact Yb.trans (by norm_num)
    have k2 : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    linarith only [hzY, e1, tiny, Yb, k, k2]
  have hYz := abs_sub_abs_le_abs_sub Y z
  rw [abs_sub_comm] at hYz
  have Yz : |Y| ≤ |z| * (1 + 1 / 2 ^ 30) := by
    have k : (1 : ℝ) / 2 ^ 60 ≤ |z| * (1 / 2 ^ 40) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (by positivity))
      norm_num
    have k2 : |Y| * (1 - 1 / 2 ^ 32) ≤ |z| * (1 + 1 / 2 ^ 40) := by
      linarith only [hYz, e1, tiny, k]
    have k3 : |z| * (1 + 1 / 2 ^ 40) ≤ |z| * (1 + 1 / 2 ^ 30) * (1 - 1 / 2 ^ 32) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
    exact le_of_mul_le_mul_right (k2.trans k3) (by norm_num)
  refine ⟨fz, ?_, zb⟩
  have k1 : |Y| / 2 ^ 32 ≤ |z| * ((1 + 1 / 2 ^ 30) / 2 ^ 32) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right Yz (by positivity)
  have k2 : (1 : ℝ) / 2 ^ 49 + 1 / 2 ^ 60 ≤ |z| * (1 / 2 ^ 37) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (by positivity))
    norm_num
  have k3 : |z| * ((1 + 1 / 2 ^ 30) / 2 ^ 32 + 1 / 2 ^ 37) ≤ |z| * (2228224 / 2 ^ 53) :=
    mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  have := abs_sub_le z Y (logit t)
  linarith only [this, e1, tiny, hq, k1, k2, k3]

/-! ## The tests -/

/-- `|z| ≥ 2^-11` where the word says so. -/
private theorem big_of {z : Binary64} (fz : Fin64 z) (h : lzSmall z = false) :
    1 / 2 ^ 11 ≤ |val z| := by
  unfold lzSmall at h
  have h := of_decide_eq_false h
  have b64 := toNatBits_lt64 z
  rw [BitVec.lt_def, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b64,
    show (0x7e80000000000000#64).toNat = 0x7e80000000000000 from rfl, Nat.shiftLeft_eq] at h
  rw [abs_val_word fz]
  set n := ExecFloat.Binary.toNatBits z % 2 ^ 63 with hn
  have n0 : 1012 * 2 ^ 52 ≤ n := by omega
  have n1 : ¬ n < 2 ^ 52 := by omega
  unfold F64.wordVal
  rw [ite_eq_right n1]
  refine le_trans ?_ (wordAbs_bounds n).1
  have e : (1 : ℝ) / 2 ^ 11 = 2 ^ (-11 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
  rw [e]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The grid of binary32 values and midpoints around a `z` that is not near it. -/
private theorem cell_of {z : Binary64} (fz : Fin64 z) {F ε : ℝ} (z0 : 1 / 2 ^ 11 ≤ |val z|)
    (ε0 : 0 ≤ ε) (hε : ε * 2 ^ 53 ≤ lzT.toNat)
    (hF : |val z - F| ≤ ε * |val z|)
    (hr : lzT.toNat ≤ ExecFloat.Binary.toNatBits z % 2 ^ 28 ∧
      ExecFloat.Binary.toNatBits z % 2 ^ 28 + lzT.toNat ≤ 2 ^ 28) :
    ∃ n : ℕ, F32.g25 n < |val z| ∧ |val z| < F32.g25 (n + 1) ∧ F32.g25 n < |F| ∧
      |F| < F32.g25 (n + 1) := by
  have T : lzT.toNat = 2228224 := rfl
  rw [T] at hε hr
  have vb := abs_val_word fz
  set b := ExecFloat.Binary.toNatBits z % 2 ^ 63 with hb
  have br : ExecFloat.Binary.toNatBits z % 2 ^ 28 = b % 2 ^ 28 := by omega
  rw [br] at hr
  have e11 : (1 : ℝ) / 2 ^ 11 = 2 ^ (-11 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
  have n52 : ¬ b < 2 ^ 52 := by
    intro h
    rw [vb] at z0
    unfold F64.wordVal at z0
    rw [ite_eq_left h] at z0
    have k : (b : ℝ) * 2 ^ (-1074 : ℤ) ≤ 2 ^ (52 : ℤ) * 2 ^ (-1074 : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) (zpow_nonneg (by norm_num) _)
    rw [← zpow_add₀ (by norm_num)] at k
    have := (e11 ▸ z0).trans k
    rw [zpow_le_zpow_iff_right₀ (by norm_num)] at this
    omega
  have vw : |val z| = wordAbs b := by rw [vb]; unfold F64.wordVal; rw [ite_eq_right n52]
  obtain ⟨w1, w2⟩ := wordAbs_bounds b
  have lo : -11 ≤ (((b / 2 ^ 52 : ℕ) : ℤ) - 1023) := by
    have := (e11 ▸ vw ▸ z0).trans_lt w2
    rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at this
    omega
  set E : ℤ := ((b / 2 ^ 52 : ℕ) : ℤ) - 1075 with hE
  set M := 2 ^ 52 + b % 2 ^ 52 with hM
  set N := M / 2 ^ 28 with hN
  have hMr : M % 2 ^ 28 = b % 2 ^ 28 := by omega
  have hN1 : 2 ^ 24 ≤ N := by omega
  have hN2 : N < 2 ^ 25 := by omega
  have hK : -150 ≤ E + 28 := by omega
  obtain ⟨g1, g2⟩ := F32.g25_cellIdx hK hN2 (Or.inr hN1)
  have vM : |val z| = (M : ℝ) * 2 ^ E := by rw [vw]; rfl
  have eK : (2 : ℝ) ^ (E + 28) = 2 ^ E * 2 ^ 28 := by
    rw [zpow_add₀ (by norm_num)]; norm_num
  have dec : (M : ℝ) = (N : ℝ) * 2 ^ 28 + (M % 2 ^ 28 : ℕ) := by
    have : M = N * 2 ^ 28 + M % 2 ^ 28 := by omega
    exact_mod_cast this
  have Mu : (M : ℝ) < 2 ^ 53 := by
    have : M < 2 ^ 53 := by omega
    exact_mod_cast this
  have r1 : (2228224 : ℝ) ≤ (M % 2 ^ 28 : ℕ) := by exact_mod_cast hMr ▸ hr.1
  have r2 : ((M % 2 ^ 28 : ℕ) : ℝ) + 2228224 ≤ 2 ^ 28 := by exact_mod_cast hMr ▸ hr.2
  have u0 : (0 : ℝ) < 2 ^ E := zpow_pos (by norm_num) _
  have M0 : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  have eM : ε * (M : ℝ) < 2228224 := by
    rcases ε0.eq_or_lt with e | e
    · rw [← e, zero_mul]; norm_num
    · exact (mul_lt_mul_of_pos_left Mu e).trans_le (by exact_mod_cast hε)
  have d : |val z - F| < 2228224 * 2 ^ E := by
    refine hF.trans_lt ?_
    rw [vM, ← mul_assoc]
    exact mul_lt_mul_of_pos_right eM u0
  have dF : |(|val z| - |F|)| < 2228224 * 2 ^ E := (abs_abs_sub_abs_le_abs_sub _ _).trans_lt d
  obtain ⟨d1, d2⟩ := abs_lt.1 dF
  have k1 := mul_le_mul_of_nonneg_right r1 u0.le
  have k2 := mul_le_mul_of_nonneg_right r2 u0.le
  have k3 : |val z| = (N : ℝ) * (2 ^ E * 2 ^ 28) + (M % 2 ^ 28 : ℕ) * 2 ^ E := by
    rw [vM, dec]; ring
  refine ⟨F32.cellIdx (E + 28) N, ?_, ?_, ?_, ?_⟩
  · rw [g1, eK]
    have := mul_pos (show (0 : ℝ) < 2228224 by norm_num) u0
    linarith only [k1, k3, this]
  · rw [g2, eK, add_mul, one_mul]
    have := mul_pos (show (0 : ℝ) < 2228224 by norm_num) u0
    linarith only [k2, k3, this]
  · rw [g1, eK]; linarith only [k1, k3, d2]
  · rw [g2, eK, add_mul, one_mul]; linarith only [k2, k3, d1]

private theorem lzOK_iff {z : Binary64} (h : lzOK z = true) : lzSmall z = false ∧
    lzT.toNat ≤ ExecFloat.Binary.toNatBits z % 2 ^ 28 ∧
      ExecFloat.Binary.toNatBits z % 2 ^ 28 + lzT.toNat ≤ 2 ^ 28 := by
  have h := of_decide_eq_true h
  cases hs : lzSmall z
  · rw [hs] at h
    simp only [Bool.false_eq_true, ite_false] at h
    have b64 := toNatBits_lt64 z
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show (0x0fffffff#32).toNat = 2 ^ 28 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (lzT + lzT - 1#32).toNat = 4456447 from rfl, show lzT.toNat = 2228224 from rfl,
      Nat.mod_eq_of_lt b64] at h
    rw [show lzT.toNat = 2228224 from rfl]
    exact ⟨rfl, by omega⟩
  · rw [hs] at h
    simp only [ite_true] at h
    exact absurd h (by simp)

/-- The facts of a binary32 `x` in `(0, 1)`. -/
private theorem unit_facts {x : Binary32} (h : ltDom x = true) :
    F32.Fin32 x ∧ (1 / 2 ^ 149 ≤ F32.val x ∧ F32.val x ≤ 1 - 1 / 2 ^ 24) ∧ Fin64 (extF x) ∧
      val (extF x) = F32.val x := by
  obtain ⟨hx, h0, h1⟩ := unit_word.1 (of_decide_eq_true h)
  obtain ⟨fy, vy⟩ := Mathri.F64.ext_spec hx
  have hb := F32.bits32_lt x
  have hw : 0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3f800000 := by
    have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat =
        (ExecFloat.Binary.toNatBits x + (2 ^ 32 - 1)) % 2 ^ 32 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have d := of_decide_eq_true h
    rw [e, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl] at d
    omega
  have lo : 1 / 2 ^ 149 ≤ F32.val x := by
    obtain ⟨m, e, hm, -, he⟩ := F32.onGrid_val hx
    have pe : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
    have m0 : (0 : ℝ) < m := by
      rcases lt_or_ge (0 : ℝ) m with h | h
      · exact h
      · have := mul_nonpos_of_nonpos_of_nonneg h pe.le
        linarith only [this, hm, h0]
    have m1 : (1 : ℝ) ≤ m := by
      have : 0 < m := by exact_mod_cast m0
      exact_mod_cast this
    have e1 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
    rw [hm, e1]
    have := mul_le_mul_of_nonneg_right m1 pe.le
    rw [one_mul] at this
    exact (zpow_le_zpow_right₀ (by norm_num) he).trans this
  have hi : F32.val x ≤ 1 - 1 / 2 ^ 24 := by
    have c := F32.word_cmp32 hx (c := 0x3f7fffff) (by norm_num)
    have w1 : F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold F32.wordAbs32; norm_num
    rw [w1, abs_of_pos h0] at c
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f7fffff with h | h | h
    · exact (c.1 h).le
    · exact (c.2.1 h).le
    · omega
  exact ⟨hx, ⟨lo, hi⟩, fy, vy⟩

/-! ## The promises -/

/-- **`_cr`**: `old`, behind the front, stays correctly rounded. -/
theorem front_cr (f : Bool) {old : Binary32 → Binary32}
    (h : Spec32CR DomUnit logit LogitEnds32 old) :
    Spec32CR DomUnit logit LogitEnds32 (ltFrontCR f old) := by
  have key : ∀ x, ltDom x = true → lzOK (lz f (extF x)) = true →
      F32.Fin32 (F64.rndM .nearest (lz f (extF x))) ∧
        F32.val (F64.rndM .nearest (lz f (extF x))) =
          Model.roundAt F32.fmt (logit (F32.val x)) ∧ F32.val x ≠ 1 / 2 := by
    intro x hd hok
    obtain ⟨hx, ⟨lo, hi⟩, fy, vy⟩ := unit_facts hd
    obtain ⟨hs, hr⟩ := lzOK_iff hok
    have fz0 : Fin64 (lz f (extF x)) := by
      obtain ⟨fq, ql, -⟩ := quot fy vy lo hi
      refine (lnZ_spec f fq (le_trans ?_ ql)).1
      have e : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by rw [zpow_neg, one_div]; norm_cast
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    obtain ⟨fz, e, zb⟩ := lz_rel f fy vy lo hi (big_of fz0 hs)
    have z0 := big_of fz0 hs
    set z := lz f (extF x)
    set F := logit (F32.val x)
    have zpos : 0 < |val z| := lt_of_lt_of_le (by positivity) z0
    have small : 2228224 / 2 ^ 53 * |val z| ≤ 1 / 2 * |val z| :=
      mul_le_mul_of_nonneg_right (by norm_num) zpos.le
    have e' := e.trans small
    obtain ⟨e1, e2⟩ := abs_le.1 e'
    have sgn : val z < 0 ↔ F < 0 := by
      rcases lt_or_gt_of_ne (abs_pos.1 zpos) with hn | hp
      · have : |val z| = -val z := abs_of_neg hn
        exact ⟨fun _ => by linarith only [e1, e2, this, hn], fun _ => hn⟩
      · have : |val z| = val z := abs_of_pos hp
        exact ⟨fun h => absurd h (not_lt.2 hp.le), fun h => by
          linarith only [h, e1, e2, this, hp]⟩
    have Fb : |F| ≤ 2 ^ 126 := by
      have := abs_sub_abs_le_abs_sub F (val z)
      rw [abs_sub_comm] at this
      exact le_trans (b := 500) (by linarith only [this, e', zb]) (by norm_num)
    obtain ⟨n, a1, a2, v1, v2⟩ := cell_of fz z0 (ε := 2228224 / 2 ^ 53) (by positivity)
      (by rw [show lzT.toNat = 2228224 from rfl]; norm_num) e hr
    have vmax : |val z| ≤ F32.maxR := by
      refine zb.trans ?_
      rw [F32.maxR, F32.posMax_eq]; norm_num
    have r := rn_of_isRound (F32.isRound_of_cell_signed .nearest n fz (abs_pos.1 zpos) sgn vmax
      a1 a2 v1 v2) Fb
    refine ⟨r.1, r.2, fun hh => ?_⟩
    have F0 : F = 0 := by change logit (F32.val x) = 0; rw [hh, logit_half]
    rw [F0, sub_zero] at e'
    linarith only [e', zpos]
  have off : ∀ x, ltDom x = false → ltFrontCR f old x = old x := fun x hx => by
    unfold ltFrontCR; rw [hx]; rfl
  have outDom : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ 0 < F32.val x ∧ F32.val x < 1) →
      ltFrontCR f old x = old x := fun x hx => off x (by
    refine decide_eq_false fun c => hx (unit_word.1 c))
  have half : ltFrontCR f old (ExecFloat.Binary.ofNatBits 0x3f000000) =
      old (ExecFloat.Binary.ofNatBits 0x3f000000) := by
    unfold ltFrontCR
    split_ifs with hd hok
    · exact absurd half32_val.2 (key _ hd hok).2.2
    · rfl
    · rfl
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · unfold ltFrontCR
    split_ifs with hdom hok
    · exact ⟨(key x hdom hok).1, (key x hdom hok).2.1⟩
    · exact g1 x hx hd
    · exact g1 x hx hd
  · rw [outDom x fun c => hx ⟨c.1, c.2.1.le, c.2.2.le⟩]; exact g2 x hx
  · rw [outDom x fun c => absurd c.2.1 (by rw [h0]; exact lt_irrefl 0)]; exact g3 x hx h0
  · rw [outDom _ fun c => absurd c.2.2 (by rw [one32_val.2]; exact lt_irrefl 1)]; exact g4
  · rw [half]; exact g5

/-- **`_in`**: `old`, behind the front, stays a strict enclosure. -/
theorem front_in (f : Bool) {old : Binary32 → Binary32 × Binary32}
    (h : Spec32In DomUnit logit LogitEnds32 old) :
    Spec32In DomUnit logit LogitEnds32 (ltFrontIn f old) := by
  have key : ∀ x, ltDom x = true →
      ltFrontIn f old x = old x ∨ (F32.EnclX (ltFrontIn f old x).1 (ltFrontIn f old x).2
        (logit (F32.val x)) ∧ F32.val x ≠ 1 / 2) := by
    intro x hd
    obtain ⟨hx, ⟨lo, hi⟩, fy, vy⟩ := unit_facts hd
    unfold ltFrontIn
    rw [ite_eq_left hd]
    set y := (if lzSmall (lz f (extF x)) then f64w 0 else lz f (extF x)) with hy
    by_cases hc : F32.truncOK lzT (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) = true
    swap
    · left
      unfold truncF
      dsimp only
      rw [ite_eq_right hc]
    right
    have hs : lzSmall (lz f (extF x)) = false := by
      cases hs : lzSmall (lz f (extF x))
      · rfl
      · rw [hs] at hy
        simp only [ite_true] at hy
        rw [hy] at hc
        have w0 : ExecFloat.Binary.toNatBits (f64w 0) = 0 :=
          ExecFloat.Binary.toNatBits_ofNatBits_of_lt 0 (by change _ < 2 ^ 64; norm_num)
        rw [w0] at hc
        exact absurd hc (by decide)
    have ey : y = lz f (extF x) := by
      rw [hy, hs]; simp only [Bool.false_eq_true, ite_false]
    rw [ey] at hc ⊢
    have fz0 : Fin64 (lz f (extF x)) := by
      obtain ⟨fq, ql, -⟩ := quot fy vy lo hi
      refine (lnZ_spec f fq (le_trans ?_ ql)).1
      have e : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by rw [zpow_neg, one_div]; norm_cast
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have z0 := big_of fz0 hs
    obtain ⟨fz, e, zb⟩ := lz_rel f fy vy lo hi z0
    set z := lz f (extF x)
    have zpos : 0 < |val z| := lt_of_lt_of_le (by positivity) z0
    refine ⟨F32.trunc_enclX_ok (T := lzT) (by decide) (by decide) (ε := 2228224 / 2 ^ 53) (old x)
      fz ?_ ?_ (by positivity) ?_ (by norm_num) e hc, fun hh => ?_⟩
    · refine le_trans ?_ z0
      have e : (2 : ℝ) ^ (-125 : ℤ) = 1 / 2 ^ 125 := by rw [zpow_neg, one_div]; norm_cast
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    · refine zb.trans ?_
      have e : (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 := by norm_cast
      rw [e]; norm_num
    · rw [show lzT.toNat = 2228224 from rfl]; norm_num
    · rw [hh, logit_half, sub_zero] at e
      have : 2228224 / 2 ^ 53 * |val z| ≤ 1 / 2 * |val z| :=
        mul_le_mul_of_nonneg_right (by norm_num) zpos.le
      linarith only [e, this, zpos]
  have outDom : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ 0 < F32.val x ∧ F32.val x < 1) →
      ltFrontIn f old x = old x := fun x hx => by
    have : ltDom x = false := decide_eq_false fun c => hx (unit_word.1 c)
    unfold ltFrontIn; rw [this]; rfl
  have half : ltFrontIn f old (ExecFloat.Binary.ofNatBits 0x3f000000) =
      old (ExecFloat.Binary.ofNatBits 0x3f000000) := by
    have hd : ltDom (ExecFloat.Binary.ofNatBits 0x3f000000) = true :=
      decide_eq_true (unit_word.2 ⟨half32_val.1, by rw [half32_val.2]; norm_num,
        by rw [half32_val.2]; norm_num⟩)
    rcases key _ hd with h | h
    · exact h
    · exact absurd half32_val.2 h.2
  obtain ⟨g1, ⟨a2, a3, a4, a5⟩, ⟨b2, b3, b4, b5⟩⟩ := h
  have o1 : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ 0 ≤ F32.val x ∧ F32.val x ≤ 1) →
      ltFrontIn f old x = old x := fun x hx => outDom x fun c => hx ⟨c.1, c.2.1.le, c.2.2.le⟩
  have o0 : ∀ x : Binary32, F32.val x = 0 → ltFrontIn f old x = old x := fun x h0 =>
    outDom x fun c => absurd c.2.1 (by rw [h0]; exact lt_irrefl 0)
  have one : ltFrontIn f old (ExecFloat.Binary.ofNatBits 0x3f800000) =
      old (ExecFloat.Binary.ofNatBits 0x3f800000) :=
    outDom _ fun c => absurd c.2.2 (by rw [one32_val.2]; exact lt_irrefl 1)
  refine ⟨fun x hx hd => ?_, ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩,
    ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩⟩
  · by_cases hdom : ltDom x = true
    · rcases key x hdom with h | h
      · rw [h]; exact g1 x hx hd
      · exact h.1
    · have : ltFrontIn f old x = old x := by unfold ltFrontIn; rw [ite_eq_right hdom]
      rw [this]; exact g1 x hx hd
  · dsimp only; rw [o1 x hx]; exact a2 x hx
  · dsimp only; rw [o0 x h0]; exact a3 x hx h0
  · dsimp only; rw [one]; exact a4
  · dsimp only; rw [half]; exact a5
  · dsimp only; rw [o1 x hx]; exact b2 x hx
  · dsimp only; rw [o0 x h0]; exact b3 x hx h0
  · dsimp only; rw [one]; exact b4
  · dsimp only; rw [half]; exact b5

end Mathri.Special.Logistic
