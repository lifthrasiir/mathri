/-
The interval version of the binary64 `lgamma` keeps its promise (`LgammaSpec64In`), with FMA and
without, and no run of it fails, on the axiom `Mathri.TMD.lgamma_tmd`: on the main path the ends
of the fast path's test (`Mathri.Lgamma.lgInM_spec`), else those of the accurate path's cell
(`lgInAcc_spec`).
-/
module

public import Mathri.Lgamma.F64.CR.Spec
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **The model of `lgamma_in`**. -/
noncomputable def lgInW (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  lgPreM x (lgPInf, lgPInf) (f64w 0, f64w 0) (f64w 0x7fefffffffffffff, lgPInf) (lgPInf, lgPInf)
    (x + x, x + x) (lgInM nf x (lgInAccM x))

private theorem pre_map {α β : Type} (f : α → β) (x : Binary64) (p z o i q m : α) :
    f (lgPreM x p z o i q m) = lgPreM x (f p) (f z) (f o) (f i) (f q) (f m) := by
  unfold lgPreM
  dsimp only
  split_ifs <;> rfl

-- The accurate program is a variable in the next two lemmas: nothing may evaluate it.
private theorem pair_eta (e : Exp [.f64] (.tup [.f64, .f64])) (x : Binary64) :
    e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
        (e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1, ()) := rfl

private theorem prog_eval (nf : Bool) (acc : Exp [.f64] (.tup [.f64, .f64])) (x : Binary64)
    (a : Binary64 × Binary64)
    (ha : acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (a.1, a.2, ())) :
    (lgPreIR
      (lgPair (.ofBits64 (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64)))
      (lgPair (.f64 0) (.f64 0))
      (lgPair (.f64 0x7fefffffffffffff) (.ofBits64 (.word 0x7ff0000000000000#64)))
      (lgPair (.ofBits64 (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0x7ff0000000000000#64)))
      (lgPair (.add64 (v# 2) (v# 2)) (.add64 (v# 2) (v# 2)))
      (lgCallMain (nm nf "lgamma_fast_in")
        (lgInCrIR nf "lgamma_in_accurate" acc))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((lgPreM x (lgPInf, lgPInf) (f64w 0, f64w 0) (f64w 0x7fefffffffffffff, lgPInf)
          (lgPInf, lgPInf)
          (x + x, x + x) (lgInM nf x a)).1,
        (lgPreM x (lgPInf, lgPInf) (f64w 0, f64w 0) (f64w 0x7fefffffffffffff, lgPInf)
            (lgPInf, lgPInf)
          (x + x, x + x) (lgInM nf x a)).2, ()) := by
  have m := lgInCrIR_eval nf "lgamma_in_accurate" acc x a ha
  rw [lgPreIR_eval _ _ _ _ _ _ _ x _ rfl]
  simp only [lgCallMain, lgPair, Exp.evalP, Env.get, Env.pushT, List.reverseAux, m]
  exact (pre_map (fun r : Binary64 × Binary64 => (r.1, r.2, ())) x (lgPInf, lgPInf)
    (f64w 0, f64w 0) (f64w 0x7fefffffffffffff, lgPInf) (lgPInf, lgPInf) (x + x, x + x)
    (lgInM nf x a)).symm

private theorem acc_eta (x : Binary64) :
    lgInAcc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((lgInAccM x).1, (lgInAccM x).2, ()) := by
  unfold lgInAccM
  exact pair_eta lgInAcc x

theorem lgInProg_eval (nf : Bool) (x : Binary64) :
    (lgInProg nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((lgInW nf x).1, (lgInW nf x).2, ()) :=
  prog_eval nf lgInAcc x (lgInAccM x) (acc_eta x)

/-- `[max, +∞]` encloses every real from `2^1024` on. -/
private theorem encl_ovf {v : ℝ} (h : 2 ^ 1024 ≤ v) :
    EnclX (f64w 0x7fefffffffffffff) lgPInf v := by
  have d : decodes 0x7fefffffffffffff (2 ^ 1024 - 2 ^ 971) = true := by decide +kernel
  obtain ⟨f, w⟩ := of_decodes d
  change Fin64 (f64w 0x7fefffffffffffff) at f
  change val (f64w 0x7fefffffffffffff) = _ at w
  push_cast at w
  have lt : val (f64w 0x7fefffffffffffff) < v := by
    rw [w]; exact lt_of_lt_of_le (sub_lt_self _ (by positivity)) h
  have big : ∀ z : Binary64, Fin64 z → val z < v := fun z fz => by
    refine lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (abs_val_le_fmax fz) ?_)
    refine lt_of_lt_of_le ?_ h
    rw [fmax, show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (9007199254740991 : ℝ) = 2 ^ 53 - 1 by norm_num, sub_mul, one_mul, ← pow_add]
    exact sub_lt_self _ (by positivity)
  have p : 0 ≤ val (f64w 0x7fefffffffffffff) := by
    rw [w]; exact sub_nonneg.2 (pow_le_pow_right₀ one_le_two (by norm_num))
  refine ⟨⟨.inr ⟨f, lt.le⟩, .inl rfl, fun z fz hl _ => ?_⟩, fun _ z fz e => ?_,
    fun _ _ e => ?_, fun c => ?_⟩
  · rcases hl with hl | ⟨-, hl⟩
    · rw [hl] at f
      exact ninf_not_fin f
    · have m := le_trans (le_abs_self _) (abs_val_le_fmax fz)
      rw [fmax, show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast,
        show (9007199254740991 : ℝ) = 2 ^ 53 - 1 by norm_num, sub_mul, one_mul, ← pow_add,
        show 53 + 971 = 1024 by norm_num] at m
      rw [w] at hl
      exact absurd (lt_of_lt_of_le hl m) (lt_irrefl _)
  · exact absurd (big z fz) (by rw [e]; exact lt_irrefl v)
  · have z : (2 : ℝ) ^ 971 < 2 ^ 1024 := pow_lt_pow_right₀ one_lt_two (by norm_num)
    rw [w] at e
    linarith only [e, z]
  · have : (0 : ℝ) ≤ 2 ^ 1024 := by positivity
    linarith only [c, h, this]

/-- **`lgamma_in` keeps `LgammaSpec64In`.** -/
theorem lgInW_spec (nf : Bool) : LgammaSpec64In (lgInW nf) := by
  refine ⟨fun x hx hreg => ?_, ?_, ?_⟩
  · unfold lgInW
    rcases lg_cases hx with ⟨⟨n, h⟩, -⟩ | ⟨h, red⟩ | ⟨h, red⟩ | ⟨-, h1, h2, ht, red⟩
    · exact absurd h (hreg n)
    · rw [red, lgam12 h]
      have e := enclX_self lg_zero_w.1
      rwa [lg_zero_w.2] at e
    · rw [red]
      exact encl_ovf (lgam_big h)
    · rw [red]
      exact lgInM_spec nf hx hreg h1 h2 ht (lgInAcc_spec hx hreg h1 h2 ht).2
  · exact lg_ends_of (f := fun x => (lgInW nf x).1) (p := lgPInf) (z := f64w 0)
      (o := f64w 0x7fefffffffffffff) (i := lgPInf) (q := fun x => x + x)
      (m := fun x => (lgInM nf x (lgInAccM x)).1)
      (fun x => pre_map Prod.fst x _ _ _ _ _ _) rfl rfl rfl (fun x h => lg_add_nan h)
  · exact lg_ends_of (f := fun x => (lgInW nf x).2) (p := lgPInf) (z := f64w 0) (o := lgPInf)
      (i := lgPInf) (q := fun x => x + x) (m := fun x => (lgInM nf x (lgInAccM x)).2)
      (fun x => pre_map Prod.snd x _ _ _ _ _ _) rfl rfl rfl (fun x h => lg_add_nan h)

theorem lgInW_nofail (nf : Bool) (x : Binary64) :
    (lgInProg nf).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = false := by
  apply Exp.failsP_of_hasFail
  have a : lgInAcc.hasFail = false := by
    have c' : (cellInIR : Exp [.u64, .u64, .u64, .f64] _).hasFail = false := rfl
    have b := lgCellCall_hasFail (Γ := [.f64]) (v# 0) (by simp only [Exp.hasFail])
    simp only [lgInAcc, Exp.hasFail, Bool.false_or]
    exact Bool.or_eq_false_iff.2 ⟨b, c'⟩
  have m : (lgInCrIR nf "lgamma_in_accurate" lgInAcc).hasFail = false := by
    have z : (lgNearIR : Exp [.f64, .f64, .f64, .f64] .bool).hasFail = false := rfl
    have e : (endsSIR : Exp [.u64, .f64, .f64, .f64, .f64, .f64] _).hasFail = false := rfl
    simp only [lgInCrIR, Exp.hasFail, lgfFastIR_nofail, Bool.or_self, Bool.or_false,
      Bool.false_or]
    exact Bool.or_eq_false_iff.2 ⟨Bool.or_eq_false_iff.2 ⟨z, e⟩, a⟩
  simp only [lgInProg, lgPreIR, lgCallMain, lgPair, Exp.hasFail, Bool.or_self, Bool.or_false,
    Bool.false_or]
  exact m

end Mathri.Lgamma
