/-
The correctly rounded binary64 `lgamma` keeps its promise (`LgammaSpec64CR`), with FMA and
without, and no run of it fails, on the axiom `Mathri.TMD.lgamma_tmd`:

* the dispatch (`lg_cases`): the special values;
* the main path: the fast path under Ziv's test (`lgCrM_spec`), else the accurate path
  (`lgCrAcc_spec`).
-/
module

public import Mathri.Lgamma.F64.CR.AccSpec
public import Mathri.Lgamma.F64.CR.FastSpec
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.LinOut
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.MagExact
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The dispatch -/

private theorem topW : Fin64 (ExecFloat.Binary.ofNatBits lgTopW : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits lgTopW : Binary64) = Mathri.TMD.lgammaTop := by
  have d : decodes lgTopW (6567216112423335 * 2 ^ 962) = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes d
  exact ⟨f, by rw [v]; unfold Mathri.TMD.lgammaTop; push_cast; rfl⟩

private theorem nextW : val (ExecFloat.Binary.ofNatBits (lgTopW + 1) : Binary64) =
    6567216112423336 * 2 ^ 962 := by
  have d : decodes (lgTopW + 1) (6567216112423336 * 2 ^ 962) = true := by decide +kernel
  rw [(of_decodes d).2]
  push_cast
  rfl

private theorem one_two :
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 ∧
      val (ExecFloat.Binary.ofNatBits 0x4000000000000000 : Binary64) = 2 := by
  have a : decodes 0x3ff0000000000000 1 = true := by decide +kernel
  have b : decodes 0x4000000000000000 2 = true := by decide +kernel
  exact ⟨by rw [(of_decodes a).2]; norm_num, by rw [(of_decodes b).2]; norm_num⟩

/-- `lgIsInt` decides whether a negative finite `x` is an integer. -/
private theorem lgIsInt_iff {x : Binary64} (hx : Fin64 x) (neg : val x ≤ 0) :
    lgIsInt (word64 x &&& 0x7fffffffffffffff#64) = true ↔ ∃ m : ℤ, val x = m := by
  set ax := word64 x &&& 0x7fffffffffffffff#64 with hax
  have ea : ofW64 ax = ExecFloat.Binary.abs x := lg_abs_word x
  have fy : Fin64 (ofW64 ax) := by rw [ea]; exact abs_fin hx
  have vy : val (ofW64 ax) = -val x := by rw [ea, val_abs hx, abs_of_nonpos neg]
  have hA : ax.toNat = lgA x := lg_ax_toNat x
  have lt52 : ax.toNat < 0x4330000000000000 ↔ -val x < 2 ^ 52 := by
    rw [hA, ← not_le, ← not_le, lg_word_le_abs hx (by norm_num) lg_c52.2, abs_of_nonpos neg]
  unfold lgIsInt
  by_cases h : ax.toNat < 0x4330000000000000
  · rw [ite_eq_left h, decide_eq_true_eq]
    have h52 := lt52.1 h
    obtain ⟨ft, n, vt, hn⟩ := lgTv_spec fy (by rw [vy]; linarith only [neg]) (by rw [vy]; exact h52)
    rw [vy] at vt hn
    have z : word64 (lgTv ax) &&& 0x7fffffffffffffff#64 = 0#64 ↔ val (lgTv ax) = 0 := by
      have g0 : g54 (2 * 0) = 0 := by unfold g54; norm_num
      rw [← BitVec.toNat_inj, lg_ax_toNat, show (0#64).toNat = 0 from rfl]
      constructor
      · intro e
        have a := lg_abs_g54 ft
        rw [e, g0] at a
        exact abs_eq_zero.1 a
      · intro e
        have a := lg_abs_g54 ft
        rw [e, abs_zero, ← g0] at a
        have := g54_strictMono.injective a
        omega
    rw [z]
    constructor
    · intro e
      exact ⟨-n, by push_cast; linarith only [e, vt]⟩
    · rintro ⟨m, hm⟩
      have e : val (lgTv ax) = ((n + m : ℤ) : ℝ) := by rw [vt, hm]; push_cast; ring
      have b : |((n + m : ℤ) : ℝ)| ≤ 1 / 2 := by
        have e2 : ((n + m : ℤ) : ℝ) = (n : ℝ) - -val x := by rw [hm]; push_cast; ring
        rw [e2]; exact hn
      have z0 : n + m = 0 := by
        by_contra c
        have : (1 : ℝ) ≤ |((n + m : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs c
        linarith only [this, b]
      rw [e, z0, Int.cast_zero]
  · rw [ite_eq_right h]
    refine iff_of_true rfl ?_
    have big : (2 : ℝ) ^ (52 : ℤ) ≤ |val x| := by
      rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num, abs_of_nonpos neg]
      exact not_lt.1 fun c => h (lt52.2 c)
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) 52 big
    exact ⟨m, by rw [hm]; norm_num⟩

/-- **The dispatch** on a finite `x`. -/
theorem lg_cases {x : Binary64} (hx : Fin64 x) :
    ((∃ n : ℕ, val x = -(n : ℝ)) ∧
        ∀ (α : Type) (p z o i q m : α), lgPreM x p z o i q m = p) ∨
      ((val x = 1 ∨ val x = 2) ∧ ∀ (α : Type) (p z o i q m : α), lgPreM x p z o i q m = z) ∨
      (6567216112423336 * 2 ^ 962 ≤ val x ∧
        ∀ (α : Type) (p z o i q m : α), lgPreM x p z o i q m = o) ∨
      ((∀ n : ℕ, val x ≠ -(n : ℝ)) ∧ val x ≠ 1 ∧ val x ≠ 2 ∧ val x ≤ Mathri.TMD.lgammaTop ∧
        ∀ (α : Type) (p z o i q m : α), lgPreM x p z o i q m = m) := by
  set ax := word64 x &&& 0x7fffffffffffffff#64 with hax
  have hA : ax.toNat = lgA x := lg_ax_toNat x
  have fin : ax.toNat < 0x7ff0000000000000 := by rw [hA]; exact lgA_lt hx
  have hw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := word64_toNat x
  have g0 : g54 (2 * 0) = 0 := by unfold g54; norm_num
  have z0 : ax = 0#64 ↔ val x = 0 := by
    rw [← BitVec.toNat_inj, hA, show (0#64).toNat = 0 from rfl]
    have a := lg_abs_g54 hx
    constructor
    · intro e; rw [e, g0] at a; exact abs_eq_zero.1 a
    · intro e
      rw [e, abs_zero, ← g0] at a
      have := g54_strictMono.injective a.symm
      omega
  by_cases p0 : val x = 0
  · refine Or.inl ⟨⟨0, by rw [p0]; simp⟩, fun α p z o i q m => ?_⟩
    unfold lgPreM
    dsimp only
    rw [← hax, ite_eq_left fin, ite_eq_left (z0.2 p0)]
  have ax0 : ax ≠ 0#64 := fun c => p0 (z0.1 c)
  by_cases sn : 0x8000000000000000 ≤ (word64 x).toNat
  · have neg : val x ≤ 0 := (val_word_sign x hx).2.1 (by rw [← hw]; omega)
    have vn : val x < 0 := lt_of_le_of_ne neg p0
    have red : ∀ (α : Type) (p z o i q m : α),
        lgPreM x p z o i q m = if lgIsInt ax then p else m := fun α p z o i q m => by
      unfold lgPreM
      dsimp only
      rw [← hax, ite_eq_left fin, ite_eq_right ax0, ite_eq_left sn]
    by_cases hi : lgIsInt ax = true
    · obtain ⟨k, hk⟩ := (lgIsInt_iff hx neg).1 hi
      have k0 : k ≤ 0 := by exact_mod_cast hk ▸ neg
      have e : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
      exact Or.inl ⟨⟨(-k).toNat, by rw [e, neg_neg]; exact hk⟩,
        fun α p z o i q m => by rw [red, ite_eq_left hi]⟩
    · have hreg : ∀ n : ℕ, val x ≠ -(n : ℝ) := fun n c =>
        hi ((lgIsInt_iff hx neg).2 ⟨-(n : ℤ), by push_cast; exact c⟩)
      have top : (0 : ℝ) ≤ Mathri.TMD.lgammaTop := by unfold Mathri.TMD.lgammaTop; positivity
      exact Or.inr (Or.inr (Or.inr ⟨hreg, by linarith only [vn], by linarith only [vn],
        by linarith only [vn, top], fun α p z o i q m => by rw [red, ite_eq_right hi]⟩))
  have pos : 0 ≤ val x := (val_word_sign x hx).1 (by rw [← hw]; omega)
  have vp : 0 < val x := lt_of_le_of_ne pos (Ne.symm p0)
  have hreg : ∀ n : ℕ, val x ≠ -(n : ℝ) := fun n c => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [c, vp, this]
  have eq_word : ∀ (w : ℕ), w < 0x7ff0000000000000 → ∀ c : ℝ,
      val (ExecFloat.Binary.ofNatBits w : Binary64) = c → (ax.toNat = w ↔ val x = c) := by
    intro w hw' c hc
    have a := lg_abs_g54 hx
    rw [abs_of_nonneg pos] at a
    have b := (val_word_g54 hw').2
    rw [hc] at b
    rw [hA, a, b, g54_strictMono.injective.eq_iff]
    omega
  have e1 : ax = 0x3ff0000000000000#64 ↔ val x = 1 := by
    rw [← BitVec.toNat_inj]
    exact eq_word _ (by norm_num) _ one_two.1
  have e2 : ax = 0x4000000000000000#64 ↔ val x = 2 := by
    rw [← BitVec.toNat_inj]
    exact eq_word _ (by norm_num) _ one_two.2
  by_cases p12 : ax = 0x3ff0000000000000#64 ∨ ax = 0x4000000000000000#64
  · refine Or.inr (Or.inl ⟨p12.imp e1.1 e2.1, fun α p z o i q m => ?_⟩)
    unfold lgPreM
    dsimp only
    rw [← hax, ite_eq_left fin, ite_eq_right ax0, ite_eq_right sn, ite_eq_left p12]
  have n1 : val x ≠ 1 := fun c => p12 (Or.inl (e1.2 c))
  have n2 : val x ≠ 2 := fun c => p12 (Or.inr (e2.2 c))
  have red : ∀ (α : Type) (p z o i q m : α),
      lgPreM x p z o i q m = if lgTopW < ax.toNat then o else m := fun α p z o i q m => by
    unfold lgPreM
    dsimp only
    rw [← hax, ite_eq_left fin, ite_eq_right ax0, ite_eq_right sn, ite_eq_right p12]
  by_cases big : lgTopW < ax.toNat
  · have h := (lg_word_le_abs hx (by unfold lgTopW; norm_num) nextW).1 (by rw [← hA]; omega)
    rw [abs_of_nonneg pos] at h
    exact Or.inr (Or.inr (Or.inl ⟨h, fun α p z o i q m => by rw [red, ite_eq_left big]⟩))
  · have a := lg_abs_g54 hx
    rw [abs_of_nonneg pos] at a
    have le : val x ≤ Mathri.TMD.lgammaTop := by
      rw [← topW.2, (val_word_g54 (k := lgTopW) (by unfold lgTopW; norm_num)).2, a,
        g54_strictMono.le_iff_le]
      omega
    exact Or.inr (Or.inr (Or.inr ⟨hreg, n1, n2, le,
      fun α p z o i q m => by rw [red, ite_eq_right big]⟩))

/-! ## `lgamma_cr` -/

/-- `+∞`, the model. -/
def lgPInf : Binary64 := ExecFloat.Binary.ofNatBits 0x7ff0000000000000

-- The accurate program is a variable here: `simp` must not unfold it.
private theorem prog_eval (nf : Bool) (acc : Exp [.f64] .f64) (x : Binary64) :
    (lgPreIR
      (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
      (.f64 0)
      (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))
      (.ofBits64 (.word 0x7ff0000000000000#64))
      (.add64 (v# 2) (v# 2))
      (lgCallMain (nm nf "lgamma_fast_cr") (lgCrIR nf "lgamma_accurate" acc))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lgPreM x lgPInf (f64w 0) lgPInf lgPInf (x + x)
        (lgCrM nf x (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil))) := by
  rw [lgPreIR_eval _ _ _ _ _ _ _ x _ rfl]
  simp only [lgCallMain, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgCrIR_eval]
  rfl

/-- **The model of `lgamma_cr`**. -/
noncomputable def lgCrW (nf : Bool) (x : Binary64) : Binary64 :=
  lgPreM x lgPInf (f64w 0) lgPInf lgPInf (x + x) (lgCrM nf x (lgCrAccM x))

theorem lgCrProg_eval (nf : Bool) (x : Binary64) :
    (lgCrProg nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = lgCrW nf x :=
  prog_eval nf lgCrAcc x

theorem lg_add_nan {a b : Binary64} (ha : ExecFloat.Binary.isNaN a = true) :
    ExecFloat.Binary.isNaN (a + b) = true := by
  unfold ExecFloat.Binary.isNaN
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isNaN_add_of_isNaN (Or.inl ha) _

private theorem nan_word {x : Binary64} (hn : ExecFloat.Binary.isNaN x = true) :
    0x7ff0000000000000 < lgA x := by
  unfold lgA
  by_contra hc
  rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
  · exact nan_not_fin hn (fin_of_magword h)
  · have e : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by
      have := toNatBits_lt64 x; omega
    have : x = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∨
        x = ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by
      rcases e with e | e
      · left; rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
      · right; rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
    rcases this with rfl | rfl <;> exact absurd hn (by decide)

/-- A NaN reaches the NaN arm. -/
private theorem nan_pre {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) {α : Type}
    (p z o i q m : α) : lgPreM x p z o i q m = q := by
  have hw : (word64 x &&& 0x7fffffffffffffff#64).toNat = lgA x := lg_ax_toNat x
  have big : 0x7ff0000000000000 < lgA x := nan_word h
  unfold lgPreM
  dsimp only
  rw [ite_eq_right (show ¬ (word64 x &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000 by
    omega), ite_eq_right]
  intro c
  have := congrArg BitVec.toNat c
  rw [hw, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
  omega

/-- The value of the model at the ends. -/
private theorem pre_ends {α : Type} (p z o i q m : α) :
    lgPreM (ExecFloat.Binary.ofNatBits 0) p z o i q m = p ∧
      lgPreM (ExecFloat.Binary.ofNatBits 0x8000000000000000) p z o i q m = p ∧
      lgPreM (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) p z o i q m = i ∧
      lgPreM (ExecFloat.Binary.ofNatBits 0xfff0000000000000) p z o i q m = i ∧
      lgPreM (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) p z o i q m = z ∧
      lgPreM (ExecFloat.Binary.ofNatBits 0x4000000000000000) p z o i q m = z := by
  have e : ∀ w : ℕ, w < 2 ^ 64 →
      word64 (ExecFloat.Binary.ofNatBits w : Binary64) = BitVec.ofNat 64 w := fun w hw => by
    unfold word64; rw [bits_lt64 w hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold lgPreM
    dsimp only
    rw [e _ (by norm_num)]
    rfl

/-- The ends and special values of a model built on `lgPreM`. -/
theorem lg_ends_of {f : Binary64 → Binary64} {p z o i : Binary64}
    {q m : Binary64 → Binary64} (hf : ∀ x, f x = lgPreM x p z o i (q x) (m x))
    (hp : p = lgPInf) (hi : i = lgPInf) (hz : z = ExecFloat.Binary.ofNatBits 0)
    (hq : ∀ x, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (q x) = true) :
    LgammaEnds64 f := by
  refine ⟨fun x h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx n n0 e => ?_⟩
  · rw [hf, nan_pre h]; exact hq x h
  · rw [hf, (pre_ends _ _ _ _ _ _).1, hp]; rfl
  · rw [hf, (pre_ends _ _ _ _ _ _).2.1, hp]; rfl
  · rw [hf, (pre_ends _ _ _ _ _ _).2.2.1, hi]; rfl
  · rw [hf, (pre_ends _ _ _ _ _ _).2.2.2.1, hi]; rfl
  · rw [hf, (pre_ends _ _ _ _ _ _).2.2.2.2.1, hz]
  · rw [hf, (pre_ends _ _ _ _ _ _).2.2.2.2.2, hz]
  · have vn : val x < 0 := by
      rw [e]; have : (0 : ℝ) < n := by exact_mod_cast n0
      linarith only [this]
    rcases lg_cases hx with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [hf, h, hp]; rfl
    · rcases h with h | h <;> linarith only [h, vn]
    · have : (0 : ℝ) ≤ 6567216112423336 * 2 ^ 962 := by positivity
      linarith only [h, vn, this]
    · exact absurd e (h n)

theorem lgam12 {v : ℝ} (h : v = 1 ∨ v = 2) : lgam v = 0 := by
  unfold lgam
  rcases h with rfl | rfl
  · rw [Real.Gamma_one, abs_one, Real.log_one]
  · rw [Real.Gamma_two, abs_one, Real.log_one]

theorem lgam_big {v : ℝ} (h : 6567216112423336 * 2 ^ 962 ≤ v) : 2 ^ 1024 ≤ lgam v := by
  have p : 0 < v := lt_of_lt_of_le (by positivity) h
  rw [lgam_pos_eq p]
  exact lg_ge_ovf h

theorem lg_zero_w : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  have d : decodes 0 0 = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes d
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- **`lgamma_cr` keeps `LgammaSpec64CR`.** -/
theorem lgCrW_spec (nf : Bool) : LgammaSpec64CR (lgCrW nf) := by
  refine ⟨fun x hx hreg => ?_, lg_ends_of (f := lgCrW nf) (p := lgPInf) (z := f64w 0) (o := lgPInf)
    (i := lgPInf) (q := fun x => x + x) (m := fun x => lgCrM nf x (lgCrAccM x))
    (fun x => rfl) rfl rfl rfl (fun x h => lg_add_nan h)⟩
  unfold lgCrW
  have small : Mathri.F64.max64 < Mathri.F64.ovf64 := by
    rw [Mathri.F64.max64_def, Mathri.F64.ovf64_def]
    exact sub_lt_sub_left (pow_lt_pow_right₀ one_lt_two (by norm_num)) _
  have ovf : Mathri.F64.ovf64 ≤ 2 ^ 1024 := by
    rw [Mathri.F64.ovf64_def]; exact sub_le_self _ (by positivity)
  rcases lg_cases hx with ⟨⟨n, h⟩, -⟩ | ⟨h, red⟩ | ⟨h, red⟩ | ⟨-, h1, h2, ht, red⟩
  · exact absurd h (hreg n)
  · rw [red, lgam12 h]
    refine ⟨fun _ => ⟨lg_zero_w.1, ?_⟩, fun c => ?_⟩
    · rw [lg_zero_w.2, Model.roundAt_zero]
    · rw [abs_zero, Mathri.F64.ovf64_def] at c
      have : (2 : ℝ) ^ 970 < 2 ^ 1024 := pow_lt_pow_right₀ one_lt_two (by norm_num)
      linarith only [c, this]
  · rw [red]
    have L := lgam_big h
    have L0 : 0 ≤ lgam (val x) := le_trans (by positivity) L
    refine ⟨fun c => ?_, fun _ => ?_⟩
    · rw [abs_of_nonneg L0] at c
      linarith only [c, ovf, L]
    · unfold Mathri.F64.infOf64 lgPInf
      rw [ite_eq_right (not_lt.2 L0)]
  · rw [red]
    have top := lg_lt_max hx hreg ht
    refine ⟨fun _ => ?_, fun c => ?_⟩
    · exact lgCrM_spec nf hx hreg h1 h2 ht (lgCrAcc_spec hx hreg h1 h2 ht)
    · linarith only [c, top, small]

/-! ## No run fails -/

private theorem cellG_hasFail {t : Ty} (B : Exp LgCtx t) (h : B.hasFail = false) :
    (lgCellG B).hasFail = false := by
  simp only [lgCellG, lgLxIR, pcWIR, Exp.hasFail, h, Bool.or_self]

theorem lgCellCall_hasFail {Γ : List Ty} (x : Exp Γ .f64) (h : x.hasFail = false) :
    (lgCellCall x).hasFail = false := by
  have b : lgCellBody.hasFail = false := cellG_hasFail _ (lgAccIR_hasFail _ _)
  simp only [lgCellCall, Exp.hasFail, h, Bool.or_false]
  exact b

theorem lgCrW_nofail (nf : Bool) (x : Binary64) :
    (lgCrProg nf).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = false := by
  apply Exp.failsP_of_hasFail
  have a : lgCrAcc.hasFail = false := by
    simp only [lgCrAcc, Exp.hasFail, Bool.or_self, Bool.or_false]
    exact lgCellCall_hasFail _ rfl
  have m : (lgCrIR nf "lgamma_accurate" lgCrAcc).hasFail = false := by
    have z : (lgZivIR : Exp [.f64, .f64, .f64, .f64] .bool).hasFail = false := rfl
    simp only [lgCrIR, Exp.hasFail, lgfFastIR_nofail, Bool.or_false, Bool.false_or]
    exact Bool.or_eq_false_iff.2 ⟨z, a⟩
  simp only [lgCrProg, lgPreIR, lgCallMain, Exp.hasFail, Bool.or_self, Bool.or_false,
    Bool.false_or]
  exact m

end Mathri.Lgamma
