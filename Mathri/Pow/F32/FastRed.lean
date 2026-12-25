/-
The kernel of `Mathri.Pow.F32.FastCore` behind any reduction `FRed`, a guard and a program for `(y, w, kt)`
on `[a, x]`, `x` binary32 (`FRed.OK`), with its three ends:

* `FRed.cr`: `RN(2^X)` (`cr_spec`), polynomials `tCR`;
* `FRed.pn`: `2^X` within `2^p` ulp (`pn_spec`), polynomials of a tier (`TierPN`: `t0`, `t7`, `t14`);
* `FRed.enc`: the binary32 neighbours of `2^X` (`enc_spec`), polynomials `tCR`.

Each gives a flag as well, `0` where its result is proved. `powfRed` and `pownfRed` are the reductions of
`powf`, `powrf` and `pownf`.
-/
module

public import Mathri.Pow.F32.FastCore
public import Mathri.Pow.F32.CR.Fma.FastStage
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F32.Shell
import Mathri.F32.Cmp
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Log2 (l64TabOK wAdd)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64.Lite (Poly ltL)

set_option exponentiation.threshold 2000

abbrev P0 : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

structure FRed (α : Ty) where
  g : Exp [α, .f32] .bool
  red : Exp [α, .f32] (.tup [.f64, .f64, .f64])

/-- What the reduction promises for the exponent `X`. -/
def FRed.OK {α : Ty} (R : FRed α) (X : Binary32 → α.denote → ℝ) : Prop :=
  ∀ (x : Binary32) (a : α.denote), R.g.evalP P0 (.cons a (.cons x .nil)) = true →
    let t := R.red.evalP P0 (.cons a (.cons x .nil))
    ∃ L : ℝ, InK L t.2.1 t.2.2.1 ∧ Fin64 t.1 ∧ |val t.1| ≤ 2 ^ (128 : ℤ) ∧ |X x a - val t.1 * L| ≤ 1 / 2 ^ 45

/-- What the polynomials of a tier are good for. -/
def TierPN (S : Poly) (p : ℤ) : Prop := ∃ κ ε ρ : ℝ, TierOK S κ ε ∧ 0 ≤ κ ∧ κ ≤ 1 / 2 ^ 16 ∧ 0 ≤ ε ∧
  ε ≤ 1 / 2 ^ 17 ∧ 100 * κ + 102 / 100 * ε + 1 / 2 ^ 42 ≤ ρ ∧
  ((0 ≤ p ∧ ρ ≤ 1 / 2 ^ 26) ∨ (ρ ≤ 1 / 128 ∧ 102 / 100 * (ρ + 1 / 2 ^ 23) ≤ 2 ^ p / 2 ^ 24))

theorem t0_pn {p : ℤ} (hp : 0 ≤ p) : TierPN t0 p :=
  ⟨_, _, 1 / 2 ^ 26, t0_ok, by positivity, by norm_num, by positivity, by norm_num, by norm_num,
    .inl ⟨hp, le_rfl⟩⟩

theorem t7_pn : TierPN t7 7 :=
  ⟨_, _, 1 / 2 ^ 17 * (9 / 10), t7_ok, by positivity, by norm_num, by positivity, by norm_num, by norm_num,
    .inr ⟨by norm_num, by norm_num⟩⟩

theorem t14_pn : TierPN t14 14 :=
  ⟨_, _, 1 / 2 ^ 10 * (9 / 10), t14_ok, by positivity, by norm_num, by positivity, by norm_num, by norm_num,
    .inr ⟨by norm_num, by norm_num⟩⟩

namespace FRed

variable {α : Ty} (R : FRed α) (E : List (BitVec 64))

def cr : Exp [α, .f32] (.tup [.f32, .u64]) := .unpack R.red (fkKIR tCR E endCR off1)
def pn (S : Poly) : Exp [α, .f32] (.tup [.f32, .u64]) := .unpack R.red (fkKIR S E endPN off1)
def enc : Exp [α, .f32] (.tup [.f32, .f32, .u64]) := .unpack R.red (fkKIR tCR E endIN off2)

private theorem word1 : ((1#64 : BitVec 64) = 0#64) → False := by decide

variable {R E} {X : Binary32 → α.denote → ℝ} {T : List (BitVec 64)}

private theorem kern (hR : R.OK X) (hT : p0TabOK T = true) {S : Poly} {κ ε ρ : ℝ} (hS : TierOK S κ ε)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 17)
    (hρ : 100 * κ + 102 / 100 * ε + 1 / 2 ^ 42 ≤ ρ) {τ : Ty} {f : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) τ}
    {d : ∀ {Γ : List Ty}, Exp Γ τ} {F : Binary64 → τ.denote} {D : τ.denote}
    (hf : ∀ {Γ : List Ty} (e : Binary64) (ρ : Env Γ), f.evalP P0 (.cons e ρ) = F e)
    (hd : ∀ {Γ : List Ty} (ρ : Env Γ), d.evalP P0 ρ = D) {x : Binary32} {a : α.denote}
    (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true) :
    (∃ e, EOK ρ (X x a) e ∧
        (Exp.unpack R.red (fkKIR S (fkExp T) (@f) (@d))).evalP P0 (.cons a (.cons x .nil)) = F e) ∨
      (Exp.unpack R.red (fkKIR S (fkExp T) (@f) (@d))).evalP P0 (.cons a (.cons x .nil)) = D := by
  obtain ⟨L, H, fy, hy, hX⟩ := hR x a hg
  have e : (Exp.unpack R.red (fkKIR S (fkExp T) (@f) (@d))).evalP P0 (.cons a (.cons x .nil)) =
      let t := R.red.evalP P0 (.cons a (.cons x .nil))
      if fkRange (t.1 * ltL S t.2.1 t.2.2.1) = true then F (fkEP S.P (fkExp T) (t.1 * ltL S t.2.1 t.2.2.1))
        else D := fkKIR_eval S (fkExp T) hf hd _ _ _ _
  rw [e]
  simp only
  by_cases h : fkRange ((R.red.evalP P0 (.cons a (.cons x .nil))).1 *
      ltL S (R.red.evalP P0 (.cons a (.cons x .nil))).2.1 (R.red.evalP P0 (.cons a (.cons x .nil))).2.2.1) = true
  · rw [ite_eq_left h]
    exact .inl ⟨_, fk_spec hT hS hκ0 hκ hε0 hε hρ H fy hy hX h, rfl⟩
  · rw [ite_eq_right h]; exact .inr rfl

theorem pn_spec (hR : R.OK X) (hT : p0TabOK T = true) {S : Poly} {p : ℤ} (hS : TierPN S p) {x : Binary32}
    {a : α.denote} (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((R.pn (fkExp T) S).evalP P0 (.cons a (.cons x .nil))).2.1 = 0#64) :
    Close32 ((R.pn (fkExp T) S).evalP P0 (.cons a (.cons x .nil))).1 ((2 : ℝ) ^ X x a) p := by
  obtain ⟨κ, ε, ρ, hS, h1, h2, h3, h4, h5, h6⟩ := hS
  unfold pn at h ⊢
  rcases kern hR hT hS h1 h2 h3 h4 h5 (f := endPN) (d := off1) (F := fun e => (rndF e, 0#64, ()))
    (D := (ExecFloat.Binary.ofNatBits 0, 1#64, ())) (fun _ _ => rfl) (fun _ => rfl) hg with ⟨e, H, he⟩ | he
  · rw [he]; exact endPN_spec H h6
  · rw [he] at h; exact (word1 h).elim

private theorem cr38 : 100 * (115 / 100 / 2 ^ 46 + 1 / 2 ^ 60) + 102 / 100 * (651 / 1000 / 2 ^ 40) + 1 / 2 ^ 42 ≤
    (1 / 2 ^ 38 : ℝ) := by norm_num

theorem cr_spec (hR : R.OK X) (hT : p0TabOK T = true) {x : Binary32}
    {a : α.denote} (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((R.cr (fkExp T)).evalP P0 (.cons a (.cons x .nil))).2.1 = 0#64) :
    RN32 ((R.cr (fkExp T)).evalP P0 (.cons a (.cons x .nil))).1 ((2 : ℝ) ^ X x a) := by
  unfold cr at h ⊢
  rcases kern hR hT tCR_ok (by positivity) (by norm_num) (by positivity) (by norm_num) cr38 (f := endCR)
    (d := off1) (F := fun e => (rndF e, fkFlag e, ())) (D := (ExecFloat.Binary.ofNatBits 0, 1#64, ()))
    (fun _ _ => rfl) (fun _ => rfl) hg with ⟨e, H, he⟩ | he
  · rw [he] at h ⊢
    have := endCR_spec H h
    exact ⟨fun _ => this.2, fun g => absurd g (not_le.2 this.1)⟩
  · rw [he] at h; exact (word1 h).elim

theorem enc_spec (hR : R.OK X) (hT : p0TabOK T = true) {x : Binary32}
    {a : α.denote} (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((R.enc (fkExp T)).evalP P0 (.cons a (.cons x .nil))).2.2.1 = 0#64) :
    F32.EnclX ((R.enc (fkExp T)).evalP P0 (.cons a (.cons x .nil))).1
      ((R.enc (fkExp T)).evalP P0 (.cons a (.cons x .nil))).2.1 ((2 : ℝ) ^ X x a) := by
  unfold enc at h ⊢
  rcases kern hR hT tCR_ok (by positivity) (by norm_num) (by positivity) (by norm_num) cr38 (f := endIN)
    (d := off2) (F := fun e => ((fkEnds e).1, (fkEnds e).2, fkFlagI e, ()))
    (D := (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0, 1#64, ()))
    (fun _ _ => rfl) (fun _ => rfl) hg with ⟨e, H, he⟩ | he
  · rw [he] at h ⊢; exact endIN_spec H h
  · rw [he] at h; exact (word1 h).elim

end FRed

/-! ## `powf` and `pownf` -/

/-- `(w, kt)` on `[x, …]`, then `k` on `[kt, w, j, u, ix, x, …]`. -/
def fkInIR (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    (k : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .u64 :: .f32 :: Γ) t) : Exp (.f32 :: Γ) t :=
  .let_ (.bits64 (.ext (v# 0)))
  (.let_ (.iadd (.bits (v# 1)) (.word 0x00ccaaaa#32))
  (.let_ (.shl (.and (.shr (v# 0) 16) (.word 127#32)) 1)
  (.let_ (.fma64 (.ofBits64 (.iadd (.isub (v# 2) (.and (.iadd (v# 2) (.word wAdd))
      (.word 0xfff0000000000000#64))) (.word 0x4000000000000000#64)))
      (.ofBits64 (.table T (v# 0))) (.f64 wM1))
  (.let_ (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.zext (.shr (v# 2) 23))))
      (.f64 wK)) (.ofBits64 (.table T (.iadd (v# 1) (.word 1#32)))))
    k))))

theorem fkInIR_eval (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    {k : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .u64 :: .f32 :: Γ) t} (x : Binary32) (ρ : Env Γ)
    {f : Binary64 → Binary64 → t.denote}
    (hk : ∀ kt w j u ix, k.evalP P0 (.cons kt (.cons w (.cons j (.cons u (.cons ix (.cons x ρ)))))) = f w kt) :
    (fkInIR T k).evalP P0 (.cons x ρ) = f (fkIn T x).1 (fkIn T x).2 := by
  simp only [fkInIR, Exp.evalP, Env.get, hk]
  rfl

/-- The guard of `powf`. -/
def powfG' : Exp [.f32, .f32] .bool := fkDomIR (.bits (v# 1)) (.and (.bits (v# 0)) (.word 0x7fffffff#32))

/-- The guard of `pownf` and `rootnf`: `x` positive, normal and not `1`, `n ≠ 0`, `|n| ≤ 2^53`. -/
def pownfG' : Exp [.u64, .f32] .bool :=
  .eq (.or (.or (.or (.ite (.ult (.isub (.bits (v# 1)) (.word 0x00800000#32)) (.word 0x7f000000#32))
      (.word 0#32) (.word 1#32))
    (.ite (.ult (.iadd (v# 0) (.word 0x20000000000000#64)) (.word 0x40000000000001#64)) (.word 0#32)
      (.word 1#32)))
    (.ite (.eq (.bits (v# 1)) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#32) (.word 0#32))) (.word 0#32)

theorem powfG'_dom {x y : Binary32} (h : powfG'.evalP P0 (.cons y (.cons x .nil)) = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 ∧
      ExecFloat.Binary.toNatBits x ≠ 0x3f800000 ∧ F32.val x ≠ 1 ∧ F32.Fin32 y ∧ F32.val y ≠ 0 :=
  dom_spec h

private theorem or4 {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (h : decide (((((if a then 0#32 else 1#32) ||| (if b then 0#32 else 1#32)) |||
      (if c then 1#32 else 0#32)) ||| (if d then 1#32 else 0#32)) = 0#32) = true) : a ∧ b ∧ ¬ c ∧ ¬ d := by
  obtain ⟨h123, h4⟩ := BitVec.or_eq_zero_iff.1 (of_decide_eq_true h)
  obtain ⟨h12, h3⟩ := BitVec.or_eq_zero_iff.1 h123
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h12
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra g; rw [ite_eq_right g] at h1; exact absurd h1 (by decide)
  · by_contra g; rw [ite_eq_right g] at h2; exact absurd h2 (by decide)
  · intro g; rw [ite_eq_left g] at h3; exact absurd h3 (by decide)
  · intro g; rw [ite_eq_left g] at h4; exact absurd h4 (by decide)

theorem pownfG'_dom {x : Binary32} {n : BitVec 64} (h : pownfG'.evalP P0 (.cons n (.cons x .nil)) = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 ∧ F32.val x ≠ 1 ∧
      |n.toInt| ≤ 2 ^ 53 ∧ n ≠ 0#64 := by
  obtain ⟨a, b, c, d⟩ := or4 h
  obtain ⟨x1, x2, -, x4⟩ := dom_x (of_decide_eq_true a) (fun e => c (decide_eq_true e))
  exact ⟨x1, x2, x4, (pncSmall_iff n).1 b, fun e => d (decide_eq_true e)⟩

/-- `|log2 x| ≤ 128`. -/
theorem log_le128 {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) : |Real.logb 2 (F32.val x)| ≤ 128 := by
  obtain ⟨-, p, v⟩ := word_pos h1 h2
  obtain ⟨b1, b2⟩ := F32.wordAbs32_bounds (ExecFloat.Binary.toNatBits x)
  rw [← v] at b1 b2
  have c1 : (2 : ℝ) ^ (-128 : ℝ) ≤ F32.val x := by
    rw [show (-128 : ℝ) = ((-128 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans b1
  have c2 : F32.val x ≤ (2 : ℝ) ^ (128 : ℝ) := by
    rw [show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact b2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  exact abs_le.2 ⟨(Real.le_logb_iff_rpow_le (by norm_num) p).2 c1,
    (Real.logb_le_iff_le_rpow (by norm_num) p).2 c2⟩

/-- `powf` and `powrf`: `y` as a binary64. -/
def powfRed (T : List (BitVec 64)) : FRed .f32 where
  g := powfG'
  red := .let_ (.ext (v# 0)) (.let_ (v# 2) (fkInIR T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

/-- `pownf`: `n` as a binary64. -/
def pownfRed (T : List (BitVec 64)) : FRed .u64 where
  g := pownfG'
  red := .let_ (.cvt64 (v# 0)) (.let_ (v# 2) (fkInIR T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

variable {R Lh Ll : List (BitVec 64)}

theorem powfRed_ok (hL : l64TabOK R Lh Ll = true) :
    (powfRed (fkTab R Lh Ll)).OK fun x y => F32.val y * Real.logb 2 (F32.val x) := by
  intro x y h
  obtain ⟨x1, x2, -, x4, fy, -⟩ := powfG'_dom h
  obtain ⟨fe, ve⟩ := ext_spec fy
  unfold powfRed
  simp only [Exp.evalP, Env.get]
  rw [fkInIR_eval (fkTab R Lh Ll) x _ (f := fun w kt => (extF y, w, kt, ())) (fun _ _ _ _ _ => rfl)]
  refine ⟨_, (fkIn_spec hL x1 x2 x4).toK (log_le128 x1 x2), fe, by rw [ve]; exact abs_le_128 fy, ?_⟩
  rw [ve, sub_self, abs_zero]; positivity

theorem cvt_128 {n : BitVec 64} (hn : |n.toInt| ≤ 2 ^ 53) :
    Fin64 (cvt64F n) ∧ val (cvt64F n) = n.toInt ∧ |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) := by
  obtain ⟨fy, vy⟩ := cvt64_small hn
  refine ⟨fy, vy, ?_⟩
  rw [vy, ← Int.cast_abs]
  refine le_trans (by exact_mod_cast hn : _ ≤ (2 : ℝ) ^ 53) ?_
  norm_num

theorem pownfRed_ok (hL : l64TabOK R Lh Ll = true) :
    (pownfRed (fkTab R Lh Ll)).OK fun x n => n.toInt * Real.logb 2 (F32.val x) := by
  intro x n h
  obtain ⟨x1, x2, x4, hn, -⟩ := pownfG'_dom h
  obtain ⟨fy, vy, by'⟩ := cvt_128 hn
  unfold pownfRed
  simp only [Exp.evalP, Env.get]
  rw [fkInIR_eval (fkTab R Lh Ll) x _ (f := fun w kt => (cvt64F n, w, kt, ())) (fun _ _ _ _ _ => rfl)]
  refine ⟨_, (fkIn_spec hL x1 x2 x4).toK (log_le128 x1 x2), fy, by', ?_⟩
  rw [vy, sub_self, abs_zero]; positivity

end Mathri.Pow.F32.Fast
