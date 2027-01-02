/-
What the fast paths of `mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in` do where the guard of their kernel
fails, with no call for the arguments that are frequent among those of every magnitude:

* `pow` and `powr`, by selects on the words: a tiny `y` for any positive finite `x`, subnormal too (`tinyXG`,
  `Mathri.Pow.F64.Fs.tinyIn`), and `2^64 ≤ |y|`, whose power is past the range (`hugeIn`), for `pow` with
  `x < 0` too, `y` then an even integer;
* `pown`: the kernel runs on `|x|`, and the sign of `x^n` is put on its two ends (`signIR`); for `2^53 < |n|`,
  where `(double)n` is rounded, and `|x|` farther than `2^-40` from `1`, the power is past the range (`hugeNIR`).

`powIn`, `powrIn` and `pownIn` are these in front of a whole program `C`, called cold.
-/
module

public import Mathri.Pow.F64.CR.FastPow
public import Mathri.Pow.F64.TinyY
public import Mathri.Pow.F64.Front
public import Mathri.Pow.F64.AnyMode.NoFma.Wide
public import Mathri.IR.Rename
import Mathri.IR.RenameMode
import Mathri.Pow.F64.AnyMode.NoFma.Words
import Mathri.Pow.F64.AnyMode.NoFma.TryEnds
import Mathri.Pow.F32.ClampFns
import Mathri.Pow.F64.Far
import Mathri.F64.EndsX
import Mathri.F64.EnclNeg
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Class
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.IN

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK)
open Mathri.Pow.F64.Fs (P0 Red powG' pownG' powRed pownRed powRed_ok pownRed_ok powRed_X pownRed_X tinyIn
  tinyIn_encl powG'_dom pownG'_dom one_bits64 nan_fin64)
open Mathri.Pow.F64.AnyMode.NoFma (hugeG farUpIR wMag negN mag)

set_option exponentiation.threshold 2000

/-! ## `pow` and `powr` -/

/-- The kernel `k` where `g` holds and its flag is `0`, `slow`, cold, where the flag is not, and `out` where `g`
fails. -/
def front2o {α β : Ty} (g : Exp [α, β] .bool) (k : Exp [α, β] (.tup [β, β, .u64])) (name : String)
    (slow out : Exp [α, β] (.tup [β, β])) : Exp [α, β] (.tup [β, β]) :=
  .ite g (.unpack (names := ["lo", "hi", "flag"]) k (.ite (.eq (v# 0) (.word 0#64)) (.tcons (v# 2) (.tcons (v# 1) .tnil))
      (.call (ps := [β, α]) (params := argNames α) name .cold slow (.tcons (v# 4) (.tcons (v# 3) .tnil)))))
    out

/-- `0 < x < ∞`, subnormal too, `x ≠ 1`, and `0 < |y| < 2^-70`, on `[y, x]`. -/
def tinyXG : Exp [.f64, .f64] .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub (.bits64 (v# 1)) (.word 1#64)) (.word 0x7fefffffffffffff#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.word 0x3b8fffffffffffff#64)) (.word 0#64) (.word 1#64)))
    (.ite (.eq (.bits64 (v# 1)) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- The ends of a power past the range: `[largest finite, +∞]` or `[+0, 2^-1074]`. -/
def hugeIn : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|y| >= 2^64: x^y is past the range, up when |x| > 1 and y > 0 or |x| < 1 and y < 0") <|
  .let_ "up" farUpIR
    (.tcons (.ite (v# 0) (.f64 0x7fefffffffffffff) (.f64 0))
      (.tcons (.ite (v# 0) (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 1)) .tnil))

/-- Where the guard of the kernel fails. `any`: `x < 0` too, as `pow` has it. -/
def powOut (any : Bool) (name : String) (slow : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite tinyXG tinyIn (.ite (hugeG any) hugeIn
    (.call (ps := [.f64, .f64]) (params := argNames .f64) name .cold slow (.tcons (v# 1) (.tcons (v# 0) .tnil))))

private theorem tinyXG_dom {x y : Binary64} (h : tinyXG.evalP P0 (.cons y (.cons x .nil)) = true) :
    Fin64 x ∧ 0 < val x ∧ ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 ∧ Fin64 y ∧ val y ≠ 0 ∧ val x ≠ 1 ∧
      |val y * Real.logb 2 (val x)| < 1 / 2 ^ 56 := by
  obtain ⟨h12, h3⟩ := Mathri.Pow.F64.Fs.or_zero (of_decide_eq_true h)
  obtain ⟨h1, h2⟩ := Mathri.Pow.F64.Fs.or_zero h12
  have h1 : (word64 x - 1#64).toNat < (0x7fefffffffffffff#64).toNat := Mathri.Pow.F64.Fs.ite_zero h1
  have h2 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64) - 1#64).toNat <
    (0x3b8fffffffffffff#64).toNat := Mathri.Pow.F64.Fs.ite_zero h2
  have hne : word64 x ≠ 0x3ff0000000000000#64 := fun e => by
    have h3 : (if decide (word64 x = 0x3ff0000000000000#64) then 1#64 else 0#64) = 0#64 := h3
    rw [ite_eq_left (decide_eq_true e)] at h3
    exact absurd h3 (by decide)
  have hx := toNatBits_lt64 x
  have hy := toNatBits_lt64 y
  have w : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  rw [BitVec.toNat_sub, w, show (1#64).toNat = 1 from rfl,
    show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at h1
  rw [BitVec.toNat_sub, word64_abs_toNat, show (1#64).toNat = 1 from rfl,
    show (0x3b8fffffffffffff#64).toNat = 0x3b8fffffffffffff from rfl] at h2
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have x0 : val x ≠ 0 := (val_word_sign x fx).2.2.1 (by omega)
  have hp : 0 < val x := lt_of_le_of_ne ((val_word_sign x fx).1 (by omega)) x0.symm
  have hb : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 := fun e => hne (by
    change BitVec.ofNat 64 _ = _; rw [e])
  have x1 : val x ≠ 1 := fun e => by
    have q := (word_cmp fx (c := 0x3ff0000000000000) (by norm_num))
    rw [show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num, e, abs_one] at q
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3ff0000000000000 with c | c | c
    · exact lt_irrefl _ (q.1 c)
    · omega
    · exact lt_irrefl _ (q.2.2 c)
  have w1 : 1 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by omega
  have w2 : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x3b90000000000000 := by omega
  have fy : Fin64 y := (fin_iff_word64 y).2 (by omega)
  have y2 := (word_cmp fy (c := 0x3b90000000000000) (by norm_num)).1 w2
  rw [show wordAbs 0x3b90000000000000 = 1 / 2 ^ 70 by unfold wordAbs; norm_num] at y2
  refine ⟨fx, hp, hb, fy, fun e => by have := word_zero fy e; omega, x1, ?_⟩
  have x2 := (word_cmp fx (c := 0x7ff0000000000000) (by norm_num)).1 (by
    have := (fin_iff_word64 x).1 fx; omega)
  rw [show wordAbs 0x7ff0000000000000 = 2 ^ 1024 by unfold wordAbs; norm_num, abs_of_pos hp] at x2
  have lo : (2 : ℝ) ^ (-1074 : ℤ) ≤ val x := by
    obtain ⟨m, e, he, -, hel⟩ := onGrid_val fx
    have q : (0 : ℝ) < (2 : ℝ) ^ e := two_zpow_pos e
    have m1 : (1 : ℝ) ≤ m := by
      have : (0 : ℝ) < m := pos_of_mul_pos_left (he ▸ hp) q.le
      exact_mod_cast (Int.cast_pos.1 this : 0 < m)
    rw [he]
    exact (zpow_le_zpow_right₀ (by norm_num) hel).trans (le_mul_of_one_le_left q.le m1)
  have l : |Real.logb 2 (val x)| ≤ 1074 := by
    rw [abs_le]
    constructor
    · refine (Real.le_logb_iff_rpow_le (by norm_num) hp).2 (le_trans ?_ lo)
      rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le (by norm_num)
    · refine (Real.logb_le_iff_le_rpow (by norm_num) hp).2 (x2.le.trans ?_)
      rw [show (1074 : ℝ) = ((1074 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [abs_mul]
  refine (mul_le_mul y2.le l (abs_nonneg _) (by positivity)).trans_lt (by norm_num)

/-- The ends of a huge power, past `±2048`. -/
private theorem huge_in {any : Bool} {x y : Binary64} (h : (hugeG any).evalP P0 (.cons y (.cons x .nil)) = true) :
    Fin64 x ∧ val x ≠ 0 ∧ Fin64 y ∧ IsInt (val y) ∧ val y ≠ 0 ∧ ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 ∧
      (any = false → 0 < val x) ∧
      EnclX (hugeIn.evalP P0 (.cons y (.cons x .nil))).1 (hugeIn.evalP P0 (.cons y (.cons x .nil))).2.1
        (powR (val x) (val y)) := by
  obtain ⟨fx, x0, fy, ⟨k, hk⟩, y0, mx, pos, X, Pe, hi, lo⟩ := Mathri.Pow.F64.AnyMode.NoFma.huge_facts h
  refine ⟨fx, x0, fy, ⟨_, hk⟩, y0, fun c => mx (by unfold mag; rw [c]; norm_num), pos, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = farUpIR.evalP P0 (.cons y (.cons x .nil)) := ⟨_, rfl⟩
  have U : u = true ↔ (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) := by
    rw [hu, ← Exp.evalM_nearest]
    exact Mathri.Pow.F64.AnyMode.NoFma.farUpIR_evalM .nearest P0 x y
  have e : hugeIn.evalP P0 (.cons y (.cons x .nil)) =
      ((Mathri.Pow.F64.AnyMode.bigV false u).1, (Mathri.Pow.F64.AnyMode.bigV false u).2, ()) := by
    simp only [hugeIn, Exp.evalP, Env.get, ← hu]
    cases u <;> rfl
  rw [e, Pe]
  refine Mathri.Pow.F64.AnyMode.big_encl false (fun c => le_trans (by norm_num) (hi (U.1 c))) fun c => ?_
  exact (lo fun d => by rw [U.2 d] at c; exact Bool.noConfusion c).trans (by norm_num)

/-- What the fast path of `pow` and `powr` does: the kernel's ends, `C`'s, or those made beside them. -/
private theorem pow_cases (any : Bool) (name slowName : String) (C : Fn2DI)
    (k : Exp [.f64, .f64] (.tup [.f64, .f64, .u64])) (hk : k.hasFail = false)
    (spec : ∀ x y : Binary64, powG'.evalP P0 (.cons y (.cons x .nil)) = true →
      (k.evalP P0 (.cons y (.cons x .nil))).2.2.1 = 0#64 →
      EnclX (k.evalP P0 (.cons y (.cons x .nil))).1 (k.evalP P0 (.cons y (.cons x .nil))).2.1
        (powR (val x) (val y)))
    (x y : Binary64) :
    let F : Fn2DI := ⟨name, front2o powG' k slowName C.body (powOut any slowName C.body)⟩
    (F.run x y = C.run x y ∧ F.fails x y = C.fails x y) ∨
      (F.fails x y = false ∧ Fin64 x ∧ val x ≠ 0 ∧ Fin64 y ∧ val y ≠ 0 ∧
        ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 ∧ (any = false → 0 < val x) ∧ (val x < 0 → IsInt (val y)) ∧
        EnclX (F.run x y).1 (F.run x y).2 (powR (val x) (val y))) := by
  intro F
  set ρ : Env [.f64, .f64] := .cons y (.cons x .nil) with hρ
  have K : k.failsP P0 ρ = false := Exp.failsP_of_hasFail P0 _ hk ρ
  have e : F.body.evalP P0 ρ =
      if powG'.evalP P0 ρ = true then
        (if (k.evalP P0 ρ).2.2.1 = 0#64 then ((k.evalP P0 ρ).1, (k.evalP P0 ρ).2.1, ()) else C.body.evalP P0 ρ)
      else (powOut any slowName C.body).evalP P0 ρ := by
    simp only [F, front2o, hρ, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  have f : F.body.failsP P0 ρ =
      if powG'.evalP P0 ρ = true then
        (if (k.evalP P0 ρ).2.2.1 = 0#64 then false else C.body.failsP P0 ρ)
      else (powOut any slowName C.body).failsP P0 ρ := by
    have g : powG'.failsP P0 ρ = false := Exp.failsP_of_hasFail P0 _ rfl ρ
    simp only [F, front2o, Exp.failsP, g, K, Bool.false_or]
    simp only [hρ, Env.get, Env.pushT, List.reverseAux, Exp.evalP, decide_eq_true_eq]
  have o : (powOut any slowName C.body).evalP P0 ρ =
      if tinyXG.evalP P0 ρ = true then tinyIn.evalP P0 ρ
      else if (hugeG any).evalP P0 ρ = true then hugeIn.evalP P0 ρ else C.body.evalP P0 ρ := rfl
  have t : tinyXG.failsP P0 ρ = false := Exp.failsP_of_hasFail P0 _ rfl ρ
  have t' : tinyIn.failsP P0 ρ = false := Exp.failsP_of_hasFail P0 _ rfl ρ
  have hg : (hugeG any).failsP P0 ρ = false := Exp.failsP_of_hasFail P0 _ (by cases any <;> rfl) ρ
  have h' : hugeIn.failsP P0 ρ = false := Exp.failsP_of_hasFail P0 _ rfl ρ
  have ofl : (powOut any slowName C.body).failsP P0 ρ =
      if tinyXG.evalP P0 ρ = true then false
      else if (hugeG any).evalP P0 ρ = true then false else C.body.failsP P0 ρ := by
    simp only [powOut, Exp.failsP, t, t', hg, h', Bool.false_or]
    simp only [hρ, Env.get, Env.pushT, List.reverseAux, Exp.evalP]
  have same : F.body.evalP P0 ρ = C.body.evalP P0 ρ → F.body.failsP P0 ρ = C.body.failsP P0 ρ →
      F.run x y = C.run x y ∧ F.fails x y = C.fails x y := fun a b =>
    ⟨congrArg (fun r : Binary64 × Binary64 × Unit => (r.1, r.2.1)) a, b⟩
  by_cases g : powG'.evalP P0 ρ = true
  · rw [ite_eq_left g] at e f
    by_cases fl : (k.evalP P0 ρ).2.2.1 = 0#64
    swap
    · rw [ite_eq_right fl] at e f; exact .inl (same e f)
    rw [ite_eq_left fl] at e f
    obtain ⟨fx, x0, b, fy, y0⟩ := powG'_dom g
    refine .inr ⟨f, fx, x0.ne', fy, y0, b, fun _ => x0, fun c => absurd c (not_lt.2 x0.le), ?_⟩
    have := spec x y g fl
    change EnclX (F.body.evalP P0 ρ).1 (F.body.evalP P0 ρ).2.1 _
    rw [e]; exact this
  rw [ite_eq_right g, o] at e
  rw [ite_eq_right g, ofl] at f
  by_cases ht : tinyXG.evalP P0 ρ = true
  · rw [ite_eq_left ht] at e f
    obtain ⟨fx, x0, b, fy, y0, x1, small⟩ := tinyXG_dom ht
    refine .inr ⟨f, fx, x0.ne', fy, y0, b, fun _ => x0, fun c => absurd c (not_lt.2 x0.le), ?_⟩
    change EnclX (F.body.evalP P0 ρ).1 (F.body.evalP P0 ρ).2.1 _
    rw [e]; exact tinyIn_encl fx x0 fy y0 x1 small
  rw [ite_eq_right ht] at e f
  by_cases hh : (hugeG any).evalP P0 ρ = true
  · rw [ite_eq_left hh] at e f
    obtain ⟨fx, x0, fy, int, y0, b, pos, enc⟩ := huge_in hh
    refine .inr ⟨f, fx, x0, fy, y0, b, pos, fun _ => int, ?_⟩
    change EnclX (F.body.evalP P0 ρ).1 (F.body.evalP P0 ρ).2.1 _
    rw [e]; exact enc
  rw [ite_eq_right hh] at e f
  exact .inl (same e f)

variable {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)

include hT hE hE' in
private theorem powKer_spec (nf : Bool) (x y : Binary64) (g : powG'.evalP P0 (.cons y (.cons x .nil)) = true)
    (fl : (((powRed T nf).enc E nf).evalP P0 (.cons y (.cons x .nil))).2.2.1 = 0#64) :
    EnclX (((powRed T nf).enc E nf).evalP P0 (.cons y (.cons x .nil))).1
      (((powRed T nf).enc E nf).evalP P0 (.cons y (.cons x .nil))).2.1 (powR (val x) (val y)) := by
  have := Red.enc_spec nf (powRed_ok hT nf) hE hE' g fl
  rwa [powRed_X (powG'_dom g).2.1] at this

def powIn (name slowName thm : String) (C : CertifiedPowIn) (nf : Bool := false) : CertifiedPowIn where
  fn := ⟨name, front2o powG' ((powRed T nf).enc E nf) slowName C.fn.body (powOut true slowName C.fn.body)⟩
  theorem_ := thm
  sound := by
    have H := pow_cases true name slowName C.fn _ ((powRed T nf).enc_nf E nf) (powKer_spec hT hE hE' nf)
    obtain ⟨c1, c2, c3, c4⟩ := C.sound
    refine ⟨fun x y hd hF => ?_, ?_, ?_, fun x y hy => ?_⟩
    · rcases H x y with ⟨e, f⟩ | ⟨-, -, -, -, -, -, -, -, enc⟩
      · rw [e]; exact c1 x y hd (f.symm.trans hF)
      · exact enc
    · refine PowEnds.patchExact c2 nan_fin64 one_bits64 fun x y => ?_
      rcases H x y with ⟨e, -⟩ | ⟨-, fx, x0, fy, y0, b, -, int, -⟩
      · exact .inl (by rw [e])
      · exact .inr ⟨fx, x0, fy, int, fun h => h.elim (fun h => absurd h y0) (fun h => absurd h b)⟩
    · refine PowEnds.patchExact c3 nan_fin64 one_bits64 fun x y => ?_
      rcases H x y with ⟨e, -⟩ | ⟨-, fx, x0, fy, y0, b, -, int, -⟩
      · exact .inl (by rw [e])
      · exact .inr ⟨fx, x0, fy, int, fun h => h.elim (fun h => absurd h y0) (fun h => absurd h b)⟩
    · rcases H x y with ⟨-, f⟩ | ⟨f, -⟩
      · exact f.trans (c4 x y hy)
      · exact f

def powrIn (name slowName thm : String) (C : CertifiedPowrIn) (nf : Bool := false) : CertifiedPowrIn where
  fn := ⟨name, front2o powG' ((powRed T nf).enc E nf) slowName C.fn.body (powOut false slowName C.fn.body)⟩
  theorem_ := thm
  sound := by
    have H := pow_cases false name slowName C.fn _ ((powRed T nf).enc_nf E nf) (powKer_spec hT hE hE' nf)
    obtain ⟨c1, c2, c3, c4⟩ := C.sound
    refine ⟨fun x y hd hF => ?_, ?_, ?_, fun x y hy => ?_⟩
    · rcases H x y with ⟨e, f⟩ | ⟨-, -, -, -, -, -, -, -, enc⟩
      · rw [e]; exact c1 x y hd (f.symm.trans hF)
      · exact enc
    · refine PowrEnds.patchExact c2 nan_fin64 one_bits64 fun x y => ?_
      rcases H x y with ⟨e, -⟩ | ⟨-, fx, -, fy, y0, b, pos, -, -⟩
      · exact .inl (by rw [e])
      · exact .inr ⟨fx, pos rfl, fy, fun h => h.elim (fun h => absurd h y0) (fun h => absurd h b)⟩
    · refine PowrEnds.patchExact c3 nan_fin64 one_bits64 fun x y => ?_
      rcases H x y with ⟨e, -⟩ | ⟨-, fx, -, fy, y0, b, pos, -, -⟩
      · exact .inl (by rw [e])
      · exact .inr ⟨fx, pos rfl, fy, fun h => h.elim (fun h => absurd h y0) (fun h => absurd h b)⟩
    · rcases H x y with ⟨-, f⟩ | ⟨f, -⟩
      · exact f.trans (c4 x y hy)
      · exact f

/-! ## `pown` -/

/-- `[n, x]` as the two variables bound last. -/
def keep2 {α β : Ty} {Γ : List Ty} : Ren [α, β] (α :: β :: Γ) := fun v =>
  match v with
  | .zero => .zero
  | .succ .zero => .succ .zero

/-- `[lo, hi]`, or `[-hi, -lo]` where `sw` is the sign bit. -/
def signIR {Γ : List Ty} (lo hi : Exp Γ .f64) (sw : Exp Γ .u64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ite (.eq sw (.word 0#64)) lo (.neg64 hi)) (.tcons (.ite (.eq sw (.word 0#64)) hi (.neg64 lo)) .tnil)

/-- `2^53 < |n|`, and `x` finite with `|x|` not within `2^-40` of `1` (nor `0`), on `[n, |x|, …]`. -/
def hugeNG {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub (.bits64 (v# 1)) (.word 1#64)) (.word 0x7fefffffffffffff#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.isub (.bits64 (v# 1)) (.word 0x3fefffffffffe000#64)) (.word 0x3000#64))
      (.word 1#64) (.word 0#64)))
    (.ite (.ult (.word 0x40000000000000#64) (.iadd (v# 0) (.word 0x20000000000000#64)))
      (.word 0#64) (.word 1#64))) (.word 0#64)

/-- The ends of `x^n` for those, on `[n, |x|, n, x]`. -/
def hugeNIR : Exp [.u64, .f64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|n| > 2^53 and |x| not next to 1: x^n is past the range, up when |x| > 1 and n > 0") <|
  .note (.rem "or |x| < 1 and n < 0") <|
  .let_ "up" (.ult (.word 0x7fffffffffffffff#64)
    (.xor (.isub (.word 0x3ff0000000000000#64) (.bits64 (v# 1))) (v# 0)))
  (.let_ "lo" (.ite (v# 0) (.f64 0x7fefffffffffffff) (.f64 0))
  (.let_ "hi" (.ite (v# 1) (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 1))
  (.let_ "sw" (.and (.bits64 (v# 6)) (.shl (v# 3) 63))
    (signIR (v# 2) (v# 1) (v# 0)))))

/-- `pown` for `2 ≤ n` as words: the kernel `k` on `|x|` where `g` holds there and its flag is `0`, the ends of a sure
overflow or underflow for a huge `n`, else `slow`, cold. -/
def pownKer (name : String) (slow : Exp [.u64, .f64] (.tup [.f64, .f64])) (g : Exp [.u64, .f64] .bool)
    (k : Exp [.u64, .f64] (.tup [.f64, .f64, .u64])) : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The kernel on |x|; the sign of x^n, negative for x < 0 and an odd n, on the ends") <|
  .let_ "ax" (.ofBits64 (.and (.bits64 (v# 1)) (.word wMag)))
  (.let_ "m" (v# 1)
  (.ite (g.rename keep2)
    (.unpack (names := ["lo", "hi", "flag"]) (k.rename keep2)
      (.ite (.eq (v# 0) (.word 0#64))
        (.let_ "sw" (.and (.bits64 (v# 6)) (.shl (v# 5) 63)) (signIR (v# 3) (v# 2) (v# 0)))
        (.call (ps := [.f64, .u64]) (params := argNames .u64) name .cold slow (.tcons (v# 6) (.tcons (v# 5) .tnil)))))
    (.ite hugeNG hugeNIR
      (.call (ps := [.f64, .u64]) (params := argNames .u64) name .cold slow (.tcons (v# 3) (.tcons (v# 2) .tnil))))))

/-- `x^0` and `x^1` for a finite `x ≠ 0`, `slow` for the other `x`; `body` for the other `n`. -/
def pown01 (slowName : String) (slow body : Exp [.u64, .f64] (.tup [.f64, .f64])) :
    Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 2#64))
    (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word wMag)) (.word 1#64)) (.word 0x7fefffffffffffff#64))
      (.let_ "one" (.f64 0x3ff0000000000000) (.let_ "" (v# 2)
        (.let_ "v" (.ite (.eq (v# 2) (.word 0#64)) (v# 1) (v# 0)) (.tcons (v# 0) (.tcons (v# 0) .tnil)))))
      (.call (ps := [.f64, .u64]) (params := argNames .u64) slowName .cold slow (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    body

private theorem signIR_evalP {Γ : List Ty} (lo hi : Exp Γ .f64) (sw : Exp Γ .u64) (ρ : Env Γ) (neg : Bool)
    (h : sw.evalP P0 ρ = if neg then 0x8000000000000000#64 else 0#64) {v : ℝ}
    (enc : EnclX (lo.evalP P0 ρ) (hi.evalP P0 ρ) v) :
    EnclX ((signIR lo hi sw).evalP P0 ρ).1 ((signIR lo hi sw).evalP P0 ρ).2.1
      (Mathri.Pow.F64.AnyMode.NoFma.sg neg v) := by
  have e : (signIR lo hi sw).evalP P0 ρ =
      (if decide (sw.evalP P0 ρ = 0#64) then lo.evalP P0 ρ else -(hi.evalP P0 ρ : Binary64),
        if decide (sw.evalP P0 ρ = 0#64) then hi.evalP P0 ρ else -(lo.evalP P0 ρ : Binary64), ()) := rfl
  rw [e, h]
  cases neg
  · simp only [Bool.false_eq_true, ite_false, decide_true, ite_true]
    exact enc
  · have n0 : ¬ (0x8000000000000000#64 : BitVec 64) = 0#64 := by decide
    simp only [ite_true, n0, decide_false, Bool.false_eq_true, ite_false]
    exact enclX_neg enc

/-- The huge exponents of `pown`. -/
private theorem hugeN_spec {x : Binary64} {n : BitVec 64} {Γ : List Ty} (ρ : Env Γ)
    (h : (hugeNG (Γ := Γ)).evalP P0 (.cons n (.cons (Mathri.Pow.F64.AnyMode.NoFma.axV x) ρ)) = true) :
    Fin64 x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧
      EnclX (hugeNIR.evalP P0 (.cons n (.cons (Mathri.Pow.F64.AnyMode.NoFma.axV x) (.cons n (.cons x .nil))))).1
        (hugeNIR.evalP P0 (.cons n (.cons (Mathri.Pow.F64.AnyMode.NoFma.axV x) (.cons n (.cons x .nil))))).2.1
        (val x ^ n.toInt) := by
  set ax := Mathri.Pow.F64.AnyMode.NoFma.axV x with hax
  have wa : word64 ax = word64 x &&& wMag := Mathri.Pow.F64.AnyMode.NoFma.word_axV x
  have wm : (word64 ax).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [wa, word64, wMag, word64_abs_toNat]
  have words : (word64 ax - 1#64).toNat < (0x7fefffffffffffff#64).toNat ∧
      ¬ (word64 ax - 0x3fefffffffffe000#64).toNat < (0x3000#64).toNat ∧
      (0x40000000000000#64).toNat < (n + 0x20000000000000#64).toNat := by
    simp only [hugeNG, Exp.evalP, Env.get, decide_eq_true_eq] at h
    change ((if (word64 ax - 1#64).toNat < (0x7fefffffffffffff#64).toNat then 0#64 else 1#64) |||
        (if (word64 ax - 0x3fefffffffffe000#64).toNat < (0x3000#64).toNat then 1#64 else 0#64)) |||
        (if (0x40000000000000#64).toNat < (n + 0x20000000000000#64).toNat then 0#64 else 1#64) = 0#64 at h
    by_cases a : (word64 ax - 1#64).toNat < (0x7fefffffffffffff#64).toNat <;>
      by_cases b : (word64 ax - 0x3fefffffffffe000#64).toNat < (0x3000#64).toNat <;>
      by_cases c : (0x40000000000000#64).toNat < (n + 0x20000000000000#64).toNat <;>
      simp only [a, b, c, ite_true, ite_false, BitVec.or_zero, BitVec.zero_or, BitVec.or_self] at h
    all_goals first | exact ⟨a, b, c⟩ | exact absurd h (by decide)
  obtain ⟨h1, h2, h3⟩ := words
  rw [BitVec.toNat_sub, wm, show (1#64).toNat = 1 from rfl,
    show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at h1
  rw [BitVec.toNat_sub, wm, show (0x3fefffffffffe000#64).toNat = 0x3fefffffffffe000 from rfl,
    show (0x3000#64).toNat = 0x3000 from rfl] at h2
  rw [BitVec.toNat_add, show (0x40000000000000#64).toNat = 2 ^ 54 from rfl,
    show (0x20000000000000#64).toNat = 2 ^ 53 from rfl] at h3
  have hx := toNatBits_lt64 x
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have x0 : val x ≠ 0 := (val_word_sign x fx).2.2.1 (by omega)
  have n0 : n ≠ 0#64 := fun c => by
    rw [c, show (0#64).toNat = 0 from rfl] at h3
    omega
  refine ⟨fx, x0, n0, ?_⟩
  have a0 : 0 < |val x| := abs_pos.2 x0
  -- `|x|` is away from `1`, on the side of its word
  have q1 := word_cmp fx (c := 0x3fefffffffffe000) (by norm_num)
  have q2 := word_cmp fx (c := 0x3ff0000000001000) (by norm_num)
  rw [show wordAbs 0x3fefffffffffe000 = 1 - 1 / 2 ^ 40 by unfold wordAbs; norm_num] at q1
  rw [show wordAbs 0x3ff0000000001000 = 1 + 1 / 2 ^ 40 by unfold wordAbs; norm_num] at q2
  have big : 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 → 1 / 2 ^ 41 ≤ Real.logb 2 |val x| := by
    intro c
    have v : 1 + 1 / 2 ^ 40 ≤ |val x| := by
      rcases (show 0x3ff0000000001000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega).eq_or_lt with e | l
      · exact (q2.2.1 e.symm).ge
      · exact (q2.2.2 l).le
    have q : (0 : ℝ) < 1 + 1 / 2 ^ 40 := by positivity
    have m : (1 : ℝ) / 2 ^ 41 ≤ Real.log |val x| := by
      have h1 := Real.one_sub_inv_le_log_of_pos q
      refine le_trans ?_ (h1.trans (Real.log_le_log q v))
      norm_num
    have l2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith only [this]
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    refine le_trans ?_ m
    have : 1 / 2 ^ 41 * Real.log 2 ≤ 1 / 2 ^ 41 * 1 := mul_le_mul_of_nonneg_left l2 (by positivity)
    linarith only [this]
  have small : ¬ 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      Real.logb 2 |val x| ≤ -(1 / 2 ^ 41) := by
    intro c
    have v : |val x| ≤ 1 - 1 / 2 ^ 40 := by
      have : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fefffffffffe000 := by omega
      exact (q1.1 this).le
    have m : Real.log |val x| ≤ -(1 / 2 ^ 40) := by
      have h1 := Real.log_le_sub_one_of_pos a0
      linarith only [h1, v]
    have l2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith only [this]
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    refine m.trans ?_
    have : 1 / 2 ^ 41 * Real.log 2 ≤ 1 / 2 ^ 41 * 1 := mul_le_mul_of_nonneg_left l2 (by positivity)
    linarith only [this]
  -- `n` is past `±2^53`, on the side of its top bit
  have nn := n.toInt_eq_toNat_cond
  have nlt := n.isLt
  have pos : n.toNat < 2 ^ 63 → (2 : ℝ) ^ 53 ≤ (n.toInt : ℝ) := fun c => by
    have : (2 : ℤ) ^ 53 ≤ n.toInt := by rw [nn, ite_eq_left (by omega)]; omega
    exact_mod_cast this
  have neg : ¬ n.toNat < 2 ^ 63 → (n.toInt : ℝ) ≤ -2 ^ 53 := fun c => by
    have : n.toInt ≤ -(2 : ℤ) ^ 53 := by rw [nn, ite_eq_right (by omega)]; omega
    exact_mod_cast this
  obtain ⟨u, hu⟩ : ∃ u : Bool, u = decide ((0x7fffffffffffffff#64).toNat <
      ((0x3ff0000000000000#64 - word64 ax) ^^^ n).toNat) := ⟨_, rfl⟩
  have U : u = true ↔ (0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 ↔ n.toNat < 2 ^ 63) := by
    rw [hu, decide_eq_true_eq, ← wm]
    exact Mathri.Pow.F64.AnyMode.NoFma.farUp_word n (by rw [wm]; exact Nat.mod_lt _ (by norm_num))
  have e : hugeNIR.evalP P0 (.cons n (.cons ax (.cons n (.cons x .nil)))) =
      (signIR (Γ := [.u64, .f64, .f64, .bool, .u64, .f64, .u64, .f64]) (v# 2) (v# 1) (v# 0)).evalP P0
        (.cons (t := .u64) (word64 x &&& (n <<< 63))
          (.cons (t := .f64) (if u then d64 0x7ff0000000000000 else d64 1)
          (.cons (t := .f64) (if u then d64 0x7fefffffffffffff else d64 0)
          (.cons (t := .bool) u (.cons (t := .u64) n (.cons ax (.cons (t := .u64) n (.cons x .nil)))))))) := by
    simp only [hugeNIR, Exp.evalP, Env.get, hu, word64, d64, BitVec.reduceToNat]
  rw [e, Mathri.Pow.F64.AnyMode.NoFma.zpow_sign fx x0 n]
  have eX : |val x| ^ n.toInt = (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 |val x|) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) a0, Real.rpow_intCast]
  have enc : EnclX (Mathri.Pow.F64.AnyMode.bigV false u).1 (Mathri.Pow.F64.AnyMode.bigV false u).2
      (|val x| ^ n.toInt) := by
    rw [eX]
    have P : ∀ {a b : ℝ}, 2 ^ 53 ≤ a → 1 / 2 ^ 41 ≤ b → 1076 ≤ a * b := fun ha hb =>
      le_trans (by norm_num) (mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha))
    refine Mathri.Pow.F64.AnyMode.big_encl false (fun c => ?_) (fun c => ?_)
    · have c := U.1 c
      by_cases d : n.toNat < 2 ^ 63
      · exact P (pos d) (big (c.2 d))
      · have := P (show (2 : ℝ) ^ 53 ≤ -(n.toInt : ℝ) by linarith only [neg d])
          (show (1 : ℝ) / 2 ^ 41 ≤ -Real.logb 2 |val x| by linarith only [small fun h => d (c.1 h)])
        linarith only [this]
    · have c : ¬ (0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 ↔ n.toNat < 2 ^ 63) :=
        fun d => by rw [U.2 d] at c; exact Bool.noConfusion c
      by_cases d : n.toNat < 2 ^ 63
      · have := P (pos d) (show (1 : ℝ) / 2 ^ 41 ≤ -Real.logb 2 |val x| by
          linarith only [small fun h => c ⟨fun _ => d, fun _ => h⟩])
        linarith only [this]
      · have := P (show (2 : ℝ) ^ 53 ≤ -(n.toInt : ℝ) by linarith only [neg d])
          (big (by_contra fun h => c ⟨fun g => absurd g h, fun g => absurd g d⟩))
        linarith only [this]
  have bu : Mathri.Pow.F64.AnyMode.bigV false u = (if u then d64 0x7fefffffffffffff else d64 0,
      if u then d64 0x7ff0000000000000 else d64 1) := by cases u <;> rfl
  rw [bu] at enc
  exact signIR_evalP _ _ _ _ (Mathri.Pow.F64.AnyMode.NoFma.negN x n) (by exact Mathri.Pow.F64.AnyMode.NoFma.sw_eq x n) enc

/-- The environment of `pownKer` under its two `let`s. -/
private abbrev under (x : Binary64) (n : BitVec 64) : Env [.u64, .f64, .u64, .f64] :=
  .cons n (.cons (Mathri.Pow.F64.AnyMode.NoFma.axV x) (.cons n (.cons x .nil)))

private theorem pownKer_evalP (name : String) (slow : Exp [.u64, .f64] (.tup [.f64, .f64]))
    (g : Exp [.u64, .f64] .bool) (k : Exp [.u64, .f64] (.tup [.f64, .f64, .u64])) (x : Binary64) (n : BitVec 64) :
    (pownKer name slow g k).evalP P0 (.cons n (.cons x .nil)) =
      if (g.rename (keep2 (Γ := [.u64, .f64]))).evalP P0 (under x n) = true then
        let r := (k.rename (keep2 (Γ := [.u64, .f64]))).evalP P0 (under x n)
        if r.2.2.1 = 0#64 then
          (signIR (Γ := [.u64, .u64, .f64, .f64, .u64, .f64, .u64, .f64]) (v# 3) (v# 2) (v# 0)).evalP P0
            (.cons (t := .u64) (word64 x &&& (n <<< 63)) (.cons (t := .u64) r.2.2.1
              (.cons (t := .f64) r.2.1 (.cons (t := .f64) r.1 (under x n)))))
        else slow.evalP P0 (.cons n (.cons x .nil))
      else if (hugeNG (Γ := [.u64, .f64])).evalP P0 (under x n) = true then hugeNIR.evalP P0 (under x n)
      else slow.evalP P0 (.cons n (.cons x .nil)) := by
  change (if (g.rename (keep2 (Γ := [.u64, .f64]))).evalP P0 (under x n) = true then _ else _) = _
  split
  · simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq]
    rfl
  · rfl

private theorem pownKer_failsP (name : String) (slow : Exp [.u64, .f64] (.tup [.f64, .f64]))
    (g : Exp [.u64, .f64] .bool) (k : Exp [.u64, .f64] (.tup [.f64, .f64, .u64])) (x : Binary64) (n : BitVec 64)
    (fg : (g.rename (keep2 (Γ := [.u64, .f64]))).failsP P0 (under x n) = false)
    (fk : (k.rename (keep2 (Γ := [.u64, .f64]))).failsP P0 (under x n) = false)
    (fh : (hugeNG (Γ := [.u64, .f64])).failsP P0 (under x n) = false)
    (fi : hugeNIR.failsP P0 (under x n) = false) :
    (pownKer name slow g k).failsP P0 (.cons n (.cons x .nil)) =
      if (g.rename (keep2 (Γ := [.u64, .f64]))).evalP P0 (under x n) = true then
        if ((k.rename (keep2 (Γ := [.u64, .f64]))).evalP P0 (under x n)).2.2.1 = 0#64 then false
        else slow.failsP P0 (.cons n (.cons x .nil))
      else if (hugeNG (Γ := [.u64, .f64])).evalP P0 (under x n) = true then false
      else slow.failsP P0 (.cons n (.cons x .nil)) := by
  have m : (pownKer name slow g k).failsP P0 (.cons n (.cons x .nil)) =
      (.ite (g.rename keep2)
        (.unpack (names := ["lo", "hi", "flag"]) (k.rename keep2)
          (.ite (.eq (v# 0) (.word 0#64))
            (.let_ "sw" (.and (.bits64 (v# 6)) (.shl (v# 5) 63)) (signIR (v# 3) (v# 2) (v# 0)))
            (.call (ps := [.f64, .u64]) (params := argNames .u64) name .cold slow (.tcons (v# 6) (.tcons (v# 5) .tnil)))))
        (.ite hugeNG hugeNIR (.call (ps := [.f64, .u64]) (params := argNames .u64) name .cold slow
          (.tcons (v# 3) (.tcons (v# 2) .tnil)))) : Exp [.u64, .f64, .u64, .f64] _).failsP P0 (under x n) := by
    change (false || (false || _)) = _
    rw [Bool.false_or, Bool.false_or]
    rfl
  rw [m, Exp.failsP, Exp.failsP, Exp.failsP, fg, fk, fh, fi]
  simp only [Bool.false_or, Exp.evalP, Env.get, Env.pushT, List.reverseAux, signIR, Exp.failsP, Bool.or_false,
    decide_eq_true_eq, ite_self]

/-- What `pownKer` does: `C`'s ends, or ends of `x^n` for `n ≠ 0`. -/
private theorem ker_cases (slowName : String) (C : Fn2NDI) (k : Exp [.u64, .f64] (.tup [.f64, .f64, .u64]))
    (hk : k.hasFail = false)
    (spec : ∀ (a : Binary64) (n : BitVec 64), pownG'.evalP P0 (.cons n (.cons a .nil)) = true →
      (k.evalP P0 (.cons n (.cons a .nil))).2.2.1 = 0#64 →
      EnclX (k.evalP P0 (.cons n (.cons a .nil))).1 (k.evalP P0 (.cons n (.cons a .nil))).2.1
        (val a ^ n.toInt))
    (x : Binary64) (n : BitVec 64) :
    let F := pownKer slowName C.body pownG' k
    let ρ : Env [.u64, .f64] := .cons n (.cons x .nil)
    (F.evalP P0 ρ = C.body.evalP P0 ρ ∧ F.failsP P0 ρ = C.body.failsP P0 ρ) ∨
      (F.failsP P0 ρ = false ∧ Fin64 x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧
        EnclX (F.evalP P0 ρ).1 (F.evalP P0 ρ).2.1 (val x ^ n.toInt)) := by
  intro F ρ
  set ax := Mathri.Pow.F64.AnyMode.NoFma.axV x with hax
  set σ : Env [.u64, .f64, .u64, .f64] := .cons n (.cons ax (.cons n (.cons x .nil))) with hσ
  set τ : Env [.u64, .f64] := .cons n (.cons ax .nil) with hτ
  have agree : Ren.Agree (keep2 (α := .u64) (β := .f64) (Γ := [.u64, .f64])) τ σ := by
    intro t v
    cases v with
    | zero => rfl
    | succ v =>
      cases v with
      | zero => rfl
      | succ v => nomatch v
  have eg : (pownG'.rename (keep2 (Γ := [.u64, .f64]))).evalP P0 σ = pownG'.evalP P0 τ :=
    Exp.rename_evalP P0 _ _ τ σ agree
  have ek : (k.rename (keep2 (Γ := [.u64, .f64]))).evalP P0 σ = k.evalP P0 τ :=
    Exp.rename_evalP P0 _ _ τ σ agree
  have fg : (pownG'.rename (keep2 (Γ := [.u64, .f64]))).failsP P0 σ = false :=
    Exp.failsP_of_hasFail P0 _ (by rw [Exp.rename_hasFail]; rfl) σ
  have fk : (k.rename (keep2 (Γ := [.u64, .f64]))).failsP P0 σ = false :=
    Exp.failsP_of_hasFail P0 _ (by rw [Exp.rename_hasFail]; exact hk) σ
  have fh : (hugeNG (Γ := [.u64, .f64])).failsP P0 σ = false := Exp.failsP_of_hasFail P0 _ rfl σ
  have fi : hugeNIR.failsP P0 σ = false := Exp.failsP_of_hasFail P0 _ rfl σ
  have e : F.evalP P0 ρ =
      if pownG'.evalP P0 τ = true then
        if (k.evalP P0 τ).2.2.1 = 0#64 then
          (signIR (Γ := [.u64, .u64, .f64, .f64, .u64, .f64, .u64, .f64]) (v# 3) (v# 2) (v# 0)).evalP P0
            (.cons (t := .u64) (word64 x &&& (n <<< 63)) (.cons (t := .u64) (k.evalP P0 τ).2.2.1
              (.cons (t := .f64) (k.evalP P0 τ).2.1 (.cons (t := .f64) (k.evalP P0 τ).1 σ))))
        else C.body.evalP P0 ρ
      else if (hugeNG (Γ := [.u64, .f64])).evalP P0 σ = true then hugeNIR.evalP P0 σ else C.body.evalP P0 ρ := by
    rw [← eg, ← ek]
    exact pownKer_evalP slowName C.body pownG' k x n
  have f : F.failsP P0 ρ =
      if pownG'.evalP P0 τ = true then
        if (k.evalP P0 τ).2.2.1 = 0#64 then false else C.body.failsP P0 ρ
      else if (hugeNG (Γ := [.u64, .f64])).evalP P0 σ = true then false else C.body.failsP P0 ρ := by
    rw [← eg, ← ek]
    exact pownKer_failsP slowName C.body pownG' k x n fg fk fh fi
  by_cases g : pownG'.evalP P0 τ = true
  · rw [ite_eq_left g] at e f
    by_cases fl : (k.evalP P0 τ).2.2.1 = 0#64
    swap
    · rw [ite_eq_right fl] at e f; exact .inl ⟨e, f⟩
    rw [ite_eq_left fl] at e f
    obtain ⟨fa, a0, n0⟩ := pownG'_dom g
    have fx : Fin64 x := by
      rw [hax, Mathri.Pow.F64.AnyMode.NoFma.axV_eq] at fa
      unfold Fin64 ExecFloat.Binary.isFinite at fa ⊢
      rwa [ExecFloat.Binary.toModel_abs, Model.isFinite_abs] at fa
    have va : val ax = |val x| := by rw [hax, Mathri.Pow.F64.AnyMode.NoFma.axV_eq]; exact val_abs fx
    have x0 : val x ≠ 0 := fun c => by rw [va, c, abs_zero] at a0; exact lt_irrefl _ a0
    refine .inr ⟨f, fx, x0, n0, ?_⟩
    have enc := spec ax n g fl
    rw [va] at enc
    rw [e, Mathri.Pow.F64.AnyMode.NoFma.zpow_sign fx x0 n]
    exact signIR_evalP _ _ _ _ (Mathri.Pow.F64.AnyMode.NoFma.negN x n) (by exact Mathri.Pow.F64.AnyMode.NoFma.sw_eq x n) enc
  rw [ite_eq_right g] at e f
  by_cases hh : (hugeNG (Γ := [.u64, .f64])).evalP P0 σ = true
  · rw [ite_eq_left hh] at e f
    obtain ⟨fx, x0, n0, enc⟩ := hugeN_spec _ hh
    exact .inr ⟨f, fx, x0, n0, by rw [e]; exact enc⟩
  rw [ite_eq_right hh] at e f
  exact .inl ⟨e, f⟩

private theorem pown01_eval (slowName : String) (slow body : Exp [.u64, .f64] (.tup [.f64, .f64])) (x : Binary64)
    (n : BitVec 64) : (pown01 slowName slow body).evalP P0 (.cons n (.cons x .nil)) =
      if n.toNat < 2 then
        if ((word64 x &&& wMag) - 1#64).toNat < 0x7fefffffffffffff then
          (if n = 0#64 then d64 0x3ff0000000000000 else x, if n = 0#64 then d64 0x3ff0000000000000 else x, ())
        else slow.evalP P0 (.cons n (.cons x .nil))
      else body.evalP P0 (.cons n (.cons x .nil)) := by
  simp only [pown01, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

private theorem pown01_fails (slowName : String) (slow body : Exp [.u64, .f64] (.tup [.f64, .f64])) (x : Binary64)
    (n : BitVec 64) : (pown01 slowName slow body).failsP P0 (.cons n (.cons x .nil)) =
      if n.toNat < 2 then
        if ((word64 x &&& wMag) - 1#64).toNat < 0x7fefffffffffffff then false
        else slow.failsP P0 (.cons n (.cons x .nil))
      else body.failsP P0 (.cons n (.cons x .nil)) := by
  simp only [pown01, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq,
    Bool.false_or, Bool.or_false, ite_self]
  rfl

include hT hE hE' in
private theorem pownKer_spec (nf : Bool) (a : Binary64) (n : BitVec 64)
    (g : pownG'.evalP P0 (.cons n (.cons a .nil)) = true)
    (fl : (((pownRed T nf).enc E nf).evalP P0 (.cons n (.cons a .nil))).2.2.1 = 0#64) :
    EnclX (((pownRed T nf).enc E nf).evalP P0 (.cons n (.cons a .nil))).1
      (((pownRed T nf).enc E nf).evalP P0 (.cons n (.cons a .nil))).2.1 (val a ^ n.toInt) := by
  have := Red.enc_spec nf (pownRed_ok hT nf) hE hE' g fl
  rwa [pownRed_X (pownG'_dom g).2.1] at this

def pownIn (name slowName thm : String) (C : CertifiedPownIn) (nf : Bool := false) : CertifiedPownIn where
  fn := ⟨name, pown01 slowName C.fn.body (pownKer slowName C.fn.body pownG' ((pownRed T nf).enc E nf))⟩
  theorem_ := thm
  sound := by
    have one : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
      have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; norm_num⟩
    have cases : ∀ x n, let F : Fn2NDI := ⟨name, pown01 slowName C.fn.body
          (pownKer slowName C.fn.body pownG' ((pownRed T nf).enc E nf))⟩
        (F.run x n = C.fn.run x n ∧ F.fails x n = C.fn.fails x n) ∨
          (F.fails x n = false ∧ Fin64 x ∧ val x ≠ 0 ∧
            (n = 0#64 → F.run x n = (d64 0x3ff0000000000000, d64 0x3ff0000000000000)) ∧
            EnclX (F.run x n).1 (F.run x n).2 (val x ^ n.toInt)) := by
      intro x n F
      have same : F.body.evalP P0 (.cons n (.cons x .nil)) = C.fn.body.evalP P0 (.cons n (.cons x .nil)) →
          F.body.failsP P0 (.cons n (.cons x .nil)) = C.fn.body.failsP P0 (.cons n (.cons x .nil)) →
          F.run x n = C.fn.run x n ∧ F.fails x n = C.fn.fails x n := fun a b =>
        ⟨congrArg (fun r : Binary64 × Binary64 × Unit => (r.1, r.2.1)) a, b⟩
      have e : F.body.evalP P0 (.cons n (.cons x .nil)) = _ := pown01_eval slowName C.fn.body _ x n
      have f : F.body.failsP P0 (.cons n (.cons x .nil)) = _ := pown01_fails slowName C.fn.body _ x n
      have run : F.run x n = ((F.body.evalP P0 (.cons n (.cons x .nil))).1,
        (F.body.evalP P0 (.cons n (.cons x .nil))).2.1) := rfl
      have fls : F.fails x n = F.body.failsP P0 (.cons n (.cons x .nil)) := rfl
      by_cases h1 : n.toNat < 2
      · rw [ite_eq_left h1] at e f
        by_cases h2 : ((word64 x &&& wMag) - 1#64).toNat < 0x7fefffffffffffff
        swap
        · rw [ite_eq_right h2] at e f; exact .inl (same e f)
        rw [ite_eq_left h2] at e f
        have w : (word64 x &&& wMag).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
          rw [word64, wMag, word64_abs_toNat]
        rw [BitVec.toNat_sub, w, show (1#64).toNat = 1 from rfl] at h2
        have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
        have x0 : val x ≠ 0 := (val_word_sign x fx).2.2.1 (by omega)
        refine .inr ⟨fls.trans f, fx, x0, fun h => ?_, ?_⟩
        · rw [run, e, ite_eq_left h]
        rw [run, e]
        dsimp only
        rcases (by omega : n.toNat = 0 ∨ n.toNat = 1) with h | h
        · have h : n = 0#64 := BitVec.eq_of_toNat_eq h
          rw [ite_eq_left h, h, show (0#64).toInt = 0 from rfl, zpow_zero]
          have := enclX_self one.1
          rwa [one.2] at this
        · have h : n = 1#64 := BitVec.eq_of_toNat_eq h
          rw [ite_eq_right (by rw [h]; decide), h, show (1#64).toInt = 1 from rfl, zpow_one]
          exact enclX_self fx
      rw [ite_eq_right h1] at e f
      rcases ker_cases slowName C.fn _ ((pownRed T nf).enc_nf E nf) (pownKer_spec hT hE hE' nf) x n with
        ⟨a, b⟩ | ⟨a, fx, x0, n0, enc⟩
      · exact .inl (same (e.trans a) (f.trans b))
      · refine .inr ⟨fls.trans (f.trans a), fx, x0, fun h => absurd h n0, ?_⟩
        rw [run, e]
        exact enc
    obtain ⟨c1, c2, c3, c4⟩ := C.sound
    refine ⟨fun x n fx hx hF => ?_, ?_, ?_, fun x n hn => ?_⟩
    · rcases cases x n with ⟨e, f⟩ | ⟨-, -, -, -, enc⟩
      · rw [e]; exact c1 x n fx hx (f.symm.trans hF)
      · exact enc
    · refine PownEnds.patchExact c2 nan_fin64 fun x n => ?_
      rcases cases x n with ⟨e, -⟩ | ⟨-, fx, x0, z, -⟩
      · exact .inl (by rw [e])
      · exact .inr ⟨fx, x0, fun h => by rw [z h]; rfl⟩
    · refine PownEnds.patchExact c3 nan_fin64 fun x n => ?_
      rcases cases x n with ⟨e, -⟩ | ⟨-, fx, x0, z, -⟩
      · exact .inl (by rw [e])
      · exact .inr ⟨fx, x0, fun h => by rw [z h]; rfl⟩
    · rcases cases x n with ⟨-, f⟩ | ⟨f, -⟩
      · exact f.trans (c4 x n hn)
      · exact f

end Mathri.Pow.F64.IN
