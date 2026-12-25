/-
The binary64 `erf` within `2^4` ulp, with FMA or without (docs/erf.md): the scheme of degree 7 of `mathri_erff_cr`
(`Mathri.Erf.estIR`) on 96 rows for `|x|`.

    2^-30 ≤ |x| < 95.5/16:   j/16 the cell nearest to |x|,  h = |x| - j/16 (`Mathri.Erf.row_red`)
                             y = Σ T[8j + n]·hⁿ, n = 0 … 7, within 2^-50 of erf |x|, relative
                             y with the sign of x
    elsewhere                `Mathri.Erf.erfTail`

`erfP4Fn_spec`: `ErfSpec64 _ 4` from the checks of a table (`ErfP4OK`), with no axiom.
-/
module

public import Mathri.Erf.F32.CR.Estrin.Fn
public import Mathri.Erf.F32.CR.Estrin.Row0
public import Mathri.Erf.F32.CellEst
public import Mathri.Erf.F64.Row.Head
public import Mathri.Erf.F64.Row.Tail
import Mathri.Erf.F64.Row.Spec
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Numerics

/-- The check of the cell `j`: `erf` around `j/16`, and the error on the pieces. -/
def estRowOK (T : List (BitVec 64)) (j : ℕ) (C : CellC) : Bool :=
  tayOK (j / 16) (1 / 32) 13 80 C.S (1 / 2 ^ 66) &&
    cellOK 0 1 erfB (fun a _ => (Enclosure.erf (j / 16 + a) 80).lo) (rowOf T (BitVec.ofNat 32 j)) C
      (1 / 2 ^ 66) (1 / 32)

/-- The checks of a table. -/
structure ErfP4OK (T : List (BitVec 64)) : Prop where
  cells : ∀ j : ℕ, 1 ≤ j → j < 96 → ∃ C, estRowOK T j C = true
  zero : ∃ w1 w3 w5 w7 N n m, rowOf T 0#32 = [wNZ, w1, wNT, w3, wNZ, w5, wNT, w7] ∧
    row0OK w1 w3 w5 w7 N n m = true

/-! ## The program -/

/-- The kernel on `a = |x|`. -/
def erfP4K (f : Bool) (T : List (BitVec 64)) (a : Binary64) : Binary64 := Tr.est8.fltF f (rwZ a) (rowOf T (rwJ a))

/-- The model. -/
def erfP4F (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < erN then a64Sgn (erfP4K f T (f64w (absW x).toNat)) x
  else erfTail x

/-- The program. -/
def erfP4Fn (f : Bool) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name,
    .note (.rem "ux = bits of x, ax = bits of |x|. 2^-30 <= |x| < 95.5/16: the rows of the table.") <|
    .let_ "ux" (.bits64 (v# 0)) <|
    .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
    -- [ax, ux, x]
    .ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 erLo))) (.word (BitVec.ofNat 64 erN))) true)
      (.let_ "a" (.ofBits64 (v# 0)) <|
       .note (.rem
          "S = a + 1.5*2^48 holds 16*a, rounded, in its low bits: the cell j; h = a - j/16, exact.") <|
       .let_ "S" (.add64 (v# 0) (.f64 rwM)) <|
       .let_ "j" (.trunc (.bits64 (v# 0))) <|
       .let_ "h" (.sub64 (v# 2) (.sub64 (v# 1) (.f64 rwM))) <|
       -- [h, j, s, a, ax, ux, x]
       .let_ "y" (estIR f T) (rowSgnIR .zero (v# 6)))
      erfTailIR⟩

theorem erfP4Fn_run (f : Bool) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (erfP4Fn f T name).run x = erfP4F f T x := by
  change (Exp.note _ (Exp.let_ _ _ _)).evalP rwPool (Env.cons (t := .f64) x .nil) = _
  rw [note_eval, let_eval, let_eval]
  refine ite_eval (P := (absW x - BitVec.ofNat 64 erLo).toNat < erN) rfl ?_ (erfTailIR_eval x)
  rw [let_eval, note_eval, let_eval, let_eval, let_eval, let_eval]
  refine (rowSgnIR_eval _ rfl).trans ?_
  exact congrArg (a64Sgn · x) (estIR_evalP f T rwPool _ _ _)

/-! ## The spec -/

private theorem erfB_val : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring

/-- **The kernel**: relative accuracy `2^-50`. -/
theorem erfP4K_spec (f : Bool) {T : List (BitVec 64)} (h : ErfP4OK T) {a : Binary64} (fa : Fin64 a)
    (a0 : 1 / 2 ^ 30 ≤ val a) (a1 : val a < 191 / 32) :
    Fin64 (erfP4K f T a) ∧ |val (erfP4K f T a) - erf (val a)| ≤ 1 / 2 ^ 50 * |erf (val a)| := by
  have a0' : 0 ≤ val a := le_trans (by positivity) a0
  obtain ⟨j, hj, hJ, hd, fz, vz⟩ := row_red fa a0' (by linarith only [a1])
  have hj96 : j < 96 := by
    have h1 := (abs_le.1 hd).1
    have : (j : ℝ) < 96 := by linarith only [h1, a1]
    exact_mod_cast this
  unfold erfP4K
  rw [hJ, ← erfB_val]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · obtain ⟨w1, w3, w5, w7, N, n, m, hr, hok⟩ := h.zero
    have ez : val (rwZ a) = val a := by rw [vz]; simp
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hr, ← ez]
    refine row0_spec f hok fz ?_ (by rw [vz]; exact hd)
    rw [ez, abs_of_nonneg a0']
    exact le_trans (by norm_num) a0
  · obtain ⟨C, hS⟩ := h.cells j hj1 hj96
    obtain ⟨hS1, hS2⟩ := Bool.and_eq_true_iff.1 hS
    obtain ⟨yf, a', b, ha, -, hy⟩ := cellOK_spec f hS1 hS2 fz (by rw [vz]; push_cast; exact hd)
    have e : (((j : ℚ) / 16 : ℚ) : ℝ) + val (rwZ a) = val a := by rw [vz]; push_cast; ring
    have hl : ((Enclosure.erf ((j : ℚ) / 16 + a') 80).lo : ℝ) ≤ |erf (val a)| := by
      have h1 := ((Enclosure.converges_erf ((j : ℚ) / 16 + a')).contains 80).1
      refine h1.trans ((strictMono_erf.monotone ?_).trans (le_abs_self _))
      rw [← e]; push_cast; linarith only [ha]
    rw [e] at hy
    refine ⟨yf, ?_⟩
    push_cast at hy
    rw [zero_add, one_mul] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left hl erfB_pos.le)

/-- **The program** keeps `2^4` ulp. -/
theorem erfP4Fn_spec (f : Bool) {T : List (BitVec 64)} (h : ErfP4OK T) (name : String) :
    ErfSpec64 (erfP4Fn f T name).run 4 := by
  rw [show (erfP4Fn f T name).run = erfP4F f T from funext (erfP4Fn_run f T name)]
  refine erfSpec64_tail (fun x hr => ite_eq_right hr) fun x hr => ?_
  obtain ⟨hx, fa, va, a0, a1⟩ := row_range (lo := erLo) (hi := 0x4017e00000000000)
    (by unfold erLo; norm_num) (by unfold erLo; norm_num) (by norm_num) hr
  rw [show wordAbs erLo = 1 / 2 ^ 30 by unfold wordAbs erLo; norm_num] at a0
  rw [show wordAbs 0x4017e00000000000 = 191 / 32 by unfold wordAbs; norm_num] at a1
  unfold erfP4F
  rw [ite_eq_left hr]
  obtain ⟨k1, k2⟩ := erfP4K_spec f h fa (by rw [va]; exact a0) (by rw [va]; exact a1)
  rw [va] at k2
  exact ⟨hx, sgn_erf hx k1 (to_ulp64 (p := 4) (by norm_num) (by norm_num) k2)⟩

end Mathri.Erf
