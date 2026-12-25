/-
The binary32 interval programs on the rows of `Mathri.Atan2.Row`: the kernel `kerPIR` with a
polynomial of degree 3 and the neighbour test of `Mathri.F32.nbrF32` on its value (`rowInFn32`). The
test rejects about one input in a million; those and the ones outside the rows take the slow path. The
fast path needs no axiom (`rowInFn32_cases`).
-/
module

public import Mathri.Atan2.Row.Shell32W
public import Mathri.Atan2.Row.PolyFn
public import Mathri.Atan2.ColdIn
public import Mathri.Atan2.Row.NearOne
public import Mathri.F32.NbrIR
import Mathri.F32.Directed
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (ofW nbrF32IR nbrF32IR_eval nbrSel32 nbrF32 nbrOK32 nbr_enclX32)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- `24·2^52 + 2^32`. -/
def wN32 : BitVec 64 := 0x0180000100000000#64

/-- The word below `2^-124`: from there down the slow path takes the kernel's value, whose ends may be
subnormal. -/
def wLo32 : BitVec 64 := 0x382fffffffffffff#64

private theorem lo32_spec {v : Binary64} (fv : Fin64 v) (h : wLo32.toNat < (absW v).toNat) :
    (2 : ℝ) ^ (-125 : ℤ) ≤ |val v| := by
  rw [sp64_absW] at h
  have h' : 0x382fffffffffffff < ExecFloat.Binary.toNatBits v % 2 ^ 63 := h
  rw [val_word fv (by omega), abs_mul,
    show |(if ExecFloat.Binary.toNatBits v < 2 ^ 63 then (1 : ℝ) else -1)| = 1 by split_ifs <;> simp, one_mul]
  exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    (wordAbs_bounds _).1) (le_abs_self _)

/-- Where the neighbour test fails, on `[hi, lo, w, v, …]`: `slow`, after the ends next to `1/2` and next
below `1` with `cl`. -/
def altIR (cl : Bool) (slow : Exp (.f32 :: .f32 :: .f64 :: .f64 :: Ctx32) (.tup [.f32, .f32])) :
    Exp (.f32 :: .f32 :: .f64 :: .f64 :: Ctx32) (.tup [.f32, .f32]) :=
  if cl then nearIR wNear1 0x3f800000#32 (.succ (.succ (.succ .zero)))
    (nearIR wNear2 0x3f000000#32 (.succ (.succ (.succ .zero)))
      (nearIR wNear3 0x3f000001#32 (.succ (.succ (.succ .zero))) slow))
  else slow

/-- What it gives. -/
def altF (cl : Bool) (v : Binary64) (z : Binary32 × Binary32) : Binary32 × Binary32 :=
  if cl then (if NearW wNear1 v then nearEnds 0x3f800000#32 v
    else if NearW wNear2 v then nearEnds 0x3f000000#32 v
    else if NearW wNear3 v then nearEnds 0x3f000001#32 v else z)
  else z

private theorem altIR_eval (cl : Bool)
    {slow : Exp (.f32 :: .f32 :: .f64 :: .f64 :: Ctx32) (.tup [.f32, .f32])} (a b : Binary32)
    (c v : Binary64) (ρ : Env Ctx32) {z : Binary32 × Binary32}
    (hz : slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b (.cons c (.cons v ρ)))) =
      (z.1, z.2, ())) :
    (altIR cl slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b (.cons c (.cons v ρ)))) =
      ((altF cl v z).1, (altF cl v z).2, ()) := by
  cases cl
  · exact hz
  · let ρ' : Env (.f32 :: .f32 :: .f64 :: .f64 :: Ctx32) := .cons a (.cons b (.cons c (.cons v ρ)))
    have h2 := nearIR_eval wNear2 0x3f000000#32 (.succ (.succ (.succ .zero))) ρ'
      (nearIR_eval wNear3 0x3f000001#32 (.succ (.succ (.succ .zero))) ρ' hz)
    have h1 := nearIR_eval wNear1 0x3f800000#32 (.succ (.succ (.succ .zero))) ρ' h2
    unfold altIR altF
    simp only [↓reduceIte]
    exact h1

/-- The program: `pe` the polynomial, `slow` the other program, a cold function `cold`; `cl` clamps the
quotients next to a constant (`Moved`). -/
def rowInFn32 (K : Tab) (cl : Bool) (pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) (slow : Fn2I)
    (cold name : String) : Fn2I :=
  ⟨name, rowIR32W K cl
    (.let_ "v" (kerPIR pe) (.ite (.expect (.ult (.word wLo32) (.and (.bits64 (v# 0))
        (.word 0x7fffffffffffffff#64))) true)
      (nbrF32IR wN32 .zero (altIR cl (cold2I slow cold (v# 20) (v# 19)))) (cold2I slow cold (v# 17) (v# 16))))
    (cold2I slow cold)⟩

private theorem tail_eval {nm : String} (pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64)
    (A B : Exp (.f64 :: Ctx32) (.tup [.f32, .f32])) (ρ : Env Ctx32)
    (h : wLo32.toNat < (absW ((kerPIR pe).eval ρ)).toNat) :
    (Exp.let_ nm (kerPIR pe) (.ite (.expect (.ult (.word wLo32) (.and (.bits64 (v# 0))
        (.word 0x7fffffffffffffff#64))) true) A B)).eval ρ = A.eval (.cons ((kerPIR pe).eval ρ) ρ) := by
  unfold Exp.eval at h ⊢
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact ite_eq_left h

private theorem tail_eval' {nm : String} (pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64)
    (A B : Exp (.f64 :: Ctx32) (.tup [.f32, .f32])) (ρ : Env Ctx32)
    (h : ¬ wLo32.toNat < (absW ((kerPIR pe).eval ρ)).toNat) :
    (Exp.let_ nm (kerPIR pe) (.ite (.expect (.ult (.word wLo32) (.and (.bits64 (v# 0))
        (.word 0x7fffffffffffffff#64))) true) A B)).eval ρ = B.eval (.cons ((kerPIR pe).eval ρ) ρ) := by
  unfold Exp.eval at h ⊢
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact ite_eq_right h

/-- **The program** runs the slow path or gives a strict enclosure of `κ·atan2` on the moved
operands. -/
theorem rowInFn32_moved {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {pf : Binary64 → Binary64}
    (he : PolyFnOK pe pf) {E₀ E₁ : ℝ} (hp : PolyP κ (fun h => pf (h * h)) E₀ E₁) (h00 : 0 ≤ E₀)
    (h01 : E₀ ≤ 1 / 8) (h10 : 0 ≤ E₁) (h11 : E₁ ≤ 1 / 8)
    (hB0 : 1.002 * E₀ + 2.1 / 2 ^ 53 ≤ 64 / 2 ^ 53) (hB1 : 0.137 * E₁ + 6.8 / 2 ^ 53 ≤ 64 / 2 ^ 53)
    (cl : Bool) (slow : Fn2I) (cold name : String) (y x : Binary32) :
    (rowInFn32 K cl pe slow cold name).run y x = slow.run y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ ∃ y' x' : Binary32,
        Moved cl (F32.val y) (F32.val x) (F32.val y') (F32.val x') ∧
        F32.EnclX ((rowInFn32 K cl pe slow cold name).run y x).1
          ((rowInFn32 K cl pe slow cold name).run y x).2 (κ * atan2R (F32.val y') (F32.val x'))) := by
  rcases rowIR32W_moved hK hz hT hO cl
    (.let_ "v" (kerPIR pe) (.ite (.expect (.ult (.word wLo32) (.and (.bits64 (v# 0))
        (.word 0x7fffffffffffffff#64))) true)
      (nbrF32IR wN32 .zero (altIR cl (cold2I slow cold (v# 20) (v# 19)))) (cold2I slow cold (v# 17) (v# 16))))
    (cold2I slow cold)
    (f := fun y x => ((slow.run y x).1, (slow.run y x).2, ())) (fun a b ρ => cold2I_eval slow cold a b ρ)
    y x with h | ⟨fy, fx, y0, x0, y', x', hm, H, A₀, C₀, i, j, h, l, ax, ay, ux, uy, inv, A, e⟩
  · refine .inl ?_
    unfold Fn2I.run
    rw [show (rowInFn32 K cl pe slow cold name).body.eval (.cons x (.cons y .nil)) = _ from h]
    rfl
  · obtain ⟨fv, ev⟩ := A.close hp h00 h01 h10 h11 true (B := 64 / 2 ^ 53) (by rw [nof_true, mul_zero, add_zero]; exact hB0)
      (by rw [nof_true, mul_zero, add_zero]; exact hB1)
    let ρ : Env Rest32 := .cons (j <<< 1) (.cons (i <<< 1) (.cons h (.cons l (.cons inv (.cons ax
      (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil))))))))))
    have ek := kerPIR_eval he true (ofW l) (ofW h) (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) ρ
    have hF4 := A.F4
    clear A
    set v := kerP (quotF (ofW l) (ofW h) (at2 K.T i 0)) (pf (quotF (ofW l) (ofW h) (at2 K.T i 0) *
      quotF (ofW l) (ofW h) (at2 K.T i 0))) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1)
    let ρ₁ : Env Ctx32 := .cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1)
      (.cons (at2 K.T i 0) (.cons (ofW h) (.cons (ofW l) ρ)))))
    let ρ₂ : Env (.f64 :: Ctx32) := .cons ((kerPIR pe).eval ρ₁) ρ₁
    have ev2 : ρ₂.get .zero = v := ek
    by_cases hlo : wLo32.toNat < (absW v).toNat
    swap
    · refine .inl ?_
      have e3 := e.trans (tail_eval' pe _ _ ρ₁ (by rw [show (kerPIR pe).eval ρ₁ = v from ek]; exact hlo))
      unfold Fn2I.run
      rw [show (rowInFn32 K cl pe slow cold name).body.eval (.cons x (.cons y .nil)) =
        ((slow.run y x).1, (slow.run y x).2, ()) from e3]
      rfl
    have hlo' := lo32_spec fv hlo
    have e2 : (rowInFn32 K cl pe slow cold name).run y x = nbrSel32 (nbrF32 wN32 v)
        (altF cl v (slow.run y x)) := by
      have e3 := nbrF32IR_eval (slow := altIR cl (cold2I slow cold (v# 20) (v# 19))) wN32 .zero ρ₂
        (z := altF cl v (slow.run y x)) (fun a b c => by
          rw [← ev2]; exact altIR_eval cl a b c _ ρ₁ rfl)
      have e4 := e.trans (tail_eval pe _ _ ρ₁ (by rw [show (kerPIR pe).eval ρ₁ = v from ek]; exact hlo))
      rw [ev2] at e3
      unfold Fn2I.run
      rw [show (rowInFn32 K cl pe slow cold name).body.eval (.cons x (.cons y .nil)) = _ from e4.trans e3]
      rfl
    rw [e2]
    by_cases hn : nbrOK32 (nbrF32 wN32 v).1 (nbrF32 wN32 v).2
    · refine .inr ⟨fy, fx, y0, x0, y', x', hm, ?_⟩
      unfold nbrSel32
      rw [ite_eq_left hn]
      generalize κ * atan2R (F32.val y') (F32.val x') = F at *
      have k1 := abs_sub_abs_le_abs_sub F (val v)
      rw [abs_sub_comm] at k1
      have k2 := abs_sub_abs_le_abs_sub (val v) F
      have c1 : (64 : ℝ) / 2 ^ 53 ≤ 1 / 100 := by norm_num
      have k3 : 64 / 2 ^ 53 * |F| ≤ 1 / 100 * |F| := mul_le_mul_of_nonneg_right c1 (abs_nonneg _)
      have k4 : |F| ≤ 1.02 * |val v| := by linarith only [k1, k3, ev, abs_nonneg F]
      refine nbr_enclX32 (D := 2 ^ 32) (by decide) (by norm_num) (by norm_num) fv hlo' ?_
        (ε := 66 / 2 ^ 53) (ev.trans (by linarith only [k4, abs_nonneg F])) (by norm_num) hn
      · have : (8 : ℝ) ≤ 3 * 2 ^ (126 : ℤ) := by norm_num
        linarith only [this, hF4, k2, k3, ev]
    · unfold nbrSel32
      rw [ite_eq_right hn]
      unfold altF
      cases cl
      · exact .inl rfl
      rw [ite_eq_left rfl]
      have near : |val v - κ * atan2R (F32.val y') (F32.val x')| ≤ 1 / 2 ^ 42 := by
        have : (64 : ℝ) / 2 ^ 53 * 7 ≤ 1 / 2 ^ 42 := by norm_num
        refine (ev.trans (mul_le_mul_of_nonneg_left hF4 (by positivity))).trans this
      split_ifs with n1 n2 n3
      · exact .inr ⟨fy, fx, y0, x0, y', x', hm, near1_enclX fv n1 near⟩
      · exact .inr ⟨fy, fx, y0, x0, y', x', hm, near2_enclX fv n2 near⟩
      · exact .inr ⟨fy, fx, y0, x0, y', x', hm, near3_enclX fv n3 near⟩
      · exact .inl rfl

/-- **The program** without the clamp runs the slow path or gives a strict enclosure of
`κ·atan2(y, x)`. -/
theorem rowInFn32_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {pf : Binary64 → Binary64}
    (he : PolyFnOK pe pf) {E₀ E₁ : ℝ} (hp : PolyP κ (fun h => pf (h * h)) E₀ E₁) (h00 : 0 ≤ E₀)
    (h01 : E₀ ≤ 1 / 8) (h10 : 0 ≤ E₁) (h11 : E₁ ≤ 1 / 8)
    (hB0 : 1.002 * E₀ + 2.1 / 2 ^ 53 ≤ 64 / 2 ^ 53) (hB1 : 0.137 * E₁ + 6.8 / 2 ^ 53 ≤ 64 / 2 ^ 53)
    (slow : Fn2I) (cold name : String) (y x : Binary32) :
    (rowInFn32 K false pe slow cold name).run y x = slow.run y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.EnclX ((rowInFn32 K false pe slow cold name).run y x).1
          ((rowInFn32 K false pe slow cold name).run y x).2 (κ * atan2R (F32.val y) (F32.val x))) := by
  refine (rowInFn32_moved hK hz hT hO he hp h00 h01 h10 h11 hB0 hB1 false slow cold name y x).imp_right ?_
  rintro ⟨a, b, c, d, y', x', ⟨e1, e2⟩ | ⟨e, -⟩, r⟩
  · rw [e1, e2] at r; exact ⟨a, b, c, d, r⟩
  · exact Bool.noConfusion e

end Mathri.Atan2.Row
