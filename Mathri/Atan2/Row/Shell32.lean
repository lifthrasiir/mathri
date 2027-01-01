/-
The binary32 shell of the programs on the rows of `Mathri.Atan2.Row`: one range test, the row of the
quotient from the difference of the words and that of the signs, around any end `tail` (a rounding of
the kernel's value, a pair of ends, with a test or without); outside the range the slow path.
`rowIR32_cases`: a run is the slow path's, or `tail`'s on the arguments of `RowArg`.
-/
module

public import Mathri.Atan2.Row.Arg
import Mathri.Atan2.F32.Spec
import Mathri.Atan2.F32.Kernel
import Mathri.F64.Mode
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (ofW wordOf wordAbs32)
open Mathri.Real (atan2R)

/-- What follows `g, C, t, c, b, a` in the context of `tail`: twice the rows `j`, `i`, the words `hi`,
`lo`, whether `|y| > |x|`, the words of `|x|`, `|y|`, `x`, `y`, and `x`, `y` (`v# 15`, `v# 16`). -/
abbrev Rest32 : List Ty :=
  [.u32, .u32, .u32, .u32, .bool, .u32, .u32, .u32, .u32, .f32, .f32]

/-- The context of `tail`. -/
abbrev Ctx32 : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Rest32

/-- Whether the words leave the range, whose largest word is `top`: the sign bit is set. -/
def outWt (top lo hi : BitVec 32) : BitVec 32 :=
  ((lo - 0x00800000#32) ||| (top - hi)) ||| (0x0c800000#32 - (hi - lo))

private theorem outWt_spec {top lo hi : BitVec 32} (h1 : hi.toNat < 2 ^ 31) (ht : top.toNat ≤ 0x7f7fffff)
    (h : (outWt top lo hi).toNat < (0x80000000#32).toNat) :
    0x00800000 ≤ lo.toNat ∧ hi.toNat ≤ top.toNat ∧ hi.toNat ≤ lo.toNat + 0x0c800000 := by
  unfold outWt at h
  have key : ∀ a b : BitVec 32, (a ||| b).toNat < (0x80000000#32).toNat →
      a.toNat < 2 ^ 31 ∧ b.toNat < 2 ^ 31 := fun a b h => by
    rw [BitVec.toNat_or] at h
    exact ⟨lt_of_le_of_lt Nat.left_le_or h, lt_of_le_of_lt Nat.right_le_or h⟩
  obtain ⟨h2, h3⟩ := key _ _ h
  obtain ⟨h4, h5⟩ := key _ _ (show ((lo - 0x00800000#32) ||| (top - hi)).toNat < _ from h2)
  clear h h2 key
  refine ⟨?_, ?_, ?_⟩
  · clear h3 h5; bv_omega
  · clear h3 h4; bv_omega
  · clear h4 h5; bv_omega

/-- The rows and the operands, on `[j, i, hi, lo, …]`. -/
def fetch32 (K : Tab) {τ : Ty} (tail : Exp Ctx32 τ) : Exp Rest32 τ :=
  .let_ "a" (.note (.rem "a <= b: the magnitudes; c, t: the row by the words of a/b, t = arctan c (times")
      (.note (.rem "kappa); C, g: the row of the signs of y, x and of |y| > |x|.") (.ext (.ofBits (v# 3)))))
  (.let_ "b" (.ext (.ofBits (v# 3)))
  (.let_ "c" (.ofBits64 (.table "" K.T (.or (v# 3) (.word 0#32))))
  (.let_ "t" (.ofBits64 (.table "" K.T (.or (v# 4) (.word 1#32))))
  (.let_ "C" (.ofBits64 (.table "" K.O (.or (v# 4) (.word 0#32))))
  (.let_ "g" (.ofBits64 (.table "" K.O (.or (v# 5) (.word 1#32)))) tail)))))

/-- The range test and the rows, on `[hi, lo, inv, …]`. -/
def rowBody32 (K : Tab) (top : BitVec 32) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) :
    Exp [.u32, .u32, .bool, .u32, .u32, .u32, .u32, .f32, .f32] τ :=
  .ite (.expect (.ult (.or (.or (.isub (v# 1) (.word 0x00800000#32))
        (.isub (.word top) (v# 0)))
        (.isub (.word 0x0c800000#32) (.isub (v# 0) (v# 1)))) (.word 0x80000000#32)) true)
    -- [i, hi, lo, inv, ax, ay, ux, uy, x, y], [j, i, hi, lo, …]
    (.let_ "i" (.note (.rem "i, j: twice the row of the two tables (two words a row).") <|
        .shl (.shr (.isub (.iadd (v# 1) (.word 0x0c800000#32)) (v# 0)) 19) 1)
    (.let_ "j" (.shl (.or (.shl (.shr (v# 7) 31) 2) (.or (.shl (.shr (v# 6) 31) 1)
        (.ite (v# 3) (.word 1#32) (.word 0#32)))) 1)
    (fetch32 K tail)))
    (slow (v# 8) (v# 7))

/-- The program on `[x, y]`. -/
def rowIR32 (K : Tab) (top : BitVec 32) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) : Exp [.f32, .f32] τ :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .let_ "uy" (.note (.rem "The words of y and x and of |y| and |x|; lo, hi: the smaller and the larger.")
      (.bits (v# 1)))
  (.let_ "ux" (.bits (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  -- [inv, …], [lo, inv, …], [hi, lo, inv, …]
  (.let_ "inv" (.ult (v# 0) (v# 1))
  (.let_ "lo" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "hi" (.ite (v# 1) (v# 3) (v# 2)) (rowBody32 K top tail slow)))))))

theorem fetch32_eval {K : Tab} (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4) {τ : Ty}
    (tail : Exp Ctx32 τ) {j i : BitVec 32} (hi : i.toNat < 2 ^ 9) (hj : j.toNat < 2 ^ 3)
    (h l : BitVec 32) (ρ : Env [.bool, .u32, .u32, .u32, .u32, .f32, .f32]) :
    (fetch32 K tail).eval (.cons (j <<< 1) (.cons (i <<< 1) (.cons h (.cons l ρ)))) =
      tail.eval (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
        (.cons (ofW h) (.cons (ofW l) (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
          (.cons l ρ)))))))))) := by
  have t0 := table_eq hT (by norm_num) hi (k := 0) (by norm_num)
  have t1 := table_eq hT (by norm_num) hi (k := 1) (by norm_num)
  have o0 := table_eq hO (by norm_num) hj (k := 0) (by norm_num)
  have o1 := table_eq hO (by norm_num) hj (k := 1) (by norm_num)
  rw [← t0, ← t1, ← o0, ← o1]
  rfl

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

/-- `fetch32_eval` in any mode, for finite operands. -/
theorem fetch32_evalM (m : Mode) {K : Tab} (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4) {τ : Ty}
    (tail : Exp Ctx32 τ) {j i : BitVec 32} (hi : i.toNat < 2 ^ 9) (hj : j.toNat < 2 ^ 3)
    {h l : BitVec 32} (fh : h.toNat < 0x7f800000) (fl : l.toNat < 0x7f800000)
    (ρ : Env [.bool, .u32, .u32, .u32, .u32, .f32, .f32]) :
    (fetch32 K tail).evalM m consts (.cons (j <<< 1) (.cons (i <<< 1) (.cons h (.cons l ρ)))) =
      tail.evalM m consts (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
        (.cons (ofW h) (.cons (ofW l) (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
          (.cons l ρ)))))))))) := by
  have t0 := table_eq hT (by norm_num) hi (k := 0) (by norm_num)
  have t1 := table_eq hT (by norm_num) hi (k := 1) (by norm_num)
  have o0 := table_eq hO (by norm_num) hj (k := 0) (by norm_num)
  have o1 := table_eq hO (by norm_num) hj (k := 1) (by norm_num)
  have e : ∀ w : BitVec 32, w.toNat < 0x7f800000 → extM m (ExecFloat.Binary.ofNatBits w.toNat) = ofW w :=
    fun w hw => extM_eq m ((F32.fin_iff_word _).2 (by
      rw [F32.toNatBits_ofNatBits32 _ w.isLt]; omega))
  rw [← t0, ← t1, ← o0, ← o1, ← e h fh, ← e l fl]
  rfl

private theorem rowBody32_eval (K : Tab) (top : BitVec 32) {τ : Ty} (tail : Exp Ctx32 τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) {f : Binary32 → Binary32 → τ.denote}
    (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f32) (ρ : Env Γ),
      (slow a b).eval ρ = f (a.eval ρ) (b.eval ρ)) (y x : Binary32) (hi lo ax ay ux uy : BitVec 32)
    (inv : Bool) :
    (rowBody32 K top tail slow).eval (.cons hi (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux
        (.cons uy (.cons x (.cons y .nil))))))))) =
      if (outWt top lo hi).toNat < (0x80000000#32).toNat then
        (fetch32 K tail).eval (.cons (octW uy ux inv <<< 1)
          (.cons ((((lo + 0x0c800000#32) - hi) >>> 19) <<< 1) (.cons hi (.cons lo (.cons inv
            (.cons ax (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil)))))))))))
      else f y x := by
  unfold Exp.eval at hs ⊢
  simp only [rowBody32, Exp.evalP, Env.get, hs, decide_eq_true_eq]
  rfl

/-- The arguments of the kernel, from the words. -/
theorem rowArg32 {K : Tab} {κ : ℝ} (hK : TabOK K κ) {y x : Binary32} {lo hi : BitVec 32} {inv : Bool}
    (fy : F32.Fin32 y) (fx : F32.Fin32 x) (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0)
    (fa : Fin64 (ofW lo)) (fb : Fin64 (ofW hi))
    (va : val (ofW lo) = if inv then |F32.val x| else |F32.val y|)
    (vb : val (ofW hi) = if inv then |F32.val y| else |F32.val x|)
    (wa : val (ofW lo) = wordAbs32 lo.toNat) (wb : val (ofW hi) = wordAbs32 hi.toNat)
    (h1 : lo.toNat ≤ hi.toNat) (h2 : 0x00800000 ≤ lo.toNat) (h3 : hi.toNat < 0x7f800000)
    (h4 : hi.toNat ≤ lo.toNat + 0x0c800000) :
    (((lo + 0x0c800000#32) - hi) >>> 19).toNat < 401 ∧
    ∃ H A₀ C₀ : ℝ, RowArg κ (κ * atan2R (F32.val y) (F32.val x)) H A₀ C₀ (ofW lo) (ofW hi)
      (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0) (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 1)
      (at2 K.O (octW (wordOf y) (wordOf x) inv) 0) (at2 K.O (octW (wordOf y) (wordOf x) inv) 1) ∧
      1 / 2 ^ 40 ≤ |κ * atan2R (F32.val y) (F32.val x)| := by
  have hi' : (((lo + 0x0c800000#32) - hi) >>> 19).toNat =
      (lo.toNat + 0x0c800000 - hi.toNat) / 2 ^ 19 := by bv_omega
  have hilt := row_lt h1
  obtain ⟨r1, r2⟩ := quot_range h1 h4
  rw [← wa, ← wb, ← hi'] at r1 r2
  rw [← hi'] at hilt
  have b1 := (F32.wordAbs32_bounds lo.toNat).1
  have b2 := (F32.wordAbs32_bounds hi.toNat).2
  rw [← wa] at b1
  rw [← wb] at b2
  have ha0 : 1 / 2 ^ 600 ≤ val (ofW lo) := le_trans (by
    rw [two_neg600]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)) b1
  have hb1 : val (ofW hi) ≤ 2 ^ 600 := b2.le.trans (by
    rw [two_600]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hap : 0 < val (ofW lo) := lt_of_lt_of_le (by positivity) ha0
  have hab : val (ofW lo) ≤ val (ofW hi) := by
    rw [wa, wb]
    rcases h1.eq_or_lt with h | h
    · rw [h]
    · exact (F32.wordAbs32_lt h).le
  refine ⟨hilt, ?_⟩
  obtain ⟨H, A₀, C₀, R, h28⟩ := rowArg hK (uy := wordOf y) (ux := wordOf x) (inv := inv) hilt fa fb hap hab
    (ha0.trans hab) hb1 r1 r2
  have hxp : decide ((wordOf x).toNat < 2 ^ 31) = true ↔ 0 < F32.val x := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x fx
    rw [decide_eq_true_iff, ux_nat]
    constructor
    · intro h; exact lt_of_le_of_ne (hs0 h) (Ne.symm hx0)
    · intro h; by_contra hc; have := hs1 (by omega); linarith only [this, h]
  have eF : (if (wordOf y).toNat < 2 ^ 31 then (1 : ℝ) else -1) *
      (κ * a2fG (decide ((wordOf x).toNat < 2 ^ 31)) inv (val (ofW lo) / val (ofW hi))) =
      κ * atan2R (F32.val y) (F32.val x) := by
    rw [atan2R_sgn fy hy0 hx0, ← a2fG_eq hx0 hy0 _ inv hxp, ← va, ← vb, ux_nat]; ring
  rw [eF] at R h28
  exact ⟨H, A₀, C₀, R, le_trans (by norm_num) h28⟩

/-- **The shell**: the slow path, or `tail` on the arguments of a kernel for `κ·atan2(y, x)`. -/
theorem rowIR32_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {top : BitVec 32} (htop : top.toNat ≤ 0x7f7fffff) {τ : Ty}
    (tail : Exp Ctx32 τ) (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ τ) {f : Binary32 → Binary32 → τ.denote}
    (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f32) (ρ : Env Γ),
      (slow a b).eval ρ = f (a.eval ρ) (b.eval ρ)) (y x : Binary32) :
    (rowIR32 K top tail slow).eval (.cons x (.cons y .nil)) = f y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        ∃ (H A₀ C₀ : ℝ) (i j h l ax ay ux uy : BitVec 32) (inv : Bool), j.toNat < 8 ∧ i.toNat < 401 ∧
          0x00800000 ≤ l.toNat ∧ l.toNat ≤ h.toNat ∧ h.toNat ≤ top.toNat ∧
          RowArg κ (κ * atan2R (F32.val y) (F32.val x)) H A₀ C₀ (ofW l) (ofW h) (at2 K.T i 0)
            (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) ∧
          1 / 2 ^ 40 ≤ |κ * atan2R (F32.val y) (F32.val x)| ∧
          (rowIR32 K top tail slow).eval (.cons x (.cons y .nil)) =
            tail.eval (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
              (.cons (ofW h) (.cons (ofW l) (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
              (.cons l (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x
                (.cons y .nil)))))))))))))))))) := by
  have hlt : ∀ a : BitVec 32, (a &&& 0x7fffffff#32).toNat < 2 ^ 31 := fun a => by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have hx := hlt (wordOf x)
  have hy := hlt (wordOf y)
  have wx := word_facts (x := x)
  have wy := word_facts (x := y)
  -- the run, for `lo`, `hi`, `inv` chosen
  have run : ∀ (lo hi : BitVec 32) (inv : Bool),
      inv = decide ((wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat) →
      lo = (if inv = true then wordOf x &&& 0x7fffffff#32 else wordOf y &&& 0x7fffffff#32) →
      hi = (if inv = true then wordOf y &&& 0x7fffffff#32 else wordOf x &&& 0x7fffffff#32) →
      (rowIR32 K top tail slow).eval (.cons x (.cons y .nil)) =
        if (outWt top lo hi).toNat < (0x80000000#32).toNat then
          (fetch32 K tail).eval (.cons (octW (wordOf y) (wordOf x) inv <<< 1)
            (.cons ((((lo + 0x0c800000#32) - hi) >>> 19) <<< 1) (.cons hi (.cons lo (.cons inv
              (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf y &&& 0x7fffffff#32)
                (.cons (wordOf x) (.cons (wordOf y) (.cons x (.cons y .nil)))))))))))
        else f y x := by
    intro lo hi inv e1 e2 e3
    rw [← rowBody32_eval K top tail slow hs]
    subst e1 e2 e3
    rfl
  by_cases hi : (wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat
  · have r := run (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) true
      (decide_eq_true hi).symm rfl rfl
    split_ifs at r with h
    · obtain ⟨h2, h3, h4⟩ := outWt_spec hy htop h
      obtain ⟨fx, hx0, ax, vx, ux⟩ := wx h2 (by omega)
      obtain ⟨fy, hy0, ay, vy, uy⟩ := wy (by omega) (by omega)
      obtain ⟨i9, H, A₀, C₀, R, h40⟩ := rowArg32 hK (inv := true) fy fx hy0 hx0 ax ay vx vy ux uy hi.le h2
        (by omega) h4
      rw [fetch32_eval hT hO tail (by omega) (octW_lt _ _ _)] at r
      exact .inr ⟨fy, fx, hy0, hx0, H, A₀, C₀, _, _, _, _, _, _, _, _, _, octW_lt _ _ _, i9, h2, hi.le, h3,
        R, h40, r⟩
    · exact .inl r
  · have r := run (wordOf y &&& 0x7fffffff#32) (wordOf x &&& 0x7fffffff#32) false
      (decide_eq_false hi).symm rfl rfl
    split_ifs at r with h
    · obtain ⟨h2, h3, h4⟩ := outWt_spec hx htop h
      obtain ⟨fx, hx0, ax, vx, ux⟩ := wx (by omega) (by omega)
      obtain ⟨fy, hy0, ay, vy, uy⟩ := wy h2 (by omega)
      obtain ⟨i9, H, A₀, C₀, R, h40⟩ := rowArg32 hK (inv := false) fy fx hy0 hx0 ay ax vy vx uy ux
        (not_lt.1 hi) h2 (by omega) h4
      rw [fetch32_eval hT hO tail (by omega) (octW_lt _ _ _)] at r
      exact .inr ⟨fy, fx, hy0, hx0, H, A₀, C₀, _, _, _, _, _, _, _, _, _, octW_lt _ _ _, i9, h2,
        not_lt.1 hi, h3, R, h40, r⟩
    · exact .inl r

end Mathri.Atan2.Row
