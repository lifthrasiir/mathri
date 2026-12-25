/-
The binary32 programs on the rows of `Mathri.Atan2.Row` in binary32 arithmetic, within `2^12` ulp: the
shell of `Mathri.Atan2.Row.rowIR32` around `ker32`, with tables of its own (`rowFnF32`,
`rowFnF32_close`). The operands stay below `2^125`, for the denominator of the quotient.
-/
module

public import Mathri.Atan2.Row.Shell32
public import Mathri.Atan2.Row.Ker32
public import Mathri.IR.Cold
import Mathri.F32.Bits
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR FloatLib.Floats
open Mathri.F32 (ofW)
open Mathri.Real (atan2R)

/-- `Mathri.Atan2.Row.ma32`. -/
def maIR32 (fm : Bool) {Γ : List Ty} (a b c : Exp Γ .f32) : Exp Γ .f32 :=
  if fm then .fma a b c else .add (.mul a b) c

/-- The operands and the rows in binary32, and `v`. The binary64 ones of the shell are not used, so
they are not printed. -/
def tailF32 (fm : Bool) (T O : List (BitVec 32)) (k : Nat) : Exp Ctx32 .f32 :=
  .let_ "af" (.note (.rem "All in binary32: a <= b, the row c, t = arctan c, and C, g by the signs; then")
      (.note (.rem "h = (a - c*b)/(a*c + b) and (C + g*t) + g*h*k.") (.ofBits (v# 9))))
  (.let_ "bf" (.ofBits (v# 9))
  (.let_ "cf" (.ofBits (.table "" T (.or (v# 9) (.word 0#32))))
  (.let_ "tf" (.ofBits (.table "" T (.or (v# 10) (.word 1#32))))
  (.let_ "Cf" (.ofBits (.table "" O (.or (v# 10) (.word 0#32))))
  (.let_ "gf" (.ofBits (.table "" O (.or (v# 11) (.word 1#32))))
  (maIR32 fm (v# 0) (maIR32 fm (.div (if fm then .fma (.neg (v# 3)) (v# 4) (v# 5) else
    .sub (v# 5) (.mul (v# 3) (v# 4))) (maIR32 fm (v# 3) (v# 5) (v# 4))) (.f32 k) (v# 2)) (v# 1)))))))

/-- The program: `slow` the program outside the range, a cold function `cold`. -/
def rowFnF32 (K : Tab) (T O : List (BitVec 32)) (k : Nat) (slow : Fn2) (cold name : String)
    (fm : Bool := true) : Fn2 :=
  ⟨name, rowIR32 K 0x7e000000#32 (tailF32 fm T O k) (slow.cold cold)⟩

private theorem table32_eq {T : List (BitVec 32)} {n : Nat} (hT : T.length = 2 ^ (n + 1)) (hn : n < 31)
    {i : BitVec 32} (hi : i.toNat < 2 ^ n) {k : Nat} (hk : k < 2) :
    (ExecFloat.Binary.ofNatBits (T.getD (((i <<< 1) ||| BitVec.ofNat 32 k).toNat % T.length) 0).toNat :
      Binary32) = at32 T i k := by
  rw [hT, Nat.mod_eq_of_lt (idx_lt hi hn hk)]; rfl

/-- **The program is within `2^12` ulp** outside its slow path. -/
theorem rowFnF32_close {K : Tab} {κ : ℝ} (hK : TabOK K κ) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {T O : List (BitVec 32)} (h32 : tab32OK K T O = true)
    (hT' : T.length = 2 ^ 10) (hO' : O.length = 2 ^ 4) {k : Nat} (fk : F32.Fin32 (w32 k))
    (hk : |F32.val (w32 k) - κ * (1 - 1 / 6144)| ≤ κ / 2 ^ 20) (slow : Fn2) (cold name : String)
    (y x : Binary32) (fm : Bool := true) :
    (rowFnF32 K T O k slow cold name fm).run y x = slow.run y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.Fin32 ((rowFnF32 K T O k slow cold name fm).run y x) ∧
        |F32.val ((rowFnF32 K T O k slow cold name fm).run y x) - κ * atan2R (F32.val y) (F32.val x)| ≤
          2 ^ (12 : ℤ) * F32.ulp (κ * atan2R (F32.val y) (F32.val x))) := by
  rcases rowIR32_cases hK hT hO (top := 0x7e000000#32) (by decide) (tailF32 fm T O k) (slow.cold cold)
    (f := slow.run) (fun a b ρ => slow.cold_eval cold a b ρ) y x with h | ⟨fy, fx, y0, x0, H, A₀, C₀,
      i, j, h, l, ax, ay, ux, uy, inv, hj, hi, l1, l2, l3, A, h40, e⟩
  · exact .inl h
  · refine .inr ⟨fy, fx, y0, x0, ?_⟩
    have t0 := table32_eq hT' (by norm_num) (i := i) (by omega) (k := 0) (by norm_num)
    have t1 := table32_eq hT' (by norm_num) (i := i) (by omega) (k := 1) (by norm_num)
    have o0 := table32_eq hO' (by norm_num) (i := j) (by omega) (k := 0) (by norm_num)
    have o1 := table32_eq hO' (by norm_num) (i := j) (by omega) (k := 1) (by norm_num)
    have e2 : (rowFnF32 K T O k slow cold name fm).run y x = ker32 fm (w32 k) (w32 l.toNat) (w32 h.toNat)
        (at32 T i 0) (at32 T i 1) (at32 O j 0) (at32 O j 1) := by
      rw [← t0, ← t1, ← o0, ← o1]
      refine e.trans ?_
      cases fm <;> rfl
    rw [e2]
    have l3' : h.toNat ≤ 0x7e000000 := l3
    -- the operands, in both formats
    have word : ∀ w : BitVec 32, 0x00800000 ≤ w.toNat → w.toNat ≤ 0x7e000000 → F32.Fin32 (w32 w.toNat) ∧
        F32.val (w32 w.toNat) = F64.val (ofW w) := by
      intro w h1 h2
      have hb : ExecFloat.Binary.toNatBits (w32 w.toNat) = w.toNat := F32.toNatBits_ofNatBits32 _ (by omega)
      have f : F32.Fin32 (w32 w.toNat) := (F32.fin_iff_word _).2 (by rw [hb]; omega)
      exact ⟨f, ((F64.ext_spec f).2).symm⟩
    obtain ⟨fa, va⟩ := word l l1 (l2.trans l3')
    obtain ⟨fb, vb⟩ := word h (l1.trans l2) l3'
    have wa : ∀ w : BitVec 32, 0x00800000 ≤ w.toNat → w.toNat ≤ 0x7e000000 →
        F64.val (ofW w) = F32.wordAbs32 w.toNat := by
      intro w h1 h2
      have hb : ExecFloat.Binary.toNatBits (w32 w.toNat) = w.toNat := F32.toNatBits_ofNatBits32 _ (by omega)
      obtain ⟨f, v⟩ := word w h1 h2
      have h3 := F32.abs_val_word f (by rw [hb]; omega)
      rw [hb, Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 31)] at h3
      rw [← v, ← h3, abs_of_nonneg]
      exact (F32.val_word_sign _ f).1 (by rw [hb]; omega)
    have ha : 1 / 2 ^ 126 ≤ F64.val (ofW l) := by
      rw [wa l l1 (l2.trans l3')]
      refine le_trans ?_ (F32.wordAbs32_bounds l.toNat).1
      rw [show (1 : ℝ) / 2 ^ 126 = 2 ^ (-126 : ℤ) by rw [zpow_neg]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hb : F64.val (ofW h) ≤ 2 ^ 125 := by
      rw [wa h (l1.trans l2) l3']
      have e126 : F32.wordAbs32 0x7e000000 = 2 ^ 125 := by unfold F32.wordAbs32; norm_num
      rcases l3'.eq_or_lt with h4 | h4
      · rw [h4, e126]
      · exact ((F32.wordAbs32_lt h4).trans_eq e126).le
    obtain ⟨f, v⟩ := ker32_close fm A h40 (tab32_row h32 hi hj) fa fb va vb ha hb fk hk
    refine ⟨f, v.trans ?_⟩
    have := F32.ulp_ge (κ * atan2R (F32.val y) (F32.val x))
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by rw [zpow_neg, one_div]; norm_num] at this
    rw [show (2 : ℝ) ^ (12 : ℤ) = 4096 by norm_num]
    linarith only [this]

end Mathri.Atan2.Row
