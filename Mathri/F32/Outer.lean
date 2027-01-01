/-
The ends of an enclosure for the inputs of trivial results in binary32: the finite `x ≠ 0` of a tiny magnitude
and those of a huge one. The value has a magnitude between the words `W` and `W + 1`, and the ends are these two
with its sign:

    x tiny:  W = |x|, or the word of 1, or the one below       x huge:  a constant, by the sign of x

Selects choose `W`, so that inputs of every magnitude, which are mostly tiny or huge, meet no branch that no
predictor learns. `outerFn` puts these ends in front of a program `slow`, or behind its range, in every rounding
mode.
-/
module

public import Mathri.F32.Cmp
public import Mathri.F32.Directed
public import Mathri.F32.Interval
public import Mathri.IR.Cold
public import Mathri.IR.ModeIn
import Mathri.F32.CellWords
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.EndsEx
import Mathri.F32.EndsX
import Mathri.F32.NbrP
import Mathri.F32.Neg
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats

/-- How many words below the base the ends of a tiny `x` start: none, one, or one for a negative `x`. -/
inductive Down where
  | none | one | neg

/-- What the ends come from: for a tiny `x` the base, the word of `|x|` if `none`, and the step below it; for a
huge one the words for `x > 0` and `x < 0`; and whether the value has the sign of `x`. -/
structure Outer where
  base : Option (BitVec 32)
  down : Down
  hp : BitVec 32
  hn : BitVec 32
  odd : Bool

/-- The word `W`, from that of `|x|` and the sign of `x`. -/
def Outer.low (o : Outer) (small neg : Bool) (ax : ℕ) : ℕ :=
  if small then
    (o.base.elim ax BitVec.toNat) - (match o.down with | .none => 0 | .one => 1 | .neg => if neg then 1 else 0)
  else if neg then o.hn.toNat else o.hp.toNat

/-- `W`, in the context `[ax, ux, x]`. -/
def Outer.nearIR (o : Outer) : Exp [.u32, .u32, .f32] .u32 :=
  let b : Exp [.u32, .u32, .f32] .u32 := match o.base with | none => v# 0 | some w => .word w
  match o.down with
  | .none => b
  | .one => .isub b (.word 1#32)
  | .neg => .isub b (.shr (v# 1) 31)

def Outer.farIR (o : Outer) : Exp [.u32, .u32, .u32, .f32] .u32 :=
  if o.hp = o.hn then .word o.hp else .ite (.ult (.word 0x7fffffff#32) (v# 2)) (.word o.hn) (.word o.hp)

/-- The ends of a tiny or huge `x`. -/
def outerIR (o : Outer) (S : ℕ) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.bits (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .let_ "near" o.nearIR <|
  .let_ "far" o.farIR <|
  .let_ "w" (.ite (.ult (v# 2) (.word (.ofNat 32 S))) (v# 1) (v# 0)) <|
  match o.odd with
  | false => .tcons (.ofBits (v# 0)) (.tcons (.ofBits (.iadd (v# 0) (.word 1#32))) .tnil)
  | true =>
    .let_ "sx" (.shr (v# 4) 31) <|
    .let_ "sw" (.iadd (v# 1) (.shl (v# 0) 31)) <|
    .tcons (.ofBits (.iadd (v# 0) (v# 1))) (.tcons (.ofBits (.iadd (v# 0) (.isub (.word 1#32) (v# 1)))) .tnil)

/-- `x` is tiny or huge: the word of `|x|` is not in `[S, B)`, and `x` is neither zero nor an infinity nor a
NaN. -/
def outerCond (S B : ℕ) : Exp [.f32] .bool :=
  .ult (.or
      (.ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (.ofNat 32 S)))
        (.word (.ofNat 32 (B - S)))) (.word 1#32) (.word 0#32))
      (.ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32))
        (.word 0#32) (.word 1#32)))
    (.word 1#32)

/-- `slow` with the ends for the tiny and the huge `x` in front. With `mid`, for a `slow` that inputs of ordinary
size run, the test of the range between comes first, and `slow` is in place there. -/
def outerFn (o : Outer) (S B : ℕ) (mid : Bool) (slow : Fn1I) (slowName name : String) : Fn1I :=
  let outer : Exp [.f32] (.tup [.f32, .f32]) := .ite (outerCond S B)
    (.note (.rem "Tiny or huge |x|: the ends are two words in a row, w and w + 1, with the sign of the value.")
      (outerIR o S))
    (.call (ps := [.f32]) (params := ["x"]) slowName .dontCare slow.body (.tcons (v# 0) .tnil))
  ⟨name, bif mid then
      .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (.ofNat 32 S))) (.word (.ofNat 32 (B - S))))
        slow.body outer
    else outer⟩

private theorem cond_word (a : BitVec 32) {S B : ℕ} (hSB : S < B) (hB : B < 0x7f800000) (ha : a.toNat < 2 ^ 31) :
    BitVec.toNat ((if decide ((a - BitVec.ofNat 32 S).toNat < (BitVec.ofNat 32 (B - S)).toNat) = true then 1#32
          else 0#32) |||
        (if decide ((a - 1#32).toNat < (0x7f7fffff#32).toNat) = true then 0#32 else 1#32)) < (1#32).toNat ↔
      (a.toNat < S ∨ B ≤ a.toNat) ∧ 0 < a.toNat ∧ a.toNat < 0x7f800000 := by
  have h2 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
  simp only [decide_eq_true_eq]
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h2,
    Nat.mod_eq_of_lt (by omega : S < 2 ^ 32), Nat.mod_eq_of_lt (by omega : B - S < 2 ^ 32)]
  generalize a.toNat = n at ha
  split_ifs with h3 h4 h4
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩

private theorem outerCond_iff (m : Mode) (pool : ℕ → Binary32) (x : Binary32) {S B : ℕ} (hSB : S < B)
    (hB : B < 0x7f800000) : (outerCond S B).evalM m pool (.cons x .nil) = true ↔
      (ExecFloat.Binary.toNatBits x % 2 ^ 31 < S ∨ B ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) ∧
        0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  have ha : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := word_abs_toNat _ (bits32_lt x)
  have := cond_word (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) hSB hB
    (by rw [ha]; exact Nat.mod_lt _ (by norm_num))
  rw [ha] at this
  exact decide_eq_true_iff.trans this

/-- `X` lies strictly between the word `W` and the next, or beyond the largest finite, `W`. -/
def InCell (W : ℕ) (X : ℝ) : Prop :=
  (W + 1 < 0x7f800000 ∧ wordVal W < X ∧ X < wordVal (W + 1)) ∨ (W = 0x7f7fffff ∧ 2 ^ 128 ≤ X)

private theorem max_encl {X : ℝ} (h : 2 ^ 128 ≤ X) (s : Bool) :
    EnclX (ExecFloat.Binary.ofNatBits (if s then 0x7f7fffff + 1 + 2 ^ 31 else 0x7f7fffff))
      (ExecFloat.Binary.ofNatBits (if s then 0x7f7fffff + 2 ^ 31 else 0x7f7fffff + 1)) (if s then -X else X) := by
  have h' : val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) < X := by
    rw [(of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104) (by decide +kernel)).2]
    push_cast; linarith only [h]
  have hE := encl_max h'.le
  have := enclX_pos hE ((zpow_lt_zpow_right₀ (by norm_num) (by norm_num : (-149 : ℤ) < 128)).trans_le (by exact_mod_cast h))
    fun _ => encl_ne hE (.inr ⟨(of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104) (by decide +kernel)).1, h'⟩)
      (.inl rfl)
  cases s with
  | false => exact this
  | true =>
    have h2 := enclX_neg this
    rwa [show -(ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) = ExecFloat.Binary.ofNatBits 0xff800000 by
        decide +kernel,
      show -(ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = ExecFloat.Binary.ofNatBits 0xff7fffff by
        decide +kernel] at h2

theorem InCell.enclX {W : ℕ} {X : ℝ} (h : InCell W X) (s : Bool) :
    EnclX (ExecFloat.Binary.ofNatBits (if s then W + 1 + 2 ^ 31 else W))
      (ExecFloat.Binary.ofNatBits (if s then W + 2 ^ 31 else W + 1)) (if s then -X else X) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨rfl, h⟩
  · exact enclX_words h1 h2 h3 s
  · exact max_encl h s

/-- The words of the ends for a value of the sign of the word `u`. -/
private theorem sign_words {w u : BitVec 32} (hw : w.toNat < 0x7f800000) :
    ((w + (u >>> 31) <<< 31) + (u >>> 31)).toNat = (if 2 ^ 31 ≤ u.toNat then w.toNat + 1 + 2 ^ 31 else w.toNat) ∧
    ((w + (u >>> 31) <<< 31) + (1#32 - (u >>> 31))).toNat =
      (if 2 ^ 31 ≤ u.toNat then w.toNat + 2 ^ 31 else w.toNat + 1) := by
  have hu := u.isLt
  have hb : (u >>> 31).toNat = u.toNat / 2 ^ 31 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hs : ((u >>> 31) <<< 31).toNat = u.toNat / 2 ^ 31 * 2 ^ 31 % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, hb, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_add, BitVec.toNat_sub, hb, hs, BitVec.toNat_ofNat]
  split_ifs <;> constructor <;> omega

/-- The word that the program computes. -/
def Outer.word (o : Outer) (S : ℕ) (n : ℕ) : BitVec 32 :=
  if n % 2 ^ 31 < S then
    let b := o.base.getD (BitVec.ofNat 32 n &&& 0x7fffffff#32)
    match o.down with
    | .none => b
    | .one => b - 1#32
    | .neg => b - BitVec.ofNat 32 n >>> 31
  else if 2 ^ 31 ≤ n then o.hn else o.hp

private theorem word_low (o : Outer) (S : ℕ) {n : ℕ} (hn : n < 2 ^ 32) (h0 : 0 < n % 2 ^ 31)
    (hb : ∀ w, o.base = some w → 0 < w.toNat) :
    (o.word S n).toNat = o.low (decide (n % 2 ^ 31 < S)) (decide (2 ^ 31 ≤ n)) (n % 2 ^ 31) := by
  have hu : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have ha : (BitVec.ofNat 32 n &&& 0x7fffffff#32).toNat = n % 2 ^ 31 := word_abs_toNat _ hn
  have hs : (BitVec.ofNat 32 n >>> 31).toNat = n / 2 ^ 31 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hu]
  unfold Outer.word Outer.low
  simp only [decide_eq_true_eq]
  split_ifs with h1 h2 h2
  · have hB : (o.base.getD (BitVec.ofNat 32 n &&& 0x7fffffff#32)).toNat = o.base.elim (n % 2 ^ 31) BitVec.toNat ∧
        0 < o.base.elim (n % 2 ^ 31) BitVec.toNat := by
      cases hbase : o.base with
      | none => exact ⟨ha, h0⟩
      | some w => exact ⟨rfl, hb w hbase⟩
    generalize o.base.getD (BitVec.ofNat 32 n &&& 0x7fffffff#32) = b at hB
    generalize o.base.elim (n % 2 ^ 31) BitVec.toNat = B at hB
    obtain ⟨rfl, hB⟩ := hB
    have := b.isLt
    cases o.down with
    | none => rfl
    | one => dsimp only; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    | neg => dsimp only; rw [BitVec.toNat_sub, hs]; omega
  · have hB : (o.base.getD (BitVec.ofNat 32 n &&& 0x7fffffff#32)).toNat = o.base.elim (n % 2 ^ 31) BitVec.toNat ∧
        0 < o.base.elim (n % 2 ^ 31) BitVec.toNat := by
      cases hbase : o.base with
      | none => exact ⟨ha, h0⟩
      | some w => exact ⟨rfl, hb w hbase⟩
    generalize o.base.getD (BitVec.ofNat 32 n &&& 0x7fffffff#32) = b at hB
    generalize o.base.elim (n % 2 ^ 31) BitVec.toNat = B at hB
    obtain ⟨rfl, hB⟩ := hB
    have := b.isLt
    cases o.down with
    | none => rfl
    | one => dsimp only; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    | neg => dsimp only; rw [BitVec.toNat_sub, hs]; omega
  · rfl
  · rfl

private theorem outerIR_eval (o : Outer) {S : ℕ} (hS : S < 2 ^ 31) (m : Mode) (pool : ℕ → Binary32) (x : Binary32)
    {n : ℕ} (hn : ExecFloat.Binary.toNatBits x = n) :
    (outerIR o S).evalM m pool (.cons x .nil) =
      if o.odd then
        (ExecFloat.Binary.ofNatBits
          ((o.word S n + (BitVec.ofNat 32 n >>> 31) <<< 31) + (BitVec.ofNat 32 n >>> 31)).toNat,
         ExecFloat.Binary.ofNatBits
          ((o.word S n + (BitVec.ofNat 32 n >>> 31) <<< 31) + (1#32 - (BitVec.ofNat 32 n >>> 31))).toNat, ())
      else (ExecFloat.Binary.ofNatBits (o.word S n).toNat, ExecFloat.Binary.ofNatBits (o.word S n + 1#32).toNat, ()) := by
  have hlt : n < 2 ^ 32 := hn ▸ bits32_lt x
  have hu : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have ha : (BitVec.ofNat 32 n &&& 0x7fffffff#32).toNat = n % 2 ^ 31 := word_abs_toNat _ hlt
  have hS' : (BitVec.ofNat 32 S).toNat = S := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hS.trans (by norm_num))
  have hw (ax : BitVec 32) (hax : ax = BitVec.ofNat 32 n &&& 0x7fffffff#32) (near far : BitVec 32)
      (h1 : near = o.nearIR.evalM m pool (.cons ax (.cons (BitVec.ofNat 32 n) (.cons x .nil))))
      (h2 : far = o.farIR.evalM m pool (.cons near (.cons ax (.cons (BitVec.ofNat 32 n) (.cons x .nil))))) :
      (if decide (ax.toNat < (BitVec.ofNat 32 S).toNat) = true then near else far) = o.word S n := by
    subst hax
    rw [ha, hS']
    unfold Outer.word
    simp only [decide_eq_true_eq]
    refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
    · rw [h1]; unfold Outer.nearIR
      cases o.base <;> cases o.down <;> rfl
    · rw [h2]; unfold Outer.farIR
      split_ifs with e h h
      · exact e
      · rfl
      · simp only [Exp.evalM, Env.get]
        rw [ite_eq_left (decide_eq_true (by rw [hu]; exact h))]
      · simp only [Exp.evalM, Env.get]
        rw [ite_eq_right (by rw [hu, decide_eq_true_eq]; exact h)]
  unfold outerIR
  cases o.odd <;>
  · simp only [Exp.evalM, Env.get, hn, Bool.false_eq_true, ite_true, ite_false]
    rw [hw _ rfl _ _ rfl rfl]

/-- **What `outerFn` returns** in any mode: what `slow` does, or, for a finite `x ≠ 0`, strict ends of `F x`, if
its magnitude lies in the cell of `W`. -/
theorem outerFn_or {o : Outer} {S B : ℕ} (hS : 2 ^ 23 ≤ S) (hSB : S < B) (hB : B < 0x7f800000)
    (hb : ∀ w, o.base = some w → 0 < w.toNat) {F : ℝ → ℝ}
    (ht : ∀ x (neg : Bool), 0 < x → x < wordAbs32 S → ∀ w, 0 < w → wordVal w = x →
      InCell (o.low true neg w) (if o.odd && neg then -F (if neg then -x else x) else F (if neg then -x else x)))
    (hf : ∀ x (neg : Bool), wordAbs32 B ≤ x → InCell (o.low false neg 0)
      (if o.odd && neg then -F (if neg then -x else x) else F (if neg then -x else x)))
    (mid : Bool) (slow : Fn1I) (slowName name : String) (m : Mode) (x : Binary32) :
    (outerFn o S B mid slow slowName name).runM m x = slow.runM m x ∨ Fin32 x ∧ val x ≠ 0 ∧
      EnclX ((outerFn o S B mid slow slowName name).runM m x).1 ((outerFn o S B mid slow slowName name).runM m x).2
        (F (val x)) := by
  have hrun : (outerFn o S B mid slow slowName name).runM m x = slow.runM m x ∨
      (outerFn o S B mid slow slowName name).runM m x = if (outerCond S B).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true then
        (((outerIR o S).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
          ((outerIR o S).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1)
      else slow.runM m x := by
    unfold outerFn Fn1I.runM
    cases mid
    · right
      simp only [Bool.cond_false, Exp.evalM]
      split_ifs <;> rfl
    · simp only [Bool.cond_true, Exp.evalM]
      by_cases h1 : decide (BitVec.toNat ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) -
          BitVec.ofNat 32 S) < (BitVec.ofNat 32 (B - S)).toNat) = true
      · left; exact congrArg (fun r : Binary32 × Binary32 × Unit => (r.1, r.2.1)) (ite_eq_left h1)
      · right
        refine (congrArg (fun r : Binary32 × Binary32 × Unit => (r.1, r.2.1)) (ite_eq_right h1)).trans ?_
        split_ifs <;> rfl
  rcases hrun with e | hrun
  · exact .inl e
  rw [hrun]
  split_ifs with h
  swap
  · exact .inl rfl
  right
  obtain ⟨hr, h0, h1⟩ := (outerCond_iff m _ x hSB hB).1 h
  obtain ⟨n, hn⟩ : ∃ n, ExecFloat.Binary.toNatBits x = n := ⟨_, rfl⟩
  have hx : Fin32 x := fin_of_magword h1
  obtain ⟨s1, s2, s3, -⟩ := val_word_sign x hx
  have hv0 := s3 h0.ne'
  refine ⟨hx, hv0, ?_⟩
  have hlt : n < 2 ^ 32 := hn ▸ bits32_lt x
  have hu : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hm : wordVal (n % 2 ^ 31) = |val x| := by
    rw [← val_abs hx, val_eq_wordVal (abs_fin hx) (by rw [toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num)),
      toNatBits_abs32, hn]
  obtain ⟨c1, c2, c3⟩ := word_cmp32 hx hS
  obtain ⟨d1, d2, d3⟩ := word_cmp32 hx (hS.trans hSB.le)
  rw [hn] at hr h0 s1 s2 c1 d2 d3
  have hsgn : (if decide (2 ^ 31 ≤ n) = true then -|val x| else |val x|) = val x := by
    simp only [decide_eq_true_eq]
    split_ifs with hs
    · rw [abs_of_nonpos (s2 hs), neg_neg]
    · exact abs_of_nonneg (s1 (not_le.1 hs))
  -- the magnitude lies in the cell of the word
  have hcell : InCell (o.word S n).toNat (if o.odd && decide (2 ^ 31 ≤ n) then -F (val x) else F (val x)) := by
    rw [word_low o S hlt h0 hb]
    by_cases hc : n % 2 ^ 31 < S
    · have := ht |val x| (decide (2 ^ 31 ≤ n)) (abs_pos.2 hv0) (c1 hc) _ h0 hm
      rw [hsgn] at this
      convert this using 2
      exact decide_eq_true hc
    · have hge : wordAbs32 B ≤ |val x| := by
        rcases (hr.resolve_left hc).eq_or_lt with h | h
        · exact (d2 h.symm).ge
        · exact (d3 h).le
      have := hf |val x| (decide (2 ^ 31 ≤ n)) hge
      rw [hsgn] at this
      convert this using 1
      unfold Outer.low; simp only [hc, decide_false, Bool.false_eq_true, ite_false]
  have hw : (o.word S n).toNat < 0x7f800000 := by
    rcases hcell with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rw [outerIR_eval o (hSB.trans (hB.trans (by norm_num))) m _ x hn]
  cases hodd : o.odd with
  | false =>
    rw [hodd] at hcell
    have := hcell.enclX false
    simp only [Bool.false_and, Bool.false_eq_true, ite_false] at this ⊢
    rwa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  | true =>
    rw [hodd] at hcell
    have := hcell.enclX (decide (2 ^ 31 ≤ n))
    obtain ⟨e1, e2⟩ := sign_words (u := BitVec.ofNat 32 n) hw
    rw [hu] at e1 e2
    simp only [Bool.true_and, decide_eq_true_eq, ite_true] at this ⊢
    rw [e1, e2]
    convert this using 1
    split_ifs
    · exact (neg_neg _).symm
    · rfl

/-! ## The cells next to a tiny `x`, and the constants -/

/-- Rounding steps of a magnitude: the next word is above `t·(1 + 2^-24)`, the one below at most
`t·(1 - 2^-24)`. -/
theorem wordVal_step (w : ℕ) (h : 0 < w) :
    wordVal w * (1 + 1 / 2 ^ 24) < wordVal (w + 1) ∧ wordVal (w - 1) ≤ wordVal w * (1 - 1 / 2 ^ 24) := by
  constructor
  · obtain ⟨M, J, -, -, h1, h2, h3⟩ := wordVal_next w
    have hM : (M : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast h1
    rw [h2, h3, mul_right_comm]
    exact mul_lt_mul_of_pos_right (by linarith only [hM]) (two_zpow_pos J)
  · obtain ⟨M, J, -, -, h1, h2, h3⟩ := wordVal_next (w - 1)
    have hM : (M : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast h1
    rw [Nat.sub_add_cancel h] at h3
    rw [h2, h3, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hM]) (two_zpow_pos J).le

/-- The values of the constant words. -/
theorem wordVal_consts : wordVal 0x3f800000 = 1 ∧ wordVal 0x3f800001 = 1 + 1 / 2 ^ 23 ∧
    wordVal 0x3f7fffff = 1 - 1 / 2 ^ 24 ∧ wordVal 0 = 0 ∧ wordVal 1 = 2 ^ (-149 : ℤ) := by
  unfold wordVal wordAbs32; norm_num

end Mathri.F32
