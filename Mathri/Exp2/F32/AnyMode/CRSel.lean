/-
`e2SelFn`: the family's ends around a correctly rounded program `f` that takes every input without
a branch on where `x` lies (`QuickInst.crNoFma`). The hot path of `f`, which its first test keeps
inside the ends, stays as it is. The result of the other path is replaced by two selects, from `hi`
up by `+∞` and below `lo` by `+0`. It returns what the shell `e2FGW hi lo` around `f` does, and
`f`'s NaN on NaN.
-/
module

public import Mathri.Exp2.F32.AnyMode.Fn
public import Mathri.F32.Quick
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F32 (inf32 zero32)

private theorem sub_toNat (u c : ℕ) (hu : u < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 u - BitVec.ofNat 32 c).toNat = if c ≤ u then u - c else u + 2 ^ 32 - c := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu,
    Nat.mod_eq_of_lt hc]
  split <;> omega

/-- The two tests on the word `u`. -/
private theorem tests {u hi lo : ℕ} (hu : u < 2 ^ 32) (h1 : hi < 0x7f800000)
    (l0 : 2 ^ 31 ≤ lo) (l1 : lo < 0xff800000) :
    ((BitVec.ofNat 32 u - BitVec.ofNat 32 (lo + 1)).toNat <
        (BitVec.ofNat 32 (0xff800001 - (lo + 1))).toNat ↔ lo < u ∧ u ≤ 0xff800000) ∧
    ((BitVec.ofNat 32 u - BitVec.ofNat 32 hi).toNat <
        (BitVec.ofNat 32 (0x7f800001 - hi)).toNat ↔ hi ≤ u ∧ u ≤ 0x7f800000) := by
  rw [sub_toNat u (lo + 1) hu (by omega), sub_toNat u hi hu (by omega), BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0xff800001 - (lo + 1) < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 0x7f800001 - hi < 2 ^ 32)]
  constructor <;> split <;> omega

/-- The ends by selects: `v# 0` is the program's result, `r` finds `x` among the bindings
around it. -/
def e2Sel (hi lo : Nat) {Γ : List Ty} (r : Ren [.f32] Γ) : (t : Ty) → Exp (t :: Γ) t
  | .f32 =>
    .let_ "big" (.ult (.isub (.bits (.var (.succ (r .zero)))) (.word (BitVec.ofNat 32 hi)))
      (.word (BitVec.ofNat 32 (0x7f800001 - hi)))) <|
    .let_ "r" (.ite (v# 0) (.ofBits (.word 0x7f800000#32)) (v# 1)) <|
    .let_ "small" (.ult (.isub (.bits (.var (.succ (.succ (.succ (r .zero))))))
      (.word (BitVec.ofNat 32 (lo + 1)))) (.word (BitVec.ofNat 32 (0xff800001 - (lo + 1))))) <|
    .ite (v# 0) (.f32 0) (v# 1)
  | _ => v# 0

/-- `e` with the ends after its slow path, the second arm of its first choice. -/
def e2Ends (hi lo : Nat) : {Γ : List Ty} → {t : Ty} → Ren [.f32] Γ → Exp Γ t → Exp Γ t
  | _, _, r, .let_ nm e b => .let_ nm e (e2Ends hi lo (fun v => .succ (r v)) b)
  | _, _, r, .note n e => .note n (e2Ends hi lo r e)
  | _, t, r, .ite c a b => .ite c a (.let_ "y" b (e2Sel hi lo r t))
  | _, t, r, e => .let_ "y" e (e2Sel hi lo r t)

/-- What `e2Sel` gives for the result `y`. -/
def e2SelS (hi lo : Nat) (x : Binary32) : (t : Ty) → t.denote → t.denote
  | .f32, y =>
    if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - BitVec.ofNat 32 (lo + 1)).toNat <
        (BitVec.ofNat 32 (0xff800001 - (lo + 1))).toNat
    then (ExecFloat.Binary.ofNatBits 0 : Binary32)
    else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - BitVec.ofNat 32 hi).toNat <
        (BitVec.ofNat 32 (0x7f800001 - hi)).toNat
    then (ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat : Binary32) else y
  | .bool, y | .bv _, y | .f64, y | .tup _, y => y

private theorem e2Sel_evalM (m : Mode) (pool : Nat → Binary32) (hi lo : Nat) {Γ : List Ty}
    (r : Ren [.f32] Γ) (σ : Env Γ) (x : Binary32) (h : Env.get σ (r .zero) = x)
    (hp : pool 0 = ExecFloat.Binary.ofNatBits 0) (t : Ty) (y : t.denote) :
    (e2Sel hi lo r t).evalM m pool (.cons y σ) = e2SelS hi lo x t y := by
  cases t <;> try rfl
  subst h
  simp only [e2Sel, e2SelS, Exp.evalM, Env.get, hp, decide_eq_true_eq]

private theorem e2Ends_evalM (m : Mode) (pool : Nat → Binary32) (hi lo : Nat) (x : Binary32)
    (hp : pool 0 = ExecFloat.Binary.ofNatBits 0) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ (r : Ren [.f32] Γ) (σ : Env Γ), Env.get σ (r .zero) = x →
      (e2Ends hi lo r e).evalM m pool σ = if e.testM m pool σ = some true then e.evalM m pool σ
        else e2SelS hi lo x t (e.evalM m pool σ) := by
  induction e with
  | let_ nm e b _ ihb =>
    intro r σ h
    simp only [e2Ends, Exp.evalM, Exp.testM]
    exact ihb _ _ h
  | note n e ih =>
    intro r σ h
    simp only [e2Ends, Exp.evalM, Exp.testM]
    exact ih r σ h
  | ite c a b _ _ _ =>
    intro r σ h
    simp only [e2Ends, Exp.evalM, Exp.testM, Option.some.injEq]
    split
    · rfl
    · exact e2Sel_evalM m pool hi lo r σ x h hp _ _
  | _ =>
    intro r σ h
    first
      | (simp only [e2Ends, Exp.evalM, Exp.testM, reduceCtorEq, ite_false]; done)
      | (simp only [e2Ends, Exp.evalM, Exp.testM, reduceCtorEq, ite_false]
         exact e2Sel_evalM m pool hi lo r σ x h hp _ _)

/-- `f` with the ends after its slow path. -/
def e2SelFn (hi lo : Nat) (f : Fn1) (name : String) : Fn1 :=
  ⟨name, .note (.rem "the correctly rounded program. Its hot path keeps inside the") <|
    .note (.rem "family's ends; after the other one they are applied by selects.") <|
    e2Ends hi lo (fun v => v) f.body⟩

/-- The first test of `f` holds only for `|x|`'s word below `B`, which the ends leave alone. -/
def Below (B : ℕ) (f : Fn1) : Prop :=
  ∀ (m : Mode) (pool : Nat → Binary32) (x : Binary32),
    f.body.testM m pool (.cons x .nil) = some true → ExecFloat.Binary.toNatBits x % 2 ^ 31 < B

theorem e2SelFn_runM (m : Mode) {hi lo B : Nat} (hB : B ≤ hi) (hB2 : 2 ^ 31 + B ≤ lo)
    (h1 : hi < 0x7f800000) (l1 : lo < 0xff800000) {f : Fn1} (hf : Below B f) (name : String)
    (x : Binary32) :
    (e2SelFn hi lo f name).runM m x = e2SelS hi lo x .f32 (f.runM m x) := by
  have e : (e2SelFn hi lo f name).runM m x = (e2Ends hi lo (fun v => v) f.body).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := rfl
  rw [e, e2Ends_evalM m _ hi lo x rfl f.body _ _ rfl]
  split
  · rename_i ht
    have hx := hf m _ x ht
    have hu := F32.bits32_lt x
    obtain ⟨t1, t2⟩ := tests (hi := hi) (lo := lo) hu h1 (by omega) l1
    unfold e2SelS
    simp only [t1, t2]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  · rfl

/-- The value of the finite word `c ≥ 2^23` against a finite `x` of the same sign. -/
private theorem abs_of_word {c : ℕ} (hc : 2 ^ 23 ≤ c) (hc2 : c < 0x7f800000) (s : ℕ) (hs : s ≤ 1) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits (s * 2 ^ 31 + c) : Binary32) ∧
      |F32.val (ExecFloat.Binary.ofNatBits (s * 2 ^ 31 + c) : Binary32)| = F32.wordAbs32 c := by
  have hb := F32.toNatBits_ofNatBits32 (s * 2 ^ 31 + c) (by omega)
  have hm : (s * 2 ^ 31 + c) % 2 ^ 31 = c := by omega
  have hf : F32.Fin32 (ExecFloat.Binary.ofNatBits (s * 2 ^ 31 + c) : Binary32) :=
    (F32.fin_iff_word _).2 (by rw [hb]; omega)
  refine ⟨hf, ?_⟩
  rw [F32.abs_val_word hf (by rw [hb, hm]; exact hc), hb, hm]

/-- The two comparisons at the finite ends, expressed on the input word. The positive end
is excluded and the negative end is included. -/
theorem e2Limits_iff {hi lo : ℕ} (h0 : 2 ^ 23 ≤ hi) (h1 : hi < 0x7f800000)
    (l0 : 2 ^ 31 + 2 ^ 23 ≤ lo) (l1 : lo < 0xff800000) {x : Binary32} (hxf : F32.Fin32 x) :
    (x < (ExecFloat.Binary.ofNatBits hi : Binary32) ↔
      ExecFloat.Binary.toNatBits x < hi ∨ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) ∧
    (x < (ExecFloat.Binary.ofNatBits lo : Binary32) ↔ lo < ExecFloat.Binary.toNatBits x) := by
  have hu := F32.bits32_lt x
  obtain ⟨hHf, hHa⟩ := abs_of_word h0 h1 0 (by omega)
  obtain ⟨hLf, hLa⟩ := abs_of_word (c := lo - 2 ^ 31) (by omega) (by omega) 1 (by omega)
  rw [zero_mul, zero_add] at hHf hHa
  rw [show 1 * 2 ^ 31 + (lo - 2 ^ 31) = lo by omega] at hLf hLa
  have hHs := F32.val_word_sign _ hHf
  have hLs := F32.val_word_sign _ hLf
  rw [F32.toNatBits_ofNatBits32 _ (by omega : hi < 2 ^ 32)] at hHs
  rw [F32.toNatBits_ofNatBits32 _ (by omega : lo < 2 ^ 32)] at hLs
  have hH : F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) = F32.wordAbs32 hi := by
    rw [← hHa, abs_of_nonneg (hHs.1 (by omega))]
  have hL : F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) = -F32.wordAbs32 (lo - 2 ^ 31) := by
    rw [← hLa, abs_of_nonpos (hLs.2.1 (by omega)), neg_neg]
  have hHp : 0 < F32.wordAbs32 hi := by
    rw [← hH]; exact lt_of_le_of_ne (hHs.1 (by omega)) (Ne.symm (hHs.2.2.1 (by omega)))
  have hLp : 0 < F32.wordAbs32 (lo - 2 ^ 31) := by
    have h : F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) < 0 :=
      lt_of_le_of_ne (hLs.2.1 (by omega)) (hLs.2.2.1 (by omega))
    rw [hL] at h; linarith only [h]
  have hxs := F32.val_word_sign x hxf
  simp only [F32.lt_iff hxf hHf, F32.lt_iff hxf hLf, hH, hL]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hv := hxs.1 hs
    have c := F32.word_cmp32 hxf h0
    rw [abs_of_nonneg hv, Nat.mod_eq_of_lt hs] at c
    constructor
    · constructor
      · intro h
        refine Or.inl (lt_of_not_ge fun hh => ?_)
        rcases hh.eq_or_lt with e | lt
        · exact (c.2.1 e.symm).not_lt h
        · exact (c.2.2 lt).asymm h
      · intro h
        exact c.1 (by omega)
    · exact iff_of_false (by linarith only [hv, hLp]) (by omega)
  · have hv := hxs.2.1 (by omega)
    have c := F32.word_cmp32 hxf (c := lo - 2 ^ 31) (by omega)
    rw [abs_of_nonpos hv] at c
    constructor
    · exact iff_of_true (by linarith only [hv, hHp]) (by omega)
    · rw [lt_neg]
      constructor
      · intro h
        refine lt_of_not_ge fun hh => ?_
        rcases hh.eq_or_lt with e | lt
        · exact (c.2.1 (by omega)).symm.not_lt h
        · exact (c.1 (by omega)).asymm h
      · intro h
        exact c.2.2 (by omega)

/-- **The selects are the shell** on every input but NaN. -/
theorem e2SelFn_eq (m : Mode) {hi lo : ℕ} (h0 : 2 ^ 23 ≤ hi) (h1 : hi < 0x7f800000)
    (l0 : 2 ^ 31 + 2 ^ 23 ≤ lo) (l1 : lo < 0xff800000) {B : ℕ} (hB : B ≤ hi) (hB2 : 2 ^ 31 + B ≤ lo)
    {f : Fn1} (hf : Below B f) (name : String) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = false) :
    (e2SelFn hi lo f name).runM m x = e2FGW hi lo (f.runM m) x := by
  have hu := F32.bits32_lt x
  obtain ⟨t1, t2⟩ := tests (hi := hi) (lo := lo) hu h1 (by omega) l1
  have hn := F32.word_not_nan hx
  rw [e2SelFn_runM m hB hB2 h1 l1 hf]
  unfold e2SelS
  simp only [t1, t2]
  unfold e2FGW
  rw [F32.word_abs_toNat _ hu, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  generalize hy : f.runM m x = y
  by_cases hfin : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000
  · have hxf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    obtain ⟨hh, hl⟩ := e2Limits_iff h0 h1 l0 l1 hxf
    rw [ite_eq_left hfin]
    simp only [hh, hl]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right hfin]
    have he : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
        ExecFloat.Binary.toNatBits x = 0xff800000 := by omega
    rcases he with e | e <;> rw [e]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl]
    · rw [ite_eq_left (by omega), ite_eq_right (by decide), ite_eq_left rfl]

/-- On NaN the selects keep `f`'s result. -/
theorem e2SelFn_nan (m : Mode) {hi lo : ℕ} (h1 : hi < 0x7f800000)
    (l1 : lo < 0xff800000) {B : ℕ} (hB : B ≤ hi) (hB2 : 2 ^ 31 + B ≤ lo)
    {f : Fn1} (hf : Below B f) (name : String) {x : Binary32}
    (hn : ExecFloat.Binary.isNaN x = true) :
    (e2SelFn hi lo f name).runM m x = f.runM m x := by
  have hx : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 hc) with h | h
    · exact F32.nan_not_fin hn ((F32.fin_iff_word x).2 (by omega))
    · rw [(F32.inf_of_magword h).2] at hn; exact Bool.noConfusion hn
  have hu := F32.bits32_lt x
  obtain ⟨t1, t2⟩ := tests (hi := hi) (lo := lo) hu h1 (by omega) l1
  rw [e2SelFn_runM m hB hB2 h1 l1 hf]
  unfold e2SelS
  simp only [t1, t2]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end Mathri.Exp2
