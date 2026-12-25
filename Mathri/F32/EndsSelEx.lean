/-
The ends of a binary32 interval version from any binary64 kernel value `v`, by two comparisons and
two selects (`tail3IR`, its model `tail3FM`), in any rounding mode `m`:

    c = rnd(v) in m;  b = bits(c);  d = 1 for c ≥ +0, -1 (all ones) for c ≤ -0
    lo = v < c ? b - d : b,  hi = c < v ? b + d : b

It is `Mathri.F32.tailFM` wherever `c` is finite and `|v - c| ≤ 2^1023` (`tail3FM_eq`), `[c, c]` at
`v = c` included, where `Mathri.F32.tail2FM` (one comparison) gives `[c, c⁺]`; in C one more
comparison than `tail2FM`, where `tailFM` needs a subtraction and a chain of integer operations.
-/
module

public import Mathri.F32.EndsSel
import Mathri.F64.Ops
import Mathri.F64.Interval

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The ends from a binary64 `v`, every operation rounding in `m`. -/
def tail3FM (m : Mode) (v : Binary64) : Ends32 :=
  let c := F64.rndM m v
  let wc := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)
  let d := (0#32 - (wc >>> 31)) ||| 1#32
  let lo := wc - d
  let hi := wc + d
  let e := F64.extM m c
  let t := decide (v < e)
  let u := decide (e < v)
  (ExecFloat.Binary.ofNatBits (if t then lo else wc).toNat,
    ExecFloat.Binary.ofNatBits (if u then hi else wc).toNat, ())

/-- `tail3FM` as a program, on the binary64 `v` in front of the context. -/
def tail3IR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  -- c: [c, v, …]
  .note (.rem "Ends around the double v: c = v rounded to float; lo steps one float below c") <|
  .note (.rem "if v < c, hi one float above c if c < v. [c, c] when v = c.") <|
  .let_ "c" (.rnd (v# 0))
  -- wc: [wc, c, v, …]
  (.let_ "wc" (.bits (v# 0))
  -- d: [d, wc, c, v, …]
  (.let_ "d" (.or (.isub (.word 0#32) (.shr (v# 0) 31)) (.word 1#32))
  -- lo: [lo, d, wc, c, v, …]
  (.let_ "lo" (.isub (v# 1) (v# 0))
  -- hi: [hi, lo, d, wc, c, v, …]
  (.let_ "hi" (.iadd (v# 2) (v# 1))
  -- e: [e, hi, lo, d, wc, c, v, …]
  (.let_ "e" (.ext (v# 4))
  -- t: [t, e, hi, lo, d, wc, c, v, …]
  (.let_ "t" (.lt64 (v# 6) (v# 0))
  -- u: [u, t, e, hi, lo, d, wc, c, v, …]
  (.let_ "u" (.lt64 (v# 1) (v# 7))
    (.tcons (.ofBits (.ite (v# 1) (v# 4) (v# 6)))
      (.tcons (.ofBits (.ite (v# 0) (v# 3) (v# 6))) .tnil)))))))))

theorem tail3IR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (tail3IR (Γ := Γ)).evalM m pool (.cons v ρ) = tail3FM m v :=
  rfl

/-- **`tail3FM` is `tailFM`** where `c = rnd(v)` is finite and `|v - c| ≤ 2^1023`. -/
theorem tail3FM_eq (m : Mode) {v : Binary64} (hv : F64.Fin64 v) (hc : Fin32 (F64.rndM m v))
    (hr : |F64.val v - val (F64.rndM m v)| ≤ 2 ^ (1023 : ℤ)) : tail3FM m v = tailFM m v := by
  obtain ⟨fe, ve⟩ := F64.extM_spec m hc
  have ht : (v < F64.extM m (F64.rndM m v)) ↔ F64.val v < val (F64.rndM m v) := by
    rw [F64.lt_iff hv fe, ve]
  have hu : (F64.extM m (F64.rndM m v) < v) ↔ val (F64.rndM m v) < F64.val v := by
    rw [F64.lt_iff fe hv, ve]
  by_cases hne : F64.val v = val (F64.rndM m v)
  · have hb1 : decide (v < F64.extM m (F64.rndM m v)) = false :=
      decide_eq_false fun h => by have := ht.1 h; linarith only [this, hne]
    have hb2 : decide (F64.extM m (F64.rndM m v) < v) = false :=
      decide_eq_false fun h => by have := hu.1 h; linarith only [this, hne]
    obtain ⟨-, se⟩ := sub_rndM_sign m hv hc hr
    rw [hne, sub_self] at se
    unfold tail3FM tailFM
    dsimp only
    rw [hb1, hb2]
    simp only [Bool.false_eq_true, ite_false]
    set we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (F64.sub64M m v (F64.extM m (F64.rndM m v)))) with hwe
    obtain ⟨t0, -, -⟩ := F64.steps we _ (F64.and_mask we)
    have hz : we &&& 0x7fffffffffffffff#64 = 0 := by
      by_contra hz
      by_cases hlt : we < 0x8000000000000000#64
      · exact lt_irrefl _ (se.2.1 hz hlt)
      · exact lt_irrefl _ (se.2.2 hz hlt)
    obtain ⟨d0, u0⟩ := t0 hz
    rw [u0, d0]
    have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
    rw [e0]
    have hx : ∀ a : BitVec 32, ((0 : BitVec 32) ^^^ a) - a = 0 := fun a => by
      rw [show (0 : BitVec 32) = 0#32 from rfl, BitVec.zero_xor, sub_self]; rfl
    rw [hx, sub_zero, add_zero]
  · rw [← tail2FM_eq m hv hc hr hne]
    unfold tail3FM tail2FM
    dsimp only
    rcases lt_or_gt_of_ne hne with h | h
    · have hb1 : decide (v < F64.extM m (F64.rndM m v)) = true := decide_eq_true (ht.2 h)
      have hb2 : decide (F64.extM m (F64.rndM m v) < v) = false :=
        decide_eq_false fun h' => by have := hu.1 h'; linarith only [this, h]
      rw [hb1, hb2]; rfl
    · have hb1 : decide (v < F64.extM m (F64.rndM m v)) = false :=
        decide_eq_false fun h' => by have := ht.1 h'; linarith only [this, h]
      have hb2 : decide (F64.extM m (F64.rndM m v) < v) = true := decide_eq_true (hu.2 h)
      rw [hb1, hb2]; rfl

/-- `tail3FM_eq` for `|v| ≤ maxR`. -/
theorem tail3FM_eq_max (m : Mode) {v : Binary64} (hv : F64.Fin64 v) (hmax : |F64.val v| ≤ maxR) :
    tail3FM m v = tailFM m v := by
  obtain ⟨hc, hcv⟩ := rndM_roundAt m hv hmax
  have hgM : OnGrid maxR := by
    rw [maxR, posMax_eq]; exact_mod_cast onGrid_of_int 16777215 104 (by norm_num) (by norm_num)
  have hgm : OnGrid (-maxR) := by
    rw [maxR, posMax_eq]
    have := onGrid_of_int (-16777215) 104 (by norm_num) (by norm_num)
    push_cast at this; rwa [neg_mul] at this
  have hcmax : |val (F64.rndM m v)| ≤ maxR := by
    have h1 := Model.roundAt_mono fmt (abs_le.1 hmax).2 m
    have h2 := Model.roundAt_mono fmt (abs_le.1 hmax).1 m
    rw [Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hgM) m, ← hcv] at h1
    rw [Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hgm) m, ← hcv] at h2
    exact abs_le.2 ⟨h2, h1⟩
  have hm : maxR ≤ 2 ^ (1022 : ℤ) := by
    rw [maxR, posMax_eq]
    calc (16777215 : ℝ) * 2 ^ (104 : ℤ) ≤ 2 ^ 128 := by norm_num
      _ = 2 ^ (128 : ℤ) := by norm_num
      _ ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
    rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
  refine tail3FM_eq m hv hc ?_
  calc |F64.val v - val (F64.rndM m v)| ≤ |F64.val v| + |val (F64.rndM m v)| := abs_sub _ _
    _ ≤ 2 ^ (1023 : ℤ) := by rw [e]; linarith only [hmax, hcmax, hm]

end Mathri.F32
