/-
The ends of a binary32 interval version from a binary64 kernel value `v` that is no binary32, by
one comparison and two selects (`tail2IR`, its model `tail2FM`), in any rounding mode `m`:

    c = rnd(v) in m;  b = bits(c);  d = 1 for c ≥ +0, -1 (all ones) for c ≤ -0
    v < c  →  [b - d, b] = [c⁻, c]
    v > c  →  [b, b + d] = [c, c⁺]

`Mathri.F32.tailFM` reads the side from the sign of `v - c` and also gives `[c, c]` at `v = c`;
where `v` is no binary32 the two agree (`tail2FM_eq`): `v - c` is nonzero of the sign of the exact
difference (`sub_rndM_sign`). A value strictly inside a cell of the 25-bit grid is none
(`tail2FM_eq_cell`), so the CellPoly interval versions can use it (`cpTail2IR`,
`tail2M_enclX_cell_signed`, `enclX2_of_margin`). In C the choice is two selects (`?:`) on one
comparison, where `tailFM` needs a subtraction and a chain of integer operations.
-/
module

public import Mathri.F32.CellInSigned
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- The ends from a binary64 `v` that is no binary32, every operation rounding in `m`. -/
def tail2FM (m : Mode) (v : Binary64) : Ends32 :=
  let c := F64.rndM m v
  let wc := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)
  let d := (0#32 - (wc >>> 31)) ||| 1#32
  let lo := wc - d
  let hi := wc + d
  let t := decide (v < F64.extM m c)
  (ExecFloat.Binary.ofNatBits (if t then lo else wc).toNat,
    ExecFloat.Binary.ofNatBits (if t then wc else hi).toNat, ())

/-- `tail2FM` as a program, on the binary64 `v` in front of the context. Both ends are named
before the choice, so that each is a select. -/
def tail2IR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  -- c: [c, v, …]
  .note (.rem "Ends around the double v, which is no float: c = v rounded to float; the") <|
  .note (.rem "ends are [c - ulp, c] if v < c, else [c, c + ulp], by stepping its bits.") <|
  .let_ "c" (.rnd (v# 0))
  -- wc: [wc, c, v, …]
  (.let_ "wc" (.bits (v# 0))
  -- d: [d, wc, c, v, …]
  (.let_ "d" (.or (.isub (.word 0#32) (.shr (v# 0) 31)) (.word 1#32))
  -- lo: [lo, d, wc, c, v, …]
  (.let_ "lo" (.isub (v# 1) (v# 0))
  -- hi: [hi, lo, d, wc, c, v, …]
  (.let_ "hi" (.iadd (v# 2) (v# 1))
  -- t: [t, hi, lo, d, wc, c, v, …]
  (.let_ "t" (.lt64 (v# 5) (.ext (v# 4)))
    (.tcons (.ofBits (.ite (v# 0) (v# 2) (v# 4)))
      (.tcons (.ofBits (.ite (v# 0) (v# 4) (v# 1))) .tnil)))))))

theorem tail2IR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (tail2IR (Γ := Γ)).evalM m pool (.cons v ρ) = tail2FM m v :=
  rfl

/-! ## It agrees with `tailFM` off the binary32 values -/

private theorem nz_one (we : BitVec 64) (h : we &&& 0x7fffffffffffffff#64 ≠ 0) :
    ((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63 = 1#64 := by
  have hm := F64.and_mask we
  have h0 : (we &&& 0x7fffffffffffffff#64).toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have hw := we.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hm] at *
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at *
  omega

private theorem sgn_zero (we : BitVec 64) (h : we < 0x8000000000000000#64) : we >>> 63 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.lt_def] at h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at *
  omega

private theorem sgn_one (we : BitVec 64) (h : ¬ we < 0x8000000000000000#64) :
    we >>> 63 = 1#64 := by
  have hw := we.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.lt_def] at h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at *
  omega

private theorem sgn32 (wc : BitVec 32) : wc >>> 31 = 0#32 ∨ wc >>> 31 = 1#32 := by
  have hw := wc.isLt
  have : (wc >>> 31).toNat = 0 ∨ (wc >>> 31).toNat = 1 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  rcases this with h | h
  · exact .inl (BitVec.eq_of_toNat_eq h)
  · exact .inr (BitVec.eq_of_toNat_eq h)

private theorem steps (wc : BitVec 32) :
    wc - ((((1#64 + 1#64) >>> 1).setWidth 32 ^^^ (0#32 - (wc >>> 31))) - (0#32 - (wc >>> 31))) =
        wc - ((0#32 - (wc >>> 31)) ||| 1#32) ∧
      wc + (((1#64 - (1#64 + 1#64) >>> 1).setWidth 32 ^^^ (0#32 - (wc >>> 31))) -
        (0#32 - (wc >>> 31))) = wc ∧
      wc - ((((1#64 + 0#64) >>> 1).setWidth 32 ^^^ (0#32 - (wc >>> 31))) - (0#32 - (wc >>> 31))) =
        wc ∧
      wc + (((1#64 - (1#64 + 0#64) >>> 1).setWidth 32 ^^^ (0#32 - (wc >>> 31))) -
        (0#32 - (wc >>> 31))) = wc + ((0#32 - (wc >>> 31)) ||| 1#32) := by
  rcases sgn32 wc with h | h <;> rw [h] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- **The two tails agree** where `v` is no binary32 (`c = rnd(v)` finite, `v ≠ c`). -/
theorem tail2FM_eq (m : Mode) {v : Binary64} (hv : F64.Fin64 v) (hc : Fin32 (F64.rndM m v))
    (hr : |F64.val v - val (F64.rndM m v)| ≤ 2 ^ (1023 : ℤ))
    (hne : F64.val v ≠ val (F64.rndM m v)) : tail2FM m v = tailFM m v := by
  obtain ⟨-, hs⟩ := sub_rndM_sign m hv hc hr
  obtain ⟨fe, ve⟩ := F64.extM_spec m hc
  have ht : (v < F64.extM m (F64.rndM m v)) ↔ F64.val v < val (F64.rndM m v) := by
    rw [F64.lt_iff hv fe, ve]
  unfold tail2FM tailFM
  dsimp only
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (F64.sub64M m v (F64.extM m (F64.rndM m v)))) = we at hs ⊢
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (F64.rndM m v)) = wc
  have hz : we &&& 0x7fffffffffffffff#64 ≠ 0 := fun h => hne (sub_eq_zero.1 (hs.1 h))
  rw [nz_one we hz]
  rcases lt_or_gt_of_ne hne with h | h
  · have hb : decide (v < F64.extM m (F64.rndM m v)) = true := decide_eq_true (ht.2 h)
    have hn : ¬ we < 0x8000000000000000#64 := fun h' => by
      have := hs.2.1 hz h'; linarith only [this, h]
    simp only [hb, ite_true, sgn_one we hn, (steps wc).1, (steps wc).2.1]
  · have hb : decide (v < F64.extM m (F64.rndM m v)) = false :=
      decide_eq_false fun h' => by have := ht.1 h'; linarith only [this, h]
    have hp : we < 0x8000000000000000#64 := by
      by_contra h'; have := hs.2.2 hz h'; linarith only [this, h]
    simp only [hb, Bool.false_eq_true, ite_false, sgn_zero we hp, (steps wc).2.2.1,
      (steps wc).2.2.2]

/-- **The two tails agree strictly inside a cell** of the 25-bit grid (signed, `|v| ≤ maxR`). -/
theorem tail2FM_eq_cell (m : Mode) {v : Binary64} {n : ℕ} (hv : F64.Fin64 v)
    (hmax : |F64.val v| ≤ maxR) (hv1 : g25 n < |F64.val v|) (hv2 : |F64.val v| < g25 (n + 1)) :
    tail2FM m v = tailFM m v := by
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
  refine tail2FM_eq m hv hc ?_ ?_
  · calc |F64.val v - val (F64.rndM m v)| ≤ |F64.val v| + |val (F64.rndM m v)| := abs_sub _ _
      _ ≤ 2 ^ (1023 : ℤ) := by rw [e]; linarith only [hmax, hcmax, hm]
  · intro h
    rcases le_or_gt 0 (val (F64.rndM m v)) with h0 | h0
    · rw [h, abs_of_nonneg h0] at hv1 hv2
      exact no_float_in_cell hc hv1 hv2
    · rw [h, abs_of_neg h0, ← val_neg hc] at hv1 hv2
      exact no_float_in_cell (neg_fin hc) hv1 hv2

/-- `tailM_enclX_cell_signed` for `tail2FM`. -/
theorem tail2M_enclX_cell_signed (m : Mode) {v : Binary64} {f : ℝ} {n : ℕ} (hv : F64.Fin64 v)
    (hmax : |F64.val v| ≤ maxR) (hf : 2 ^ (-149 : ℤ) ≤ |f|) (hs : F64.val v < 0 ↔ f < 0)
    (hv1 : g25 n < |F64.val v|) (hv2 : |F64.val v| < g25 (n + 1)) (hf1 : g25 n < |f|)
    (hf2 : |f| < g25 (n + 1)) :
    EnclX (tail2FM m v).1 (tail2FM m v).2.1 f := by
  rw [tail2FM_eq_cell m hv hmax hv1 hv2]
  exact tailM_enclX_cell_signed m hv hmax hf hs hv1 hv2 hf1 hf2

/-- `enclX_of_margin` for `tail2FM`. -/
theorem enclX2_of_margin (m : Mode) {v : Binary64} (hv : F64.Fin64 v) {f b : ℝ} {n : ℕ}
    (hb : |F64.val v - f| < b) (hbf : b ≤ |f|) (hfm : |f| + b ≤ maxR)
    (hf : 2 ^ (-149 : ℤ) ≤ |f|) (h1 : g25 n < |f| - b) (h2 : |f| + b < g25 (n + 1)) :
    EnclX (tail2FM m v).1 (tail2FM m v).2.1 f := by
  have ha := abs_sub_abs_le_abs_sub (F64.val v) f
  have hb' := abs_sub_abs_le_abs_sub f (F64.val v)
  rw [abs_sub_comm] at hb'
  rw [tail2FM_eq_cell m hv (n := n) (by linarith) (by linarith) (by linarith)]
  exact enclX_of_margin m hv hb hbf hfm hf h1 h2

/-! ## With the exceptions of a CellPoly program -/

/-- `cpTailFM` with `tail2FM`. -/
def cpTail2FM (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (v : Binary64) : Ends32 :=
  match cpLook E ux with
  | some z => tail2FM m (F64.f64w z)
  | none => tail2FM m v

/-- `cpTailIR` with `tail2IR`. -/
def cpTail2IR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f64) :
    Exp (.u32 :: Γ) (.tup [.f32, .f32]) :=
  match E with
  | [] => .let_ "v" k tail2IR
  | _ :: _ =>
    .note (.rem "Hard input: ends from its listed double; else from the kernel.") <|
    .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.let_ "z" (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H))) tail2IR) (.let_ "v" k tail2IR)

/-- `cpTailIR_evalM` for `cpTail2IR`. -/
theorem cpTail2IR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp (.u32 :: Γ) .f64) (ux : BitVec 32) (ρ : Env Γ) :
    (cpTail2IR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      cpTail2FM m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  unfold cpTail2FM
  cases E with
  | nil => exact tail2IR_evalM m _ _ _
  | cons p l =>
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [cpTail2IR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq, tail2IR_evalM]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ux).toNat 0 = ux
    · rw [ite_eq_left hk] at hL
      rw [ite_eq_left hk]
      cases hz : cpLook (p :: l) ux with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, -, e⟩ := cpLook_some' hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
    · rw [ite_eq_right hk] at hL
      rw [ite_eq_right hk]
      cases hz : cpLook (p :: l) ux with
      | none => rfl
      | some z => rw [hz] at hL; simp at hL

end Mathri.F32
