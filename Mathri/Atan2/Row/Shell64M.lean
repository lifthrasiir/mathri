/-
`Mathri.Atan2.Row.rowNear_cases` in any rounding mode: the front of the binary64 programs on the rows takes no
floating-point operation, so its words and rows are those of round-to-nearest. The larger operand is in `[1/2, 1]`.
-/
module

public import Mathri.Atan2.Row.Shell64
public import Mathri.IR.Mode64
import Mathri.F64.Word
import Mathri.F64.Sign
import all Mathri.Atan2.F64.Flat
import all Mathri.Atan2.Row.Shell64

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

theorem flatIR_evalM {τ : Ty} (near : Exp FlatK τ) (rest : Exp Flat τ) (m : Mode) (pool : Nat → Binary32)
    (y x : Binary64) :
    (flatIR near rest).evalM m pool (.cons x (.cons y .nil)) =
      if (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat then
        near.evalM m pool (.cons (flatK (flatHi y x)) (flatEnv y x))
      else rest.evalM m pool (flatEnv y x) := by
  unfold flatEnv flatLo flatHi flatT flatK
  simp only [flatIR, flatLetsIR, Exp.evalM, Env.get, decide_eq_true_eq]

/-- The scaled word of the larger operand is that of a value in `[1/2, 1]`. -/
theorem hi_range {y x : Binary64}
    (h : (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat) :
    1 / 2 ≤ val (d64 (flatHi y x - flatK (flatHi y x)).toNat) ∧
      val (d64 (flatHi y x - flatK (flatHi y x)).toNat) ≤ 1 := by
  have hm : (flatHi y x).toNat < 2 ^ 63 := by unfold flatHi; split_ifs <;> exact absW_lt _
  obtain ⟨h1, h2, -⟩ := flatT_spec hm h
  have hk := flatK_eq (flatHi y x)
  generalize flatHi y x = hi at *
  obtain ⟨hE1, hE2, hE3, hE4⟩ := expo h1 h2
  have hK : (flatK hi).toNat = _ := (congrArg BitVec.toNat hk).trans (flatK_toNat hE4)
  have e : (hi - flatK hi).toNat = 1022 * 2 ^ 52 + hi.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_sub, hK]; omega
  rw [e]
  have l := Nat.mod_lt hi.toNat (show 0 < 2 ^ 52 by norm_num)
  generalize hi.toNat % 2 ^ 52 = r at l
  rw [w64_val_normal (by omega) (by omega)]
  have e1 : (1022 * 2 ^ 52 + r) % 2 ^ 52 = r := by omega
  have e2 : (1022 * 2 ^ 52 + r) / 2 ^ 52 = 1022 := by omega
  unfold wordAbs
  rw [e1, e2]
  have hr : (r : ℝ) < 2 ^ 52 := by exact_mod_cast l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  push_cast
  norm_num only [zpow_neg]
  constructor <;> linarith only [hr, hr0]

end Mathri.Atan2

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Real (atan2R)
open Mathri.IR (Mode)

private theorem fetch64_evalM {K : Tab} (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4) {τ : Ty}
    (tail : Exp Ctx64 τ) {j i : BitVec 32} (hi : i.toNat < 2 ^ 9) (hj : j.toNat < 2 ^ 3)
    (m : Mode) (pool : Nat → Binary32) (h l : BitVec 64) (ρ : Env FlatK) :
    (fetch64 K tail).evalM m pool (.cons (j <<< 1) (.cons (i <<< 1) (.cons h (.cons l ρ)))) =
      tail.evalM m pool (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
        (.cons (d64 h.toNat) (.cons (d64 l.toNat) (.cons (j <<< 1) (.cons (i <<< 1) (.cons h
          (.cons l ρ)))))))))) := by
  have t0 := table_eq hT (by norm_num) hi (k := 0) (by norm_num)
  have t1 := table_eq hT (by norm_num) hi (k := 1) (by norm_num)
  have o0 := table_eq hO (by norm_num) hj (k := 0) (by norm_num)
  have o1 := table_eq hO (by norm_num) hj (k := 1) (by norm_num)
  rw [← t0, ← t1, ← o0, ← o1]
  rfl

private theorem rowNearIR_evalM' (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ) (m : Mode) (pool : Nat → Binary32)
    (y x : Binary64) (k hi lo ax ay ux uy : BitVec 64) (inv : Bool) :
    (rowNearIR K tail).evalM m pool (.cons k (.cons hi (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux
        (.cons uy (.cons x (.cons y .nil)))))))))) =
      (fetch64 K tail).evalM m pool (.cons (octW (hi32 uy) (hi32 ux) inv <<< 1)
        (.cons (rowW64 (lo - k) (hi - k) <<< 1) (.cons (hi - k) (.cons (lo - k) (.cons k
          (.cons hi (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x
            (.cons y .nil)))))))))))))) := by
  simp only [rowNearIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

private theorem rowNearIR_evalM (K : Tab) {τ : Ty} (tail : Exp Ctx64 τ) (m : Mode) (pool : Nat → Binary32)
    (y x : Binary64) (k : BitVec 64) :
    (rowNearIR K tail).evalM m pool (.cons k (flatEnv y x)) =
      (fetch64 K tail).evalM m pool (.cons (octW (hi32 (bits64 y)) (hi32 (bits64 x))
          (decide ((absW x).toNat < (absW y).toNat)) <<< 1)
        (.cons (rowW64 (flatLo y x - k) (flatHi y x - k) <<< 1) (.cons (flatHi y x - k)
          (.cons (flatLo y x - k) (.cons k (flatEnv y x)))))) :=
  rowNearIR_evalM' K tail m pool y x k _ _ _ _ _ _ _

/-- **The program**: `rest` where the frame's test fails, or `tail` on the arguments of a kernel for `κ·atan2(y, x)`. -/
theorem rowNear_casesM {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {τ : Ty} (tail : Exp Ctx64 τ) (rest : Exp Flat τ) (m : Mode)
    (pool : Nat → Binary32) (y x : Binary64) :
    (¬ (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat ∧
      (flatIR (rowNearIR K tail) rest).evalM m pool (.cons x (.cons y .nil)) = rest.evalM m pool (flatEnv y x)) ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
        ∃ (H A₀ C₀ : ℝ) (i j : BitVec 32) (a b : Binary64) (ρ : Env Rest64), j.toNat < 2 ^ 3 ∧
          1 / 2 ^ 58 ≤ val a / val b ∧ 1 / 2 ≤ val b ∧ val b ≤ 1 ∧
          RowArg κ (κ * atan2R (val y) (val x)) H A₀ C₀ a b (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0)
            (at2 K.O j 1) ∧
          (flatIR (rowNearIR K tail) rest).evalM m pool (.cons x (.cons y .nil)) =
            tail.evalM m pool (.cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1) (.cons (at2 K.T i 0)
              (.cons b (.cons a ρ))))))) := by
  rw [flatIR_evalM]
  split_ifs with h
  swap
  · exact .inl ⟨h, rfl⟩
  obtain ⟨fy, fx, y0, x0, y', x', fy', fx', y0', x0', eA, wy, wx, sy, sx, l1, l2, l3, l4, hc, d1, d2⟩ :=
    flat_near h
  refine .inr ⟨fy, fx, y0, x0, ?_⟩
  obtain ⟨bl, bh⟩ := hi_range h
  rw [rowNearIR_evalM, ← octW_congr _ sy sx, ← eA]
  obtain ⟨-, -, ax, vx, ux⟩ := word_facts64 (x := x') (by omega) (by omega)
  obtain ⟨-, -, ay, vy, uy⟩ := word_facts64 (x := y') (by omega) (by omega)
  obtain ⟨inv, lo, hi, e1, e2, e3, i9, q0, H, A₀, C₀, R⟩ : ∃ (inv : Bool) (lo hi : BitVec 64),
      decide ((absW x).toNat < (absW y).toNat) = inv ∧ flatLo y x - flatK (flatHi y x) = lo ∧
      flatHi y x - flatK (flatHi y x) = hi ∧
      (rowW64 lo hi).toNat < 2 ^ 9 ∧ 1 / 2 ^ 58 ≤ val (d64 lo.toNat) / val (d64 hi.toNat) ∧
      ∃ H A₀ C₀ : ℝ, RowArg κ (κ * atan2R (val y') (val x')) H A₀ C₀
        (d64 lo.toNat) (d64 hi.toNat) (at2 K.T (rowW64 lo hi) 0) (at2 K.T (rowW64 lo hi) 1)
        (at2 K.O (octW (hi32 (bits64 y')) (hi32 (bits64 x')) inv) 0)
        (at2 K.O (octW (hi32 (bits64 y')) (hi32 (bits64 x')) inv) 1) := by
    by_cases hi : (absW x).toNat < (absW y).toNat
    · have eL : flatLo y x = absW x := ite_eq_left hi
      have eH : flatHi y x = absW y := ite_eq_left hi
      exact ⟨true, absW x', absW y', decide_eq_true hi, by rw [wx, eL], by rw [wy, eH],
        rowArg64 hK hz (inv := true) fy' fx' y0' x0' ax ay vx vy ux uy (hc.2 hi).le (by omega) (by omega)
          (by omega)⟩
    · have eL : flatLo y x = absW y := ite_eq_right hi
      have eH : flatHi y x = absW x := ite_eq_right hi
      exact ⟨false, absW y', absW x', decide_eq_false hi, by rw [wy, eL], by rw [wx, eH],
        rowArg64 hK hz (inv := false) fy' fx' y0' x0' ay ax vy vx uy ux (not_lt.1 (hc.not.2 hi)) (by omega)
          (by omega) (by omega)⟩
  rw [e1, e2, e3, fetch64_evalM hT hO tail i9 (octW_lt _ _ _)]
  rw [e3] at bl bh
  exact ⟨H, A₀, C₀, _, _, _, _, _, octW_lt _ _ _, q0, bl, bh, R, rfl⟩

end Mathri.Atan2.Row
