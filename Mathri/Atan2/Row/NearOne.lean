/-
The ends next to `1/2` and next below `1` for the interval programs on the rows: a kernel's value within
`2^-26` (`2^-25`) below them, but not within `2^-40`, encloses to `[pred C, C]` (`nearIR`,
`near1_enclX`, `near2_enclX`), and one next above `1/2` to `[1/2, succ(1/2)]` (`near3_enclX`). The neighbour test of `Mathri.F32.NbrIR` leaves them to its slow path, as it does
every pair on both sides of a power of two; the interval `atan2pif` has them for all the quotients next
to its values `1/2` and `1`.
-/
module

public import Mathri.F32.Directed
public import Mathri.F64.Word
public import Mathri.IR
import Mathri.F32.Grid
import Mathri.Atan.F64.FnEval
import Mathri.F32.Decode
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- Whether `|v|` is one of the `2^28` binary64 values up to that of the word `K`. -/
def NearW (K : BitVec 64) (v : Binary64) : Prop := (K - absW v).toNat < (0x10000000#64).toNat

instance (K : BitVec 64) (v : Binary64) : Decidable (NearW K v) := inferInstanceAs (Decidable (_ < _))

/-- The ends next below the binary32 of the word `c`, with the sign of `v`. -/
def nearEnds (c : BitVec 32) (v : Binary64) : Binary32 × Binary32 :=
  if (bits64 v).toNat < (0x8000000000000000#64).toNat then
    (ExecFloat.Binary.ofNatBits (c - 1#32).toNat, ExecFloat.Binary.ofNatBits c.toNat)
  else (ExecFloat.Binary.ofNatBits (c ||| 0x80000000#32).toNat,
    ExecFloat.Binary.ofNatBits ((c - 1#32) ||| 0x80000000#32).toNat)

/-- `nearEnds` for the value `y` near `K`, `slow` for the others. -/
def nearIR {Γ : List Ty} (K : BitVec 64) (c : BitVec 32) (y : Var Γ .f64)
    (slow : Exp Γ (.tup [.f32, .f32])) : Exp Γ (.tup [.f32, .f32]) :=
  .ite (.ult (.isub (.word K) (.and (.bits64 (.var y)) (.word 0x7fffffffffffffff#64))) (.word 0x10000000#64))
    (.ite (.ult (.bits64 (.var y)) (.word 0x8000000000000000#64))
      (.tcons (.ofBits (.word (c - 1#32))) (.tcons (.ofBits (.word c)) .tnil))
      (.tcons (.ofBits (.word (c ||| 0x80000000#32)))
        (.tcons (.ofBits (.word ((c - 1#32) ||| 0x80000000#32))) .tnil)))
    slow

theorem nearIR_eval {Γ : List Ty} (K : BitVec 64) (c : BitVec 32) (y : Var Γ .f64)
    {slow : Exp Γ (.tup [.f32, .f32])} (ρ : Env Γ) {z : Binary32 × Binary32}
    (hz : slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = (z.1, z.2, ())) :
    (nearIR K c y slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((if NearW K (ρ.get y) then nearEnds c (ρ.get y) else z).1,
        (if NearW K (ρ.get y) then nearEnds c (ρ.get y) else z).2, ()) := by
  unfold nearIR
  by_cases h : NearW K (ρ.get y)
  · have h' : (K - absW (ρ.get y)).toNat < (0x10000000#64).toNat := h
    rw [ite_eq_left h]
    refine (Mathri.Atan.a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h'
    unfold nearEnds
    by_cases hs : (bits64 (ρ.get y)).toNat < (0x8000000000000000#64).toNat
    · rw [ite_eq_left hs]
      exact Mathri.Atan.a64ite_T _ (decide_eq_true hs)
    · rw [ite_eq_right hs]
      exact Mathri.Atan.a64ite_F _ (decide_eq_false hs)
  · have h' : ¬ (K - absW (ρ.get y)).toNat < (0x10000000#64).toNat := h
    rw [ite_eq_right h]
    refine (Mathri.Atan.a64ite_F _ ?_).trans hz
    exact decide_eq_false h'

/-- Neighbours around `F`. -/
private theorem enclX_adj {lo hi : Binary32} {F : ℝ} {n E : ℤ} (fl : F32.Fin32 lo) (fh : F32.Fin32 hi)
    (el : F32.val lo = n * 2 ^ (E - 23)) (eh : F32.val hi = (n + 1) * 2 ^ (E - 23))
    (hs : (2 : ℝ) ^ E ≤ F32.val lo ∨ F32.val hi ≤ -2 ^ E) (h1 : F32.val lo < F) (h2 : F < F32.val hi) :
    F32.EnclX lo hi F := by
  have hE := F32.two_zpow_pos E
  have hU := F32.two_zpow_pos (E - 23)
  have key : ∀ z : Binary32, F32.Fin32 z → F32.val lo < F32.val z → F32.val z < F32.val hi → False := by
    intro z fz a b
    have hz : (2 : ℝ) ^ E ≤ |F32.val z| := by
      rcases hs with hs | hs
      · exact (hs.trans a.le).trans (le_abs_self _)
      · have := neg_abs_le (F32.val z); linarith only [this, hs, b]
    obtain ⟨m, hm⟩ := F32.exists_int_of_le (F32.onGrid_val fz) E hz
    rw [hm, el] at a
    rw [hm, eh] at b
    have a' : n < m := by exact_mod_cast lt_of_mul_lt_mul_right a hU.le
    have b' : m < n + 1 := by exact_mod_cast lt_of_mul_lt_mul_right b hU.le
    omega
  refine ⟨⟨.inr ⟨fl, h1.le⟩, .inr ⟨fh, h2.le⟩, fun z fz a b => ?_⟩, fun _ z fz e => ?_, fun _ _ e => ?_,
    fun _ _ e => ?_⟩
  · rcases a with a | a
    · rw [a] at fl; exact absurd fl (by decide)
    · rcases b with b | b
      · rw [b] at fh; exact absurd fh (by decide)
      · exact key z fz a.2 b.2
  · exact key z fz (by rw [e]; exact h1) (by rw [e]; exact h2)
  · rw [e] at hs h1; rcases hs with hs | hs <;> linarith only [hs, hE, h1, h2]
  · rw [e] at hs h2; rcases hs with hs | hs <;> linarith only [hs, hE, h1, h2]

private theorem near_word {K : BitVec 64} {v : Binary64} (hK : 0x3fd0000010000000 ≤ K.toNat)
    (hK2 : K.toNat < 2 ^ 62) (h : NearW K v) :
    K.toNat - 0x10000000 < ExecFloat.Binary.toNatBits v % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits v % 2 ^ 63 ≤ K.toNat := by
  unfold NearW at h
  have h1 := sp64_absW v
  rw [← h1]
  have h2 : (absW v).toNat < 2 ^ 63 := by rw [h1]; exact Nat.mod_lt _ (by norm_num)
  clear h1
  constructor <;> bv_omega

/-- **The ends enclose** `F` for a value `v` close to it, when `K` is `2^14` binary64 values below
`C`, the binary32 value of `c`, and `C - 2^(E-23)` the one before it. -/
private theorem near_enclosed {K : BitVec 64} {c : BitVec 32} {n E : ℤ} (hK : 0x3fd0000010000000 ≤ K.toNat)
    (hK2 : K.toNat < 2 ^ 62)
    (c1 : F32.Fin32 (ExecFloat.Binary.ofNatBits (c - 1#32).toNat) ∧
      F32.val (ExecFloat.Binary.ofNatBits (c - 1#32).toNat) = n * 2 ^ (E - 23))
    (c2 : F32.Fin32 (ExecFloat.Binary.ofNatBits c.toNat) ∧
      F32.val (ExecFloat.Binary.ofNatBits c.toNat) = (n + 1) * 2 ^ (E - 23))
    (c3 : F32.Fin32 (ExecFloat.Binary.ofNatBits (c ||| 0x80000000#32).toNat) ∧
      F32.val (ExecFloat.Binary.ofNatBits (c ||| 0x80000000#32).toNat) = -((n + 1) * 2 ^ (E - 23)))
    (c4 : F32.Fin32 (ExecFloat.Binary.ofNatBits ((c - 1#32) ||| 0x80000000#32).toNat) ∧
      F32.val (ExecFloat.Binary.ofNatBits ((c - 1#32) ||| 0x80000000#32).toNat) = -(n * 2 ^ (E - 23)))
    (hE : (2 : ℝ) ^ E ≤ n * 2 ^ (E - 23)) {v : Binary64} {F δ : ℝ} (fv : Fin64 v) (h : NearW K v)
    (hv : |val v - F| ≤ δ)
    (w1 : ∀ m : ℕ, K.toNat - 0x10000000 < m → m ≤ K.toNat →
      n * 2 ^ (E - 23) + δ < wordAbs m ∧ wordAbs m + δ < (n + 1) * 2 ^ (E - 23)) :
    F32.EnclX (nearEnds c v).1 (nearEnds c v).2 F := by
  obtain ⟨h1, h2⟩ := near_word hK hK2 h
  obtain ⟨a1, a2⟩ := w1 _ h1 h2
  have ev := val_word fv (by omega)
  obtain ⟨b1, b2⟩ := abs_le.1 hv
  unfold nearEnds
  rw [sp64_bits]
  by_cases hs : ExecFloat.Binary.toNatBits v < 2 ^ 63
  · rw [ite_eq_left (c := _ < (0x8000000000000000#64).toNat) hs]
    rw [ite_eq_left hs, one_mul] at ev
    exact enclX_adj c1.1 c2.1 c1.2 c2.2 (.inl (by rw [c1.2]; exact hE))
      (by rw [c1.2]; linarith only [a1, b2, ev]) (by rw [c2.2]; linarith only [a2, b1, ev])
  · rw [ite_eq_right (c := _ < (0x8000000000000000#64).toNat) hs]
    rw [ite_eq_right hs, neg_one_mul] at ev
    exact enclX_adj (n := -n - 1) (E := E) c3.1 c4.1 (by rw [c3.2]; push_cast; ring)
      (by rw [c4.2]; push_cast; ring) (.inr (by rw [c4.2]; exact neg_le_neg hE))
      (by rw [c3.2]; linarith only [a2, b2, ev]) (by rw [c4.2]; linarith only [a1, b1, ev])

private theorem wordAbs_ge {k m : ℕ} (h1 : k ≤ m) (h2 : m / 2 ^ 52 = k / 2 ^ 52) : wordAbs k ≤ wordAbs m := by
  unfold wordAbs
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
  exact_mod_cast (by omega : 2 ^ 52 + k % 2 ^ 52 ≤ 2 ^ 52 + m % 2 ^ 52)

/-- The words next below those of `1` and `1/2`. -/
def wNear1 : BitVec 64 := 0x3fefffffffffc000#64
def wNear2 : BitVec 64 := 0x3fdfffffffffc000#64

private theorem dec {w : ℕ} {q : ℚ} (h : F32.decodes w q = true) {r : ℝ} (hr : (q : ℝ) = r) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits w) ∧ F32.val (ExecFloat.Binary.ofNatBits w) = r := by
  have := F32.of_decodes h; exact ⟨this.1, this.2.trans hr⟩

/-- Next below `1`. -/
theorem near1_enclX {v : Binary64} {F : ℝ} (fv : Fin64 v) (h : NearW wNear1 v)
    (hv : |val v - F| ≤ 1 / 2 ^ 42) : F32.EnclX (nearEnds 0x3f800000#32 v).1 (nearEnds 0x3f800000#32 v).2 F := by
  refine near_enclosed (n := 2 ^ 24 - 1) (E := -1) (by decide) (by decide)
    (dec (q := 1 - 1 / 2 ^ 24) (by decide +kernel) (by push_cast; norm_num))
    (dec (q := 1) (by decide +kernel) (by push_cast; norm_num))
    (dec (q := -1) (by decide +kernel) (by push_cast; norm_num))
    (dec (q := -(1 - 1 / 2 ^ 24)) (by decide +kernel) (by push_cast; norm_num)) (by push_cast; norm_num)
    fv h hv ?_
  intro m m1 m2
  have k1 : 0x3fefffffefffc000 ≤ m := by unfold wNear1 at m1; exact m1.le
  have k2 : m ≤ 0x3fefffffffffc000 := m2
  have l1 := wordAbs_ge k1 (by omega)
  have l2 := wordAbs_ge k2 (by omega)
  have e1 : wordAbs 0x3fefffffefffc000 = 1 - 1 / 2 ^ 25 - 1 / 2 ^ 39 := by unfold wordAbs; norm_num
  have e2 : wordAbs 0x3fefffffffffc000 = 1 - 1 / 2 ^ 39 := by unfold wordAbs; norm_num
  rw [e1] at l1
  rw [e2] at l2
  constructor
  · push_cast; norm_num at l1 ⊢; linarith only [l1]
  · push_cast; norm_num at l2 ⊢; linarith only [l2]

/-- Next below `1/2`. -/
theorem near2_enclX {v : Binary64} {F : ℝ} (fv : Fin64 v) (h : NearW wNear2 v)
    (hv : |val v - F| ≤ 1 / 2 ^ 42) : F32.EnclX (nearEnds 0x3f000000#32 v).1 (nearEnds 0x3f000000#32 v).2 F := by
  refine near_enclosed (n := 2 ^ 24 - 1) (E := -2) (by decide) (by decide)
    (dec (q := 1 / 2 - 1 / 2 ^ 25) (by decide +kernel) (by push_cast; norm_num))
    (dec (q := 1 / 2) (by decide +kernel) (by push_cast; norm_num))
    (dec (q := -(1 / 2)) (by decide +kernel) (by push_cast; norm_num))
    (dec (q := -(1 / 2 - 1 / 2 ^ 25)) (by decide +kernel) (by push_cast; norm_num)) (by push_cast; norm_num)
    fv h hv ?_
  intro m m1 m2
  have k1 : 0x3fdfffffefffc000 ≤ m := by unfold wNear2 at m1; exact m1.le
  have k2 : m ≤ 0x3fdfffffffffc000 := m2
  have l1 := wordAbs_ge k1 (by omega)
  have l2 := wordAbs_ge k2 (by omega)
  have e1 : wordAbs 0x3fdfffffefffc000 = 1 / 2 - 1 / 2 ^ 26 - 1 / 2 ^ 40 := by unfold wordAbs; norm_num
  have e2 : wordAbs 0x3fdfffffffffc000 = 1 / 2 - 1 / 2 ^ 40 := by unfold wordAbs; norm_num
  rw [e1] at l1
  rw [e2] at l2
  constructor
  · push_cast; norm_num at l1 ⊢; linarith only [l1]
  · push_cast; norm_num at l2 ⊢; linarith only [l2]

/-- The word `2^28 + 2^13` binary64 values above that of `1/2`. -/
def wNear3 : BitVec 64 := 0x3fe0000010002000#64

/-- Next above `1/2`: the pair next below its successor. -/
theorem near3_enclX {v : Binary64} {F : ℝ} (fv : Fin64 v) (h : NearW wNear3 v)
    (hv : |val v - F| ≤ 1 / 2 ^ 42) : F32.EnclX (nearEnds 0x3f000001#32 v).1 (nearEnds 0x3f000001#32 v).2 F := by
  refine near_enclosed (n := 2 ^ 23) (E := -1) (by decide) (by decide)
    (dec (q := 1 / 2) (by decide +kernel) (by push_cast; norm_num))
    (dec (q := 1 / 2 + 1 / 2 ^ 24) (by decide +kernel) (by push_cast; norm_num))
    (dec (q := -(1 / 2 + 1 / 2 ^ 24)) (by decide +kernel) (by push_cast; norm_num))
    (dec (q := -(1 / 2)) (by decide +kernel) (by push_cast; norm_num)) (by push_cast; norm_num)
    fv h hv ?_
  intro m m1 m2
  have k1 : 0x3fe0000000002000 ≤ m := by unfold wNear3 at m1; exact m1.le
  have k2 : m ≤ 0x3fe0000010002000 := m2
  have l1 := wordAbs_ge k1 (by omega)
  have l2 := wordAbs_ge k2 (by omega)
  have e1 : wordAbs 0x3fe0000000002000 = 1 / 2 + 1 / 2 ^ 40 := by unfold wordAbs; norm_num
  have e2 : wordAbs 0x3fe0000010002000 = 1 / 2 + 1 / 2 ^ 25 + 1 / 2 ^ 40 := by unfold wordAbs; norm_num
  rw [e1] at l1
  rw [e2] at l2
  constructor
  · push_cast; norm_num at l1 ⊢; linarith only [l1]
  · push_cast; norm_num at l2 ⊢; linarith only [l2]

end Mathri.Atan2.Row
