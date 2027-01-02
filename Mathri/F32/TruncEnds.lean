/-
The binary32 ends of a binary64 kernel value `y` by cutting its word, in every rounding mode and with no
binary64 or binary32 arithmetic:

    b = bits(y);  r = b mod 2^29, the place of |y| between two binary32 in a row, in units of y's last place
    T ≤ r < 2^29 - T:  the two binary32 around y, from b >> 29 (`Mathri.F32.normalEnds`);  else slow

With an error of `y` of at most `T` such units no binary32 lies between `y` and the true value, so the ends of
one are those of the other (`trunc_enclX`). `T/2^28` is the share of the inputs that go on to `slow`.
The test and the ends round nothing: unlike the neighbour test (`Mathri.F32.Nbr`), which needs
round-to-nearest, a program with them needs no look at the mode if its kernel needs none.
-/
module

public import Mathri.F32.EndsNormal
public import Mathri.F32.EndsX
public import Mathri.IR.Mode
import Mathri.F32.CellIn
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F64.EndsZ
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats

/-- `y`, of the word `b`, is not near a binary32. -/
def truncOK (T : BitVec 32) (b : BitVec 64) : Bool :=
  decide ((T + T - 1#32).toNat < ((b.setWidth 32 + T) &&& 0x1fffffff#32).toNat)

/-- The ends around `y`, or `z` if `y` is near a binary32. -/
def truncF (T : BitVec 32) (y : Binary64) (z : Binary32 × Binary32) : Binary32 × Binary32 :=
  let b := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)
  if truncOK T b = true then
    ((normalEndsQ ((b >>> 32).setWidth 32) ((b >>> 29).setWidth 32)).1,
      (normalEndsQ ((b >>> 32).setWidth 32) ((b >>> 29).setWidth 32)).2.1)
  else z

/-- It as a program, `slow` in the context `[b, …]`. -/
def truncIR {Γ : List Ty} (T : BitVec 32) (y : Exp Γ .f64) (slow : Exp (.u64 :: Γ) (.tup [.f32, .f32])) :
    Exp Γ (.tup [.f32, .f32]) :=
  .note (.rem "The low 29 bits of y tell its place between two floats. Away from both, they are the ends.") <|
  .let_ "b" (.bits64 y)
  (.ite (.expect (.ult (.word (T + T - 1#32)) (.and (.iadd (.trunc (v# 0)) (.word T)) (.word 0x1fffffff#32))) true)
    (.let_ "sign" (.trunc (.shr (v# 0) 32)) (.let_ "q" (.trunc (.shr (v# 1) 29)) normalEndsIR)) slow)

theorem truncIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (T : BitVec 32) {y : Exp Γ .f64}
    {slow : Exp (.u64 :: Γ) (.tup [.f32, .f32])} {ρ : Env Γ} {v : Binary64} {z : Binary32 × Binary32}
    (hy : y.evalM m pool ρ = v) (hz : ∀ b, slow.evalM m pool (.cons b ρ) = (z.1, z.2, ())) :
    (truncIR T y slow).evalM m pool ρ = ((truncF T v z).1, (truncF T v z).2, ()) := by
  simp only [truncIR, Exp.evalM, Env.get, hy, hz, normalEndsIR_evalM]
  unfold truncF truncOK
  dsimp only
  split_ifs <;> rfl

/-! ## The proof -/

open NormalEnds in
/-- The place `r` of the word `n` between its two binary32, over the reals. -/
private theorem place {n T : ℕ} {Y : ℝ} (h0 : widen (2 ^ 23) ≤ n) (h1 : T ≤ n % 2 ^ 29)
    (h2 : n % 2 ^ 29 + T < 2 ^ 29) {ε : ℝ} (hε : ε * 2 ^ 53 ≤ T) (ε0 : 0 ≤ ε) (T0 : 0 < T)
    (hY : |F64.wordVal n - Y| ≤ ε * F64.wordVal n) {w : ℕ} (hw : n - n % 2 ^ 29 = widen w) :
    F64.wordVal (widen w) < F64.wordVal n ∧ F64.wordVal (widen w) < Y ∧
      F64.wordVal n < F64.wordVal (widen (w + 1)) ∧ Y < F64.wordVal (widen (w + 1)) := by
  have hn : 2 ^ 52 ≤ n := by unfold widen at h0; omega
  have e1 : F64.wordVal n = ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
    rw [F64.wordVal, ite_eq_right (not_lt.2 hn), F64.wordAbs]
  have a1 : 2 ^ 52 ≤ widen w := by rw [← hw]; unfold widen at h0; omega
  have e2 : F64.wordVal (widen w) =
      (((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) - (n % 2 ^ 29 : ℕ)) * 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
    rw [F64.wordVal, ite_eq_right (not_lt.2 a1), F64.wordAbs, ← hw,
      show (n - n % 2 ^ 29) / 2 ^ 52 = n / 2 ^ 52 by omega,
      show 2 ^ 52 + (n - n % 2 ^ 29) % 2 ^ 52 = 2 ^ 52 + n % 2 ^ 52 - n % 2 ^ 29 by omega,
      Nat.cast_sub (by omega)]
  have e3 : F64.wordVal (widen (w + 1)) =
      (((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) - (n % 2 ^ 29 : ℕ) + 2 ^ 29) * 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
    have hw' : widen (w + 1) = n - n % 2 ^ 29 + 2 ^ 29 := by rw [hw]; unfold widen; omega
    rw [F64.wordVal, ite_eq_right (not_lt.2 (by omega)), F64.wordAbs, hw']
    by_cases hc : n % 2 ^ 52 - n % 2 ^ 29 + 2 ^ 29 < 2 ^ 52
    · rw [show (n - n % 2 ^ 29 + 2 ^ 29) / 2 ^ 52 = n / 2 ^ 52 by omega,
        show 2 ^ 52 + (n - n % 2 ^ 29 + 2 ^ 29) % 2 ^ 52 = 2 ^ 52 + n % 2 ^ 52 - n % 2 ^ 29 + 2 ^ 29 by omega,
        Nat.cast_add, Nat.cast_sub (by omega)]
      norm_num
    · rw [show (n - n % 2 ^ 29 + 2 ^ 29) / 2 ^ 52 = n / 2 ^ 52 + 1 by omega,
        show 2 ^ 52 + (n - n % 2 ^ 29 + 2 ^ 29) % 2 ^ 52 = 2 ^ 52 by omega,
        ← Nat.cast_sub (by omega), show 2 ^ 52 + n % 2 ^ 52 - n % 2 ^ 29 = 2 ^ 53 - 2 ^ 29 by omega,
        show ((n / 2 ^ 52 + 1 : ℕ) : ℤ) - 1075 = ((n / 2 ^ 52 : ℕ) : ℤ) - 1075 + 1 by push_cast; ring,
        zpow_add_one₀ (by norm_num)]
      norm_num
      ring
  have hM : ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
    have : 2 ^ 52 + n % 2 ^ 52 < 2 ^ 53 := by omega
    exact_mod_cast this
  have h1' : (T : ℝ) ≤ (n % 2 ^ 29 : ℕ) := by exact_mod_cast h1
  have h2' : ((n % 2 ^ 29 : ℕ) : ℝ) + T < 2 ^ 29 := by exact_mod_cast h2
  have T0' : (0 : ℝ) < T := by exact_mod_cast T0
  have hu : (0 : ℝ) < 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) := zpow_pos (by norm_num) _
  rw [e1] at hY ⊢
  rw [e2, e3]
  generalize (2 : ℝ) ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) = u at hY hu ⊢
  generalize ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) = M at hY hM ⊢
  generalize ((n % 2 ^ 29 : ℕ) : ℝ) = r at h1' h2' ⊢
  have k1 : ε * (M * u) < T * u := by
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hu
    rcases ε0.eq_or_lt with e | e
    · rw [← e, zero_mul]; exact T0'
    · exact (mul_lt_mul_of_pos_left hM e).trans_le hε
  have k2 := mul_le_mul_of_nonneg_right h1' hu.le
  have k3 := mul_lt_mul_of_pos_right h2' hu
  have k4 := mul_pos T0' hu
  have h := abs_lt.1 (hY.trans_lt k1)
  rw [add_mul] at k3
  rw [add_mul, sub_mul]
  exact ⟨by linarith only [k2, k4], by linarith only [k2, h.2], by linarith only [k3, k4],
    by linarith only [k3, h.1]⟩

private theorem truncOK_iff {T : BitVec 32} {n : ℕ} (T0 : 0 < T.toNat) (hT : T.toNat < 2 ^ 27)
    (h : truncOK T (BitVec.ofNat 64 n) = true) : T.toNat ≤ n % 2 ^ 29 ∧ n % 2 ^ 29 + T.toNat < 2 ^ 29 := by
  have h := of_decide_eq_true h
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, show (0x1fffffff#32).toNat = 2 ^ 29 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (BitVec.ofNat 64 n).toNat = n % 2 ^ 64 from BitVec.toNat_ofNat _ _] at h
  omega

open NormalEnds in
/-- **The ends enclose strictly** where the test passes, for a `y` within `ε·|y|` of `Y`, `ε ≤ T·2^-53`. -/
theorem trunc_enclX_ok {T : BitVec 32} (T0 : 0 < T.toNat) (hT : T.toNat < 2 ^ 27) {y : Binary64} {Y ε : ℝ}
    (z : Binary32 × Binary32) (fy : F64.Fin64 y) (h1 : 2 ^ (-125 : ℤ) ≤ |F64.val y|)
    (h2 : |F64.val y| ≤ 3 / 2 * 2 ^ (127 : ℤ)) (ε0 : 0 ≤ ε) (hε : ε * 2 ^ 53 ≤ T.toNat) (hε1 : ε ≤ 1 / 4)
    (hY : |F64.val y - Y| ≤ ε * |F64.val y|)
    (hc : truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) = true) :
    EnclX (truncF T y z).1 (truncF T y z).2 Y := by
  unfold truncF
  dsimp only
  rw [ite_eq_left hc]
  have p1 : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by
    rw [show (-125 : ℤ) = -126 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have p2 : (0 : ℝ) < 2 ^ (-126 : ℤ) := zpow_pos (by norm_num) _
  have p3 : 3 / 2 * (2 : ℝ) ^ (127 : ℤ) < maxR := by rw [maxR, posMax_eq]; norm_num
  have hY' : |F64.val y - Y| ≤ 1 / 4 * |F64.val y| := hY.trans (mul_le_mul_of_nonneg_right hε1 (abs_nonneg _))
  set b := ExecFloat.Binary.toNatBits y with hb
  have b64 : b < 2 ^ 64 := F64.toNatBits_lt64 y
  have vb : |F64.val y| = F64.wordVal (b % 2 ^ 63) := F64.abs_val_word fy
  obtain ⟨c1, c2⟩ := truncOK_iff T0 hT hc
  have hl : widen (2 ^ 23) ≤ b % 2 ^ 63 := by
    by_contra! e
    have t := F64.wordVal_lt e
    rw [← vb, widen_value le_rfl, show wordVal (2 ^ 23) = 2 ^ (-126 : ℤ) by norm_num [wordVal, wordAbs32]] at t
    linarith only [t, h1, p1, p2]
  have hh : b % 2 ^ 63 < widen 0x7f7fffff := by
    by_contra! e
    have t := F64.wordVal_le e
    rw [← vb, widen_value (by norm_num), show wordVal 0x7f7fffff = maxR by
      norm_num [wordVal, wordAbs32, maxR, posMax_eq]] at t
    linarith only [t, h2, p3]
  obtain ⟨hw, hw', hL, hR⟩ := trunc_word hl hh
  set w := (normMag (BitVec.ofNat 64 b)).toNat
  -- the signs
  have hyY : F64.val y < 0 ↔ Y < 0 := by
    have h := abs_le.1 hY'
    constructor <;> intro hs
    · rw [abs_of_neg hs] at h; linarith only [h.1, h.2, hs]
    · by_contra hn
      rw [abs_of_nonneg (not_lt.1 hn)] at h
      linarith only [h.1, h.2, hs, not_lt.1 hn]
  have aY : |F64.wordVal (b % 2 ^ 63) - abs Y| ≤ ε * F64.wordVal (b % 2 ^ 63) := by
    rw [← vb]; exact (abs_abs_sub_abs_le _ _).trans hY
  have hw1 : b % 2 ^ 63 - b % 2 ^ 63 % 2 ^ 29 = widen w := by unfold widen at hL hR ⊢; omega
  obtain ⟨a1, a2, a3, a4⟩ := place hl (by omega) (by omega) hε ε0 T0 aY hw1
  rw [← vb, widen_value hw] at a1
  rw [widen_value hw] at a2
  rw [← vb, widen_value (by omega)] at a3
  rw [widen_value (by omega)] at a4
  have hs : 2 ^ 31 ≤ ((BitVec.ofNat 64 b >>> 32).setWidth 32).toNat ↔ Y < 0 := by
    rw [← hyY, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    obtain ⟨s0, s1, -, -⟩ := F64.val_word_sign y fy
    rw [← hb] at s0 s1
    constructor <;> intro h
    · have h0 : F64.val y ≠ 0 := fun e => by rw [e, abs_zero] at h1; linarith only [h1, p1, p2]
      exact lt_of_le_of_ne (s1 (by omega)) h0
    · by_contra hn
      exact absurd (s0 (by omega)) (not_le.2 h)
  refine enclose_of_gap hs fy (h2.trans p3.le) ?_ fun z fz => ?_
  · have t := abs_sub_abs_le_abs_sub (F64.val y) Y
    linarith only [t, hY', h1, p1, p2]
  · rcases le_or_gt (val z) 0 with h0 | h0
    · have w0 : 0 < wordVal w := by
        have t := wordVal_lt (a := 0) (c := w) (by omega)
        simpa only [show wordVal 0 = 0 by norm_num [wordVal]] using t
      exact .inl ⟨by linarith only [h0, w0, a1], by linarith only [h0, w0, a2]⟩
    · have sz : ExecFloat.Binary.toNatBits z < 2 ^ 31 := (word_pos fz h0).2.trans (by norm_num)
      rw [val_eq_wordVal fz sz]
      rcases Nat.lt_or_ge w (ExecFloat.Binary.toNatBits z) with h | h
      · have := wordVal_le (show w + 1 ≤ ExecFloat.Binary.toNatBits z from h)
        exact .inr ⟨a3.trans_le this, a4.trans_le this⟩
      · have := wordVal_le h
        exact .inl ⟨this.trans_lt a1, this.trans_lt a2⟩

/-- **The ends enclose strictly** if those of `z`, which stand where the test fails, do. -/
theorem trunc_enclX {T : BitVec 32} (T0 : 0 < T.toNat) (hT : T.toNat < 2 ^ 27) {y : Binary64} {Y ε : ℝ}
    {z : Binary32 × Binary32} (fy : F64.Fin64 y) (h1 : 2 ^ (-125 : ℤ) ≤ |F64.val y|)
    (h2 : |F64.val y| ≤ 3 / 2 * 2 ^ (127 : ℤ)) (ε0 : 0 ≤ ε) (hε : ε * 2 ^ 53 ≤ T.toNat) (hε1 : ε ≤ 1 / 4)
    (hY : |F64.val y - Y| ≤ ε * |F64.val y|) (hz : EnclX z.1 z.2 Y) :
    EnclX (truncF T y z).1 (truncF T y z).2 Y := by
  by_cases hc : truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) = true
  · exact trunc_enclX_ok T0 hT z fy h1 h2 ε0 hε hε1 hY hc
  · unfold truncF
    dsimp only
    rw [ite_eq_right hc]
    exact hz

end Mathri.F32
