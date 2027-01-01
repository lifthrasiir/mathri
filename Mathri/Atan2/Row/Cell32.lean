/-
`atan2` correctly rounded to binary32 in any rounding mode on the rows of `Mathri.Atan2.Row` (`cellFn`), with no
test of the mode: the shell of `rowIR32W` around the kernel `kerM`, whose `v` is within `2^-46` of
`F = κ·atan2(y, x)`, and one test on the word of `v`:

    the low 28 bits of v are farther than 256 from 0 and 2^28  →  rnd(v), in the caller's mode

Every binary32 and every midpoint between two of them has the word of a binary64 with those bits zero, subnormal
ones too, so that none lies between `v` and `F`, and every mode rounds both to one value, of any size
(`Mathri.F32.isRound_of_cell_signed`). Otherwise, and outside the range of the rows, `slow` (`cellFn_moved`).
-/
module

public import Mathri.Atan2.Row.Shell32W
public import Mathri.Atan2.Row.KerM32
public import Mathri.IR.Cold
public import Mathri.F32.Directed
import Mathri.F32.Cell
import Mathri.F32.CellNeg
import Mathri.F64.ModeRound
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- The test: no binary32 and no midpoint of two is next to `v`. -/
def FarOK (v : Binary64) : Prop :=
  (512#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) + 256#64) &&& 0xfffffff#64).toNat

instance (v : Binary64) : Decidable (FarOK v) := inferInstanceAs (Decidable (_ < _))

/-! ## The program -/

/-- The kernel and the test, in a context `[g, C, t, c, b, a, …]`. -/
def cellIR (K : Tab) (slow : Exp (.f64 :: Ctx32) .f32) : Exp Ctx32 .f32 :=
  .let_ "v" (kerIR K true)
  (.note (.rem "\nRounding test, for every rounding mode: v is within 2^-46 of the result, relatively, and") <|
   .note (.rem "no float or midpoint of two floats, subnormal ones included, is that near v: their low 28") <|
   .note (.rem "bits are zero. Else the slow path.") <|
  .ite (.expect (.ult (.word 512#64) (.and (.iadd (.bits64 (v# 0)) (.word 256#64)) (.word 0xfffffff#64))) true)
    (.rnd (v# 0)) slow)

/-- The program; `slow` is called cold, as `cold`. `cl` is the clamp of `rowIR32W`. -/
def cellFn (K : Tab) (cl : Bool) (slow : Fn2) (cold name : String) : Fn2 :=
  ⟨name, rowIR32W K cl (cellIR K (slow.cold cold (v# 17) (v# 16))) (slow.cold cold)⟩

/-! ## The test -/

private theorem low_bits (n : BitVec 64)
    (h : (512#64).toNat < ((n + 256#64) &&& 0xfffffff#64).toNat) :
    257 ≤ n.toNat % 268435456 ∧ n.toNat % 268435456 + 256 < 268435456 := by
  rw [BitVec.toNat_and, BitVec.toNat_add, show (256#64).toNat = 256 from rfl,
    show (0xfffffff#64).toNat = 2 ^ 28 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (512#64).toNat = 512 from rfl, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num)),
    show 2 ^ 28 = 268435456 from rfl] at h
  omega

/-- The cell of the 25-bit grid around `M·2^(e - 1075)`, the magnitude of a binary64. -/
private theorem find_cell {M e : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 53) (m1 : 257 ≤ M % 268435456)
    (m2 : M % 268435456 + 256 < 268435456) : ∃ n : ℕ, F32.g25 n ≤ ((M : ℝ) - 257) * 2 ^ ((e : ℤ) - 1075) ∧
      ((M : ℝ) + 257) * 2 ^ ((e : ℤ) - 1075) ≤ F32.g25 (n + 1) := by
  have hU := two_zpow_pos ((e : ℤ) - 1075)
  rcases le_or_gt 897 e with he | he
  · -- a normal binary32
    obtain ⟨q, r, hS, hq, hq2, r1, r2⟩ : ∃ q r : ℕ, M = (2 ^ 24 + q) * 2 ^ 28 + r ∧ q < 2 ^ 24 ∧ q + 1 ≤ 2 ^ 24 ∧
        257 ≤ r ∧ r + 257 ≤ 2 ^ 28 :=
      ⟨M / 2 ^ 28 - 2 ^ 24, M % 2 ^ 28, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨E, rfl⟩ : ∃ E : ℕ, e = E + 897 := ⟨e - 897, by omega⟩
    have ec : (2 : ℝ) ^ (((E + 1 : ℕ) : ℤ) - 151) = 2 ^ 28 * 2 ^ (((E + 897 : ℕ) : ℤ) - 1075) := by
      rw [show ((E + 1 : ℕ) : ℤ) - 151 = (28 : ℕ) + (((E + 897 : ℕ) : ℤ) - 1075) by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_natCast]
    have g1 : F32.g25 ((E + 1) * 2 ^ 24 + q) = ((2 ^ 24 + q : ℕ) : ℝ) * 2 ^ (((E + 1 : ℕ) : ℤ) - 151) := by
      unfold F32.g25
      rw [ite_eq_right (by omega), show ((E + 1) * 2 ^ 24 + q) % 2 ^ 24 = q by omega,
        show ((E + 1) * 2 ^ 24 + q) / 2 ^ 24 = E + 1 by omega]
    have g2 : F32.g25 ((E + 1) * 2 ^ 24 + q + 1) = ((2 ^ 24 + q + 1 : ℕ) : ℝ) * 2 ^ (((E + 1 : ℕ) : ℤ) - 151) := by
      unfold F32.g25
      rw [ite_eq_right (by omega)]
      rcases Nat.lt_or_ge (q + 1) (2 ^ 24) with c | c
      · rw [show ((E + 1) * 2 ^ 24 + q + 1) % 2 ^ 24 = q + 1 by omega,
          show ((E + 1) * 2 ^ 24 + q + 1) / 2 ^ 24 = E + 1 by omega, ← add_assoc]
      · rw [show ((E + 1) * 2 ^ 24 + q + 1) % 2 ^ 24 = 0 by omega,
          show ((E + 1) * 2 ^ 24 + q + 1) / 2 ^ 24 = E + 1 + 1 by omega, show 2 ^ 24 + q + 1 = (2 ^ 24 + 0) * 2 by omega,
          show (((E + 1 + 1 : ℕ) : ℤ)) - 151 = 1 + (((E + 1 : ℕ) : ℤ) - 151) by push_cast; ring,
          zpow_add₀ (by norm_num), zpow_one, Nat.cast_mul]
        push_cast; ring
    have r1' : (257 : ℝ) ≤ r := by exact_mod_cast r1
    have r2' : (r : ℝ) + 257 ≤ 2 ^ 28 := by exact_mod_cast r2
    refine ⟨(E + 1) * 2 ^ 24 + q, ?_, ?_⟩
    · rw [g1, ec, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hU.le
      rw [hS]; push_cast; linarith only [r1']
    · rw [g2, ec, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hU.le
      rw [hS]; push_cast; linarith only [r2']
  · -- a subnormal one: the grid is `2^-150`
    obtain ⟨s, hs⟩ : ∃ s : ℕ, e + (s + 29) = 925 := ⟨896 - e, by omega⟩
    have hD : 2 ^ (s + 29) = 2 ^ (s + 1) * 268435456 := by 
      rw [show s + 29 = (s + 1) + 28 by ring, pow_add]; norm_num
    have hD1 : 2 ^ 29 ≤ 2 ^ (s + 29) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨q, r, hS, hq, r1, r2⟩ : ∃ q r : ℕ, M = 2 ^ (s + 29) * q + r ∧ q < 2 ^ 24 ∧ 257 ≤ r ∧
        r + 257 ≤ 2 ^ (s + 29) := by
      refine ⟨M / 2 ^ (s + 29), M % 2 ^ (s + 29), (Nat.div_add_mod _ _).symm, ?_, ?_, ?_⟩
      · exact (Nat.div_le_div_left hD1 (by norm_num)).trans_lt (by omega)
      · have a : M % 2 ^ (s + 29) % 268435456 = M % 268435456 := Nat.mod_mod_of_dvd _ ⟨2 ^ (s + 1), by rw [hD]; ring⟩
        have b := Nat.mod_le (M % 2 ^ (s + 29)) 268435456
        omega
      · have a : M % 2 ^ (s + 29) % 268435456 = M % 268435456 := Nat.mod_mod_of_dvd _ ⟨2 ^ (s + 1), by rw [hD]; ring⟩
        have b : M % 2 ^ (s + 29) < 2 ^ (s + 29) := Nat.mod_lt _ (by positivity)
        rw [hD] at a b ⊢
        generalize M % (2 ^ (s + 1) * 268435456) = r at a b ⊢
        generalize 2 ^ (s + 1) = k at b ⊢
        omega
    have ec : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ (s + 29) * 2 ^ ((e : ℤ) - 1075) := by
      rw [show (-150 : ℤ) = ((s + 29 : ℕ) : ℤ) + ((e : ℤ) - 1075) by omega, zpow_add₀ (by norm_num), zpow_natCast]
    have g1 : F32.g25 q = (q : ℝ) * 2 ^ (-150 : ℤ) := by unfold F32.g25; rw [ite_eq_left hq]
    have g2 : F32.g25 (q + 1) = ((q + 1 : ℕ) : ℝ) * 2 ^ (-150 : ℤ) := by
      unfold F32.g25
      split_ifs with c
      · rfl
      · rw [show q + 1 = 2 ^ 24 by omega]; norm_num
    have r1' : (257 : ℝ) ≤ r := by exact_mod_cast r1
    have r2' : (r : ℝ) + 257 ≤ 2 ^ (s + 29) := by exact_mod_cast r2
    refine ⟨q, ?_, ?_⟩
    · rw [g1, ec, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hU.le
      rw [hS]; push_cast; linarith only [r1']
    · rw [g2, ec, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hU.le
      rw [hS]; push_cast; linarith only [r2']

/-! ## The result -/

private theorem sizes {v : Binary64} {X : ℝ} (h : |val v - X| ≤ 1 / 2 ^ 46 * |X|)
    (h0 : 1 / 2 ^ 300 ≤ |X|) (h4 : |X| ≤ 7) : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val v| ∧ |val v| ≤ 8 := by
  have X0 := abs_nonneg X
  have n1 := abs_sub_abs_le_abs_sub (val v) X
  have n2 := abs_sub_abs_le_abs_sub X (val v)
  rw [abs_sub_comm] at n2
  have n3 : 1 / 2 ^ 46 * |X| ≤ 1 / 1000 * |X| := mul_le_mul_of_nonneg_right (by norm_num) X0
  constructor
  · have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 999 / 1000 * (1 / 2 ^ 300) :=
      calc (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-301 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := by norm_num
    have k : 999 / 1000 * (1 / 2 ^ 300) ≤ 999 / 1000 * |X| := mul_le_mul_of_nonneg_left h0 (by norm_num)
    refine this.trans (k.trans ?_)
    linarith only [n2, h, n3]
  · linarith only [n1, h, n3, h4]

/-- **`v` rounded**, where the test passes, is the rounding of `X` in every mode. -/
private theorem rnd_cell (m : Mode) {v : Binary64} {X : ℝ}
    (fv : Fin64 v) (h : |val v - X| ≤ 1 / 2 ^ 46 * |X|) (h0 : 1 / 2 ^ 300 ≤ |X|) (h4 : |X| ≤ 7)
    (ok : FarOK v) : F32.IsRound m X (rndM m v) := by
  obtain ⟨s1, s2⟩ := sizes h h0 h4
  have V0 : 0 < |val v| := (two_zpow_pos _).trans_le s1
  have n2 := abs_sub_abs_le_abs_sub X (val v)
  rw [abs_sub_comm] at n2
  have X0 := abs_nonneg X
  have a4 : |val v - X| ≤ 1.01 / 2 ^ 46 * |val v| := by
    have : 1 / 2 ^ 46 * |X| ≤ 1 / 1000 * |X| := mul_le_mul_of_nonneg_right (by norm_num) X0
    linarith only [n2, h, this, V0]
  obtain ⟨m1, m2⟩ := low_bits _ ok
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 v)] at m1 m2
  have hw : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits v % 2 ^ 63 := by
    by_contra hc
    exact absurd (s1.trans_lt (abs_val_lt_of_word (not_le.1 hc)))
      (not_lt.2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hv : |val v| = wordAbs (ExecFloat.Binary.toNatBits v % 2 ^ 63) := by
    have p : 0 ≤ wordAbs (ExecFloat.Binary.toNatBits v % 2 ^ 63) :=
      (two_zpow_pos _).le.trans (wordAbs_bounds _).1
    rw [val_word fv hw, abs_mul, abs_of_nonneg p]
    split_ifs <;> simp
  unfold wordAbs at hv
  have b1 : 257 ≤ (2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 63 % 2 ^ 52) % 268435456 := by omega
  have b2 : (2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 63 % 2 ^ 52) % 268435456 + 256 < 268435456 := by omega
  have b3 : 2 ^ 52 ≤ 2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 63 % 2 ^ 52 := by omega
  have b4 : 2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 63 % 2 ^ 52 < 2 ^ 53 := by omega
  generalize ExecFloat.Binary.toNatBits v % 2 ^ 63 / 2 ^ 52 = e at hv
  generalize 2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 63 % 2 ^ 52 = M at hv b1 b2 b3 b4
  clear m1 m2 hw ok
  obtain ⟨n, c1, c2⟩ := find_cell (e := e) b3 b4 b1 b2
  have hU := two_zpow_pos ((e : ℤ) - 1075)
  have hu : 1.01 / 2 ^ 46 * |val v| ≤ 256 * 2 ^ ((e : ℤ) - 1075) := by
    have s : (M : ℝ) ≤ 2 ^ 53 := by exact_mod_cast b4.le
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s hU.le) (by norm_num : (0 : ℝ) ≤ 1.01 / 2 ^ 46)
    rw [← hv, ← mul_assoc] at k
    exact k.trans (mul_le_mul_of_nonneg_right (by norm_num) hU.le)
  have big : 256 * (2 : ℝ) ^ ((e : ℤ) - 1075) < |val v| := by
    rw [hv]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 256 < M)) hU
  have d := a4.trans hu
  have dd := abs_le.1 d
  have t1 := (abs_sub_abs_le_abs_sub (val v) X).trans d
  have t2 := n2.trans d
  rw [sub_mul] at c1
  rw [add_mul] at c2
  have hM : (16 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine F32.isRound_of_cell_signed m n fv (abs_pos.1 V0) ⟨fun c => ?_, fun c => ?_⟩ (by linarith only [s2, hM])
    (by linarith only [c1, hv, hU]) (by linarith only [c2, hv, hU]) (by linarith only [c1, hv, hU, t1])
    (by linarith only [c2, hv, hU, t2])
  · rw [abs_of_neg c] at big; linarith only [big, dd.1]
  · by_contra hc
    rw [abs_of_nonneg (not_lt.1 hc)] at big
    linarith only [big, dd.2, c]

/-- The run: the slow path, or the kernel's value and the test. -/
private theorem run_cases (m : Mode) {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) (cl : Bool) (slow : Fn2) (cold name : String) (y x : Binary32) :
    (cellFn K cl slow cold name).runM m y x = slow.runM m y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ ∃ y' x' : Binary32,
        Moved cl (F32.val y) (F32.val x) (F32.val y') (F32.val x') ∧ ∃ v : Binary64, Fin64 v ∧ FarOK v ∧
        |val v - κ * atan2R (F32.val y') (F32.val x')| ≤ 1 / 2 ^ 46 * |κ * atan2R (F32.val y') (F32.val x')| ∧
        1 / 2 ^ 300 ≤ |κ * atan2R (F32.val y') (F32.val x')| ∧ |κ * atan2R (F32.val y') (F32.val x')| ≤ 7 ∧
        (cellFn K cl slow cold name).runM m y x = rndM m v) := by
  rcases rowIR32W_movedM m hK hz hT hO cl (cellIR K (slow.cold cold (v# 17) (v# 16))) (slow.cold cold)
    (f := slow.runM m) (fun a b ρ => rfl) y x with h | ⟨fy, fx, y0, x0, y', x', hm, H, A₀, C₀, i, j, h, l, ax,
      ay, ux, uy, inv, A, e⟩
  · exact .inl h
  have e2 : (cellFn K cl slow cold name).runM m y x = if FarOK (kerM m K (F32.ofW l) (F32.ofW h) (at2 K.T i 0)
      (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1)) then rndM m (kerM m K (F32.ofW l) (F32.ofW h) (at2 K.T i 0)
      (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1)) else slow.runM m y x := by
    refine Eq.trans e ?_
    simp only [cellIR, Exp.evalM, Env.get, decide_eq_true_eq]
    rfl
  obtain ⟨f, v⟩ := kerM_close m hK.poly A
  by_cases ok : FarOK (kerM m K (F32.ofW l) (F32.ofW h) (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1))
  · rw [ite_eq_left ok] at e2
    exact .inr ⟨fy, fx, y0, x0, y', x', hm, _, f, ok, v, A.F0, A.F4, e2⟩
  · rw [ite_eq_right ok] at e2
    exact .inl e2

/-- **The program**: the slow path's result, or `κ·atan2` of the moved operands rounded in `m`. -/
theorem cellFn_moved (m : Mode) {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) (cl : Bool) (slow : Fn2) (cold name : String) (y x : Binary32) :
    (cellFn K cl slow cold name).runM m y x = slow.runM m y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ ∃ y' x' : Binary32,
        Moved cl (F32.val y) (F32.val x) (F32.val y') (F32.val x') ∧
        F32.IsRound m (κ * atan2R (F32.val y') (F32.val x')) ((cellFn K cl slow cold name).runM m y x) ∧
        |κ * atan2R (F32.val y') (F32.val x')| ≤ 7) := by
  refine (run_cases m hK hz hT hO cl slow cold name y x).imp_right ?_
  rintro ⟨a, b, c, d, y', x', hv, v, fv, ok, h, h0, h7, e⟩
  rw [e]
  exact ⟨a, b, c, d, y', x', hv, rnd_cell m fv h h0 h7 ok, h7⟩

/-- Without the clamp. -/
theorem cellFn_cases (m : Mode) {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) (slow : Fn2) (cold name : String) (y x : Binary32) :
    (cellFn K false slow cold name).runM m y x = slow.runM m y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.IsRound m (κ * atan2R (F32.val y) (F32.val x)) ((cellFn K false slow cold name).runM m y x) ∧
        |κ * atan2R (F32.val y) (F32.val x)| ≤ 7) := by
  refine (cellFn_moved m hK hz hT hO false slow cold name y x).imp_right ?_
  rintro ⟨a, b, c, d, y', x', ⟨e1, e2⟩ | ⟨e, -⟩, r⟩
  · rw [e1, e2] at r; exact ⟨a, b, c, d, r⟩
  · exact Bool.noConfusion e

/-- Round-to-nearest, as the promise of `_cr` states it. -/
theorem isRound_rn {X : ℝ} {y : Binary32} (h : F32.IsRound .nearest X y) (h7 : |X| ≤ 7) :
    F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt X := by
  have hM : (8 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have g : ∀ s : ℤ, |s| = 1 → Model.roundAt F32.fmt ((s : ℝ) * 2 ^ (3 : ℤ)) .nearest = s * 2 ^ (3 : ℤ) := fun s hs =>
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨s, 3, rfl, by rw [hs]; norm_num, by norm_num⟩) _
  obtain ⟨a, b⟩ := abs_le.1 h7
  have r1 := Model.roundAt_mono F32.fmt (show X ≤ ((1 : ℤ) : ℝ) * 2 ^ (3 : ℤ) by norm_num; linarith only [b]) .nearest
  have r2 := Model.roundAt_mono F32.fmt (show ((-1 : ℤ) : ℝ) * 2 ^ (3 : ℤ) ≤ X by norm_num; linarith only [a]) .nearest
  rw [g 1 (by norm_num)] at r1
  rw [g (-1) (by norm_num)] at r2
  norm_num at r1 r2
  unfold F32.IsRound at h
  rw [ite_eq_left (abs_le.2 ⟨by linarith only [r2, hM], by linarith only [r1, hM]⟩)] at h
  exact ⟨h.1, h.2.1⟩

end Mathri.Atan2.Row
