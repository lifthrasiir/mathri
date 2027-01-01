/-
The rows of the binary64 modified Bessel functions together: `RowsOK T base sh δ N F` says that the table `T` has a checked
row of `F` for each of the `N` intervals between the values of the words `(base + j)·2^sh` and `(base + j + 1)·2^sh` of
`x + δ`. The row is found from the top bits of `x` (`rowsX`) or of `δ + x` (`rowsY`), and gives a pair (`Row`).
-/
module

public import Mathri.Special.BesselI.F64.Cell
public import Mathri.Special.BesselI.F64.Pair
public import Mathri.Special.F64.LogCell
public import Mathri.Erf.F64.Row.Fn
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.F64.TayRow FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf hiding RowC

set_option exponentiation.threshold 2000

/-- Each of the `N` rows is checked. -/
def RowsOK (T : List (BitVec 64)) (base sh δ N : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ j < N, ∃ a t m, ∃ C : TayRow.RowC, cellOK (rowW T (rowS j) (rowS j)) (rwAt T (rowS j) 12) ((base + j) * 2 ^ sh)
    ((base + j + 1) * 2 ^ sh) δ a t m C = true ∧ Tay F ((a : ℝ) / 2 ^ t) C

/-- The start of the row of `y`. -/
def ixY (sh : ℕ) (k : BitVec 32) (y : Binary64) : BitVec 32 :=
  (BitVec.setWidth 32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) >>> sh) - k) <<< 4

/-- `ixY` at an expression. -/
def ixYIR (sh : ℕ) (k : BitVec 32) {Γ : List Ty} (y : Exp Γ .f64) : Exp Γ .u32 :=
  .shl (.isub (.trunc (.shr (.bits64 y) sh)) (.word k)) 4

/-- The words of a base. -/
def baseOK (base sh N : ℕ) : Bool :=
  decide (47 ≤ sh ∧ sh ≤ 48 ∧ base < 2 ^ 16 ∧ N ≤ 256 ∧ 2 ^ 52 ≤ base * 2 ^ sh ∧ (base + N) * 2 ^ sh < 0x7ff0000000000000) &&
    (List.range (N + 1)).all fun j => isFinW ((base + j) * 2 ^ sh)

private theorem word_sub {w sh base j : ℕ} (hw : w < 2 ^ 64) (h : w / 2 ^ sh = base + j) :
    BitVec.setWidth 32 (BitVec.ofNat 64 w >>> sh) - BitVec.ofNat 32 base = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow, h]
  omega

/-- The row of `y` and its interval. -/
theorem ix_spec {base sh N : ℕ} (hb : baseOK base sh N = true) {y : Binary64} (fy : Fin64 y) (y0 : 0 < val y)
    (h0 : (dq (base * 2 ^ sh) : ℝ) ≤ val y) (h1 : val y < dq ((base + N) * 2 ^ sh)) :
    ∃ j < N, ixY sh (BitVec.ofNat 32 base) y = rowS j ∧ (dq ((base + j) * 2 ^ sh) : ℝ) ≤ val y ∧
      val y < dq ((base + j + 1) * 2 ^ sh) := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hb
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, hf⟩ := hb
  have hs : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign y fy).2.1 (not_lt.1 h); linarith only [this, y0]
  have p52 : (2 : ℕ) ^ sh ∣ 2 ^ 52 := pow_dvd_pow 2 (by omega)
  have ps : 0 < 2 ^ sh := Nat.two_pow_pos sh
  -- comparison with a boundary
  have cmp : ∀ i ≤ N, (ExecFloat.Binary.toNatBits y < (base + i) * 2 ^ sh → val y < dq ((base + i) * 2 ^ sh)) ∧
      ((base + i) * 2 ^ sh ≤ ExecFloat.Binary.toNatBits y → (dq ((base + i) * 2 ^ sh) : ℝ) ≤ val y) := by
    intro i hi
    have l1 : base * 2 ^ sh ≤ (base + i) * 2 ^ sh := Nat.mul_le_mul_right _ (by omega)
    have l2 : (base + i) * 2 ^ sh ≤ (base + N) * 2 ^ sh := Nat.mul_le_mul_right _ (by omega)
    have f := hf i (by omega)
    have c := (word_cmp fy (c := (base + i) * 2 ^ sh) (by omega)).1
    have g := word_ge fy (c := (base + i) * 2 ^ sh) (by omega)
    rw [Nat.mod_eq_of_lt hs, abs_of_pos y0, wordAbs_dq f (by omega) (by omega)] at c g
    exact ⟨c, fun h => g (not_lt.2 h)⟩
  have w0 : base * 2 ^ sh ≤ ExecFloat.Binary.toNatBits y := by
    by_contra h
    have c := cmp 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at c
    exact absurd (c.1 (not_le.1 h)) (not_lt.2 h0)
  have w1 : ExecFloat.Binary.toNatBits y < (base + N) * 2 ^ sh := by
    by_contra h
    have := (cmp N le_rfl).2 (not_lt.1 h); linarith only [this, h1]
  set n := ExecFloat.Binary.toNatBits y / 2 ^ sh with hn
  have n0 : base ≤ n := (Nat.le_div_iff_mul_le ps).2 w0
  have n1 : n < base + N := (Nat.div_lt_iff_lt_mul ps).2 w1
  have e0 : n * 2 ^ sh ≤ ExecFloat.Binary.toNatBits y := Nat.div_mul_le_self _ _
  have e1 : ExecFloat.Binary.toNatBits y < (n + 1) * 2 ^ sh := (Nat.div_lt_iff_lt_mul ps).1 (Nat.lt_succ_self _)
  obtain ⟨j, hj⟩ : ∃ j, n = base + j := ⟨n - base, by omega⟩
  rw [hj] at e0 e1
  refine ⟨j, by omega, ?_, (cmp j (by omega)).2 e0, (cmp (j + 1) (by omega)).1 e1⟩
  unfold ixY rowS
  rw [word_sub (by omega) (hn ▸ hj)]

/-- **The row by the top bits of `x`.** -/
theorem rowsX (f : Bool) {T : List (BitVec 64)} {base sh N : ℕ} {F : ℝ → ℝ} (hb : baseOK base sh N = true)
    (h : RowsOK T base sh 0 N F) (hpos : ∀ x, 0 ≤ x → 0 < F x) {x : Binary64} (fx : Fin64 x) (x0 : 0 < val x)
    (h0 : (dq (base * 2 ^ sh) : ℝ) ≤ val x) (h1 : val x < dq ((base + N) * 2 ^ sh)) :
    Pr (dirP f T (ixY sh (BitVec.ofNat 32 base) x) x).1 (dirP f T (ixY sh (BitVec.ofNat 32 base) x) x).2 (F (val x))
      (164 / 2 ^ 62) (1 / 2 ^ 9) ∧ 1 / 2 ^ 10 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  obtain ⟨j, hj, hi, l, r⟩ := ix_spec hb fx x0 h0 h1
  obtain ⟨a, t, m, C, hc, hF⟩ := h j hj
  rw [hi]
  obtain ⟨c1, c2, c3, c4, c5⟩ := cell_spec f (fun h => absurd rfl h) hF hc hpos fx x0.le
    (by rw [Nat.cast_zero, add_zero]; linarith only [l, (by positivity : (0 : ℝ) < 1 / 2 ^ 45)])
    (by rw [Nat.cast_zero, add_zero]; exact r.le) rfl
  exact ⟨⟨c1, c2, c3, c4⟩, c5⟩

/-- **The row by the top bits of `δ + x`**, `o` the double `δ`. -/
theorem rowsY (f : Bool) {T : List (BitVec 64)} {base sh N δ : ℕ} {F : ℝ → ℝ} (hb : baseOK base sh N = true)
    (h : RowsOK T base sh δ N F) (hL : Lip F) (hpos : ∀ x, 0 ≤ x → 0 < F x) {x o : Binary64} (fx : Fin64 x) (x0 : 0 ≤ val x)
    (fo : Fin64 o) (vo : val o = δ) (d1 : 1 ≤ δ) (d2 : δ ≤ 4) (h0 : (dq (base * 2 ^ sh) : ℝ) ≤ δ)
    (h1 : val (o + x) < dq ((base + N) * 2 ^ sh)) (h2 : val x ≤ 32) :
    Pr (dirP f T (ixY sh (BitVec.ofNat 32 base) (o + x)) x).1 (dirP f T (ixY sh (BitVec.ofNat 32 base) (o + x)) x).2
      (F (val x)) (164 / 2 ^ 62) (1 / 2 ^ 9) ∧ 1 / 2 ^ 10 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  have d1' : (1 : ℝ) ≤ δ := by exact_mod_cast d1
  have d2' : (δ : ℝ) ≤ 4 := by exact_mod_cast d2
  obtain ⟨fy, vy⟩ := add_ok fo fx (by
    rw [vo, abs_of_nonneg (by linarith only [x0, d1'])]; exact le_trans (by linarith only [h2, d2']) (by norm_num : (36 : ℝ) ≤ 2 ^ 64))
  rw [vo] at vy
  have g0 : OnGrid (δ : ℝ) := by rw [← vo]; exact onGrid_val fo
  have y1 : (δ : ℝ) ≤ val (o + x) := by rw [vy]; exact rn_ge g0 (by linarith only [x0])
  obtain ⟨j, hj, hi, l, r⟩ := ix_spec hb fy (by linarith only [y1, d1']) (h0.trans y1) h1
  obtain ⟨a, t, m, C, hc, hF⟩ := h j hj
  rw [hi]
  have er := rn_err (δ + val x)
  rw [← vy, abs_of_nonneg (by linarith only [x0, d1'] : 0 ≤ δ + val x)] at er
  have e2 : (δ + val x) / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 45 := by
    refine (add_le_add_left (div_le_div_of_nonneg_right (by linarith only [h2, d2'] : δ + val x ≤ 36) (by positivity)) _).trans (by norm_num)
  have hf : isFinW ((base + j + 1) * 2 ^ sh) = true := by
    simp only [baseOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hb; exact hb.2 (j + 1) (by omega)
  obtain ⟨c1, c2, c3, c4, c5⟩ := cell_spec f (fun _ => hL) hF hc hpos fx x0
    (by linarith only [l, (abs_le.1 er).2, e2])
    (by
      by_contra hc'
      have g := rn_ge (z := δ + val x) (c := dq ((base + j + 1) * 2 ^ sh))
        (by obtain ⟨f1, v1⟩ := of_decodes (decodes_dq hf); rw [← v1]; exact onGrid_val f1) (by linarith only [not_le.1 hc'])
      rw [← vy] at g; linarith only [g, r]) rfl
  exact ⟨⟨c1, c2, c3, c4⟩, c5⟩

end Mathri.Special.BesselI.F64
