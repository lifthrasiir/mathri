/-
The accuracy of one row of `Mathri.Atan.Row.ker`, by computation (`rowOK`, `rowOK_spec`): the
rounding errors by `Mathri.IR.SL.absRun`, the polynomial by `Mathri.AtanCell.ok`, together within
`2^-M` of `κ·arctan a` relatively.
-/
module

public import Mathri.Atan.F32.CR.Row.Fn
public import Mathri.IR.SL.Sound
public import Mathri.Real.AtanCell

@[expose] public section

namespace Mathri.Atan.Row

open Mathri.IR Mathri.F64 FloatLib.Floats Real

/-- The half-width of the cell `i`, times `2^10`. -/
def cellH (i : ℕ) : ℕ := 2 ^ (i / 16)

/-- The centre of the cell `i`, times `2^10`. -/
def cellC (i : ℕ) : ℕ := 2 ^ (i / 16) * (33 + 2 * (i % 16))

def rowQ (T : List (BitVec 64)) (i k : ℕ) : ℚ :=
  (ExecFloat.Binary.toRat? (SL.word (T.getD (8 * i + k) 0).toNat)).getD 0

/-- `t_k·h^k` in units of `2^-256`. -/
def rowP (T : List (BitVec 64)) (i : ℕ) : List ℤ :=
  (List.range 8).map fun k => (rowQ T i k * cellH i ^ k * 2 ^ (256 - 10 * k)).num

/-- `κ = k0·2^-256` but for `ek·2^-256`; the reduced argument needs no power of `ρ`. -/
def cfgK (k0 : ℤ) (ek : ℕ) : AtanCell.Cfg := { K := 256, S := 10, n := 18, d := 80, k0, ek }

def cfgS : SL.Cfg := { R := 2 ^ 256, L := 0 }

/-- What the error of the approximation adds to its bound `E`: the remainders of the series. -/
def slack (ek : ℕ) : ℕ := 2 ^ 180 + 2 ^ 180 + 2 * ek

/-- The check of the row `i`: relative error at most `2^-M`. -/
def rowOK (M : ℕ) (k0 : ℤ) (ek : ℕ) (T : List (BitVec 64)) (i : ℕ) : Bool :=
  ((List.range 8).all fun k =>
    (ExecFloat.Binary.toRat? (SL.word (T.getD (8 * i + k) 0).toNat)).isSome &&
      (rowQ T i k * cellH i ^ k * 2 ^ (256 - 10 * k)).den == 1) &&
  match (do
    let ts ← [7, 6, 5, 4, 3, 2, 1, 0].mapM fun k => SL.cst (T.getD (8 * i + k) 0).toNat
    SL.absRun cfgS ops ({ m := cellH i * 2 ^ 246, l := 0, e := 0, p := 0, g := 28 } :: ts)) with
  | some (y :: _) =>
    let B := (y.l - y.e * 2 ^ M) / (2 ^ M + 1)
    y.p == 0 && decide (slack ek < B) &&
      AtanCell.ok (cfgK k0 ek) (cellC i) (cellH i) (rowP T i) (2 ^ 180) (2 ^ 180) (B - slack ek) 2
  | _ => false

/-- The ideal of the kernel: the exact polynomial. -/
private theorem ideal_eq (t0 t1 t2 t3 t4 t5 t6 t7 r : Binary64) (R : ℝ) :
    (SL.irun ops [r, t7, t6, t5, t4, t3, t2, t1, t0]
      [R, val t7, val t6, val t5, val t4, val t3, val t2, val t1, val t0]).getD 0 0 =
      val t0 + R * (val t1 + R * (val t2 + R * (val t3 + R * (val t4 + R * (val t5 +
        R * (val t6 + R * val t7)))))) := by
  simp only [ops, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  ring

private theorem rowQ_val {T : List (BitVec 64)} {i k : ℕ}
    (h : (ExecFloat.Binary.toRat? (SL.word (T.getD (8 * i + k) 0).toNat)).isSome = true) :
    ((rowQ T i k : ℚ) : ℝ) = val (SL.word (T.getD (8 * i + k) 0).toNat) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  rw [rowQ, hq, Option.getD_some]
  exact (ExecFloat.Binary.toReal_of_toRat?_eq_some hq).symm

private theorem num_of_den {q : ℚ} (h : (q.den == 1) = true) : ((q.num : ℤ) : ℝ) = q := by
  have : q.den = 1 := by simpa using h
  exact_mod_cast Rat.intCast_num_of_den_eq_one this

/-- **A row that passes**: for the reduced argument `r = h·x`, `|x| ≤ 1`, a multiple of `2^-28`, the
kernel is within `2^-M·κ·arctan(c + r)` of `κ·arctan(c + r)`, which is positive. -/
theorem rowOK_spec {M : ℕ} {k0 : ℤ} {ek : ℕ} {T : List (BitVec 64)} {i : ℕ}
    (h : rowOK M k0 ek T i = true) {κ : ℝ} (hκ : |κ * 2 ^ 256 - k0| ≤ (ek : ℝ)) (h0 : 0 ≤ κ)
    (h1 : κ ≤ 1) {r : Binary64} (hr : Fin64 r) {x : ℝ} (hx : |x| ≤ 1)
    (hv : val r = cellH i * x / 2 ^ 10) {n : ℤ} (hn : val r * 2 ^ 28 = n) :
    let t := fun k => SL.word (T.getD (8 * i + k) 0).toNat
    let y := (SL.run ops [r, t 7, t 6, t 5, t 4, t 3, t 2, t 1, t 0]).getD 0 (SL.word 0)
    let A := κ * arctan ((cellC i + cellH i * x) / 2 ^ 10)
    Fin64 y ∧ 0 < A ∧ |val y - A| ≤ 1 / 2 ^ M * A := by
  intro t y A
  unfold rowOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hden, h⟩ := h
  split at h
  case h_2 => exact absurd h (by simp)
  rename_i Y rs hsome
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hsome
  obtain ⟨ts, hts, hrun⟩ := hsome
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hp, hB⟩, hok⟩ := h
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at hts
  obtain ⟨a7, g7, l7, ⟨a6, g6, l6, ⟨a5, g5, l5, ⟨a4, g4, l4, ⟨a3, g3, l3, ⟨a2, g2, l2,
    ⟨a1, g1, l1, ⟨a0, g0, l0, e0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hts
  subst e0
  have hS := SL.S_pos
  have hSe := SL.S_eq
  -- the rounding errors
  have okc : cfgS.Ok 1 := ⟨zero_le_one, le_rfl, by rw [hSe]; norm_num [cfgS], .inr (by norm_num [cfgS])⟩
  have hrG : ({ m := cellH i * 2 ^ 246, l := 0, e := 0, p := 0, g := 28 } : SL.AV).Good 1 r (val r) := by
    refine ⟨hr, ⟨?_, ?_, ?_, fun _ => ⟨n, hn⟩⟩⟩
    · rw [hv, hSe, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (cellH i)),
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 10)]
      push_cast
      have := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (cellH i))
      rw [pow_zero, mul_one, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [this]
    · simp only [Nat.cast_zero, zero_mul]; positivity
    · simp
  have G : SL.Goods 1 [_, a7, a6, a5, a4, a3, a2, a1, a0] [r, t 7, t 6, t 5, t 4, t 3, t 2, t 1, t 0]
      [val r, val (t 7), val (t 6), val (t 5), val (t 4), val (t 3), val (t 2), val (t 1), val (t 0)] :=
    ⟨hrG, SL.cst_good _ g7, SL.cst_good _ g6, SL.cst_good _ g5, SL.cst_good _ g4, SL.cst_good _ g3,
      SL.cst_good _ g2, SL.cst_good _ g1, SL.cst_good _ g0, trivial⟩
  obtain ⟨fy, H⟩ := SL.absRun_last okc G hrun
  rw [ideal_eq] at H
  obtain ⟨-, hl, he, -⟩ := H
  rw [hp, pow_zero, mul_one] at hl he
  -- the polynomial
  have hd : ∀ k < 8, _ := fun k hk =>
    Bool.and_eq_true_iff.1 (List.all_eq_true.1 hden k (List.mem_range.2 hk))
  have q : ∀ k < 8, (((rowQ T i k * cellH i ^ k * 2 ^ (256 - 10 * k)).num : ℤ) : ℝ) =
      rowQ T i k * cellH i ^ k * 2 ^ (256 - 10 * k) := fun k hk => by
    rw [num_of_den (hd k hk).2]; push_cast; rfl
  have hP : Poly.ev (rowP T i) x = (val (t 0) + val r * (val (t 1) + val r * (val (t 2) + val r *
      (val (t 3) + val r * (val (t 4) + val r * (val (t 5) + val r * (val (t 6) + val r *
        val (t 7)))))))) * SL.S := by
    have e : rowP T i = [0, 1, 2, 3, 4, 5, 6, 7].map fun k =>
        (rowQ T i k * cellH i ^ k * 2 ^ (256 - 10 * k)).num := rfl
    rw [e]
    simp only [List.map_cons, List.map_nil, Poly.ev]
    rw [q 0 (by norm_num), q 1 (by norm_num), q 2 (by norm_num), q 3 (by norm_num),
      q 4 (by norm_num), q 5 (by norm_num), q 6 (by norm_num), q 7 (by norm_num),
      rowQ_val (hd 0 (by norm_num)).1, rowQ_val (hd 1 (by norm_num)).1, rowQ_val (hd 2 (by norm_num)).1, rowQ_val (hd 3 (by norm_num)).1, rowQ_val (hd 4 (by norm_num)).1, rowQ_val (hd 5 (by norm_num)).1, rowQ_val (hd 6 (by norm_num)).1,
      rowQ_val (hd 7 (by norm_num)).1, hv, hSe]
    simp only [t]
    generalize (cellH i : ℝ) = c
    norm_num
    ring
  have happ := AtanCell.ok_spec hok hκ h0 h1 hx
  rw [hP] at happ
  set Q := val (t 0) + val r * (val (t 1) + val r * (val (t 2) + val r *
      (val (t 3) + val r * (val (t 4) + val r * (val (t 5) + val r * (val (t 6) + val r *
        val (t 7)))))))
  set B := (Y.l - Y.e * 2 ^ M) / (2 ^ M + 1) with hBd
  have hK : (cfgK k0 ek).K = 256 := rfl
  have hS10 : (cfgK k0 ek).S = 10 := rfl
  have hek : (cfgK k0 ek).ek = ek := rfl
  rw [hK, hS10, hek, ← hSe] at happ
  push_cast at happ
  rw [Nat.cast_sub hB.le] at happ
  have hsl : ((slack ek : ℕ) : ℝ) = 2 ^ 180 + 2 ^ 180 + 2 * ek := by unfold slack; push_cast; ring
  rw [hsl] at happ
  have happ' : |Q * SL.S - A * SL.S| ≤ B := by
    refine le_trans (le_of_eq ?_) (happ.trans (le_of_eq (by ring)))
    rfl
  have hAn : 0 ≤ A := mul_nonneg h0 (arctan_nonneg.2 (by
    have hc : ((cellH i : ℕ) : ℝ) ≤ cellC i := by
      unfold cellH cellC; push_cast
      have : (0 : ℝ) < 2 ^ (i / 16) := by positivity
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) (i % 16)]
    have h2 := (abs_le.1 hx).1
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (cellH i))
    apply div_nonneg _ (by positivity)
    linarith only [hc, h3]))
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  have hBl : B * (2 ^ M + 1) + Y.e * 2 ^ M ≤ Y.l := by
    have h2 := Nat.div_mul_le_self (Y.l - Y.e * 2 ^ M) (2 ^ M + 1)
    rw [← hBd] at h2
    have h3 : 0 < B * (2 ^ M + 1) := by positivity
    omega
  have hBl' : (B : ℝ) * (2 ^ M + 1) + Y.e * 2 ^ M ≤ Y.l := by exact_mod_cast hBl
  have hB0' : (0 : ℝ) < B := by exact_mod_cast hB0
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  -- `A·S ≥ l - B`
  have hQA : |Q| * SL.S ≤ A * SL.S + B := by
    have h2 := abs_sub_abs_le_abs_sub (Q * SL.S) (A * SL.S)
    rw [abs_mul, abs_of_pos hS, abs_of_nonneg (mul_nonneg hAn hS.le)] at h2
    linarith only [h2, happ']
  have hAl : ((B : ℝ) + Y.e) * 2 ^ M ≤ A * SL.S := by linarith only [hQA, hl, hBl']
  refine ⟨fy, ?_, ?_⟩
  · have h2 : 0 < ((B : ℝ) + Y.e) * 2 ^ M :=
      mul_pos (add_pos_of_pos_of_nonneg hB0' (Nat.cast_nonneg _)) hM
    exact (mul_pos_iff_of_pos_right hS).1 (h2.trans_le hAl)
  · have h2 : |val y - A| * SL.S ≤ Y.e + B := by
      have h3 := abs_sub_le (val y) Q A
      have h4 : |Q - A| * SL.S ≤ B := by
        have h5 := happ'
        rwa [← sub_mul, abs_mul, abs_of_pos hS] at h5
      have h5 := mul_le_mul_of_nonneg_right h3 hS.le
      have h6 : |val y - Q| * SL.S ≤ Y.e := he
      linarith only [h4, h5, h6]
    have h3 : |val y - A| * SL.S ≤ (1 / 2 ^ M * A) * SL.S := by
      rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, le_div_iff₀ hM]
      have := mul_le_mul_of_nonneg_right h2 hM.le
      linarith only [this, hAl]
    exact le_of_mul_le_mul_right h3 hS

end Mathri.Atan.Row
