/-
What the binary32 programs need of their tables and constants (`RowOK`, `FarOK`), and the checks that give it: of the rows by
balls at the centers (`chkJ`, `chkY`) and of the far path by intervals (`far_ok`).
-/
module

public import Mathri.Special.BesselJ.F32.Fn
public import Mathri.Special.BesselJ.F32.FarSpec
public import Mathri.Special.BesselJ.F32.Tab
public import Mathri.Special.BesselJ.F32.RowLow
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselI.F32 Mathri.Special.BesselK FloatLib.Floats

/-- The row `i` gives `f` between `l` and `u`. -/
def RowOK (f : ℝ → ℝ) (T : List (BitVec 64)) (i : ℕ) (l u : ℝ) : Prop :=
  ∀ (m : Mode) (fma : Bool) {r : BitVec 32}, r.toNat = 13 * i → ∀ {x : Binary64}, Fin64 x → l ≤ val x → val x ≤ u → (1 / 2 ≤ val x → ∃ n : ℤ, 2 ^ 24 * val x = n) →
    Fin64 (rowV m fma T r x) ∧ |val (rowV m fma T r x) - f (val x)| ≤ 1 / 2 ^ 26 * |f (val x)|

/-- The far path gives the function. -/
def FarOK (y : Bool) (n : ℕ) (W : FarW) : Prop :=
  ∀ (m : Mode) (fma : Bool) {x : Binary32}, F32.Fin32 x → ∀ {X : ℝ}, X = |F32.val x| → 24 ≤ X → ∀ {a : Binary64}, Fin64 a → val a = X →
    let v := farV m fma hiT midT W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) a
    Fin64 v ∧ |val v - fR y n X| ≤ 3 / 2 / 2 ^ 26 * |fR y n X| ∧ |fR y n X| ≤ 1

/-! ## The rows -/

/-- The row `i` of `J_0`, or of `J_1` if `o`. -/
def chkJ (K N : ℕ) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (C : Cell) : Bool :=
  cenOK N C.a C.j && decide (C.lo = 2 * i - 1) && decide (C.hi = 2 * i + 1) && decide (C.g = 1) && decide (1 ≤ i) &&
  rowChk K o T i (cenJ K N C.j C.a) C

theorem chkJ_ok {K N : ℕ} {o : Bool} {T : List (BitVec 64)} {i M : ℕ} {C : Cell} (hT : 13 * M ≤ T.length) (hM : M ≤ 100) (hi : i < M)
    (h : chkJ K N o T i C = true) : RowOK (jR o.toNat) T i (i - 1 / 2) (i + 1 / 2) := by
  simp only [chkJ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  obtain ⟨i0, i1⟩ := cenJ_ok (P := K) h1
  intro m fma r hr x fx l u hn
  have hl : 1 / 2 ≤ val x := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast h5
    linarith only [l, this]
  have := row_ok m fma hT hM hi hr h6 sol_j i0 i1 fx (by rw [h2, h4, Nat.cast_sub (by omega)]; push_cast; linarith only [l])
    (by rw [h3, h4]; push_cast; linarith only [u]) (hn hl)
  cases o <;> exact this

/-- A ball of `gK` in units of `2^-K`. -/
def gB (K : ℕ) : B := lin 1 0 (2 ^ (280 - K)) Const.G Const.G

theorem gB_ok {K : ℕ} (hK : K ≤ 280) : In K (gB K) gK := by
  have h := Const.G_ok
  have e : (2 : ℝ) ^ 280 = 2 ^ K * 2 ^ (280 - K) := by rw [← pow_add]; congr 1; omega
  have h' : In K Const.G (2 ^ (280 - K) * gK) := by unfold In at h ⊢; rw [← mul_assoc, ← e]; exact h
  refine in_eq (lin_ok h' h' 1 0 (Nat.two_pow_pos (280 - K))) ?_
  push_cast; field_simp; ring

/-- The row `i` of `Y_0`, or of `Y_1` if `o`; `T2` is a ball of `2/π`. -/
def chkY (K N Nl : ℕ) (T2 : B) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (C : Cell) : Bool :=
  cenOK N C.a C.j && decide ((C.lo, C.hi, C.g) = endY i) && piOK K T2 && decide (K ≤ 280) && decide (2 ^ C.g ≤ 2 * C.lo) &&
  forceN C.a.log2 fun e => decide (2 ^ e ≤ C.a) && decide (C.a ≤ 3 * 2 ^ e) && rowChk K o T i (cenY K N Nl e C.j C.a (gB K) T2) C

theorem chkY_ok {K N Nl : ℕ} {T2 : B} {o : Bool} {T : List (BitVec 64)} {i M : ℕ} {C : Cell} (hT : 13 * M ≤ T.length) (hM : M ≤ 100)
    (hi : i < M) (h : chkY K N Nl T2 o T i C = true) :
    RowOK (yR o.toNat) T i ((endY i).1 / 2 ^ (endY i).2.2) ((endY i).2.1 / 2 ^ (endY i).2.2) := by
  simp only [chkY, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h8⟩, ⟨h5, h6⟩, h7⟩ := h
  obtain ⟨i0, i1⟩ := cenY_ok (P := K) (Nl := Nl) (gB_ok h4) (piOK_spec h3) h1 h5 h6
  intro m fma r hr x fx l u hn
  rw [← h2] at l u
  have := row_ok m fma hT hM hi hr h7 sol_y i0 i1 fx l u (hn (le_trans (by
    have h0 : (2 : ℝ) ^ C.g ≤ 2 * C.lo := by exact_mod_cast h8
    rw [div_le_div_iff₀ two_pos (by positivity)]; linarith only [h0]) l))
  cases o <;> exact this

/-- The row `i < 24` of `Y_0`, or of `Y_1` if `o`, below `1/2`. -/
def chkYL (K N Nl : ℕ) (T2 : B) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (C : Cell) : Bool :=
  cenOK N C.a C.j && decide ((C.lo, C.hi, C.g) = endY i) && piOK K T2 && decide (K ≤ 280) &&
  forceN C.a.log2 fun e => decide (2 ^ e ≤ C.a) && decide (C.a ≤ 3 * 2 ^ e) &&
    rowChkL K (2 ^ (7 - i / 4)) (10 - i / 4) o T i (cenY K N Nl e C.j C.a (gB K) T2) C

theorem chkYL_ok {K N Nl : ℕ} {T2 : B} {o : Bool} {T : List (BitVec 64)} {i M : ℕ} {C : Cell} (hT : 13 * M ≤ T.length) (hM : M ≤ 100)
    (hi : i < M) (h : chkYL K N Nl T2 o T i C = true) :
    RowOK (yR o.toNat) T i ((endY i).1 / 2 ^ (endY i).2.2) ((endY i).2.1 / 2 ^ (endY i).2.2) := by
  simp only [chkYL, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  obtain ⟨i0, i1⟩ := cenY_ok (P := K) (Nl := Nl) (gB_ok h4) (piOK_spec h3) h1 h5 h6
  intro m fma r hr x fx l u _
  rw [← h2] at l u
  have := rowL_ok m fma hT hM hi hr h7 sol_y i0 i1 fx l u
  cases o <;> exact this

/-- A check of the elements of a list with their indices from `i` on. -/
def allI {α : Type} (f : ℕ → α → Bool) : List α → ℕ → Bool
  | [], _ => true
  | a :: l, i => f i a && allI f l (i + 1)

theorem allI_ok {α : Type} {f : ℕ → α → Bool} {P : ℕ → Prop} (hP : ∀ i a, f i a = true → P i) :
    ∀ (l : List α) (i : ℕ), allI f l i = true → ∀ j, i ≤ j → j < i + l.length → P j
  | [], i, _, j, h1, h2 => by simp at h2; omega
  | a :: l, i, h, j, h1, h2 => by
    simp only [allI, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with e | e
    · exact e ▸ hP i a h.1
    · exact allI_ok hP l (i + 1) h.2 j e (by simp only [List.length_cons] at h2; omega)

/-! ## The far path -/

/-- The intervals follow each other from `u` to `2^128`. -/
def rngs (Z : FarZ) (n : ℕ) : List Rng → ℕ → Bool
  | [], u => decide (2 ^ 128 ≤ u)
  | R :: l, u => decide (R.lo ≤ u) && rgOK Z n R && rngs Z n l R.hi

theorem far_ok {W : FarW} {Z : FarZ} (hW : wOK W Z = true) {y : Bool} {n : ℕ} (hn : n ≤ 1) (hD : W.D.toNat = offD y n * 2 ^ 61)
    {l : List Rng} (hl : rngs Z n l 24 = true) (hA : ∀ R ∈ l, Away Z y n R) : FarOK y n W := by
  intro md fma x hx X hX h24 a fa va
  have go : ∀ (l : List Rng) (u : ℕ), rngs Z n l u = true → (∀ R ∈ l, Away Z y n R) → (u : ℝ) ≤ |F32.val x| →
      ∃ R ∈ l, rgOK Z n R = true ∧ (R.lo : ℝ) ≤ |F32.val x| ∧ |F32.val x| ≤ R.hi := by
    intro l
    induction l with
    | nil =>
      intro u h _ hu
      simp only [rngs, decide_eq_true_eq] at h
      have h1 := F32.abs_val_lt x hx
      rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) from rfl, zpow_natCast] at h1
      have h2 : ((2 ^ 128 : ℕ) : ℝ) ≤ u := by exact_mod_cast h
      push_cast at h2; linarith only [h1, h2, hu]
    | cons R l ih =>
      intro u h hA hu
      simp only [rngs, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rcases le_or_gt |F32.val x| (R.hi : ℝ) with h4 | h4
      · exact ⟨R, List.mem_cons_self, h2, le_trans (by exact_mod_cast h1) hu, h4⟩
      · obtain ⟨R', m, h5⟩ := ih R.hi h3 (fun R' m => hA R' (List.mem_cons_of_mem _ m)) h4.le
        exact ⟨R', List.mem_cons_of_mem _ m, h5⟩
  obtain ⟨R, m, h1, h2, h3⟩ := go l 24 hl hA (by push_cast; rw [← hX]; exact h24)
  exact far_spec md fma hW hn hD h1 (hA R m) hx hX (hX ▸ h2) (hX ▸ h3) fa va

/-- As `Away`, for `lo ≤ x ≤ hi` and the distance `η`. -/
def AwIn (Z : FarZ) (y : Bool) (n lo hi : ℕ) (η : ℚ) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → (lo : ℝ) ≤ |F32.val x| → |F32.val x| ≤ hi → ∀ m : ℤ,
    (η : ℝ) ≤ |(|F32.val x| + ph Z.K Z.c |F32.val x|) - (4 * m + offZ y n) * (Real.pi / 4)|

theorem AwIn.trans {Z : FarZ} {y : Bool} {n a b c : ℕ} {η : ℚ} (h1 : AwIn Z y n a b η) (h2 : AwIn Z y n b c η) :
    AwIn Z y n a c η := fun x hx l u m => by
  rcases le_total |F32.val x| (b : ℝ) with h | h
  · exact h1 x hx l h m
  · exact h2 x hx h u m

theorem away_in {Z : FarZ} {y : Bool} {n : ℕ} {R : Rng} (h : AwIn Z y n R.lo R.hi (R.H / 2 ^ R.Q)) : Away Z y n R :=
  fun x hx l u m => by have := h x hx l u m; push_cast at this; exact this

/-- A piece, up to `hi` for the multiples of `2^(E - 23)`: the precision `Q`, `A` near `2^Q·π/4`, the distance `H`, the zeros from
`k₀` to `k₁` and the numbers of the zeros in the blocks. -/
structure Iv where
  hi : ℕ
  E : ℕ
  Q : ℕ
  A : ℕ
  H : ℕ
  k₀ : ℕ
  k₁ : ℕ
  l : List ℕ

def ivChk (Z : FarZ) (o : ℕ) (η : ℚ) (I : Iv) (lo : ℕ) : Bool :=
  decide (2 ^ I.E ≤ lo) && decide (23 ≤ I.Q + I.E) && decide (η ≤ I.H / 2 ^ I.Q) &&
    decide (((I.A - 1 : ℤ) : ℚ) * 4 ≤ 2 ^ I.Q * Mathri.Real.piLo270) && decide (2 ^ I.Q * Mathri.Real.piHi270 ≤ ((I.A + 1 : ℤ) : ℚ) * 4) &&
    ivOK I.Q Z.K Z.c 3 I.A o (I.Q + I.E - 23) I.H lo I.hi I.k₀ I.k₁ I.l

/-- The pieces from `lo` to `hi`. -/
def ivsOK (Z : FarZ) (o : ℕ) (η : ℚ) (hi : ℕ) : List Iv → ℕ → Bool
  | [], _ => false
  | I :: L, lo => ivChk Z o η I lo && (decide (I.hi = hi) || ivsOK Z o η hi L I.hi)

theorem iv_ok {Z : FarZ} (hp : phOK Z.K Z.c = true) {o : ℕ} {η : ℚ} {I : Iv} {lo : ℕ} (h : ivChk Z o η I lo = true) {x : Binary32} (hx : F32.Fin32 x)
    (l : (lo : ℝ) ≤ |F32.val x|) (u : |F32.val x| ≤ I.hi) (m : ℤ) :
    (η : ℝ) ≤ |(|F32.val x| + ph Z.K Z.c |F32.val x|) - (4 * m + o) * (Real.pi / 4)| := by
  simp only [ivChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  obtain ⟨c, p, hc⟩ : ∃ c p, Z.c = c :: p := by
    cases h : Z.c with
    | nil => rw [h] at hp; simp [phOK] at hp
    | cons c p => exact ⟨c, p, rfl⟩
  rw [hc] at hp h6 ⊢
  have hτ : |2 ^ I.Q * (Real.pi / 4) - I.A| ≤ 1 := by
    have a1 := (Rat.cast_le (K := ℝ)).2 h4
    have a2 := (Rat.cast_le (K := ℝ)).2 h5
    push_cast at a1 a2
    have l1 := mul_le_mul_of_nonneg_left Mathri.Real.piLo270_lt.le (by positivity : (0 : ℝ) ≤ 2 ^ I.Q)
    have l2 := mul_le_mul_of_nonneg_left Mathri.Real.lt_piHi270.le (by positivity : (0 : ℝ) ≤ 2 ^ I.Q)
    rw [abs_le]; constructor <;> linarith only [a1, a2, l1, l2]
  have hEr : (2 : ℝ) ^ (I.E : ℤ) ≤ |F32.val x| := le_trans (by rw [zpow_natCast]; exact_mod_cast h1) l
  obtain ⟨j, hj⟩ := F32.exists_int_of_le (F32.onGrid_val hx) I.E hEr
  have hj' : |F32.val x| = ((|j| : ℤ) : ℝ) * 2 ^ ((I.E : ℤ) - 23) := by
    rw [hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((I.E : ℤ) - 23)), Int.cast_abs]
  have e : (2 : ℝ) ^ I.Q * |F32.val x| = ((|j| : ℤ) : ℝ) * 2 ^ (I.Q + I.E - 23) := by
    rw [hj', mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2; push_cast [h2]; ring
  have h3' := (Rat.cast_le (K := ℝ)).2 h3
  push_cast at h3'
  exact h3'.trans (ivOK_spec hp h6 hτ l u e m)

theorem ivs_ok {Z : FarZ} (hp : phOK Z.K Z.c = true) {y : Bool} {n hi : ℕ} {η : ℚ} : ∀ {l : List Iv} {lo : ℕ},
    ivsOK Z (offZ y n) η hi l lo = true → AwIn Z y n lo hi η
  | [], _, h => by simp [ivsOK] at h
  | I :: L, lo, h => by
    simp only [ivsOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have a : AwIn Z y n lo I.hi η := fun x hx l u m => iv_ok hp h1 hx l u m
    rcases h2 with h2 | h2
    · exact h2 ▸ a
    · exact a.trans (ivs_ok hp h2)

end Mathri.Special.BesselJ.F32
