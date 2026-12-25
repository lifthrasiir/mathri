/-
The kernel of the rows in binary32 arithmetic, with one coefficient:
`v = fma(g, fma(h, k, t), C)`, `h = fma(-c, b, a)/fma(c, a, b)`, all binary32 (`ker32`). It is within
`2^-12` of `F = κ·atan2(y, x)`, relatively (`ker32_close`): `k ≈ κ·(1 - 1/6144)` halves the error of
`κ·h` against `κ·arctan h` for `|h| ≤ 1/32`. Its tables are those of `Mathri.Atan2.Row` rounded to
binary32 (`tab32OK`).
-/
module

public import Mathri.Atan2.Row.Arg
public import Mathri.F32.Decode
import Mathri.Atan2.F32.Pn.Spec
import Mathri.F32.EFT
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.F64 (f64w)

set_option exponentiation.threshold 2000

/-! ## The tables -/

/-- The binary32 of a word. -/
def w32 (w : ℕ) : Binary32 := ExecFloat.Binary.ofNatBits w

/-- `v` is the binary64 `w` within `e`, relatively. -/
def chk32 (w : BitVec 64) (v : BitVec 32) (e : ℚ) : Bool :=
  match ExecFloat.Binary.toRat? (f64w w.toNat), ExecFloat.Binary.toRat? (w32 v.toNat) with
  | some p, some q => decide (q - p ≤ e * p ∨ q - p ≤ -(e * p)) && decide (p - q ≤ e * p ∨ p - q ≤ -(e * p))
  | _, _ => false

/-- The first `n` rows of `T'` are those of `T` within `e0` and `e1`. -/
def rows32OK (e0 e1 : ℚ) : ℕ → List (BitVec 64) → List (BitVec 32) → Bool
  | 0, _, _ => true
  | n + 1, c :: t :: T, c' :: t' :: T' => chk32 c c' e0 && chk32 t t' e1 && rows32OK e0 e1 n T T'
  | _ + 1, _, _ => false

/-- The tables in binary32: `c` and `g` exact, `t` and `C` rounded. -/
def tab32OK (K : Tab) (T O : List (BitVec 32)) : Bool :=
  rows32OK 0 (1 / 2 ^ 24) 401 K.T T && rows32OK (1 / 2 ^ 24) 0 8 K.O O

private theorem rows32OK_spec {e0 e1 : ℚ} : ∀ (n : ℕ) (T : List (BitVec 64)) (T' : List (BitVec 32)),
    rows32OK e0 e1 n T T' = true → ∀ m < n, chk32 (T.getD (2 * m) 0) (T'.getD (2 * m) 0) e0 = true ∧
      chk32 (T.getD (2 * m + 1) 0) (T'.getD (2 * m + 1) 0) e1 = true
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | n + 1, c :: t :: T, c' :: t' :: T', h, m, hm => by
    simp only [rows32OK, Bool.and_eq_true] at h
    cases m with
    | zero => exact h.1
    | succ m =>
      have := rows32OK_spec n T T' h.2 m (by omega)
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      exact this
  | _ + 1, [], _, h, _, _ => absurd h (by simp [rows32OK])
  | _ + 1, [_], _, h, _, _ => absurd h (by simp [rows32OK])
  | _ + 1, _ :: _ :: _, [], h, _, _ => absurd h (by simp [rows32OK])
  | _ + 1, _ :: _ :: _, [_], h, _, _ => absurd h (by simp [rows32OK])

private theorem chk32_spec {w : BitVec 64} {v : BitVec 32} {e : ℚ} (h0 : 0 ≤ e)
    (h : chk32 w v e = true) : F32.Fin32 (w32 v.toNat) ∧
      |F32.val (w32 v.toNat) - F64.val (f64w w.toNat)| ≤ e * |F64.val (f64w w.toNat)| := by
  unfold chk32 at h
  cases ep : ExecFloat.Binary.toRat? (f64w w.toNat) with
  | none => rw [ep] at h; simp at h
  | some p =>
    cases eq : ExecFloat.Binary.toRat? (w32 v.toNat) with
    | none => rw [ep, eq] at h; simp at h
    | some q =>
      rw [ep, eq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, v1⟩ := F64.of_decodes (w := w.toNat) (q := p) (by simp [F64.decodes, f64w, ← ep])
      obtain ⟨f2, v2⟩ := F32.of_decodes (w := v.toNat) (q := q) (by simp [F32.decodes, w32, ← eq])
      refine ⟨f2, ?_⟩
      show |F32.val (ExecFloat.Binary.ofNatBits v.toNat : Binary32) -
        F64.val (ExecFloat.Binary.ofNatBits w.toNat : Binary64)| ≤ _ *
          |F64.val (ExecFloat.Binary.ofNatBits w.toNat : Binary64)|
      rw [v1, v2]
      have e1 := (Rat.cast_nonneg (K := ℝ)).2 h0
      have a1 := mul_le_mul_of_nonneg_left (le_abs_self (p : ℝ)) e1
      have a2 := mul_le_mul_of_nonneg_left (neg_abs_le (p : ℝ)) e1
      have cst : ∀ {r s : ℚ}, r ≤ s → (r : ℝ) ≤ s := fun h => (Rat.cast_le (K := ℝ)).2 h
      rw [abs_le]
      constructor
      · rcases h.2 with h | h <;> have := cst h <;> push_cast at this <;>
          linarith only [this, a1, a2]
      · rcases h.1 with h | h <;> have := cst h <;> push_cast at this <;>
          linarith only [this, a1, a2]

/-- An entry of a binary32 table. -/
def at32 (T : List (BitVec 32)) (i : BitVec 32) (k : Nat) : Binary32 :=
  w32 (T.getD ((i <<< 1) ||| BitVec.ofNat 32 k).toNat 0).toNat

private theorem idx2 {i : BitVec 32} (hi : i.toNat < 2 ^ 9) : ∀ k < 2,
    ((i <<< 1) ||| BitVec.ofNat 32 k).toNat = 2 * i.toNat + k := fun k hk => by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), show i.toNat * 2 ^ 1 = 2 ^ 1 * i.toNat by ring,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- What the binary32 tables hold, against the binary64 ones. -/
structure Row32 (c t C g : Binary64) (c' t' C' g' : Binary32) : Prop where
  fc : F32.Fin32 c'
  ft : F32.Fin32 t'
  fC : F32.Fin32 C'
  fg : F32.Fin32 g'
  c : F32.val c' = F64.val c
  t : |F32.val t' - F64.val t| ≤ 1 / 2 ^ 24 * |F64.val t|
  C : |F32.val C' - F64.val C| ≤ 1 / 2 ^ 24 * |F64.val C|
  g : F32.val g' = F64.val g

theorem tab32_row {K : Tab} {T O : List (BitVec 32)} (h : tab32OK K T O = true) {i j : BitVec 32}
    (hi : i.toNat < 401) (hj : j.toNat < 8) :
    Row32 (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) (at32 T i 0) (at32 T i 1)
      (at32 O j 0) (at32 O j 1) := by
  simp only [tab32OK, Bool.and_eq_true] at h
  obtain ⟨c1, c2⟩ := rows32OK_spec _ _ _ h.1 _ hi
  obtain ⟨c3, c4⟩ := rows32OK_spec _ _ _ h.2 _ hj
  obtain ⟨f1, e1⟩ := chk32_spec le_rfl c1
  obtain ⟨f2, e2⟩ := chk32_spec (by norm_num) c2
  obtain ⟨f3, e3⟩ := chk32_spec (by norm_num) c3
  obtain ⟨f4, e4⟩ := chk32_spec le_rfl c4
  rw [Rat.cast_zero, zero_mul] at e1 e4
  push_cast at e2 e3
  unfold at2 at32
  rw [idx2 (i := i) (by omega) 0 (by norm_num), idx2 (i := i) (by omega) 1 (by norm_num),
    idx2 (i := j) (by omega) 0 (by norm_num), idx2 (i := j) (by omega) 1 (by norm_num), add_zero, add_zero]
  exact ⟨f1, f2, f3, f4, sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm e1 (abs_nonneg _))), e2, e3,
    sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm e4 (abs_nonneg _)))⟩

/-! ## The kernel -/

/-- `h`. -/
def quot32 (a b c : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (-c) b a / ExecFloat.Binary.fma c a b

/-- `v`. -/
def ker32 (k a b c t C g : Binary32) : Binary32 :=
  ExecFloat.Binary.fma g (ExecFloat.Binary.fma (quot32 a b c) k t) C

private theorem rn_err (z : ℝ) : |Model.roundAt F32.fmt z - z| ≤ 1 / 2 ^ 24 * |z| + 1 / 2 ^ 150 := by
  have := (Model.abs_roundAt_sub_le F32.fmt z).trans (F32.halfUlp_le z)
  rw [F32.u_eq, F32.η_eq] at this
  refine this.trans (le_of_eq ?_); norm_num

private theorem p127 {z : ℝ} (h : |z| ≤ 2 ^ 127) : |z| ≤ 2 ^ (127 : ℤ) := by
  rwa [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 from zpow_natCast _ _]

private theorem fma32 {a b c : Binary32} (ha : F32.Fin32 a) (hb : F32.Fin32 b) (hc : F32.Fin32 c)
    (h : |F32.val a * F32.val b + F32.val c| ≤ 2 ^ 127) :
    F32.Fin32 (ExecFloat.Binary.fma a b c) ∧ |F32.val (ExecFloat.Binary.fma a b c) -
      (F32.val a * F32.val b + F32.val c)| ≤
        1 / 2 ^ 24 * |F32.val a * F32.val b + F32.val c| + 1 / 2 ^ 150 := by
  have f := F32.fma_fin ha hb hc (p127 h)
  exact ⟨f, by rw [F32.fma_val f]; exact rn_err _⟩

/-- The quotient, on real numbers, for `a ≥ 2^-126`. -/
private theorem quot_real {a b c n d r H : ℝ} (ha : 1 / 2 ^ 126 ≤ a) (hab : a ≤ b) (hc0 : 0 ≤ c)
    (hH : H = (a - c * b) / (c * a + b)) (hH1 : |H| ≤ 0.0387)
    (hn : |n - (a - c * b)| ≤ 1 / 2 ^ 24 * |a - c * b| + 1 / 2 ^ 150)
    (hd : |d - (c * a + b)| ≤ 1 / 2 ^ 24 * |c * a + b| + 1 / 2 ^ 150)
    (hr : |r - n / d| ≤ 1 / 2 ^ 24 * |n / d| + 1 / 2 ^ 150) :
    0 < d ∧ |n / d| ≤ 1 ∧ |r - H| ≤ (5 * |H| + 2 * (a / b)) / 2 ^ 24 + 1 / 2 ^ 150 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hca := mul_nonneg hc0 ha0.le
  obtain ⟨D, hD⟩ : ∃ D, D = c * a + b := ⟨_, rfl⟩
  have hDb : b ≤ D := by linarith only [hD, hca]
  have hD0 : 0 < D := hb0.trans_le hDb
  have tn : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 24 * a := by
    have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24)
    exact le_trans (by norm_num) this
  rw [← hD] at hH hd
  rw [abs_of_pos hD0] at hd
  have hN : a - c * b = H * D := by rw [hH]; field_simp
  rw [hN, abs_mul, abs_of_pos hD0] at hn
  have hd1 : |d - D| ≤ 2 / 2 ^ 24 * D := by linarith only [hd, tn, hab, hDb]
  have hd2 : 0.999 * D ≤ d := by
    have : (2 : ℝ) / 2 ^ 24 * D ≤ 0.001 * D := mul_le_mul_of_nonneg_right (by norm_num) hD0.le
    linarith only [(abs_le.1 hd1).1, this]
  have hdp : 0 < d := by linarith only [hd2, hD0]
  have hQ : a ≤ a / b * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb0]; exact mul_le_mul_of_nonneg_left hDb ha0.le
  have hQ0 : 0 < a / b := div_pos ha0 hb0
  have hQ1 : a / b ≤ 1 := (div_le_one hb0).2 hab
  have hHn := abs_nonneg H
  have key : |n / d - H| ≤ (3.1 * |H| + 1.1 * (a / b)) / 2 ^ 24 := by
    have e : n / d - H = ((n - H * D) - H * (d - D)) / d := by field_simp; ring
    rw [e, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hd1 hHn
    have h2 := mul_le_mul_of_nonneg_left hd2
      (by positivity : 0 ≤ (3.1 * |H| + 1.1 * (a / b)) / 2 ^ 24)
    have h3 := mul_nonneg hHn hD0.le
    have h4 := mul_nonneg hQ0.le hD0.le
    linarith only [hn, h1, h2, h3, h4, tn, hQ]
  have c1 : (1 : ℝ) / 2 ^ 24 ≤ 0.0001 := by norm_num
  have hnd : |n / d| ≤ |H| + (3.1 * |H| + 1.1 * (a / b)) / 2 ^ 24 := by
    have := abs_sub_abs_le_abs_sub (n / d) H; linarith only [this, key]
  have hs : (3.1 * |H| + 1.1 * (a / b)) / 2 ^ 24 ≤ 0.001 := by
    have : (3.1 * |H| + 1.1 * (a / b)) * (1 / 2 ^ 24) ≤ 5 * 0.0001 :=
      mul_le_mul (by linarith only [hH1, hQ1]) c1 (by positivity) (by norm_num)
    linarith only [this]
  refine ⟨hdp, by linarith only [hnd, hs, hH1], ?_⟩
  have t := abs_sub_le r (n / d) H
  have h5 : 1 / 2 ^ 24 * |n / d| ≤ 1 / 2 ^ 24 * (1.001 * |H| + 0.001 * (a / b)) := by
    refine mul_le_mul_of_nonneg_left (hnd.trans ?_) (by positivity)
    have : (3.1 * |H| + 1.1 * (a / b)) * (1 / 2 ^ 24) ≤ (3.1 * |H| + 1.1 * (a / b)) * 0.0001 :=
      mul_le_mul_of_nonneg_left c1 (by positivity)
    linarith only [this, hHn, hQ0]
  linarith only [t, key, h5, hr, hHn, hQ0]

/-- `k·H` against `κ·arctan H`. -/
private theorem coef_real {κ k H : ℝ} (hκ : 0 ≤ κ) (hk : |k - κ * (1 - 1 / 6144)| ≤ κ / 2 ^ 20)
    (hH : |H| ≤ 0.0387) : |k * H - κ * arctan H| ≤ 3.6 / 10 ^ 4 * (κ * |H|) ∧
      (|H| ≤ 1 / 32 → |k * H - κ * arctan H| ≤ 1.67 / 10 ^ 4 * (κ * |H|)) := by
  have hs := Mathri.Real.atan_series_err (h := H) (lt_of_le_of_lt hH (by norm_num)) 2
  have e2 : ∑ i ∈ Finset.range 2, (-1 : ℝ) ^ i * H ^ (2 * i + 1) / (2 * i + 1) = H * (1 - H ^ 2 / 3) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  rw [e2] at hs
  have key : ∀ S E : ℝ, H ^ 2 ≤ S → S ≤ 0.0015 → 1 / 6144 + 0.0000033 ≤ E → S / 3 - 1 / 6144 + 0.0000033 ≤ E →
      |k * H - κ * arctan H| ≤ E * (κ * |H|) := by
    intro S E h1 h2 h3 h4
    have s0 := sq_nonneg H
    have r1 : |H| * (H ^ 2) ^ 2 / (1 - H ^ 2) ≤ 0.0000023 * |H| := by
      rw [div_le_iff₀ (by linarith only [h1, h2])]
      have : (H ^ 2) ^ 2 ≤ 0.0015 ^ 2 := pow_le_pow_left₀ s0 (h1.trans h2) 2
      have h5 : (H ^ 2) ^ 2 ≤ 0.0000023 * (1 - H ^ 2) := this.trans (by linarith only [h1, h2])
      have := mul_le_mul_of_nonneg_left h5 (abs_nonneg H)
      linarith only [this]
    have e : k * H - κ * arctan H = H * ((k - κ * (1 - 1 / 6144)) + κ * (H ^ 2 / 3 - 1 / 6144)) -
        κ * (arctan H - H * (1 - H ^ 2 / 3)) := by ring
    have b1 : |κ * (H ^ 2 / 3 - 1 / 6144)| ≤ κ * (E - 0.0000033) := by
      rw [abs_mul, abs_of_nonneg hκ]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      rw [abs_le]; constructor <;> linarith only [s0, h1, h3, h4]
    have b2 : |H * ((k - κ * (1 - 1 / 6144)) + κ * (H ^ 2 / 3 - 1 / 6144))| ≤
        |H| * (κ / 2 ^ 20 + κ * (E - 0.0000033)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hk b1)) (abs_nonneg _)
    have b3 : |κ * (arctan H - H * (1 - H ^ 2 / 3))| ≤ κ * (0.0000023 * |H|) := by
      rw [abs_mul, abs_of_nonneg hκ]
      exact mul_le_mul_of_nonneg_left (hs.trans r1) hκ
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h6 : κ * |H| / 2 ^ 20 ≤ κ * |H| * 0.000001 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg hκ (abs_nonneg _))
    linarith only [b2, b3, h6]
  have sq : ∀ x : ℝ, |H| ≤ x → H ^ 2 ≤ x * x := fun x hx => by
    rw [← sq_abs, _root_.sq]; exact mul_le_mul hx hx (abs_nonneg _) ((abs_nonneg _).trans hx)
  exact ⟨key _ _ ((sq _ hH).trans (by norm_num : _ ≤ (0.001498 : ℝ))) (by norm_num) (by norm_num) (by norm_num),
    fun h => key _ _ (sq _ h) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **The kernel** is within `2^-12` of `F`, relatively. -/
theorem ker32_close {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g)
    (hF0 : 1 / 2 ^ 40 ≤ |F|) {a' b' c' t' C' g' k : Binary32} (R : Row32 c t C g c' t' C' g') (fa : F32.Fin32 a')
    (fb : F32.Fin32 b') (va : F32.val a' = F64.val a) (vb : F32.val b' = F64.val b)
    (ha : 1 / 2 ^ 126 ≤ F64.val a) (hb : F64.val b ≤ 2 ^ 126) (fk : F32.Fin32 k)
    (hk : |F32.val k - κ * (1 - 1 / 6144)| ≤ κ / 2 ^ 20) :
    F32.Fin32 (ker32 k a' b' c' t' C' g') ∧
      |F32.val (ker32 k a' b' c' t' C' g') - F| ≤ 1 / 2 ^ 12 * |F| := by
  have ha0 : 0 < F64.val a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < F64.val b := ha0.trans_le A.ab
  have hκ : 0 ≤ κ := by linarith only [A.κ0]
  have hcb0 := mul_nonneg A.c0 hb0.le
  have hcb1 := mul_le_of_le_one_left hb0.le A.c1
  have hca0 := mul_nonneg A.c0 ha0.le
  have hca1 := mul_le_of_le_one_left ha0.le A.c1
  have hab := A.ab
  have p2 : (2 : ℝ) ^ 127 = 2 * 2 ^ 126 := by norm_num
  have e1 : F32.val (-c') * F32.val b' + F32.val a' = F64.val a - F64.val c * F64.val b := by
    rw [F32.val_neg R.fc, R.c, va, vb]; ring
  have e2 : F32.val c' * F32.val a' + F32.val b' = F64.val c * F64.val a + F64.val b := by
    rw [R.c, va, vb]
  obtain ⟨f1, r1⟩ := fma32 (F32.neg_fin R.fc) fb fa (by
    rw [e1, abs_le]; constructor <;> linarith only [hcb0, hcb1, ha0, hab, hb, p2, hb0])
  obtain ⟨f2, r2⟩ := fma32 R.fc fa fb (by
    rw [e2, abs_le]; constructor <;> linarith only [hca0, hca1, hab, hb, p2, hb0])
  rw [e1] at r1
  rw [e2] at r2
  unfold ker32 quot32
  generalize ExecFloat.Binary.fma (-c') b' a' = n at *
  generalize ExecFloat.Binary.fma c' a' b' = d at *
  -- the quotient
  have q0 : 0 < F32.val d ∧ |F32.val n / F32.val d| ≤ 1 ∧
      ∀ r : ℝ, |r - F32.val n / F32.val d| ≤ 1 / 2 ^ 24 * |F32.val n / F32.val d| + 1 / 2 ^ 150 →
        |r - H| ≤ (5 * |H| + 2 * (F64.val a / F64.val b)) / 2 ^ 24 + 1 / 2 ^ 150 := by
    have h0 := quot_real ha hab A.c0 A.eH A.H0 r1 r2 (r := F32.val n / F32.val d) (by
      rw [sub_self, abs_zero]; positivity)
    exact ⟨h0.1, h0.2.1, fun r hr => (quot_real ha hab A.c0 A.eH A.H0 r1 r2 hr).2.2⟩
  obtain ⟨hd, hq1, hq⟩ := q0
  have f3 := Pn.div_fin32 f1 f2 hd.ne' (p127 (hq1.trans (by norm_num)))
  have r3 : |F32.val (n / d) - H| ≤
      (5 * |H| + 2 * (F64.val a / F64.val b)) / 2 ^ 24 + 1 / 2 ^ 150 :=
    hq (F32.val (n / d)) (by rw [Pn.div_val32 f2 f3]; exact rn_err _)
  generalize n / d = h at *
  clear r1 r2 f1 f2 hq hq1 hd
  -- sizes
  have hF := abs_nonneg F
  have hHn := abs_nonneg H
  have hκH := mul_nonneg hκ hHn
  have hH0 := A.H0
  have hQ : F64.val a / F64.val b ≤ F64.val c + 2 * |H| := by
    rw [div_le_iff₀ hb0]
    have hD : 0 < F64.val c * F64.val a + F64.val b := by linarith only [hca0, hb0]
    have e : F64.val a = F64.val c * F64.val b + H * (F64.val c * F64.val a + F64.val b) := by
      rw [A.eH, div_mul_cancel₀ _ hD.ne']; ring
    have h1 : H * (F64.val c * F64.val a + F64.val b) ≤ |H| * (2 * F64.val b) :=
      (mul_le_mul_of_nonneg_right (le_abs_self H) hD.le).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hca1, hab]) hHn)
    linarith only [e, h1]
  have hA0 : F64.val c ≤ 2 * A₀ := by
    have h1 := Mathri.Real.div_one_add_sq_le_arctan A.c0
    have h2 : F64.val c / 2 ≤ F64.val c / (1 + F64.val c ^ 2) :=
      div_le_div_of_nonneg_left A.c0 (by positivity) (by
        have := mul_le_mul A.c1 A.c1 A.c0 (by norm_num); rw [_root_.sq]; linarith only [this])
    rw [A.eA]; linarith only [h1, h2]
  have ht0 := A.t0
  have ht1 := A.t1
  have hκA : κ * A₀ ≤ 1.0001 * F64.val t := by
    have := (abs_le.1 A.et).1
    have h2 : F64.val t / 2 ^ 52 ≤ 0.0001 * F64.val t := by
      rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) ht0
    linarith only [this, h2]
  obtain ⟨tF, CF⟩ : F64.val t ≤ 2.01 * |F| ∧ |C₀| ≤ 4.02 * |F| := by
    rcases A.cases with ⟨-, h2, h3, -, -⟩ | ⟨-, h2⟩
    · rw [h2, h3, abs_zero]; constructor <;> linarith only [hF]
    · constructor <;> linarith only [h2, abs_nonneg C₀, ht0]
  have hκF : κ * |H| ≤ 1.001 * |F| := by
    rcases A.cases with ⟨-, -, -, -, h⟩ | ⟨h, -⟩ <;> linarith only [h, hF]
  have hκQ : κ * (F64.val a / F64.val b) ≤ 7 * |F| := by
    have h1 := mul_le_mul_of_nonneg_left hQ hκ
    have h2 := mul_le_mul_of_nonneg_left hA0 hκ
    linarith only [h1, h2, hκA, tF, hκF, hF]
  -- `h·k`
  have hk1 : |F32.val k| ≤ 1.001 * κ := by
    have h1 := abs_sub_abs_le_abs_sub (F32.val k) (κ * (1 - 1 / 6144))
    rw [abs_of_nonneg (mul_nonneg hκ (by norm_num) : 0 ≤ κ * (1 - 1 / 6144))] at h1
    have h2 : κ / 2 ^ 20 ≤ κ * 0.0001 := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by norm_num) hκ
    linarith only [h1, h2, hk, hκ]
  have tiny : (1 : ℝ) / 2 ^ 150 ≤ 0.001 / 2 ^ 24 * (1 / 2 ^ 40) := by norm_num
  have hhk : |(F32.val h - H) * F32.val k| ≤ 20 / 2 ^ 24 * |F| := by
    rw [abs_mul]
    refine (mul_le_mul r3 hk1 (abs_nonneg _) (by positivity)).trans ?_
    have h1 : 1 / 2 ^ 150 * (1.001 * κ) ≤ 1 / 2 ^ 150 * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [A.κ1]) (by positivity)
    linarith only [h1, hκF, hκQ, tiny, hF0, hF]
  have hcoef : |F32.val k * H - κ * arctan H| ≤ 1.68 / 10 ^ 4 * |F| := by
    obtain ⟨c1, c2⟩ := coef_real hκ hk hH0
    rcases A.cases with ⟨-, -, -, h1, h2⟩ | ⟨h2, -⟩
    · linarith only [c2 h1, h2, hF]
    · linarith only [c1, h2, hF]
  -- `w = fma(h, k, t)`
  have tt := R.t
  rw [abs_of_nonneg ht0] at tt
  have c24 : (1 : ℝ) / 2 ^ 24 ≤ 0.0000001 := by norm_num
  have g24 : ∀ {x : ℝ}, 0 ≤ x → 1 / 2 ^ 24 * x ≤ 0.0000001 * x := fun h =>
    mul_le_mul_of_nonneg_right c24 h
  have hat : |arctan H| ≤ |H| := Mathri.Real.abs_arctan_le H
  have hκat : |κ * arctan H| ≤ κ * |H| := by
    rw [abs_mul, abs_of_nonneg hκ]; exact mul_le_mul_of_nonneg_left hat hκ
  have ew : F32.val h * F32.val k + F32.val t' - κ * (A₀ + arctan H) =
      ((F32.val h - H) * F32.val k + (F32.val k * H - κ * arctan H)) +
        ((F32.val t' - F64.val t) + (F64.val t - κ * A₀)) := by ring
  have et2 : F64.val t / 2 ^ 52 ≤ 0.001 / 2 ^ 24 * F64.val t := by
    rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) ht0
  have hw0 : |F32.val h * F32.val k + F32.val t' - κ * (A₀ + arctan H)| ≤
      (1.68 / 10 ^ 4 + 22.1 / 2 ^ 24) * |F| := by
    rw [ew]
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_add_le ((F32.val h - H) * F32.val k) (F32.val k * H - κ * arctan H)
    have h2 := abs_add_le (F32.val t' - F64.val t) (F64.val t - κ * A₀)
    linarith only [h1, h2, hhk, hcoef, tt, A.et, et2, tF, hF]
  have hκA0 : 0 ≤ κ * A₀ := mul_nonneg hκ (by rw [A.eA]; exact arctan_nonneg.2 A.c0)
  have hW : |κ * (A₀ + arctan H)| ≤ 3.1 * |F| := by
    rw [mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hκA0]
    linarith only [hκat, hκF, hκA, tF, hF]
  have hw1 : |F32.val h * F32.val k + F32.val t'| ≤ 3.2 * |F| := by
    have h1 := abs_sub_abs_le_abs_sub (F32.val h * F32.val k + F32.val t') (κ * (A₀ + arctan H))
    have h2 := g24 hF
    linarith only [h1, h2, hw0, hW, hF]
  have hF7 := A.F4
  have big : (100 : ℝ) ≤ 2 ^ 127 := by norm_num
  obtain ⟨fw, rw'⟩ := fma32 f3 fk R.ft (by linarith only [hw1, hF7, big])
  generalize ExecFloat.Binary.fma h k t' = w at *
  -- `v`
  have hC := R.C
  have hC0 := A.eC
  have c53 : (1 : ℝ) / 2 ^ 53 * |C₀| ≤ 0.001 / 2 ^ 24 * |C₀| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have hCa : |F64.val C| ≤ 1.001 * |C₀| := by
    have h1 := abs_sub_abs_le_abs_sub (F64.val C) C₀
    have h2 := g24 (abs_nonneg C₀)
    linarith only [h1, h2, c53, hC0, abs_nonneg C₀]
  have hw2 : |F32.val w - κ * (A₀ + arctan H)| ≤ (1.68 / 10 ^ 4 + 25.4 / 2 ^ 24) * |F| := by
    have h1 := abs_sub_le (F32.val w) (F32.val h * F32.val k + F32.val t') (κ * (A₀ + arctan H))
    linarith only [h1, rw', hw0, hw1, tiny, hF0, hF]
  have ev : F32.val g' * F32.val w + F32.val C' - F =
      F64.val g * (F32.val w - κ * (A₀ + arctan H)) + ((F32.val C' - F64.val C) + (F64.val C - C₀)) := by
    rw [R.g, A.eF]; ring
  have hv0 : |F32.val g' * F32.val w + F32.val C' - F| ≤ (1.68 / 10 ^ 4 + 29.6 / 2 ^ 24) * |F| := by
    rw [ev]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, A.g1, one_mul]
    have h1 := abs_add_le (F32.val C' - F64.val C) (F64.val C - C₀)
    linarith only [h1, hw2, hC, hC0, c53, hCa, CF, hF, abs_nonneg C₀]
  have hv1 : |F32.val g' * F32.val w + F32.val C'| ≤ 1.1 * |F| := by
    have h1 := abs_sub_abs_le_abs_sub (F32.val g' * F32.val w + F32.val C') F
    have h2 := g24 hF
    linarith only [h1, h2, hv0, hF]
  obtain ⟨fv, rv⟩ := fma32 R.fg fw R.fC (by linarith only [hv1, hF7, big])
  refine ⟨fv, ?_⟩
  have h1 := abs_sub_le (F32.val (ExecFloat.Binary.fma g' w C')) (F32.val g' * F32.val w + F32.val C') F
  have h2 := mul_le_mul_of_nonneg_right
    (by norm_num : (1.68 : ℝ) / 10 ^ 4 + 30.8 / 2 ^ 24 ≤ 1 / 2 ^ 12) hF
  linarith only [h1, rv, hv0, hv1, tiny, hF0, hF, h2]

end Mathri.Atan2.Row
