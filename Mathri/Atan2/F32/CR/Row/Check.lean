/-
The checks of the tables of `Mathri.Atan2.Row`, and what they prove: a row `c, t` serves every
quotient between the ends that its number gives (`rowsOK_spec`), and the coefficients of `p` are
those of `κ·arctan h/h` (`polyOK_spec`). `κ` is `1` or `1/π`, between two rationals `kl` and `kh`.
-/
module

public import Mathri.Atan2.F32.CR.Row.Ker
public import Mathri.Real.PolyBound
public import Mathri.Atan2.Grid24
public import FloatLib.Numerics.Enclosure.Trigonometric.AtanProof
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats FloatLib.Numerics _root_.Real

/-! ## The rows -/

/-- The ends of `a/b` for the row `i`: with `i = 16·(25 - n) + k`, `2/(2 - k/16)/2^n` and
`(1 + (k + 1)/16)/2^n`. -/
def qlo (i : ℕ) : ℚ := 32 / (32 - (i % 16 : ℕ)) / 2 ^ (25 - i / 16)
def qhi (i : ℕ) : ℚ := (17 + (i % 16 : ℕ)) / 16 / 2 ^ (25 - i / 16)

/-- The check of a row, on the values. -/
def rowQ (kl kh : ℚ) (d i : ℕ) (c t : ℚ) : Bool :=
  if c = 0 then decide (t = 0) && decide (qhi i ≤ 1 / 32)
  else
    let U := Enclosure.atan c d
    let L := qlo i
    let H := qhi i
    decide (0 ≤ c) && decide (c ≤ 1) && decide (0 ≤ t) && decide (t ≤ 1) &&
    decide (H - c ≤ 12 / 100 * L) && decide (c - L ≤ 12 / 100 * L) &&
    decide (H - c ≤ 387 / 10000 * (1 + c * H)) && decide (c - L ≤ 387 / 10000 * (1 + c * L)) &&
    decide (0 ≤ U.lo) && decide (t - t / 2 ^ 60 ≤ kl * U.lo) && decide (kh * U.hi ≤ t + t / 2 ^ 60) && grid24 c

/-- The check of the first `n` rows of `T`, the first of them the row `i`. -/
def rowsOK (kl kh : ℚ) (d : ℕ) : ℕ → ℕ → List (BitVec 64) → Bool
  | 0, _, _ => true
  | n + 1, i, c :: t :: T =>
    (match ExecFloat.Binary.toRat? (f64w c.toNat), ExecFloat.Binary.toRat? (f64w t.toNat) with
      | some c, some t => rowQ kl kh d i c t
      | _, _ => false) && rowsOK kl kh d n (i + 1) T
  | _ + 1, _, _ => false

/-- What a row is good for. -/
structure RowOK (κ : ℝ) (i : ℕ) (c t : Binary64) : Prop where
  fc : Fin64 c
  ft : Fin64 t
  c0 : 0 ≤ val c
  c1 : val c ≤ 1
  t0 : 0 ≤ val t
  t1 : val t ≤ 1
  close : |val t - κ * arctan (val c)| ≤ val t / 2 ^ 52
  close60 : |val t - κ * arctan (val c)| ≤ val t / 2 ^ 60
  gc : Mathri.NoFma.IsMul (-24) (val c)
  near : ∀ q : ℝ, (qlo i : ℝ) ≤ q → q ≤ (qhi i : ℝ) → q ≤ 1 →
    |(q - val c) / (1 + val c * q)| ≤ 0.0387 ∧
      |(q - val c) / (1 + val c * q)| ≤ 1.001 * arctan q ∧ arctan (val c) ≤ 9 / 4 * arctan q
  split : (val c = 0 ∧ val t = 0 ∧ (qhi i : ℝ) ≤ 1 / 32) ∨ ∀ q : ℝ, (qlo i : ℝ) ≤ q → q ≤ (qhi i : ℝ) →
    q ≤ 1 → |(q - val c) / (1 + val c * q)| ≤ 0.135 * arctan q

theorem qlo_pos (i : ℕ) : 0 < qlo i := by
  unfold qlo
  have : ((i % 16 : ℕ) : ℚ) ≤ 15 := by exact_mod_cast (by omega : i % 16 ≤ 15)
  have h : 0 < 32 - ((i % 16 : ℕ) : ℚ) := by linarith only [this]
  positivity

private theorem arctan_le {c : ℝ} (h : 0 ≤ c) : arctan c ≤ c := by
  have := Mathri.Real.abs_arctan_sub_le (a := c) (b := 0) (by simp)
  simp only [arctan_zero, sub_zero, mul_zero, add_zero, div_one] at this
  rwa [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)] at this

private theorem row_near {c L H q : ℝ} (hc0 : 0 ≤ c) (hL : 0 < L)
    (h1 : H - c ≤ 12 / 100 * L) (h2 : c - L ≤ 12 / 100 * L)
    (h3 : H - c ≤ 387 / 10000 * (1 + c * H)) (h4 : c - L ≤ 387 / 10000 * (1 + c * L)) (hc1 : c ≤ 1)
    (q0 : L ≤ q) (q1 : q ≤ H) (q2 : q ≤ 1) :
    |(q - c) / (1 + c * q)| ≤ 0.0387 ∧ |(q - c) / (1 + c * q)| ≤ 1.001 * arctan q ∧
      arctan c ≤ 9 / 4 * arctan q ∧ |(q - c) / (1 + c * q)| ≤ 0.135 * arctan q := by
  have hq : 0 < q := lt_of_lt_of_le hL q0
  have hcq := mul_nonneg hc0 hq.le
  have hD : 0 < 1 + c * q := by linarith only [hcq]
  have hA := Mathri.Real.div_one_add_sq_le_arctan hq.le
  have hA2 : q ≤ 2 * arctan q := by
    have : q / 2 ≤ q / (1 + q ^ 2) :=
      div_le_div_of_nonneg_left hq.le (by positivity) (by nlinarith only [hq, q2])
    linarith only [this, hA]
  have a1 : |q - c| ≤ 12 / 100 * q := by rw [abs_le]; constructor <;> linarith only [h1, h2, q0, q1]
  have a2 : |(q - c) / (1 + c * q)| ≤ 12 / 100 * q := by
    rw [abs_div, abs_of_pos hD]
    exact (div_le_self (abs_nonneg _) (by linarith only [hcq])).trans a1
  refine ⟨?_, by linarith only [a2, hA2, hq], ?_, ?_⟩
  · rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
    have e1 : 0 ≤ (H - q) * (1 - 387 / 10000 * c) :=
      mul_nonneg (by linarith only [q1]) (by linarith only [hc1])
    have e2 : 0 ≤ (q - L) * (1 + 387 / 10000 * c) :=
      mul_nonneg (by linarith only [q0]) (by linarith only [hc0])
    constructor
    · linarith only [e2, h4]
    · linarith only [e1, h3]
  · have := arctan_le hc0
    linarith only [this, h2, q0, hA2, hq]
  · have h5 : 88 / 100 * q ≤ c := by linarith only [h1, q0, q1]
    have h6 := mul_le_mul_of_nonneg_right h5 hq.le
    have h7 : q * q ≤ 1 := (mul_le_mul q2 q2 hq.le (by norm_num)).trans (by norm_num)
    have h8 : 12 / 100 * q / (1 + c * q) ≤ 0.135 * (q / (1 + q ^ 2)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hD (by positivity)]
      have := mul_le_mul_of_nonneg_left
        (by linarith only [h6, h7] : 12 / 100 * (1 + q ^ 2) ≤ 0.135 * (1 + c * q)) hq.le
      linarith only [this]
    rw [abs_div, abs_of_pos hD]
    refine (div_le_div_of_nonneg_right a1 hD.le).trans (h8.trans ?_)
    linarith only [hA]

private theorem row_zero {i : ℕ} (h : qhi i ≤ 1 / 32) {q : ℝ} (q0 : (qlo i : ℝ) ≤ q)
    (q1 : q ≤ (qhi i : ℝ)) :
    |(q - 0) / (1 + 0 * q)| ≤ 0.0387 ∧ |(q - 0) / (1 + 0 * q)| ≤ 1.001 * arctan q ∧
      arctan 0 ≤ 9 / 4 * arctan q := by
  have hq : 0 < q := lt_of_lt_of_le (by exact_mod_cast qlo_pos i) q0
  have hq1 : q ≤ 1 / 32 := q1.trans (by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this)
  have hA := Mathri.Real.div_one_add_sq_le_arctan hq.le
  have hA2 : q ≤ 1.001 * arctan q := by
    have : q / 1.001 ≤ q / (1 + q ^ 2) := div_le_div_of_nonneg_left hq.le (by positivity) (by
      have := mul_le_mul hq1 hq1 hq.le (by norm_num); rw [sq]; linarith only [this])
    have h2 : q = 1.001 * (q / 1.001) := by field_simp
    linarith only [this, hA, h2]
  rw [sub_zero, zero_mul, add_zero, div_one, abs_of_pos hq, arctan_zero]
  exact ⟨hq1.trans (by norm_num), hA2, by
    have := arctan_pos.2 hq; linarith only [this]⟩

private theorem rowQ_spec {κ : ℝ} {kl kh : ℚ} (h0 : 0 ≤ kl) (h1 : (kl : ℝ) ≤ κ) (h2 : κ ≤ kh) {d i : ℕ}
    {c t : Binary64} (fc : Fin64 c) (ft : Fin64 t) {cq tq : ℚ} (vc : val c = cq) (vt : val t = tq)
    (h : rowQ kl kh d i cq tq = true) : RowOK κ i c t := by
  unfold rowQ at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht, hh⟩ := h
    rw [hc, Rat.cast_zero] at vc
    rw [ht, Rat.cast_zero] at vt
    refine ⟨fc, ft, vc.ge, by rw [vc]; norm_num, vt.ge, by rw [vt]; norm_num, ?_, ?_, ⟨0, by rw [vc]; simp⟩, ?_, .inl ⟨vc, vt, ?_⟩⟩
    · rw [vc, vt]; simp
    · rw [vc, vt]; simp
    · intro q q0 q1 _; rw [vc]; exact row_zero hh q0 q1
    · have := (Rat.cast_le (K := ℝ)).2 hh; push_cast at this; exact this
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩ := h
    obtain ⟨u1, u2⟩ := Enclosure.contains_atan cq d
    have b1 := (Rat.cast_le (K := ℝ)).2 a1
    have b2 := (Rat.cast_le (K := ℝ)).2 a2
    have b3 := (Rat.cast_le (K := ℝ)).2 a3
    have b4 := (Rat.cast_le (K := ℝ)).2 a4
    have b5 := (Rat.cast_le (K := ℝ)).2 a5
    have b6 := (Rat.cast_le (K := ℝ)).2 a6
    have b7 := (Rat.cast_le (K := ℝ)).2 a7
    have b8 := (Rat.cast_le (K := ℝ)).2 a8
    have b9 := (Rat.cast_le (K := ℝ)).2 a9
    have b10 := (Rat.cast_le (K := ℝ)).2 a10
    have b11 := (Rat.cast_le (K := ℝ)).2 a11
    have b0 := (Rat.cast_le (K := ℝ)).2 h0
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h0
    push_cast at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    have hA : 0 ≤ arctan (cq : ℝ) := arctan_nonneg.2 b1
    have h60 : |val t - κ * arctan (val c)| ≤ val t / 2 ^ 60 := by
      rw [vc, vt, abs_le]
      have e1 := mul_le_mul h1 u1 b9 (b0.trans h1)
      have e2 := mul_le_mul h2 u2 hA ((b0.trans h1).trans h2)
      constructor
      · linarith only [e2, b11]
      · linarith only [e1, b10]
    refine ⟨fc, ft, by rw [vc]; exact b1, by rw [vc]; exact b2, by rw [vt]; exact b3,
      by rw [vt]; exact b4, h60.trans (by rw [vt]; linarith only [b3]), h60,
      by rw [vc]; exact grid24_spec a12, ?_, .inr ?_⟩
    · intro q q0 q1 q2
      rw [vc]
      obtain ⟨n1, n2, n3, -⟩ := row_near b1 (by exact_mod_cast qlo_pos i) b5 b6 b7 b8 b2 q0 q1 q2
      exact ⟨n1, n2, n3⟩
    · intro q q0 q1 q2
      rw [vc]
      exact (row_near b1 (by exact_mod_cast qlo_pos i) b5 b6 b7 b8 b2 q0 q1 q2).2.2.2

theorem rowsOK_spec {κ : ℝ} {kl kh : ℚ} (h0 : 0 ≤ kl) (h1 : (kl : ℝ) ≤ κ) (h2 : κ ≤ kh) {d : ℕ} :
    ∀ (n i : ℕ) (T : List (BitVec 64)), rowsOK kl kh d n i T = true → ∀ m < n,
      RowOK κ (i + m) (f64w (T.getD (2 * m) 0).toNat) (f64w (T.getD (2 * m + 1) 0).toNat)
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | n + 1, i, c :: t :: T, h, m, hm => by
    simp only [rowsOK, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    cases m with
    | zero =>
      revert ha
      cases ec : ExecFloat.Binary.toRat? (f64w c.toNat) with
      | none => intro ha; exact absurd ha (by simp)
      | some cq =>
        cases et : ExecFloat.Binary.toRat? (f64w t.toNat) with
        | none => intro ha; exact absurd ha (by simp)
        | some tq =>
          intro ha
          obtain ⟨fc, vc⟩ := of_decodes (w := c.toNat) (q := cq) (by simp [decodes, ec])
          obtain ⟨ft, vt⟩ := of_decodes (w := t.toNat) (q := tq) (by simp [decodes, et])
          exact rowQ_spec h0 h1 h2 fc ft vc vt ha
    | succ m =>
      have := rowsOK_spec h0 h1 h2 n (i + 1) T hb m (by omega)
      rw [show i + (m + 1) = i + 1 + m by ring, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      exact this
  | _ + 1, _, [], h, _, _ => absurd h (by simp [rowsOK])
  | _ + 1, _, [_], h, _, _ => absurd h (by simp [rowsOK])

/-! ## The polynomial -/

open Mathri.Poly in
/-- `2^(21·(n - 1))·Σ a_k·s^k` for `s = 1571/2^21·(1 + x)`, `n` coefficients. -/
def comp : List ℤ → List ℤ
  | [] => []
  | a :: l => force (comp l) fun r => add [a * 2 ^ (21 * l.length)] (mulLin 1571 1571 r)

/-- `Σ a_k·s^k`. -/
noncomputable def evS : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, s => a + s * evS l s

open Mathri.Poly in
private theorem comp_spec (x : ℝ) : ∀ l : List ℤ,
    ev (comp l) x * 2 ^ 21 = 2 ^ (21 * l.length) * evS l (1571 / 2 ^ 21 * (1 + x))
  | [] => by simp [comp, ev, evS]
  | a :: l => by
    have h := comp_spec x l
    simp only [comp, force_eq, ev_add, ev_mulLin, ev, evS, List.length_cons, mul_add, mul_one, pow_add]
    push_cast
    have e : (1571 + 1571 * x) * ev (comp l) x * 2 ^ 21 =
        (1571 + 1571 * x) * (2 ^ (21 * l.length) * evS l (1571 / 2 ^ 21 * (1 + x))) := by rw [← h]; ring
    rw [show 1571 / 2 ^ 21 * (1 + x) = 1571 / 2 ^ 21 + 1571 / 2 ^ 21 * x by ring] at e
    rw [mul_zero, add_zero]
    linear_combination e

/-- `45045·2^K·(p(s) - κ₀·Σ (-s)^k/(2·k + 1))`, for `p_k = a_k/2^K` and `κ₀ = k/2^K`. -/
def diffL (k a0 a1 a2 a3 : ℤ) : List ℤ :=
  [45045 * a0 - 45045 * k, 45045 * a1 + 15015 * k, 45045 * a2 - 9009 * k, 45045 * a3 + 6435 * k,
    -5005 * k, 4095 * k, -3465 * k, 3003 * k]

/-- The check of the coefficients: in units of `2^-K` they are the integers `a_k`, and the sum of
the magnitudes of the coefficients of the difference in the Chebyshev basis is small enough. -/
def polyChk (K : Tab) (P E : ℕ) (kl kh : ℚ) (k a0 a1 a2 a3 : ℤ) : Bool :=
  decodes K.k0 (a0 / 2 ^ P) && decodes K.k1 (a1 / 2 ^ P) && decodes K.k2 (a2 / 2 ^ P) &&
  decodes K.k3 (a3 / 2 ^ P) && decide (1 / 4 ≤ kl) && decide (kh ≤ 1) && decide ((E : ℚ) ≤ 49 * kl) &&
  decide ((a0 / 2 ^ P : ℚ) ≤ 1001 / 1000 * kl) && decide (-(1001 / 1000 * kl) ≤ (a0 / 2 ^ P : ℚ)) &&
  decide ((a1 / 2 ^ P : ℚ) ≤ 34 / 100 * kl) && decide (-(34 / 100 * kl) ≤ (a1 / 2 ^ P : ℚ)) &&
  decide ((a2 / 2 ^ P : ℚ) ≤ 21 / 100 * kl) && decide (-(21 / 100 * kl) ≤ (a2 / 2 ^ P : ℚ)) &&
  decide ((a3 / 2 ^ P : ℚ) ≤ 15 / 100 * kl) && decide (-(15 / 100 * kl) ≤ (a3 / 2 ^ P : ℚ)) &&
  decide (k / 2 ^ P - kl ≤ 1 / 2 ^ 60) && decide (kh - k / 2 ^ P ≤ 1 / 2 ^ 60) &&
  Mathri.Poly.supLe (comp (diffL k a0 a1 a2 a3)) (45045 * E * 2 ^ P * 2 ^ (21 * 7) / 2 ^ 53)

private theorem diff_le {P E : ℕ} {k a0 a1 a2 a3 : ℤ}
    (hs : Mathri.Poly.supLe (comp (diffL k a0 a1 a2 a3))
      (45045 * E * 2 ^ P * 2 ^ (21 * 7) / 2 ^ 53) = true) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 3142 / 2 ^ 21) :
    |evS (diffL k a0 a1 a2 a3) s| ≤ 45045 * E * 2 ^ P / 2 ^ 53 := by
  set x : ℝ := s * 2 ^ 21 / 1571 - 1 with hx
  have ex : 1571 / 2 ^ 21 * (1 + x) = s := by rw [hx]; field_simp; ring
  have hx1 : |x| ≤ 1 := by
    rw [hx, abs_le]
    constructor
    · have : 0 ≤ s * 2 ^ 21 / 1571 := by positivity
      linarith only [this]
    · have : s * 2 ^ 21 / 1571 ≤ 2 := by
        rw [div_le_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_right s1 (by positivity : (0 : ℝ) ≤ 2 ^ 21)
        linarith only [this]
      linarith only [this]
  have h1 := Mathri.Poly.supLe_spec hs hx1
  have h2 := comp_spec x (diffL k a0 a1 a2 a3)
  rw [ex, show (diffL k a0 a1 a2 a3).length = 8 from rfl] at h2
  have h3 : ((45045 * E * 2 ^ P * 2 ^ (21 * 7) / 2 ^ 53 : ℕ) : ℝ) ≤ 45045 * E * 2 ^ P * 2 ^ (21 * 7) / 2 ^ 53 := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have e : evS (diffL k a0 a1 a2 a3) s = Mathri.Poly.ev (comp (diffL k a0 a1 a2 a3)) x / 2 ^ (21 * 7) := by
    rw [eq_div_iff (by positivity)]
    have : (2 : ℝ) ^ (21 * 8) = 2 ^ (21 * 7) * 2 ^ 21 := by rw [← pow_add]
    rw [this] at h2
    exact mul_right_cancel₀ (by positivity : (2 : ℝ) ^ 21 ≠ 0) (by linarith only [h2])
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (21 * 7)), div_le_iff₀ (by positivity)]
  refine (h1.trans h3).trans (le_of_eq ?_); ring

private theorem close_real {κ kl kh s E q : ℝ} {k a0 a1 a2 a3 : ℤ} (hq : 0 < q) (h1 : kl ≤ κ)
    (h2 : κ ≤ kh) (e1 : k / q - kl ≤ 1 / 2 ^ 60) (e2 : kh - k / q ≤ 1 / 2 ^ 60)
    (hE : E ≤ 49 * kl) (s0 : 0 ≤ s) (s1 : s ≤ 3142 / 2 ^ 21)
    (h : |evS (diffL k a0 a1 a2 a3) s| ≤ 45045 * E * q / 2 ^ 53) (hκ : 1 / 4 ≤ kl) :
    |a0 / q + s * (a1 / q + s * (a2 / q + s * (a3 / q))) -
      κ * (1 - s / 3 + s ^ 2 / 5 - s ^ 3 / 7 + s ^ 4 / 9 - s ^ 5 / 11 + s ^ 6 / 13 - s ^ 7 / 15)| ≤
      50 / 2 ^ 53 * κ := by
  set T := 1 - s / 3 + s ^ 2 / 5 - s ^ 3 / 7 + s ^ 4 / 9 - s ^ 5 / 11 + s ^ 6 / 13 - s ^ 7 / 15 with hT
  have s2 : s ≤ 1 := s1.trans (by norm_num)
  have pw : ∀ n : ℕ, 0 ≤ s ^ n ∧ s ^ n ≤ 1 := fun n => ⟨pow_nonneg s0 n, pow_le_one₀ s0 s2⟩
  have T1 : |T| ≤ 3 := by
    rw [hT, abs_le]
    constructor <;> linarith only [s0, s2, (pw 2).1, (pw 2).2, (pw 3).1, (pw 3).2, (pw 4).1, (pw 4).2,
      (pw 5).1, (pw 5).2, (pw 6).1, (pw 6).2, (pw 7).1, (pw 7).2]
  have e : evS (diffL k a0 a1 a2 a3) s = 45045 * q *
      (a0 / q + s * (a1 / q + s * (a2 / q + s * (a3 / q))) - k / q * T) := by
    rw [hT]; simp only [diffL, evS]; push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 45045 * q)] at h
  have h3 : |a0 / q + s * (a1 / q + s * (a2 / q + s * (a3 / q))) - k / q * T| ≤ E / 2 ^ 53 := by
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) (by positivity : 0 < 45045 * q); ring
  have h4 : |(k / q - κ) * T| ≤ 1 / 2 ^ 60 * 3 := by
    rw [abs_mul]
    refine mul_le_mul ?_ T1 (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> linarith only [e1, e2, h1, h2]
  have e3 : a0 / q + s * (a1 / q + s * (a2 / q + s * (a3 / q))) - κ * T =
      (a0 / q + s * (a1 / q + s * (a2 / q + s * (a3 / q))) - k / q * T) + (k / q - κ) * T := by ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  linarith only [h3, h4, hE, h1, hκ]

theorem polyOK_spec {K : Tab} {κ : ℝ} {kl kh : ℚ} {P E : ℕ} {k a0 a1 a2 a3 : ℤ} (h1 : (kl : ℝ) ≤ κ)
    (h2 : κ ≤ kh) (h : polyChk K P E kl kh k a0 a1 a2 a3 = true) : PolyOK K κ := by
  simp only [polyChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, c1⟩, c2⟩, c3⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, e1⟩,
    e2⟩, hs⟩ := h
  obtain ⟨f0, v0⟩ := of_decodes d0
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  have c1' := (Rat.cast_le (K := ℝ)).2 c1
  have c2' := (Rat.cast_le (K := ℝ)).2 c2
  have c3' := (Rat.cast_le (K := ℝ)).2 c3
  have b1' := (Rat.cast_le (K := ℝ)).2 b1
  have b2' := (Rat.cast_le (K := ℝ)).2 b2
  have b3' := (Rat.cast_le (K := ℝ)).2 b3
  have b4' := (Rat.cast_le (K := ℝ)).2 b4
  have b5' := (Rat.cast_le (K := ℝ)).2 b5
  have b6' := (Rat.cast_le (K := ℝ)).2 b6
  have b7' := (Rat.cast_le (K := ℝ)).2 b7
  have b8' := (Rat.cast_le (K := ℝ)).2 b8
  have e1' := (Rat.cast_le (K := ℝ)).2 e1
  have e2' := (Rat.cast_le (K := ℝ)).2 e2
  clear d0 d1 d2 d3 c1 c2 c3 b1 b2 b3 b4 b5 b6 b7 b8 e1 e2
  push_cast at v0 v1 v2 v3 c1' c2' c3' b1' b2' b3' b4' b5' b6' b7' b8' e1' e2'
  refine ⟨⟨f0, f1, f2, f3⟩, c1'.trans h1, h2.trans c2', ?_, ?_, ?_, ?_, ?_⟩
  · rw [v0, abs_le]; constructor <;> linarith only [b1', b2', h1]
  · rw [v1, abs_le]; constructor <;> linarith only [b3', b4', h1]
  · rw [v2, abs_le]; constructor <;> linarith only [b5', b6', h1]
  · rw [v3, abs_le]; constructor <;> linarith only [b7', b8', h1]
  · intro s s0 s1
    rw [v0, v1, v2, v3]
    have hP : (0 : ℝ) < 2 ^ P := by positivity
    exact close_real hP h1 h2 e1' e2' c3' s0 s1 (diff_le hs s0 s1) c1'

end Mathri.Atan2.Row
