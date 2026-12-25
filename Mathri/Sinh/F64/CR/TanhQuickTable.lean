/-
The table of the first stage of the correctly rounded binary64 `tanh`: for the midpoints `c` of 32
intervals per octave of `[1/16, 4)`, `c = m/1024` with `m = (65 + 2j)·2^e` (`tqM`), a row of four
words: `tanh c = T + Tl` and `1 - tanh² c = A + Al`. Zeros the program never reads fill its 768 words up
to the power of two that the printer needs.

`tqTabOK` is the kernel's check (`tqTab_spec`). `tanh c = 1 - 2/(E + 1)` for `E = e^(2c)`, and
`E = (e^t)^256` for `t = m/2^17 ≤ 1/32`, enclosed by 16 terms of its series: the check compares the
256th powers of the ends with `(1 + H)/(1 - H)` for `H = T + Tl ± 2^-104`.
-/
module

public import Mathri.F64.Ops
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset

set_option exponentiation.threshold 60000

/-- The numerator of the midpoint of the interval `i`, over 1024. -/
def tqM (i : ℕ) : ℕ := (65 + 2 * (i % 32)) * 2 ^ (i / 32)

/-- The series of `e^t` to degree 15. -/
def tqSer (t : ℚ) : ℚ := (List.range 16).foldr (fun (i : ℕ) (s : ℚ) => 1 + t / ((i : ℚ) + 1) * s) 1

/-- `⌊e^(m/2^17)·2^140⌋`, or a little below. -/
def tqN (m : ℕ) : ℕ :=
  let s := tqSer (m / 2 ^ 17) * 2 ^ 140
  (s.num / (s.den : ℤ)).toNat

/-- The check of a row, for the midpoint `m/1024`. -/
def tqRowOK (T Tl A Al : Binary64) (m : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? T, ExecFloat.Binary.toRat? Tl, ExecFloat.Binary.toRat? A,
    ExecFloat.Binary.toRat? Al with
  | some t, some tl, some a, some al =>
      let H := t + tl
      let n := tqN m
      decide (m ≤ 4096) && decide (1 / 20 ≤ t) && decide (t ≤ 1 - 1 / 2 ^ 12) &&
      decide (|tl| ≤ 1 / 2 ^ 54) && decide (0 < a) && decide (a ≤ 1) && decide (|al| ≤ a / 2 ^ 53) &&
      decide (((n + 2 ^ 20) ^ 256 : ℕ) * (1 - H - 1 / 2 ^ 104) ≤ ((2 ^ 140) ^ 256 : ℕ) * (1 + H + 1 / 2 ^ 104)) &&
      decide (((2 ^ 140) ^ 256 : ℕ) * (1 + H - 1 / 2 ^ 104) ≤ (n ^ 256 : ℕ) * (1 - H + 1 / 2 ^ 104)) &&
      decide (|a + al - (1 - H ^ 2)| ≤ 1 / 2 ^ 102)
  | _, _, _, _ => false

/-- The rows, numbered from `i`. -/
def tqRowsOK : List (BitVec 64) → ℕ → Bool
  | a :: b :: c :: d :: T, i =>
    tqRowOK (ExecFloat.Binary.ofNatBits a.toNat) (ExecFloat.Binary.ofNatBits b.toNat)
      (ExecFloat.Binary.ofNatBits c.toNat) (ExecFloat.Binary.ofNatBits d.toNat) (tqM i) &&
    tqRowsOK T (i + 1)
  | _, _ => true

/-- `⌊e^(m/2^20)·2^140⌋`, or a little below. -/
def tqNB (m : ℕ) : ℕ :=
  let s := tqSer (m / 2 ^ 20) * 2 ^ 140
  (s.num / (s.den : ℤ)).toNat

/-- The check of a row from 4 up, for the midpoint `m/1024`. -/
def tqRowBOK (T Tl A Al : Binary64) (m : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? T, ExecFloat.Binary.toRat? Tl, ExecFloat.Binary.toRat? A,
    ExecFloat.Binary.toRat? Al with
  | some t, some tl, some a, some al =>
      let H := t + tl
      let n := tqNB m
      decide (m ≤ 32768) && decide (99 / 100 ≤ t) && decide (t ≤ 1) && decide (t + tl + 1 / 2 ^ 80 < 1) &&
      decide (|tl| ≤ 1 / 2 ^ 54) && decide (0 < a) && decide (a * 7 ^ (m / 1024) ≤ 3) &&
      decide (|al| ≤ a / 2 ^ 53) &&
      decide (((n + 2 ^ 20) ^ 2048 : ℕ) * (1 - H - 1 / 2 ^ 80) ≤ ((2 ^ 140) ^ 2048 : ℕ) * (1 + H + 1 / 2 ^ 80)) &&
      decide (((2 ^ 140) ^ 2048 : ℕ) * (1 + H - 1 / 2 ^ 80) ≤ (n ^ 2048 : ℕ) * (1 - H + 1 / 2 ^ 80)) &&
      decide (|a + al - (1 - H ^ 2)| ≤ 1 / 2 ^ 102)
  | _, _, _, _ => false

/-- The rows from 4 up, numbered from `i`. -/
def tqRowsBOK : List (BitVec 64) → ℕ → Bool
  | a :: b :: c :: d :: T, i =>
    tqRowBOK (ExecFloat.Binary.ofNatBits a.toNat) (ExecFloat.Binary.ofNatBits b.toNat)
      (ExecFloat.Binary.ofNatBits c.toNat) (ExecFloat.Binary.ofNatBits d.toNat) (tqM i) &&
    tqRowsBOK T (i + 1)
  | _, _ => true

/-- The kernel's check of the table: its first 192 rows, up to 4. -/
def tqTabOK (T : List (BitVec 64)) : Bool := T.length == 2048 && tqRowsOK (T.take 768) 0

/-- The check of the rows from 4 to 20. -/
def tqTabBOK (T : List (BitVec 64)) : Bool := tqRowsBOK ((T.drop 768).take 288) 192

/-- The word `k` of the row `i`. -/
def tqE (T : List (BitVec 64)) (i k : ℕ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD (4 * i + k) 0).toNat

private theorem tqRows_get : ∀ (i : ℕ) {T : List (BitVec 64)} {s : ℕ}, tqRowsOK T s = true →
    4 * i + 3 < T.length → tqRowOK (tqE T i 0) (tqE T i 1) (tqE T i 2) (tqE T i 3) (tqM (s + i)) = true
  | _, [], _, _, hi => absurd hi (by simp)
  | _, [_], _, _, hi => absurd hi (by simp)
  | _, [_, _], _, _, hi => absurd hi (by simp)
  | _, [_, _, _], _, _, hi => absurd hi (by simp)
  | 0, a :: b :: c :: d :: T, s, h, _ => by
    simp only [tqRowsOK, Bool.and_eq_true] at h
    exact h.1
  | i + 1, a :: b :: c :: d :: T, s, h, hi => by
    simp only [tqRowsOK, Bool.and_eq_true] at h
    have := tqRows_get i h.2 (by simp only [List.length_cons] at hi; omega)
    rw [show s + (i + 1) = s + 1 + i by omega]
    have e : ∀ k, tqE (a :: b :: c :: d :: T) (i + 1) k = tqE T i k := fun k => by
      unfold tqE
      rw [show 4 * (i + 1) + k = (4 * i + k) + 1 + 1 + 1 + 1 by omega]
      simp only [List.getD_cons_succ]
    rw [e, e, e, e]; exact this

/-! ## The exponential -/

private theorem tqSer_eq (t : ℚ) :
    ((tqSer t : ℚ) : ℝ) = ∑ i ∈ range 17, (t : ℝ) ^ i / (i.factorial : ℝ) := by
  unfold tqSer
  simp only [List.range, List.range.loop, List.foldr, sum_range_succ, sum_range_zero, Nat.factorial]
  push_cast; ring

/-- `e^t` between `n/2^140` and `(n + 2^20)/2^140`, `n` the floor of the series. -/
private theorem tqSer_floor {t : ℚ} (t0' : 0 ≤ t) (t1' : t ≤ 1 / 32) :
    (((tqSer t * 2 ^ 140).num / ((tqSer t * 2 ^ 140).den : ℤ)).toNat : ℝ) / 2 ^ 140 ≤ Real.exp t ∧
      Real.exp t ≤ ((((tqSer t * 2 ^ 140).num / ((tqSer t * 2 ^ 140).den : ℤ)).toNat : ℝ) + 2 ^ 20) /
        2 ^ 140 := by
  have t0 : (0 : ℝ) ≤ t := by exact_mod_cast t0'
  have t1 : (t : ℝ) ≤ 1 / 32 := by
    have := (Rat.cast_le (K := ℝ)).2 t1'; push_cast at this; exact this
  set N := ((tqSer t * 2 ^ 140).num / ((tqSer t * 2 ^ 140).den : ℤ)).toNat with hN
  have hS := tqSer_eq t
  set S : ℝ := ((tqSer t : ℚ) : ℝ) with hSd
  have lo : S ≤ Real.exp t := by rw [hS]; exact Real.sum_le_exp_of_nonneg t0 17
  have hi : Real.exp t ≤ S + 1 / 2 ^ 125 := by
    have h := Real.exp_bound' t0 (t1.trans (by norm_num)) (n := 17) (by norm_num)
    rw [← hS] at h
    have p : (t : ℝ) ^ 17 ≤ (1 / 32) ^ 17 := pow_le_pow_left₀ t0 t1 17
    have p0 : (0 : ℝ) ≤ (t : ℝ) ^ 17 := by positivity
    refine h.trans (by simp only [Nat.factorial]; push_cast; norm_num at p ⊢; linarith only [p, p0])
  -- the floor
  have hs0 : (0 : ℚ) ≤ tqSer t * 2 ^ 140 := by
    have : (0 : ℝ) ≤ S := by rw [hS]; exact sum_nonneg fun i _ => by positivity
    have h' : (0 : ℚ) ≤ tqSer t := by rw [hSd] at this; exact_mod_cast this
    positivity
  have hf : ((N : ℕ) : ℤ) = ⌊tqSer t * 2 ^ 140⌋ := by
    rw [hN]
    rw [← Rat.floor_def', Int.toNat_of_nonneg (Int.floor_nonneg.2 hs0)]
  have f1 : ((N : ℕ) : ℝ) ≤ S * 2 ^ 140 := by
    have := Int.floor_le (tqSer t * 2 ^ 140)
    rw [← hf] at this
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
  have f2 : S * 2 ^ 140 < (N : ℕ) + 1 := by
    have := Int.lt_floor_add_one (tqSer t * 2 ^ 140)
    rw [← hf] at this
    have := (Rat.cast_lt (K := ℝ)).2 this; push_cast at this; exact this
  constructor
  · rw [div_le_iff₀ (by positivity)]
    exact f1.trans (mul_le_mul_of_nonneg_right lo (by positivity))
  · rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ 2 ^ 140)
    norm_num at this f2 ⊢; linarith only [this, f2]

/-- `e^(m/2^17)` between `n/2^140` and `(n + 2^20)/2^140`. -/
private theorem tqN_spec {m : ℕ} (hm : m ≤ 4096) :
    (tqN m : ℝ) / 2 ^ 140 ≤ Real.exp ((m : ℝ) / 2 ^ 17) ∧
      Real.exp ((m : ℝ) / 2 ^ 17) ≤ ((tqN m : ℝ) + 2 ^ 20) / 2 ^ 140 := by
  have h := tqSer_floor (t := m / 2 ^ 17) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; norm_num; exact hm)
  rw [show (((m : ℚ) / 2 ^ 17 : ℚ) : ℝ) = (m : ℝ) / 2 ^ 17 by push_cast; ring] at h
  exact h

/-- `e^(m/2^20)` between `n/2^140` and `(n + 2^20)/2^140`. -/
private theorem tqNB_spec {m : ℕ} (hm : m ≤ 32768) :
    (tqNB m : ℝ) / 2 ^ 140 ≤ Real.exp ((m : ℝ) / 2 ^ 20) ∧
      Real.exp ((m : ℝ) / 2 ^ 20) ≤ ((tqNB m : ℝ) + 2 ^ 20) / 2 ^ 140 := by
  have h := tqSer_floor (t := m / 2 ^ 20) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; norm_num; exact hm)
  rw [show (((m : ℚ) / 2 ^ 20 : ℚ) : ℝ) = (m : ℝ) / 2 ^ 20 by push_cast; ring] at h
  exact h

/-- `tanh c` against `H` from `e^(2c)` against `(1 + H)/(1 - H)`. -/
private theorem tanh_le_of {c H : ℝ} (h : Real.exp (2 * c) * (1 - H) ≤ 1 + H) :
    Real.tanh c ≤ H := by
  have hp := Real.exp_pos c
  have hm := Real.exp_pos (-c)
  have e : Real.exp (2 * c) = Real.exp c / Real.exp (-c) := by
    rw [← Real.exp_sub]; ring_nf
  rw [Real.tanh_eq, div_le_iff₀ (by linarith only [hp, hm])]
  rw [e, div_mul_eq_mul_div, div_le_iff₀ hm] at h
  linarith only [h]

private theorem le_tanh_of {c H : ℝ} (h : 1 + H ≤ Real.exp (2 * c) * (1 - H)) :
    H ≤ Real.tanh c := by
  have hp := Real.exp_pos c
  have hm := Real.exp_pos (-c)
  have e : Real.exp (2 * c) = Real.exp c / Real.exp (-c) := by
    rw [← Real.exp_sub]; ring_nf
  rw [Real.tanh_eq, le_div_iff₀ (by linarith only [hp, hm])]
  rw [e, div_mul_eq_mul_div, le_div_iff₀ hm] at h
  linarith only [h]

/-- The comparison of the powers. -/
private theorem tq_tanh {n k : ℕ} {x c H δ : ℝ} (hc : 2 * c = (k : ℝ) * x) {D : ℕ} (hD : 0 < D)
    {d : ℕ} (h1 : (n : ℝ) / D ≤ Real.exp x) (h2 : Real.exp x ≤ ((n : ℝ) + d) / D)
    (hH1 : H + δ < 1) (hδ : 0 < δ)
    (hu : (((n + d) ^ k : ℕ) : ℝ) * (1 - H - δ) ≤ ((D ^ k : ℕ) : ℝ) * (1 + H + δ))
    (hl : ((D ^ k : ℕ) : ℝ) * (1 + H - δ) ≤ ((n ^ k : ℕ) : ℝ) * (1 - H + δ)) :
    |H - Real.tanh c| ≤ δ := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDk : (0 : ℝ) < (D : ℝ) ^ k := by positivity
  have hE : Real.exp (2 * c) = Real.exp x ^ k := by rw [hc, Real.exp_nat_mul]
  push_cast at hu hl
  have u1 : Real.exp (2 * c) ≤ ((n : ℝ) + d) ^ k / (D : ℝ) ^ k := by
    rw [hE, ← div_pow]; exact pow_le_pow_left₀ (Real.exp_pos _).le h2 k
  have l1 : (n : ℝ) ^ k / (D : ℝ) ^ k ≤ Real.exp (2 * c) := by
    rw [hE, ← div_pow]; exact pow_le_pow_left₀ (by positivity) h1 k
  have a1 : Real.tanh c ≤ H + δ := by
    refine tanh_le_of ?_
    have := mul_le_mul_of_nonneg_right u1 (by linarith only [hH1] : 0 ≤ 1 - (H + δ))
    refine this.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hDk]; linarith only [hu]
  have a2 : H - δ ≤ Real.tanh c := by
    refine le_tanh_of ?_
    have := mul_le_mul_of_nonneg_right l1 (by linarith only [hH1, hδ] : 0 ≤ 1 - (H - δ))
    refine le_trans ?_ this
    rw [div_mul_eq_mul_div, le_div_iff₀ hDk]; linarith only [hl]
  rw [abs_le]; constructor <;> linarith only [a1, a2]

private theorem tqRow_spec {T Tl A Al : Binary64} {m : ℕ} (h : tqRowOK T Tl A Al m = true) :
    Fin64 T ∧ Fin64 Tl ∧ Fin64 A ∧ Fin64 Al ∧ 1 / 20 ≤ val T ∧ val T ≤ 1 - 1 / 2 ^ 12 ∧
      |val Tl| ≤ 1 / 2 ^ 54 ∧ 0 < val A ∧ val A ≤ 1 ∧ |val Al| ≤ val A / 2 ^ 53 ∧
      |val T + val Tl - Real.tanh ((m : ℝ) / 1024)| ≤ 1 / 2 ^ 104 ∧
      |val A + val Al - (1 - Real.tanh ((m : ℝ) / 1024) ^ 2)| ≤ 1 / 2 ^ 101 := by
  unfold tqRowOK at h
  generalize h1 : ExecFloat.Binary.toRat? T = o1 at h
  generalize h2 : ExecFloat.Binary.toRat? Tl = o2 at h
  generalize h3 : ExecFloat.Binary.toRat? A = o3 at h
  generalize h4 : ExecFloat.Binary.toRat? Al = o4 at h
  rcases o1 with - | t
  · exact absurd h (by simp)
  rcases o2 with - | tl
  · exact absurd h (by simp)
  rcases o3 with - | a
  · exact absurd h (by simp)
  rcases o4 with - | al
  · exact absurd h (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := h
  have f1 : Fin64 T := Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel T) h1
  have f2 : Fin64 Tl := Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel Tl) h2
  have f3 : Fin64 A := Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel A) h3
  have f4 : Fin64 Al := Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel Al) h4
  rw [show val T = t from ExecFloat.Binary.toReal_of_toRat?_eq_some h1,
    show val Tl = tl from ExecFloat.Binary.toReal_of_toRat?_eq_some h2,
    show val A = a from ExecFloat.Binary.toReal_of_toRat?_eq_some h3,
    show val Al = al from ExecFloat.Binary.toReal_of_toRat?_eq_some h4]
  have d1 : (1 / 20 : ℝ) ≤ t := by have := (Rat.cast_le (K := ℝ)).2 c1; push_cast at this; exact this
  have d2 : (t : ℝ) ≤ 1 - 1 / 2 ^ 12 := by
    have := (Rat.cast_le (K := ℝ)).2 c2; push_cast at this; exact this
  have d3 : |(tl : ℝ)| ≤ 1 / 2 ^ 54 := by
    have := (Rat.cast_le (K := ℝ)).2 c3; push_cast at this; exact this
  have d4 : (0 : ℝ) < a := by exact_mod_cast c4
  have d5 : (a : ℝ) ≤ 1 := by exact_mod_cast c5
  have d6 : |(al : ℝ)| ≤ a / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 c6; push_cast at this; exact this
  have d9 : |(a : ℝ) + al - (1 - (t + tl) ^ 2)| ≤ 1 / 2 ^ 102 := by
    have := (Rat.cast_le (K := ℝ)).2 c9; push_cast at this; exact this
  obtain ⟨b1, b2⟩ := abs_le.1 d3
  obtain ⟨n1, n2⟩ := tqN_spec hm
  have hT : |(t : ℝ) + tl - Real.tanh ((m : ℝ) / 1024)| ≤ 1 / 2 ^ 104 := by
    refine tq_tanh (n := tqN m) (k := 256) (x := (m : ℝ) / 2 ^ 17) (D := 2 ^ 140) (d := 2 ^ 20)
      (by push_cast; ring) (by positivity) (by rw [Nat.cast_pow]; exact_mod_cast n1)
      (by rw [Nat.cast_pow, Nat.cast_pow]; exact_mod_cast n2)
      (by norm_num at b2 d2 ⊢; linarith only [b2, d2])
      (by positivity) ?_ ?_
    · have := (Rat.cast_le (K := ℝ)).2 c7
      rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at this
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_pow,
        Rat.cast_ofNat] at this
      exact this
    · have := (Rat.cast_le (K := ℝ)).2 c8
      rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at this
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_pow,
        Rat.cast_ofNat] at this
      exact this
  refine ⟨f1, f2, f3, f4, d1, d2, d3, d4, d5, d6, hT, ?_⟩
  set τ := Real.tanh ((m : ℝ) / 1024)
  set H := (t : ℝ) + tl
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  have hs : |H + τ| ≤ 2 := by
    rw [abs_le]; norm_num at b1 b2 d2 t1 t2 ⊢
    constructor <;> linarith only [b1, b2, d1, d2, t1, t2]
  have hp := mul_le_mul hT hs (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hp
  have e : (a : ℝ) + al - (1 - τ ^ 2) = ((a : ℝ) + al - (1 - H ^ 2)) - (H - τ) * (H + τ) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  norm_num at hp d9 ⊢; linarith only [hp, d9]

private theorem tqRowB_spec {T Tl A Al : Binary64} {m : ℕ} (h : tqRowBOK T Tl A Al m = true) :
    Fin64 T ∧ Fin64 Tl ∧ Fin64 A ∧ Fin64 Al ∧ 99 / 100 ≤ val T ∧ val T ≤ 1 ∧
      |val Tl| ≤ 1 / 2 ^ 54 ∧ 0 < val A ∧ val A * 7 ^ (m / 1024) ≤ 3 ∧ |val Al| ≤ val A / 2 ^ 53 ∧
      |val T + val Tl - Real.tanh ((m : ℝ) / 1024)| ≤ 1 / 2 ^ 80 ∧
      |val A + val Al - (1 - Real.tanh ((m : ℝ) / 1024) ^ 2)| ≤ 1 / 2 ^ 78 := by
  unfold tqRowBOK at h
  generalize h1 : ExecFloat.Binary.toRat? T = o1 at h
  generalize h2 : ExecFloat.Binary.toRat? Tl = o2 at h
  generalize h3 : ExecFloat.Binary.toRat? A = o3 at h
  generalize h4 : ExecFloat.Binary.toRat? Al = o4 at h
  rcases o1 with - | t
  · exact absurd h (by simp)
  rcases o2 with - | tl
  · exact absurd h (by simp)
  rcases o3 with - | a
  · exact absurd h (by simp)
  rcases o4 with - | al
  · exact absurd h (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, c1⟩, c2⟩, c2'⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := h
  have f1 : Fin64 T := Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel T) h1
  have f2 : Fin64 Tl := Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel Tl) h2
  have f3 : Fin64 A := Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel A) h3
  have f4 : Fin64 Al := Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel Al) h4
  rw [show val T = t from ExecFloat.Binary.toReal_of_toRat?_eq_some h1,
    show val Tl = tl from ExecFloat.Binary.toReal_of_toRat?_eq_some h2,
    show val A = a from ExecFloat.Binary.toReal_of_toRat?_eq_some h3,
    show val Al = al from ExecFloat.Binary.toReal_of_toRat?_eq_some h4]
  have d1 : (99 / 100 : ℝ) ≤ t := by have := (Rat.cast_le (K := ℝ)).2 c1; push_cast at this; exact this
  have d2 : (t : ℝ) ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).2 c2; push_cast at this; exact this
  have d2' : (t : ℝ) + tl + 1 / 2 ^ 80 < 1 := by
    have := (Rat.cast_lt (K := ℝ)).2 c2'; push_cast at this; exact this
  have d3 : |(tl : ℝ)| ≤ 1 / 2 ^ 54 := by
    have := (Rat.cast_le (K := ℝ)).2 c3; push_cast at this; exact this
  have d4 : (0 : ℝ) < a := by exact_mod_cast c4
  have d5 : (a : ℝ) * 7 ^ (m / 1024) ≤ 3 := by
    have := (Rat.cast_le (K := ℝ)).2 c5; push_cast at this; exact this
  have d6 : |(al : ℝ)| ≤ a / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 c6; push_cast at this; exact this
  have d9 : |(a : ℝ) + al - (1 - (t + tl) ^ 2)| ≤ 1 / 2 ^ 102 := by
    have := (Rat.cast_le (K := ℝ)).2 c9; push_cast at this; exact this
  obtain ⟨b1, b2⟩ := abs_le.1 d3
  obtain ⟨n1, n2⟩ := tqNB_spec hm
  have hT : |(t : ℝ) + tl - Real.tanh ((m : ℝ) / 1024)| ≤ 1 / 2 ^ 80 := by
    refine tq_tanh (n := tqNB m) (k := 2048) (x := (m : ℝ) / 2 ^ 20) (D := 2 ^ 140) (d := 2 ^ 20)
      (by push_cast; ring) (by positivity) (by rw [Nat.cast_pow]; exact_mod_cast n1)
      (by rw [Nat.cast_pow, Nat.cast_pow]; exact_mod_cast n2)
      d2'
      (by positivity) ?_ ?_
    · have := (Rat.cast_le (K := ℝ)).2 c7
      rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at this
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_pow,
        Rat.cast_ofNat] at this
      exact this
    · have := (Rat.cast_le (K := ℝ)).2 c8
      rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at this
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_pow,
        Rat.cast_ofNat] at this
      exact this
  refine ⟨f1, f2, f3, f4, d1, d2, d3, d4, d5, d6, hT, ?_⟩
  set τ := Real.tanh ((m : ℝ) / 1024)
  set H := (t : ℝ) + tl with hHd
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  have hs : |H + τ| ≤ 2 := by
    change H + 1 / 2 ^ 80 < 1 at d2'
    rw [abs_le]; norm_num at b1 d2' t1 t2 ⊢
    constructor <;> linarith only [b1, d1, d2', t1, t2, hHd]
  have hp := mul_le_mul hT hs (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hp
  have e : (a : ℝ) + al - (1 - τ ^ 2) = ((a : ℝ) + al - (1 - H ^ 2)) - (H - τ) * (H + τ) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  norm_num at hp d9 ⊢; linarith only [hp, d9]

theorem tqTab_spec {T : List (BitVec 64)} (h : tqTabOK T = true) : T.length = 2048 ∧ ∀ i < 192,
    Fin64 (tqE T i 0) ∧ Fin64 (tqE T i 1) ∧ Fin64 (tqE T i 2) ∧ Fin64 (tqE T i 3) ∧
      1 / 20 ≤ val (tqE T i 0) ∧ val (tqE T i 0) ≤ 1 - 1 / 2 ^ 12 ∧ |val (tqE T i 1)| ≤ 1 / 2 ^ 54 ∧
      0 < val (tqE T i 2) ∧ val (tqE T i 2) ≤ 1 ∧ |val (tqE T i 3)| ≤ val (tqE T i 2) / 2 ^ 53 ∧
      |val (tqE T i 0) + val (tqE T i 1) - Real.tanh ((tqM i : ℝ) / 1024)| ≤ 1 / 2 ^ 104 ∧
      |val (tqE T i 2) + val (tqE T i 3) - (1 - Real.tanh ((tqM i : ℝ) / 1024) ^ 2)| ≤ 1 / 2 ^ 101 := by
  unfold tqTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := tqRows_get i h.2 (by rw [List.length_take, h.1]; omega)
  have e : ∀ k < 4, tqE (T.take 768) i k = tqE T i k := fun k hk => by
    unfold tqE
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  rw [Nat.zero_add, e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)] at this
  exact tqRow_spec this

private theorem tqRowsB_get : ∀ (i : ℕ) {T : List (BitVec 64)} {s : ℕ}, tqRowsBOK T s = true →
    4 * i + 3 < T.length → tqRowBOK (tqE T i 0) (tqE T i 1) (tqE T i 2) (tqE T i 3) (tqM (s + i)) = true
  | _, [], _, _, hi => absurd hi (by simp)
  | _, [_], _, _, hi => absurd hi (by simp)
  | _, [_, _], _, _, hi => absurd hi (by simp)
  | _, [_, _, _], _, _, hi => absurd hi (by simp)
  | 0, a :: b :: c :: d :: T, s, h, _ => by
    simp only [tqRowsBOK, Bool.and_eq_true] at h
    exact h.1
  | i + 1, a :: b :: c :: d :: T, s, h, hi => by
    simp only [tqRowsBOK, Bool.and_eq_true] at h
    have := tqRowsB_get i h.2 (by simp only [List.length_cons] at hi; omega)
    rw [show s + (i + 1) = s + 1 + i by omega]
    have e : ∀ k, tqE (a :: b :: c :: d :: T) (i + 1) k = tqE T i k := fun k => by
      unfold tqE
      rw [show 4 * (i + 1) + k = (4 * i + k) + 1 + 1 + 1 + 1 by omega]
      simp only [List.getD_cons_succ]
    rw [e, e, e, e]; exact this

/-- The rows from 4 to 20. -/
theorem tqTabB_spec {T : List (BitVec 64)} (hl : T.length = 2048) (h : tqTabBOK T = true) {i : ℕ}
    (h1 : 192 ≤ i) (h2 : i < 264) :
    Fin64 (tqE T i 0) ∧ Fin64 (tqE T i 1) ∧ Fin64 (tqE T i 2) ∧ Fin64 (tqE T i 3) ∧
      99 / 100 ≤ val (tqE T i 0) ∧ val (tqE T i 0) ≤ 1 ∧ |val (tqE T i 1)| ≤ 1 / 2 ^ 54 ∧
      0 < val (tqE T i 2) ∧ val (tqE T i 2) * 7 ^ (tqM i / 1024) ≤ 3 ∧
      |val (tqE T i 3)| ≤ val (tqE T i 2) / 2 ^ 53 ∧
      |val (tqE T i 0) + val (tqE T i 1) - Real.tanh ((tqM i : ℝ) / 1024)| ≤ 1 / 2 ^ 80 ∧
      |val (tqE T i 2) + val (tqE T i 3) - (1 - Real.tanh ((tqM i : ℝ) / 1024) ^ 2)| ≤ 1 / 2 ^ 78 := by
  unfold tqTabBOK at h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := tqRowsB_get j h (by rw [List.length_take, List.length_drop, hl]; omega)
  have e : ∀ k < 4, tqE ((T.drop 768).take 288) j k = tqE T (192 + j) k := fun k hk => by
    unfold tqE
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, show 768 + (4 * j + k) = 4 * (192 + j) + k by omega]
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)] at this
  exact tqRowB_spec this

end Mathri.Sinh
