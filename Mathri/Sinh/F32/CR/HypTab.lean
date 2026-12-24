/-
The table of `sinh(k/128)` and `cosh(k/128)`, `|k| ≤ 255`, of `mathri_sinhf_cr` and `mathri_coshf_cr`
(docs/sinhf.md): the pair of `k` at the entries `2·(k mod 512)` and `2·(k mod 512) + 1`, so that a
negative `k` needs no test. `scOK` checks the pairs of `k ≥ 0` against powers of an enclosure of
`e^(1/128)`, and those of `-k` against them, bit by bit (`sc_spec`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Sinh.Tab

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `e^(1/128)` at 128 fractional bits, rounded down. -/
def eN : ℕ := 342951234602339581658918293813619891506
def eLo : ℚ := eN / 2 ^ 128
def eHi : ℚ := (eN + 1) / 2 ^ 128

theorem e_mem : (eLo : ℝ) ≤ Real.exp (1 / 128) ∧ Real.exp (1 / 128) ≤ eHi := by
  have h := Real.exp_bound (x := 1 / 128) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 16) (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold eLo eHi eN
  push_cast
  norm_num
  constructor <;> linarith only [h1, h2]

/-- The relative error of a table entry. -/
def scE : ℚ := 505 / 1000 / 2 ^ 52

/-- The rational value of a word, if it is finite. -/
def scQ (w : BitVec 64) : Option ℚ :=
  ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w.toNat : Binary64)

/-- `2·s·(1 ∓ ε)·a ≤ a² - c` (`lo`), `b² - c ≤ 2·s·(1 + ε)·b` (`hi`), over the common denominator, with
`s = u/v`, `a = P/Q`: products of naturals, which the kernel computes fast. `c = ±1`. -/
def scLo (u v P Q : ℕ) (plus : Bool) : Bool :=
  let e := 1000 * 2 ^ 52
  if plus then decide (2 * u * (e - 505) * P * Q ≤ v * e * (P * P + Q * Q))
  else decide (2 * u * (e - 505) * P * Q + v * e * (Q * Q) ≤ v * e * (P * P))

def scHi (u v P Q : ℕ) (plus : Bool) : Bool :=
  let e := 1000 * 2 ^ 52
  if plus then decide (v * e * (P * P + Q * Q) ≤ 2 * u * (e + 505) * P * Q)
  else decide (v * e * (P * P) ≤ 2 * u * (e + 505) * P * Q + v * e * (Q * Q))

/-- The words of `sinh(n/128)` and `cosh(n/128)` against `E = e^(n/128)`, in which both increase. -/
def scPos (ws wc : BitVec 64) (n : ℕ) : Bool :=
  match scQ ws, scQ wc with
  | some s, some c =>
    let P := eN ^ n
    let P' := (eN + 1) ^ n
    let Q := 2 ^ (128 * n)
    decide (0 ≤ s) && decide (0 ≤ c) &&
      scLo s.num.toNat s.den P Q false && scHi s.num.toNat s.den P' Q false &&
      scLo c.num.toNat c.den P Q true && scHi c.num.toNat c.den P' Q true
  | _, _ => false

private theorem frac {s : ℚ} (h : 0 ≤ s) : ((s.num.toNat : ℕ) : ℝ) = s * (s.den : ℝ) := by
  have h1 : ((s.num.toNat : ℕ) : ℤ) = s.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 h)
  have h2 : (s : ℚ) * s.den = s.num := Rat.mul_den_eq_num s
  have h3 : ((s.num.toNat : ℕ) : ℚ) = s * s.den := by rw [h2, ← h1]; push_cast; rfl
  exact_mod_cast h3

/-- What the two tests say, `σ = 1` for `cosh` and `-1` for `sinh`. -/
private theorem scLo_spec {s : ℚ} {P Q : ℕ} {a : ℝ} (hs : 0 ≤ s) (hQ : 0 < Q) (ha : (P : ℝ) = a * Q)
    {plus : Bool} (h : scLo s.num.toNat s.den P Q plus = true) :
    2 * (s * (1 - scE)) * a ≤ a * a + (if plus then 1 else -1) := by
  have hv : (0 : ℝ) < s.den := by exact_mod_cast s.den_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hu := frac hs
  have eE : ((scE : ℚ) : ℝ) = 505 / 1000 / 2 ^ 52 := by unfold scE; push_cast; ring
  have hpos : (0 : ℝ) < s.den * (1000 * 2 ^ 52) * (Q * Q) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  unfold scLo at h
  rw [eE]
  cases plus with
  | true =>
    simp only [ite_true, decide_eq_true_eq] at h ⊢
    have h' := (Nat.cast_le (α := ℝ)).2 h
    rw [show (1000 * 2 ^ 52 - 505 : ℕ) = 4503599627370495495 by norm_num] at h'
    push_cast at h'
    rw [hu, ha] at h'
    refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_)) <;> ring
  | false =>
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at h ⊢
    have h' := (Nat.cast_le (α := ℝ)).2 h
    rw [show (1000 * 2 ^ 52 - 505 : ℕ) = 4503599627370495495 by norm_num] at h'
    push_cast at h'
    rw [hu, ha] at h'
    have h2 := sub_le_sub_right h' ((s.den : ℝ) * (1000 * 2 ^ 52) * (Q * Q))
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> ring

private theorem scHi_spec {s : ℚ} {P Q : ℕ} {a : ℝ} (hs : 0 ≤ s) (hQ : 0 < Q) (ha : (P : ℝ) = a * Q)
    {plus : Bool} (h : scHi s.num.toNat s.den P Q plus = true) :
    a * a + (if plus then 1 else -1) ≤ 2 * (s * (1 + scE)) * a := by
  have hv : (0 : ℝ) < s.den := by exact_mod_cast s.den_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hu := frac hs
  have eE : ((scE : ℚ) : ℝ) = 505 / 1000 / 2 ^ 52 := by unfold scE; push_cast; ring
  have hpos : (0 : ℝ) < s.den * (1000 * 2 ^ 52) * (Q * Q) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  unfold scHi at h
  rw [eE]
  cases plus with
  | true =>
    simp only [ite_true, decide_eq_true_eq] at h ⊢
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    rw [hu, ha] at h'
    refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_)) <;> ring
  | false =>
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at h ⊢
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    rw [hu, ha] at h'
    have h2 := sub_le_sub_right h' ((s.den : ℝ) * (1000 * 2 ^ 52) * (Q * Q))
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> ring

/-- The words of the entry `j`: those of `k = j` below 256, and those of `-(512 - j)` above, whose
`sinh` has the other sign. Entry 256 is not used. -/
def scPair (ws wc : BitVec 64) (j : ℕ) : Bool :=
  if j < 256 then scPos ws wc j
  else decide (j = 256) || scPos (ws ^^^ 0x8000000000000000#64) wc (512 - j)

/-- The check of the pairs in a row, the first of which is the entry `j`. -/
def scGo : List (BitVec 64) → ℕ → Bool
  | ws :: wc :: l, j => scPair ws wc j && scGo l (j + 1)
  | _, _ => true

def scOK (T : List (BitVec 64)) : Bool := T.length == 1024 && scGo T 0

private theorem scGo_spec : ∀ (i : ℕ) {l : List (BitVec 64)} {j : ℕ}, scGo l j = true →
    2 * i + 1 < l.length → scPair (l.getD (2 * i) 0) (l.getD (2 * i + 1) 0) (j + i) = true
  | 0, ws :: wc :: l, j, h, _ => by
    simp only [scGo, Bool.and_eq_true] at h
    simpa using h.1
  | i + 1, ws :: wc :: l, j, h, hl => by
    simp only [scGo, Bool.and_eq_true] at h
    simp only [List.length_cons] at hl
    have := scGo_spec i h.2 (by omega)
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, show j + (i + 1) = j + 1 + i by ring]
    simpa only [List.getD_cons_succ] using this
  | _, [], _, _, hl => by simp at hl
  | _, [_], _, _, hl => by simp at hl

/-- The entry `i`. -/
def scF (T : List (BitVec 64)) (i : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (T.getD i 0).toNat

/-- A word, as a binary64. -/
private abbrev wF (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits w.toNat

private theorem pow_exp (n : ℕ) : Real.exp (1 / 128) ^ n = Real.exp (n / 128) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private theorem pos_spec {ws wc : BitVec 64} {n : ℕ} (h : scPos ws wc n = true) :
    Fin64 (wF ws) ∧ Fin64 (wF wc) ∧
      |val (wF ws) - Real.sinh (n / 128)| ≤ scE * |val (wF ws)| ∧
      |val (wF wc) - Real.cosh (n / 128)| ≤ scE * |val (wF wc)| := by
  unfold scPos scQ at h
  generalize hs : ExecFloat.Binary.toRat?
    (ExecFloat.Binary.ofNatBits ws.toNat : Binary64) = o at h
  generalize hc : ExecFloat.Binary.toRat?
    (ExecFloat.Binary.ofNatBits wc.toNat : Binary64) = o' at h
  cases o with
  | none => exact absurd h (by simp)
  | some s =>
    cases o' with
    | none => exact absurd h (by simp)
    | some c =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨s0, c0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
      have sv : val (wF ws) = s := ExecFloat.Binary.toReal_of_toRat?_eq_some hs
      have cv : val (wF wc) = c := ExecFloat.Binary.toReal_of_toRat?_eq_some hc
      have sf : Fin64 (wF ws) :=
        Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel _) hs
      have cf : Fin64 (wF wc) :=
        Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel _) hc
      have s0' : (0 : ℝ) ≤ s := by exact_mod_cast s0
      have c0' : (0 : ℝ) ≤ c := by exact_mod_cast c0
      have hQ : 0 < 2 ^ (128 * n) := by positivity
      have pw : ∀ N : ℕ, ((N ^ n : ℕ) : ℝ) = ((N / 2 ^ 128 : ℚ) : ℝ) ^ n * ((2 ^ (128 * n) : ℕ) : ℝ) := by
        intro N; push_cast; rw [div_pow, ← pow_mul]; field_simp
      have h1' := scLo_spec s0 hQ (pw eN) h1
      have h2' := scHi_spec s0 hQ (pw (eN + 1)) h2
      have h3' := scLo_spec c0 hQ (pw eN) h3
      have h4' := scHi_spec c0 hQ (pw (eN + 1)) h4
      rw [show ((eN / 2 ^ 128 : ℚ)) = eLo from rfl] at h1' h3'
      rw [show (((eN + 1 : ℕ) : ℚ) / 2 ^ 128) = eHi by unfold eHi; push_cast; rfl] at h2' h4'
      simp only [Bool.false_eq_true, ite_false, ite_true, ← sub_eq_add_neg] at h1' h2' h3' h4'
      obtain ⟨m1, m2⟩ := e_mem
      have l1 : (1 : ℝ) ≤ eLo := by unfold eLo eN; push_cast; norm_num
      set a : ℝ := (eLo : ℝ) ^ n with ha
      set b : ℝ := (eHi : ℝ) ^ n with hb
      set E := Real.exp (n / 128) with hE
      have a1 : 1 ≤ a := one_le_pow₀ l1
      have aE : a ≤ E := by rw [hE, ← pow_exp]; exact pow_le_pow_left₀ (by linarith only [l1]) m1 n
      have Eb : E ≤ b := by rw [hE, ← pow_exp]; exact pow_le_pow_left₀ (Real.exp_pos _).le m2 n
      have E1 : 1 ≤ E := a1.trans aE
      have hE0 : 0 < E := by linarith only [E1]
      have ha0 : 0 < a := by linarith only [a1]
      have hb0 : 0 < b := by linarith only [Eb, hE0]
      have hi : Real.exp (-(n / 128 : ℝ)) = 1 / E := by rw [Real.exp_neg, one_div]
      have hsn : Real.sinh (n / 128) = (E - 1 / E) / 2 := by rw [Real.sinh_eq, hi]
      have hcn : Real.cosh (n / 128) = (E + 1 / E) / 2 := by rw [Real.cosh_eq, hi]
      have iaE : 1 / E ≤ 1 / a := one_div_le_one_div_of_le ha0 aE
      have ibE : 1 / b ≤ 1 / E := one_div_le_one_div_of_le hE0 Eb
      -- the checks, divided by `a` and `b`
      have k1 : 2 * (s * (1 - scE)) ≤ a - 1 / a := by
        have : a - 1 / a = (a * a - 1) / a := by field_simp
        rw [this, le_div_iff₀ ha0]; exact h1'
      have k2 : b - 1 / b ≤ 2 * (s * (1 + scE)) := by
        have : b - 1 / b = (b * b - 1) / b := by field_simp
        rw [this, div_le_iff₀ hb0]; exact h2'
      have k3 : 2 * (c * (1 - scE)) ≤ a + 1 / a := by
        have : a + 1 / a = (a * a + 1) / a := by field_simp
        rw [this, le_div_iff₀ ha0]; exact h3'
      have k4 : b + 1 / b ≤ 2 * (c * (1 + scE)) := by
        have : b + 1 / b = (b * b + 1) / b := by field_simp
        rw [this, div_le_iff₀ hb0]; exact h4'
      -- `x + 1/x` is increasing from 1 up
      have mono : ∀ {p q : ℝ}, 1 ≤ p → p ≤ q → p + 1 / p ≤ q + 1 / q := by
        intro p q hp hpq
        have hp0 : 0 < p := by linarith only [hp]
        have hq0 : 0 < q := by linarith only [hp0, hpq]
        have e : (q + 1 / q) - (p + 1 / p) = (q - p) * (1 - 1 / (p * q)) := by field_simp; ring
        have h5 : 1 / (p * q) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have := mul_le_mul hp (hp.trans hpq) (by norm_num) hp0.le
          linarith only [this]
        have h6 := mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 h5)
        rw [← e] at h6
        linarith only [h6]
      have m3 := mono a1 aE
      have m4 := mono E1 Eb
      refine ⟨sf, cf, ?_, ?_⟩
      · rw [sv, hsn, abs_of_nonneg s0', abs_le]
        constructor <;> linarith only [k1, k2, aE, Eb, iaE, ibE]
      · rw [cv, hcn, abs_of_nonneg c0', abs_le]
        constructor <;> linarith only [k3, k4, m3, m4]

/-- **The table**, for `|k| ≤ 255`. -/
theorem sc_spec {T : List (BitVec 64)} (h : scOK T = true) {k : ℤ} (hk : |k| ≤ 255) :
    Fin64 (scF T (2 * (k % 512).toNat)) ∧ Fin64 (scF T (2 * (k % 512).toNat + 1)) ∧
      |val (scF T (2 * (k % 512).toNat)) - Real.sinh (k / 128)| ≤
        scE * |val (scF T (2 * (k % 512).toNat))| ∧
      |val (scF T (2 * (k % 512).toNat + 1)) - Real.cosh (k / 128)| ≤
        scE * |val (scF T (2 * (k % 512).toNat + 1))| := by
  unfold scOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hl, h⟩ := h
  have hk' := abs_le.1 hk
  set j := (k % 512).toNat with hj
  have hp := scGo_spec j h (by omega)
  rw [Nat.zero_add] at hp
  unfold scPair at hp
  rcases le_or_gt 0 k with h0 | h0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have e : j = n := by omega
    rw [ite_eq_left (by omega)] at hp
    rw [Int.cast_natCast, ← e]
    exact pos_spec hp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    rw [ite_eq_right (by omega), Bool.or_eq_true, decide_eq_true_eq] at hp
    have hp := hp.resolve_left (by omega)
    rw [show 512 - j = n by omega] at hp
    obtain ⟨f1, f2, e1, e2⟩ := pos_spec hp
    have g1 : wF (T.getD (2 * j) 0 ^^^ 0x8000000000000000#64) = -(scF T (2 * j)) := by
      unfold scF
      rw [← sp64_xor_neg, toNatBits_ofNatBits64 _ (T.getD (2 * j) 0).isLt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    have hkn : (k : ℝ) / 128 = -((n : ℝ) / 128) := by
      have : (k : ℝ) = -(n : ℝ) := by
        have : k = -(n : ℤ) := by omega
        rw [this]; push_cast; ring
      rw [this]; ring
    rw [g1] at f1 e1
    have f1' : Fin64 (scF T (2 * j)) := by
      unfold Fin64 ExecFloat.Binary.isFinite at f1 ⊢
      rwa [ExecFloat.Binary.toModel_neg, Model.isFinite_neg] at f1
    rw [val_neg f1', abs_neg] at e1
    rw [hkn, Real.sinh_neg, Real.cosh_neg]
    refine ⟨f1', f2, ?_, e2⟩
    rw [show val (scF T (2 * j)) - -Real.sinh (n / 128) =
      -(-val (scF T (2 * j)) - Real.sinh (n / 128)) by ring, abs_neg]
    exact e1

end Mathri.Sinh.Tab
