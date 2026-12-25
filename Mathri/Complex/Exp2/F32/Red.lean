/-
The reduction of the angle `y·log B` of `cexp2f` and `cexp10f` (`B = 2` and `10`) to a multiple of a
quarter turn and a rest, accurate relatively to the rest for every binary32 `y`.

`g = 2·log B/π` turns `y` into quarter turns: `y·log B = (π/2)·(y·g)`. For `y = M·2^(b-150)`,
`M < 2^24`, a table indexed by the biased exponent `b` gives 96 bits of `g·2^(b-150)` below `2^2`, in
units of `2^-94` (Payne and Hanek), so that 64-bit integer products give `y·g` modulo 4 within
`2^-61`. No binary32 comes within `2^-33` of a multiple of a quarter turn (`rowOK`, by
`Mathri.F32.gap_of_bounds` on two convergents per binade), so the rest keeps a relative error of
about `2^-28`. The constants are in the generated modules `RedData`.
-/
module

public import Mathri.Complex.Basic
public import Mathri.F32.PiDist
public import Mathri.Complex.Err
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Complex.Exp2

open FloatLib.Floats
open Mathri.F64 (Fin64 val)

/-! ## The table -/

/-- One binade, `b = 126 + n`, given `glo < g < ghi`: the convergents `r` bound the distance of
`M·g·2^(n-24)`, `0 < M < 2^24`, from the integers by `2^-33`, and the table's 96 bits are those of
`g·2^(n-24)·2^94`, modulo `2^96`. -/
def rowOK (glo ghi : ℚ) (hi : List (BitVec 64)) (lo : List (BitVec 32)) (n : ℕ)
    (r : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let s := F32.pow2Q ((n : ℤ) - 24)
  let W : ℤ := ((hi.getD (126 + n) 0).toNat * 2 ^ 32 + (lo.getD (126 + n) 0).toNat : ℕ)
  let N : ℤ := ⌊glo * s * 2 ^ 94⌋ / 2 ^ 96
  decide (0 < r.2.1) && decide (r.2.1 < r.2.2.2) && decide (2 ^ 24 ≤ r.2.2.2) &&
    decide (r.1 * r.2.2.2 - r.2.2.1 * r.2.1 = 1 ∨ r.1 * r.2.2.2 - r.2.2.1 * r.2.1 = -1) &&
    ((decide (1 / 2 ^ 33 ≤ r.1 - r.2.1 * (ghi * s)) && decide (r.2.2.1 - r.2.2.2 * (glo * s) ≤ 0)) ||
      (decide (1 / 2 ^ 33 ≤ r.2.1 * (glo * s) - r.1) &&
        decide (0 ≤ r.2.2.1 - r.2.2.2 * (ghi * s)))) &&
    decide (((N * 2 ^ 96 + W : ℤ) : ℚ) ≤ glo * s * 2 ^ 94) &&
    decide (ghi * s * 2 ^ 94 ≤ ((N * 2 ^ 96 + W + 1 : ℤ) : ℚ))

theorem row_spec {glo ghi : ℚ} {hi : List (BitVec 64)} {lo : List (BitVec 32)} {n : ℕ}
    {r : ℤ × ℤ × ℤ × ℤ} (h : rowOK glo ghi hi lo n r = true) {g : ℝ} (h1 : (glo : ℝ) < g)
    (h2 : g < ghi) :
    (∀ M j : ℤ, 0 < M → M < 2 ^ 24 → 1 / 2 ^ 33 ≤ |(j : ℝ) - M * (g * 2 ^ ((n : ℤ) - 24))|) ∧
      ∃ N : ℤ, (N : ℝ) * 2 ^ 96 + ((hi.getD (126 + n) 0).toNat * 2 ^ 32 +
          (lo.getD (126 + n) 0).toNat : ℕ) ≤ g * 2 ^ ((n : ℤ) - 24) * 2 ^ 94 ∧
        g * 2 ^ ((n : ℤ) - 24) * 2 ^ 94 ≤ (N : ℝ) * 2 ^ 96 + ((hi.getD (126 + n) 0).toNat * 2 ^ 32 +
          (lo.getD (126 + n) 0).toNat : ℕ) + 1 := by
  obtain ⟨p₁, q₁, p₂, q₂⟩ := r
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hq₁, hq, hq2, hdet, hsign, hw1, hw2⟩ := h
  have hs : (0 : ℝ) < 2 ^ ((n : ℤ) - 24) := by positivity
  have hsQ := F32.pow2Q_cast ((n : ℤ) - 24)
  have hlo := mul_lt_mul_of_pos_right h1 hs
  have hhi := mul_lt_mul_of_pos_right h2 hs
  constructor
  · intro M j hM0 hM
    refine F32.gap_of_bounds hlo hhi (by positivity) hq₁ hq hdet ?_ j M hM0 (hM.trans_le hq2)
    rcases hsign with ⟨a, b⟩ | ⟨a, b⟩
    · refine .inl ⟨?_, ?_⟩
      · have := (Rat.cast_le (K := ℝ)).2 a
        push_cast at this; rwa [hsQ] at this
      · have := (Rat.cast_le (K := ℝ)).2 b
        push_cast at this; rwa [hsQ] at this
    · refine .inr ⟨?_, ?_⟩
      · have := (Rat.cast_le (K := ℝ)).2 a
        push_cast at this; rwa [hsQ] at this
      · have := (Rat.cast_le (K := ℝ)).2 b
        push_cast at this; rwa [hsQ] at this
  · refine ⟨⌊glo * F32.pow2Q ((n : ℤ) - 24) * 2 ^ 94⌋ / 2 ^ 96, ?_⟩
    generalize ⌊glo * F32.pow2Q ((n : ℤ) - 24) * 2 ^ 94⌋ / 2 ^ 96 = N at hw1 hw2
    generalize (hi.getD (126 + n) 0).toNat * 2 ^ 32 + (lo.getD (126 + n) 0).toNat = W at hw1 hw2
    have a := (Rat.cast_le (K := ℝ)).2 hw1
    have b := (Rat.cast_le (K := ℝ)).2 hw2
    push_cast at a b
    rw [hsQ, show (79228162514264337593543950336 : ℝ) = 2 ^ 96 by norm_num] at a b
    have c1 := mul_lt_mul_of_pos_right hlo (show (0 : ℝ) < 2 ^ 94 by positivity)
    have c2 := mul_lt_mul_of_pos_right hhi (show (0 : ℝ) < 2 ^ 94 by positivity)
    exact ⟨a.trans c1.le, c2.le.trans b⟩

/-- `2·L/π` between rationals, from bounds of `L·2^256` and `π`. -/
theorem g_bounds {N : ℕ} {L : ℝ} {plo phi : ℚ} (hN : (0 : ℝ) < N) (h1 : (N : ℝ) ≤ L * 2 ^ 256)
    (h2 : L * 2 ^ 256 < N + 8) (hp0 : (0 : ℝ) < plo) (p1 : (plo : ℝ) < Real.pi)
    (p2 : Real.pi < phi) :
    ((2 * (N / 2 ^ 256) / phi : ℚ) : ℝ) < 2 * L / Real.pi ∧
      2 * L / Real.pi < ((2 * ((N + 8) / 2 ^ 256) / plo : ℚ) : ℝ) := by
  have hpi := Real.pi_pos
  have a1 : (N : ℝ) / 2 ^ 256 ≤ L := (div_le_iff₀ (by positivity)).2 h1
  have a2 : L < ((N : ℝ) + 8) / 2 ^ 256 := (lt_div_iff₀ (by positivity)).2 h2
  have hL : 0 < L := lt_of_lt_of_le (by positivity) a1
  push_cast
  constructor
  · exact div_lt_div₀' (by linarith only [a1]) p2 (by positivity) hpi
  · exact div_lt_div₀ (by linarith only [a2]) p1.le (by positivity) hp0

/-! ## The words -/

/-- `y·g` in units of `2^-62` quarter turns, modulo 4 quarter turns, half a quarter turn added; `w`
is the word of `|y|`. -/
def redX (hi : List (BitVec 64)) (lo : List (BitVec 32)) (w : BitVec 32) : BitVec 64 :=
  let M : BitVec 64 := ((w &&& 0x7fffff#32) + 0x800000#32).setWidth 64
  let i := (w >>> 23).toNat
  M * hi.getD (i % hi.length) 0 +
    ((M * (lo.getD (i % lo.length) 0).setWidth 64) >>> 32) + 0x2000000000000000#64

/-- The rest, in units of `2^-62` quarter turns, as a signed word. -/
def redR (X : BitVec 64) : BitVec 64 := (X &&& 0x3fffffffffffffff#64) - 0x2000000000000000#64

theorem redR_toInt (X : BitVec 64) : (redR X).toInt = (X.toNat % 2 ^ 62 : ℤ) - 2 ^ 61 := by
  have h1 : (X &&& 0x3fffffffffffffff#64).toNat = X.toNat % 2 ^ 62 := by
    rw [BitVec.toNat_and, show (0x3fffffffffffffff#64).toNat = 2 ^ 62 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  unfold redR
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, h1,
    show (0x2000000000000000#64).toNat = 2 ^ 61 from rfl]
  have : X.toNat % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by norm_num)
  rw [show ((X.toNat : ℤ) % 2 ^ 62) = ((X.toNat % 2 ^ 62 : ℕ) : ℤ) by push_cast; rfl]
  generalize X.toNat % 2 ^ 62 = m at this
  split_ifs <;> omega

theorem redK_toNat (X : BitVec 64) : (X >>> 62).toNat = X.toNat / 2 ^ 62 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem redX_toNat {hi : List (BitVec 64)} {lo : List (BitVec 32)} (hl : hi.length = 256)
    (ll : lo.length = 256) {w : BitVec 32} (hw : w.toNat < 2 ^ 31) :
    (redX hi lo w).toNat = ((w.toNat % 2 ^ 23 + 2 ^ 23) * (hi.getD (w.toNat / 2 ^ 23) 0).toNat +
      (w.toNat % 2 ^ 23 + 2 ^ 23) * (lo.getD (w.toNat / 2 ^ 23) 0).toNat / 2 ^ 32 + 2 ^ 61) %
        2 ^ 64 := by
  have h1 : ((w &&& 0x7fffff#32) + 0x800000#32).toNat = w.toNat % 2 ^ 23 + 2 ^ 23 := by
    rw [BitVec.toNat_add, BitVec.toNat_and, show (0x7fffff#32).toNat = 2 ^ 23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x800000#32).toNat = 2 ^ 23 from rfl]
    omega
  have h2 : (w >>> 23).toNat = w.toNat / 2 ^ 23 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h3 : w.toNat / 2 ^ 23 % 256 = w.toNat / 2 ^ 23 := by omega
  have hM : w.toNat % 2 ^ 23 + 2 ^ 23 < 2 ^ 24 := by omega
  unfold redX
  simp only [h2, hl, ll, h3]
  generalize hi.getD (w.toNat / 2 ^ 23) 0 = H
  have hL := (lo.getD (w.toNat / 2 ^ 23) 0).isLt
  generalize lo.getD (w.toNat / 2 ^ 23) 0 = L at hL
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h1,
    Nat.shiftRight_eq_div_pow, show (0x2000000000000000#64).toNat = 2 ^ 61 from rfl]
  generalize w.toNat % 2 ^ 23 + 2 ^ 23 = M at hM
  have hML : M * L.toNat < 2 ^ 64 := by
    calc M * L.toNat ≤ 2 ^ 24 * 2 ^ 32 := Nat.mul_le_mul hM.le hL.le
      _ < 2 ^ 64 := by norm_num
  rw [Nat.mod_eq_of_lt (show M < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hML]
  generalize M * H.toNat = A
  generalize M * L.toNat / 2 ^ 32 = C
  omega

/-- The integers of the reduction: with `β·2^94` known to a unit modulo `2^96`, `M·β` is `R·2^-62`
away from an integer of quadrant `X' / 2^62`, within `2^-61`. -/
theorem red_int {M H L X : ℕ} {N : ℤ} {β : ℝ} (hM : M < 2 ^ 24)
    (h1 : (N : ℝ) * 2 ^ 96 + (H * 2 ^ 32 + L : ℕ) ≤ β * 2 ^ 94)
    (h2 : β * 2 ^ 94 ≤ (N : ℝ) * 2 ^ 96 + (H * 2 ^ 32 + L : ℕ) + 1)
    (hX : X = (M * H + M * L / 2 ^ 32 + 2 ^ 61) % 2 ^ 64) :
    ∃ j : ℤ, j % 4 = X / 2 ^ 62 ∧
      |M * β - j - (((X % 2 ^ 62 : ℤ) - 2 ^ 61 : ℤ) : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 61 := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, M * H + M * L / 2 ^ 32 + 2 ^ 61 = X + 2 ^ 64 * t :=
    ⟨(M * H + M * L / 2 ^ 32 + 2 ^ 61) / 2 ^ 64, by rw [hX]; exact (Nat.mod_add_div _ _).symm⟩
  have hXl : X < 2 ^ 64 := by rw [hX]; exact Nat.mod_lt _ (by norm_num)
  refine ⟨4 * (M * N + t) + X / 2 ^ 62, by omega, ?_⟩
  -- the quotient of the low product, and its rest
  have hq := Nat.div_add_mod (M * L) (2 ^ 32)
  have hr := Nat.mod_lt (M * L) (show 0 < 2 ^ 32 by norm_num)
  have hx := Nat.div_add_mod X (2 ^ 62)
  have hz : ((X : ℤ) % 2 ^ 62 : ℤ) = ((X % 2 ^ 62 : ℕ) : ℤ) := by push_cast; rfl
  have hz' : ((X : ℤ) / 2 ^ 62 : ℤ) = ((X / 2 ^ 62 : ℕ) : ℤ) := by push_cast; rfl
  rw [hz, hz']
  generalize M * L / 2 ^ 32 = Q at *
  generalize M * L % 2 ^ 32 = R at *
  generalize X / 2 ^ 62 = K at *
  generalize X % 2 ^ 62 = S at *
  have hqR : (2 : ℝ) ^ 32 * Q + R = M * L := by exact_mod_cast hq
  have hrR : (R : ℝ) < 2 ^ 32 := by exact_mod_cast hr
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hxR : (2 : ℝ) ^ 62 * K + S = X := by exact_mod_cast hx
  have htR : (M : ℝ) * H + Q + 2 ^ 61 = X + 2 ^ 64 * t := by exact_mod_cast ht
  have hMR : (M : ℝ) < 2 ^ 24 := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have e1 := mul_le_mul_of_nonneg_left h1 hM0
  have e2 := mul_le_mul_of_nonneg_left h2 hM0
  push_cast at e1 e2 ⊢
  have key : (M * β - (4 * (M * N + t) + K) - (S - 2305843009213693952) / 2 ^ 62) * 2 ^ 94 =
      M * (β * 2 ^ 94) - M * (N * 2 ^ 96 + (H * 2 ^ 32 + L)) + R := by
    linear_combination (2 : ℝ) ^ 32 * htR - hqR - (2 : ℝ) ^ 32 * hxR
  have e2' : (M : ℝ) * (β * 2 ^ 94) ≤ M * (N * 2 ^ 96 + (H * 2 ^ 32 + L)) + 2 ^ 24 := by
    rw [show (4294967296 : ℝ) = 2 ^ 32 by norm_num] at e2
    linarith only [e2, hMR]
  rw [show (4294967296 : ℝ) = 2 ^ 32 by norm_num] at e1
  have hpos : (0 : ℝ) < 2 ^ 94 := by positivity
  have hf : (1 / 2 ^ 61 : ℝ) * 2 ^ 94 = 2 ^ 33 := by norm_num
  have hn : (2 : ℝ) ^ 24 + 2 ^ 32 ≤ 2 ^ 33 ∧ (0 : ℝ) ≤ 2 ^ 33 := by norm_num
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ hpos
    rw [key, neg_mul, hf]; linarith only [e1, hR0, hn.2]
  · refine le_of_mul_le_mul_right ?_ hpos
    rw [key, hf]; linarith only [e2', hrR, hn.1]

/-! ## The value -/

/-- What the reduction of `y` promises: `p`, in half turns, and the quadrant `k`: `y·g/2` is
`j/2 + ρ` with `j ≡ k (mod 4)`, and `p` is `ρ`, relatively within `(5/4)·2^-28`. -/
def RedOK (g : ℝ) (y : ℝ) (p : Binary64) (k : ℕ) : Prop :=
  Fin64 p ∧ ∃ j : ℤ, j % 4 = k ∧
    (1 / 2 ^ 160 ≤ |(y * g - j) / 2| ∧ |(y * g - j) / 2| ≤ 3 / 8) ∧
    |val p - (y * g - j) / 2| ≤ 5 / 4 / 2 ^ 28 * |(y * g - j) / 2| ∧
    |val p - (y * g - j) / 2| ≤ 1 / 2 ^ 50

/-- `|y|` of a normal word: `M·2^(b-150)`. -/
theorem abs_val_normal {y : Binary32} (hy : F32.Fin32 y)
    (hb : 126 * 2 ^ 23 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31) :
    |F32.val y| = ((ExecFloat.Binary.toNatBits y % 2 ^ 31 % 2 ^ 23 + 2 ^ 23 : ℕ) : ℝ) *
      2 ^ (((ExecFloat.Binary.toNatBits y % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) - 150) := by
  rw [F32.abs_val_word hy (by omega)]
  unfold F32.wordAbs32
  rw [Nat.add_comm (2 ^ 23)]

/-- A finite nonzero binary32 is at least `2^-149` in magnitude. -/
theorem abs_ge_sub {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := by
  obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx
  have hm : m ≠ 0 := by rintro rfl; exact h0 (by rw [hv]; simp)
  rw [hv, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity)]
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  exact h2.trans (le_mul_of_one_le_left (by positivity) h1)

/-- The normal range, from bounds the numerals can meet. -/
theorem nml_of {v : ℝ} (h1 : 1 / 2 ^ 250 ≤ |v|) (h2 : |v| ≤ 2 ^ 250) : Nml v := by
  constructor
  · refine le_trans ?_ h1
    rw [show (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine h2.trans ?_
    rw [show (2 : ℝ) ^ 250 = 2 ^ (250 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem Nml.low {v : ℝ} (h : Nml v) : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h.1

/-- `2^-63`. -/
def wM63 : Nat := 0x3c00000000000000

theorem wM63_spec : Fin64 (F64.d64 wM63) ∧ val (F64.d64 wM63) = 1 / 2 ^ 63 := by
  have := F64.of_decodes (w := wM63) (q := 1 / 2 ^ 63) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- From `1/2` up: the reduction by the table. -/
theorem red_big {hi : List (BitVec 64)} {lo : List (BitVec 32)} {rows : List (ℤ × ℤ × ℤ × ℤ)}
    {glo ghi : ℚ} {g : ℝ} (hl : hi.length = 256) (ll : lo.length = 256)
    (hrows : (List.range 129).all (fun n => rowOK glo ghi hi lo n (rows.getD n (0, 0, 0, 0))) = true)
    (hg : (glo : ℝ) < g ∧ g < ghi) {y : Binary32} (hy : F32.Fin32 y) {w : BitVec 32}
    (hw : w.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31) (hb : ¬ w.toNat < 0x3f000000) :
    RedOK g |F32.val y| (F64.cvt64F (redR (redX hi lo w)) * F64.d64 wM63)
      (redX hi lo w >>> 62).toNat := by
  have hfin := F32.word_fin hy
  rw [← hw] at hfin
  have hyv := abs_val_normal hy (by omega)
  rw [← hw] at hyv
  obtain ⟨n, hn⟩ : ∃ n, w.toNat / 2 ^ 23 = 126 + n := ⟨w.toNat / 2 ^ 23 - 126, by omega⟩
  have hn129 : n < 129 := by omega
  obtain ⟨hdist, N, a1, a2⟩ := row_spec (List.all_eq_true.1 hrows n (List.mem_range.2 hn129)) hg.1 hg.2
  have hX := redX_toNat hl ll (w := w) (by omega)
  have hK := redK_toNat (redX hi lo w)
  have hR := redR_toInt (redX hi lo w)
  have hcv := F64.cvt64_spec (redR (redX hi lo w))
  generalize redX hi lo w = X at hX hK hR hcv ⊢
  rw [hn] at hX hyv
  have hM : w.toNat % 2 ^ 23 + 2 ^ 23 < 2 ^ 24 := by omega
  have hM0 : 0 < w.toNat % 2 ^ 23 + 2 ^ 23 := by omega
  generalize w.toNat % 2 ^ 23 + 2 ^ 23 = M at hX hyv hM hM0
  obtain ⟨j, hj, hjv⟩ := red_int hM a1 a2 hX
  have hd := hdist M j (by exact_mod_cast hM0) (by exact_mod_cast hM)
  rw [← hR] at hjv
  have hRb : |((redR X).toInt : ℝ)| ≤ 2 ^ 61 := by
    have : |(redR X).toInt| ≤ 2 ^ 61 := by
      rw [hR, abs_le]
      have h1 := Int.emod_nonneg (X.toNat : ℤ) (show (2 ^ 62 : ℤ) ≠ 0 by norm_num)
      have h2 := Int.emod_lt_of_pos (X.toNat : ℤ) (show (0 : ℤ) < 2 ^ 62 by norm_num)
      constructor <;> omega
    exact_mod_cast this
  generalize (redR X).toInt = R at hjv hcv hRb
  have hyg : |F32.val y| * g = M * (g * 2 ^ ((n : ℤ) - 24)) := by
    rw [hyv, show (((126 + n : ℕ) : ℤ) - 150) = (n : ℤ) - 24 by push_cast; ring]
    ring
  have hd' : 1 / 2 ^ 33 ≤ |(M : ℝ) * (g * 2 ^ ((n : ℤ) - 24)) - j| := by
    rw [abs_sub_comm]; exact_mod_cast hd
  rw [← hyg] at hjv hd'
  have hR0 : R ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_div, sub_zero] at hjv
    have := hd'.trans hjv
    norm_num at this
  have hR1 : (1 : ℝ) ≤ |(R : ℝ)| := by exact_mod_cast Int.one_le_abs hR0
  have r1 : Rel (F64.cvt64F (redR X)) R (2 ^ (-53 : ℤ)) :=
    .of_rn hcv (.inr (Nml.low (nml_of (le_trans (by norm_num) hR1)
      (hRb.trans (by norm_num)))))
  have r2 : Rel (F64.cvt64F (redR X) * F64.d64 wM63) ((R : ℝ) * (1 / 2 ^ 63)) (1 / 2 ^ 51) := by
    refine r1.mul (by simpa [wM63_spec.2] using Rel.exact wM63_spec.1) (by positivity)
      (by norm_num) (.inr (nml_of ?_ ?_)) (by norm_num)
    · rw [abs_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hR1 (abs_nonneg _))
      norm_num
    · rw [abs_mul]
      refine le_trans (mul_le_mul_of_nonneg_right hRb (abs_nonneg _)) ?_
      norm_num
  rw [show (X.toNat : ℤ) / 2 ^ 62 = ((X.toNat / 2 ^ 62 : ℕ) : ℤ) by push_cast; rfl, ← hK] at hj
  refine ⟨r2.1, j, by exact_mod_cast hj, ?_⟩
  have h2 := r2.2
  generalize val (F64.cvt64F (redR X) * F64.d64 wM63) = P at h2
  generalize |F32.val y| * g = A at hjv hd'
  -- `ρ`, and `R/2^63` within `2^-62` of it
  have hs : |(R : ℝ) * (1 / 2 ^ 63) - (A - j) / 2| ≤ 1 / 2 ^ 62 := by
    rw [show (R : ℝ) * (1 / 2 ^ 63) - (A - j) / 2 = -((A - j - R / 2 ^ 62) / 2) by ring, abs_neg,
      abs_div, abs_two]
    have : (1 : ℝ) / 2 ^ 62 = 1 / 2 ^ 61 / 2 := by norm_num
    rw [this]; linarith only [hjv]
  have hρ : 1 / 2 ^ 34 ≤ |(A - j) / 2| := by
    rw [abs_div, abs_two, show (1 : ℝ) / 2 ^ 34 = 1 / 2 ^ 33 / 2 by norm_num]
    linarith only [hd']
  have hRq : |(R : ℝ) * (1 / 2 ^ 63)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 63 by positivity)]
    refine (mul_le_mul_of_nonneg_right hRb (by positivity)).trans (by norm_num)
  generalize (A - j) / 2 = ρ at hs hρ ⊢
  generalize (R : ℝ) * (1 / 2 ^ 63) = q at hs hRq h2
  have t1 := abs_sub_le P q ρ
  have t2 := abs_sub_abs_le_abs_sub q ρ
  have t3 := abs_sub_abs_le_abs_sub ρ q
  rw [abs_sub_comm ρ q] at t3
  norm_num at hs hρ hRq h2 ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [hρ]
  · linarith only [t3, hs, hRq]
  · linarith only [t1, t2, h2, hs, hρ]
  · linarith only [t1, h2, hs, hRq]

/-- The constant `g/2` of the small arguments: the word `cw`, of value `cq`. -/
def cOK (glo ghi : ℚ) (cw : ℕ) (cq : ℚ) : Bool :=
  F64.decodes cw cq && decide (7 / 16 ≤ glo) && decide (ghi ≤ 3 / 2) &&
    decide (ghi / 2 - cq ≤ 1 / 2 ^ 53) && decide (cq - glo / 2 ≤ 1 / 2 ^ 53)

/-- Below `1/2`: a product. -/
theorem red_small {glo ghi : ℚ} {g : ℝ} {cw : ℕ} {cq : ℚ} (hc : cOK glo ghi cw cq = true)
    (hg : (glo : ℝ) < g ∧ g < ghi) {y : Binary32} (hy : F32.Fin32 y) (h0 : F32.val y ≠ 0)
    (hs : ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x3f000000) :
    RedOK g |F32.val y| (F64.extF (ExecFloat.Binary.abs y) * F64.d64 cw) 0 := by
  simp only [cOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  obtain ⟨hd, c1, c2, c3, c4⟩ := hc
  obtain ⟨cf, cv⟩ := F64.of_decodes hd
  have hay := F64.ext_spec (F32.abs_fin hy)
  rw [F32.val_abs hy] at hay
  have hlow := abs_ge_sub hy h0
  have hhigh : |F32.val y| < 1 / 2 := by
    by_cases hn : ExecFloat.Binary.toNatBits y % 2 ^ 31 < 2 ^ 23
    · exact (F32.abs_val_lt_of_word32 hn).trans (by norm_num)
    · rw [F32.abs_val_word hy (not_lt.1 hn)]
      refine (F32.wordAbs32_lt hs).trans_eq ?_
      unfold F32.wordAbs32; norm_num
  have d1 : (7 / 16 : ℝ) ≤ glo := by
    have := (Rat.cast_le (K := ℝ)).2 c1
    push_cast at this; exact this
  have d2 : (ghi : ℝ) ≤ 3 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 c2
    push_cast at this; linarith only [this]
  have d3 : (ghi : ℝ) / 2 - cq ≤ 1 / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 c3
    push_cast at this; linarith only [this]
  have d4 : (cq : ℝ) - glo / 2 ≤ 1 / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 c4
    push_cast at this; linarith only [this]
  have rc : Rel (F64.d64 cw) (g / 2) (1 / 2 ^ 50) := by
    refine ⟨cf, ?_⟩
    rw [cv, abs_of_pos (show 0 < g / 2 by linarith only [d1, hg.1]), abs_le]
    norm_num at *
    constructor <;> linarith only [d1, d2, d3, d4, hg.1, hg.2]
  have ry : Rel (F64.extF (ExecFloat.Binary.abs y)) |F32.val y| 0 := by
    have := Rel.exact hay.1
    rwa [hay.2] at this
  have ha0 := abs_nonneg (F32.val y)
  generalize |F32.val y| = a at *
  have hg0 : 7 / 32 ≤ g / 2 := by linarith only [d1, hg.1]
  have hg1 : g / 2 ≤ 3 / 4 := by linarith only [d2, hg.2]
  have hlow' : (2 : ℝ) ^ (-149 : ℤ) ≤ a := hlow
  have e1 := mul_le_mul hlow' hg0 (by norm_num) ha0
  have e2 := mul_le_mul hhigh.le hg1 (by linarith only [hg0]) (by norm_num)
  have hp : 0 ≤ a * (g / 2) := mul_nonneg ha0 (by linarith only [hg0])
  have r := ry.mul rc le_rfl (by norm_num) (.inr (nml_of (by
      rw [abs_of_nonneg hp]; exact le_trans (by norm_num) e1) (by
      rw [abs_of_nonneg hp]; exact e2.trans (by norm_num))))
    (show _ ≤ (1 : ℝ) / 2 ^ 49 by norm_num)
  refine ⟨r.1, 0, by norm_num, ?_⟩
  have h2 := r.2
  rw [Int.cast_zero, sub_zero, show a * g / 2 = a * (g / 2) by ring]
  generalize val (F64.extF (ExecFloat.Binary.abs y) * F64.d64 cw) = P at *
  generalize a * (g / 2) = ρ at *
  rw [abs_of_nonneg hp] at h2 ⊢
  norm_num at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [e1]
  · linarith only [e2]
  · linarith only [h2, hp]
  · linarith only [h2, e2]

end Mathri.Complex.Exp2
