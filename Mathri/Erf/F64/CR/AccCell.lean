/-
The cell path of the accurate path of the binary64 `erf_cr` (`Mathri.Erf.eaCell`), on the word `w`
of `x` with `1/16 ≤ |x| < 95/16`:

* `ea_word_cell`: `|x| = i/16 + Zt/2^68` for `i = eaI w ∈ [1, 94]`, `Zt = eaZ w < 2^64`;
* `eaY_err`: `Y = eaY D w` is within `31/15` of `erf |x|·2^126`;
* `eaCell_spec`: a nonzero result `n` is the cell of `erf |x|`, `g54 n < erf |x| < g54 (n + 1)`;
* `eaCell_ne`: the result is nonzero when `erf |x|` is farther than `erf |x|/2^119` from the grid.

`dec_cell` and `dec_ok` are the decision on `Y mod 2^s` for any `Y` near a real `y`.
-/
module

public import Mathri.Erf.F64.CR.AccPoly
public import Mathri.F64.CellRound
public import Mathri.F64.EndsZ
public import FloatLib.Numerics.Enclosure.Special.Erf

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 FloatLib.Numerics FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The decision -/

/-- A decided `Y` puts any real within `E < e` of it strictly inside its cell of width `2^s`. -/
theorem dec_cell {Y s e : ℕ} {y E : ℝ} (hY : |(Y : ℝ) - y| ≤ E) (hE : E < e)
    (hd : eaDec Y s e = true) :
    ((Y / 2 ^ s : ℕ) : ℝ) * 2 ^ s < y ∧ y < ((Y / 2 ^ s : ℕ) + 1 : ℝ) * 2 ^ s := by
  simp only [eaDec, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨h1, h2⟩ := hd
  have hdm : Y = Y / 2 ^ s * 2 ^ s + Y % 2 ^ s := (Nat.div_add_mod' Y (2 ^ s)).symm
  have r1 : ((e : ℕ) : ℝ) + 1 ≤ ((Y % 2 ^ s : ℕ) : ℝ) := by exact_mod_cast h1
  have r2 : ((Y % 2 ^ s : ℕ) : ℝ) + e + 1 ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast h2
  have hYr : (Y : ℝ) = ((Y / 2 ^ s : ℕ) : ℝ) * 2 ^ s + ((Y % 2 ^ s : ℕ) : ℝ) := by
    conv_lhs => rw [hdm]
    push_cast; ring
  push_cast at r2
  obtain ⟨a1, a2⟩ := abs_le.1 hY
  constructor <;> nlinarith only [a1, a2, r1, r2, hYr, hE]

/-- `Y` is decided when the real `y` within `E` of it is more than `e + E` from both ends of its
cell. -/
theorem dec_ok {Y s e : ℕ} {y E : ℝ} (hY : |(Y : ℝ) - y| ≤ E)
    (h0 : (e : ℝ) + E < |y - ((Y / 2 ^ s : ℕ) : ℝ) * 2 ^ s|)
    (h1 : (e : ℝ) + E < |y - ((Y / 2 ^ s : ℕ) + 1 : ℝ) * 2 ^ s|) : eaDec Y s e = true := by
  have hdm : Y = Y / 2 ^ s * 2 ^ s + Y % 2 ^ s := (Nat.div_add_mod' Y (2 ^ s)).symm
  have hYr : (Y : ℝ) = ((Y / 2 ^ s : ℕ) : ℝ) * 2 ^ s + ((Y % 2 ^ s : ℕ) : ℝ) := by
    conv_lhs => rw [hdm]
    push_cast; ring
  have hlt : Y % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
  have hlt' : ((Y % 2 ^ s : ℕ) : ℝ) < 2 ^ s := by exact_mod_cast hlt
  obtain ⟨a1, a2⟩ := abs_le.1 hY
  simp only [eaDec, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · by_contra hc
    have hc' : ((Y % 2 ^ s : ℕ) : ℝ) ≤ e := by exact_mod_cast not_lt.1 hc
    have : |y - ((Y / 2 ^ s : ℕ) : ℝ) * 2 ^ s| ≤ e + E := by
      have r0 : (0 : ℝ) ≤ ((Y % 2 ^ s : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith only [a1, a2, hYr, hc', r0]
    linarith only [this, h0]
  · by_contra hc
    have hc' : (2 ^ s : ℝ) ≤ ((Y % 2 ^ s : ℕ) : ℝ) + e := by
      have : 2 ^ s ≤ Y % 2 ^ s + e := not_lt.1 hc
      exact_mod_cast this
    have : |y - ((Y / 2 ^ s : ℕ) + 1 : ℝ) * 2 ^ s| ≤ e + E := by
      rw [abs_le]; constructor <;> nlinarith only [a1, a2, hYr, hc', hlt']
    linarith only [this, h1]

/-! ## The word -/

/-- The magnitude of `x` from its word. -/
theorem ea_abs {x : Binary64} (fx : Fin64 x) :
    |val x| = (eaM (ExecFloat.Binary.toNatBits x) : ℝ) *
      2 ^ ((eaK (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) := by
  rw [abs_val_word fx]
  set w := ExecFloat.Binary.toNatBits x
  unfold wordVal eaM eaK eaE
  have h1 : w % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 := by omega
  by_cases h : w % 2 ^ 63 < 2 ^ 52
  · have hE : w % 2 ^ 63 / 2 ^ 52 = 0 := by omega
    simp only [h, hE, ↓reduceIte, Nat.add_zero]
    rw [show w % 2 ^ 63 = w % 2 ^ 52 by omega]
    norm_num
  · have hE : w % 2 ^ 63 / 2 ^ 52 ≠ 0 := by omega
    simp only [h, hE, ↓reduceIte]
    unfold wordAbs
    rw [h1, Nat.add_comm]

set_option maxRecDepth 4000 in
/-- The cell `i` and `Zt` of `1/16 ≤ |x| < 95/16`, in naturals. -/
theorem cell_nat {w : ℕ} (h1 : 0x3fb0000000000000 ≤ w % 2 ^ 63)
    (h2 : w % 2 ^ 63 < 0x4017c00000000000) :
    1 ≤ eaI w ∧ eaI w ≤ 94 ∧ eaZ w < 2 ^ 64 ∧ 1019 ≤ eaE w ∧ eaE w ≤ 1025 ∧
      eaM w * 2 ^ (eaE w - 1007) = eaI w * 2 ^ 64 + eaZ w := by
  have hE1 : 1019 ≤ eaE w := by unfold eaE; omega
  have hE2 : eaE w ≤ 1025 := by unfold eaE; omega
  have hM : eaM w = w % 2 ^ 52 + 2 ^ 52 := by
    unfold eaM; simp only [show eaE w ≠ 0 by omega, ↓reduceIte]
  have hF : eaE w < 1025 ∨ w % 2 ^ 52 < 0x7c00000000000 := by unfold eaE; omega
  unfold eaI eaZ
  rw [hM]
  generalize hf : w % 2 ^ 52 = f at hF
  have hf2 : f < 2 ^ 52 := by omega
  generalize eaE w = E at hE1 hE2 hF ⊢
  refine ⟨?_, ?_, Nat.mod_lt _ (by norm_num), hE1, hE2, ?_⟩ <;>
    interval_cases E <;> simp only [Nat.reduceSub, Nat.reducePow] at hF ⊢ <;> omega

/-- **The word of `1/16 ≤ |x| < 95/16`**: `|x| = i/16 + Zt/2^68`. -/
theorem ea_word_cell {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4017c00000000000) :
    1 ≤ eaI (ExecFloat.Binary.toNatBits x) ∧ eaI (ExecFloat.Binary.toNatBits x) ≤ 94 ∧
      eaZ (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      |val x| = (eaI (ExecFloat.Binary.toNatBits x) : ℝ) / 16 +
        (eaZ (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 68 := by
  obtain ⟨i1, i2, z1, e1, e2, he⟩ := cell_nat h1 h2
  refine ⟨i1, i2, z1, ?_⟩
  rw [ea_abs fx]
  set w := ExecFloat.Binary.toNatBits x
  have hK : eaK w = eaE w := by unfold eaK; simp only [show eaE w ≠ 0 by omega, ↓reduceIte]
  rw [hK]
  have hr : ((eaM w * 2 ^ (eaE w - 1007) : ℕ) : ℝ) = ((eaI w * 2 ^ 64 + eaZ w : ℕ) : ℝ) := by rw [he]
  push_cast at hr
  have hz : (2 : ℝ) ^ ((eaE w : ℤ) - 1075) = 2 ^ (eaE w - 1007) / 2 ^ 68 := by
    rw [show ((eaE w : ℤ) - 1075) = ((eaE w - 1007 : ℕ) : ℤ) - 68 by push_cast [Nat.cast_sub (by omega : 1007 ≤ eaE w)]; ring,
      zpow_sub₀ (by norm_num), zpow_natCast]
    norm_num
  rw [hz, ← mul_div_assoc, hr]
  ring

/-! ## The cells -/

/-- The data's cells are checked: the cell `i` of `D` is an `ACell64` of index `i` that passes. -/
def EACellsOK (D : EA64Data) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 94 → ∃ e : ACell64, e.ok = true ∧ e.i = i ∧ D.A.getD i [] = e.A

/-- `erf (1/16) > 0.07`. -/
theorem erf_sixteenth : (7 / 100 : ℝ) < erf (1 / 16) := by
  have h := ((Enclosure.converges_erf (1 / 16)).contains 20).1
  have hd : (7 / 100 : ℚ) < (Enclosure.erf (1 / 16) 20).lo := by decide +kernel
  have : ((7 / 100 : ℚ) : ℝ) < (Enclosure.erf (1 / 16) 20).lo := by exact_mod_cast hd
  push_cast at this h
  linarith only [this, h]

/-- **`Y` near `erf |x|·2^126`**, and its bounds. -/
theorem eaY_err {D : EA64Data} (hD : EACellsOK D) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4017c00000000000) :
    |(eaY D (ExecFloat.Binary.toNatBits x) : ℝ) - erf |val x| * 2 ^ 126| ≤ 31 / 15 ∧
      7 / 100 * 2 ^ 126 < erf |val x| * 2 ^ 126 ∧ erf |val x| * 2 ^ 126 < 2 ^ 126 := by
  obtain ⟨i1, i2, z1, ha⟩ := ea_word_cell fx h1 h2
  set w := ExecFloat.Binary.toNatBits x
  obtain ⟨e, hok, hi, hA⟩ := hD (eaI w) i1 i2
  have hokH : horOK e.A = true := by
    simp only [ACell64.ok, Bool.and_eq_true] at hok; exact hok.2
  set Zt := eaZ w
  have hv0 : (0 : ℝ) ≤ (Zt : ℝ) / 2 ^ 68 := by positivity
  have hv1 : (Zt : ℝ) / 2 ^ 68 ≤ 1 / 16 := by
    rw [div_le_iff₀ (by norm_num)]
    have : (Zt : ℝ) < 2 ^ 64 := by exact_mod_cast z1
    linarith only [this]
  have hc := ACell64.ok_spec hok hv0 hv1
  rw [hi, ← ha] at hc
  have hh := hS_err z1 e.A
  have a16 : (1 : ℝ) / 16 ≤ |val x| := by
    rw [ha]; have : (1 : ℝ) ≤ eaI w := by exact_mod_cast i1
    linarith only [this, hv0]
  have elo : 7 / 100 < erf |val x| :=
    erf_sixteenth.trans_le (strictMono_erf.monotone a16)
  have ehi := erf_lt_one |val x|
  have hS0 : 0 ≤ hS Zt e.A := by
    have : (0 : ℝ) ≤ (hS Zt e.A : ℝ) := by
      obtain ⟨b1, -⟩ := abs_le.1 hh
      obtain ⟨c1, -⟩ := abs_le.1 hc
      nlinarith only [b1, c1, elo]
    exact_mod_cast this
  have hY : (eaY D w : ℤ) = hS Zt e.A := by
    unfold eaY eaCo
    rw [hA, eaHor_eq z1 e.A hokH]
    exact hS_mod z1 hokH hS0
  have hY' : (eaY D w : ℝ) = (hS Zt e.A : ℝ) := by exact_mod_cast hY
  refine ⟨?_, by linarith only [elo], by linarith only [ehi]⟩
  rw [hY']
  calc _ = |((hS Zt e.A : ℝ) - pvZ e.A ((Zt : ℝ) / 2 ^ 68)) +
        (pvZ e.A ((Zt : ℝ) / 2 ^ 68) - erf |val x| * 2 ^ 126)| := by ring_nf
    _ ≤ 16 / 15 + 1 := (abs_add_le _ _).trans (add_le_add hh hc)
    _ = 31 / 15 := by norm_num

/-- `q` and the cell of `Y`, for `2^122 ≤ Y`. -/
private theorem q_bounds {Y : ℕ} (h : 2 ^ 122 ≤ Y) :
    2 ^ (122 + eaQ Y) ≤ Y ∧ (eaQ Y < 3 → Y < 2 ^ (123 + eaQ Y)) ∧ eaQ Y ≤ 3 := by
  unfold eaQ
  split_ifs <;> simp only [Nat.reduceAdd, Nat.add_zero, Nat.zero_add] <;> omega

/-- The cell of `Y/2^s` on the grid: `g54 ((1018 + q)·2^53 + b) = b·2^s/2^126` for
`b ∈ [2^53, 2^54]`, `s = 69 + q`. -/
private theorem g54_cell {q b : ℕ} (h1 : 2 ^ 53 ≤ b) (h2 : b ≤ 2 ^ 54) :
    g54 ((1018 + q) * 2 ^ 53 + b) = (b : ℝ) * 2 ^ (69 + q) / 2 ^ 126 := by
  have e : (1018 + q) * 2 ^ 53 + b = (1019 + q) * 2 ^ 53 + (b - 2 ^ 53) := by omega
  rw [e, g54_pt (by omega) h1 h2]
  rw [show (((1019 + q : ℕ) : ℤ) - 1076) = ((69 + q : ℕ) : ℤ) - 126 by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_natCast]
  ring

/-- **The cell path**: a nonzero result is the cell of `erf |x|`. -/
theorem eaCell_spec {D : EA64Data} (hD : EACellsOK D) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4017c00000000000)
    (hn : eaCell D (ExecFloat.Binary.toNatBits x) ≠ 0) :
    g54 (eaCell D (ExecFloat.Binary.toNatBits x)) < erf |val x| ∧
      erf |val x| < g54 (eaCell D (ExecFloat.Binary.toNatBits x) + 1) := by
  obtain ⟨hY, elo, ehi⟩ := eaY_err hD fx h1 h2
  set w := ExecFloat.Binary.toNatBits x
  set Y := eaY D w
  set q := eaQ Y
  have hcell : eaCell D w =
      if eaDec Y (69 + q) 3 = true then (1018 + q) * 2 ^ 53 + Y / 2 ^ (69 + q) else 0 := rfl
  have hdec : eaDec Y (69 + q) 3 = true := by
    by_contra hc
    apply hn
    rw [hcell]
    simp only [hc, ↓reduceIte]
  have hN : eaCell D w = (1018 + q) * 2 ^ 53 + Y / 2 ^ (69 + q) := by
    rw [hcell]; simp only [hdec, ↓reduceIte]
  obtain ⟨c1, c2⟩ := dec_cell hY (by norm_num) hdec
  obtain ⟨a1, a2⟩ := abs_le.1 hY
  have hY122 : 2 ^ 122 ≤ Y := by
    have : (2 : ℝ) ^ 122 ≤ Y := by linarith only [a1, elo]
    exact_mod_cast this
  obtain ⟨q1, q2, q3⟩ := q_bounds hY122
  set b := Y / 2 ^ (69 + q)
  have hb1 : 2 ^ 53 ≤ b := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← Nat.pow_add]
    calc 2 ^ (53 + (69 + q)) = 2 ^ (122 + q) := by ring_nf
      _ ≤ Y := q1
  have hb2 : b + 1 ≤ 2 ^ 54 := by
    have : (b : ℝ) * 2 ^ (69 + q) < 2 ^ 126 := by linarith only [c1, ehi]
    have : b * 2 ^ (69 + q) < 2 ^ 126 := by exact_mod_cast this
    have e : 2 ^ 126 = 2 ^ 54 * 2 ^ (69 + q) * 2 ^ (3 - q) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [e] at this
    have h3 : b * 2 ^ (69 + q) < 2 ^ 54 * 2 ^ (69 + q) * 2 ^ (3 - q) := this
    have hq : q < 3 ∨ q = 3 := by omega
    rcases hq with hq | hq
    · have := q2 hq
      have : b < 2 ^ 54 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
        calc Y < 2 ^ (123 + q) := this
          _ = 2 ^ (54 + (69 + q)) := by ring_nf
      omega
    · rw [hq] at h3
      have : b < 2 ^ 54 := by
        have h4 := h3; simp only [Nat.sub_self, pow_zero, mul_one] at h4
        exact Nat.lt_of_mul_lt_mul_right h4
      omega
  rw [hN, g54_cell hb1 (by omega), show (1018 + q) * 2 ^ 53 + b + 1 = (1018 + q) * 2 ^ 53 + (b + 1) by ring,
    g54_cell (by omega) hb2]
  constructor
  · rw [div_lt_iff₀ (by norm_num)]; exact c1
  · rw [lt_div_iff₀ (by norm_num)]; push_cast; exact c2

/-- **The cell path decides**, when `erf |x|` is farther than `erf |x|/2^119` from the grid. -/
theorem eaCell_ne {D : EA64Data} (hD : EACellsOK D) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4017c00000000000)
    (hT : ∀ n : ℕ, erf |val x| / 2 ^ 119 < abs (g54 n - erf |val x|)) :
    eaCell D (ExecFloat.Binary.toNatBits x) ≠ 0 := by
  obtain ⟨hY, elo, ehi⟩ := eaY_err hD fx h1 h2
  set w := ExecFloat.Binary.toNatBits x
  set Y := eaY D w
  set q := eaQ Y
  obtain ⟨a1, a2⟩ := abs_le.1 hY
  have hY122 : 2 ^ 122 ≤ Y := by
    have : (2 : ℝ) ^ 122 ≤ Y := by linarith only [a1, elo]
    exact_mod_cast this
  obtain ⟨q1, q2, q3⟩ := q_bounds hY122
  set b := Y / 2 ^ (69 + q)
  have hb1 : 2 ^ 53 ≤ b := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← Nat.pow_add]
    calc 2 ^ (53 + (69 + q)) = 2 ^ (122 + q) := by ring_nf
      _ ≤ Y := q1
  -- the grid points around `Y`
  have far : ∀ c : ℕ, 2 ^ 53 ≤ c → c ≤ 2 ^ 54 →
      (3 : ℝ) + 31 / 15 < |erf |val x| * 2 ^ 126 - (c : ℝ) * 2 ^ (69 + q)| := by
    intro c hc1 hc2
    have h := hT ((1018 + q) * 2 ^ 53 + c)
    rw [g54_cell hc1 hc2] at h
    have e : erf |val x| * 2 ^ 126 - (c : ℝ) * 2 ^ (69 + q) =
        -(((c : ℝ) * 2 ^ (69 + q) / 2 ^ 126 - erf |val x|) * 2 ^ 126) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 126)]
    have h2 := mul_lt_mul_of_pos_right h (by norm_num : (0 : ℝ) < 2 ^ 126)
    have h3 : erf |val x| / 2 ^ 119 * 2 ^ 126 = erf |val x| * 2 ^ 126 / 2 ^ 119 := by ring
    linarith only [h2, h3, elo]
  have hb2 : b < 2 ^ 54 := by
    rcases Nat.lt_or_ge q 3 with hq | hq
    · have := q2 hq
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
      calc Y < 2 ^ (123 + q) := this
        _ = 2 ^ (54 + (69 + q)) := by ring_nf
    · have hq3 : q = 3 := by omega
      have h := far (2 ^ 54) (by norm_num) le_rfl
      rw [hq3] at h
      have h' : erf |val x| * 2 ^ 126 < 2 ^ 126 - 5 := by
        rw [abs_sub_comm, abs_of_pos (by push_cast; linarith only [ehi])] at h
        push_cast at h; linarith only [h]
      have hY : Y < 2 ^ 126 := by
        have : (Y : ℝ) < 2 ^ 126 := by linarith only [a2, h']
        exact_mod_cast this
      rw [Nat.div_lt_iff_lt_mul (by positivity), hq3]
      calc Y < 2 ^ 126 := hY
        _ = 2 ^ 54 * 2 ^ (69 + 3) := by norm_num
  have hd := dec_ok (s := 69 + q) (e := 3) hY (by have := far b hb1 (by omega); push_cast; exact this)
    (by
      have := far (b + 1) (by omega) (by omega)
      push_cast at this ⊢; exact this)
  have hcell : eaCell D w =
      if eaDec Y (69 + q) 3 = true then (1018 + q) * 2 ^ 53 + Y / 2 ^ (69 + q) else 0 := rfl
  rw [hcell]
  simp only [hd, ↓reduceIte]
  positivity

end Mathri.Erf
