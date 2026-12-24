/-
The cells of the fast paths (`Mathri.Lgamma.cell4`): Horner's scheme in binary64 on the upper
coefficients, then four double-double steps (`cell4_spec`), against the real polynomial `cellEx`
(`cellPv`: `Mathri.Lgamma.F64.CR.FastCellPv`).
The bound is in terms of bounds `H_j` on the magnitudes of the four double-double coefficients
and `Bs` on the binary64 ones: with `S = Σ_j Bs_j·Z^j`, `W = Σ_j (j+1)·Bs_j·Z^j` and
`M = H₀ + Z·(H₁ + Z·(H₂ + Z·(H₃ + Z·S)))`, the error is at most
`2^-50·Z^4·W + 2^-95·M + 2^-270`.
-/
module

public import Mathri.Lgamma.F64.CR.FastKer

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `b₀ + Z·(b₁ + …)`. -/
def hornSum (Z : ℝ) : List ℝ → ℝ
  | [] => 0
  | b :: bs => b + Z * hornSum Z bs

/-- `Σ_j (j+1)·b_j·Z^j`. -/
def hornW (Z : ℝ) : List ℝ → ℝ
  | [] => 0
  | b :: bs => hornSum Z (b :: bs) + Z * hornW Z bs

/-- A real polynomial, lowest degree first. -/
def rv (z : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => c + z * rv z cs

/-- The polynomial of a cell `[c0h, c0l, …, c3h, c3l, c4, …]` at `z`. -/
noncomputable def cellEx (ws : List Nat) (z : ℝ) : ℝ :=
  (val (fw (ws.getD 0 0)) + val (fw (ws.getD 1 0))) +
    z * ((val (fw (ws.getD 2 0)) + val (fw (ws.getD 3 0))) +
      z * ((val (fw (ws.getD 4 0)) + val (fw (ws.getD 5 0))) +
        z * ((val (fw (ws.getD 6 0)) + val (fw (ws.getD 7 0))) +
          z * rv z ((ws.drop 8).map fun w => val (fw w)))))

/-- The words `ws` are finite binary64s of magnitudes at most `Bs`. -/
def WordsLe (ws : List Nat) (Bs : List ℝ) : Prop :=
  List.Forall₂ (fun w b => Fin64 (fw w) ∧ |val (fw w)| ≤ b) ws Bs

theorem hornSum_nonneg {Z : ℝ} (hZ : 0 ≤ Z) : ∀ {Bs : List ℝ}, (∀ b ∈ Bs, 0 ≤ b) →
    0 ≤ hornSum Z Bs
  | [], _ => le_rfl
  | b :: bs, h => add_nonneg (h b (by simp))
      (mul_nonneg hZ (hornSum_nonneg hZ fun c hc => h c (by simp [hc])))

theorem hornW_bounds {Z : ℝ} (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1) : ∀ {Bs : List ℝ}, (∀ b ∈ Bs, 0 ≤ b) →
    hornSum Z Bs ≤ hornW Z Bs ∧ hornW Z Bs ≤ Bs.length * hornSum Z Bs
  | [], _ => by simp [hornSum, hornW]
  | b :: bs, h => by
    have hb : 0 ≤ b := h b (by simp)
    have h' : ∀ c ∈ bs, 0 ≤ c := fun c hc => h c (by simp [hc])
    obtain ⟨i1, i2⟩ := hornW_bounds hZ hZ1 h'
    have s0 := hornSum_nonneg hZ h'
    have w0 : 0 ≤ hornW Z bs := s0.trans i1
    constructor
    · have := mul_nonneg hZ w0
      simp only [hornW]; linarith only [this]
    · simp only [hornW, hornSum, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : Z * hornW Z bs ≤ Z * (bs.length * hornSum Z bs) :=
        mul_le_mul_of_nonneg_left i2 hZ
      have h2 : (0 : ℝ) ≤ bs.length * b := mul_nonneg (Nat.cast_nonneg _) hb
      linarith only [h1, h2]

theorem hornSum_le_sum {Z : ℝ} (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1) : ∀ {Bs : List ℝ},
    (∀ b ∈ Bs, 0 ≤ b) → hornSum Z Bs ≤ Bs.sum
  | [], _ => le_rfl
  | b :: bs, h => by
    have h' : ∀ c ∈ bs, 0 ≤ c := fun c hc => h c (by simp [hc])
    have h1 := mul_le_of_le_one_left (hornSum_nonneg hZ h') hZ1
    simp only [hornSum, List.sum_cons]
    linarith only [h1, hornSum_le_sum hZ hZ1 h']

private theorem words_nonneg : ∀ {ws : List Nat} {Bs : List ℝ}, WordsLe ws Bs → ∀ b ∈ Bs, 0 ≤ b
  | _, _, .nil, b, h => by simp at h
  | _, _, .cons hw ht, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (abs_nonneg _).trans hw.2
    · exact words_nonneg ht b h

theorem rv_le {z Z : ℝ} (hz : |z| ≤ Z) : ∀ {ws : List Nat} {Bs : List ℝ}, WordsLe ws Bs →
    |rv z (ws.map fun w => val (fw w))| ≤ hornSum Z Bs
  | _, _, .nil => by simp [rv, hornSum]
  | _, _, .cons (a := w) (b := b) (l₁ := ws) (l₂ := Bs) hw ht => by
    have ih := rv_le hz ht
    simp only [List.map_cons, rv, hornSum]
    refine (abs_add_le _ _).trans (add_le_add hw.2 ?_)
    rw [abs_mul]; exact mul_le_mul hz ih (abs_nonneg _) ((abs_nonneg _).trans hz)

/-- **Horner's scheme in binary64.** -/
theorem hornD_spec (nf : Bool) {z : Binary64} (fz : Fin64 z) {Z : ℝ} (hz : |val z| ≤ Z)
    (hZ : Z ≤ 1 / 2) : ∀ {ws : List Nat} {Bs : List ℝ}, WordsLe ws Bs → Bs.sum ≤ 2 ^ 60 →
    ws.length ≤ 1000 →
    Fin64 (hornD nf z (ws.map fw)) ∧
      |val (hornD nf z (ws.map fw)) - rv (val z) (ws.map fun w => val (fw w))| ≤
        1 / 2 ^ 51 * hornW Z Bs + ws.length / 2 ^ 990
  | _, _, .nil, _, _ => by
    have h0 : Fin64 (fw 0) ∧ val (fw 0) = 0 := by
      have := val_sub_word (n := 0) (by norm_num)
      exact ⟨this.1, by rw [fw, this.2]; simp⟩
    exact ⟨h0.1, by simp [hornD, rv, hornW, h0.2]⟩
  | _, _, .cons (a := w) (b := b) (l₁ := []) (l₂ := Bs) hw ht, _, _ => by
    cases ht
    refine ⟨hw.1, ?_⟩
    have hb : 0 ≤ b := (abs_nonneg _).trans hw.2
    simp only [List.map_cons, List.map_nil, hornD, rv, mul_zero, add_zero, sub_self, abs_zero,
      hornW, hornSum]
    positivity
  | _, _, .cons (a := w) (b := b) (l₁ := w' :: ws) (l₂ := Bs) hw ht, hS, hlen => by
    have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
    have hbs : ∀ c ∈ Bs, 0 ≤ c := words_nonneg ht
    have hb : 0 ≤ b := (abs_nonneg _).trans hw.2
    have S0 := hornSum_nonneg Z0 hbs
    have hsum : b + Bs.sum ≤ 2 ^ 60 := by rwa [List.sum_cons] at hS
    have hZ1 : Z ≤ 1 := hZ.trans (by norm_num)
    have hle := hornSum_le_sum Z0 hZ1 hbs
    have hS' : Bs.sum ≤ 2 ^ 60 := by linarith only [hsum, hb]
    have hZS : Z * hornSum Z Bs ≤ 2 ^ 60 := by
      have := mul_le_of_le_one_left S0 hZ1
      linarith only [this, hle, hsum, hb]
    have hbS : b + Z * hornSum Z Bs ≤ 2 ^ 60 := by
      have := mul_le_of_le_one_left S0 hZ1
      linarith only [this, hle, hsum]
    have hlen' : (w' :: ws).length ≤ 1000 := by
      simp only [List.length_cons] at hlen ⊢; omega
    obtain ⟨fh, ih⟩ := hornD_spec nf fz hz hZ ht hS' hlen'
    set cs := (w' :: ws)
    have esimp : hornD nf z ((w :: cs).map fw) =
        pdMA nf (hornD nf z (cs.map fw)) z (fw w) := rfl
    set h := hornD nf z (cs.map fw)
    set P := rv (val z) (cs.map fun w => val (fw w))
    have hP : |P| ≤ hornSum Z Bs := rv_le hz ht
    obtain ⟨-, hW2⟩ := hornW_bounds Z0 (hZ.trans (by norm_num)) hbs
    have hlenB : Bs.length = cs.length := ht.length_eq.symm
    have hlenr : (cs.length : ℝ) ≤ 1000 := by exact_mod_cast hlen'
    have hW : hornW Z Bs ≤ 1000 * hornSum Z Bs := by
      refine hW2.trans (mul_le_mul_of_nonneg_right ?_ S0)
      rw [hlenB]; exact hlenr
    have W0 : 0 ≤ hornW Z Bs := by
      obtain ⟨w1, -⟩ := hornW_bounds Z0 (hZ.trans (by norm_num)) hbs
      exact S0.trans w1
    have hlen0 : (cs.length : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 980 := by
      have h1 : (cs.length : ℝ) / 2 ^ 990 ≤ 1000 / 2 ^ 990 :=
        div_le_div_of_nonneg_right hlenr (by positivity)
      have h2 : (1000 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 980 := by norm_num
      exact h1.trans h2
    have hhb : |val h| ≤ 2 * hornSum Z Bs + 1 / 2 ^ 980 := by
      have h1 := abs_le_of_sub ih
      linarith only [h1, hP, hW, hlen0, S0]
    have hSZ : hornSum Z Bs ≤ 2 ^ 60 := hle.trans hS'
    have hc900 : (2 : ℝ) ^ 62 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hmul : |val h * val z| ≤ 2 ^ 900 := by
      rw [abs_mul]
      have h1 := mul_le_mul hhb hz (abs_nonneg _) (by positivity)
      have h2 : (1 : ℝ) / 2 ^ 980 * Z ≤ 1 / 2 ^ 980 :=
        mul_le_of_le_one_right (by positivity) (hZ.trans (by norm_num))
      have h3 : (2 : ℝ) * 2 ^ 60 + 1 / 2 ^ 980 ≤ 2 ^ 62 := by norm_num
      have h4 : (2 * hornSum Z Bs + 1 / 2 ^ 980) * Z = 2 * (Z * hornSum Z Bs) +
          1 / 2 ^ 980 * Z := by ring
      linarith only [h1, h2, h3, h4, hZS, hc900]
    have hcw : |val (fw w)| ≤ 2 ^ 900 := by
      refine hw.2.trans (le_trans ?_ hc900)
      have h1 := mul_nonneg Z0 S0
      have h2 : (2 : ℝ) ^ 60 ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [hbS, h1, h2]
    obtain ⟨fm, hm⟩ := op_ma nf fh fz hw.1 hmul hcw
    rw [esimp]
    refine ⟨fm, ?_⟩
    have erv : rv (val z) ((w :: cs).map fun w => val (fw w)) = val (fw w) + val z * P := rfl
    rw [erv]
    have hhz : |val h * val z| ≤ Z * (hornSum Z Bs + 1 / 2 ^ 51 * hornW Z Bs +
        cs.length / 2 ^ 990) := by
      rw [abs_mul, mul_comm]
      refine mul_le_mul hz ?_ (abs_nonneg _) Z0
      have h1 := abs_le_of_sub ih
      linarith only [h1, hP]
    have e1 : val (pdMA nf h z (fw w)) - (val (fw w) + val z * P) =
        (val (pdMA nf h z (fw w)) - (val h * val z + val (fw w))) + val z * (val h - P) := by ring
    have h1 := abs_add_le (val (pdMA nf h z (fw w)) - (val h * val z + val (fw w)))
      (val z * (val h - P))
    rw [← e1] at h1
    have h2 : |val z * (val h - P)| ≤ Z * (1 / 2 ^ 51 * hornW Z Bs + cs.length / 2 ^ 990) := by
      rw [abs_mul]; exact mul_le_mul hz ih (abs_nonneg _) Z0
    simp only [hornW, hornSum, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hlc : (cs.length : ℝ) = ws.length + 1 := by
      simp only [cs, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hZW : Z * hornW Z Bs ≤ 1000 * (Z * hornSum Z Bs) := by
      have := mul_le_mul_of_nonneg_left hW Z0
      linarith only [this]
    have hZlen : Z * (cs.length / 2 ^ 990) ≤ 1 / 2 * (cs.length / 2 ^ 990) :=
      mul_le_mul_of_nonneg_right hZ (by positivity)
    have hcb : |val (fw w)| ≤ b := hw.2
    rw [hlc] at hhz h2 hZlen ⊢
    have hZS0 := mul_nonneg Z0 S0
    have hZW0 := mul_nonneg Z0 W0
    have hw0 : (0 : ℝ) ≤ ws.length := Nat.cast_nonneg _
    have htiny : (1 : ℝ) / 2 ^ 998 ≤ 1 / 4 * (1 / 2 ^ 990) := by norm_num
    linarith only [h1, hm, hhz, h2, hcb, hZW, hZS0, hZW0, hb, hZlen, hw0, htiny]

/-! ## The double-double steps -/

/-- The invariant of a step: `s` is within `e` of `V`, `|V|` at most `M` (and `|lo|` small). -/
private def Inv (s : Binary64 × Binary64) (V M e : ℝ) : Prop :=
  Fin64 s.1 ∧ Fin64 s.2 ∧ |val s.1 + val s.2 - V| ≤ e ∧
    |val s.2| ≤ 1 / 2 ^ 49 * M + 1 / 2 ^ 270 ∧ |val s.1| ≤ 11 / 10 * M + 1 / 2 ^ 260

private theorem inv_hi {s : Binary64 × Binary64} {V M e : ℝ} (hM : 0 ≤ M)
    (he : |val s.1 + val s.2 - V| ≤ e) (heM : e ≤ 1 / 2 ^ 40 * M + 1 / 2 ^ 260 / 2)
    (hV : |V| ≤ 21 / 20 * M) (hl : |val s.2| ≤ 1 / 2 ^ 49 * M + 1 / 2 ^ 270) :
    |val s.1| ≤ 11 / 10 * M + 1 / 2 ^ 260 := by
  have h1 := abs_le_of_sub he
  have h2 : |val s.1| ≤ |val s.1 + val s.2| + |val s.2| := by
    have := abs_sub (val s.1 + val s.2) (val s.2)
    rwa [add_sub_cancel_right] at this
  have h3 : (1 : ℝ) / 2 ^ 270 ≤ 1 / 2 ^ 260 / 4 := by norm_num
  linarith only [h1, h2, h3, heM, hV, hl, hM]

/-- **One step**: `c + s·z` for a double-double coefficient `c`. -/
private theorem cell_step (nf : Bool) {s : Binary64 × Binary64} {z : Binary64} {ch cl : Nat}
    {V M e H Z κ : ℝ} (hs : Inv s V M e) (fz : Fin64 z) (hz : |val z| ≤ Z) (hZ : Z ≤ 1 / 2)
    (hh : Fin64 (fw ch)) (hhH : |val (fw ch)| ≤ H) (hl : Fin64 (fw cl))
    (hlH : |val (fw cl)| ≤ H / 2 ^ 52) (hH : H ≤ 2 ^ 60) (hM : 0 ≤ M) (hM1 : M ≤ 2 ^ 61)
    (hMM : H + Z * M ≤ 2 ^ 61) (hV : |V| ≤ 101 / 100 * M)
    (he : e ≤ κ * M + 1 / 2 ^ 260 / 2) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 2 ^ 40 - 1 / 2 ^ 96) :
    Inv (ddAdd (fw ch, fw cl) (ddMulD nf s z)) (val (fw ch) + val (fw cl) + V * val z)
      (H + Z * M) (Z * e + 1 / 2 ^ 97 * (H + Z * M) + 1 / 2 ^ 275) ∧
      |val (fw ch) + val (fw cl) + V * val z| ≤ 101 / 100 * (H + Z * M) ∧
      Z * e + 1 / 2 ^ 97 * (H + Z * M) + 1 / 2 ^ 275 ≤
        (κ + 1 / 2 ^ 97) * (H + Z * M) + 1 / 2 ^ 260 / 2 := by
  obtain ⟨f1, f2, err, lo, hi⟩ := hs
  have H0 : 0 ≤ H := (abs_nonneg _).trans hhH
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have ZM0 : 0 ≤ Z * M := mul_nonneg Z0 hM
  have t270 : (1 : ℝ) / 2 ^ 260 ≤ 1 := by norm_num
  have e62 : (2 : ℝ) ^ 63 ≤ 2 ^ 64 := by norm_num
  obtain ⟨y1, y2, yerr, ylo, yhi⟩ := ddMulD_spec nf (a := s) (b := z)
    (A := 11 / 10 * M + 1 / 2 ^ 260) (α := 1 / 2 ^ 49 * M + 1 / 2 ^ 270) (B := Z) f1 f2 fz hi lo
    hz (by
      have h : (11 : ℝ) / 10 * 2 ^ 61 + 1 / 2 ^ 260 ≤ 2 ^ 63 := by norm_num
      linarith only [h, hM1, e62])
    (by
      have h : (1 : ℝ) / 2 ^ 49 * 2 ^ 61 + 1 / 2 ^ 270 ≤ 2 ^ 63 := by norm_num
      linarith only [h, hM1, e62])
    (hZ.trans (by norm_num))
  set y := ddMulD nf s z
  have tZ : ∀ x : ℝ, 0 ≤ x → x * Z ≤ x / 2 := by
    intro x hx
    have := mul_le_mul_of_nonneg_left hZ hx
    linarith only [this]
  have t260Z := tZ (1 / 2 ^ 260) (by positivity)
  have t270Z := tZ (1 / 2 ^ 270) (by positivity)
  have yerr' : |val y.1 + val y.2 - (val s.1 + val s.2) * val z| ≤
      1 / 2 ^ 98 * (Z * M) + 1 / 2 ^ 278 := by
    have h1 : (1 : ℝ) / 2 ^ 101 * (1 / 2 ^ 260 * Z) + 1 / 2 ^ 50 * (1 / 2 ^ 270 * Z) +
        1 / 2 ^ 280 ≤ 1 / 2 ^ 278 := by
      have a1 : (1 : ℝ) / 2 ^ 101 * (1 / 2 ^ 260 / 2) + 1 / 2 ^ 50 * (1 / 2 ^ 270 / 2) +
          1 / 2 ^ 280 ≤ 1 / 2 ^ 278 := by norm_num
      linarith only [a1, t260Z, t270Z]
    have h2 : (1 : ℝ) / 2 ^ 101 * (11 / 10) + 1 / 2 ^ 50 * (1 / 2 ^ 49) ≤ 1 / 2 ^ 98 := by
      norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 ZM0
    refine yerr.trans ?_
    linear_combination h1 + h3
  have ylo' : |val y.2| ≤ 1 / 2 ^ 49 * (Z * M) * (15 / 16) + 1 / 2 ^ 270 := by
    have h1 : (1 : ℝ) / 2 ^ 51 * (1 / 2 ^ 260 * Z) + 1 / 2 ^ 49 * (1 / 2 ^ 270 * Z) +
        1 / 2 ^ 280 ≤ 1 / 2 ^ 270 := by
      have a1 : (1 : ℝ) / 2 ^ 51 * (1 / 2 ^ 260 / 2) + 1 / 2 ^ 49 * (1 / 2 ^ 270 / 2) +
          1 / 2 ^ 280 ≤ 1 / 2 ^ 270 := by norm_num
      linarith only [a1, t260Z, t270Z]
    have h2 : (1 : ℝ) / 2 ^ 51 * (11 / 10) + 1 / 2 ^ 49 * (1 / 2 ^ 49) ≤
        1 / 2 ^ 49 * (15 / 16) := by norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 ZM0
    refine ylo.trans ?_
    linear_combination h1 + h3
  have yhi' : |val y.1| ≤ 23 / 20 * (Z * M) + 1 / 2 ^ 259 := by
    have h0 := abs_le_of_sub yhi
    have h1 : |val s.1 * val z| ≤ (11 / 10 * M + 1 / 2 ^ 260) * Z := by
      rw [abs_mul]
      exact mul_le_mul hi hz (abs_nonneg _) (add_nonneg (by linarith only [hM]) (by positivity))
    have h2 : (1 : ℝ) / 2 ^ 50 * (1 / 2 ^ 260 * Z) + 2 * (1 / 2 ^ 270 * Z) + 1 / 2 ^ 280 +
        1 / 2 ^ 260 * Z ≤ 1 / 2 ^ 259 := by
      have a1 : (1 : ℝ) / 2 ^ 50 * (1 / 2 ^ 260 / 2) + 2 * (1 / 2 ^ 270 / 2) + 1 / 2 ^ 280 +
          1 / 2 ^ 260 / 2 ≤ 1 / 2 ^ 259 := by norm_num
      linarith only [a1, t260Z, t270Z]
    have h3 : (1 : ℝ) / 2 ^ 50 * (11 / 10) + 2 * (1 / 2 ^ 49) + 11 / 10 ≤ 23 / 20 := by norm_num
    have h4 := mul_le_mul_of_nonneg_right h3 ZM0
    linear_combination h0 + h1 + h2 + h4
  have H400 : (2 : ℝ) ^ 60 ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have H65 : (2 : ℝ) ^ 63 ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ZMb : Z * M ≤ 2 ^ 61 := by linarith only [hMM, H0]
  obtain ⟨g1, g2, gerr, glo, -⟩ := ddAdd_spec (a := (fw ch, fw cl)) (b := y)
    (A := H) (α := H / 2 ^ 52) (B := 23 / 20 * (Z * M) + 1 / 2 ^ 259)
    (β := 1 / 2 ^ 49 * (Z * M) * (15 / 16) + 1 / 2 ^ 270) hh hl y1 y2 hhH hlH yhi' ylo'
    (hH.trans H400)
    (by
      have : H / 2 ^ 52 ≤ H := div_le_self H0 (by norm_num)
      exact this.trans (hH.trans H400))
    (by
      have h : (23 : ℝ) / 20 * 2 ^ 61 + 1 / 2 ^ 259 ≤ 2 ^ 63 := by norm_num
      linarith only [h, ZMb, H65])
    (by
      have h : (1 : ℝ) / 2 ^ 49 * 2 ^ 61 * (15 / 16) + 1 / 2 ^ 270 ≤ 2 ^ 63 := by norm_num
      linarith only [h, ZMb, H65])
  have hM' : 0 ≤ H + Z * M := add_nonneg H0 ZM0
  have hV' : |val (fw ch) + val (fw cl) + V * val z| ≤ 101 / 100 * (H + Z * M) := by
    have h1 := abs_add_le (val (fw ch) + val (fw cl)) (V * val z)
    have h2 := abs_add_le (val (fw ch)) (val (fw cl))
    have h3 : |V * val z| ≤ 101 / 100 * M * Z := by
      rw [abs_mul]; exact mul_le_mul hV hz (abs_nonneg _) (by linarith only [hM])
    have h4 : H / 2 ^ 52 ≤ H / 100 := div_le_div_of_nonneg_left H0 (by norm_num) (by norm_num)
    linear_combination h1 + h2 + h3 + hhH + hlH + h4
  have he' : Z * e + 1 / 2 ^ 97 * (H + Z * M) + 1 / 2 ^ 275 ≤
      (κ + 1 / 2 ^ 97) * (H + Z * M) + 1 / 2 ^ 260 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left he Z0
    have h2 : (1 : ℝ) / 2 ^ 275 + 1 / 2 ^ 260 / 2 / 2 ≤ 1 / 2 ^ 260 / 2 := by norm_num
    have h3 := tZ (1 / 2 ^ 260 / 2) (by positivity)
    have h4 := mul_nonneg κ0 H0
    linear_combination h1 + h2 + h3 + h4
  have he40 : Z * e + 1 / 2 ^ 97 * (H + Z * M) + 1 / 2 ^ 275 ≤
      1 / 2 ^ 40 * (H + Z * M) + 1 / 2 ^ 260 / 2 := by
    have a : κ + 1 / 2 ^ 97 ≤ 1 / 2 ^ 40 := by
      have : (1 : ℝ) / 2 ^ 40 - 1 / 2 ^ 96 + 1 / 2 ^ 97 ≤ 1 / 2 ^ 40 := by norm_num
      linarith only [this, κ1]
    exact he'.trans (add_le_add (mul_le_mul_of_nonneg_right a hM') le_rfl)
  have gerr' : |val (ddAdd (fw ch, fw cl) y).1 + val (ddAdd (fw ch, fw cl) y).2 -
      (val (fw ch) + val (fw cl) + V * val z)| ≤
      Z * e + 1 / 2 ^ 97 * (H + Z * M) + 1 / 2 ^ 275 := by
    have h1 := abs_sub_le (val (ddAdd (fw ch, fw cl) y).1 + val (ddAdd (fw ch, fw cl) y).2)
      (val (fw ch) + val (fw cl) + (val y.1 + val y.2)) (val (fw ch) + val (fw cl) + V * val z)
    have h2 : |val (fw ch) + val (fw cl) + (val y.1 + val y.2) -
        (val (fw ch) + val (fw cl) + V * val z)| ≤
        (1 / 2 ^ 98 * (Z * M) + 1 / 2 ^ 278) + Z * e := by
      have e1 : val (fw ch) + val (fw cl) + (val y.1 + val y.2) -
          (val (fw ch) + val (fw cl) + V * val z) =
          (val y.1 + val y.2 - (val s.1 + val s.2) * val z) +
            (val s.1 + val s.2 - V) * val z := by ring
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add yerr' ?_)
      rw [abs_mul, mul_comm Z]
      exact mul_le_mul err hz (abs_nonneg _) ((abs_nonneg _).trans err)
    have h3 : (1 : ℝ) / 2 ^ 102 * (H + (23 / 20 * (Z * M) + 1 / 2 ^ 259)) +
        1 / 2 ^ 50 * (H / 2 ^ 52 + (1 / 2 ^ 49 * (Z * M) * (15 / 16) + 1 / 2 ^ 270)) +
        1 / 2 ^ 280 + (1 / 2 ^ 98 * (Z * M) + 1 / 2 ^ 278) ≤
        1 / 2 ^ 97 * (H + Z * M) + 1 / 2 ^ 275 := by
      have cH : (1 : ℝ) / 2 ^ 102 + 1 / 2 ^ 50 / 2 ^ 52 ≤ 1 / 2 ^ 97 := by norm_num
      have cZ : (1 : ℝ) / 2 ^ 102 * (23 / 20) + 1 / 2 ^ 50 * (1 / 2 ^ 49 * (15 / 16)) +
          1 / 2 ^ 98 ≤ 1 / 2 ^ 97 := by norm_num
      have ct : (1 : ℝ) / 2 ^ 102 * (1 / 2 ^ 259) + 1 / 2 ^ 50 * (1 / 2 ^ 270) + 1 / 2 ^ 280 +
          1 / 2 ^ 278 ≤ 1 / 2 ^ 275 := by norm_num
      have m1 := mul_le_mul_of_nonneg_right cH H0
      have m2 := mul_le_mul_of_nonneg_right cZ ZM0
      linear_combination m1 + m2 + ct
    linarith only [h1, h2, h3, gerr]
  have glo' : |val (ddAdd (fw ch, fw cl) y).2| ≤
      1 / 2 ^ 49 * (H + Z * M) + 1 / 2 ^ 270 := by
    have cH : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 50 / 2 ^ 52 ≤ 1 / 2 ^ 49 := by norm_num
    have cZ : (1 : ℝ) / 2 ^ 51 * (23 / 20) + 1 / 2 ^ 50 * (1 / 2 ^ 49 * (15 / 16)) ≤
        1 / 2 ^ 49 := by norm_num
    have ct : (1 : ℝ) / 2 ^ 51 * (1 / 2 ^ 259) + 1 / 2 ^ 50 * (1 / 2 ^ 270) + 1 / 2 ^ 280 ≤
        1 / 2 ^ 270 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right cH H0
    have m2 := mul_le_mul_of_nonneg_right cZ ZM0
    refine glo.trans ?_
    linear_combination m1 + m2 + ct
  refine ⟨⟨g1, g2, gerr', glo', ?_⟩, hV', he'⟩
  exact inv_hi hM' gerr' he40 (hV'.trans (by linarith only [hM'])) glo'

/-- The words of the double-double coefficient `j` of a cell: finite, `|hi| ≤ H`,
`|lo| ≤ H·2^-52`. -/
def CoefLe (ws : List Nat) (j : Nat) (H : ℝ) : Prop :=
  Fin64 (fw (ws.getD (2 * j) 0)) ∧ |val (fw (ws.getD (2 * j) 0))| ≤ H ∧
    Fin64 (fw (ws.getD (2 * j + 1) 0)) ∧ |val (fw (ws.getD (2 * j + 1) 0))| ≤ H / 2 ^ 52

/-- **A cell at `z`.** -/
theorem cell4_spec (nf : Bool) {ws : List Nat} {z : Binary64} (fz : Fin64 z) {Z : ℝ}
    (hz : |val z| ≤ Z) (hZ : Z ≤ 1 / 2) {H0 H1 H2 H3 : ℝ} {Bs : List ℝ}
    (h0 : CoefLe ws 0 H0) (h1 : CoefLe ws 1 H1) (h2 : CoefLe ws 2 H2) (h3 : CoefLe ws 3 H3)
    (hB : WordsLe (ws.drop 8) Bs) (b0 : H0 ≤ 2 ^ 60) (b1 : H1 ≤ 2 ^ 60) (b2 : H2 ≤ 2 ^ 60)
    (b3 : H3 ≤ 2 ^ 60) (bB : Bs.sum ≤ 2 ^ 60) (hlen : ws.length ≤ 1000) :
    let M := H0 + Z * (H1 + Z * (H2 + Z * (H3 + Z * hornSum Z Bs)))
    Fin64 (cell4 nf ws z).1 ∧ Fin64 (cell4 nf ws z).2 ∧
      |val (cell4 nf ws z).1 + val (cell4 nf ws z).2 - cellEx ws (val z)| ≤
        1 / 2 ^ 50 * (Z ^ 4 * hornW Z Bs) + 1 / 2 ^ 95 * M + 1 / 2 ^ 270 ∧
      |val (cell4 nf ws z).2| ≤ 1 / 2 ^ 49 * M + 1 / 2 ^ 270 := by
  intro M
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have Z1 : Z ≤ 1 := hZ.trans (by norm_num)
  have H00 : 0 ≤ H0 := (abs_nonneg _).trans h0.2.1
  have H10 : 0 ≤ H1 := (abs_nonneg _).trans h1.2.1
  have H20 : 0 ≤ H2 := (abs_nonneg _).trans h2.2.1
  have H30 : 0 ≤ H3 := (abs_nonneg _).trans h3.2.1
  have hbs := words_nonneg hB
  have S0 := hornSum_nonneg Z0 hbs
  have Sle := hornSum_le_sum Z0 Z1 hbs
  have S60 : hornSum Z Bs ≤ 2 ^ 60 := Sle.trans bB
  obtain ⟨SW, WS⟩ := hornW_bounds Z0 Z1 hbs
  have hlenB : Bs.length ≤ 1000 := by
    rw [← hB.length_eq]; simp only [List.length_drop]; omega
  have W0 : 0 ≤ hornW Z Bs := S0.trans SW
  have zt : ∀ x : ℝ, 0 ≤ x → Z * x ≤ x / 2 := by
    intro x hx
    have := mul_le_mul_of_nonneg_right hZ hx
    linarith only [this]
  -- the binary64 Horner
  obtain ⟨fp, ep⟩ := hornD_spec nf fz hz hZ hB bB (by simp only [List.length_drop]; omega)
  set p := hornD nf z ((ws.drop 8).map fw)
  set P := rv (val z) ((ws.drop 8).map fun w => val (fw w))
  have hP : |P| ≤ hornSum Z Bs := rv_le hz hB
  set E := 1 / 2 ^ 51 * hornW Z Bs + 1 / 2 ^ 980 with hE
  have ep' : |val p - P| ≤ E := by
    refine ep.trans (add_le_add le_rfl ?_)
    have h1 : ((ws.drop 8).length : ℝ) ≤ 1000 := by
      have : (ws.drop 8).length ≤ 1000 := by simp only [List.length_drop]; omega
      exact_mod_cast this
    have h2 : ((ws.drop 8).length : ℝ) / 2 ^ 990 ≤ 1000 / 2 ^ 990 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    exact h2.trans (by norm_num)
  have E0 : 0 ≤ E := (abs_nonneg _).trans ep'
  have WS' : hornW Z Bs ≤ 1000 * hornSum Z Bs := by
    refine WS.trans (mul_le_mul_of_nonneg_right ?_ S0)
    exact_mod_cast hlenB
  have hpv : |val p| ≤ hornSum Z Bs + E := by
    have := abs_le_of_sub ep'; linarith only [this, hP]
  have hEs : E ≤ 1000 / 2 ^ 51 * hornSum Z Bs + 1 / 2 ^ 980 := by
    have c := mul_le_mul_of_nonneg_left WS' (show (0 : ℝ) ≤ 1 / 2 ^ 51 by norm_num)
    rw [hE]; linear_combination c
  -- `z·p`
  have hzpv : |val z * val p| ≤ Z * (hornSum Z Bs + E) := by
    rw [abs_mul]; exact mul_le_mul hz hpv (abs_nonneg _) Z0
  have big : (2 : ℝ) ^ 62 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hzp60 : Z * (hornSum Z Bs + E) ≤ 2 ^ 61 := by
    have h1 := zt (hornSum Z Bs + E) (add_nonneg S0 E0)
    have h2 : (1000 : ℝ) / 2 ^ 51 * 2 ^ 60 + 1 / 2 ^ 980 ≤ 2 ^ 60 := by norm_num
    linarith only [h1, h2, hEs, S60]
  obtain ⟨fzp, -, ezp⟩ := op_mul fz fp
    (hzpv.trans (hzp60.trans (le_trans (by norm_num) big)))
  set zp := z * p
  set M3 := H3 + Z * hornSum Z Bs with hM3
  set V3 := val (fw (ws.getD 6 0)) + val (fw (ws.getD 7 0)) + val z * P with hV3
  have ZS0 : 0 ≤ Z * hornSum Z Bs := mul_nonneg Z0 S0
  have ZS60 : Z * hornSum Z Bs ≤ 2 ^ 60 := (mul_le_of_le_one_left S0 Z1).trans S60
  have M30 : 0 ≤ M3 := add_nonneg H30 ZS0
  have M31 : M3 ≤ 2 ^ 61 := by
    have : (2 : ℝ) ^ 60 + 2 ^ 60 ≤ 2 ^ 61 := by norm_num
    linarith only [this, ZS60, b3, hM3]
  have zpb : |val zp| ≤ 11 / 10 * (Z * hornSum Z Bs) + 1 / 2 ^ 970 := by
    have h1 := abs_le_of_sub ezp
    have h2 := mul_le_mul_of_nonneg_left hEs Z0
    have h3 := zt (1 / 2 ^ 980) (by positivity)
    have h4 : (1 : ℝ) / 2 ^ 980 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 970 := by norm_num
    linarith only [h1, hzpv, h2, h3, h4, ZS0]
  obtain ⟨g1, g2, gerr, glo, -⟩ := ddAddD_spec
    (a := (fw (ws.getD 6 0), fw (ws.getD 7 0))) (b := zp) (A := H3) (α := H3 / 2 ^ 52)
    (B := 11 / 10 * (Z * hornSum Z Bs) + 1 / 2 ^ 970) h3.1 h3.2.2.1 fzp h3.2.1 h3.2.2.2 zpb
    (b3.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    ((div_le_self H30 (by norm_num)).trans
      (b3.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (by
      have h : (11 : ℝ) / 10 * 2 ^ 60 + 1 / 2 ^ 970 ≤ 2 ^ 61 := by norm_num
      have h' : (2 : ℝ) ^ 61 ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [h, h', ZS60])
  set s3 := ddAddD (fw (ws.getD 6 0), fw (ws.getD 7 0)) zp with hs3
  have hV3b : |V3| ≤ 101 / 100 * M3 := by
    have h1 := abs_add_le (val (fw (ws.getD 6 0)) + val (fw (ws.getD 7 0))) (val z * P)
    have h2 := abs_add_le (val (fw (ws.getD 6 0))) (val (fw (ws.getD 7 0)))
    have h4 : |val z * P| ≤ Z * hornSum Z Bs := by
      rw [abs_mul]; exact mul_le_mul hz hP (abs_nonneg _) Z0
    have h5 : H3 / 2 ^ 52 ≤ H3 / 100 := div_le_div_of_nonneg_left H30 (by norm_num) (by norm_num)
    rw [hV3, hM3]
    linear_combination h1 + h2 + h3.2.1 + h3.2.2.2 + h4 + h5 + ZS0 * (1 / 100)
  set E3 := 1 / 2 ^ 101 * M3 + Z * E + Z * (hornSum Z Bs + E) / 2 ^ 53 + 1 / 2 ^ 276 with hE3
  have e3 : |val s3.1 + val s3.2 - V3| ≤ E3 := by
    have h1 := abs_sub_le (val s3.1 + val s3.2)
      (val (fw (ws.getD 6 0)) + val (fw (ws.getD 7 0)) + val zp) V3
    have h2 : |val (fw (ws.getD 6 0)) + val (fw (ws.getD 7 0)) + val zp - V3| ≤
        Z * (hornSum Z Bs + E) / 2 ^ 53 + 1 / 2 ^ 1000 + Z * E := by
      have e1 : val (fw (ws.getD 6 0)) + val (fw (ws.getD 7 0)) + val zp - V3 =
          (val zp - val z * val p) + val z * (val p - P) := by rw [hV3]; ring
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · have := mul_le_mul_of_nonneg_left hzpv (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
        linarith only [ezp, this]
      · rw [abs_mul]; exact mul_le_mul hz ep' (abs_nonneg _) Z0
    have h3' : (1 : ℝ) / 2 ^ 102 * (H3 + (11 / 10 * (Z * hornSum Z Bs) + 1 / 2 ^ 970)) +
        1 / 2 ^ 50 * (H3 / 2 ^ 52) + 1 / 2 ^ 280 + 1 / 2 ^ 1000 ≤
        1 / 2 ^ 101 * M3 + 1 / 2 ^ 276 := by
      have c1 : (1 : ℝ) / 2 ^ 102 + 1 / 2 ^ 50 / 2 ^ 52 ≤ 1 / 2 ^ 101 := by norm_num
      have c2 : (1 : ℝ) / 2 ^ 102 * (11 / 10) ≤ 1 / 2 ^ 101 := by norm_num
      have c3 : (1 : ℝ) / 2 ^ 102 * (1 / 2 ^ 970) + 1 / 2 ^ 280 + 1 / 2 ^ 1000 ≤
          1 / 2 ^ 276 := by norm_num
      have m1 := mul_le_mul_of_nonneg_right c1 H30
      have m2 := mul_le_mul_of_nonneg_right c2 ZS0
      rw [hM3]
      linear_combination m1 + m2 + c3
    rw [hE3]; linarith only [h1, h2, h3', gerr]
  have lo3 : |val s3.2| ≤ 1 / 2 ^ 49 * M3 + 1 / 2 ^ 270 := by
    have c1 : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 50 / 2 ^ 52 ≤ 1 / 2 ^ 49 := by norm_num
    have c2 : (1 : ℝ) / 2 ^ 51 * (11 / 10) ≤ 1 / 2 ^ 49 := by norm_num
    have c3 : (1 : ℝ) / 2 ^ 51 * (1 / 2 ^ 970) + 1 / 2 ^ 280 ≤ 1 / 2 ^ 270 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right c1 H30
    have m2 := mul_le_mul_of_nonneg_right c2 ZS0
    refine glo.trans ?_
    rw [hM3]
    linear_combination m1 + m2 + c3
  have E3M : E3 ≤ 1 / 2 ^ 41 * M3 + 1 / 2 ^ 260 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hEs Z0
    have h2 := zt (1 / 2 ^ 980) (by positivity)
    have h3 := zt E E0
    have c : (1 : ℝ) / 2 ^ 101 + (1000 / 2 ^ 51 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 53) ≤
        1 / 2 ^ 41 := by norm_num
    have d : (1 : ℝ) / 2 ^ 276 + 1 / 2 ^ 970 ≤ 1 / 2 ^ 260 / 2 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right c ZS0
    have m2 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 101 ≤ 1 / 2 ^ 41 by norm_num) H30
    have h4 : E3 = 1 / 2 ^ 101 * M3 + (Z * E) * (1 + 1 / 2 ^ 53) + Z * hornSum Z Bs / 2 ^ 53 +
        1 / 2 ^ 276 := by rw [hE3]; ring
    rw [h4, hM3]
    have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 53 by norm_num)
    have h6 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 53 by norm_num)
    have h7 : (1 : ℝ) / 2 ^ 980 / 2 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 276 ≤ 1 / 2 ^ 260 / 2 := by
      norm_num
    linear_combination h5 + h6 + m1 + m2 + h7
  have hi3 : |val s3.1| ≤ 11 / 10 * M3 + 1 / 2 ^ 260 := by
    refine inv_hi M30 e3 ?_ (hV3b.trans (by linarith only [M30])) lo3
    exact E3M.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) M30) le_rfl)
  have inv3 : Inv s3 V3 M3 E3 := ⟨g1, g2, e3, lo3, hi3⟩
  -- the three steps
  set M2 := H2 + Z * M3 with hM2
  set M1 := H1 + Z * M2 with hM1
  have mb : ∀ H M : ℝ, H ≤ 2 ^ 60 → M ≤ 2 ^ 61 → 0 ≤ M → H + Z * M ≤ 2 ^ 61 := by
    intro H M hH hM M0
    have h1 := zt M M0
    have h2 : (2 : ℝ) ^ 60 + 2 ^ 61 / 2 ≤ 2 ^ 61 := by norm_num
    linarith only [h1, h2, hH, hM]
  have M20 : 0 ≤ M2 := add_nonneg H20 (mul_nonneg Z0 M30)
  have M10 : 0 ≤ M1 := add_nonneg H10 (mul_nonneg Z0 M20)
  have M21 : M2 ≤ 2 ^ 61 := mb _ _ b2 M31 M30
  have M11 : M1 ≤ 2 ^ 61 := mb _ _ b1 M21 M20
  have MM1 : M = H0 + Z * M1 := rfl
  obtain ⟨inv2, hV2, e2b⟩ := cell_step nf (ch := ws.getD 4 0) (cl := ws.getD 5 0) (H := H2)
    (κ := 1 / 2 ^ 41) inv3 fz hz hZ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 b2 M30 M31 M21 hV3b E3M
    (by positivity) (by norm_num)
  obtain ⟨inv1, hV1, e1b⟩ := cell_step nf (ch := ws.getD 2 0) (cl := ws.getD 3 0) (H := H1)
    (κ := 1 / 2 ^ 41 + 1 / 2 ^ 97) inv2 fz hz hZ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 b1 M20 M21 M11
    hV2 e2b (by positivity) (by norm_num)
  obtain ⟨⟨f1, f2, err, lo, -⟩, -, -⟩ := cell_step nf (ch := ws.getD 0 0) (cl := ws.getD 1 0)
    (H := H0) (κ := 1 / 2 ^ 41 + 1 / 2 ^ 97 + 1 / 2 ^ 97) inv1 fz hz hZ h0.1 h0.2.1 h0.2.2.1
    h0.2.2.2 b0 M10 M11 (mb _ _ b0 M11 M10) hV1 e1b (by positivity) (by norm_num)
  refine ⟨f1, f2, ?_, lo⟩
  have ev : val (fw (ws.getD 0 0)) + val (fw (ws.getD 1 0)) +
      (val (fw (ws.getD 2 0)) + val (fw (ws.getD 3 0)) +
        (val (fw (ws.getD 4 0)) + val (fw (ws.getD 5 0)) + V3 * val z) * val z) * val z =
      cellEx ws (val z) := by
    unfold cellEx; rw [hV3]; ring
  rw [ev] at err
  refine err.trans ?_
  set e2 := Z * E3 + 1 / 2 ^ 97 * M2 + 1 / 2 ^ 275 with he2
  set e1 := Z * e2 + 1 / 2 ^ 97 * M1 + 1 / 2 ^ 275 with he1
  have ZM3 : Z * M3 ≤ M2 := by rw [hM2]; linarith only [H20]
  have ZM2 : Z * M2 ≤ M1 := by rw [hM1]; linarith only [H10]
  have ZM1 : Z * M1 ≤ M := by rw [MM1]; linarith only [H00]
  have Z2 : Z * (Z * M2) ≤ M := (mul_le_mul_of_nonneg_left ZM2 Z0).trans ZM1
  have Z3 : Z * (Z * (Z * M3)) ≤ M :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ZM3 Z0).trans ZM2) Z0).trans ZM1
  have M00 : 0 ≤ M := by rw [MM1]; exact add_nonneg H00 (mul_nonneg Z0 M10)
  have Z4 : 0 ≤ Z ^ 4 := pow_nonneg Z0 4
  have Zle : ∀ x : ℝ, 0 ≤ x → Z * (Z * (Z * x)) ≤ x := by
    intro x hx
    have a1 := mul_le_of_le_one_left hx Z1
    have a2 := mul_le_of_le_one_left (mul_nonneg Z0 hx) Z1
    have a3 := mul_le_of_le_one_left (mul_nonneg Z0 (mul_nonneg Z0 hx)) Z1
    linarith only [a1, a2, a3]
  have main : Z ^ 4 * (E * (1 + 1 / 2 ^ 53) + hornSum Z Bs / 2 ^ 53) ≤
      1 / 2 ^ 50 * (Z ^ 4 * hornW Z Bs) + 1 / 2 ^ 970 := by
    have c : (1 : ℝ) / 2 ^ 51 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 53 ≤ 1 / 2 ^ 50 := by norm_num
    have m := mul_le_mul_of_nonneg_right c W0
    have h1 : E * (1 + 1 / 2 ^ 53) + hornSum Z Bs / 2 ^ 53 ≤
        1 / 2 ^ 50 * hornW Z Bs + 1 / 2 ^ 970 := by
      have h2 := mul_le_mul_of_nonneg_left SW (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
      have h3 : (1 : ℝ) / 2 ^ 980 * (1 + 1 / 2 ^ 53) ≤ 1 / 2 ^ 970 := by norm_num
      rw [hE]; linear_combination m + h2 + h3
    have h4 := mul_le_mul_of_nonneg_left h1 Z4
    have h5 : Z ^ 4 * (1 / 2 ^ 970) ≤ 1 / 2 ^ 970 :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ Z0 Z1)
    linear_combination h4 + h5
  have exp3 : Z * (Z * (Z * E3)) = 1 / 2 ^ 101 * (Z * (Z * (Z * M3))) +
      Z ^ 4 * (E * (1 + 1 / 2 ^ 53) + hornSum Z Bs / 2 ^ 53) + Z * (Z * (Z * (1 / 2 ^ 276))) := by
    rw [hE3]; ring
  have e0 : Z * e1 + 1 / 2 ^ 97 * M + 1 / 2 ^ 275 =
      Z * (Z * (Z * E3)) + 1 / 2 ^ 97 * (M + Z * M1 + Z * (Z * M2)) +
        (1 / 2 ^ 275 + Z * (1 / 2 ^ 275) + Z * (Z * (1 / 2 ^ 275))) := by
    rw [he1, he2]; ring
  rw [show H0 + Z * M1 = M from rfl, e0, exp3]
  have t1 := Zle (1 / 2 ^ 276) (by positivity)
  have t2 := mul_le_of_le_one_left (show (0 : ℝ) ≤ 1 / 2 ^ 275 by positivity) Z1
  have t3 := (mul_le_mul_of_nonneg_left t2 Z0).trans t2
  have tt : (1 : ℝ) / 2 ^ 276 + 3 * (1 / 2 ^ 275) + 1 / 2 ^ 970 ≤ 1 / 2 ^ 270 := by norm_num
  have cm : (1 : ℝ) / 2 ^ 101 + 3 * (1 / 2 ^ 97) ≤ 1 / 2 ^ 95 := by norm_num
  have m := mul_le_mul_of_nonneg_right cm M00
  have Z3' := mul_le_mul_of_nonneg_left Z3 (show (0 : ℝ) ≤ 1 / 2 ^ 101 by norm_num)
  linarith only [main, Z3', ZM1, Z2, t1, t2, t3, tt, m, M00]

end Mathri.Lgamma
