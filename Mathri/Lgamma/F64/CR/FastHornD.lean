/-
The real polynomials of the cells of the fast paths (`Mathri.Lgamma.cell4`), the weighted sums of
their bounds (`hornSum`, `hornW`) and Horner's scheme in binary64 (`hornD_spec`).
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

theorem words_nonneg : ∀ {ws : List Nat} {Bs : List ℝ}, WordsLe ws Bs → ∀ b ∈ Bs, 0 ≤ b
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

end Mathri.Lgamma
