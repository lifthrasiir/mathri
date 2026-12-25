/-
The binary64 kernels of `lambertw0f` and `lambertwm1f`, their model and their error:

* `rowK T at z`: `y/16` from the row `at` of the table, on `v = z·2^(2-e) - C`: within `2^-32` of
  the certificate's polynomial at the exact argument, when `z` is close to it (`rowK_spec`);
* `smallK t`: `-W` around `-1/e` in `t = ±√(2(e·x + 1))`, `|t| ≤ 1/2` (`smallK_spec`);
* `zeroK x = x·q(x)`: `W₀` for `|x| ≤ 1/8` (`zeroK_spec`).

The programs round to binary32: errors of `2^-30` or so suffice, and the checks have that much room.
-/
module

public import Mathri.Special.Lambertw0.Check
public import Mathri.Special.Erfinv.F64.Kernel
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.Special.Erfinv.F64.Tail

@[expose] public section

namespace Mathri.Special.Lambertw0

open Mathri.Real Mathri.F64 Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

/-! ## The rows -/

/-- The words `c₁ … c₁₀` of the row `i`. -/
def wW (T : List (BitVec 64)) (i : ℕ) : List ℕ := (List.range 10).map fun k => tw T i (k + 3)

/-- `y/16` from the row `i`. -/
def rowK (T : List (BitVec 64)) (i : ℕ) (z : Binary64) : Binary64 :=
  polyK (z * f64w (tw T i 0) - f64w (tw T i 1)) (tw T i 2) (wW T i)

/-- The checks of the row `at` against the certificate `e` of the cell `i`. -/
def rowOK (T : List (BitVec 64)) (at_ i : ℕ) (e : WCell) : Bool :=
  let cs := dq (tw T at_ 2) :: (wW T at_).map dq
  let c := e.P.headD 0
  e.ok && decodes (tw T at_ 0) (1 / e.κ) && decodes (tw T at_ 1) e.C &&
    wordsOK (tw T at_ 2) (wW T at_) && decide (e.κ = rκ i) && decide (e.C = rC i) &&
    decide (e.r = 1 / 8 + 1 / 2 ^ 16) && decide (e.P = psmul 16 cs) &&
    decide (plip cs e.r / 2 ^ 38 + polyE e.r ((wW T at_).map dq) + 7 / 2 ^ 52 ≤ 1 / 2 ^ 36) &&
    decide (c + e.r * pabs e.P.tail e.r ≤ 109) && decide (2 * e.b + e.L * e.r ≤ 1 / 2 ^ 34) &&
    decide (e.σ = 1 ∨ (1 < c ∧ 3 / 2 ≤ plow e.P e.r) ∨ (c < 1 ∧ c + e.r * pabs e.P.tail e.r ≤ 3 / 4))

theorem pv_le_head {r : ℚ} {v : ℝ} (hv : |v| ≤ r) (p : List ℚ) :
    pv p v ≤ (p.headD 0 + r * pabs p.tail r : ℚ) := by
  cases p with
  | nil => simp [pabs]
  | cons c cs =>
    have h := abs_pv_le hv cs
    have hr : (0 : ℝ) ≤ r := (abs_nonneg v).trans hv
    have h1 : |v * pv cs v| ≤ r * pabs cs r := by
      rw [abs_mul]; exact mul_le_mul hv h (abs_nonneg _) hr
    simp only [pv_cons, List.headD_cons, List.tail_cons]; push_cast
    linarith only [(abs_le.1 h1).2]

/-- The row of `z`, from two words around it. -/
theorem rowI_cell {s : Binary64} (fs : Fin64 s) {a b : ℕ} (ha : 0x3fe0000000000000 ≤ a) (hab : a < b)
    (hb : b ≤ 0x4090000000000000) (hb2 : b % 2 ^ 49 = 0) (h0 : wordAbs a ≤ val s) (h1 : val s < wordAbs b) :
    a / 2 ^ 49 - 8176 ≤ rowI s ∧ rowI s < b / 2 ^ 49 - 8176 ∧
      |val s / rκ (rowI s) - rC (rowI s)| ≤ 1 / 8 := by
  have hpos : 0 < val s := (wordAbs_pos _).trans_le h0
  have habs : |val s| = val s := abs_of_pos hpos
  set W := ExecFloat.Binary.toNatBits s with hW
  have hlt := toNatBits_lt64 s
  have hsg : W < 2 ^ 63 := by
    by_contra hge
    have := (val_word_sign s fs).2.1 (by omega)
    linarith only [this, hpos]
  have hmod : W % 2 ^ 63 = W := Nat.mod_eq_of_lt hsg
  have w0 : a ≤ W := by
    by_contra hge
    have := (word_cmp fs (c := a) (by omega)).1 (by rw [hmod]; omega)
    rw [habs] at this; linarith only [this, h0]
  have w1 : W < b := by
    by_contra hge
    have := word_ge fs (c := b) (by omega) (by rw [hmod]; exact hge)
    rw [habs] at this; linarith only [this, h1]
  have hv := val_word fs (by rw [hmod]; omega)
  rw [hmod, ite_eq_left hsg, one_mul] at hv
  have hi : rowI s = W / 2 ^ 49 - 8176 := rfl
  refine ⟨by omega, by omega, ?_⟩
  set i := rowI s
  obtain ⟨F, hF⟩ : ∃ F, F = W % 2 ^ 52 := ⟨_, rfl⟩
  have hE : W / 2 ^ 52 = 1022 + i / 8 := by omega
  have hF1 : i % 8 * 2 ^ 49 ≤ F := by omega
  have hF2 : F < (i % 8 + 1) * 2 ^ 49 := by omega
  have hq : val s / rκ i = (2 ^ 52 + (F : ℝ)) / 2 ^ 51 := by
    rw [hv]; unfold wordAbs rκ
    rw [hE, ← hF]
    have : ((1022 + i / 8 : ℕ) : ℤ) - 1075 = ((i / 8 : ℕ) : ℤ) - 53 := by push_cast; ring
    rw [this, zpow_sub₀ (by norm_num), zpow_natCast]
    push_cast
    field_simp
    norm_num
    ring
  rw [hq]
  have hF1' : ((i % 8 : ℕ) : ℝ) * 2 ^ 49 ≤ F := by exact_mod_cast hF1
  have hF2' : (F : ℝ) ≤ (((i % 8 : ℕ) : ℝ) + 1) * 2 ^ 49 := by exact_mod_cast hF2.le
  unfold rC
  push_cast
  rw [abs_le]
  constructor
  · linarith only [hF1']
  · linarith only [hF2']

/-- **A checked row**, at a `z` within `2^-40·κ` of the exact `ζ`. -/
theorem rowK_spec {T : List (BitVec 64)} {at_ i : ℕ} {e : WCell} (h : rowOK T at_ i e = true)
    {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1024)
    (hi : |val z / rκ i - rC i| ≤ 1 / 8) {ζ : ℝ} (hζ : |val z - ζ| ≤ 1 / 2 ^ 40 * rκ i) :
    ∃ v : ℝ, |v| ≤ e.r ∧ (e.κ : ℝ) * (e.C + v) = ζ ∧ 0 < pv e.P v ∧ pv e.P v ≤ 109 ∧
      (e.σ = 1 ∨ (1 < e.P.headD 0 ∧ 3 / 2 ≤ pv e.P v) ∨ (e.P.headD 0 < 1 ∧ pv e.P v ≤ 3 / 4)) ∧
      |Real.log (pv e.P v) + e.σ * pv e.P v + e.A v| ≤ 1 / 2 ^ 34 ∧
      Fin64 (rowK T at_ z) ∧ |16 * val (rowK T at_ z) - pv e.P v| ≤ 1 / 2 ^ 32 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hq⟩, hC⟩, hw⟩, hκi⟩, hCi⟩, hr⟩, hP⟩, hB⟩, h95⟩, hbL⟩, hside⟩ := h
  obtain ⟨fq, vq⟩ := of_decodes hq
  obtain ⟨fC, vC⟩ := of_decodes hC
  set cs := dq (tw T at_ 2) :: (wW T at_).map dq with hcs
  rw [← hκi, ← hCi] at hi
  rw [← hκi] at hζ
  have hκ4 : (1 : ℝ) / 4 ≤ e.κ := by
    rw [hκi]; unfold rκ; push_cast
    have : (1 : ℝ) ≤ 2 ^ (i / 8) := one_le_pow₀ (by norm_num)
    linarith only [this]
  have hκ : (0 : ℝ) < e.κ := by linarith only [hκ4]
  have hC5 : (0 : ℝ) ≤ e.C ∧ (e.C : ℝ) ≤ 5 := by
    rw [hCi]; unfold rC
    have : ((i % 8 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (by omega : i % 8 ≤ 7)
    have h0 : (0 : ℝ) ≤ ((i % 8 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at this h0 ⊢; constructor <;> linarith only [this, h0]
  have hr' : (e.r : ℝ) = 1 / 8 + 1 / 2 ^ 16 := by rw [hr]; push_cast; norm_num
  have hq4 : |val (f64w (tw T at_ 0))| ≤ 4 := by
    rw [vq]; push_cast
    rw [abs_of_pos (by positivity), div_le_iff₀ hκ]; linarith only [hκ4]
  obtain ⟨fm, em, am⟩ := rn_mul fz fq hz hq4 (by norm_num)
  obtain ⟨fv, ev, -⟩ := rn_sub fm fC am (B := 5) (by rw [vC, abs_of_nonneg hC5.1]; exact hC5.2) (by norm_num)
  have em' := weaken_η em
  have ev' := weaken_η ev
  rw [vq] at em'
  rw [vC] at ev'
  have hzq : val z * ((1 / e.κ : ℚ) : ℝ) = val z / e.κ := by push_cast; ring
  rw [hzq] at em'
  set m := val z / (e.κ : ℝ) with hm
  obtain ⟨i1, i2⟩ := abs_le.1 hi
  have hm6 : |m| ≤ 6 := by rw [abs_le]; constructor <;> linarith only [i1, i2, hC5.1, hC5.2]
  have em2 : |val (z * f64w (tw T at_ 0)) - m| ≤ 1 / 2 ^ 49 := by linarith only [em', hm6]
  have hmC : |val (z * f64w (tw T at_ 0)) - e.C| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.1 em2
    rw [abs_le]; constructor <;> linarith only [a, b, i1, i2]
  set v := z * f64w (tw T at_ 0) - f64w (tw T at_ 1) with hvd
  have hv1 : |val v - (m - e.C)| ≤ 1 / 2 ^ 48 := by
    obtain ⟨a, b⟩ := abs_le.1 em2
    obtain ⟨c, d⟩ := abs_le.1 (ev'.trans (add_le_add_left (mul_le_mul_of_nonneg_left hmC (by norm_num)) _))
    rw [abs_le]; constructor <;> linarith only [a, b, c, d]
  obtain ⟨a1, a2⟩ := abs_le.1 hv1
  have hv : |val v| ≤ e.r := by
    rw [hr', abs_le]; constructor <;> linarith only [a1, a2, i1, i2]
  set v' := ζ / e.κ - e.C with hv'
  have hδ : |v' - (m - e.C)| ≤ 1 / 2 ^ 40 := by
    have e1 : v' - (m - e.C) = -((val z - ζ) / e.κ) := by rw [hv', hm]; ring
    rw [e1, abs_neg, abs_div, abs_of_pos hκ, div_le_iff₀ hκ]; exact hζ
  obtain ⟨b1, b2⟩ := abs_le.1 hδ
  have hvr : |v'| ≤ e.r := by
    rw [hr', abs_le]; constructor <;> linarith only [b1, b2, i1, i2]
  have hdv : |v' - val v| ≤ 1 / 2 ^ 38 := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]
  obtain ⟨c1, c2, c3⟩ := WCell.spec hok hvr
  have hup := pv_le_head hvr e.P
  have h95' := (Rat.cast_le (K := ℝ)).2 h95
  have hr0 : (0 : ℚ) ≤ e.r := by rw [hr]; norm_num
  have hbL' := (Rat.cast_le (K := ℝ)).2 hbL
  have hL0 : (0 : ℝ) ≤ e.L := by
    have hk := hok
    simp only [WCell.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hD := hk.1.1.2
    have p1 : 0 < plow e.P e.r * plow e.M e.r := mul_pos hk.1.1.1.1.1.2 hk.1.1.1.1.2
    have p2 := pabs_nonneg hr0 (dPoly e.σ e.P e.N e.M)
    have : 0 ≤ e.L := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg p1
      linarith only [this, p2, hD]
    exact_mod_cast this
  obtain ⟨fr, er⟩ := polyK_spec hw hr0 (by rw [hr]; norm_num) fv hv
  refine ⟨v', hvr, by rw [hv']; field_simp; ring, c2, by push_cast at hup h95'; linarith only [hup, h95'],
    ?_, ?_, fr, ?_⟩
  · rcases hside with k | k | k
    · exact Or.inl k
    · refine Or.inr (Or.inl ⟨k.1, le_trans ?_ c1⟩)
      have := (Rat.cast_le (K := ℝ)).2 k.2; push_cast at this; exact this
    · refine Or.inr (Or.inr ⟨k.1, hup.trans ?_⟩)
      have := (Rat.cast_le (K := ℝ)).2 k.2; push_cast at this ⊢; exact this
  · refine c3.trans ?_
    have := mul_le_mul_of_nonneg_left hvr hL0
    push_cast at hbL'; linarith only [this, hbL']
  · -- the evaluation
    have hPv : pv e.P v' = 16 * pv cs v' := by rw [hP, pv_psmul]; push_cast; ring
    have hpl : (0 : ℝ) ≤ plip cs e.r := by exact_mod_cast plip_nonneg hr0 cs
    have h1 := (abs_pv_sub_le hvr hv cs).trans (mul_le_mul_of_nonneg_left hdv hpl)
    rw [abs_sub_comm] at h1
    have h2 := er _ _ h1
    have hB' := (Rat.cast_le (K := ℝ)).2 hB
    push_cast at hB'
    have hy : |pv cs v'| ≤ 7 := by
      have : 0 < 16 * pv cs v' := by rw [← hPv]; exact c2
      rw [abs_of_pos (by linarith only [this])]
      push_cast at hup h95'
      linarith only [hup, h95', hPv]
    have hη := η_le
    change |16 * val (polyK v _ _) - _| ≤ _
    rw [hPv, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    set Bs : ℝ := plip cs e.r * (1 / 2 ^ 38) + polyE e.r ((wW T at_).map dq) with hBs
    have hBs1 : Bs + 7 / 2 ^ 52 ≤ 1 / 2 ^ 36 := by rw [hBs]; linarith only [hB']
    have hsum : |pv cs v'| + Bs ≤ 8 := by linarith only [hy, hBs1]
    have h3 : u * (|pv cs v'| + Bs) ≤ 1 / 2 ^ 53 * 8 := by
      rw [u_val]; exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    generalize u * (|pv cs v'| + Bs) = q at h2 h3
    generalize η = H at h2 hη
    linarith only [h2, h3, hBs1, hη]

/-! ## Around `-1/e` -/

/-- `-W` in `t`. -/
def smallK (S : List ℕ) (t : Binary64) : Binary64 := polyK t (S.getD 0 0) (S.drop 1)

/-- The checks of `S` against its certificate, the cell `t = v`. -/
def smallOK (S : List ℕ) (e : WCell) : Bool :=
  e.ok && wordsOK (S.getD 0 0) (S.drop 1) && decide (e.P = dq (S.getD 0 0) :: (S.drop 1).map dq) &&
    decide (e.kind = 1) && decide (e.σ = -1) && decide (e.κ = 1) && decide (e.C = 0) &&
    decide (e.r = 1 / 2) && decide (e.b = 0) && decide (0 ≤ e.L) && decide (e.L ≤ 1 / 2 ^ 38) &&
    decide (e.P.headD 0 = 1) &&
    decide (plip e.P (1 / 2) / 2 ^ 36 + polyE (1 / 2) ((S.drop 1).map dq) + 12 / 2 ^ 53 ≤ 1 / 2 ^ 32) &&
    decide (e.P.tail.headD 0 + 1 / 2 * pabs e.P.tail.tail (1 / 2) ≤ -(1 / 2))

/-- **Around `-1/e`**: at `t̂` within `2^-36` of `t`, `0 < |t| ≤ 1/2`: the polynomial `p`, on its side
of `1`, solves the equation up to `2^-38·|t|`. -/
theorem smallK_spec {S : List ℕ} {e : WCell} (h : smallOK S e = true) {t : Binary64} (ft : Fin64 t)
    (ht : |val t| ≤ 1 / 2) {τ : ℝ} (hτ : |τ| ≤ 1 / 2) (hd : |val t - τ| ≤ 1 / 2 ^ 36) :
    ∃ p : ℝ, 0 < p ∧ (0 ≤ τ → p ≤ 1 - τ / 2) ∧ (τ ≤ 0 → 1 - τ / 2 ≤ p) ∧
      |Real.log p - p + (1 - Real.log (1 - τ ^ 2 / 2))| ≤ 1 / 2 ^ 38 * |τ| ∧
      Fin64 (smallK S t) ∧ |val (smallK S t) - p| ≤ 1 / 2 ^ 32 := by
  simp only [smallOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hw⟩, hP⟩, hk⟩, hσ⟩, hκ⟩, hC⟩, hr⟩, hb⟩, hL0⟩, hL⟩, hP1⟩, hB⟩, hs⟩ := h
  have half : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by push_cast; ring
  have hτ' : |τ| ≤ ((1 / 2 : ℚ) : ℝ) := by rw [half]; exact hτ
  have ht' : |val t| ≤ ((1 / 2 : ℚ) : ℝ) := by rw [half]; exact ht
  obtain ⟨-, c2, c3⟩ := WCell.spec hok (v := τ) (by rw [hr]; exact hτ')
  have hA : e.A τ = 1 - Real.log (1 - τ ^ 2 / 2) := by
    simp only [WCell.A, hk, hκ, hC, one_ne_zero, ite_false]; push_cast
    rw [show (1 : ℝ) * (0 + τ) = τ by ring]
  rw [hA, hσ, hb] at c3
  have hL' : (e.L : ℝ) ≤ 1 / 2 ^ 38 := by
    have := (Rat.cast_le (K := ℝ)).2 hL; push_cast at this; exact this
  -- the side
  have hsplit : pv e.P τ = 1 + τ * pv e.P.tail τ := by
    rw [hP] at hP1 ⊢
    simp only [List.headD_cons] at hP1
    simp only [pv_cons, List.tail_cons, hP1]; push_cast; ring
  have htail := pv_le_head hτ' e.P.tail
  have hs' := (Rat.cast_le (K := ℝ)).2 hs
  have hneg : pv e.P.tail τ ≤ -(1 / 2) := by push_cast at htail hs'; linarith only [htail, hs']
  obtain ⟨fr, er⟩ := polyK_spec hw (r := 1 / 2) (by norm_num) (by norm_num) ft ht'
  refine ⟨pv e.P τ, c2, fun h0 => ?_, fun h0 => ?_, ?_, fr, ?_⟩
  · rw [hsplit]; have := mul_le_mul_of_nonneg_left hneg h0; linarith only [this]
  · rw [hsplit]; have := mul_le_mul_of_nonpos_left hneg h0; linarith only [this]
  · have := mul_le_mul_of_nonneg_right hL' (abs_nonneg τ)
    push_cast at c3
    rw [show Real.log (pv e.P τ) - pv e.P τ + (1 - Real.log (1 - τ ^ 2 / 2)) =
      Real.log (pv e.P τ) + -1 * pv e.P τ + (1 - Real.log (1 - τ ^ 2 / 2)) by ring]
    linarith only [c3, this]
  · rw [← hP] at er
    have hpl : (0 : ℝ) ≤ plip e.P (1 / 2) := by exact_mod_cast plip_nonneg (by norm_num) e.P
    have h1 := (abs_pv_sub_le ht' hτ' e.P).trans (mul_le_mul_of_nonneg_left hd hpl)
    have h2 := er _ _ h1
    have hB' := (Rat.cast_le (K := ℝ)).2 hB
    push_cast at hB'
    have hp2 : |pv e.P τ| ≤ 9 := by
      have a := (abs_pv_sub_le hτ' (y := 0) (by rw [abs_zero, half]; norm_num) e.P)
      have b : pv e.P 0 = 1 := by
        rw [hP] at hP1 ⊢
        simp only [List.headD_cons] at hP1
        simp only [pv_cons, hP1]; push_cast; ring
      rw [b, sub_zero] at a
      have hpl2 : (plip e.P (1 / 2) : ℝ) ≤ 16 := by
        have q : (0 : ℝ) ≤ polyE (1 / 2) ((S.drop 1).map dq) := by
          have : 0 ≤ polyE (1 / 2) ((S.drop 1).map dq) := by
            unfold polyE
            have a := Mathri.Exp10m1.hornerE_nonneg (1 / 2) (by norm_num) ((S.drop 1).map dq)
            have b := Mathri.Exp10m1.hornerB_nonneg (1 / 2) (by norm_num) ((S.drop 1).map dq)
            positivity
          exact_mod_cast this
        linarith only [hB', q]
      have c := mul_le_mul hpl2 hτ (abs_nonneg τ) (by norm_num)
      have d := abs_sub_abs_le_abs_sub (pv e.P τ) 1
      rw [abs_one] at d
      linarith only [a, c, d]
    have hη := η_le
    set Bs : ℝ := plip e.P (1 / 2) * (1 / 2 ^ 36) + polyE (1 / 2) ((S.drop 1).map dq) with hBs
    have hBs1 : Bs + 12 / 2 ^ 53 ≤ 1 / 2 ^ 32 := by rw [hBs]; linarith only [hB']
    have h3 : u * (|pv e.P τ| + Bs) ≤ 1 / 2 ^ 53 * 10 := by
      rw [u_val]; exact mul_le_mul_of_nonneg_left (by linarith only [hp2, hBs1]) (by norm_num)
    generalize u * (|pv e.P τ| + Bs) = q at h2 h3
    change |val (polyK t _ _) - _| ≤ _
    generalize η = H at h2 hη
    linarith only [h2, h3, hBs1, hη]

/-! ## Near zero -/

/-- The coefficients of `p(4·x)`. -/
def dil4 : List ℚ → List ℚ
  | [] => []
  | c :: cs => c :: psmul 4 (dil4 cs)

theorem pv_dil4 (x : ℝ) : ∀ p : List ℚ, pv (dil4 p) x = pv p (4 * x)
  | [] => rfl
  | c :: cs => by simp only [dil4, pv_cons, pv_psmul, pv_dil4 x cs]; push_cast; ring

/-- `4`. -/
def w4 : ℕ := 0x4010000000000000

/-- `W₀ x` for `|x| ≤ 1/8`: the polynomial in `4·x`, whose coefficients stay below `8`. -/
def zeroK (Z : List ℕ) (x : Binary64) : Binary64 :=
  x * polyK (f64w w4 * x) (Z.getD 0 0) (Z.drop 1)

/-- The checks of `Z`. -/
def zeroOK (Z : List ℕ) (L : ℚ) : Bool :=
  let q := dil4 (dq (Z.getD 0 0) :: (Z.drop 1).map dq)
  wordsOK (Z.getD 0 0) (Z.drop 1) && qOK q (1 / 8) L && decide (0 ≤ L) && decide (L ≤ 1 / 2 ^ 34) &&
    decide (3 / 4 ≤ plow q (1 / 8)) && decide (q.headD 0 + 1 / 8 * pabs q.tail (1 / 8) ≤ 5 / 4) &&
    decide (polyE (1 / 2) ((Z.drop 1).map dq) ≤ 1 / 2 ^ 40)

/-- **Near zero**: within `2^-28·|x|` of `x·b`, `b > 0` the solution of `log b + x·b = 0`. -/
theorem zeroK_spec {Z : List ℕ} {L : ℚ} (h : zeroOK Z L = true) {x : Binary64} (fx : Fin64 x)
    (hx : |val x| ≤ 1 / 8) {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 2) (h0 : Real.log b + val x * b = 0) :
    Fin64 (zeroK Z x) ∧ |val (zeroK Z x) - val x * b| ≤ 1 / 2 ^ 29 * |val x| + η ∧ 1 / 2 ≤ b := by
  simp only [zeroOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hw, hq⟩, hL0⟩, hL⟩, hlo⟩, hhi⟩, hE⟩ := h
  set q := dil4 (dq (Z.getD 0 0) :: (Z.drop 1).map dq) with hqd
  have e8 : ((1 / 8 : ℚ) : ℝ) = 1 / 8 := by push_cast; ring
  have hx' : |val x| ≤ ((1 / 8 : ℚ) : ℝ) := by rw [e8]; exact hx
  obtain ⟨p0, pS⟩ := qOK_spec hq hx'
  have hup := (pv_le_head hx' q).trans ((Rat.cast_le (K := ℝ)).2 hhi)
  have hdn := ((Rat.cast_le (K := ℝ)).2 hlo).trans (plow_le hx' q)
  push_cast at hup hdn
  have hL' : (L : ℝ) ≤ 1 / 2 ^ 34 := by
    have := (Rat.cast_le (K := ℝ)).2 hL; push_cast at this; exact this
  have hS := near_ratio p0 hb (by linarith only [hup]) hb2 hx rfl h0
  have hS2 : |Real.log (pv q (val x)) + val x * pv q (val x)| ≤ 1 / 2 ^ 34 := by
    refine pS.trans ?_
    calc (L : ℝ) * |val x| ≤ 1 / 2 ^ 34 * 1 :=
          mul_le_mul hL' (by linarith only [hx]) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  -- `4·x`, exact
  obtain ⟨f4, v4⟩ := of_decodes (w := w4) (q := 4) (by decide +kernel)
  push_cast at v4
  obtain ⟨f4x, -, -⟩ := rn_mul f4 fx (A := 4) (B := 1 / 8) (by rw [v4]; norm_num) hx (by norm_num)
  have v4x : val (f64w w4 * x) = 4 * val x := by
    rw [mul_exact f4x, v4]
    obtain ⟨m, e, hme, hm, he⟩ := onGrid_val fx
    rw [v4, hme]
    exact ⟨m, e + 2, by rw [zpow_add₀ (by norm_num)]; norm_num; ring, hm, by omega⟩
  obtain ⟨fr, er⟩ := polyK_spec hw (r := 1 / 2) (by norm_num) (by norm_num) f4x (by
    rw [v4x, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; push_cast; linarith only [hx])
  have h1 := er b (1 / 2 ^ 32) (by
    rw [v4x, ← pv_dil4]
    change |pv q (val x) - b| ≤ _
    linarith only [hS, hS2])
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  rw [abs_of_pos hb] at h1
  have hη := η_le
  have h3 : u * (b + (1 / 2 ^ 32 + polyE (1 / 2) ((Z.drop 1).map dq))) ≤ 1 / 2 ^ 53 * 3 := by
    rw [u_val]; exact mul_le_mul_of_nonneg_left (by linarith only [hb2, hE']) (by norm_num)
  set r := polyK (f64w w4 * x) (Z.getD 0 0) (Z.drop 1)
  have h2 : |val r - b| ≤ 1 / 2 ^ 31 := by linarith only [h1, h3, hE', hη]
  obtain ⟨r1, r2⟩ := abs_le.1 h2
  obtain ⟨fm, em, -⟩ := rn_mul fx fr hx (B := 3) (by rw [abs_le]; constructor <;> linarith only [r1, r2, hb, hb2])
    (by norm_num)
  have hb1 : 1 / 2 ≤ b := by
    have a := (abs_le.1 hS).2
    linarith only [a, hS2, hdn]
  refine ⟨fm, ?_, hb1⟩
  have e1 : |val x * val r - val x * b| ≤ 1 / 2 ^ 31 * |val x| := by
    rw [← mul_sub, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have e2 : |val x * val r| ≤ 3 * |val x| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [r1, r2, hb, hb2]) (abs_nonneg _)
  have e3 : u * |val x * val r| ≤ 1 / 2 ^ 53 * (3 * |val x|) := by
    rw [u_val]; exact mul_le_mul_of_nonneg_left e2 (by norm_num)
  have e4 := abs_sub_le (val (x * r)) (val x * val r) (val x * b)
  change |val (x * r) - _| ≤ _
  generalize u * |val x * val r| = q at em e3
  generalize η = H at em ⊢
  linarith only [e1, e3, e4, em, abs_nonneg (val x)]

end Mathri.Special.Lambertw0
