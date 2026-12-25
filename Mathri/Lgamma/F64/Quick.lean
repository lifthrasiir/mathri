/-
The quick kernel of the binary64 `lgamma` on `-1.59 < x < 2.4` (docs/lgamma.md), beside that of
`tgamma` (`Mathri.Tgamma.F64.Quick`), with its reduction:

    (h, l) = the cell of y at z            log Γ(y), y = x, x + 1 or x + 2     (`Mathri.Lgamma.qCell`)
    D + Dl = d₁·d₂                         exactly
    q + o = (h + l) - log |D + Dl|         (`Mathri.Lgamma.qLn`)

`q + o` is within `E_i ≈ 2^-61` of `log |Γ(x)|`, absolutely, the word 13 of the row of the cell. The
word 14 is a threshold `t_i ≥ 2^56·E_i`: where `|q| > t_i`, away from the zeros of `lgamma`, `E_i` is
below a quarter of half an ulp of `q`, enough for `_in` and `_p0`.
-/
module

public import Mathri.Tgamma.F64.Quick
public import Mathri.Lgamma.F64.QuickLn
import Mathri.F64.TwoSum
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Tgamma FloatLib.Floats
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `Dl` with the sign of `D` taken out. -/
def lgQDl (nf : Bool) (x : Binary64) : Binary64 :=
  let Dl := pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) (tgQD x)
  if tgQD x < fw 0 then -Dl else Dl

/-- The difference of the cell `c` and the logarithm `L`. -/
def lgQSub (c L : Binary64 × Binary64) : Binary64 × Binary64 :=
  let t := t2s c.1 (-L.1)
  (t.1, (t.2 + c.2) - L.2)

/-- The kernel. -/
def lgQK (nf : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  lgQSub (qCell nf (row16 T 13 (tgQR x)) (qZ x))
    (qLn nf (ExecFloat.Binary.abs (tgQD x)) (lgQDl nf x))

/-! ## The checks of the table -/

/-- The bound of the kernel's error in the row `ws`, from the fit `tol`, with the roundings of the
ends. -/
def lgQBud (ws : List ℕ) (tol : ℚ) : ℚ :=
  qErr ws + tol + 1 / 2 ^ 66 + 4 / 2 ^ 53 * (qLow ws + 1 / 2 ^ 17)

/-- The sizes of a row, `E_i` and `t_i`. -/
def lgQRowOK (ws : List ℕ) (tol : ℚ) (E t : ℕ) : Bool :=
  qRowOK ws && isFinW E && decide (|dq (ws.getD 0 0)| + qVar ws ≤ 4) &&
    decide (qLow ws ≤ 1 / 2 ^ 9) && decide (0 ≤ tol) && decide (dq E ≤ 1 / 2 ^ 59) &&
    decide (lgQBud ws tol ≤ dq E) && isFinW t && decide (dq t ≤ 1) &&
    decide (4 * (qLow ws + 1 / 2 ^ 17) ≤ dq t) &&
    decide (dq E * (1 + 1 / 2 ^ 30) ≤ dq t / 2 ^ 56)

/-- The checks of a table. -/
structure LgQuickOK (T : List (BitVec 64)) : Prop where
  len : T.length = 1024
  row : ∀ i < 64, ∃ (tol : ℚ) (a : CellP),
    qLgOK (row16 T 13 (BitVec.ofNat 32 i)) (qC i) tol a = true ∧
      lgQRowOK (row16 T 13 (BitVec.ofNat 32 i)) tol
        ((row16 T 16 (BitVec.ofNat 32 i)).getD 13 0)
        ((row16 T 16 (BitVec.ofNat 32 i)).getD 14 0) = true

/-! ## The difference -/

private theorem big {x : ℝ} (h : x ≤ 2 ^ 60) : x ≤ 2 ^ 1000 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem big' {x : ℝ} (h : x ≤ 2 ^ 60) : x ≤ 2 ^ 900 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem sub_spec {c L : Binary64 × Binary64} {l₀ : ℝ} (f1 : Fin64 c.1) (f2 : Fin64 c.2)
    (g1 : Fin64 L.1) (g2 : Fin64 L.2) (h1 : |val c.1| ≤ 4) (h2 : |val c.2| ≤ l₀)
    (hl : l₀ ≤ 1 / 2 ^ 6) (k1 : |val L.1| ≤ 45) (k2 : |val L.2| ≤ 1 / 2 ^ 18) :
    Fin64 (lgQSub c L).1 ∧ Fin64 (lgQSub c L).2 ∧ |val (lgQSub c L).1| ≤ 50 ∧
      |val (lgQSub c L).2| ≤ l₀ + 1 / 2 ^ 17 ∧
      |val (lgQSub c L).1 + val (lgQSub c L).2 - (val c.1 + val c.2 - (val L.1 + val L.2))| ≤
        2 / 2 ^ 53 * (l₀ + 1 / 2 ^ 17) := by
  have l0 : 0 ≤ l₀ := (abs_nonneg _).trans h2
  have kn : |val (-L.1)| ≤ 45 := by rw [val_neg g1, abs_neg]; exact k1
  obtain ⟨a1, a2, v1, e1⟩ := t2s_spec f1 (neg_fin g1) (big' (h1.trans (by norm_num)))
    (big' (kn.trans (by norm_num)))
  have s := (abs_add_le (val c.1) (val (-L.1))).trans (add_le_add h1 kn)
  have r := rerr (val c.1 + val (-L.1))
  rw [← v1] at r
  have m := mul_le_mul_of_nonneg_left s (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  set t := t2s c.1 (-L.1) with ht
  have t2 : |val t.2| ≤ 1 / 2 ^ 47 := by
    have e : val t.2 = -(val t.1 - (val c.1 + val (-L.1))) := by linarith only [e1]
    rw [e, abs_neg]
    have n : (1 : ℝ) / 2 ^ 53 * (4 + 45) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 47 := by norm_num
    linarith only [r, m, n]
  have t1 : |val t.1| ≤ 50 := by
    have n : (1 : ℝ) / 2 ^ 53 * (4 + 45) + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [abs_le_of_sub r, m, n, s]
  have s1 := (abs_add_le (val t.2) (val c.2)).trans (add_le_add t2 h2)
  obtain ⟨b1, -, d1⟩ := op_add a2 f2 (big (s1.trans (by
    have n : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 6 ≤ 2 ^ 60 := by norm_num
    linarith only [hl, n])))
  have m1 := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have o1 : |val (t.2 + c.2)| ≤ l₀ + 1 / 2 ^ 46 := by
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 47 + 1 / 2 ^ 6) + 1 / 2 ^ 1000 + 1 / 2 ^ 47 ≤ 1 / 2 ^ 46 := by
      norm_num
    linarith only [abs_le_of_sub d1, m1, s1, n, hl]
  have s2 := (abs_sub (val (t.2 + c.2)) (val L.2)).trans (add_le_add o1 k2)
  obtain ⟨b2, -, d2⟩ := op_sub b1 g2 (big (s2.trans (by
    have n : (1 : ℝ) / 2 ^ 6 + 1 / 2 ^ 46 + 1 / 2 ^ 18 ≤ 2 ^ 60 := by norm_num
    linarith only [hl, n])))
  have m2 := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  change Fin64 t.1 ∧ Fin64 ((t.2 + c.2) - L.2) ∧ |val t.1| ≤ 50 ∧
    |val ((t.2 + c.2) - L.2)| ≤ l₀ + 1 / 2 ^ 17 ∧
    |val t.1 + val ((t.2 + c.2) - L.2) - (val c.1 + val c.2 - (val L.1 + val L.2))| ≤ _
  refine ⟨a1, b2, t1, ?_, ?_⟩
  · have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 6 + 1 / 2 ^ 46 + 1 / 2 ^ 18) + 1 / 2 ^ 1000 + 1 / 2 ^ 46 +
        1 / 2 ^ 18 ≤ 1 / 2 ^ 17 := by norm_num
    linarith only [abs_le_of_sub d2, m2, s2, n, hl]
  · have e : val t.1 + val ((t.2 + c.2) - L.2) - (val c.1 + val c.2 - (val L.1 + val L.2)) =
        (val ((t.2 + c.2) - L.2) - (val (t.2 + c.2) - val L.2)) +
          (val (t.2 + c.2) - (val t.2 + val c.2)) := by
      rw [val_neg g1] at e1; linarith only [e1]
    rw [e]
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 46 + 1 / 2 ^ 18) + 1 / 2 ^ 1000 + 1 / 2 ^ 53 * (1 / 2 ^ 47) +
        1 / 2 ^ 1000 ≤ 2 / 2 ^ 53 * (1 / 2 ^ 17) := by norm_num
    linarith only [abs_add_le (val ((t.2 + c.2) - L.2) - (val (t.2 + c.2) - val L.2))
      (val (t.2 + c.2) - (val t.2 + val c.2)), d1, d2, m1, m2, n]

/-! ## The kernel -/

private theorem val_zero' : Fin64 (fw 0) ∧ val (fw 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by unfold fw; rw [v]; simp⟩

/-- **The kernel**: `q + o` within `d` of `log |Γ(x)|`, `d` and the roundings of the ends below
`E_i`, and `t_i`. -/
theorem lgQK_spec (nf : Bool) {T : List (BitVec 64)} (hT : LgQuickOK T) {x : Binary64}
    (h : tgQDom x) :
    Fin64 x ∧ (∀ n : ℕ, val x ≠ -(n : ℝ)) ∧
      Fin64 (lgQK nf T x).1 ∧ Fin64 (lgQK nf T x).2 ∧ |val (lgQK nf T x).1| ≤ 50 ∧
      ∃ μ d : ℝ, 1 / 2 ^ 17 ≤ μ ∧ μ ≤ 1 / 2 ^ 8 ∧ |val (lgQK nf T x).2| ≤ μ ∧
        |val (lgQK nf T x).1 + val (lgQK nf T x).2 - (Real.log |Real.Gamma (val x)|)| ≤ d ∧
        Fin64 (fw (tgQW T 13 x)) ∧ d + 2 / 2 ^ 53 * μ ≤ val (fw (tgQW T 13 x)) ∧
        val (fw (tgQW T 13 x)) ≤ 1 / 2 ^ 59 ∧ Fin64 (fw (tgQW T 14 x)) ∧
        4 * μ ≤ val (fw (tgQW T 14 x)) ∧
        val (fw (tgQW T 13 x)) * (1 + 1 / 2 ^ 30) ≤ val (fw (tgQW T 14 x)) / 2 ^ 56 := by
  obtain ⟨fx, hreg, fz, hz, fD, fDl, hD0, hDu, hDl, p12, -, hΓ⟩ := tgQ_red nf h
  have hi : qIx (qJ x) < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨tol, a, hfit, hrow⟩ := hT.row _ hi
  -- the logarithm
  have fA := abs_fin fD
  have vA : val (ExecFloat.Binary.abs (tgQD x)) = |val (tgQD x)| := val_abs fD
  obtain ⟨fz0, vz0⟩ := val_zero'
  obtain ⟨fl', vl', hs⟩ : Fin64 (lgQDl nf x) ∧ |val (lgQDl nf x)| =
      |val (pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) (tgQD x))| ∧
      |val (tgQD x)| + val (lgQDl nf x) =
        |val (tgQD x) + val (pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) (tgQD x))| := by
    set D := tgQD x
    set Dl := pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) D with hDld
    obtain ⟨u1, u2⟩ := abs_le.1 hDl
    have D0 := abs_nonneg (val D)
    have hq : |val D| / 2 ^ 52 ≤ |val D| := div_le_self D0 (by norm_num)
    have hlt : D < fw 0 ↔ val D < 0 := by rw [lt_iff fD fz0, vz0]
    have hdef : lgQDl nf x = if D < fw 0 then -Dl else Dl := rfl
    rw [hdef]
    by_cases hn : val D < 0
    · rw [ite_eq_left (hlt.2 hn)]
      rw [abs_of_neg hn] at hq u1 u2 ⊢
      refine ⟨neg_fin fDl, by rw [val_neg fDl, abs_neg], ?_⟩
      rw [val_neg fDl, abs_of_nonpos (by linarith only [hq, u2])]; ring
    · rw [ite_eq_right (fun c => hn (hlt.1 c))]
      rw [abs_of_nonneg (not_lt.1 hn)] at hq u1 u2 ⊢
      exact ⟨fDl, rfl, by rw [abs_of_nonneg (by linarith only [hq, u1])]⟩
  obtain ⟨g1, g2, k1, k2, k3⟩ := qLn_spec nf fA fl' (by rw [vA]; exact hD0.le)
    (by rw [vA]; exact hDu) (by rw [vA, vl']; exact hDl)
  rw [vA, hs] at k3
  -- the cell
  simp only [lgQRowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hE⟩, hhi⟩, hlow⟩, htol⟩, hE60⟩, hbud⟩, ht⟩, ht1⟩, htl⟩, htE⟩ := hrow
  have hfin : (row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))).all isFinW = true := by
    simp only [qRowOK, Bool.and_eq_true] at hr
    exact hr.1.1.1.1.1.1.1
  obtain ⟨fh, fl, eh, el, ev⟩ := qRow_spec nf hr fz hz
  have hf := qLgOK_spec (qC_gt _) hfit hfin hz
  have hcc : ((qC (qIx (qJ x)) : ℚ) : ℝ) = ((qIx (qJ x) : ℝ) + 13) / 32 := by
    unfold qC; push_cast; ring
  rw [hcc, hΓ] at hf
  have G0 : Real.Gamma (val x) ≠ 0 := Real.Gamma_ne_zero hreg
  have hlog : Real.log (Real.Gamma (val x) * (val (tgQD x) +
      val (pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) (tgQD x)))) =
      Real.log |Real.Gamma (val x)| + Real.log |val (tgQD x) +
        val (pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) (tgQD x))| := by
    rw [Real.log_mul G0 p12, Real.log_abs, Real.log_abs]
  rw [hlog] at hf
  have w0 := (val_word_dq hfin 0).2
  rw [w0] at ev
  have eK : lgQK nf T x = lgQSub (qCell nf (row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))) (qZ x))
      (qLn nf (ExecFloat.Binary.abs (tgQD x)) (lgQDl nf x)) := by
    unfold lgQK; rw [row16_mod hT.len]
  have e13 : tgQW T 13 x = (row16 T 16 (BitVec.ofNat 32 (qIx (qJ x)))).getD 13 0 := by
    unfold tgQW; rw [row16_mod hT.len]
  have e14 : tgQW T 14 x = (row16 T 16 (BitVec.ofNat 32 (qIx (qJ x)))).getD 14 0 := by
    unfold tgQW; rw [row16_mod hT.len]
  rw [eK, e13, e14]
  set ws := row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))
  set E := (row16 T 16 (BitVec.ofNat 32 (qIx (qJ x)))).getD 13 0
  set t := (row16 T 16 (BitVec.ofNat 32 (qIx (qJ x)))).getD 14 0
  set c := qCell nf ws (qZ x)
  set L := qLn nf (ExecFloat.Binary.abs (tgQD x)) (lgQDl nf x)
  obtain ⟨fE, vE⟩ := of_decodes (decodes_dq hE)
  have vE' : val (fw E) = (dq E : ℝ) := vE
  obtain ⟨ft, vt⟩ := of_decodes (decodes_dq ht)
  have vt' : val (fw t) = (dq t : ℝ) := vt
  have hc1 : |val c.1| ≤ 4 := by
    have h1 := (Rat.cast_le (K := ℝ)).2 hhi
    push_cast at h1
    linarith only [abs_le_of_sub ev, h1]
  have hlowR : ((qLow ws : ℚ) : ℝ) ≤ 1 / 2 ^ 9 := by
    have := (Rat.cast_le (K := ℝ)).2 hlow; push_cast at this; exact this
  have l0 : (0 : ℝ) ≤ qLow ws := (abs_nonneg _).trans el
  obtain ⟨fq, fo, hq, ho, hqo⟩ := sub_spec fh fl g1 g2 hc1 el (hlowR.trans (by norm_num)) k1 k2
  refine ⟨fx, hreg, fq, fo, hq, (qLow ws : ℝ) + 1 / 2 ^ 17,
    (qErr ws : ℝ) + tol + 1 / 2 ^ 66 + 2 / 2 ^ 53 * (qLow ws + 1 / 2 ^ 17), by linarith only [l0], ?_,
    ho, ?_, fE, ?_, ?_, ft, ?_, ?_⟩
  · have n : (1 : ℝ) / 2 ^ 9 + 1 / 2 ^ 17 ≤ 1 / 2 ^ 8 := by norm_num
    linarith only [hlowR, n]
  · rw [abs_le] at hqo k3 eh hf ⊢
    constructor
    · linarith only [hqo.1, k3.2, eh.1, hf.1]
    · linarith only [hqo.2, k3.1, eh.2, hf.2]
  · rw [vE']
    have := (Rat.cast_le (K := ℝ)).2 hbud
    unfold lgQBud at this
    push_cast at this
    linarith only [this]
  · rw [vE']
    have := (Rat.cast_le (K := ℝ)).2 hE60
    push_cast at this
    exact this
  · rw [vt']
    have := (Rat.cast_le (K := ℝ)).2 htl
    push_cast at this
    exact this
  · rw [vE', vt']
    have := (Rat.cast_le (K := ℝ)).2 htE
    push_cast at this
    exact this

end Mathri.Lgamma
