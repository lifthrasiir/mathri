/-
The quick kernel of the binary64 `tgamma` on `-1.59 < x < 2.4` (docs/tgamma.md): with the reduction of
`Mathri.Lgamma.F64.QuickRed`, a cell of `Γ` on `[13/32, 77/32)` and one reciprocal,

    (h, l) = the cell of y at z                 Γ(y), y = x, x + 1 or x + 2     (`Mathri.Lgamma.qCell`)
    D + Dl = d₁·d₂                              exactly; `|D| > 2^-60`, so `x` is no pole
    (q, o) = (h + l)/(D + Dl)                   (`Mathri.Tgamma.qDiv`)

`q + o` is within `E_i·|q|` of `Γ(x)`, `E_i ≈ 2^-61` a word of the row of the cell. The rows are 16
words: the 13 of the cell, `E_i`, the word of the neighbour test, and a zero.

`tgQShellIR` is the program: `e` on the kernel's value, `slow` where the kernel does not apply;
`_cr`, `_in` and `_p0` differ in `e` and `slow` only. `nf`: without FMA.
-/
module

public import Mathri.Lgamma.F64.QuickRed
public import Mathri.Lgamma.F64.QuickCheck
public import Mathri.Lgamma.F64.CR.FastIRKer
public import Mathri.Tgamma.F64.QuickDiv
public import Mathri.Tgamma.F32.CR.Estrin.Fn
public import Mathri.F64.NbrS
import Mathri.F64.Abs
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma FloatLib.Floats
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The row of `x`. -/
def tgQR (x : Binary64) : BitVec 32 := (qI (qJ x)).setWidth 32

/-- The divisor. -/
def tgQD (x : Binary64) : Binary64 := qD1 (qJ x) x * qD2 (qJ x) x

/-- Where the kernel applies. -/
def tgQDom (x : Binary64) : Prop :=
  (qJ x).toNat < 128 ∧ fw 0x3c30000000000000 < ExecFloat.Binary.abs (tgQD x)

instance (x : Binary64) : Decidable (tgQDom x) := by unfold tgQDom; infer_instance

/-- The kernel. -/
def tgQK (nf : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let c := qCell nf (row16 T 13 (tgQR x)) (qZ x)
  qDiv nf c.1 c.2 (tgQD x) (pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) (tgQD x))

/-- The word `k` of the row of `x`. -/
def tgQW (T : List (BitVec 64)) (k : ℕ) (x : Binary64) : ℕ := (row16 T 16 (tgQR x)).getD k 0

/-! ## The checks of the table -/

/-- The bound of the kernel's error in the row `ws`, from the fit `tol`: relative to `|h/D|`. -/
def tgQBud (ws : List ℕ) (tol : ℚ) : ℚ :=
  let hlo := |dq (ws.getD 0 0)| - qVar ws
  (qErr ws + tol) / hlo * (1 + 1 / 2 ^ 40) + 62 / 10 * (qLow ws / hlo) / 2 ^ 53 + 1 / 2 ^ 95

/-- The sizes of a row, and `E_i`: above the error and the roundings of `o ± e`. -/
def tgQRowOK (ws : List ℕ) (tol : ℚ) (E K : ℕ) : Bool :=
  let c0 := dq (ws.getD 0 0)
  let hlo := |c0| - qVar ws
  let lam := qLow ws / hlo
  qRowOK ws && isFinW E && decide (0 < c0) && decide (1 / 4 ≤ hlo) && decide (|c0| + qVar ws ≤ 4) &&
    decide (lam ≤ 1 / 2 ^ 7) && decide (0 ≤ tol) &&
    decide (dq E ≤ 1 / 2 ^ 50) &&
    decide ((tgQBud ws tol + 12 / 10 * lam / 2 ^ 53 + 1 / 2 ^ 90) * (1 + 1 / 2 ^ 40) ≤
      dq E) &&
    decide (53 * 2 ^ 52 < K) && decide (K ≤ 53 * 2 ^ 52 + 2 ^ 51) &&
    decide ((tgQBud ws tol + 12 / 10 * lam / 2 ^ 53 + 1 / 2 ^ 90) * (1 + 1 / 2 ^ 40) ≤
      ((K - 53 * 2 ^ 52 : ℕ) : ℚ) / 2 ^ 107)

/-- The checks of a table. -/
structure TgQuickOK (T : List (BitVec 64)) : Prop where
  len : T.length = 1024
  row : ∀ i < 64, ∃ (tol : ℚ) (a : CellP),
    qTgOK (row16 T 13 (BitVec.ofNat 32 i)) (qC i) tol a = true ∧
      tgQRowOK (row16 T 13 (BitVec.ofNat 32 i)) tol ((row16 T 16 (BitVec.ofNat 32 i)).getD 13 0)
        ((row16 T 16 (BitVec.ofNat 32 i)).getD 14 0) = true

/-- The index of the row, modulo 64. -/
theorem row16_mod {T : List (BitVec 64)} (hT : T.length = 1024) (L : ℕ) (x : Binary64) :
    row16 T L (tgQR x) = row16 T L (BitVec.ofNat 32 (qIx (qJ x))) := by
  unfold row16
  refine List.map_congr_left fun n _ => ?_
  congr 2
  rw [hT]
  unfold tgQR qIx
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- **The reduction**: `x` is no pole, `D + Dl = d₁·d₂` exactly, `2^-60 < |D| ≤ 4`, and
`Γ(c_i + z) = Γ(x)·(D + Dl)`. -/
theorem tgQ_red (nf : Bool) {x : Binary64} (h : tgQDom x) :
    let D := tgQD x
    let Dl := pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) D
    Fin64 x ∧ (∀ n : ℕ, val x ≠ -(n : ℝ)) ∧ Fin64 (qZ x) ∧ |val (qZ x)| ≤ 1 / 64 ∧
      Fin64 D ∧ Fin64 Dl ∧ 1 / 2 ^ 60 < |val D| ∧ |val D| ≤ 4 ∧ |val Dl| ≤ |val D| / 2 ^ 52 ∧
      val D + val Dl ≠ 0 ∧ |val D| ≤ (1 + 1 / 2 ^ 40) * |val D + val Dl| ∧
      Real.Gamma (((qIx (qJ x) : ℝ) + 13) / 32 + val (qZ x)) =
        Real.Gamma (val x) * (val D + val Dl) := by
  intro D' Dl'
  obtain ⟨hj, hD⟩ := h
  obtain ⟨fx, hd, fz, vz⟩ := qRed hj
  obtain ⟨f1, f2, b1, b2, hside, hG⟩ := qCellOf hj
  have hz : |val (qZ x)| ≤ 1 / 64 := by rw [vz]; exact hd
  -- the divisor
  obtain ⟨tf, tv⟩ : Fin64 (fw 0x3c30000000000000) ∧ val (fw 0x3c30000000000000) = 1 / 2 ^ 60 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3c30000000000000) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨f, by unfold fw; rw [v]; push_cast; ring⟩
  set d1 := qD1 (qJ x) x
  set d2 := qD2 (qJ x) x
  have b12 : |val d1 * val d2| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul b1 b2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fD, vD, eD⟩ := op_mul f1 f2 (b12.trans (by norm_num))
  have hDe : tgQD x = d1 * d2 := rfl
  rw [hDe] at hD
  set D := d1 * d2 with hDd
  have hD0 : 1 / 2 ^ 60 < |val D| := by
    have := (lt_iff tf (abs_fin fD)).1 hD
    rwa [tv, val_abs fD] at this
  have hDu : |val D| ≤ 4 := by
    have := abs_le_of_sub eD
    have n : (1 : ℝ) / 2 ^ 53 * 2 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [this, b12, n]
  have h12 : 1 / 2 ^ 61 ≤ |val d1 * val d2| := by
    have := abs_le_of_sub eD
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 * (1 / 2 ^ 60) := by norm_num
    have m := mul_le_mul_of_nonneg_left (abs_nonneg (val d1 * val d2))
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this, hD0, n, m]
  have d1l : 1 / 2 ^ 400 ≤ |val d1| := by
    rw [abs_mul] at h12
    have := h12.trans (mul_le_mul_of_nonneg_left b2 (abs_nonneg _))
    rw [mul_one] at this
    exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 61) this
  have d2l : 1 / 2 ^ 400 ≤ |val d2| := by
    rw [abs_mul] at h12
    have := h12.trans (mul_le_mul_of_nonneg_right b1 (abs_nonneg _))
    have n : (1 : ℝ) / 2 ^ 400 * (13 / 8) ≤ 1 / 2 ^ 61 := by norm_num
    linarith only [this, n]
  obtain ⟨-, fDl, vDl⟩ := tg_tp nf f1 f2 d1l (b1.trans (by norm_num)) d2l (b2.trans (by norm_num))
  rw [← hDd] at fDl vDl
  set Dl := pdTP nf d1 d2 D with hDld
  have hDl : |val Dl| ≤ |val D| / 2 ^ 52 := by
    rw [vDl, abs_sub_comm]
    have h1 := abs_le_of_sub ((abs_sub_comm _ _).trans_le eD)
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 * (1 / 2 ^ 60) := by norm_num
    have m : (1 : ℝ) / 2 ^ 53 * |val d1 * val d2| ≤ 1 / 2 ^ 53 * (|val D| * (1 + 1 / 2 ^ 40)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 42 by norm_num)
        (abs_nonneg (val d1 * val d2))
      linarith only [h1, this, n, hD0, abs_nonneg (val D)]
    linarith only [eD, m, n, hD0]
  -- `x` is no pole
  have hreg : ∀ n : ℕ, val x ≠ -(n : ℝ) := by
    intro n hn
    have h0 : val d1 * val d2 = 0 := by
      obtain ⟨u1, u2⟩ := abs_le.1 hd
      have j0 : (0 : ℝ) ≤ (qJ x).toNat := Nat.cast_nonneg _
      have hxl : -(103 / 64 : ℝ) ≤ val x := by linarith only [u1, j0]
      have hn1 : n < 2 := by
        have : (n : ℝ) < 2 := by linarith only [hn, hxl]
        exact_mod_cast this
      interval_cases n
      · have h64 : (qJ x).toNat < 64 := by
          by_contra c
          have : (64 : ℝ) ≤ (qJ x).toNat := by exact_mod_cast not_lt.1 c
          push_cast at hn
          linarith only [this, u1, u2, hn]
        rcases hside with ⟨-, v⟩ | ⟨c, -⟩
        · rw [v, hn]; push_cast; ring
        · omega
      · have h32 : (qJ x).toNat < 32 := by
          by_contra c
          have : (32 : ℝ) ≤ (qJ x).toNat := by exact_mod_cast not_lt.1 c
          push_cast at hn
          linarith only [this, u1, u2, hn]
        have v2 : val d2 = 0 := qD2_neg_one h32 fx (by rw [hn]; push_cast; ring)
        rw [v2, mul_zero]
    rw [h0, abs_zero] at h12
    exact absurd h12 (not_le.2 (by positivity))
  obtain ⟨n1, n2, hΓ⟩ := hG hreg
  have hDDl : val D + val Dl = val d1 * val d2 := by rw [vDl]; ring
  have hDp : |val D| ≤ (1 + 1 / 2 ^ 40) * |val d1 * val d2| := by
    have h1 := abs_le_of_sub eD
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 50 * (1 / 2 ^ 61) := by norm_num
    have m := mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 1 / 2 ^ 50 by norm_num)
    have m' := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 40 by
      norm_num) (abs_nonneg (val d1 * val d2))
    linarith only [h1, n, m, m']
  change _ ∧ _ ∧ _ ∧ _ ∧ Fin64 D ∧ Fin64 Dl ∧ _ < |val D| ∧ |val D| ≤ _ ∧
    |val Dl| ≤ |val D| / 2 ^ 52 ∧ val D + val Dl ≠ 0 ∧ |val D| ≤ _ * |val D + val Dl| ∧
      _ = _ * (val D + val Dl)
  rw [hDDl]
  exact ⟨fx, hreg, fz, hz, fD, fDl, hD0, hDu, hDl, mul_ne_zero n1 n2, hDp, hΓ⟩

/-- The error `E_i` and `δ_i` of the row. -/
theorem tgQK_spec (nf : Bool) {T : List (BitVec 64)} (hT : TgQuickOK T) {x : Binary64}
    (h : tgQDom x) :
    Fin64 x ∧ (∀ n : ℕ, val x ≠ -(n : ℝ)) ∧
      Fin64 (tgQK nf T x).1 ∧ Fin64 (tgQK nf T x).2 ∧
      1 / 2 ^ 5 ≤ |val (tgQK nf T x).1| ∧ |val (tgQK nf T x).1| ≤ 2 ^ 63 ∧
      ∃ lam ε : ℝ, 0 ≤ lam ∧ lam ≤ 1 / 100 ∧
        |val (tgQK nf T x).2| ≤ lam * |val (tgQK nf T x).1| ∧
        |val (tgQK nf T x).1 + val (tgQK nf T x).2 - Real.Gamma (val x)| ≤
          ε * |val (tgQK nf T x).1| ∧
        Fin64 (fw (tgQW T 13 x)) ∧ 0 ≤ ε ∧
        ε + 11 / 10 * lam / 2 ^ 53 + 1 / 2 ^ 91 ≤ val (fw (tgQW T 13 x)) ∧
        val (fw (tgQW T 13 x)) ≤ 1 / 2 ^ 50 ∧
        53 * 2 ^ 52 < tgQW T 14 x ∧ tgQW T 14 x ≤ 53 * 2 ^ 52 + 2 ^ 51 ∧
        ε + 11 / 10 * lam / 2 ^ 53 + 1 / 2 ^ 91 ≤
          ((tgQW T 14 x - 53 * 2 ^ 52 : ℕ) : ℝ) / 2 ^ 107 := by
  obtain ⟨fx, hreg, fz, hz, fD, fDl, hD0, hDu, hDl, p12, hDp, hΓ⟩ := tgQ_red nf h
  have hi : qIx (qJ x) < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨tol, a, hfit, hrow⟩ := hT.row _ hi
  set D := tgQD x
  set Dl := pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) D
  -- the cell
  simp only [tgQRowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hE⟩, hc0⟩, hlo⟩, hhi⟩, hlam⟩, htol⟩, hE50⟩, hbud⟩, hK1⟩, hK2⟩, hK⟩ := hrow
  have hfin : (row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))).all isFinW = true := by
    simp only [qRowOK, Bool.and_eq_true] at hr
    exact hr.1.1.1.1.1.1.1
  obtain ⟨fh, fl, eh, el, ev⟩ := qRow_spec nf hr fz hz
  have hf := qTgOK_spec (qC_gt _) hfit hfin hz
  have hcc : ((qC (qIx (qJ x)) : ℚ) : ℝ) = ((qIx (qJ x) : ℝ) + 13) / 32 := by
    unfold qC; push_cast; ring
  rw [hcc, hΓ] at hf
  have w0 := (val_word_dq hfin 0).2
  rw [w0] at ev
  have eK : tgQK nf T x = qDiv nf (qCell nf (row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))) (qZ x)).1
      (qCell nf (row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))) (qZ x)).2 D Dl := by
    unfold tgQK; rw [row16_mod hT.len]
  have e13 : tgQW T 13 x = (row16 T 16 (BitVec.ofNat 32 (qIx (qJ x)))).getD 13 0 := by
    unfold tgQW; rw [row16_mod hT.len]
  have e14 : tgQW T 14 x = (row16 T 16 (BitVec.ofNat 32 (qIx (qJ x)))).getD 14 0 := by
    unfold tgQW; rw [row16_mod hT.len]
  rw [eK, e13, e14]
  set ws := row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))
  set E := (row16 T 16 (BitVec.ofNat 32 (qIx (qJ x)))).getD 13 0
  set K := (row16 T 16 (BitVec.ofNat 32 (qIx (qJ x)))).getD 14 0
  set c := qCell nf ws (qZ x)
  obtain ⟨fE, vE⟩ := of_decodes (decodes_dq hE)
  have vE' : val (fw E) = (dq E : ℝ) := vE
  -- the bounds, in reals
  set hl : ℚ := |dq (ws.getD 0 0)| - qVar ws with hld
  set lam : ℚ := qLow ws / hl with hlamd
  have hl0 : 0 < hl := lt_of_lt_of_le (by norm_num) hlo
  have hlR : (1 / 4 : ℝ) ≤ (hl : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at this; exact this
  have ev' := abs_le.1 ev
  have c0R : (0 : ℝ) < (dq (ws.getD 0 0) : ℝ) := by exact_mod_cast hc0
  have hlc : (hl : ℝ) = (dq (ws.getD 0 0) : ℝ) - (qVar ws : ℝ) := by
    rw [hld, abs_of_pos hc0]; push_cast; ring
  have hhl : (hl : ℝ) ≤ val c.1 := by linarith only [hlc, ev'.1]
  have hhu : val c.1 ≤ 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hhi
    rw [abs_of_pos hc0] at this; push_cast at this
    linarith only [this, ev'.2]
  have hpos : 0 < val c.1 := by linarith only [hhl, hlR]
  have hha : |val c.1| = val c.1 := abs_of_pos hpos
  have hlamR : (lam : ℝ) ≤ 1 / 2 ^ 7 := by
    have := (Rat.cast_le (K := ℝ)).2 hlam; push_cast at this; exact this
  have hlow : (qLow ws : ℝ) = lam * hl := by
    rw [hlamd]; push_cast
    rw [div_mul_cancel₀]; exact (by exact_mod_cast hl0.ne')
  have qL0 : (0 : ℝ) ≤ qLow ws := (abs_nonneg _).trans el
  have lam0 : (0 : ℝ) ≤ lam := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (show (0 : ℝ) < hl by exact_mod_cast hl0)
    linarith only [this, hlow, qL0]
  have hlb : |val c.2| ≤ lam * |val c.1| := by
    rw [hha]
    exact (el.trans (le_of_eq hlow)).trans (mul_le_mul_of_nonneg_left hhl lam0)
  obtain ⟨fq, fo, eq1, eq2, eq3⟩ := qDiv_spec nf fh fl fD fDl (by rw [hha]; exact hhu)
    (by rw [hha]; linarith only [hhl, hlR]) hDu hD0.le hDl (hlamR.trans (by norm_num)) hlb
  set q := (qDiv nf c.1 c.2 D Dl).1
  set o := (qDiv nf c.1 c.2 D Dl).2
  set Q := |val c.1 / val D| with hQ
  have Dpos : 0 < |val D| := lt_trans (by positivity) hD0
  have eQ : Q = val c.1 * (1 / |val D|) := by rw [hQ, abs_div, hha]; ring
  have Q0 : 0 < Q := by rw [eQ]; positivity
  have Ql : 1 / 16 ≤ Q := by
    rw [eQ]
    have h1 : (1 : ℝ) / 4 ≤ 1 / |val D| := one_div_le_one_div_of_le Dpos hDu
    exact le_trans (by norm_num) (mul_le_mul (hlR.trans hhl) h1 (by norm_num) hpos.le)
  have Qu : Q ≤ 2 ^ 62 := by
    rw [eQ]
    have h1 : 1 / |val D| ≤ 2 ^ 60 := by
      rw [div_le_iff₀ Dpos]
      have := mul_le_mul_of_nonneg_left hD0.le (show (0 : ℝ) ≤ 2 ^ 60 by positivity)
      norm_num at this ⊢; linarith only [this]
    exact (mul_le_mul hhu h1 (by positivity) (by norm_num)).trans (by norm_num)
  have hqQ := abs_sub_abs_le_abs_sub (val c.1 / val D) (val q)
  rw [abs_sub_comm (val c.1 / val D), ← hQ] at hqQ
  have hqQ' := abs_le_of_sub eq2
  rw [← hQ] at hqQ'
  have s1 : (201 : ℝ) / 100 / 2 ^ 53 * Q ≤ 1 / 2 ^ 51 * Q :=
    mul_le_mul_of_nonneg_right (by norm_num) Q0.le
  have q1 : Q ≤ (1 + 1 / 2 ^ 50) * |val q| := by
    have h1 : (1 - 1 / 2 ^ 51) * Q ≤ |val q| := by linarith only [hqQ, eq2, s1]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 50 by norm_num)
    have h3 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (1 + 1 / 2 ^ 50) * (1 - 1 / 2 ^ 51) by norm_num) Q0.le
    linarith only [h2, h3]
  -- the distance to `Γ(x)`
  set δ : ℚ := qErr ws + tol with hδ
  have hδR : |val c.1 + val c.2 - Real.Gamma (val x) * (val D + val Dl)| ≤ (δ : ℝ) := by
    have := abs_sub_le (val c.1 + val c.2) (qPv ws (val (qZ x)))
      (Real.Gamma (val x) * (val D + val Dl))
    rw [hδ]; push_cast
    linarith only [this, eh, hf]
  have δ0 : (0 : ℝ) ≤ δ := (abs_nonneg _).trans hδR
  have hdist : |(val c.1 + val c.2) / (val D + val Dl) - Real.Gamma (val x)| ≤
      (δ : ℝ) / hl * (1 + 1 / 2 ^ 40) * Q := by
    have e : (val c.1 + val c.2) / (val D + val Dl) - Real.Gamma (val x) =
        (val c.1 + val c.2 - Real.Gamma (val x) * (val D + val Dl)) / (val D + val Dl) := by
      field_simp
    rw [e, abs_div, div_le_iff₀ (abs_pos.2 p12)]
    refine hδR.trans ?_
    have hlpos : (0 : ℝ) < hl := by linarith only [hlR]
    have h1 : (1 : ℝ) ≤ val c.1 / hl := by rw [le_div_iff₀ hlpos, one_mul]; exact hhl
    have h2 : (1 : ℝ) ≤ 1 / |val D| * ((1 + 1 / 2 ^ 40) * |val D + val Dl|) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ Dpos, one_mul]; exact hDp
    have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 δ0
    refine le_trans (le_of_eq (by ring)) (h4.trans (le_of_eq ?_))
    rw [eQ]; ring
  have hbudR : ((tgQBud ws tol : ℚ) : ℝ) = (δ : ℝ) / hl * (1 + 1 / 2 ^ 40) +
      62 / 10 * lam / 2 ^ 53 + 1 / 2 ^ 95 := by
    unfold tgQBud
    simp only [← hld, ← hlamd, ← hδ]
    push_cast; ring
  have key : |val q + val o - Real.Gamma (val x)| ≤ (tgQBud ws tol : ℝ) * Q := by
    have := abs_sub_le (val q + val o) ((val c.1 + val c.2) / (val D + val Dl))
      (Real.Gamma (val x))
    rw [hbudR]
    refine this.trans ((add_le_add eq1 hdist).trans (le_of_eq (by ring)))
  have B0 : (0 : ℝ) ≤ tgQBud ws tol := by
    rw [hbudR]
    have : (0 : ℝ) ≤ (δ : ℝ) / hl := div_nonneg δ0 (by linarith only [hlR])
    positivity
  have final : (tgQBud ws tol : ℝ) * (1 + 1 / 2 ^ 50) + 11 / 10 * (105 / 100 * lam + 1 / 2 ^ 43) /
      2 ^ 53 + 1 / 2 ^ 91 ≤
      ((tgQBud ws tol : ℝ) + 12 / 10 * lam / 2 ^ 53 + 1 / 2 ^ 90) * (1 + 1 / 2 ^ 40) := by
    have m := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 40 by norm_num) B0
    have n : (11 : ℝ) / 10 * (1 / 2 ^ 43) / 2 ^ 53 + 1 / 2 ^ 91 ≤ 1 / 2 ^ 90 := by norm_num
    have m' := mul_nonneg lam0 (show (0 : ℝ) ≤ (12 / 10 - 11 / 10 * (105 / 100)) / 2 ^ 53 by norm_num)
    have m'' := mul_nonneg lam0 (show (0 : ℝ) ≤ 12 / 10 / 2 ^ 53 * (1 / 2 ^ 40) by norm_num)
    linarith only [m, n, m', m'', show (0 : ℝ) ≤ 1 / 2 ^ 90 * (1 / 2 ^ 40) by positivity]
  refine ⟨fx, hreg, fq, fo, ?_, ?_, 105 / 100 * lam + 1 / 2 ^ 43,
    (tgQBud ws tol : ℝ) * (1 + 1 / 2 ^ 50), by positivity, ?_, ?_, ?_, fE, by positivity, ?_, ?_,
    hK1, hK2, ?_⟩
  · have n : (1 : ℝ) / 2 ^ 51 * Q ≤ 1 / 100 * Q :=
      mul_le_mul_of_nonneg_right (by norm_num) Q0.le
    linarith only [hqQ, eq2, s1, Ql, n]
  · have n : (1 : ℝ) / 2 ^ 51 * Q ≤ 1 / 100 * Q :=
      mul_le_mul_of_nonneg_right (by norm_num) Q0.le
    linarith only [hqQ', s1, Qu, n]
  · have n : (105 : ℝ) / 100 * (1 / 2 ^ 7) + 1 / 2 ^ 43 ≤ 1 / 100 := by norm_num
    linarith only [hlamR, n]
  · refine eq3.trans ?_
    have h1 := mul_le_mul_of_nonneg_left q1
      (show (0 : ℝ) ≤ 1031 / 1000 * lam + 1 / 2 ^ 44 by positivity)
    refine h1.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have m := mul_nonneg lam0 (show (0 : ℝ) ≤ 105 / 100 - 1031 / 1000 * (1 + 1 / 2 ^ 50) by norm_num)
    have n : (1 : ℝ) / 2 ^ 44 * (1 + 1 / 2 ^ 50) ≤ 1 / 2 ^ 43 := by norm_num
    linarith only [m, n]
  · refine key.trans ?_
    have h1 := mul_le_mul_of_nonneg_left q1 B0
    exact h1.trans (le_of_eq (by ring))
  · rw [vE']
    have := (Rat.cast_le (K := ℝ)).2 hbud
    push_cast at this
    exact final.trans this
  · rw [vE']
    have := (Rat.cast_le (K := ℝ)).2 hE50
    push_cast at this
    exact this
  · have := (Rat.cast_le (K := ℝ)).2 hK
    push_cast at this ⊢
    exact final.trans this

end Mathri.Tgamma
