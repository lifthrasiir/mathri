/-
The value `v` of the programs of `Mathri.Special.Logistic.F32.Fn` lies in the cell of the 25-bit grid that
holds the exact value (`InCell`), so that its rounding and its ends are those of the exact value:

* in the ranges of the axioms, by the statement `FCell` for a list of near inputs: the kernels are
  within `2^-50` (`Mathri.Special.Logistic.F64.Kernel`), and a listed input has a binary64 in its cell
  (`pick_cell`);
* `logistic` for `2^-24 ≤ |x| < 2^-15`: `x/4` is a multiple of `2^-49`, and `logistic x` lies less
  than `2^-49` from `1/2 + x/4`, towards `1/2` (`edge_pos`, `edge_neg`);
* the constants for `|x| < 2^-24`, `x < -104`, `x ≥ 18` (`lgV_cell`), and below `-104` for
  `log1pexp` (`spV_cell`).
-/
module

public import Mathri.Special.Logistic.F32.Fn
public import Mathri.Special.Logistic.F32.CR.TMD
public import Mathri.Special.Logistic.Spec
import Mathri.F32.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (cpLook_some' cpLook_none')
open Mathri.TMD (FCell LgDom SpDom LtDom)

set_option exponentiation.threshold 2000

/-! ## Values in a cell -/

/-- `a` and `v > 0` lie strictly in the cell `n`. -/
def InCell (n : ℕ) (a : Binary64) (v : ℝ) : Prop :=
  Fin64 a ∧ F32.g25 n < val a ∧ val a < F32.g25 (n + 1) ∧ val a ≤ F32.maxR ∧
    F32.g25 n < v ∧ v < F32.g25 (n + 1)

theorem maxR_ge : (2 : ℝ) ^ 127 ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-- **The kernel or the exception lies in the cell**, for a kernel within `ε·v` of `v` and an input
that is listed or whose cell holds every real within `ε·v` of `v`. -/
theorem pick_cell_eps {X near : List (ℕ × ℕ)} {x : Binary32} {v ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : match near.lookup (ExecFloat.Binary.toNatBits x) with
      | some n => F32.g25 n < v ∧ v < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < v - ε * v ∧ v + ε * v < F32.g25 (n + 1))
    (hX : excOK X near = true) (hC : excCover near X = true) (hF0 : 0 < v) (hF1 : v ≤ 2 ^ 126)
    {y : Binary64} (hy : Fin64 y) (he : |val y - v| ≤ ε * v) :
    ∃ n, InCell n (pick X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y) v := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  unfold pick
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some' hL
    have hp := List.all_eq_true.1 hX p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hp1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw] at this
      exact this.symm
    rw [← hpx] at hpc
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc hc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      rw [← hp2]
      exact ⟨n, zf, z1, z2, zmax, hc.1, hc.2⟩
  | none =>
    simp only
    have hnone := cpLook_none' hL
    have hl : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
      cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rfl
      | some v =>
        exfalso
        have := List.all_eq_true.1 hC _ (mem_of_lookup hl)
        simp only [List.contains_iff_mem, List.mem_map] at this
        obtain ⟨p, hp, hp1⟩ := this
        exact hnone p hp (by rw [hp1])
    rw [hl] at hc
    obtain ⟨n, h1, h2⟩ := hc
    obtain ⟨hy1, hy2⟩ := abs_le.1 he
    have hsm : 0 ≤ ε * v := mul_nonneg hε0 hF0.le
    have hsm' : ε * v ≤ v := mul_le_of_le_one_left hF0.le hε1
    have hm := maxR_ge
    have e : (2 : ℝ) ^ 127 = 2 * 2 ^ 126 := by norm_num
    exact ⟨n, hy, by linarith only [hy1, h1], by linarith only [hy2, h2],
      by linarith only [hy2, hsm', hF1, hm, e], by linarith only [h1, hsm], by linarith only [h2, hsm]⟩

/-- `pick_cell_eps` on an axiom. -/
theorem pick_cell {D : ℝ → Prop} {F : ℝ → ℝ} {X near : List (ℕ × ℕ)} (hax : FCell D F near)
    (hX : excOK X near = true) (hC : excCover near X = true) {x : Binary32}
    (hx : F32.Fin32 x) (hD : D (F32.val x)) (hF0 : 0 < F (F32.val x)) (hF1 : F (F32.val x) ≤ 2 ^ 126)
    {y : Binary64} (hy : Fin64 y) (he : |val y - F (F32.val x)| ≤ 1 / 2 ^ 50 * F (F32.val x)) :
    ∃ n, InCell n (pick X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y) (F (F32.val x)) :=
  pick_cell_eps (by positivity) (by norm_num) (hax x hx hD) hX hC hF0 hF1 hy he

/-- `y < c` on a constant. -/
theorem lt_const {y : Binary64} (hy : Fin64 y) {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    y < f64w w ↔ val y < (q : ℝ) := by
  obtain ⟨h1, h2⟩ := of_decodes h
  rw [lt_iff hy h1, h2]

theorem const_lt {y : Binary64} (hy : Fin64 y) {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    f64w w < y ↔ (q : ℝ) < val y := by
  obtain ⟨h1, h2⟩ := of_decodes h
  rw [lt_iff h1 hy, h2]

theorem dM104 : decodes wM104 (-104) = true := by decide +kernel
theorem d18 : decodes w18 18 = true := by decide +kernel
theorem d24 : decodes w24 24 = true := by decide +kernel
theorem d0 : decodes 0 0 = true := by decide +kernel
theorem dP15 : decodes wP15 (1 / 2 ^ 15) = true := by decide +kernel
theorem dM15 : decodes wM15 (-(1 / 2 ^ 15)) = true := by decide +kernel
theorem dP24 : decodes wP24 (1 / 2 ^ 24) = true := by decide +kernel
theorem dM24 : decodes wM24 (-(1 / 2 ^ 24)) = true := by decide +kernel
theorem dHalf : decodes wHalf (1 / 2) = true := by decide +kernel
theorem dQuarter : decodes wQuarter (1 / 4) = true := by decide +kernel
theorem dP52 : decodes wP52 (1 / 2 ^ 52) = true := by decide +kernel
theorem dHalfP : decodes wHalfP (1 / 2 + 1 / 2 ^ 40) = true := by decide +kernel
theorem dHalfM : decodes wHalfM (1 / 2 - 1 / 2 ^ 40) = true := by decide +kernel
theorem dOneM : decodes wOneM (1 - 1 / 2 ^ 40) = true := by decide +kernel
theorem dTiny : decodes wTiny (1 / 2 ^ 200) = true := by decide +kernel

/-- A constant in the cell `n` of `v`. -/
theorem const_cell {w : ℕ} {q : ℚ} (h : decodes w q = true) (n : ℕ) (h1 : F32.g25 n < q)
    (h2 : (q : ℝ) < F32.g25 (n + 1)) (h3 : (q : ℝ) ≤ 1) {v : ℝ} (v1 : F32.g25 n < v)
    (v2 : v < F32.g25 (n + 1)) : InCell n (f64w w) v := by
  obtain ⟨f, e⟩ := of_decodes h
  have e' : val (f64w w) = q := e
  have := maxR_ge
  have h127 : (1 : ℝ) ≤ 2 ^ 127 := by norm_num
  exact ⟨f, by rw [e']; exact h1, by rw [e']; exact h2, by rw [e']; linarith only [this, h3, h127],
    v1, v2⟩

/-! ## The grid around `1/2` -/

theorem g_half (j : ℕ) (hj : j < 2 ^ 24) :
    F32.g25 (126 * 2 ^ 24 + j) = 1 / 2 + j * (1 / 2 ^ 25) := by
  unfold F32.g25
  rw [ite_eq_right (by omega), show (126 * 2 ^ 24 + j) % 2 ^ 24 = j by omega,
    show (126 * 2 ^ 24 + j) / 2 ^ 24 = 126 by omega]
  push_cast; norm_num; ring

theorem g_below (j : ℕ) (hj : j < 2 ^ 24) :
    F32.g25 (126 * 2 ^ 24 - 1 - j) = 1 / 2 - (j + 1) * (1 / 2 ^ 26) := by
  unfold F32.g25
  rw [ite_eq_right (by omega), show (126 * 2 ^ 24 - 1 - j) % 2 ^ 24 = 2 ^ 24 - 1 - j by omega,
    show (126 * 2 ^ 24 - 1 - j) / 2 ^ 24 = 125 by omega,
    show 2 ^ 24 + (2 ^ 24 - 1 - j) = 2 ^ 25 - (j + 1) by omega, Nat.cast_sub (by omega)]
  push_cast; norm_num; ring

/-- `1/2 + y/4` for `y = k·2^-47`, `|k| < 2^32`: exact. -/
theorem mid_exact {y : Binary64} (hy : Fin64 y) {k : ℤ} (hk : |k| ≤ 2 ^ 32)
    (hv : val y = k * (1 / 2 ^ 47)) :
    Fin64 (f64w wHalf + f64w wQuarter * y) ∧
      val (f64w wHalf + f64w wQuarter * y) = 1 / 2 + k * (1 / 2 ^ 49) := by
  obtain ⟨hf, hh⟩ := of_decodes dHalf
  obtain ⟨qf, qh⟩ := of_decodes dQuarter
  push_cast at hh qh
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  have k1' : -(2 : ℝ) ^ 32 ≤ k := by exact_mod_cast k1
  have k2' : (k : ℝ) ≤ 2 ^ 32 := by exact_mod_cast k2
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  have e1 : (1 / 4 : ℝ) * (k * (1 / 2 ^ 47)) = k * (1 / 2 ^ 49) := by ring
  have b1 : |(k : ℝ) * (1 / 2 ^ 49)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [k1', k2']
  have mf : Fin64 (f64w wQuarter * y) := mul_fin qf hy (by
    rw [show val (f64w wQuarter) = 1 / 4 from qh, hv, e1]; linarith only [b1, big])
  have mv : val (f64w wQuarter * y) = k * (1 / 2 ^ 49) := by
    have ee : val (f64w wQuarter) * val y = k * (1 / 2 ^ 49) := by
      rw [show val (f64w wQuarter) = 1 / 4 from qh, hv, e1]
    rw [mul_exact mf (by
      rw [ee]; exact ⟨k, -49, by norm_num, lt_of_le_of_lt hk (by norm_num), by norm_num⟩), ee]
  have ee : val (f64w wHalf) + val (f64w wQuarter * y) = 1 / 2 + k * (1 / 2 ^ 49) := by
    rw [show val (f64w wHalf) = 1 / 2 from hh, mv]
  have af : Fin64 (f64w wHalf + f64w wQuarter * y) := add_fin hf mf (by
    rw [ee]
    have := abs_le.1 b1
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) big <;> linarith only [this.1, this.2])
  refine ⟨af, ?_⟩
  rw [add_exact af (by
    rw [ee]
    refine ⟨2 ^ 48 + k, -49, by push_cast; norm_num; ring, ?_, by norm_num⟩
    rw [abs_lt]; constructor <;> omega), ee]

/-- **`2^-24 ≤ x < 2^-15`**: `1/2 + x/4 - 2^-52` lies in the cell of `logistic x`. -/
theorem edge_pos {y : Binary64} (hy : Fin64 y) {k : ℕ} (h0 : 0 < k) (hk : k ≤ 2 ^ 32)
    (hv : val y = k * (1 / 2 ^ 47)) :
    ∃ n, InCell n ((f64w wHalf + f64w wQuarter * y) - f64w wP52) (logistic (val y)) := by
  obtain ⟨pf, pv⟩ := mid_exact (k := k) hy (by rw [abs_le]; omega) (by rw [hv]; norm_cast)
  obtain ⟨cf, cv⟩ := of_decodes dP52
  push_cast at cv
  have cv' : val (f64w wP52) = 1 / 2 ^ 52 := cv
  have h0' : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have hk' : (k : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hk
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  have ee : val (f64w wHalf + f64w wQuarter * y) - val (f64w wP52) =
      1 / 2 + k * (1 / 2 ^ 49) - 1 / 2 ^ 52 := by rw [pv, cv']; push_cast; ring
  have sf : Fin64 ((f64w wHalf + f64w wQuarter * y) - f64w wP52) := sub_fin pf cf (by
    rw [ee]; refine le_trans (abs_le.2 ⟨?_, ?_⟩) big <;> norm_num <;> linarith only [h0', hk'])
  have sv : val ((f64w wHalf + f64w wQuarter * y) - f64w wP52) =
      1 / 2 + k * (1 / 2 ^ 49) - 1 / 2 ^ 52 := by
    rw [sub_exact sf (by
      rw [ee]
      refine ⟨2 ^ 51 + 8 * k - 1, -52, by push_cast; norm_num; ring, ?_, by norm_num⟩
      rw [abs_lt]; constructor <;> omega), ee]
  -- the cell
  set j := (k - 1) / 2 ^ 24 with hj
  have j1 : j * 2 ^ 24 + 1 ≤ k := by omega
  have j2 : k ≤ (j + 1) * 2 ^ 24 := by omega
  have j1' : (j : ℝ) * 2 ^ 24 + 1 ≤ k := by exact_mod_cast j1
  have j2' : (k : ℝ) ≤ (j + 1) * 2 ^ 24 := by exact_mod_cast j2
  have g1 := g_half j (by omega)
  have g2 : F32.g25 (126 * 2 ^ 24 + j + 1) = 1 / 2 + (j + 1) * (1 / 2 ^ 25) := by
    have := g_half (j + 1) (by omega)
    rw [← Nat.add_assoc] at this
    rw [this]; push_cast; ring
  have hx0 : 0 < val y := by rw [hv]; positivity
  have hxs : val y ≤ 1 / 2 ^ 15 := by rw [hv]; linarith only [hk']
  obtain ⟨n1, n2⟩ := logistic_near hx0 (by linarith only [hxs, (by norm_num : (1 : ℝ) / 2 ^ 15 ≤ 1 / 4)])
  have hc : val y ^ 3 ≤ (1 / 2 ^ 15) ^ 3 := pow_le_pow_left₀ hx0.le hxs 3
  rw [hv] at n1 n2 hc
  norm_num at hc
  have hm := maxR_ge
  have h127 : (1 : ℝ) ≤ 2 ^ 127 := by norm_num
  refine ⟨126 * 2 ^ 24 + j, sf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sv, g1]; linarith only [j1']
  · rw [sv, g2]; linarith only [j2']
  · rw [sv]; linarith only [hk', hm, h127]
  · rw [g1, hv]; linarith only [j1', n1, hc]
  · rw [g2, hv]; linarith only [j2', n2]

/-- **`-2^-15 < x ≤ -2^-24`**: `1/2 + x/4 + 2^-52` lies in the cell of `logistic x`. -/
theorem edge_neg {y : Binary64} (hy : Fin64 y) {k : ℕ} (h0 : 0 < k) (hk : k ≤ 2 ^ 32)
    (hv : val y = -(k * (1 / 2 ^ 47))) :
    ∃ n, InCell n ((f64w wHalf + f64w wQuarter * y) + f64w wP52) (logistic (val y)) := by
  obtain ⟨pf, pv⟩ := mid_exact (k := -k) hy (by rw [abs_le]; omega) (by rw [hv]; push_cast; ring)
  obtain ⟨cf, cv⟩ := of_decodes dP52
  push_cast at cv
  have cv' : val (f64w wP52) = 1 / 2 ^ 52 := cv
  have h0' : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have hk' : (k : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hk
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  have ee : val (f64w wHalf + f64w wQuarter * y) + val (f64w wP52) =
      1 / 2 - k * (1 / 2 ^ 49) + 1 / 2 ^ 52 := by rw [pv, cv']; push_cast; ring
  have sf : Fin64 ((f64w wHalf + f64w wQuarter * y) + f64w wP52) := add_fin pf cf (by
    rw [ee]; refine le_trans (abs_le.2 ⟨?_, ?_⟩) big <;> norm_num <;> linarith only [h0', hk'])
  have sv : val ((f64w wHalf + f64w wQuarter * y) + f64w wP52) =
      1 / 2 - k * (1 / 2 ^ 49) + 1 / 2 ^ 52 := by
    rw [add_exact sf (by
      rw [ee]
      refine ⟨2 ^ 51 - 8 * k + 1, -52, by push_cast; norm_num; ring, ?_, by norm_num⟩
      rw [abs_lt]; constructor <;> omega), ee]
  set j := (k - 1) / 2 ^ 23 with hj
  have j1 : j * 2 ^ 23 + 1 ≤ k := by omega
  have j2 : k ≤ (j + 1) * 2 ^ 23 := by omega
  have j1' : (j : ℝ) * 2 ^ 23 + 1 ≤ k := by exact_mod_cast j1
  have j2' : (k : ℝ) ≤ (j + 1) * 2 ^ 23 := by exact_mod_cast j2
  have g1 := g_below j (by omega)
  have g2 : F32.g25 (126 * 2 ^ 24 - 1 - j + 1) = 1 / 2 - j * (1 / 2 ^ 26) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]; have := g_half 0 (by norm_num); simpa using this
    · have := g_below (j - 1) (by omega)
      rw [show 126 * 2 ^ 24 - 1 - (j - 1) = 126 * 2 ^ 24 - 1 - j + 1 by omega, Nat.cast_sub h] at this
      rw [this]; push_cast; ring
  have hx0 : 0 < -val y := by rw [hv, neg_neg]; positivity
  have hxs : -val y ≤ 1 / 2 ^ 15 := by rw [hv]; linarith only [hk']
  obtain ⟨n1, n2⟩ := logistic_near hx0 (by linarith only [hxs, (by norm_num : (1 : ℝ) / 2 ^ 15 ≤ 1 / 4)])
  rw [logistic_neg] at n1 n2
  have hc : (-val y) ^ 3 ≤ (1 / 2 ^ 15) ^ 3 := pow_le_pow_left₀ hx0.le hxs 3
  set l := logistic (val y)
  rw [hv, neg_neg] at n1 n2 hc
  norm_num at hc
  have hm := maxR_ge
  have h127 : (1 : ℝ) ≤ 2 ^ 127 := by norm_num
  refine ⟨126 * 2 ^ 24 - 1 - j, sf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sv, g1]; linarith only [j2']
  · rw [sv, g2]; linarith only [j1']
  · rw [sv]; linarith only [h0', hm, h127]
  · rw [g1]; linarith only [j2', n2]
  · rw [g2]; linarith only [j1', n1, hc]

/-- `e^x < 2^-150` up to `-104`. -/
theorem exp_104 {x : ℝ} (h : x ≤ -104) : Real.exp x < 1 / 2 ^ 150 := by
  have hl := Real.log_two_lt_d9
  rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < (2 ^ 150)⁻¹), Real.exp_lt_exp,
    Real.log_inv, Real.log_pow]
  push_cast; linarith only [h, hl]

/-! ## The values -/

theorem g_zero : F32.g25 0 = 0 := by unfold F32.g25; norm_num
theorem g_one : F32.g25 (0 + 1) = 1 / 2 ^ 150 := by unfold F32.g25; norm_num

/-- **`logistic`**: for a finite nonzero `x`, `lgV` lies in the cell of `logistic x`. -/
theorem lgV_cell {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) {X near : List (ℕ × ℕ)}
    (hax : FCell LgDom logistic near) (hX : excOK X near = true) (hC : excCover near X = true)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ n, InCell n (lgV E X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x))
      (logistic (F32.val x)) := by
  obtain ⟨yf, yv⟩ := ext_spec hx
  set y := extF x
  have hxg := F32.onGrid_val hx
  rw [← yv] at h0 hxg ⊢
  have main : LgDom (val y) → ∃ n, InCell n
      (pick X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (lgQ E y)) (logistic (val y)) := by
    intro hd
    obtain ⟨qf, qv⟩ := lgQ_spec hE yf (abs_le.2 ⟨by linarith only [hd.1], by linarith only [hd.2.1]⟩)
    rw [yv] at hd qv ⊢
    exact pick_cell hax hX hC hx hd (logistic_pos _)
      ((logistic_lt_one _).le.trans (by norm_num)) qf qv
  -- the grid of `x` from `2^-24` on
  have grid : 1 / 2 ^ 24 ≤ |val y| → |val y| ≤ 1 / 2 ^ 15 →
      ∃ k : ℤ, val y = k * (1 / 2 ^ 47) ∧ |k| ≤ 2 ^ 32 := by
    intro h1 h2
    obtain ⟨k, hk⟩ := F32.exists_int_of_le hxg (-24) (by norm_num at h1 ⊢; exact h1)
    have hk' : val y = k * (1 / 2 ^ 47) := by rw [hk]; norm_num
    refine ⟨k, hk', ?_⟩
    rw [hk', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 47)] at h2
    have : |(k : ℝ)| ≤ 2 ^ 32 := by linarith only [h2]
    exact_mod_cast this
  have c0 := lt_const yf d0
  have cM15 := lt_const yf dM15
  have cM104 := const_lt yf dM104
  have cP15 := lt_const yf dP15
  have c18 := lt_const yf d18
  have cP24 := lt_const yf dP24
  have cM24 := const_lt yf dM24
  push_cast at c0 cM15 cM104 cP15 c18 cP24 cM24
  unfold lgV lgMain lgEdge
  simp only [c0, cM15, cM104, cP15, c18, cP24, cM24, decide_eq_true_eq]
  -- a cube below `2^-24`
  have cube : ∀ t : ℝ, 0 < t → t < 1 / 2 ^ 24 → t ^ 3 ≤ t := by
    intro t t0 t1
    have h1 := pow_le_pow_left₀ t0.le (t1.le.trans (by norm_num : (1 : ℝ) / 2 ^ 24 ≤ 1)) 2
    calc t ^ 3 = t ^ 2 * t := by ring
      _ ≤ 1 ^ 2 * t := mul_le_mul_of_nonneg_right h1 t0.le
      _ = t := by ring
  have g1 := g_below 0 (by norm_num)
  have g2 := g_half 0 (by norm_num)
  have g3 := g_half 1 (by norm_num)
  push_cast at g1 g2 g3
  by_cases hn : val y < 0
  · simp only [hn, ite_true]
    by_cases h15 : val y < -(1 / 2 ^ 15)
    · by_cases h104 : -104 < val y
      · simp only [h15, h104, ite_true]
        exact main ⟨h104, by linarith only [hn], by rw [abs_of_neg hn]; linarith only [h15]⟩
      · simp only [h15, h104, ite_true]
        exact ⟨0, const_cell dTiny 0 (by rw [g_zero]; norm_num) (by rw [g_one]; norm_num)
          (by norm_num) (by rw [g_zero]; exact logistic_pos _)
          (by rw [g_one]; exact (logistic_lt_exp _).trans (exp_104 (not_lt.1 h104)))⟩
    · simp only [h15, ite_false, Bool.false_eq_true]
      by_cases h24 : -(1 / 2 ^ 24) < val y
      · simp only [h24, ite_true]
        have t0 : 0 < -val y := by linarith only [hn]
        have t1 : -val y < 1 / 2 ^ 24 := by linarith only [h24]
        obtain ⟨n1, n2⟩ := logistic_near t0 (t1.le.trans (by norm_num))
        rw [logistic_neg] at n1 n2
        have hc := cube _ t0 t1
        refine ⟨126 * 2 ^ 24 - 1, const_cell dHalfM _ ?_ ?_ (by norm_num) ?_ ?_⟩
        · refine lt_of_eq_of_lt g1 ?_; norm_num
        · refine lt_of_lt_of_eq ?_ g2.symm; norm_num
        · refine lt_of_eq_of_lt g1 ?_; linarith only [n2, t1]
        · refine lt_of_lt_of_eq ?_ g2.symm; linarith only [n1, hc, t0]
      · simp only [h24, ite_false]
        obtain ⟨k, hk, hk2⟩ := grid (by rw [abs_of_neg hn]; linarith only [not_lt.1 h24])
          (by rw [abs_of_neg hn]; linarith only [not_lt.1 h15])
        have kn : k < 0 := by
          have : (k : ℝ) < 0 := by
            by_contra hc
            have : 0 ≤ (k : ℝ) * (1 / 2 ^ 47) := mul_nonneg (not_lt.1 hc) (by positivity)
            linarith only [this, hn, hk]
          exact_mod_cast this
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨k.natAbs, by omega⟩
        rw [abs_neg, Nat.abs_cast] at hk2
        exact edge_neg yf (k := n) (by omega) (by exact_mod_cast hk2) (by rw [hk]; push_cast; ring)
  · simp only [hn, ite_false]
    have hp : 0 < val y := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm h0)
    by_cases h15 : val y < 1 / 2 ^ 15
    · simp only [h15, ite_true, ite_false, Bool.false_eq_true]
      by_cases h24 : val y < 1 / 2 ^ 24
      · simp only [h24, ite_true]
        obtain ⟨n1, n2⟩ := logistic_near hp (h24.le.trans (by norm_num))
        have hc := cube _ hp h24
        refine ⟨126 * 2 ^ 24, const_cell dHalfP _ ?_ ?_ (by norm_num) ?_ ?_⟩
        · refine lt_of_eq_of_lt g2 ?_; norm_num
        · refine lt_of_lt_of_eq ?_ g3.symm; norm_num
        · refine lt_of_eq_of_lt g2 ?_; linarith only [n1, hc, hp]
        · refine lt_of_lt_of_eq ?_ g3.symm; linarith only [n2, h24]
      · simp only [h24, ite_false]
        obtain ⟨k, hk, hk2⟩ := grid (by rw [abs_of_pos hp]; exact not_lt.1 h24)
          (by rw [abs_of_pos hp]; exact h15.le)
        have kn : 0 < k := by
          have : 0 < (k : ℝ) := by
            by_contra hc
            have : (k : ℝ) * (1 / 2 ^ 47) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)
            linarith only [this, hp, hk]
          exact_mod_cast this
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.natAbs, by omega⟩
        rw [Nat.abs_cast] at hk2
        exact edge_pos yf (k := n) (by omega) (by exact_mod_cast hk2) (by rw [hk]; push_cast; ring)
    · have h24 : ¬ val y < 1 / 2 ^ 24 := fun h => h15 (h.trans (by norm_num))
      by_cases h18 : val y < 18
      · simp only [h15, h18, ite_false]
        exact main ⟨by linarith only [hp], h18, by rw [abs_of_pos hp]; exact not_lt.1 h15⟩
      · simp only [h15, h18, h24, ite_false]
        have h1 := one_sub_lt_logistic (val y)
        have h2 := exp_le_two_pow (x := -val y) 25 (by push_cast; linarith only [not_lt.1 h18])
        have g4 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
        have g5 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
        exact ⟨127 * 2 ^ 24 - 1, const_cell dOneM _ (by rw [g4]; norm_num) (by rw [g5]; norm_num)
          (by norm_num) (by rw [g4]; linarith only [h1, h2]) (by rw [g5]; exact logistic_lt_one _)⟩

/-- **`log1pexp`**: for a finite `x < 24`, `spV` lies in the cell of `log1pexp x`. -/
theorem spV_cell {E L : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hL : Mathri.Log1p.Log1pSpec64 L 0) {X near : List (ℕ × ℕ)}
    (hax : FCell SpDom log1pexp near) (hX : excOK X near = true) (hC : excCover near X = true)
    {x : Binary32} (hx : F32.Fin32 x) (h24 : F32.val x < 24) :
    ∃ n, InCell n (spV E L X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x))
      (log1pexp (F32.val x)) := by
  obtain ⟨yf, yv⟩ := ext_spec hx
  have cM104 := const_lt yf dM104
  push_cast at cM104
  unfold spV
  simp only [cM104, decide_eq_true_eq, yv]
  by_cases h104 : -104 < F32.val x
  · simp only [h104, ite_true]
    obtain ⟨qf, qv⟩ := spQ_spec hE hL yf (by rw [yv]; linarith only [h104])
      (by rw [yv]; linarith only [h24])
    rw [yv] at qv
    have hs := (log1pexp_sub (F32.val x)).2
    have hb : log1pexp (F32.val x) ≤ 2 ^ 126 := by
      by_cases h0 : 0 ≤ F32.val x
      · have : Real.exp (-F32.val x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
        exact le_trans (by linarith only [hs, this, h24]) (by norm_num : (25 : ℝ) ≤ 2 ^ 126)
      · have h1 := log1pexp_lt_exp (F32.val x)
        have : Real.exp (F32.val x) ≤ 1 := Real.exp_le_one_iff.2 (not_le.1 h0).le
        exact le_trans (h1.le.trans this) (by norm_num)
    exact pick_cell hax hX hC hx ⟨h104, h24⟩ (log1pexp_pos _) hb qf qv
  · simp only [h104, ite_false]
    exact ⟨0, const_cell dTiny 0 (by rw [g_zero]; norm_num) (by rw [g_one]; norm_num)
      (by norm_num) (by rw [g_zero]; exact log1pexp_pos _)
      (by rw [g_one]; exact (log1pexp_lt_exp _).trans (exp_104 (not_lt.1 h104)))⟩

/-- **`logit`**: for `0 < x < 1`, `x ≠ 1/2`, `|ltV|` lies in the cell of `|logit x|`, with its sign. -/
theorem ltV_cell {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0)
    {X near : List (ℕ × ℕ)} (hax : FCell LtDom (fun x => |logit x|) near)
    (hX : excOK X near = true) (hC : excCover near X = true)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 < F32.val x) (h1 : F32.val x < 1)
    (hh : F32.val x ≠ 1 / 2) :
    ∃ n a, InCell n a |logit (F32.val x)| ∧ |logit (F32.val x)| ≤ 2 ^ 126 ∧ Fin64 (ltV L X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)) ∧
      |val (ltV L X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x))| = val a ∧
      (val (ltV L X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)) < 0 ↔
        logit (F32.val x) < 0) := by
  obtain ⟨yf, yv⟩ := ext_spec hx
  have cH := lt_const yf dHalf
  push_cast at cH
  -- `x ≥ 2^-149`
  have hmin : 1 / 2 ^ 149 ≤ F32.val x := by
    obtain ⟨m, e, hm, -, he⟩ := F32.onGrid_val hx
    have hg : (0 : ℝ) < 2 ^ e := two_zpow_pos e
    have mp : (1 : ℝ) ≤ m := by
      have : 0 < (m : ℝ) := by
        by_contra hc
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hg.le
        linarith only [this, hm, h0]
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    have h3 : 1 * (2 : ℝ) ^ e ≤ m * 2 ^ e := mul_le_mul_of_nonneg_right mp hg.le
    rw [hm]; norm_num at h2 ⊢; linarith only [h2, h3]
  obtain ⟨qf, qv, s1, s2⟩ := ltQ_spec hL yf
    (by rw [yv]; exact le_trans (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by norm_num))) hmin)
    (by rw [yv]; exact h1) (by rw [yv]; exact hh)
  rw [yv] at qv s1 s2
  have hpos : 0 < |logit (F32.val x)| := by
    rcases lt_or_gt_of_ne hh with h | h
    · exact abs_pos.2 (s1 h).ne
    · exact abs_pos.2 (s2 h).ne'
  have hb : |logit (F32.val x)| ≤ 2 ^ 126 := by
    -- `|logit x| ≤ 149 + 1` by `log1p`
    have lb : ∀ t : ℝ, 0 ≤ t → t ≤ 2 ^ 150 → Real.log (1 + t) ≤ 2 ^ 126 := by
      intro t t0 t1
      have h2 : Real.log (1 + t) ≤ Real.log (2 ^ 151) :=
        Real.log_le_log (by linarith only [t0]) (by
          have : (1 : ℝ) + 2 ^ 150 ≤ 2 ^ 151 := by norm_num
          linarith only [t1, this])
      rw [Real.log_pow] at h2
      have hl := Real.log_two_lt_d9
      push_cast at h2
      have : (151 : ℝ) ≤ 2 ^ 126 := by norm_num
      linarith only [h2, hl, this]
    rcases lt_or_gt_of_ne hh with h | h
    · rw [abs_of_neg (s1 h), logit_lo h0 h1, neg_neg]
      refine lb _ (div_nonneg (by linarith only [h]) h0.le) ?_
      rw [div_le_iff₀ h0]
      have := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ 2 ^ 150)
      have e : (2 : ℝ) ^ 150 * (1 / 2 ^ 149) = 2 := by norm_num
      linarith only [this, e, h0]
    · rw [abs_of_pos (s2 h), logit_hi h1]
      refine lb _ (div_nonneg (by linarith only [h]) (by linarith only [h1])) ?_
      rw [div_le_iff₀ (by linarith only [h1])]
      obtain ⟨n, hn⟩ := grid_quarter yf (by rw [yv]; linarith only [h])
      rw [yv] at hn
      have e : 1 - F32.val x = ((2 ^ 54 - n : ℤ) : ℝ) * (1 / 2 ^ 54) := by rw [hn]; push_cast; ring
      have hp : (0 : ℤ) < 2 ^ 54 - n := by
        have : 0 < 1 - F32.val x := by linarith only [h1]
        rw [e] at this
        exact_mod_cast pos_of_mul_pos_left this (by positivity)
      have h1' : (1 : ℝ) ≤ ((2 ^ 54 - n : ℤ) : ℝ) := by exact_mod_cast hp
      have h2 : 1 / 2 ^ 54 ≤ 1 - F32.val x := by
        rw [e]
        have := mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 54)
        linarith only [this]
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ 150)
      have e : (1 : ℝ) ≤ 2 ^ 150 * (1 / 2 ^ 54) := by norm_num
      linarith only [this, e, h1]
  obtain ⟨n, hn⟩ := pick_cell hax hX hC hx ⟨h0, h1, hh⟩ hpos hb qf qv
  have zf := hn.1
  have zp : 0 < val (pick X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ltQ L (extF x))) :=
    (g25_nonneg n).trans_lt hn.2.1
  refine ⟨n, _, hn, hb, ?_⟩
  unfold ltV
  simp only [cH, decide_eq_true_eq, yv]
  by_cases h : F32.val x < 1 / 2
  · simp only [h, ite_true]
    refine ⟨neg_fin zf, by rw [val_neg zf, abs_neg, abs_of_pos zp], ?_⟩
    rw [val_neg zf]
    exact ⟨fun _ => s1 h, fun _ => by linarith only [zp]⟩
  · simp only [h, ite_false]
    refine ⟨zf, abs_of_pos zp, ?_⟩
    have := s2 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hh))
    exact ⟨fun h => absurd h (by linarith only [zp]), fun h => absurd h (by linarith only [this])⟩

end Mathri.Special.Logistic
