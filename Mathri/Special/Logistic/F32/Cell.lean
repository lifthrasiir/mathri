/-
The value `v` of the programs of `Mathri.Special.Logistic.F32.Fn` lies in the cell of the 25-bit grid that
holds the exact value (`InCell`), so that its rounding and its ends are those of the exact value:

* in the ranges of the axioms, by the statement `FCell` for a list of near inputs: the kernels are
  within `2^-50` (`Mathri.Special.Logistic.F64.Kernel`), and a listed input has a binary64 in its cell
  (`pick_cell`);
* `logistic` for `2^-24 ≤ |x| < 2^-15`: `x/4` is a multiple of `2^-49`, and `logistic x` lies less
  than `2^-49` from `1/2 + x/4`, towards `1/2` (`edge_pos`, `edge_neg`);
* `logistic` for `|x| < 2^-24`: `(1/2 + m/4) ∓ 2^-52`, rounded, with `m` at least `2^-38` in
  magnitude, stays in the cell next to `1/2` (`edge_tiny_pos`, `edge_tiny_neg`);
* `logistic` for `18 ≤ x < 104`: the quotient at `18` lies in the last cell below `1`
  (`top_cell`); the constants for `|x| ≥ 104`, and below `-104` for `log1pexp` (`spV_cell`).
-/
module

public import Mathri.Special.Logistic.F32.Fn
public import Mathri.Special.Logistic.F32.CR.TMD
public import Mathri.Special.Logistic.Spec
import Mathri.F32.EFT
import Mathri.F32.Word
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
theorem dP38 : decodes wP38 (1 / 2 ^ 38) = true := by decide +kernel
theorem dM38 : decodes wM38 (-(1 / 2 ^ 38)) = true := by decide +kernel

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
theorem mid_exact (md : IR.Mode) {y : Binary64} (hy : Fin64 y) {k : ℤ} (hk : |k| ≤ 2 ^ 32)
    (hv : val y = k * (1 / 2 ^ 47)) :
    Fin64 (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) y md) md) ∧
      val (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) y md) md) =
        1 / 2 + k * (1 / 2 ^ 49) := by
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
  have ee0 : val (f64w wQuarter) * val y = k * (1 / 2 ^ 49) := by
    rw [show val (f64w wQuarter) = 1 / 4 from qh, hv, e1]
  obtain ⟨mf, mv⟩ := mulM_exact md qf hy (by rw [ee0]; linarith only [b1, big])
    (by rw [ee0]; exact ⟨k, -49, by norm_num, lt_of_le_of_lt hk (by norm_num), by norm_num⟩)
  rw [ee0] at mv
  have ee : val (f64w wHalf) + val (ExecFloat.Binary.mul (f64w wQuarter) y md) =
      1 / 2 + k * (1 / 2 ^ 49) := by
    rw [show val (f64w wHalf) = 1 / 2 from hh, mv]
  obtain ⟨af, av⟩ := addM_exact md hf mf (by
      rw [ee]
      have := abs_le.1 b1
      refine le_trans (abs_le.2 ⟨?_, ?_⟩) big <;> linarith only [this.1, this.2])
    (by
      rw [ee]
      refine ⟨2 ^ 48 + k, -49, by push_cast; norm_num; ring, ?_, by norm_num⟩
      rw [abs_lt]; constructor <;> omega)
  exact ⟨af, by rw [av, ee]⟩

/-- **`2^-24 ≤ x < 2^-15`**: `1/2 + x/4 - 2^-52` lies in the cell of `logistic x`. -/
theorem edge_pos (md : IR.Mode) {y : Binary64} (hy : Fin64 y) {k : ℕ} (h0 : 0 < k) (hk : k ≤ 2 ^ 32)
    (hv : val y = k * (1 / 2 ^ 47)) :
    ∃ n, InCell n (ExecFloat.Binary.sub
      (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) y md) md)
      (f64w wP52) md) (logistic (val y)) := by
  obtain ⟨pf, pv⟩ := mid_exact md (k := k) hy (by rw [abs_le]; omega) (by rw [hv]; norm_cast)
  obtain ⟨cf, cv⟩ := of_decodes dP52
  push_cast at cv
  have cv' : val (f64w wP52) = 1 / 2 ^ 52 := cv
  have h0' : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have hk' : (k : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hk
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  have ee : val (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) y md) md) - 
      val (f64w wP52) =
      1 / 2 + k * (1 / 2 ^ 49) - 1 / 2 ^ 52 := by rw [pv, cv']; push_cast; ring
  obtain ⟨sf, sv⟩ := subM_exact md pf cf (by
      rw [ee]; refine le_trans (abs_le.2 ⟨?_, ?_⟩) big <;> norm_num <;> linarith only [h0', hk'])
    (by
      rw [ee]
      refine ⟨2 ^ 51 + 8 * k - 1, -52, by push_cast; norm_num; ring, ?_, by norm_num⟩
      rw [abs_lt]; constructor <;> omega)
  rw [ee] at sv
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
theorem edge_neg (md : IR.Mode) {y : Binary64} (hy : Fin64 y) {k : ℕ} (h0 : 0 < k) (hk : k ≤ 2 ^ 32)
    (hv : val y = -(k * (1 / 2 ^ 47))) :
    ∃ n, InCell n (ExecFloat.Binary.add
      (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) y md) md)
      (f64w wP52) md) (logistic (val y)) := by
  obtain ⟨pf, pv⟩ := mid_exact md (k := -k) hy (by rw [abs_le]; omega) (by rw [hv]; push_cast; ring)
  obtain ⟨cf, cv⟩ := of_decodes dP52
  push_cast at cv
  have cv' : val (f64w wP52) = 1 / 2 ^ 52 := cv
  have h0' : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have hk' : (k : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hk
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  have ee : val (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) y md) md) + 
      val (f64w wP52) =
      1 / 2 - k * (1 / 2 ^ 49) + 1 / 2 ^ 52 := by rw [pv, cv']; push_cast; ring
  obtain ⟨sf, sv⟩ := addM_exact md pf cf (by
      rw [ee]; refine le_trans (abs_le.2 ⟨?_, ?_⟩) big <;> norm_num <;> linarith only [h0', hk'])
    (by
      rw [ee]
      refine ⟨2 ^ 51 - 8 * k + 1, -52, by push_cast; norm_num; ring, ?_, by norm_num⟩
      rw [abs_lt]; constructor <;> omega)
  rw [ee] at sv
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

/-- `1/2 + m/4`, rounded in any mode, stays between two grid points that hold it for `m/4` between
two others. -/
theorem tiny_sum (md : IR.Mode) {m : Binary64} (fm : Fin64 m) {l h : ℝ} (hl : OnGrid l)
    (hh : OnGrid h) (hl' : OnGrid (1 / 2 + l)) (hh' : OnGrid (1 / 2 + h)) (h1 : l ≤ val m / 4)
    (h2 : val m / 4 ≤ h) (l1 : -(1 / 4) ≤ l) (u1 : h ≤ 1 / 4) :
    Fin64 (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) m md) md) ∧
      1 / 2 + l ≤ val (ExecFloat.Binary.add (f64w wHalf)
        (ExecFloat.Binary.mul (f64w wQuarter) m md) md) ∧
      val (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) m md) md) ≤
        1 / 2 + h := by
  obtain ⟨hf, hhv⟩ := of_decodes dHalf
  obtain ⟨qf, qh⟩ := of_decodes dQuarter
  push_cast at hhv qh
  have hv' : val (f64w wHalf) = 1 / 2 := hhv
  have qh' : val (f64w wQuarter) = 1 / 4 := qh
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  have e : val (f64w wQuarter) * val m = val m / 4 := by rw [qh']; ring
  obtain ⟨mf, mv⟩ := mulM_spec md qf fm (by
    rw [e, abs_le]; constructor <;> linarith only [h1, h2, l1, u1, big])
  rw [e] at mv
  obtain ⟨q1, q2⟩ := roundAtM_between md hl hh h1 h2
  rw [← mv] at q1 q2
  set q := ExecFloat.Binary.mul (f64w wQuarter) m md
  obtain ⟨af, av⟩ := addM_spec md hf mf (by
    rw [hv', abs_le]; constructor <;> linarith only [q1, q2, l1, u1, big])
  rw [hv'] at av
  obtain ⟨a1, a2⟩ := roundAtM_between md hl' hh' (z := 1 / 2 + val q)
    (by linarith only [q1]) (by linarith only [q2])
  rw [← av] at a1 a2
  exact ⟨af, a1, a2⟩

/-- `k·2^e` is on the binary64 grid. -/
private theorem grid_of {x : ℝ} (k e : ℤ) (h : x = k * 2 ^ e) (hk : |k| < 2 ^ 53)
    (he : -1074 ≤ e) : OnGrid x :=
  ⟨k, e, h, hk, he⟩

theorem p52 : Fin64 (f64w wP52) ∧ val (f64w wP52) = 1 / 2 ^ 52 := by
  obtain ⟨f, v⟩ := of_decodes dP52
  push_cast at v
  exact ⟨f, v⟩

/-- **`0 < x < 2^-24`**: `(1/2 + m/4) - 2^-52` lies in the cell of `logistic x`. -/
theorem edge_tiny_pos (md : IR.Mode) {m : Binary64} (fm : Fin64 m) (h1 : 1 / 2 ^ 38 ≤ val m)
    (h2 : val m ≤ 1 / 2 ^ 24) {v : ℝ} (v1 : 1 / 2 < v) (v2 : v < 1 / 2 + 1 / 2 ^ 25) :
    ∃ n, InCell n (ExecFloat.Binary.sub
      (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) m md) md)
      (f64w wP52) md) v := by
  have e40 : (1 : ℝ) / 2 ^ 38 / 4 = 1 / 2 ^ 40 := by norm_num
  have e26 : (1 : ℝ) / 2 ^ 24 / 4 = 1 / 2 ^ 26 := by norm_num
  obtain ⟨af, a1, a2⟩ := tiny_sum md fm (l := 1 / 2 ^ 40) (h := 1 / 2 ^ 26)
    (grid_of 1 (-40) (by norm_num) (by norm_num) (by norm_num))
    (grid_of 1 (-26) (by norm_num) (by norm_num) (by norm_num))
    (grid_of (2 ^ 39 + 1) (-40) (by norm_num) (by norm_num) (by norm_num))
    (grid_of (2 ^ 25 + 1) (-26) (by norm_num) (by norm_num) (by norm_num))
    (by linarith only [h1, e40]) (by linarith only [h2, e26]) (by norm_num) (by norm_num)
  obtain ⟨cf, cv⟩ := p52
  set a := ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) m md) md
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  have c0 : (0 : ℝ) ≤ 1 / 2 + 1 / 2 ^ 40 - 1 / 2 ^ 52 := by norm_num
  have c4 : (1 : ℝ) / 2 + 1 / 2 ^ 26 - 1 / 2 ^ 52 ≤ 1 := by norm_num
  have n1 : 1 / 2 + 1 / 2 ^ 40 - 1 / 2 ^ 52 ≤ val a - val (f64w wP52) := by
    rw [cv]; linarith only [a1]
  have n2 : val a - val (f64w wP52) ≤ 1 / 2 + 1 / 2 ^ 26 - 1 / 2 ^ 52 := by
    rw [cv]; linarith only [a2]
  obtain ⟨sf, sv⟩ := subM_spec md af cf (by
    rw [abs_of_nonneg (c0.trans n1)]; exact (n2.trans c4).trans big)
  obtain ⟨b1, b2⟩ := roundAtM_between md
    (grid_of (2 ^ 51 + 2 ^ 12 - 1) (-52) (x := 1 / 2 + 1 / 2 ^ 40 - 1 / 2 ^ 52)
      (by norm_num) (by norm_num) (by norm_num))
    (grid_of (2 ^ 51 + 2 ^ 26 - 1) (-52) (x := 1 / 2 + 1 / 2 ^ 26 - 1 / 2 ^ 52)
      (by norm_num) (by norm_num) (by norm_num)) n1 n2
  rw [← sv] at b1 b2
  have g1 := g_half 0 (by norm_num)
  have g2 := g_half 1 (by norm_num)
  push_cast at g1 g2
  have c1 : (1 : ℝ) / 2 < 1 / 2 + 1 / 2 ^ 40 - 1 / 2 ^ 52 := by norm_num
  have c2 : (1 : ℝ) / 2 + 1 / 2 ^ 26 - 1 / 2 ^ 52 < 1 / 2 + 1 / 2 ^ 25 := by norm_num
  have hm := maxR_ge
  have h127 : (1 : ℝ) ≤ 2 ^ 127 := one_le_pow₀ (by norm_num)
  have eg1 : F32.g25 (126 * 2 ^ 24) = 1 / 2 := by
    refine g1.trans ?_; norm_num
  have eg2 : F32.g25 (126 * 2 ^ 24 + 1) = 1 / 2 + 1 / 2 ^ 25 := by
    refine g2.trans ?_; norm_num
  exact ⟨126 * 2 ^ 24, sf, by rw [eg1]; exact c1.trans_le b1, by rw [eg2]; exact b2.trans_lt c2,
    by linarith only [b2, c4, h127, hm], by rw [eg1]; exact v1, by rw [eg2]; exact v2⟩

/-- **`-2^-24 < x < 0`**: `(1/2 + m/4) + 2^-52` lies in the cell of `logistic x`. -/
theorem edge_tiny_neg (md : IR.Mode) {m : Binary64} (fm : Fin64 m) (h1 : val m ≤ -(1 / 2 ^ 38))
    (h2 : -(1 / 2 ^ 24) ≤ val m) {v : ℝ} (v1 : 1 / 2 - 1 / 2 ^ 26 < v) (v2 : v < 1 / 2) :
    ∃ n, InCell n (ExecFloat.Binary.add
      (ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) m md) md)
      (f64w wP52) md) v := by
  have e40 : (1 : ℝ) / 2 ^ 38 / 4 = 1 / 2 ^ 40 := by norm_num
  have e26 : (1 : ℝ) / 2 ^ 24 / 4 = 1 / 2 ^ 26 := by norm_num
  obtain ⟨af, a1, a2⟩ := tiny_sum md fm (l := -(1 / 2 ^ 26)) (h := -(1 / 2 ^ 40))
    (grid_of (-1) (-26) (by norm_num) (by norm_num) (by norm_num))
    (grid_of (-1) (-40) (by norm_num) (by norm_num) (by norm_num))
    (grid_of (2 ^ 25 - 1) (-26) (by norm_num) (by norm_num) (by norm_num))
    (grid_of (2 ^ 39 - 1) (-40) (by norm_num) (by norm_num) (by norm_num))
    (by linarith only [h2, e26]) (by linarith only [h1, e40]) (by norm_num) (by norm_num)
  obtain ⟨cf, cv⟩ := p52
  set a := ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) m md) md
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  have c0 : (0 : ℝ) ≤ 1 / 2 + -(1 / 2 ^ 26) + 1 / 2 ^ 52 := by norm_num
  have c4 : (1 : ℝ) / 2 + -(1 / 2 ^ 40) + 1 / 2 ^ 52 ≤ 1 := by norm_num
  have n1 : 1 / 2 + -(1 / 2 ^ 26) + 1 / 2 ^ 52 ≤ val a + val (f64w wP52) := by
    rw [cv]; linarith only [a1]
  have n2 : val a + val (f64w wP52) ≤ 1 / 2 + -(1 / 2 ^ 40) + 1 / 2 ^ 52 := by
    rw [cv]; linarith only [a2]
  obtain ⟨sf, sv⟩ := addM_spec md af cf (by
    rw [abs_of_nonneg (c0.trans n1)]; exact (n2.trans c4).trans big)
  obtain ⟨b1, b2⟩ := roundAtM_between md
    (grid_of (2 ^ 51 - 2 ^ 26 + 1) (-52) (x := 1 / 2 + -(1 / 2 ^ 26) + 1 / 2 ^ 52)
      (by norm_num) (by norm_num) (by norm_num))
    (grid_of (2 ^ 51 - 2 ^ 12 + 1) (-52) (x := 1 / 2 + -(1 / 2 ^ 40) + 1 / 2 ^ 52)
      (by norm_num) (by norm_num) (by norm_num)) n1 n2
  rw [← sv] at b1 b2
  have g1 := g_below 0 (by norm_num)
  have g2 := g_half 0 (by norm_num)
  push_cast at g1 g2
  have c1 : (1 : ℝ) / 2 - 1 / 2 ^ 26 < 1 / 2 + -(1 / 2 ^ 26) + 1 / 2 ^ 52 := by norm_num
  have c2 : (1 : ℝ) / 2 + -(1 / 2 ^ 40) + 1 / 2 ^ 52 < 1 / 2 := by norm_num
  have hm := maxR_ge
  have h127 : (1 : ℝ) ≤ 2 ^ 127 := one_le_pow₀ (by norm_num)
  have eg1 : F32.g25 (126 * 2 ^ 24 - 1) = 1 / 2 - 1 / 2 ^ 26 := by
    refine g1.trans ?_; norm_num
  have eg2 : F32.g25 (126 * 2 ^ 24 - 1 + 1) = 1 / 2 := by
    rw [show 126 * 2 ^ 24 - 1 + 1 = 126 * 2 ^ 24 from by norm_num]
    refine g2.trans ?_; norm_num
  exact ⟨126 * 2 ^ 24 - 1, sf, by rw [eg1]; exact c1.trans_le b1, by rw [eg2]; exact b2.trans_lt c2,
    by linarith only [b2, c4, h127, hm], by rw [eg1]; exact v1, by rw [eg2]; exact v2⟩

/-- **`x ≥ 18`**: the quotient at `18` and `logistic x` lie in the last cell below `1`. -/
theorem top_cell (md : IR.Mode) {E : Binary64 → Binary64} (hE : ExpRelW E 690) {t : ℝ} (ht : 18 ≤ t) :
    ∃ n, InCell n (lgQM md E (f64w w18)) (logistic t) := by
  obtain ⟨wf, wv⟩ := of_decodes d18
  push_cast at wv
  have wv' : val (f64w w18) = 18 := wv
  obtain ⟨qf, qv⟩ := lgQM_spec md hE wf (by rw [wv']; norm_num)
  rw [wv'] at qv
  -- `2^-48 ≤ e^-18 ≤ (2/3)·2^-25`
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have h18 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
  have u1 : (3 / 2 * 2 ^ 25 : ℝ) ≤ Real.exp 18 := by
    rw [h18]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show (2.7 : ℝ) ≤ Real.exp 1 by
      linarith only [e1]) 18)
  have u2 : Real.exp 18 ≤ 2 ^ 47 := by
    rw [h18]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ (2.72 : ℝ) by
      linarith only [e2]) 18) (by norm_num)
  have a1 : Real.exp (-18) ≤ 2 / 3 * (1 / 2 ^ 25) := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by positivity) u1).trans (by norm_num)
  have a2 : 1 / 2 ^ 47 ≤ Real.exp (-18) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) u2
  have l1 := one_sub_lt_logistic (18 : ℝ)
  have l2 : logistic 18 ≤ 1 - 1 / 2 ^ 49 := by
    unfold logistic
    have := Real.exp_pos (-18 : ℝ)
    rw [div_le_iff₀ (by positivity)]
    have c : (1 : ℝ) ≤ (1 - 1 / 2 ^ 49) * (1 + 1 / 2 ^ 47) := by norm_num
    exact c.trans (mul_le_mul_of_nonneg_left (by linarith only [a2]) (by norm_num))
  have l0 := logistic_pos (18 : ℝ)
  have l3 := logistic_lt_one (18 : ℝ)
  have mono : logistic 18 ≤ logistic t := by
    unfold logistic
    exact one_div_le_one_div_of_le (by positivity)
      (by have := Real.exp_le_exp.2 (neg_le_neg ht); linarith only [this])
  have l4 := logistic_lt_one t
  have q : |val (lgQM md E (f64w w18)) - logistic 18| ≤ 1 / 2 ^ 50 :=
    qv.trans (by
      have := mul_le_mul_of_nonneg_left l3.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
      linarith only [this])
  obtain ⟨q1, q2⟩ := abs_le.1 q
  have g4 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  have g5 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
  have c1 : (2 : ℝ) / 3 * (1 / 2 ^ 25) + 1 / 2 ^ 50 < 1 / 2 ^ 25 := by norm_num
  have c2 : (1 : ℝ) / 2 ^ 50 < 1 / 2 ^ 49 := by norm_num
  have c3 : (2 : ℝ) / 3 * (1 / 2 ^ 25) < 1 / 2 ^ 25 := by norm_num
  have hm := maxR_ge
  have h127 : (1 : ℝ) ≤ 2 ^ 127 := one_le_pow₀ (by norm_num)
  have hi : val (lgQM md E (f64w w18)) < 1 := by linarith only [q2, l2, c2]
  refine ⟨127 * 2 ^ 24 - 1, qf, ?_, by rw [g5]; exact hi, by linarith only [hi, h127, hm],
    ?_, by rw [g5]; exact l4⟩
  · rw [g4]; linarith only [q1, l1, a1, c1]
  · rw [g4]; linarith only [mono, l1, a1, c3]

/-- The word test of the main range. -/
theorem lgMain_iff {x : Binary32} (hx : F32.Fin32 x) :
    lgMain (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true ↔
      1 / 2 ^ 15 ≤ |F32.val x| ∧ |F32.val x| < 104 := by
  have hb := F32.bits32_lt x
  have w1 : F32.wordAbs32 0x38000000 = 1 / 2 ^ 15 := by unfold F32.wordAbs32; norm_num
  have w2 : F32.wordAbs32 0x42d00000 = 104 := by unfold F32.wordAbs32; norm_num
  have c1 := F32.word_cmp32 hx (c := 0x38000000) (by norm_num)
  have c2 := F32.word_cmp32 hx (c := 0x42d00000) (by norm_num)
  rw [w1] at c1
  rw [w2] at c2
  unfold lgMain
  rw [decide_eq_true_eq, BitVec.toNat_sub, F32.word_abs_toNat _ hb,
    show (0x38000000#32).toNat = 0x38000000 from rfl,
    show (0x42d00000#32 - 0x38000000#32).toNat = 0x42d00000 - 0x38000000 from rfl]
  have key : (2 ^ 32 - 0x38000000 + ExecFloat.Binary.toNatBits x % 2 ^ 31) % 2 ^ 32 <
      0x42d00000 - 0x38000000 ↔ 0x38000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42d00000 := by omega
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, c2.1 h2⟩
    rcases h1.lt_or_eq with h | h
    · exact (c1.2.2 h).le
    · exact (c1.2.1 h.symm).ge
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h
      exact absurd h1 (not_le.2 (c1.1 (not_le.1 h)))
    · by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | h
      · exact absurd h2 (not_lt.2 (c2.2.2 h).le)
      · exact absurd h2 (not_lt.2 (c2.2.1 h.symm).ge)

/-- The word test of the small inputs outside it. -/
theorem lgSmall_iff {x : Binary32} (hx : F32.Fin32 x) :
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x38000000#32).toNat) ↔ |F32.val x| < 1 / 2 ^ 15 := by
  have w1 : F32.wordAbs32 0x38000000 = 1 / 2 ^ 15 := by unfold F32.wordAbs32; norm_num
  have c1 := F32.word_cmp32 hx (c := 0x38000000) (by norm_num)
  rw [w1] at c1
  rw [F32.word_abs_toNat _ (F32.bits32_lt x), show (0x38000000#32).toNat = 0x38000000 from rfl]
  refine ⟨c1.1, fun h => ?_⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h' | h'
  · exact absurd h (not_lt.2 (c1.2.2 h').le)
  · exact absurd h (not_lt.2 (c1.2.1 h'.symm).ge)

/-- No exception is at or above `18`. -/
theorem pick_above {X : List (ℕ × ℕ)} (hT : excLt18 X = true) {x : Binary32} (hx : F32.Fin32 x)
    (h : 18 ≤ F32.val x) (y : Binary64) :
    pick X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y = y := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  unfold pick
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | none => rfl
  | some z =>
    exfalso
    obtain ⟨p, hpE, hp1, -⟩ := cpLook_some' hL
    have hp := List.all_eq_true.1 hT p hpE
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hp32 : p.1 < 2 ^ 32 := by omega
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hp1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw] at this
      exact this.symm
    obtain ⟨-, s2, -, -⟩ := F32.val_word_sign x hx
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra hc
      have := s2 (by omega)
      linarith only [this, h]
    have w1 : F32.wordAbs32 0x41900000 = 18 := by unfold F32.wordAbs32; norm_num
    have c1 := F32.word_cmp32 hx (c := 0x41900000) (by norm_num)
    rw [w1, abs_of_nonneg (by linarith only [h] : (0 : ℝ) ≤ F32.val x)] at c1
    have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41900000 := by omega
    exact absurd h (not_le.2 (c1.1 this))

/-- **`logistic`**: for a finite nonzero `x`, `lgV` lies in the cell of `logistic x`. -/
theorem lgV_cell (md : IR.Mode) {E : Binary64 → Binary64} (hE : ExpRelW E 690) {X near : List (ℕ × ℕ)}
    (hax : FCell LgDom logistic near) (hX : excOK X near = true) (hC : excCover near X = true)
    (hT : excLt18 X = true) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ n, InCell n (lgV md E X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x))
      (logistic (F32.val x)) := by
  obtain ⟨yf, yv⟩ := ext_spec hx
  have hM := lgMain_iff hx
  have hS := lgSmall_iff hx
  unfold lgV
  by_cases hm : lgMain (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true
  · rw [ite_eq_left hm]
    obtain ⟨m1, m2⟩ := hM.1 hm
    obtain ⟨-, m3⟩ := abs_lt.1 m2
    have m4 := (abs_lt.1 m2).1
    have c18 := lt_const yf d18
    push_cast at c18
    unfold lgClamp
    simp only [c18, yv, decide_eq_true_eq]
    by_cases h18 : F32.val x < 18
    · rw [ite_eq_left h18]
      obtain ⟨qf, qv⟩ := lgQM_spec md hE yf (by
        rw [yv, abs_le]; constructor <;> linarith only [m3, m4])
      rw [yv] at qv
      exact pick_cell hax hX hC hx ⟨m4, h18, m1⟩ (logistic_pos _)
        ((logistic_lt_one _).le.trans (one_le_pow₀ (by norm_num))) qf qv
    · rw [ite_eq_right h18, pick_above hT hx (not_lt.1 h18)]
      exact top_cell md hE (not_lt.1 h18)
  · rw [ite_eq_right hm]
    have c0 := lt_const yf d0
    have cM38 := const_lt yf dM38
    have cP38 := lt_const yf dP38
    push_cast at c0 cM38 cP38
    rw [yv] at c0 cM38 cP38
    unfold lgEdge
    simp only [c0, cM38, cP38, hS, decide_eq_true_eq]
    by_cases hs : |F32.val x| < 1 / 2 ^ 15
    · simp only [hs, ite_true]
      -- the grid of `x` from `2^-24` on
      have grid : 1 / 2 ^ 24 ≤ |F32.val x| →
          ∃ k : ℤ, val (extF x) = k * (1 / 2 ^ 47) ∧ |k| ≤ 2 ^ 32 := by
        intro h1
        obtain ⟨k, hk⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-24)
          (by norm_num at h1 ⊢; exact h1)
        have hk' : F32.val x = k * (1 / 2 ^ 47) := by rw [hk]; norm_num
        refine ⟨k, by rw [yv, hk'], ?_⟩
        have h2 := hs.le
        rw [hk', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 47)] at h2
        have e : (1 : ℝ) / 2 ^ 15 = 2 ^ 32 * (1 / 2 ^ 47) := by norm_num
        rw [e] at h2
        have : |(k : ℝ)| ≤ 2 ^ 32 := le_of_mul_le_mul_right h2 (by positivity)
        exact_mod_cast this
      have e38 : (1 : ℝ) / 2 ^ 38 ≤ 1 / 2 ^ 24 := by norm_num
      -- a cube below `2^-24`
      have cube : ∀ t : ℝ, 0 < t → t < 1 / 2 ^ 24 → t ^ 3 ≤ t := by
        intro t t0 t1
        have h1 := pow_le_pow_left₀ t0.le (t1.le.trans (by norm_num : (1 : ℝ) / 2 ^ 24 ≤ 1)) 2
        calc t ^ 3 = t ^ 2 * t := by ring
          _ ≤ 1 ^ 2 * t := mul_le_mul_of_nonneg_right h1 t0.le
          _ = t := by ring
      by_cases hn : F32.val x < 0
      · simp only [hn, ite_true]
        by_cases h24 : -(1 / 2 ^ 24) < F32.val x
        · have t0 : 0 < -F32.val x := by linarith only [hn]
          have t1 : -F32.val x < 1 / 2 ^ 24 := by linarith only [h24]
          obtain ⟨n1, n2⟩ := logistic_near t0 (t1.le.trans (by norm_num))
          rw [logistic_neg] at n1 n2
          have hc := cube _ t0 t1
          have e26 : (1 : ℝ) / 2 ^ 24 / 4 = 1 / 2 ^ 26 := by norm_num
          have v1 : 1 / 2 - 1 / 2 ^ 26 < logistic (F32.val x) := by linarith only [n2, t1, e26]
          have v2 : logistic (F32.val x) < 1 / 2 := by linarith only [n1, hc, t0]
          by_cases h38 : -(1 / 2 ^ 38) < F32.val x
          · rw [ite_eq_left h38]
            obtain ⟨f, v⟩ := of_decodes dM38
            push_cast at v
            have v' : val (f64w wM38) = -(1 / 2 ^ 38) := v
            exact edge_tiny_neg md f v'.le (by rw [v']; exact neg_le_neg e38) v1 v2
          · rw [ite_eq_right h38]
            exact edge_tiny_neg md yf (by rw [yv]; exact not_lt.1 h38) (by rw [yv]; exact h24.le) v1 v2
        · have h38 : ¬ -(1 / 2 ^ 38) < F32.val x := fun h =>
            h24 (lt_of_le_of_lt (neg_le_neg e38) h)
          rw [ite_eq_right h38]
          obtain ⟨k, hk, hk2⟩ := grid (by rw [abs_of_neg hn]; linarith only [not_lt.1 h24])
          have kn : k < 0 := by
            have : (k : ℝ) < 0 := by
              by_contra hc
              have : 0 ≤ (k : ℝ) * (1 / 2 ^ 47) := mul_nonneg (not_lt.1 hc) (by positivity)
              rw [← hk, yv] at this
              linarith only [this, hn]
            exact_mod_cast this
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨k.natAbs, by omega⟩
          rw [abs_neg, Nat.abs_cast] at hk2
          rw [← yv]
          exact edge_neg md yf (k := n) (by omega) (by exact_mod_cast hk2) (by rw [hk]; push_cast; ring)
      · have hp : 0 < F32.val x := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm h0)
        simp only [hn, ite_false]
        by_cases h24 : F32.val x < 1 / 2 ^ 24
        · obtain ⟨n1, n2⟩ := logistic_near hp (h24.le.trans (by norm_num))
          have hc := cube _ hp h24
          have e26 : (1 : ℝ) / 2 ^ 24 / 4 ≤ 1 / 2 ^ 25 := by norm_num
          have v1 : 1 / 2 < logistic (F32.val x) := by linarith only [n1, hc, hp]
          have v2 : logistic (F32.val x) < 1 / 2 + 1 / 2 ^ 25 := by linarith only [n2, h24, e26]
          by_cases h38 : F32.val x < 1 / 2 ^ 38
          · rw [ite_eq_left h38]
            obtain ⟨f, v⟩ := of_decodes dP38
            push_cast at v
            have v' : val (f64w wP38) = 1 / 2 ^ 38 := v
            exact edge_tiny_pos md f v'.ge (by rw [v']; exact e38) v1 v2
          · rw [ite_eq_right h38]
            exact edge_tiny_pos md yf (by rw [yv]; exact not_lt.1 h38) (by rw [yv]; exact h24.le) v1 v2
        · have h38 : ¬ F32.val x < 1 / 2 ^ 38 := fun h => h24 (lt_of_lt_of_le h e38)
          rw [ite_eq_right h38]
          obtain ⟨k, hk, hk2⟩ := grid (by rw [abs_of_pos hp]; exact not_lt.1 h24)
          have kn : 0 < k := by
            have : 0 < (k : ℝ) := by
              by_contra hc
              have : (k : ℝ) * (1 / 2 ^ 47) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)
              rw [← hk, yv] at this
              linarith only [this, hp]
            exact_mod_cast this
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.natAbs, by omega⟩
          rw [Nat.abs_cast] at hk2
          rw [← yv]
          exact edge_pos md yf (k := n) (by omega) (by exact_mod_cast hk2) (by rw [hk]; push_cast; ring)
    · simp only [hs, ite_false]
      -- `|x| ≥ 104`
      have h104 : 104 ≤ |F32.val x| := by
        by_contra h
        exact hm (hM.2 ⟨not_lt.1 hs, not_le.1 h⟩)
      by_cases hn : F32.val x < 0
      · simp only [hn, ite_true]
        rw [abs_of_neg hn] at h104
        exact ⟨0, const_cell dTiny 0 (by rw [g_zero]; norm_num) (by rw [g_one]; norm_num)
          (by norm_num) (by rw [g_zero]; exact logistic_pos _)
          (by rw [g_one]; exact (logistic_lt_exp _).trans (exp_104 (le_neg.1 h104)))⟩
      · simp only [hn, ite_false]
        rw [abs_of_nonneg (not_lt.1 hn)] at h104
        have h1 := one_sub_lt_logistic (F32.val x)
        have e : (7 : ℝ) / 10 * (25 : ℕ) ≤ 104 := by norm_num
        have h2 := exp_le_two_pow (x := -F32.val x) 25 (neg_le_neg (e.trans h104))
        have g4 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
        have g5 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
        exact ⟨127 * 2 ^ 24 - 1, const_cell dOneM _ (by rw [g4]; norm_num) (by rw [g5]; norm_num)
          (by norm_num) (by rw [g4]; linarith only [h1, h2]) (by rw [g5]; exact logistic_lt_one _)⟩

/-- **`log1pexp`**: for a finite `x < 24`, `spV` lies in the cell of `log1pexp x`. -/
theorem spV_cell {E L : Binary64 → Binary64} (hE : ExpRel E 690)
    (hL : L1pRel L (2 ^ 1000)) {X near : List (ℕ × ℕ)}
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
    obtain ⟨qf, qv⟩ := spQ_spec hE hL (pow_le_pow_right₀ (by norm_num) (by norm_num)) yf
      (by rw [yv]; linarith only [h104]) (by rw [yv]; linarith only [h24])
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
theorem ltV_cell {L : Binary64 → Binary64} (hL : L1pRel L (2 ^ 1000))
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
  have hMy : 2 ≤ (2 : ℝ) ^ 1000 * val (extF x) := by
    have h3 := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 150 ≤ 1000))
      (yv ▸ hmin) (by positivity) (by positivity)
    have e : (2 : ℝ) ^ 150 * (1 / 2 ^ 149) = 2 := by norm_num
    linarith only [h3, e]
  obtain ⟨qf, qv, s1, s2⟩ := ltQ_spec hL (pow_le_pow_right₀ (by norm_num) (by norm_num)) yf hMy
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
