/-
The cells of the fast paths of the correctly rounded binary64 `tgamma` and `lgamma`
(`Mathri.Lgamma.F64.CR.FastData`), as real polynomials, and their bounds (certificates
`FastCert`, checks `FastCheck`):

* `tgC` (`k = -16 … 16`): `|P(z) - Γ(1 + (k + z)/32)| ≤ 2^-73·Γ(1 + (k + z)/32)` on `|z| ≤ 1/2`;
* `lgC`: `|P(z) - log Γ(1 + (k + z)/32)| ≤ 2^-75`;
* `zf` (center `c`, radius `R`): `|H(u) - (log |Γ(c + u)| - log |Γ(c)|)/u| ≤ 2^-73·|H(u)|` on
  `0 < |u| ≤ R`, `a0` within `2^-106·|a0|` of `log |Γ(c)|`.

`tools/gen/gamma/gen_gamma64fast.py` measures (at 100 points of each cell) `2^-74.6`, `2^-76.1`, `2^-73.5`.
-/
module

public import Mathri.Lgamma.F64.CR.FastKer
public import Mathri.Real.ListPoly
public import Mathri.Lgamma.F64.CR.FastCheck
import Mathri.Lgamma.F64.CR.FastCert

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Real FloatLib.Floats
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Lgamma.F64.CR.FastCert
open Mathri.Lgamma.F64.CR.FastData

/-- The coefficients of a cell as reals: `c_j = val h + val l` for `j < 4`, `val c_j` above. -/
noncomputable def cellR (ws : List Nat) : List ℝ :=
  (List.range 4).map (fun j => val (fw (ws.getD (2 * j) 0)) + val (fw (ws.getD (2 * j + 1) 0))) ++
    (ws.drop 8).map fun w => val (fw w)

/-- The polynomial of a cell at `z`. -/
noncomputable def cellPv (ws : List Nat) (z : ℝ) : ℝ :=
  ((cellR ws).zipIdx.map fun p => p.1 * z ^ p.2).sum

private theorem sum_zipIdx_pow (z : ℝ) : ∀ (q : List ℚ) (n : ℕ),
    (((q.map fun a : ℚ => (a : ℝ)).zipIdx n).map fun p => p.1 * z ^ p.2).sum = z ^ n * pv q z
  | [], n => by simp
  | c :: cs, n => by
    simp only [List.map_cons, List.zipIdx_cons, List.sum_cons, pv_cons,
      sum_zipIdx_pow z cs (n + 1)]
    ring

/-- The words of a finite cell give its rational polynomial. -/
theorem cellPv_eq {ws : List Nat} (h : ws.all isFinW = true) (z : ℝ) :
    cellPv ws z = pv (cellQ ws) z := by
  have hw : ∀ w ∈ ws, val (fw w) = (dq w : ℝ) := fun w hm =>
    (of_decodes (decodes_dq ((List.all_eq_true.1 h) w hm))).2
  have hg : ∀ i, val (fw (ws.getD i 0)) = (dq (ws.getD i 0) : ℝ) := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < ws.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact hw _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact (of_decodes (w := 0) (q := dq 0) (by decide +kernel)).2
  have e : cellR ws = (cellQ ws).map fun a : ℚ => (a : ℝ) := by
    unfold cellR cellQ
    rw [List.map_append, List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun j _ => ?_)
      (List.map_congr_left fun w hm => ?_)
    · simp only [Function.comp, hg, Rat.cast_add]
    · exact hw w (List.mem_of_mem_drop hm)
  unfold cellPv
  rw [e, sum_zipIdx_pow, pow_zero, one_mul]

private theorem one_div_64_lt_cc (k : ℕ) : (1 : ℚ) / 64 < cc k := by
  have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  unfold cc; linarith only [this]

private theorem cc_add (k : ℕ) (z : ℝ) :
    (cc k : ℝ) + z / 32 = 1 + ((k : ℝ) - 16 + z) / 32 := by
  unfold cc; push_cast; ring

/-- **The cells of `Γ(1 + t)`.** -/
theorem tgC_spec {k : Nat} (hk : k < 33) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |cellPv (tgC.getD k []) z - Real.Gamma (1 + ((k : ℝ) - 16 + z) / 32)| ≤
      Real.Gamma (1 + ((k : ℝ) - 16 + z) / 32) / 2 ^ 73 := by
  obtain ⟨a, ha⟩ := tg_ok k hk
  obtain ⟨hfin, h⟩ := tgOKw_spec (one_div_64_lt_cc k) ha hz
  rw [cellPv_eq hfin, ← cc_add]
  exact h

/-- **The cells of `log Γ(1 + t)`.** -/
theorem lgC_spec {k : Nat} (hk : k < 33) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |cellPv (lgC.getD k []) z - Real.log (Real.Gamma (1 + ((k : ℝ) - 16 + z) / 32))| ≤
      1 / 2 ^ 75 := by
  obtain ⟨a, ha⟩ := lg_ok k hk
  obtain ⟨hfin, h⟩ := lgOKw_spec (one_div_64_lt_cc k) ha hz
  rw [cellPv_eq hfin, ← cc_add]
  exact h

/-- **The zero cells**: `H` relatively within `2^-73` of `(log |Γ(c + u)| - log |Γ(c)|)/u`, and
`a0` within `2^-106·|a0|` of `log |Γ(c)|`. -/
theorem zf_spec {j : Nat} (hj : j < zf.length) :
    let z := zf.getD j []
    let c := val (fw (z.getD 0 0))
    let a0 := val (fw (z.getD 1 0)) + val (fw (z.getD 2 0))
    |a0 - Real.log (abs (Real.Gamma c))| ≤ |a0| / 2 ^ 106 ∧
      ∀ u : ℝ, u ≠ 0 → |u| ≤ val (fw (z.getD 3 0)) →
        |cellPv (z.drop 4) u -
            (Real.log (abs (Real.Gamma (c + u))) - Real.log (abs (Real.Gamma c))) / u| ≤
          |cellPv (z.drop 4) u| / 2 ^ 73 := by
  intro z c a0
  obtain ⟨a, ha⟩ := zf_ok j (zf_length ▸ hj)
  change zfOKw z a = true at ha
  obtain ⟨hfin, h0, h⟩ := zfOKw_spec ha
  have hg : ∀ i, val (fw (z.getD i 0)) = (dq (z.getD i 0) : ℝ) := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < z.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact (of_decodes (decodes_dq ((List.all_eq_true.1 hfin) _ (List.getElem_mem hi)))).2
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact (of_decodes (w := 0) (q := dq 0) (by decide +kernel)).2
  have hdrop : (z.drop 4).all isFinW = true :=
    List.all_eq_true.2 fun w hm => (List.all_eq_true.1 hfin) w (List.mem_of_mem_drop hm)
  have hc : c = (dq (z.getD 0 0) : ℝ) := hg 0
  have ha0 : a0 = (dq (z.getD 1 0) : ℝ) + dq (z.getD 2 0) := by simp only [a0, hg]
  refine ⟨?_, fun u hu0 hu => ?_⟩
  · rw [hc, ha0]; exact h0
  · rw [cellPv_eq hdrop, hc]
    rw [hg 3] at hu
    exact h u hu0 hu

end Mathri.Lgamma
