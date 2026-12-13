/-
The binary64 `tan` within `2^p` ulps for `p = 2, 10, 27`: `RN(s/c)`, with `s` and `c` the `sin`
kernel of the same family at the table entries `k` and `k + 64` (`tanKerD`), after the reductions of
`mathri_tan_p0` (`tanG_spec`).

Each kernel is within `E·|sin X|` (`D1KerRel`), so the quotient `s/c` is within `2E(1 + 2E)·|tan x|`
(`quot_rel`) and its rounding adds `2^-53` (`rel_round64`):

    p = 2    `mathri_sin_p0`'s kernel, E = 23·2^-57     3.9·2^-53·|tan x|
    p = 10   `mathri_sin_p9`'s kernel, E = 225·2^-52   2^-43.18·|tan x|
    p = 27   `mathri_sin_p26`'s kernel, E = 15·2^-31    2^-26.09·|tan x|

`p = 2` comes from the faithful kernel, not from `mathri_sin_p2`'s: two of those (`3.4·2^-53` each)
only give `2^3` ulps.
-/
module

public import Mathri.Tan.F64.Fn
import Mathri.Sin.F64.P26.Kernel
public import Mathri.Cos.F64.Fn

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient of a `sin` kernel at `i` and `i + 64`, rounded once. -/
def tanKerD (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (i : BitVec 32) (rh rl : Binary64) :
    Binary64 :=
  ker i rh rl / ker (i + 64#32) rh rl

/-- The quotient of two values within `E` relative of `S` and `C` is within `2E(1 + 2E)` relative
of `S/C`. -/
private theorem quot_rel {s c S C E : ℝ} (hs : |s - S| ≤ E * |S|) (hc : |c - C| ≤ E * |C|) (hE0 : 0 ≤ E)
    (hE : E ≤ 1 / 4) (hC : C ≠ 0) :
    c ≠ 0 ∧ |s / c - S / C| ≤ 2 * E * (1 + 2 * E) * |S / C| := by
  have hCp : 0 < |C| := abs_pos.2 hC
  have hc' : (1 - E) * |C| ≤ |c| := by
    have := abs_sub_abs_le_abs_sub C c
    rw [abs_sub_comm] at hc
    linarith
  have hcp : 0 < |c| := lt_of_lt_of_le (by nlinarith) hc'
  have hc0 : c ≠ 0 := abs_pos.1 hcp
  refine ⟨hc0, ?_⟩
  have e : s / c - S / C = ((s - S) * C - S * (c - C)) / (c * C) := by field_simp; ring
  rw [e, abs_div, abs_mul, abs_div, div_le_iff₀ (mul_pos hcp hCp)]
  have hn : |(s - S) * C - S * (c - C)| ≤ 2 * E * (|S| * |C|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hs (abs_nonneg C)
    have h2 := mul_le_mul_of_nonneg_left hc (abs_nonneg S)
    nlinarith
  have e2 : 2 * E * (1 + 2 * E) * (|S| / |C|) * (|c| * |C|) = 2 * E * (1 + 2 * E) * (|S| * |c|) := by
    field_simp
  rw [e2]
  have hS0 := abs_nonneg S
  -- `|c| ≥ (1 - E)|C|` and `(1 + 2E)(1 - E) ≥ 1`
  have h3 : |S| * ((1 - E) * |C|) ≤ |S| * |c| := mul_le_mul_of_nonneg_left hc' hS0
  have h4 : (1 : ℝ) ≤ (1 + 2 * E) * (1 - E) := by nlinarith
  have h5 : 0 ≤ 2 * E * (1 + 2 * E) := by positivity
  have h6 : 2 * E * (|S| * |C|) ≤ 2 * E * (1 + 2 * E) * (|S| * ((1 - E) * |C|)) := by
    have : 2 * E * (1 + 2 * E) * (|S| * ((1 - E) * |C|)) =
        2 * E * ((1 + 2 * E) * (1 - E)) * (|S| * |C|) := by ring
    rw [this]
    have hSC : 0 ≤ |S| * |C| := mul_nonneg hS0 hCp.le
    have : 2 * E * 1 ≤ 2 * E * ((1 + 2 * E) * (1 - E)) := mul_le_mul_of_nonneg_left h4 (by linarith)
    nlinarith
  have h7 := mul_le_mul_of_nonneg_left h3 h5
  linarith

set_option maxRecDepth 10000 in
/-- **The quotient kernel is within `2^p` ulps** for a `sin` kernel within `E·|sin X|`. -/
theorem tanKerD_ok {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {ε E : ℝ} {p : ℤ}
    (hk : D1KerRel ker ε E) (hε : 1 / 2 ^ 102 ≤ ε) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 4)
    (hp : (2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139) * 2 ^ 53 ≤
      2 ^ p) :
    TanKerOK (tanKerD ker) p := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  have hl' : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70 := by
    have := abs_nonneg (val rh)
    linarith
  have hred' : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      ε * |x - K * Real.pi / 128| + 1 / 2 ^ 125 := by
    have := mul_le_mul_of_nonneg_right hε (abs_nonneg (x - K * Real.pi / 128))
    linarith
  obtain ⟨fs, es⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh hl' hrh0
    (by congr 1; ring) hr hred' hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc, ec⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128) (idx_add64 hi) frh frl
    hh hl' hrh0 (by congr 1; push_cast; ring) hr hred' hS'
  rw [Real.sin_add_pi_div_two] at ec
  have hCp : 0 < |Real.cos x| := lt_of_lt_of_le (by norm_num) hC
  obtain ⟨hc0, hq⟩ := quot_rel es ec hE0 hE (abs_pos.1 hCp)
  rw [← Real.tan_eq_sin_div_cos] at hq
  have hT : |Real.tan x| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ hCp]
    calc |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
      _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
      _ ≤ 2 ^ 61 * |Real.cos x| := by gcongr
  have hTl : 1 / 2 ^ 61 ≤ |Real.tan x| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hCp]
    have := Real.abs_cos_le_one x
    nlinarith
  have ha : 2 * E * (1 + 2 * E) ≤ 1 := by nlinarith
  have fq : Fin64 (tanKerD ker i rh rl) := by
    refine div_fin fs fc hc0 (fin_le ?_)
    have := abs_le_of_sub hq
    have : 2 * E * (1 + 2 * E) * |Real.tan x| ≤ |Real.tan x| :=
      mul_le_of_le_one_left (abs_nonneg _) ha
    linarith
  refine ⟨fq, ?_⟩
  unfold tanKerD at fq ⊢
  rw [div_val fc fq]
  exact ulp_of_rel64 (rel_round64 hq hTl) hp

/-! ## The program -/

/-- The quotient kernel as a program, in the context `[rl, rh, i, …]`: the `sin` kernel `kerIR`,
called as the C function `name` at `i` and `i + 64`, and one division. -/
def tanKerDIR (name : String) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .div64 (kerCall name kerIR) (kerCallAt name kerIR 64#32)

theorem tanKerDIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (name : String) (h : D1KerIR kerIR ker) :
    D1KerIR (tanKerDIR name kerIR) (tanKerD ker) := by
  intro Γ i rh rl ρ
  have h1 := kerCall_eval name h i rh rl ρ
  have h2 := kerCallAt_eval name 64#32 h i rh rl ρ
  simp only [tanKerDIR, Exp.evalP] at h1 h2 ⊢
  rw [h1, h2]
  rfl

/-- The function: the `sin` family's program with the quotient kernel, printed once as the C
function `tname` around the `sin` kernel `kname`. -/
def tanDFn (name tname kname : String)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Fn1D :=
  d1Fn name (d1CWIR (kerCall tname (tanKerDIR kname kerIR))) (kerCall tname (tanKerDIR kname kerIR))

/-- **The binary64 `tan` within `2^p` ulps**, for a `sin` kernel within `E·|sin X|`. -/
theorem tanDFn_spec {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {ε E : ℝ} {p : ℤ}
    (hir : D1KerIR kerIR ker) (hk : D1KerRel ker ε E) (hε : 1 / 2 ^ 102 ≤ ε) (hE0 : 0 ≤ E)
    (hE : E ≤ 1 / 4)
    (hp : (2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139) * 2 ^ 53 ≤
      2 ^ p) (hp0 : 0 ≤ p) (name tname kname : String) :
    TanSpec64 (tanDFn name tname kname kerIR).run p := by
  have hki : D1KerIR (kerCall tname (tanKerDIR kname kerIR)) (tanKerD ker) :=
    kerCall_eval _ (tanKerDIR_eval kname hir)
  have e : (tanDFn name tname kname kerIR).run = d1SinG d1CWF (tanKerD ker) :=
    funext (d1Fn_run (d1CWIR_eval hki) hki name)
  rw [e]
  exact tanG_spec c64CW_ok (tanKerD_ok hk hε hE0 hE hp) hp0

end Mathri.Tan
