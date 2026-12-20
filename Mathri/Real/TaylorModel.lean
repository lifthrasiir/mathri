/-
Taylor models on `[-r, r]` over the rationals, for the certificates of polynomial kernels whose
function is a composition (`Γ = exp ∘ log Γ`):

* `TM r f T`: `|f x - pv T.p x| ≤ T.e` for `|x| ≤ r`;
* `tmRed`: keep the first `D` coefficients, each rounded down to a multiple of `2^-K`, the
  difference going into the error (`tm_red`), which keeps the kernel's rationals small;
* `tmAdd`, `tmSmul`, `tmMul` (`tm_add`, `tm_smul`, `tm_mul`);
* `tmExp`: `exp ∘ f` from Taylor's polynomial of `exp` of degree `M - 1` and `Real.exp_bound`,
  where `|f| ≤ 1` (`tm_exp`).
-/
module

public import Mathri.Real.ListPoly
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace Mathri.Real

open Finset

/-- A polynomial and an error bound. -/
structure TMod where
  p : List ℚ
  e : ℚ
  deriving DecidableEq

/-- `T` is a Taylor model of `f` on `[-r, r]`. -/
def TM (r : ℚ) (f : ℝ → ℝ) (T : TMod) : Prop := ∀ x : ℝ, |x| ≤ r → |f x - pv T.p x| ≤ T.e

/-- `q` rounded down to a multiple of `2^-K`. -/
def rdK (K : ℕ) (q : ℚ) : ℚ := (⌊q * 2 ^ K⌋ : ℚ) / 2 ^ K

/-- `q` rounded up to a multiple of `2^-K`. -/
def ruK (K : ℕ) (q : ℚ) : ℚ := (⌈q * 2 ^ K⌉ : ℚ) / 2 ^ K

theorem le_ruK (K : ℕ) (q : ℚ) : q ≤ ruK K q := by
  unfold ruK
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

/-- The error bound rounded up to a multiple of `2^-K`, which keeps its denominator small. -/
def tmUp (K : ℕ) (T : TMod) : TMod := ⟨T.p, ruK K T.e⟩

theorem tm_up {r : ℚ} {f : ℝ → ℝ} {T : TMod} (h : TM r f T) (K : ℕ) : TM r f (tmUp K T) := by
  intro x hx
  have h1 := h x hx
  have h2 : (T.e : ℝ) ≤ (ruK K T.e : ℚ) := by exact_mod_cast le_ruK K T.e
  simp only [tmUp]
  linarith

/-- The first `D` coefficients rounded, the rest dropped, and the error of both added (and rounded
up). -/
def tmRed (r : ℚ) (D K : ℕ) (T : TMod) : TMod :=
  let q := (T.p.take D).map (rdK K)
  ⟨q, ruK K (T.e + pabs (padd T.p (psmul (-1) q)) r)⟩

theorem tm_red {r : ℚ} {f : ℝ → ℝ} {T : TMod} (h : TM r f T) (D K : ℕ) : TM r f (tmRed r D K T) := by
  intro x hx
  simp only [tmRed]
  set q := (T.p.take D).map (rdK K)
  have h1 := h x hx
  have h2 := abs_pv_le hx (padd T.p (psmul (-1) q))
  rw [pv_padd, pv_psmul] at h2
  push_cast at h2 ⊢
  have e : f x - pv q x = (f x - pv T.p x) + (pv T.p x + -1 * pv q x) := by ring
  rw [e]
  have h3 : ((T.e + pabs (padd T.p (psmul (-1) q)) r : ℚ) : ℝ) ≤
      (ruK K (T.e + pabs (padd T.p (psmul (-1) q)) r) : ℚ) := by exact_mod_cast le_ruK _ _
  push_cast at h3
  exact (abs_add_le _ _).trans (by linarith)

/-- The constant `a`. -/
def tmConst (a : ℚ) : TMod := ⟨[a], 0⟩

theorem tm_const {r : ℚ} (a : ℚ) : TM r (fun _ => (a : ℝ)) (tmConst a) := by
  intro x _; simp [tmConst]

/-- The identity. -/
def tmId : TMod := ⟨[0, 1], 0⟩

theorem tm_id {r : ℚ} : TM r (fun x => x) tmId := by
  intro x _; simp [tmId]

def tmAdd (A B : TMod) : TMod := ⟨padd A.p B.p, A.e + B.e⟩

theorem tm_add {r : ℚ} {f g : ℝ → ℝ} {A B : TMod} (hA : TM r f A) (hB : TM r g B) :
    TM r (fun x => f x + g x) (tmAdd A B) := by
  intro x hx
  simp only [tmAdd, pv_padd]; push_cast
  have e : f x + g x - (pv A.p x + pv B.p x) = (f x - pv A.p x) + (g x - pv B.p x) := by ring
  rw [e]; exact (abs_add_le _ _).trans (by linarith [hA x hx, hB x hx])

def tmSmul (a : ℚ) (A : TMod) : TMod := ⟨psmul a A.p, |a| * A.e⟩

theorem tm_smul {r : ℚ} {f : ℝ → ℝ} {A : TMod} (a : ℚ) (hA : TM r f A) :
    TM r (fun x => a * f x) (tmSmul a A) := by
  intro x hx
  simp only [tmSmul, pv_psmul]; push_cast
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hA x hx) (abs_nonneg _)

/-- The product: `|fg - pq| ≤ e_f·(Σ|q| + e_g) + Σ|p|·e_g`. -/
def tmMul (r : ℚ) (A B : TMod) : TMod :=
  ⟨pmul A.p B.p, A.e * (pabs B.p r + B.e) + pabs A.p r * B.e⟩

theorem tm_mul {r : ℚ} {f g : ℝ → ℝ} {A B : TMod} (hA : TM r f A) (hB : TM r g B) :
    TM r (fun x => f x * g x) (tmMul r A B) := by
  intro x hx
  simp only [tmMul, pv_pmul]; push_cast
  have ha := hA x hx
  have hb := hB x hx
  have hpa := abs_pv_le hx A.p
  have hpb := abs_pv_le hx B.p
  have hea : (0 : ℝ) ≤ A.e := (abs_nonneg _).trans ha
  have hgb : |g x| ≤ pabs B.p r + B.e := by
    have := abs_sub_abs_le_abs_sub (g x) (pv B.p x); linarith
  have e : f x * g x - pv A.p x * pv B.p x = (f x - pv A.p x) * g x + pv A.p x * (g x - pv B.p x) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have t1 : |f x - pv A.p x| * |g x| ≤ A.e * (pabs B.p r + B.e) :=
    mul_le_mul ha (by exact_mod_cast hgb) (abs_nonneg _) hea
  have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (abs_nonneg x).trans hx
  have hpa0 : (0 : ℝ) ≤ pabs A.p r := by exact_mod_cast pabs_nonneg hr0 A.p
  have t2 : |pv A.p x| * |g x - pv B.p x| ≤ pabs A.p r * B.e :=
    mul_le_mul hpa hb (abs_nonneg _) hpa0
  linarith

/-- `Σ_{i<M} f^i/i!` from the term `t = f^i/i!` and the partial sum `s`, reducing each product. -/
def tmExpSum (r : ℚ) (D K : ℕ) (A : TMod) : ℕ → TMod → TMod → ℕ → TMod
  | 0, _, s, _ => s
  | n + 1, t, s, i =>
    let t' := tmRed r D K (tmSmul (1 / ((i + 1 : ℕ) : ℚ)) (tmMul r t A))
    tmExpSum r D K A n t' (tmAdd s t') (i + 1)

private theorem tm_expSum {r : ℚ} {f : ℝ → ℝ} {A : TMod} (hA : TM r f A) (D K : ℕ) :
    ∀ (n i : ℕ) (t s : TMod), TM r (fun x => f x ^ i / (i.factorial : ℝ)) t →
      TM r (fun x => ∑ j ∈ range (i + 1), f x ^ j / (j.factorial : ℝ)) s →
      TM r (fun x => ∑ j ∈ range (i + n + 1), f x ^ j / (j.factorial : ℝ))
        (tmExpSum r D K A n t s i)
  | 0, i, t, s, _, hs => by simpa [tmExpSum] using hs
  | n + 1, i, t, s, ht, hs => by
    simp only [tmExpSum]
    have ht' : TM r (fun x => f x ^ (i + 1) / ((i + 1).factorial : ℝ))
        (tmRed r D K (tmSmul (1 / ((i + 1 : ℕ) : ℚ)) (tmMul r t A))) := by
      have h1 := tm_red (tm_smul (1 / ((i + 1 : ℕ) : ℚ)) (tm_mul ht hA)) D K
      intro x hx
      have := h1 x hx
      simp only at this ⊢
      have e : (((1 / ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ) * (f x ^ i / (i.factorial : ℝ) * f x)) =
          f x ^ (i + 1) / ((i + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring
      rwa [e] at this
    have hs' := tm_add hs ht'
    have := tm_expSum hA D K n (i + 1) _ _ ht' (by
      intro x hx
      have := hs' x hx
      simp only at this ⊢
      rwa [show ∑ j ∈ range (i + 1), f x ^ j / (j.factorial : ℝ) + f x ^ (i + 1) /
        ((i + 1).factorial : ℝ) = ∑ j ∈ range (i + 1 + 1), f x ^ j / (j.factorial : ℝ) by
          rw [sum_range_succ _ (i + 1)]] at this)
    simpa [show i + 1 + n + 1 = i + (n + 1) + 1 by ring] using this

/-- `exp ∘ f`, from Taylor's polynomial of degree `M - 1`, where `|f| ≤ Σ|p| + e ≤ 1`. -/
def tmExp (r : ℚ) (D K M : ℕ) (A : TMod) : TMod :=
  let S := tmExpSum r D K A (M - 1) (tmConst 1) (tmConst 1) 0
  let U := pabs A.p r + A.e
  ⟨S.p, S.e + U ^ M * ((M + 1 : ℕ) / ((M.factorial : ℚ) * M))⟩

theorem tm_exp {r : ℚ} {f : ℝ → ℝ} {A : TMod} (hA : TM r f A) (D K M : ℕ) (hM : 0 < M)
    (hU : pabs A.p r + A.e ≤ 1) : TM r (fun x => Real.exp (f x)) (tmExp r D K M A) := by
  intro x hx
  simp only [tmExp]
  have hS := tm_expSum hA D K (M - 1) 0 (tmConst 1) (tmConst 1)
    (by intro y _; simp [tmConst]) (by intro y _; simp [tmConst]) x hx
  rw [show 0 + (M - 1) + 1 = M by omega] at hS
  have hfx : |f x| ≤ pabs A.p r + A.e := by
    have h1 := hA x hx
    have h2 := abs_pv_le hx A.p
    have := abs_sub_abs_le_abs_sub (f x) (pv A.p x)
    linarith
  have hf1 : |f x| ≤ 1 := hfx.trans (by exact_mod_cast hU)
  have hb := Real.exp_bound hf1 hM
  have hpow : |f x| ^ M ≤ ((pabs A.p r + A.e : ℚ) : ℝ) ^ M :=
    pow_le_pow_left₀ (abs_nonneg _) (by push_cast; exact hfx) M
  have hc : (0 : ℝ) ≤ (M.succ : ℝ) / ((M.factorial : ℝ) * M) := by positivity
  have e : Real.exp (f x) - pv (tmExpSum r D K A (M - 1) (tmConst 1) (tmConst 1) 0).p x =
      (Real.exp (f x) - ∑ j ∈ range M, f x ^ j / (j.factorial : ℝ)) +
      (∑ j ∈ range M, f x ^ j / (j.factorial : ℝ) -
        pv (tmExpSum r D K A (M - 1) (tmConst 1) (tmConst 1) 0).p x) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  push_cast
  have t := mul_le_mul_of_nonneg_right hpow hc
  push_cast at t
  have : (M.succ : ℝ) = (M : ℝ) + 1 := by push_cast; ring
  rw [this] at hb
  simp only at hS
  have hb' : |Real.exp (f x) - ∑ j ∈ range M, f x ^ j / (j.factorial : ℝ)| ≤
      |f x| ^ M * (((M : ℝ) + 1) / ((M.factorial : ℝ) * M)) := by
    simpa [mul_div_assoc] using hb
  linarith

end Mathri.Real
