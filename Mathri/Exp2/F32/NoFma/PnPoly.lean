/-
The FMA-free Horner kernel of the coarse binary32 tiers of `exp2f` and `expf` (`p6`, `p16`
without FMA): `p = 1 + r·(c1 + r·(c2 + …))` with a rounded product and a rounded sum per step
(`hornerNF`), in place of one FMA per step (`Mathri.Kernel.hornerF`).

* `hornerN_spec`: on `|r| ≤ 1/2` with coefficients of magnitude up to `2`, every step is finite and
  the result is within `hornerNE` of the exact polynomial. Per step, with `Q` the inner polynomial
  and `E` its error, the product adds `|S|·E + u·(|S·Q| + |S|·E) + η` and the sum `u·|…| + η`.
* `e2pKNL_rel`: the kernel's relative error against `2^r`, from one inequality in `r` that an
  instance checks with `interval` (as `Mathri.Exp2.e2pKL_rel` with FMA).
* `hornerNKIR`: the kernel as a MathriIR term, and its evaluation.
-/
module

public import Mathri.Exp2.F32.PnPoly
public import Mathri.Exp2.F32.PnFn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F32 Mathri.Kernel FloatLib.Floats

/-! ## Horner's rule without FMA -/

/-- `c + s·(d + s·(…))`, coefficients from the lowest degree, a product and a sum per step. -/
def hornerNF (s : Binary32) : Binary32 → List Binary32 → Binary32
  | c, [] => c
  | c, d :: ds => s * hornerNF s d ds + c

/-- The error after the product of one step, for the inner polynomial `Q` within `E`. -/
noncomputable def hornerND (S E Q : ℝ) : ℝ := |S| * E + (u * (|S * Q| + |S| * E) + η)

/-- A bound on the error of `hornerNF` on an exact argument `S`. -/
noncomputable def hornerNE (S : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | c, d :: ds =>
    hornerND S (hornerNE S d ds) (hornerR S d ds) +
      (u * (|S * hornerR S d ds + c| + hornerND S (hornerNE S d ds) (hornerR S d ds)) + η)

private theorem add_errN {a b : Binary32} (h : Fin32 (a + b)) :
    |val (a + b) - (val a + val b)| ≤ u * |val a + val b| + η :=
  (ExecFloat.Binary.abs_toReal_add_sub_le h).trans (halfUlp_le _)

/-- **Horner's rule without FMA** on `|s| ≤ 1/2` with coefficients of magnitude at most `2`:
finite, within `hornerNE` of the exact polynomial, which stays within `4`, with an error below `1`. -/
theorem hornerN_spec (s : Binary32) (hs : Fin32 s) (hS : |val s| ≤ 1 / 2) :
    ∀ (c : Binary32) (cs : List Binary32), Fin32 c → |val c| ≤ 2 →
      (∀ d ∈ cs, Fin32 d ∧ |val d| ≤ 2) →
      Fin32 (hornerNF s c cs) ∧
        |val (hornerNF s c cs) - hornerR (val s) (val c) (cs.map val)| ≤
          hornerNE (val s) (val c) (cs.map val) ∧
        |hornerR (val s) (val c) (cs.map val)| ≤ 4 ∧ hornerNE (val s) (val c) (cs.map val) ≤ 1
  | c, [], hc, hc2, _ => ⟨hc, by simp [hornerNF, hornerR, hornerNE],
      by simp only [List.map_nil, hornerR]; linarith only [hc2], by simp [hornerNE]⟩
  | c, d :: ds, hc, hc2, hcs => by
    obtain ⟨hdf, hd2⟩ := hcs d (by simp)
    obtain ⟨hq, he, hQ4, hE1⟩ := hornerN_spec s hs hS d ds hdf hd2
      (fun e he => hcs e (by simp [he]))
    simp only [List.map_cons, hornerNF, hornerR, hornerNE]
    generalize hornerNF s d ds = q at hq he
    generalize hornerR (val s) (val d) (ds.map val) = Q at he hQ4 ⊢
    generalize hornerNE (val s) (val d) (ds.map val) = E at he hE1 ⊢
    have hE0 : 0 ≤ E := (abs_nonneg _).trans he
    have hu : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have hu0 : 0 ≤ u := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    have hη0 : 0 ≤ η := by rw [η_eq]; norm_num
    set S := val s with hSd
    have hS0 := abs_nonneg S
    -- the product
    have hsq : |S * val q - S * Q| ≤ |S| * E := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left he hS0
    have hsqa : |S * val q| ≤ |S * Q| + |S| * E := by
      have := abs_sub_abs_le_abs_sub (S * val q) (S * Q); linarith only [this, hsq]
    have hSQ : |S * Q| ≤ 2 := by
      rw [abs_mul]
      calc |S| * |Q| ≤ 1 / 2 * 4 := mul_le_mul hS hQ4 (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    have hSE : |S| * E ≤ 1 / 2 := by
      calc |S| * E ≤ 1 / 2 * 1 := mul_le_mul hS hE1 hE0 (by norm_num)
        _ = 1 / 2 := by norm_num
    have h127 : (5 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [Mathri.F32.two_127]; norm_num
    have hpf : Fin32 (s * q) := mul_fin hs hq (by linarith only [hsqa, hSQ, hSE, h127])
    have hpe := mul_err hpf
    rw [← hSd] at hpe
    have hD : |val (s * q) - S * Q| ≤ hornerND S E Q := by
      unfold hornerND
      have h1 : u * |S * val q| ≤ u * (|S * Q| + |S| * E) := mul_le_mul_of_nonneg_left hsqa hu0
      have := abs_sub_le (val (s * q)) (S * val q) (S * Q)
      linarith only [this, hpe, hsq, h1]
    have hD0 : 0 ≤ hornerND S E Q := (abs_nonneg _).trans hD
    have hD1 : hornerND S E Q ≤ 1 / 2 + 3 / 1000 := by
      unfold hornerND
      have h1 : u * (|S * Q| + |S| * E) ≤ 1 / 1000 * (5 / 2) :=
        mul_le_mul hu (by linarith only [hSQ, hSE]) (by positivity) (by norm_num)
      linarith only [hSE, h1, hη]
    -- the sum
    have hSQc : |S * Q + val c| ≤ 4 := by
      have := abs_add_le (S * Q) (val c); linarith only [this, hSQ, hc2]
    have hza : |val (s * q) + val c| ≤ |S * Q + val c| + hornerND S E Q := by
      have := abs_sub_abs_le_abs_sub (val (s * q) + val c) (S * Q + val c)
      have e : val (s * q) + val c - (S * Q + val c) = val (s * q) - S * Q := by ring
      rw [e] at this; linarith only [this, hD]
    have hzf : Fin32 (s * q + c) := add_fin hpf hc (by linarith only [hza, hSQc, hD1, h127])
    have hze := add_errN hzf
    refine ⟨hzf, ?_, hSQc, ?_⟩
    · have h1 : u * |val (s * q) + val c| ≤ u * (|S * Q + val c| + hornerND S E Q) :=
        mul_le_mul_of_nonneg_left hza hu0
      have := abs_sub_le (val (s * q + c)) (val (s * q) + val c) (S * Q + val c)
      have e : val (s * q) + val c - (S * Q + val c) = val (s * q) - S * Q := by ring
      rw [e] at this
      linarith only [this, hze, hD, h1]
    · have h1 : u * (|S * Q + val c| + hornerND S E Q) ≤ 1 / 1000 * 5 :=
        mul_le_mul hu (by linarith only [hSQc, hD1]) (by positivity) (by norm_num)
      generalize u = U at h1 ⊢
      generalize η = H at hη ⊢
      linarith only [hD1, h1, hη]

theorem hornerNE_nonneg (S : ℝ) : ∀ (c : ℝ) (cs : List ℝ), 0 ≤ hornerNE S c cs
  | _, [] => le_refl _
  | c, d :: ds => by
    have := hornerNE_nonneg S d ds
    unfold hornerNE hornerND
    have : (0 : ℝ) ≤ η := by positivity
    have : (0 : ℝ) ≤ u := by positivity
    positivity

/-! ## The kernel -/

/-- The kernel without FMA: `1 + r·(c1 + r·(c2 + …))`. -/
def e2pKN (cs : List Binary32) (r : Binary32) : Binary32 := hornerNF r e2ONE cs

/-- **The kernel's relative error** against `2^r` with coefficients up to `2`, from one inequality
in `r` that an instance checks with `interval`. -/
theorem e2pKNL_rel {cs : List Binary32} (hcs : ∀ d ∈ cs, Fin32 d) (hc2 : ∀ d ∈ cs, |val d| ≤ 2)
    {ε : ℝ}
    (hnum : ∀ r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      hornerNE r 1 (cs.map val) + (|hornerR r 1 (cs.map val) - e2T 10 r| + 1 / 2 ^ 36) ≤
        ε * (2 : ℝ) ^ r)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 1 / 2) :
    Fin32 (e2pKN cs r) ∧ |val (e2pKN cs r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r := by
  obtain ⟨hONE, hONEv⟩ := e2ONE_dec
  obtain ⟨hfin, herr, -, -⟩ := hornerN_spec r hr h e2ONE cs hONE (by rw [hONEv]; norm_num)
    (fun d hd => ⟨hcs d hd, hc2 d hd⟩)
  rw [hONEv] at herr
  refine ⟨hfin, ?_⟩
  have hT := e2T_near h
  have hn := hnum (val r) ⟨by linarith only [(abs_le.1 h).1], (abs_le.1 h).2⟩
  unfold e2pKN
  calc |val (hornerNF r e2ONE cs) - (2 : ℝ) ^ val r|
      ≤ |val (hornerNF r e2ONE cs) - hornerR (val r) 1 (cs.map val)| +
          (|hornerR (val r) 1 (cs.map val) - e2T 10 (val r)| + |(2 : ℝ) ^ val r - e2T 10 (val r)|) := by
        refine (abs_sub_le _ (hornerR (val r) 1 (cs.map val)) _).trans (add_le_add le_rfl ?_)
        rw [abs_sub_comm ((2 : ℝ) ^ val r)]
        exact abs_sub_le _ _ _
    _ ≤ ε * (2 : ℝ) ^ val r := by linarith only [herr, hT, hn]

/-! ## The program -/

/-- The kernel by Horner's scheme without FMA on `r` (variable 0), with the coefficient words
`[c1, …, cn]` (`e2pKN`). -/
def hornerNKIR {Γ : List Ty} : List Nat → Exp (.f32 :: Γ) .f32 → Exp (.f32 :: Γ) .f32
  | [], acc => acc
  | c :: cs, acc => .add (.mul (v# 0) (hornerNKIR cs (.f32 c))) acc

theorem hornerNKIR_eval {Γ : List Ty} (r : Binary32) (ρ : Env Γ) :
    ∀ (cs : List Nat) (acc : Exp (.f32 :: Γ) .f32),
      (hornerNKIR cs acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
        hornerNF r (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ))
          (cs.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32))
  | [], _ => rfl
  | c :: cs, acc => by
    simp only [hornerNKIR, Exp.evalP, Env.get, List.map_cons, hornerNF]
    rw [hornerNKIR_eval r ρ cs]
    rfl

/-- The kernel: `hornerNKIR` closed by the constant term `1`. -/
def e2pKNIR {Γ : List Ty} (cs : List Nat) : Exp (.f32 :: Γ) .f32 := hornerNKIR cs (.f32 0x3f800000)

theorem e2pKNIR_eval {Γ : List Ty} (r : Binary32) (ρ : Env Γ) (cs : List Nat) :
    (e2pKNIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      e2pKN (cs.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r := by
  rw [e2pKNIR, hornerNKIR_eval]
  rfl

end Mathri.Exp2
