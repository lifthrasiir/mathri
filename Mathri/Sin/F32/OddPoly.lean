/-
The odd polynomial kernel `y = r + (r²·r)·Q(r²)`, with `Q` evaluated by FMA Horner, and its rounding
error for every coefficient list.

The bound is stated as `|y - P(r)| ≤ |r|·kA(r²) + kB(r²)` where `kA`, `kB` are explicit real
functions of `S = r²` alone. A kernel instance then checks one inequality in the single variable
`S` with `interval`: no subdivision near `r = 0`, and no per-kernel proof script.
-/
module

public import Mathri.F32.Ops
public import Mathri.Real.SinTaylor

@[expose] public section

namespace Mathri.Kernel

open Mathri.F32 FloatLib.Floats

/-! ## Horner's rule with one FMA per step -/

/-- `c + s·(d + s·(…))`, coefficients from the lowest degree, one FMA per step. -/
def hornerF (s : Binary32) : Binary32 → List Binary32 → Binary32
  | c, [] => c
  | c, d :: ds => ExecFloat.Binary.fma s (hornerF s d ds) c

/-- The same polynomial in exact arithmetic. -/
def hornerR (S : ℝ) : ℝ → List ℝ → ℝ
  | c, [] => c
  | c, d :: ds => S * hornerR S d ds + c

/-- A bound on the error of `hornerF` when `|s - S| ≤ es`. -/
noncomputable def hornerE (S es : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | c, d :: ds =>
    (|S| + es) * hornerE S es d ds + es * |hornerR S d ds| +
      u * (|S * hornerR S d ds + c| + ((|S| + es) * hornerE S es d ds + es * |hornerR S d ds|)) + η

/-- No step of `hornerF` overflows. -/
def hornerSafe (S es : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | c, d :: ds => hornerSafe S es d ds ∧
      |S * hornerR S d ds + c| + ((|S| + es) * hornerE S es d ds + es * |hornerR S d ds|) ≤
        2 ^ (127 : ℤ)

theorem hornerE_nonneg (S es : ℝ) (hes : 0 ≤ es) :
    ∀ (c : ℝ) (cs : List ℝ), 0 ≤ hornerE S es c cs
  | _, [] => le_refl _
  | c, d :: ds => by
    have := hornerE_nonneg S es hes d ds
    unfold hornerE
    have : (0 : ℝ) ≤ η := by positivity
    have : (0 : ℝ) ≤ u := by positivity
    positivity

theorem horner_spec (s : Binary32) (S es : ℝ) (hs : Fin32 s) (hes : |val s - S| ≤ es) :
    ∀ (c : Binary32) (cs : List Binary32), Fin32 c → (∀ d ∈ cs, Fin32 d) →
      hornerSafe S es (val c) (cs.map val) →
      Fin32 (hornerF s c cs) ∧
        |val (hornerF s c cs) - hornerR S (val c) (cs.map val)| ≤ hornerE S es (val c) (cs.map val)
  | c, [], hc, _, _ => ⟨hc, by simp [hornerF, hornerR, hornerE]⟩
  | c, d :: ds, hc, hcs, hsafe => by
    obtain ⟨hsafe', hz⟩ := hsafe
    obtain ⟨hq, he⟩ := horner_spec s S es hs hes d ds (hcs d (by simp))
      (fun e he => hcs e (by simp [he])) hsafe'
    simp only [List.map_cons, hornerF, hornerR, hornerE]
    generalize hornerF s d ds = q at hq he
    generalize hornerR S (val d) (ds.map val) = Q at he hz ⊢
    generalize hornerE S es (val d) (ds.map val) = E at he hz ⊢
    -- the exact FMA argument is within `D` of `S·Q + c`
    have hsS : |val s| ≤ |S| + es := by
      have := abs_sub_abs_le_abs_sub (val s) S; linarith
    have hD : |val s * val q + val c - (S * Q + val c)| ≤ (|S| + es) * E + es * |Q| := by
      have e : val s * val q + val c - (S * Q + val c) = val s * (val q - Q) + (val s - S) * Q := by
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hsS he (abs_nonneg _)
          (by linarith [abs_nonneg S, (abs_nonneg _).trans hes]))
        (mul_le_mul_of_nonneg_right hes (abs_nonneg _))
    have hzabs : |val s * val q + val c| ≤ |S * Q + val c| + ((|S| + es) * E + es * |Q|) := by
      have := abs_sub_abs_le_abs_sub (val s * val q + val c) (S * Q + val c); linarith
    have hfin := fma_fin hs hq hc (hzabs.trans hz)
    refine ⟨hfin, ?_⟩
    have herr := fma_err hfin
    calc |val (ExecFloat.Binary.fma s q c) - (S * Q + val c)|
        ≤ |val (ExecFloat.Binary.fma s q c) - (val s * val q + val c)| +
            |val s * val q + val c - (S * Q + val c)| := abs_sub_le _ _ _
      _ ≤ (u * |val s * val q + val c| + η) + ((|S| + es) * E + es * |Q|) := add_le_add herr hD
      _ ≤ _ := by
          have : (0 : ℝ) ≤ u := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hzabs this]

/-! ## The odd kernel -/

/-- `r + (r²·r)·Q(r²)`: `s = r·r`, Horner in `s`, then one FMA. -/
def oddPolyF (c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (r * r * r) (hornerF (r * r) c cs) r

/-- The kernel polynomial in exact arithmetic. -/
def oddPolyR (c : ℝ) (cs : List ℝ) (x : ℝ) : ℝ := x + x ^ 2 * x * hornerR (x ^ 2) c cs

/-- The error allowance of `s = fl(r·r)` against `S = r²`. -/
noncomputable def kEs (S : ℝ) : ℝ := u * S + η

/-- The part of the kernel's rounding error proportional to `|r|`. -/
noncomputable def kA (c : ℝ) (cs : List ℝ) (S : ℝ) : ℝ :=
  (1 + u) * (S * hornerE S (kEs S) c cs +
    (u * (S + kEs S) + kEs S) * (hornerE S (kEs S) c cs + |hornerR S c cs|)) +
  u * |1 + S * hornerR S c cs|

/-- The absolute part of the kernel's rounding error. -/
noncomputable def kB (c : ℝ) (cs : List ℝ) (S : ℝ) : ℝ :=
  (1 + u) * η * (hornerE S (kEs S) c cs + |hornerR S c cs|) + η

/-- No operation of the kernel overflows, for `|r| ≤ 4`. -/
def kSafe (c : ℝ) (cs : List ℝ) (S : ℝ) : Prop :=
  hornerSafe S (kEs S) c cs ∧
    |1 + S * hornerR S c cs| + S * hornerE S (kEs S) c cs +
      (u * (S + kEs S) + kEs S) * (hornerE S (kEs S) c cs + |hornerR S c cs|) +
      hornerE S (kEs S) c cs + |hornerR S c cs| ≤ 2 ^ (120 : ℤ)

theorem oddPoly_spec (c : Binary32) (cs : List Binary32) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 4)
    (hsafe : kSafe (val c) (cs.map val) (val r ^ 2)) :
    Fin32 (oddPolyF c cs r) ∧
      |val (oddPolyF c cs r) - oddPolyR (val c) (cs.map val) (val r)| ≤
        |val r| * kA (val c) (cs.map val) (val r ^ 2) + kB (val c) (cs.map val) (val r ^ 2) := by
  obtain ⟨hhs, hfs⟩ := hsafe
  unfold oddPolyF oddPolyR kA kB
  generalize hx' : val r = x at hx hhs hfs ⊢
  generalize hS : x ^ 2 = S at hhs hfs ⊢
  have hS0 : 0 ≤ S := by rw [← hS]; positivity
  have hxx : val r * val r = S := by rw [hx', ← hS]; ring
  have hu : (0 : ℝ) ≤ u := by positivity
  have hη : (0 : ℝ) ≤ η := by positivity
  have hes0 : 0 ≤ kEs S := by unfold kEs; positivity
  -- s = fl(r·r)
  have hsfin : Fin32 (r * r) := mul_fin hr hr (by
    rw [hxx, abs_of_nonneg hS0, ← hS]
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ 4 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
      _ ≤ 2 ^ (127 : ℤ) := by norm_num)
  have hs := mul_err hsfin
  rw [hxx, abs_of_nonneg hS0] at hs
  have hsabs : |val (r * r)| ≤ S + kEs S := by
    have := abs_sub_abs_le_abs_sub (val (r * r)) S
    rw [abs_of_nonneg hS0] at this; unfold kEs; linarith
  -- the Horner part
  obtain ⟨hq, hqe⟩ := horner_spec (r * r) S (kEs S) hsfin (by unfold kEs; linarith) c cs hc hcs hhs
  generalize hornerF (r * r) c cs = q at hq hqe
  generalize hornerR S (val c) (cs.map val) = Q at hqe hfs ⊢
  generalize hornerE S (kEs S) (val c) (cs.map val) = E at hqe hfs ⊢
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hqe
  -- r3 = fl(s·r)
  have hS16 : S ≤ 16 := by
    rw [← hS]
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ 4 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
      _ = 16 := by norm_num
  have hu1 : u ≤ 1 / 16 := by
    unfold u; rw [show (-24 : ℤ) = -((24 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]; norm_num
  have hη1 : η ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hes : |val (r * r) - S| ≤ kEs S := hs
  have hes1 : kEs S ≤ 2 := by
    unfold kEs
    calc u * S + η ≤ 1 / 16 * 16 + 1 := add_le_add (mul_le_mul hu1 hS16 hS0 (by norm_num)) hη1
      _ = 2 := by norm_num
  generalize kEs S = es at hes hes0 hes1 hsabs hfs ⊢
  have hr3fin : Fin32 (r * r * r) := mul_fin hsfin hr (by
    rw [abs_mul, hx']
    calc |val (r * r)| * |x| ≤ (S + es) * 4 :=
          mul_le_mul hsabs hx (abs_nonneg _) (by linarith)
      _ ≤ 18 * 4 := by nlinarith
      _ ≤ 2 ^ (127 : ℤ) := by norm_num)
  have hr3 := mul_err hr3fin
  rw [hx'] at hr3
  generalize hr3e : val (r * r * r) = r3 at hr3
  generalize hs2 : val (r * r) = s2 at hr3 hes hsabs
  have he3 : |r3 - S * x| ≤ |x| * (u * (S + es) + es) + η := by
    have h1 : |s2 * x - S * x| ≤ es * |x| := by
      rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hes (abs_nonneg _)
    have h2 : |s2 * x| ≤ (S + es) * |x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hsabs (abs_nonneg _)
    calc |r3 - S * x| ≤ |r3 - s2 * x| + |s2 * x - S * x| := abs_sub_le _ _ _
      _ ≤ (u * |s2 * x| + η) + es * |x| := add_le_add hr3 h1
      _ ≤ (u * ((S + es) * |x|) + η) + es * |x| := by gcongr
      _ = |x| * (u * (S + es) + es) + η := by ring
  have hr3abs : |r3| ≤ S * |x| + (|x| * (u * (S + es) + es) + η) := by
    have := abs_sub_abs_le_abs_sub r3 (S * x)
    rw [abs_mul, abs_of_nonneg hS0] at this; linarith
  -- the final FMA
  generalize hγ : u * (S + es) + es = γ at he3 hr3abs hfs ⊢
  have hγ0 : 0 ≤ γ := by rw [← hγ]; positivity
  have hD : |r3 * val q + x - (x + S * x * Q)| ≤
      |x| * (S * E + γ * (E + |Q|)) + η * (E + |Q|) := by
    have e : r3 * val q + x - (x + S * x * Q) = r3 * (val q - Q) + (r3 - S * x) * Q := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul hr3abs hqe (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right he3 (abs_nonneg Q)
    nlinarith [abs_nonneg x, abs_nonneg Q]
  have hP : |x + S * x * Q| = |x| * |1 + S * Q| := by
    rw [← abs_mul]; congr 1; ring
  have hzabs : |r3 * val q + x| ≤ |x| * |1 + S * Q| + (|x| * (S * E + γ * (E + |Q|)) +
      η * (E + |Q|)) := by
    have := abs_sub_abs_le_abs_sub (r3 * val q + x) (x + S * x * Q); rw [hP] at this; linarith
  have hbig : |x| * |1 + S * Q| + (|x| * (S * E + γ * (E + |Q|)) + η * (E + |Q|)) ≤
      2 ^ (127 : ℤ) := by
    have h120 : (0 : ℝ) ≤ 2 ^ (120 : ℤ) := by positivity
    have e127 : (2 : ℝ) ^ (127 : ℤ) = 128 * 2 ^ (120 : ℤ) := by
      rw [show (127 : ℤ) = 7 + 120 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [e127]
    have hQ : 0 ≤ E + |Q| := by positivity
    have hA : 0 ≤ |1 + S * Q| + (S * E + γ * (E + |Q|)) := by positivity
    have h1 : |x| * (|1 + S * Q| + (S * E + γ * (E + |Q|))) ≤
        4 * (|1 + S * Q| + (S * E + γ * (E + |Q|))) := mul_le_mul_of_nonneg_right hx hA
    have h2 : η * (E + |Q|) ≤ 1 * (E + |Q|) := mul_le_mul_of_nonneg_right hη1 hQ
    generalize (2 : ℝ) ^ (120 : ℤ) = M at hfs h120
    nlinarith
  have hfin : Fin32 (ExecFloat.Binary.fma (r * r * r) q r) :=
    fma_fin hr3fin hq hr (by rw [hr3e, hx']; exact hzabs.trans hbig)
  refine ⟨hfin, ?_⟩
  have herr := fma_err hfin
  rw [hr3e, hx'] at herr
  calc |val (ExecFloat.Binary.fma (r * r * r) q r) - (x + S * x * Q)|
      ≤ |val (ExecFloat.Binary.fma (r * r * r) q r) - (r3 * val q + x)| +
          |r3 * val q + x - (x + S * x * Q)| := abs_sub_le _ _ _
    _ ≤ (u * |r3 * val q + x| + η) + (|x| * (S * E + γ * (E + |Q|)) + η * (E + |Q|)) :=
        add_le_add herr hD
    _ ≤ (u * (|x| * |1 + S * Q| + (|x| * (S * E + γ * (E + |Q|)) + η * (E + |Q|))) + η) +
          (|x| * (S * E + γ * (E + |Q|)) + η * (E + |Q|)) := by gcongr
    _ = _ := by ring

/-- The kernel's relative error against `sin`, from its approximation error `|r|·εa(r²)` and one
inequality in `S = r²` that an instance checks with `interval`. -/
theorem oddPoly_rel (c : Binary32) (cs : List Binary32) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    {B rlo εk : ℝ} {εa : ℝ → ℝ} (hB4 : B ≤ 4) (hrlo : 0 < rlo) (hεk : 0 ≤ εk)
    (happrox : ∀ x : ℝ, |x| ≤ B →
      |oddPolyR (val c) (cs.map val) x - Real.sin x| ≤ |x| * εa (x ^ 2))
    (hsafe : ∀ S ∈ Set.Icc 0 (B ^ 2), kSafe (val c) (cs.map val) S)
    (hnum : ∀ S ∈ Set.Icc 0 (B ^ 2),
      kA (val c) (cs.map val) S + kB (val c) (cs.map val) S / rlo + εa S ≤ εk * Real.sinL S)
    (r : Binary32) (hr : Fin32 r) (hlo : rlo ≤ |val r|) (hhi : |val r| ≤ B) :
    Fin32 (oddPolyF c cs r) ∧
      |val (oddPolyF c cs r) - Real.sin (val r)| ≤ εk * |Real.sin (val r)| := by
  have hS : val r ^ 2 ∈ Set.Icc 0 (B ^ 2) :=
    ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hhi 2⟩
  obtain ⟨hfin, herr⟩ := oddPoly_spec c cs hc hcs r hr (hhi.trans hB4) (hsafe _ hS)
  refine ⟨hfin, ?_⟩
  have ha := happrox (val r) hhi
  have hn := hnum _ hS
  have hL := Real.abs_sin_ge' (val r)
  have hB0 : 0 ≤ kB (val c) (cs.map val) (val r ^ 2) := by
    unfold kB
    have := hornerE_nonneg (val r ^ 2) (kEs (val r ^ 2)) (by unfold kEs; positivity) (val c)
      (cs.map val)
    have : (0 : ℝ) ≤ η := by positivity
    have : (0 : ℝ) ≤ u := by positivity
    positivity
  generalize kA (val c) (cs.map val) (val r ^ 2) = A at herr hn
  generalize kB (val c) (cs.map val) (val r ^ 2) = Bk at herr hn hB0
  have hx0 : 0 < |val r| := lt_of_lt_of_le hrlo hlo
  have hkb : Bk ≤ |val r| * (Bk / rlo) := by
    rw [mul_div_assoc', le_div_iff₀ hrlo]; nlinarith [mul_le_mul_of_nonneg_left hlo hB0]
  calc |val (oddPolyF c cs r) - Real.sin (val r)|
      ≤ |val (oddPolyF c cs r) - oddPolyR (val c) (cs.map val) (val r)| +
          |oddPolyR (val c) (cs.map val) (val r) - Real.sin (val r)| := abs_sub_le _ _ _
    _ ≤ (|val r| * A + |val r| * (Bk / rlo)) + |val r| * εa (val r ^ 2) :=
        add_le_add (herr.trans (add_le_add (le_refl _) hkb)) ha
    _ = |val r| * (A + Bk / rlo + εa (val r ^ 2)) := by ring
    _ ≤ |val r| * (εk * Real.sinL (val r ^ 2)) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ = εk * (|val r| * Real.sinL (val r ^ 2)) := by ring
    _ ≤ εk * |Real.sin (val r)| := mul_le_mul_of_nonneg_left hL hεk

end Mathri.Kernel
