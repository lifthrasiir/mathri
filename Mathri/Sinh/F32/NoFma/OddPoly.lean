/-
The odd polynomial kernel `y = r + (r²·r)·Q(r²)` in binary32 without FMA (`Q` by `hornerM`, then a
product and a sum), its rounding error `|r|·mkA(r²) + mkB(r²)` for every coefficient list, as
`Mathri.Kernel.oddPoly_spec` for the FMA kernel, and the kernel against its model for
`Mathri.Sinh.kerTanh` (`polyKerM`).
-/
module

public import Mathri.Sinh.F32.NoFma.Horner

@[expose] public section

namespace Mathri.Sinh.NoFma

open Mathri.F32 Mathri.Kernel Mathri.IR FloatLib.Floats

/-- `r + (r·r·r)·Q(r·r)`. -/
def oddPolyM (c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  r + r * r * r * hornerM (r * r) c cs

section
variable (c : ℝ) (cs : List ℝ) (S : ℝ)

/-- `Q(S)` and its error bound. -/
noncomputable def mQ : ℝ := hornerR S c cs
noncomputable def mE : ℝ := hornerME S (kEs S) c cs
/-- The error of `s·r` per unit of `|r|`. -/
noncomputable def mγ : ℝ := u * (S + kEs S) + kEs S
/-- The error of the exact `r3·q`: `|r|·mα + mβ`. -/
noncomputable def mα : ℝ := S * mE c cs S + mγ S * (mE c cs S + |mQ c cs S|)
noncomputable def mβ : ℝ := η * (mE c cs S + |mQ c cs S|)

/-- The part of the kernel's rounding error proportional to `|r|`. -/
noncomputable def mkA : ℝ :=
  (1 + u) * ((1 + u) * mα c cs S + u * (S * |mQ c cs S|)) + u * |1 + S * mQ c cs S|

/-- The absolute part of the kernel's rounding error. -/
noncomputable def mkB : ℝ := (1 + u) * ((1 + u) * mβ c cs S + η) + η

/-- No operation overflows, for `|r| ≤ 4`. -/
def mkSafe : Prop :=
  hornerMSafe S (kEs S) c cs ∧
    |1 + S * mQ c cs S| + S * |mQ c cs S| + mα c cs S + mE c cs S + |mQ c cs S| ≤ 2 ^ (120 : ℤ)

end

set_option maxHeartbeats 1000000 in
theorem oddPolyM_spec (c : Binary32) (cs : List Binary32) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 4)
    (hsafe : mkSafe (val c) (cs.map val) (val r ^ 2)) :
    Fin32 (oddPolyM c cs r) ∧
      |val (oddPolyM c cs r) - oddPolyR (val c) (cs.map val) (val r)| ≤
        |val r| * mkA (val c) (cs.map val) (val r ^ 2) + mkB (val c) (cs.map val) (val r ^ 2) := by
  obtain ⟨hhs, hfs⟩ := hsafe
  unfold oddPolyM oddPolyR mkA mkB mα mβ mγ at *
  unfold mQ mE at *
  generalize hx' : val r = x at hx hhs hfs ⊢
  generalize hS : x ^ 2 = S at hhs hfs ⊢
  have hS0 : 0 ≤ S := by rw [← hS]; positivity
  have hxx : val r * val r = S := by rw [hx', ← hS]; ring
  have hu : (0 : ℝ) ≤ u := by positivity
  have hη : (0 : ℝ) ≤ η := by positivity
  have hes0 : 0 ≤ kEs S := by unfold kEs; positivity
  have hS16 : S ≤ 16 := by
    rw [← hS]
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ 4 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
      _ = 16 := by norm_num
  -- s = fl(r·r)
  have hsfin : Fin32 (r * r) := mul_fin hr hr (by
    rw [hxx, abs_of_nonneg hS0]; linarith only [hS16, show (16 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num])
  have hs := mul_err hsfin
  rw [hxx, abs_of_nonneg hS0] at hs
  have hsabs : |val (r * r)| ≤ S + kEs S := by
    have := abs_sub_abs_le_abs_sub (val (r * r)) S
    rw [abs_of_nonneg hS0] at this; unfold kEs; linarith only [this, hs]
  -- the Horner part
  obtain ⟨hq, hqe⟩ := hornerM_spec (r * r) S (kEs S) hsfin (by unfold kEs; linarith only [hs])
    c cs hc hcs hhs
  generalize hornerM (r * r) c cs = q at hq hqe
  generalize hornerR S (val c) (cs.map val) = Q at hqe hfs ⊢
  generalize hornerME S (kEs S) (val c) (cs.map val) = E at hqe hfs ⊢
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hqe
  have hu1 : u ≤ 1 / 16 := by rw [u_eq]; norm_num
  have hη1 : η ≤ 1 := by rw [η_eq]; norm_num
  have hes : |val (r * r) - S| ≤ kEs S := hs
  have hes1 : kEs S ≤ 2 := by
    unfold kEs
    have := mul_le_mul hu1 hS16 hS0 (by norm_num)
    generalize u = U at *; generalize η = H at *; linarith only [this, hη1]
  generalize kEs S = es at hes hes0 hes1 hsabs hfs ⊢
  -- r3 = fl(s·r)
  have hr3fin : Fin32 (r * r * r) := mul_fin hsfin hr (by
    rw [abs_mul, hx']
    calc |val (r * r)| * |x| ≤ (S + es) * 4 :=
          mul_le_mul hsabs hx (abs_nonneg _) (by linarith only [hS0, hes0])
      _ ≤ 18 * 4 := by nlinarith only [hS16, hes1]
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
    rw [abs_mul, abs_of_nonneg hS0] at this; linarith only [this, he3]
  generalize hγ : u * (S + es) + es = γ at he3 hr3abs hfs ⊢
  have hγ0 : 0 ≤ γ := by rw [← hγ]; positivity
  generalize hα : S * E + γ * (E + |Q|) = α at hfs ⊢
  have hα0 : 0 ≤ α := by rw [← hα]; positivity
  have hQE : 0 ≤ E + |Q| := by positivity
  -- the exact product r3·q
  have hD : |r3 * val q - S * x * Q| ≤ |x| * α + η * (E + |Q|) := by
    have e : r3 * val q - S * x * Q = r3 * (val q - Q) + (r3 - S * x) * Q := by ring
    rw [e, ← hα]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul hr3abs hqe (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right he3 (abs_nonneg Q)
    nlinarith only [this, ‹|r3| * |val q - Q| ≤ _›, abs_nonneg x, abs_nonneg Q, hE0, hγ0, hη]
  have hSQx : |S * x * Q| = |x| * (S * |Q|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]; ring
  have hpz : |r3 * val q| ≤ |x| * (S * |Q|) + (|x| * α + η * (E + |Q|)) := by
    have := abs_sub_abs_le_abs_sub (r3 * val q) (S * x * Q); rw [hSQx] at this
    linarith only [this, hD]
  have hx4 : |x| ≤ 4 := hx
  have h120 : (2 : ℝ) ^ (120 : ℤ) * 64 ≤ 2 ^ (127 : ℤ) := by norm_num
  have hW : 0 ≤ (2 : ℝ) ^ (120 : ℤ) := by positivity
  have hSQ0 : 0 ≤ S * |Q| := by positivity
  have hb1 : |x| * (S * |Q| + α) ≤ 4 * 2 ^ (120 : ℤ) := by
    have : S * |Q| + α ≤ 2 ^ (120 : ℤ) := by
      linarith only [hfs, abs_nonneg (1 + S * Q), hE0, abs_nonneg Q]
    exact mul_le_mul hx4 this (by positivity) (by norm_num)
  have hb2 : η * (E + |Q|) ≤ 2 ^ (120 : ℤ) := by
    have : E + |Q| ≤ 2 ^ (120 : ℤ) := by
      linarith only [hfs, abs_nonneg (1 + S * Q), hSQ0, hα0]
    nlinarith only [this, hη1, hQE, hη]
  have htf : Fin32 (r * r * r * q) := mul_fin hr3fin hq (by
    rw [hr3e]; nlinarith only [hpz, hb1, hb2, h120, hW])
  have ht := mul_err htf
  rw [hr3e] at ht
  generalize htd : val (r * r * r * q) = t at ht
  -- t against S·x·Q
  generalize hβ : η * (E + |Q|) = β at hD hpz hb2
  have hβ0 : 0 ≤ β := by rw [← hβ]; positivity
  have hDt : |t - S * x * Q| ≤ |x| * ((1 + u) * α + u * (S * |Q|)) + ((1 + u) * β + η) := by
    have k := abs_sub_le t (r3 * val q) (S * x * Q)
    have k2 := mul_le_mul_of_nonneg_left hpz hu
    nlinarith only [k, ht, hD, k2]
  -- the sum x + t
  have hP : |x + S * x * Q| = |x| * |1 + S * Q| := by rw [← abs_mul]; congr 1; ring
  generalize hα' : (1 + u) * α + u * (S * |Q|) = α' at hDt
  generalize hβ' : (1 + u) * β + η = β' at hDt
  have hα'0 : 0 ≤ α' := by rw [← hα']; positivity
  have hzs : |x + t| ≤ |x| * |1 + S * Q| + (|x| * α' + β') := by
    have := abs_sub_abs_le_abs_sub (x + t) (x + S * x * Q)
    have e : x + t - (x + S * x * Q) = t - S * x * Q := by ring
    rw [e, hP] at this; linarith only [this, hDt]
  have hyf : Fin32 (r + r * r * r * q) := add_fin hr (htf) (by
    rw [hx', htd]
    refine hzs.trans ?_
    have k1 : |1 + S * Q| + α' ≤ 2 * 2 ^ (120 : ℤ) := by
      rw [← hα']
      have : u * α ≤ α := by generalize u = U at *; nlinarith only [hu1, hα0, hu]
      have : u * (S * |Q|) ≤ S * |Q| := by
        generalize u = U at *; nlinarith only [hu1, hSQ0, hu]
      generalize u = U at *
      linarith only [hfs, ‹U * α ≤ α›, this, hE0, abs_nonneg Q, abs_nonneg (1 + S * Q), hSQ0]
    have k2 := mul_le_mul hx4 k1 (by positivity) (by norm_num)
    have k3 : β' ≤ 2 * 2 ^ (120 : ℤ) + 1 := by
      rw [← hβ']
      have : u * β ≤ β := by generalize u = U at *; nlinarith only [hu1, hβ0, hu]
      linarith only [hb2, this, hη1]
    have k4 : (1 : ℝ) ≤ 2 ^ (120 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    nlinarith only [k2, k3, h120, k4])
  refine ⟨hyf, ?_⟩
  have hy := add_err32 hyf
  rw [hx', htd] at hy
  have k := abs_sub_le (val (r + r * r * r * q)) (x + t) (x + S * x * Q)
  have e : x + t - (x + S * x * Q) = t - S * x * Q := by ring
  rw [e] at k
  have k2 := mul_le_mul_of_nonneg_left hzs hu
  have goal_eq : |x| * ((1 + u) * α' + u * |1 + S * Q|) + ((1 + u) * β' + η) =
      |x| * α' + β' + u * (|x| * |1 + S * Q| + (|x| * α' + β')) + η := by ring
  rw [goal_eq]
  linarith only [k, hy, hDt, k2]

/-- The kernel on `r` (variable 0): `s = r·r`, then `r + (s·r)·Q(s)`. -/
def oddPolyMIR {Γ : List Ty} (c : Nat) (cs : List Nat) : Exp (.f32 :: Γ) .f32 :=
  .let_ (.mul (v# 0) (v# 0))
    (.add (v# 1) (.mul (.mul (v# 0) (v# 1)) (hornerMIR c cs)))

theorem oddPolyMIR_eval {Γ : List Ty} (pool : Nat → Binary32) (r : Binary32) (ρ : Env Γ)
    (c : Nat) (cs : List Nat) :
    (oddPolyMIR c cs).evalP pool (.cons r ρ) = oddPolyM (pool c) (cs.map pool) r := by
  simp only [oddPolyMIR, Exp.evalP, Env.get, oddPolyM]
  rw [hornerMIR_eval]

/-- **The odd polynomial kernel against its model**, for `Mathri.Sinh.kerTanh`. -/
theorem polyKerM {c : Binary32} {cs : List Binary32} (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    {Xc Kr : ℝ} (hXc : Xc ≤ 4)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2), mkSafe (val c) (cs.map val) S)
    (hround : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2),
      mkA (val c) (cs.map val) S ≤ Kr * (1 + S * hornerR S (val c) (cs.map val)) ∧
        mkB (val c) (cs.map val) S ≤ 1 / 2 ^ 148)
    (a : Binary32) (ha : Fin32 a) (h0 : 0 ≤ val a) (hle : val a ≤ Xc) :
    Fin32 (oddPolyM c cs a) ∧
      |val (oddPolyM c cs a) - oddPolyR (val c) (cs.map val) (val a)| ≤
        Kr * oddPolyR (val c) (cs.map val) (val a) + 1 / 2 ^ 148 := by
  set A := val a with hAd
  have hS : A ^ 2 ∈ Set.Icc (0 : ℝ) (Xc ^ 2) := ⟨sq_nonneg _, pow_le_pow_left₀ h0 hle 2⟩
  obtain ⟨hfin, herr⟩ := oddPolyM_spec c cs hc hcs a ha
    (by rw [abs_of_nonneg h0]; exact hle.trans hXc) (hsafe _ hS)
  rw [abs_of_nonneg h0] at herr
  refine ⟨hfin, herr.trans ?_⟩
  obtain ⟨hA, hB⟩ := hround _ hS
  have e : oddPolyR (val c) (cs.map val) A =
      A * (1 + A ^ 2 * hornerR (A ^ 2) (val c) (cs.map val)) := by
    unfold oddPolyR; ring
  rw [e]
  have k := mul_le_mul_of_nonneg_left hA h0
  linarith only [k, hB]

end Mathri.Sinh.NoFma
