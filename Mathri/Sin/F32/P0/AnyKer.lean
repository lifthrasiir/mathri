/-
The binary64 kernel of the any-mode binary32 `sinf`, `cosf`, `tanf`, `sinpif`, `cospif` and
`tanpif` (the kernel of `mathri_sinf_cr`, `Mathri.Sin.crKR`), abstracted over its program
(`KerImpl`): a model in each rounding mode, its MathriIR, and the rounding error of
`Mathri.Sin.crK_roundM` (`KRoundOK`). `KerImpl.plain` is the FMA-free kernel (`Mathri.Sin.crKFM`);
the kernel with FMA is `Mathri.Sin.KerImpl.fma` (`Mathri.Sin.F32.P0.AnyKerFma`).

From the rounding error alone, at a reduced argument within `4u·|T| + δ` of `T`, the kernel at
the index of a reduction is within `200·2^-54·|sin x| + 3·(π/128)·δ + 2^-189` of `sin x`
(`anyKerM_spec`): the kernel's coefficients in a mode are at most twice those of
round-to-nearest, the coefficient of the reduction's relative error at most eight times, so the
table's budget (`Mathri.Sin.crTab_spec`) gives `8G`, and `u + G ≤ 25·2^-54`.
-/
module

public import Mathri.Sin.F32.AnyMode.Kernel
public import Mathri.Sin.F32.CR.Fn
import Mathri.Sin.F32.CR.Spec
import Mathri.Sin.F32.CR.Poly

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A binary64 kernel `K D0 D1 S0 S1 sn cs t`, approximating `crKR` of the values. -/
abbrev Ker7 : Type :=
  Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64

/-- The rounding error of `crK_roundM`, with the absolute part `E`. -/
def KRoundOK (K : Ker7) (E : ℝ) : Prop :=
  ∀ ⦃D0 D1 S0 S1 sn cs t : Binary64⦄, Fin64 D0 → Fin64 D1 → Fin64 S0 → Fin64 S1 → Fin64 sn →
    Fin64 cs → Fin64 t → |val t| ≤ 51 / 100 → |val sn| ≤ 1 → |val cs| ≤ 1 / 32 →
    |val D0| ≤ 1 / 2048 → |val D1| ≤ 1 / 2 ^ 25 → |val S0| ≤ 1 / 8192 → |val S1| ≤ 1 / 2 ^ 28 →
    Fin64 (K D0 D1 S0 S1 sn cs t) ∧
      |val (K D0 D1 S0 S1 sn cs t) -
          crKR (val D0) (val D1) (val S0) (val S1) (val sn) (val cs) (val t)| ≤
        2 * u * (1 + 1 / 64) * |val sn| + 2 * u * (2 + 1 / 64) * |val cs * val t| +
          2 * u * |crKR (val D0) (val D1) (val S0) (val S1) (val sn) (val cs) (val t)| + E

theorem KRoundOK.mono {K : Ker7} {E E' : ℝ} (h : KRoundOK K E) (hE : E ≤ E') : KRoundOK K E' :=
  fun _ _ _ _ _ _ _ hD0 hD1 hS0 hS1 hsn hcs ht hT hSN hCS hd0 hd1 hs0 hs1 => by
    obtain ⟨h1, h2⟩ := h hD0 hD1 hS0 hS1 hsn hcs ht hT hSN hCS hd0 hd1 hs0 hs1
    exact ⟨h1, by linarith only [h2, hE]⟩

/-- A kernel at the table entry `i` (as `crKerFM`). -/
def kerAt (K : Ker7) (W : CRWords) (t : Binary64) (i : BitVec 32) : Binary64 :=
  K (ExecFloat.Binary.ofNatBits W.wD0) (ExecFloat.Binary.ofNatBits W.wD1)
    (ExecFloat.Binary.ofNatBits W.wS0) (ExecFloat.Binary.ofNatBits W.wS1)
    (ExecFloat.Binary.ofNatBits (W.SN.getD (i.toNat % W.SN.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (W.CS.getD (i.toNat % W.CS.length) 0).toNat) t

/-- A kernel program: its model in each mode, its MathriIR with the index at variable 0 and `t`
at variable 1, and its rounding error. -/
structure KerImpl where
  F : Mode → Ker7
  IR : CRWords → (Γ : List Ty) → Exp (.u32 :: .f64 :: Γ) .f64
  evalM : ∀ (m : Mode) (W : CRWords) (Γ : List Ty) (pool : Nat → Binary32) (i : BitVec 32)
    (t : Binary64) (ρ : Env Γ), (IR W Γ).evalM m pool (.cons i (.cons t ρ)) = kerAt (F m) W t i
  round : ∀ m, KRoundOK (F m) (1 / 2 ^ 189)

/-- The FMA-free kernel of `mathri_sinf_cr` (`crKerIR`). -/
def KerImpl.plain : KerImpl where
  F := crKFM
  IR W _ := crKerIR W
  evalM m W Γ pool i t ρ := by simp only [crKerIR, Exp.evalM, Env.get, kerAt, crKFM]
  round m := fun _ _ _ _ _ _ _ => crK_roundM m

/-- The table's `Kb` is at most `G`. -/
private theorem tab_Kb_le {P : CRTab} (hok : P.ok = true) : ((P.Kb : ℚ) : ℝ) ≤ P.G := by
  have h := hok
  simp only [CRTab.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc] at h
  obtain ⟨-, -, -, -, -, hs0, hεt, -, hεs, hG, -, -, -, -, -, -, hKK, -, -, -, -, -, -⟩ := h
  have hsm : smQ ≤ 1 := by unfold smQ; nlinarith [sq_nonneg θmQ]
  have hKb0 : 0 ≤ P.Kb := by unfold CRTab.Kb crUQ; positivity
  have hKc0 : 0 ≤ P.Kc := by unfold CRTab.Kc crUQ; positivity
  have : P.Kb ≤ P.G := by nlinarith
  exact_mod_cast this

private theorem kaV_le {c0 εt εc : ℝ} (hεt : 0 ≤ εt) (hεc : 0 ≤ εc) :
    crKaV (2 * u) c0 εt εc ≤ 2 * crKa c0 εt εc := by
  have hE : 0 ≤ εt * (1 + εc) + εc := by positivity
  unfold crKaV crKa
  generalize εt * (1 + εc) + εc = E at *
  have : (0 : ℝ) ≤ u := by positivity
  nlinarith

private theorem kbV_le {s0 εt εs : ℝ} (hεt : 0 ≤ εt) (hεs : 0 ≤ εs) :
    crKbV (2 * u) s0 εt εs ≤ 2 * crKb s0 εt εs := by
  have hE : 0 ≤ εt * (1 + εs) + εs := by positivity
  unfold crKbV crKb
  generalize εt * (1 + εs) + εs = E at *
  have : (0 : ℝ) ≤ u := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The core in the mode `m`.** -/
private theorem crCoreGM {K7 : Ker7} (hKR : KRoundOK K7 (1 / 2 ^ 189)) {P : CRTab} (hok : P.ok = true) (hGu : u + (P.G : ℝ) ≤ 25 / 2 ^ 54)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    {D0 D1 S0 S1 : Binary64} (hD0 : Fin64 D0) (hD1 : Fin64 D1) (hS0 : Fin64 S0) (hS1 : Fin64 S1)
    (hd0 : |val D0| ≤ 1 / 2048) (hd1 : |val D1| ≤ 1 / 2 ^ 25) (hs0 : |val S0| ≤ 1 / 8192)
    (hs1 : |val S1| ≤ 1 / 2 ^ 28)
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * val D0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * val D1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * val S0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * val S1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    {x : ℝ} {K : ℤ} {sn cs t : Binary64}
    (hsn : Fin64 sn ∧ val sn = ((P.snQ.getD (K % 256).toNat 0 : ℚ) : ℝ))
    (hcs : Fin64 cs ∧ val cs = ((P.csQ.getD (K % 256).toNat 0 : ℚ) : ℝ))
    (ht : Fin64 t) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40)
    (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ 4 * u * |x * (128 / Real.pi) - K| + δ) :
    Fin64 (K7 D0 D1 S0 S1 sn cs t) ∧
      |val (K7 D0 D1 S0 S1 sn cs t) - Real.sin x| ≤
        (2 * u + 8 * P.G) * |Real.sin x| + 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 := by
  obtain ⟨hc0, hs0', hεt, hεc, hεs, hG, hKb1, hsn1, hcs1⟩ := crTab_scalars hok
  set i := (K % 256).toNat with hi
  have hi256 : i < 256 := by
    have := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    omega
  obtain ⟨hS, hC, hrel⟩ := crTab_spec hok hencl hi256
  set T := x * (128 / Real.pi) - K with hTdef
  set k := Real.pi / 128 with hk
  set a := (i : ℝ) * Real.pi / 128 with ha
  have hk0 : 0 < k := by positivity
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hu : u = 1 / 9007199254740992 := u_eq
  -- casts of the table scalars
  have hc0R : (0 : ℝ) < P.c0 := by exact_mod_cast hc0
  have hs0R : (0 : ℝ) < P.s0 := by exact_mod_cast hs0'
  have hεtR : (0 : ℝ) ≤ P.εt := by exact_mod_cast hεt
  have hεcR : (0 : ℝ) ≤ P.εc := by exact_mod_cast hεc
  have hεsR : (0 : ℝ) ≤ P.εs := by exact_mod_cast hεs
  have hKa : ((P.Ka : ℚ) : ℝ) = crKa P.c0 P.εt P.εc := by
    unfold CRTab.Ka crKa; push_cast; rw [crUQ_eq]
  have hKb : ((P.Kb : ℚ) : ℝ) = crKb P.s0 P.εt P.εs := by
    unfold CRTab.Kb crKb; push_cast; rw [crUQ_eq]
  have hKc : ((P.Kc : ℚ) : ℝ) = u * (crKb P.s0 P.εt P.εs + 2) := by
    unfold CRTab.Kc; push_cast; rw [crUQ_eq, ← hKb]
  have hKb1R : crKb P.s0 P.εt P.εs ≤ 1 := by rw [← hKb]; exact_mod_cast hKb1
  have hKb0 : 0 ≤ crKb P.s0 P.εt P.εs := by unfold crKb; positivity
  have hKa0 : 0 ≤ crKa P.c0 P.εt P.εc := by unfold crKa; positivity
  -- the reduced argument
  have htb : |val t| ≤ 1 / 2 + 1 / 2 ^ 19 := by
    have := abs_le_of_sub htT
    have : 4 * u * |T| ≤ 4 * u * (1 / 2 + 1 / 2 ^ 20) := mul_le_mul_of_nonneg_left hT (by positivity)
    have hu' : 4 * u * (1 / 2 + 1 / 2 ^ 20) ≤ 1 / 2 ^ 40 := by rw [hu]; norm_num
    calc |val t| ≤ |T| + (4 * u * |T| + δ) := ‹_›
      _ ≤ (1 / 2 + 1 / 2 ^ 20) + (1 / 2 ^ 40 + 1 / 2 ^ 40) :=
          add_le_add hT (add_le_add (this.trans hu') hδ)
      _ ≤ 1 / 2 + 1 / 2 ^ 19 := by norm_num
  have ht51 : |val t| ≤ 51 / 100 := htb.trans (by norm_num)
  -- the entries
  have hkhi := le_kHi
  have hSN : |val sn| ≤ 1 := by
    rw [hsn.2]
    have := abs_le_of_sub hS
    have h1 : |(P.c0 : ℝ) * Real.sin (i * Real.pi / 128)| ≤ P.c0 := by
      rw [abs_mul, abs_of_pos hc0R]
      exact mul_le_of_le_one_right hc0R.le (Real.abs_sin_le_one _)
    have h2 : (P.εt : ℝ) * P.c0 * |Real.sin (i * Real.pi / 128)| ≤ P.εt * P.c0 :=
      mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have h3 : ((P.c0 * (1 + P.εt) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hsn1
    push_cast at h3
    linarith
  have hCS : |val cs| ≤ 1 / 32 := by
    rw [hcs.2]
    have := abs_le_of_sub hC
    have hc1 := Real.abs_cos_le_one (i * Real.pi / 128)
    have h1 : |(P.s0 : ℝ) * k * Real.cos (i * Real.pi / 128)| ≤ P.s0 * kHi := by
      rw [abs_mul, abs_mul, abs_of_pos hs0R, abs_of_pos hk0]
      calc (P.s0 : ℝ) * k * |Real.cos (i * Real.pi / 128)| ≤ P.s0 * k * 1 :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ ≤ P.s0 * kHi := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hkhi hs0R.le
    have h2 : (P.εt : ℝ) * P.s0 * k * |Real.cos (i * Real.pi / 128)| ≤ P.εt * P.s0 * kHi := by
      calc (P.εt : ℝ) * P.s0 * k * |Real.cos (i * Real.pi / 128)| ≤ P.εt * P.s0 * k * 1 :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ ≤ P.εt * P.s0 * kHi := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hkhi (by positivity)
    have h3 : ((P.s0 * kHi * (1 + P.εt) : ℚ) : ℝ) ≤ ((1 / 32 : ℚ) : ℝ) := Rat.cast_le.2 hcs1
    push_cast at h3
    linarith
  -- the kernel's rounding, then its error at `t`, then at `T`
  obtain ⟨hfin, hr⟩ := hKR hD0 hD1 hS0 hS1 hsn.1 hcs.1 ht ht51 hSN hCS hd0 hd1 hs0 hs1
  have hkt : |k * val t| ≤ 1 / 81 := kτ_le htb
  have hcθ : 0 ≤ Real.cos (k * val t) := by
    apply Real.cos_nonneg_of_mem_Icc
    have := abs_le.1 hkt
    have := Real.pi_gt_three
    constructor <;> linarith
  have hpc := crPoly_cos (c0 := P.c0) (d0 := val D0) (d1 := val D1) hoc hεcR htb
  have hps := crPoly_sin (s0 := P.s0) (e0 := val S0) (e1 := val S1) hos hεsR htb
  rw [hsn.2, hcs.2] at hr
  rw [← hsn.2] at hS
  rw [← hcs.2] at hC
  have hu2 : (0 : ℝ) ≤ 2 * u := by positivity
  have h1 := crK_sinV (a := a) (k := k) hu2 hc0R hs0R hk0 hεtR hεcR hεsR hcθ hS hC hpc hps
    (by rw [hsn.2, hcs.2]; exact hr)
  -- the coefficients in the mode against those of round-to-nearest
  have hEc : 0 ≤ (P.εt : ℝ) * (1 + P.εc) + P.εc := by positivity
  have hEs : 0 ≤ (P.εt : ℝ) * (1 + P.εs) + P.εs := by positivity
  have kA := kaV_le (c0 := P.c0) hεtR hεcR
  have kB := kbV_le (s0 := P.s0) hεtR hεsR
  have kB0 : 0 ≤ crKbV (2 * u) P.s0 P.εt P.εs := by unfold crKbV; positivity
  have hKbG := tab_Kb_le hok
  rw [hKb] at hKbG
  have kB1 : crKbV (2 * u) P.s0 P.εt P.εs ≤ 1 := by
    have : (P.G : ℝ) ≤ 25 / 2 ^ 54 := by linarith
    linarith
  have h2 := crK_shiftV (T := T) (ρ := 4 * u) (δ := δ) hu2 (by rw [hu]; norm_num) hk0 kB0 kB1
    (by positivity) hδ0 (Real.abs_cos_le_one a) h1 htT
  -- the table's budget
  have hθ : |k * T| ≤ θmQ := by
    rw [abs_mul, abs_of_pos hk0]
    unfold θmQ; push_cast
    exact mul_le_mul hkhi hT (abs_nonneg _) (le_trans hk0.le hkhi)
  have h3 := hrel (k * T) hθ
  rw [hKa, hKb, hKc] at h3
  refine ⟨hfin, ?_⟩
  have hx : Real.sin x = Real.sin (a + k * T) := sin_split x K
  rw [hx]
  have hsa := abs_nonneg (Real.sin a)
  have hca : 0 ≤ |Real.cos a| * |k * T| := by positivity
  have hkT := abs_nonneg (k * T)
  have m1 : crKaV (2 * u) P.c0 P.εt P.εc * |Real.sin a| ≤ 8 * (crKa P.c0 P.εt P.εc * |Real.sin a|) := by
    have := mul_le_mul_of_nonneg_right (show crKaV (2 * u) P.c0 P.εt P.εc ≤
      8 * crKa P.c0 P.εt P.εc by linarith only [kA, hKa0]) hsa
    linarith only [this]
  have m2 : crKbV (2 * u) P.s0 P.εt P.εs * (|Real.cos a| * |k * T|) ≤
      8 * (crKb P.s0 P.εt P.εs * (|Real.cos a| * |k * T|)) := by
    have := mul_le_mul_of_nonneg_right (show crKbV (2 * u) P.s0 P.εt P.εs ≤
      8 * crKb P.s0 P.εt P.εs by linarith only [kB, hKb0]) hca
    linarith only [this]
  have m3 : 4 * u * (crKbV (2 * u) P.s0 P.εt P.εs + 2) * |k * T| ≤
      8 * (u * (crKb P.s0 P.εt P.εs + 2) * |k * T|) := by
    have h4 : 4 * u * (crKbV (2 * u) P.s0 P.εt P.εs + 2) ≤ 8 * (u * (crKb P.s0 P.εt P.εs + 2)) := by
      have := mul_le_mul_of_nonneg_left (show crKbV (2 * u) P.s0 P.εt P.εs + 2 ≤
        2 * (crKb P.s0 P.εt P.εs + 2) by linarith only [kB, hKb0]) (by positivity : (0 : ℝ) ≤ 4 * u)
      linarith only [this]
    have := mul_le_mul_of_nonneg_right h4 hkT
    linarith only [this]
  have e : (2 * u + 8 * P.G) * |Real.sin (a + k * T)| =
      2 * u * |Real.sin (a + k * T)| + 8 * (P.G * |Real.sin (a + k * T)|) := by ring
  rw [e]
  have h8 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 8)
  refine h2.trans ?_
  generalize crKaV (2 * u) P.c0 P.εt P.εc * |Real.sin a| = A1 at *
  generalize crKbV (2 * u) P.s0 P.εt P.εs * (|Real.cos a| * |k * T|) = A2 at *
  generalize 4 * u * (crKbV (2 * u) P.s0 P.εt P.εs + 2) * |k * T| = A3 at *
  generalize crKa P.c0 P.εt P.εc * |Real.sin a| = B1 at *
  generalize crKb P.s0 P.εt P.εs * (|Real.cos a| * |k * T|) = B2 at *
  generalize u * (crKb P.s0 P.εt P.εs + 2) * |k * T| = B3 at *
  generalize (P.G : ℝ) * |Real.sin (a + k * T)| = GS at *
  linarith only [h8, m1, m2, m3]

/-- **A kernel with the rounding error of `crK_roundM` at the index of a reduction.** -/
theorem anyKerM_spec {K7 : Ker7} (hKR : KRoundOK K7 (1 / 2 ^ 189)) {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
    (hW : W.ok P hard = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    {x : ℝ} {K : ℤ} {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64}
    (ht : Fin64 t) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40)
    (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ 4 * u * |x * (128 / Real.pi) - K| + δ) :
    Fin64 (kerAt K7 W t i) ∧
      |val (kerAt K7 W t i) - Real.sin x| ≤
        200 / 2 ^ 54 * |Real.sin x| + 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 := by
  obtain ⟨f0, v0, f1, v1, f2, v2, f3, v3, a0, a1, a2, a3, lSN, lCS, -, -, -, -, hsc, -, -, hG⟩ :=
    crWords_spec hW
  have hK : (K % 256).toNat < 256 := by
    have := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    omega
  obtain ⟨fs, vs, fc, vc⟩ := hsc _ hK
  unfold kerAt
  rw [lSN, lCS, hi]
  rw [← v0, ← v1] at hoc
  rw [← v2, ← v3] at hos
  obtain ⟨hfin, hb⟩ := crCoreGM hKR hP hG hencl f0 f1 f2 f3 (by rw [v0]; exact a0)
    (by rw [v1]; exact a1) (by rw [v2]; exact a2) (by rw [v3]; exact a3) hoc hos (x := x) (K := K)
    ⟨fs, vs⟩ ⟨fc, vc⟩ ht hδ0 hδ hT htT
  refine ⟨hfin, hb.trans ?_⟩
  have hG0 : 0 ≤ (P.G : ℝ) := by exact_mod_cast (crTab_scalars hP).2.2.2.2.2.1
  have : (2 * u + 8 * P.G) * |Real.sin x| ≤ 200 / 2 ^ 54 * |Real.sin x| :=
    mul_le_mul_of_nonneg_right (by have : (0:ℝ) ≤ u := by positivity
                                   linarith only [hG, this]) (abs_nonneg _)
  linarith only [this]

end Mathri.Sin
