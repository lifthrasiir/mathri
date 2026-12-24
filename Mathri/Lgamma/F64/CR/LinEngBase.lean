/-
The model, the data and the bounds of the accurate path of `log |Γ|` in MathriIR
(`Mathri.Lgamma.lgEngineIR`): `lgV`, the input words (`LgIn`), and the callees on signed values.
-/
module

public import Mathri.Lgamma.F64.CR.LinZero
public import Mathri.Lgamma.F64.CR.LinStirC
public import Mathri.Lgamma.F64.CR.LinLn
public import Mathri.Lgamma.F64.CR.AccData
public import Mathri.Lgamma.F64.CR.AccLn
public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The model on words -/

/-- `lnW` on the word of a positive binary64. -/
def lgLn (D : PAccData) (u : ℕ) : ℤ :=
  lnW D (Mathri.Log2.l64AccW (ExecFloat.Binary.ofNatBits u : Binary64))

/-- `(V, E)` with `log |Γ(x)| ≈ V·2^(E - 192)`, from the words `w` of `x`, `r` of `RN(1/|x|)` and
`wt` of `x - round(x)`. -/
def lgV (D : PAccData) (w r wt : ℕ) : ℤ × ℕ :=
  (lgL (lgLn D) w wt (w % 2 ^ 63) (lgRho (w % 2 ^ 63) r) (lgRho (w % 2 ^ 63) r)).2

/-- The data of the logarithm: the word program fits, and `lnW` is within `4` units. -/
structure LgData (D : PAccData) : Prop where
  lin : paLinOK D = true
  ln : ∀ u : ℕ, 0 < u → u < 0x7ff0000000000000 →
    LnPre D (Mathri.Log2.l64AccW (ExecFloat.Binary.ofNatBits u : Binary64)) ∧
      |(lgLn D u : ℝ) - 2 ^ 192 * Real.log (wval u)| ≤ 4

/-- The input words of the engine: the word `w` of `x` (not `±0`, finite), `r` of `RN(1/|x|)`,
`wt` of `t = x - round(x)`, `lx` and `lt`, `pow`'s words of `|x|` and `|t|`. `x` is not a pole
and not `1` or `2` (the model's business). -/
structure LgIn (w r wt lx lt : ℕ) : Prop where
  w64 : w < 2 ^ 64
  a0 : 0 < w % 2 ^ 63
  a1 : w % 2 ^ 63 < 0x7ff0000000000000
  lx : lx = Mathri.Log2.l64AccW (ExecFloat.Binary.ofNatBits (w % 2 ^ 63) : Binary64)
  /-- On the reflection paths: `0 < |t| ≤ 1/2`, and `|x| < 2^52`. -/
  refl : 2 ^ 63 ≤ w → 0x3fe0000000000000 ≤ w % 2 ^ 63 → ¬ zIdxM (w % 2 ^ 63) < 28 →
    wt < 2 ^ 64 ∧ 0 < wt % 2 ^ 63 ∧ wt % 2 ^ 63 ≤ 0x3fe0000000000000 ∧
      w % 2 ^ 63 < 0x4330000000000000 ∧
      lt = Mathri.Log2.l64AccW (ExecFloat.Binary.ofNatBits (wt % 2 ^ 63) : Binary64)
  /-- On the Stirling paths (`|x| ≥ 32`): the reciprocal. -/
  stir : 0x4040000000000000 ≤ w % 2 ^ 63 → r < 2 ^ 63 ∧
    |((wM (w % 2 ^ 63) : ℤ) * lgRho (w % 2 ^ 63) r) - 2 ^ 244| ≤ 2 ^ 194

/-! ## Bounds -/

theorem magW_half : magW 0x3fe0000000000000 = 2 ^ 191 := by decide +kernel
theorem magW_32 : magW 0x4040000000000000 = 32 * 2 ^ 192 := by decide +kernel
private theorem magW_half' : magW (0x3fe0000000000000 - 1) < 2 ^ 191 := by decide +kernel
private theorem magW_32' : magW (0x4040000000000000 - 1) < 32 * 2 ^ 192 := by decide +kernel

theorem magW_lt_half {a : ℕ} (h : a < 0x3fe0000000000000) : magW a < 2 ^ 191 :=
  lt_of_le_of_lt (magW_mono (Nat.le_sub_one_of_lt h)) magW_half'

theorem magW_ge_half {a : ℕ} (h : 0x3fe0000000000000 ≤ a) : 2 ^ 191 ≤ magW a :=
  magW_half ▸ magW_mono h

theorem magW_lt_32 {a : ℕ} (h : a < 0x4040000000000000) : magW a < 32 * 2 ^ 192 :=
  lt_of_le_of_lt (magW_mono (Nat.le_sub_one_of_lt h)) magW_32'

theorem magW_ge_32 {a : ℕ} (h : 0x4040000000000000 ≤ a) : 32 * 2 ^ 192 ≤ magW a :=
  magW_32 ▸ magW_mono h

theorem wE_small {a : ℕ} (h : a < 0x4040000000000000) : wE a ≤ 1085 := by
  unfold wE; omega

private theorem cells_bnd :
    (F64.CR.AccData.gcells.all fun g => decide (mbnd g.A < 2 ^ 224)) = true := by
  decide +kernel

private theorem idx_arith {a b p : ℕ} (hb : 0 < b) (hlo : 16 * b ≤ a) (hhi : a < 32 * b)
    (hp1 : 191 ≤ p) (hp : p ≤ 196 ∨ p = 197 ∧ a < 17 * b) :
    let v := a / b - 16
    let i := (v + 1) / 2
    let e : ℕ := if i = 8 then p + 1 - 191 else p - 191
    let i' := if i = 8 then 0 else i
    8 * e + i' < 49 ∧ (p ≤ 196 → ((a : ℤ) - ((16 + 2 * i) * b : ℕ)).natAbs ≤ b) ∧
      (p = 197 → i = 0) := by
  intro v i e i'
  have hq1 : 16 ≤ a / b := (Nat.le_div_iff_mul_le hb).2 hlo
  have hq2 : a / b < 32 := (Nat.div_lt_iff_lt_mul hb).2 hhi
  have h197 : p = 197 → a / b = 16 := fun h => by
    have : a / b < 17 := (Nat.div_lt_iff_lt_mul hb).2 (by omega)
    omega
  have hi0 : p = 197 → i = 0 := fun h => by
    have := h197 h; simp only [i, v, this]
  have hlo' : a / b * b ≤ a := Nat.div_mul_le_self _ _
  have hhi' : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) hb
    rw [add_mul, one_mul]; exact this
  have hi : 16 + 2 * i = a / b ∨ 16 + 2 * i = a / b + 1 := by
    simp only [i, v]; omega
  refine ⟨?_, fun _ => ?_, hi0⟩
  · simp only [e, i']
    have hi8 : i ≤ 8 := by simp only [i, v]; omega
    split_ifs with h
    · rcases hp with h' | ⟨h', -⟩
      · omega
      · have := hi0 h'; omega
    · rcases hp with h' | ⟨h', -⟩
      · omega
      · have := hi0 h'; omega
  · have near : ∀ y : ℕ, a ≤ y + b → y ≤ a + b → ((a : ℤ) - (y : ℤ)).natAbs ≤ b :=
      fun y h1 h2 => by clear * - h1 h2; omega
    have e1 := Nat.add_one_mul (a / b) b
    rcases hi with h | h <;> rw [h]
    · exact near _ (by omega) (by omega)
    · exact near _ (by omega) (by omega)

private theorem gIdx_bnd {A : ℕ} (hp1 : 191 ≤ Nat.log2 A) (hp2 : Nat.log2 A < 198)
    (hlo : 2 ^ Nat.log2 A ≤ A) (hhi : A < 2 ^ (Nat.log2 A + 1)) (h2 : A < 33 * 2 ^ 192) :
    (gIdx A).1 < 49 ∧ (gIdx A).2.natAbs ≤ 2 ^ 192 := by
  unfold gIdx
  dsimp only
  generalize Nat.log2 A = p at hp1 hp2 hlo hhi ⊢
  set b := 2 ^ (p - 4) with hb
  have hb0 : 0 < b := by positivity
  have h16 : 2 ^ p = 16 * b := by
    rw [hb, show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]; congr 1; omega
  have h32 : 2 ^ (p + 1) = 32 * b := by rw [pow_succ, h16]; ring
  rw [h16] at hlo
  rw [h32] at hhi
  have hcase : p ≤ 196 ∨ p = 197 ∧ A < 17 * b := by
    by_cases h : p ≤ 196
    · exact Or.inl h
    · have h' : p = 197 := by omega
      refine Or.inr ⟨h', ?_⟩
      have e : 17 * b = 34 * 2 ^ 192 := by
        rw [hb, h', show 197 - 4 = 192 + 1 by norm_num, pow_succ]; ring
      rw [e]; exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨k1, k2, k3⟩ := idx_arith hb0 hlo hhi hp1 hcase
  refine ⟨k1, ?_⟩
  set i := (A / b - 16 + 1) / 2 with hi
  have hcentre : (8 + if i = 8 then 0 else i) *
      2 ^ ((if i = 8 then p + 1 - 191 else p - 191) + 188) = (16 + 2 * i) * b := by
    split_ifs with h
    · rw [h, show p + 1 - 191 + 188 = (p - 4) + 2 by omega, pow_add, ← hb]; ring
    · rw [show p - 191 + 188 = (p - 4) + 1 by omega, pow_succ, ← hb]; ring
  rw [hcentre]
  rcases hcase with h | ⟨h, ha⟩
  · refine le_trans (k2 h) ?_
    rw [hb]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · have i0 : i = 0 := k3 h
    have e : b = 2 * 2 ^ 192 := by
      rw [hb, h, show 197 - 4 = 192 + 1 by norm_num, pow_succ]; ring
    have h16' : 16 * b = 32 * 2 ^ 192 := by rw [e]; ring
    rw [i0, Nat.mul_zero, Nat.add_zero, h16']
    rw [h16'] at hlo
    clear * - hlo h2
    omega

/-- The cell of an argument in `[1/2, 33)`: its index, its `z`, and the value. -/
theorem cell_ok {A : ℕ} (h1 : 2 ^ 191 ≤ A) (h2 : A < 33 * 2 ^ 192) :
    (gIdx A).1 < 49 ∧ (gIdx A).2.natAbs ≤ 2 ^ 192 ∧ |gEval A| < 2 ^ 224 := by
  have ha : A ≠ 0 := by omega
  have hp1 : 191 ≤ Nat.log2 A := (Nat.le_log2 ha).2 h1
  have hp2 : Nat.log2 A < 198 := (Nat.log2_lt ha).2 (lt_of_lt_of_le h2 (by norm_num))
  have hlo : 2 ^ Nat.log2 A ≤ A := Nat.log2_self_le ha
  have hhi : A < 2 ^ (Nat.log2 A + 1) := Nat.lt_log2_self
  have key : (gIdx A).1 < 49 ∧ (gIdx A).2.natAbs ≤ 2 ^ 192 :=
    gIdx_bnd hp1 hp2 hlo hhi h2
  refine ⟨key.1, key.2, ?_⟩
  have hb : ∀ g ∈ F64.CR.AccData.gcells, mbnd g.A < 2 ^ 224 := fun g hg =>
    of_decide_eq_true (List.all_eq_true.1 cells_bnd g hg)
  have hmb : mbnd (F64.CR.AccData.gcells.getD (gIdx A).1 ⟨0, 0, [], 0, 0, 0, 0, 0⟩).A < 2 ^ 224 :=
      by
    have hl : (gIdx A).1 < F64.CR.AccData.gcells.length := by
      have : F64.CR.AccData.gcells.length = 49 := rfl
      omega
    rw [List.getD_eq_getElem _ _ hl]
    exact hb _ (List.getElem_mem hl)
  have := lt_of_le_of_lt (fhor_abs_le key.2 _) hmb
  rw [Int.abs_eq_natAbs]
  unfold gEval
  exact_mod_cast this

private theorem wval_eq {u : ℕ} (h : u < 2 ^ 63) :
    wval u = (wM u : ℝ) * 2 ^ ((wE u : ℤ) - 1075) := by
  unfold wval
  rw [wME_eq, Nat.mod_eq_of_lt h]

private theorem log_wval {u : ℕ} (h0 : 0 < u) (hu : u < 0x7ff0000000000000) :
    |Real.log (wval u)| ≤ 800 := by
  have hu63 : u < 2 ^ 63 := by omega
  have hM0 : 0 < wM u := by unfold wM; split_ifs <;> omega
  have hM : wM u < 2 ^ 53 := wM_lt u
  have hE : 1 ≤ wE u ∧ wE u < 2047 := by unfold wE; omega
  have h2 := Real.log_two_lt_d9
  have h20 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hMR : (1 : ℝ) ≤ wM u := by exact_mod_cast hM0
  have hMR' : (wM u : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hM.le
  have l0 := Real.log_nonneg hMR
  have l1 : Real.log (wM u) ≤ 53 * Real.log 2 := by
    have := Real.log_le_log (by linarith only [hMR]) hMR'
    rwa [Real.log_pow] at this
  have z0 : (-1074 : ℝ) ≤ (((wE u : ℤ) - 1075 : ℤ) : ℝ) := by
    exact_mod_cast (show (-1074 : ℤ) ≤ (wE u : ℤ) - 1075 by omega)
  have z1 : (((wE u : ℤ) - 1075 : ℤ) : ℝ) ≤ 972 := by
    exact_mod_cast (show (wE u : ℤ) - 1075 ≤ 972 by omega)
  rw [wval_eq hu63, Real.log_mul (by positivity) (by positivity), Real.log_zpow, abs_le]
  have p0 := mul_le_mul_of_nonneg_right z0 h20.le
  have p1 := mul_le_mul_of_nonneg_right z1 h20.le
  constructor <;> linarith only [p0, p1, l0, l1, h2, h20]

theorem lgLn_bnd {D : PAccData} (hD : LgData D) {u : ℕ} (h0 : 0 < u)
    (hu : u < 0x7ff0000000000000) : |lgLn D u| ≤ 2 ^ 202 := by
  have h := (hD.ln u h0 hu).2
  have l := log_wval h0 hu
  have : |(lgLn D u : ℝ)| ≤ 2 ^ 202 := by
    have e := abs_sub_abs_le_abs_sub (lgLn D u : ℝ) (2 ^ 192 * Real.log (wval u))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 192)] at e
    have m := mul_le_mul_of_nonneg_left l (by positivity : (0 : ℝ) ≤ 2 ^ 192)
    have n : (2 : ℝ) ^ 192 * 800 + 4 ≤ 2 ^ 202 := by norm_num
    linarith only [e, h, m, n]
  exact_mod_cast this

/-- What Stirling's series needs, on `|x| ≥ 32`. -/
theorem stirPre {D : PAccData} (hD : LgData D) {a r : ℕ} (a0 : 0x4040000000000000 ≤ a)
    (a1 : a < 0x7ff0000000000000) (r1 : r < 2 ^ 63)
    (hρ : |((wM a : ℤ) * lgRho a r) - 2 ^ 244| ≤ 2 ^ 194) : StirPre a r (lgLn D a) := by
  have h := (abs_le.1 (hD.ln a (by omega) a1).2)
  have ha63 : a < 2 ^ 63 := by omega
  have hE : 1028 ≤ wE a ∧ wE a < 2047 := by unfold wE; omega
  have hM : wM a < 2 ^ 53 := wM_lt a
  have hM0 : 2 ^ 52 ≤ wM a := by
    unfold wM; rw [ite_eq_right (show a / 2 ^ 52 ≠ 0 by omega)]; omega
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have h20 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hMR : (2 : ℝ) ^ 52 ≤ wM a := by exact_mod_cast hM0
  have hMR' : (wM a : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hM.le
  have hM1 : (0 : ℝ) < wM a := lt_of_lt_of_le (by positivity) hMR
  have l0 : 52 * Real.log 2 ≤ Real.log (wM a) := by
    have := Real.log_le_log (by positivity) hMR
    rwa [Real.log_pow] at this
  have l1 : Real.log (wM a) ≤ 53 * Real.log 2 := by
    have := Real.log_le_log hM1 hMR'
    rwa [Real.log_pow] at this
  have z0 : (-47 : ℝ) ≤ (((wE a : ℤ) - 1075 : ℤ) : ℝ) := by
    exact_mod_cast (show (-47 : ℤ) ≤ (wE a : ℤ) - 1075 by omega)
  have z1 : (((wE a : ℤ) - 1075 : ℤ) : ℝ) ≤ 971 := by
    exact_mod_cast (show (wE a : ℤ) - 1075 ≤ 971 by omega)
  have p0 := mul_le_mul_of_nonneg_right z0 h20.le
  have p1 := mul_le_mul_of_nonneg_right z1 h20.le
  have el : Real.log (wval a) =
      Real.log (wM a) + (((wE a : ℤ) - 1075 : ℤ) : ℝ) * Real.log 2 := by
    rw [wval_eq ha63, Real.log_mul (ne_of_gt hM1) (by positivity), Real.log_zpow]
  have lo : 2 ≤ Real.log (wval a) := by rw [el]; linarith only [l0, p0, h2']
  have hi : Real.log (wval a) ≤ 710 := by rw [el]; linarith only [l1, p1, h2, h20]
  have mlo := mul_le_mul_of_nonneg_left lo (by positivity : (0 : ℝ) ≤ 2 ^ 192)
  have mhi := mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℝ) ≤ 2 ^ 192)
  refine ⟨a1, a0, r1, hρ, ?_, ?_⟩
  · have : (2 : ℝ) ^ 192 ≤ (lgLn D a : ℝ) := by
      have n : (2 : ℝ) ^ 192 + 4 ≤ 2 ^ 192 * 2 := by norm_num
      linarith only [h.1, mlo, n]
    exact_mod_cast this
  · have : (lgLn D a : ℝ) ≤ 712 * 2 ^ 192 := by
      have n : (2 : ℝ) ^ 192 * 710 + 4 ≤ 712 * 2 ^ 192 := by norm_num
      linarith only [h.2, mhi, n]
    exact_mod_cast this

/-! ## The calls, on signed values -/

theorem gCellC_sv (ρ₀ : Env Γ₀) {a : List ℕ} {A : ℕ} (h1 : 2 ^ 191 ≤ A)
    (h2 : A < 33 * 2 ^ 192) :
    Spec ρ₀ (gCellC a) (fun vs => SV vs a (A : ℤ)) (fun o vs => SV vs o (gEval A)) := by
  obtain ⟨c1, c2, c3⟩ := cell_ok h1 h2
  refine Spec.intro fun vs0 h0 => ?_
  have h0' := h0.nat (Int.natCast_nonneg _)
  rw [Int.toNat_natCast] at h0'
  exact Spec.conseq (gCellC_spec ρ₀ h0'.2.1 h1 h2 c1 c2
    (lt_trans c3 (pow_lt_pow_right₀ (by norm_num) (by norm_num))))
    (fun vs h => h ▸ h0') (fun _ _ h => h)

theorem gLnC_lg (ρ₀ : Env Γ₀) {D : PAccData} (hD : LgData D) {w u : ℕ} (h0 : 0 < u)
    (hu : u < 0x7ff0000000000000) :
    Spec ρ₀ (gLnC D w)
      (fun vs => Has vs w (ow (Mathri.Log2.l64AccW
        (ExecFloat.Binary.ofNatBits u : Binary64))))
      (fun o vs => SV vs o (lgLn D u)) :=
  gLnC_spec ρ₀ hD.lin (hD.ln u h0 hu).1
    (lt_of_le_of_lt (lgLn_bnd hD h0 hu) (pow_lt_pow_right₀ (by norm_num) (by norm_num)))

theorem gStirC_sv (ρ₀ : Env Γ₀) {a r plus : ℕ} {lyl : List ℕ} {A R : ℕ} {ly : ℤ}
    {pl : Bool} (h : StirPre A R ly) :
    Spec ρ₀ (gStirC a r plus lyl)
      (fun vs => Has vs a (ow A) ∧ Has vs r (ow R) ∧ Has vs plus (ow (if pl then 1 else 0)) ∧
        SV vs lyl ly)
      (fun o vs => SV vs (o.take 8) (stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl).1 ∧
        Has vs (o.getD 8 0) (ow (stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl).2) ∧
        ((wE A : ℤ) - 1075 < 0 →
          |(stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl).1| ≤ 2 ^ 254 + 2 ^ 248)) := by
  refine Spec.intro fun vs0 h0 => ?_
  exact Spec.conseq (gStirC_spec ρ₀ h h0.2.2.2.1.2.1) (fun vs x => x ▸ h0) (fun _ _ x => x)

end Mathri.Lgamma
