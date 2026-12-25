/-
The accurate paths of the binary64 `log1p_in` for `|x| ≥ 2^-26` as straight-line word programs,
printed as cold C functions: those of `log1p_cr` (`Mathri.Log1p.F64.CR.LinAcc`) with `log2_in`'s
truncating output (`Mathri.Log2.gOutTZ`) in place of `log2`'s rounding one (`gLpTailZ`):

* `gLpAccZ` (`log1p_accurate_in`, `x ≥ 2^-26`): the word `lpAccIn D w`;
* `gLpNAccZ` (`log1p_accurate_neg_in`, `-1 < x ≤ -2^-26`): the word `lpNAccIn DA D w`.

Each word is a strict truncation of `log1p x` (`lpAccInCall_spec`, `lpNAccInCall_spec`, axiom
`Mathri.TMD.log1p_in_tmd`).
-/
module

public import Mathri.Log1p.F64.CR.LinAcc
public import Mathri.Log1p.F64.IN.AccOut
public import Mathri.Log2.F64.IN.LinOut
public import Mathri.Asinh.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64AccData L64LinOK l64HorOK gDiff gDiff_spec gOutTZ gOutTZ_spec l64OutTZ
  L64Words L64Inst L64AccOK L64AccOK_spec AccIR64 call_top)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

variable {Γ₀ : List Ty}

/-- The common tail: the product of the difference `d` by `⌊log 2·2^256⌋` shifted by 256 bits, and
the truncating output with the sign word `s`. -/
def gLpTailZ (c : ℕ × ℕ × ℕ) (s : ℕ) (d : List ℕ) : Gen ℕ := do
  let C ⇐ Gen.noted "\nNatural logarithm: T = floor(|d| * floor(log(2) *"
      <| Gen.noted "2^256) / 2^256) = |log1p(x)| * 2^256, then truncate"
      <| Gen.noted "toward zero to a double, with the sign of x."
      (constLimbs Mathri.Real.ln2N256 8)
  let P ⇐ mulLimbs c.1 d C
  let T ⇐ gShr c P 8 0 9
  gOutTZ c.1 c.2.1 s T

private theorem gLpTailZ_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {s : ℕ} {d : List ℕ} {Dv : ℕ} (b : Bool)
    (hT194 : 2 ^ 194 ≤ Dv * Mathri.Real.ln2N256 / 2 ^ (32 * 8 + 0)) :
    Spec ρ₀ (gLpTailZ c s d)
      (fun vs => Cst vs c ∧ Has vs s (if b then 1 else 0) ∧ LV vs d 9 Dv)
      (fun o vs => Has vs o (ow (l64OutTZ (Dv * Mathri.Real.ln2N256 / 2 ^ (32 * 8 + 0)) b))) := by
  unfold gLpTailZ
  refine Spec.start fun vs0 ⟨hc, hsg, hdL⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := Mathri.Real.ln2N256) (n := 8) asLn2_lt) (fun _ _ => trivial)
    fun C vs7 e7 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hdL.mono (by ext_tac), hC.mono hv⟩) fun P vs8 e8 hPm => ?_
  have hTlt : Dv * Mathri.Real.ln2N256 / 2 ^ (32 * 8 + 0) < 2 ^ (32 * 9) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have h2 := Nat.mul_lt_mul'' hdL.lt asLn2_lt
    rw [← pow_add] at h2
    calc _ < 2 ^ (32 * 9 + 32 * 8) := h2
      _ = 2 ^ (32 * 9) * 2 ^ (32 * 8 + 0) := by rw [← pow_add]
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 8 (by norm_num) 9 hTlt)
    (fun vs hv => ⟨hc.mono (by ext_tac), hPm.mono hv⟩) fun T vs9 e9 hT => ?_
  exact Spec.last (gOutTZ_spec ρ₀ b hT.2.1 (Or.inr hT194))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), hsg.mono (by ext_tac),
      Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2]⟩)
    fun o vs hv h => h

/-- The accurate path for `x ≥ 2^-26`, from the word `xb` of `x`. -/
def gLpAccZ (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of log1p_in for x >= 2^-26: log1p(x) strictly truncated, in"
      <| Gen.noted "multi-word integer arithmetic (32-bit limbs). Decode x = M * 2^(E - 1075)."
      (gCst)
  let dc ⇐ gDec c xb
  let v ⇐ Gen.noted "\nV = (1 + x) * 2^(376 - K)"
      (gLpV c dc.2.1 dc.2.2.2.1)
  let r ⇐ Gen.noted "\nlog2(1 + x) = K + log2(V / 2^376). Reduction: (1 + w) * 2^424 = V *"
      <| Gen.noted "2^(1029 - q) * R[j], with w small and the multiplier R[j] from a table."
      (gAsRed D c v.2)
  let k ⇐ Gen.noted "\nKernel: two 9-limb numbers whose difference is log2(1 + x) * 2^256."
      (gAsKer D c v.1 r.1 r.2.1 r.2.2)
  let d ⇐ gDiff c.1 c.2.1 k.1 k.2
  gLpTailZ c dc.2.2.2.2 d.2

/-- **The accurate path for `x ≥ 2^-26` as a word program**: the word `RZ(log1p x)`. -/
theorem gLpAccZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData}
    (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LpPre D w) :
    Spec ρ₀ (gLpAccZ D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (lpAccIn D w))) := by
  obtain ⟨hE0, hE1, hV0, hV1, hwf, hS21, hT194⟩ := hP
  set V := lpV w with hVd
  obtain ⟨-, hq2, hj, -⟩ := asRed_spec hV0 hV1
  have hK : lpK w ≤ 1022 := by unfold lpK; omega
  have hKQ : lpK w + asQ V + 1024 < 2 ^ 13 := by omega
  set S := asLogV D (lpK w) V with hSd
  unfold gLpAccZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun dc vs2 e2 ⟨_, hEw, _, hm, hsg⟩ => ?_
  refine Spec.gen_step (gLpV_spec ρ₀ (c := c) hE0 hE1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hEw.mono hv, hm.mono hv⟩) fun v vs3 e3 ⟨hKw, hVl⟩ => ?_
  refine Spec.gen_step (gAsRed_spec ρ₀ (c := c) hD hV0 hV1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv⟩) fun r vs4 e4 ⟨hq, hjw, hPl⟩ => ?_
  refine Spec.gen_step (gAsKer_spec ρ₀ (c := c) hD hH hKQ hj hwf)
    (fun vs hv => ⟨hc.mono (by ext_tac), hKw.mono (by ext_tac), hq.mono hv, hjw.mono hv, hPl.mono hv⟩)
    fun k vs5 e5 ⟨hS1, hS2⟩ => ?_
  rw [← asLogV_eq, ← hSd] at hS1 hS2
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := c.1) (one := c.2.1) (S1v := S.1) (S2v := S.2) hS1.2.1 hS2.2.1)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hS1.1 hv,
      by rw [lval_mono hS1.1 hv, hS1.2.2], Limbs.mono hS2.1 hv, by rw [lval_mono hS2.1 hv, hS2.2.2]⟩)
    fun d vs6 e6 ⟨_, hd2, hd3, hd4⟩ => ?_
  rw [Mathri.IR.Lin.ite_f (by omega)] at hd4
  have hdL : LV vs6 d.2 9 (S.1 - S.2) := ⟨hd2, hd3, hd4⟩
  exact Spec.last (gLpTailZ_spec ρ₀ (arcS w) hT194)
    (fun vs hv => ⟨hc.mono (by ext_tac), hsg.mono (by ext_tac), hdL.mono hv⟩)
    fun o vs hv h => h

/-- The accurate path for `-1 < x ≤ -2^-26`, from the word `xb` of `x`. -/
def gLpNAccZ (DA : ArcAccData) (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of log1p_in for -1 < x <= -2^-26, in"
      <| Gen.noted "multi-word integer arithmetic. With a = |x|: log1p(x) ="
      <| Gen.noted "log(1 - a) = -(log(u) - log(1 + a)), u = (1 + a) / (1 - a)."
      (gCst)
  let dc ⇐ gDec c xb
  let vu ⇐ Gen.noted "\nFirst logarithm: V = u * 2^(376 - K), with a reciprocal of 1 - a."
      (gAtV DA c dc.2.1 dc.2.2.2.1)
  let ru ⇐ Gen.noted "\nlog2(u) * 2^256: reduction, kernel and difference."
      (gAsRed D c vu.2)
  let ku ⇐ gAsKer D c vu.1 ru.1 ru.2.1 ru.2.2
  let du ⇐ gDiff c.1 c.2.1 ku.1 ku.2
  let vp ⇐ Gen.noted "\nSecond logarithm: V = (1 + a) * 2^(376 - K)."
      (gLpV c dc.2.1 dc.2.2.2.1)
  let rp ⇐ Gen.noted "\nlog2(1 + a) * 2^256: reduction, kernel and difference."
      (gAsRed D c vp.2)
  let kp ⇐ gAsKer D c vp.1 rp.1 rp.2.1 rp.2.2
  let dp ⇐ gDiff c.1 c.2.1 kp.1 kp.2
  let d ⇐ Gen.noted "\n|log2(1 - a)| * 2^256 = log2(u) - log2(1 + a)."
      (gDiff c.1 c.2.1 du.2 dp.2)
  gLpTailZ c dc.2.2.2.2 d.2

/-- **The accurate path for `-1 < x ≤ -2^-26` as a word program.** -/
theorem gLpNAccZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LpNPre DA D w) :
    Spec ρ₀ (gLpNAccZ DA D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (lpNAccIn DA D w))) := by
  obtain ⟨hE0, hE1, hU0, hU1, hwfu, hV0, hV1, hwf, hu21, hp21, hS21, hT194⟩ := hP
  set U := atCRV DA w with hUd
  set V := lpV w with hVd
  obtain ⟨-, hqu2, hju, -⟩ := asRed_spec hU0 hU1
  obtain ⟨-, hq2, hj, -⟩ := asRed_spec hV0 hV1
  have hKu : atCRK w ≤ 51 := by
    obtain ⟨-, -, -, -, -, -, -, ht2, -, -, -⟩ := atCR_d_facts (by omega) hE1
    unfold atCRK; omega
  have hK : lpK w ≤ 1022 := by unfold lpK; omega
  have hKQu : atCRK w + asQ U + 1024 < 2 ^ 13 := by omega
  have hKQ : lpK w + asQ V + 1024 < 2 ^ 13 := by omega
  set Su := asLogV D (atCRK w) U with hSud
  set Sp := asLogV D (lpK w) V with hSpd
  unfold gLpNAccZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun dc vs2 e2 ⟨_, hEw, _, hm, hsg⟩ => ?_
  -- `u`
  refine Spec.gen_step (gAtV_spec ρ₀ (c := c) hDA (by omega) hE1 hU1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hEw.mono hv, hm.mono hv⟩) fun vu vs3 e3 ⟨hKuw, hUl⟩ => ?_
  refine Spec.gen_step (gAsRed_spec ρ₀ (c := c) hD hU0 hU1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hUl.mono hv⟩) fun ru vs4 e4 ⟨hqu, hjwu, hPlu⟩ => ?_
  refine Spec.gen_step (gAsKer_spec ρ₀ (c := c) hD hH hKQu hju hwfu)
    (fun vs hv => ⟨hc.mono (by ext_tac), hKuw.mono (by ext_tac), hqu.mono hv, hjwu.mono hv,
      hPlu.mono hv⟩)
    fun ku vs5 e5 ⟨hSu1, hSu2⟩ => ?_
  rw [← asLogV_eq, ← hSud] at hSu1 hSu2
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := c.1) (one := c.2.1) (S1v := Su.1) (S2v := Su.2)
      hSu1.2.1 hSu2.2.1)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hSu1.1 hv,
      by rw [lval_mono hSu1.1 hv, hSu1.2.2], Limbs.mono hSu2.1 hv, by rw [lval_mono hSu2.1 hv, hSu2.2.2]⟩)
    fun du vs6 e6 ⟨_, hdu2, hdu3, hdu4⟩ => ?_
  rw [Mathri.IR.Lin.ite_f (by omega)] at hdu4
  have hduL : LV vs6 du.2 9 (Su.1 - Su.2) := ⟨hdu2, hdu3, hdu4⟩
  -- `1 + a`
  refine Spec.gen_step (gLpV_spec ρ₀ (c := c) hE0 (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hEw.mono (by ext_tac), hm.mono (by ext_tac)⟩)
    fun vp vs7 e7 ⟨hKw, hVl⟩ => ?_
  refine Spec.gen_step (gAsRed_spec ρ₀ (c := c) hD hV0 hV1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv⟩) fun rp vs8 e8 ⟨hq, hjw, hPl⟩ => ?_
  refine Spec.gen_step (gAsKer_spec ρ₀ (c := c) hD hH hKQ hj hwf)
    (fun vs hv => ⟨hc.mono (by ext_tac), hKw.mono (by ext_tac), hq.mono hv, hjw.mono hv, hPl.mono hv⟩)
    fun kp vs9 e9 ⟨hSp1, hSp2⟩ => ?_
  rw [← asLogV_eq, ← hSpd] at hSp1 hSp2
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := c.1) (one := c.2.1) (S1v := Sp.1) (S2v := Sp.2)
      hSp1.2.1 hSp2.2.1)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hSp1.1 hv,
      by rw [lval_mono hSp1.1 hv, hSp1.2.2], Limbs.mono hSp2.1 hv, by rw [lval_mono hSp2.1 hv, hSp2.2.2]⟩)
    fun dp vs10 e10 ⟨_, hdp2, hdp3, hdp4⟩ => ?_
  rw [Mathri.IR.Lin.ite_f (by omega)] at hdp4
  have hdpL : LV vs10 dp.2 9 (Sp.1 - Sp.2) := ⟨hdp2, hdp3, hdp4⟩
  -- the difference
  have hNS : lpNS DA D w = (Su.1 - Su.2, Sp.1 - Sp.2) := rfl
  rw [hNS] at hS21
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := c.1) (one := c.2.1) (S1v := Su.1 - Su.2)
      (S2v := Sp.1 - Sp.2) hduL.2.1 hdpL.2.1)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hduL.1 (by ext_tac),
      by rw [lval_mono hduL.1 (by ext_tac), hduL.2.2], Limbs.mono hdpL.1 hv,
      by rw [lval_mono hdpL.1 hv, hdpL.2.2]⟩)
    fun d vs11 e11 ⟨_, hd2, hd3, hd4⟩ => ?_
  rw [Mathri.IR.Lin.ite_f (by simp only at hS21; omega)] at hd4
  have hdL : LV vs11 d.2 9 ((Su.1 - Su.2) - (Sp.1 - Sp.2)) := ⟨hd2, hd3, hd4⟩
  exact Spec.last (gLpTailZ_spec ρ₀ (arcS w) hT194)
    (fun vs hv => ⟨hc.mono (by ext_tac), hsg.mono (by ext_tac), hdL.mono hv⟩)
    fun o vs hv h => h

/-! ## As MathriIR -/

/-- What the accurate path for `x ≥ 2^-26` of `log1p_in` promises, on the word of `x`. -/
def LpInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → 0 < val x →
    TruncOK (acc (F64.bits64 x)) (Real.log (1 + val x))

/-- What the accurate path for `-1 < x ≤ -2^-26` of `log1p_in` promises, on the word of `x`. -/
def LpNInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → val x < 0 → -1 < val x →
    TruncOK (acc (F64.bits64 x)) (Real.log (1 + val x))

set_option compiler.extract_closed false in
/-- The accurate path for `x ≥ 2^-26` as the cold C function `log1p_accurate_in`. -/
def lpAccInCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "log1p_accurate_in" .cold
    (zIR (gLpAccZ D) [.u64]) (.tcons (.var .zero) .tnil)

/-- What `lpAccInCall` computes, as a function of the word. -/
def lpAccInF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lpAccInCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lpAccInCall_ir (D : L64AccData) : AccIR64 (lpAccInCall D) (lpAccInF D) := by
  intro Γ ρ w
  rw [lpAccInF, lpAccInCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `x ≥ 2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log1p_in_tmd`), for checked data. -/
theorem lpAccInCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) : LpInAccSpec (lpAccInF D) := by
  intro x hx hlo hpos
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  obtain ⟨hlt, htr⟩ := lpAccIn_spec hI hD hx hlo hpos
  have hE : lpAccInF D (F64.bits64 x) =
      ExecFloat.Binary.ofNatBits (lpAccIn D (F64.bits64 x).toNat) := by
    rw [lpAccInF, lpAccInCall, call_top]
    exact zIR_eval _ _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact hlt)
      fun xb => gLpAccZ_spec _ hL hH (BitVec.isLt _) (by rw [sp64_bits]; exact lpPre_of hI hD hx hlo hpos)
  rw [hE, sp64_bits]
  exact htr

set_option compiler.extract_closed false in
/-- The accurate path for `-1 < x ≤ -2^-26` as the cold C function `log1p_accurate_neg_in`. -/
def lpNAccInCall (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "log1p_accurate_neg_in" .cold
    (zIR (gLpNAccZ DA D) [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lpNAccInCall` computes, as a function of the word. -/
def lpNAccInF (DA : ArcAccData) (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lpNAccInCall DA D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lpNAccInCall_ir (DA : ArcAccData) (D : L64AccData) :
    AccIR64 (lpNAccInCall DA D) (lpNAccInF DA D) := by
  intro Γ ρ w
  rw [lpNAccInF, lpNAccInCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `-1 < x ≤ -2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log1p_in_tmd`), for checked data. -/
theorem lpNAccInCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) {DA : ArcAccData} (hDA : ArcAccInst DA)
    (hDL : ArcLinOK DA = true) : LpNInAccSpec (lpNAccInF DA D) := by
  intro x hx hlo hneg h1
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  obtain ⟨hlt, htr⟩ := lpNAccIn_spec hI hD hDA hx hlo hneg h1
  have hE : lpNAccInF DA D (F64.bits64 x) =
      ExecFloat.Binary.ofNatBits (lpNAccIn DA D (F64.bits64 x).toNat) := by
    rw [lpNAccInF, lpNAccInCall, call_top]
    exact zIR_eval _ _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact hlt)
      fun xb => gLpNAccZ_spec _ hDL hL hH (BitVec.isLt _)
        (by rw [sp64_bits]; exact lpNPre_of hI hD hDA hx hlo hneg h1)
  rw [hE, sp64_bits]
  exact htr

end Mathri.Log1p
