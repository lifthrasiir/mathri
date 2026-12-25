/-
The accurate paths of the correctly rounded binary64 `log1p` for `|x| ≥ 2^-26` as straight-line word
programs, printed as cold C functions:

* `gLpAcc` (`log1p_accurate`, `x ≥ 2^-26`): the decoding (`Mathri.Atan.gDec`), `K` and `V`
  (`gLpV`), `asinh_cr`'s reduction and kernel of `log2 (V/2^376)` (`gAsRed`, `gAsKer`), `log2`'s
  sign and magnitude (`Mathri.Log2.gDiff`), the product by `⌊log 2·2^256⌋` shifted by 256 bits, and
  `log2`'s output (`Mathri.Log2.gOutT`);
* `gLpNAcc` (`log1p_accurate_neg`, `-1 < x ≤ -2^-26`): the same kernel twice, on `atanh_cr`'s `V`
  of `u = (1 + a)/(1 - a)` (`Mathri.Asinh.gAtV`) and on the `V` of `1 + a` (`gLpV`), the two
  differences, their difference, and the output with the sign of `x`.

They keep the promises of the accurate paths (`lpAccCall_spec`, `lpNAccCall_spec`, axiom
`Mathri.TMD.log1p_tmd`).
-/
module

public import Mathri.Log1p.F64.CR.LinV
public import Mathri.Log1p.F64.CR.AccSpec
public import Mathri.Asinh.F64.CR.AtanhLinV
public import Mathri.Asinh.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64AccData L64LinOK l64HorOK gDiff gDiff_spec gOutT gOutT_spec l64OutT_lt
  L64Words L64Inst L64AccOK L64AccOK_spec AccIR64 call_top)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- What the accurate path for `x ≥ 2^-26` promises, on the word of `x`. -/
def LpAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → 0 < val x →
    Fin64 (acc (F64.bits64 x)) ∧ val (acc (F64.bits64 x)) = Model.roundAt fmt (Real.log (1 + val x))

/-- What the accurate path for `-1 < x ≤ -2^-26` promises, on the word of `x`. -/
def LpNAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → val x < 0 → -1 < val x →
    Fin64 (acc (F64.bits64 x)) ∧ val (acc (F64.bits64 x)) = Model.roundAt fmt (Real.log (1 + val x))

/-- `T'` from the magnitude `d` of a difference: `⌊d·⌊log 2·2^256⌋/2^256⌋` in 9 limbs. -/
private theorem lp_T_lt {d : ℕ} (hd : d < 2 ^ (32 * 9)) :
    d * Mathri.Real.ln2N256 / 2 ^ (32 * 8 + 0) < 2 ^ (32 * 9) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have h2 := Nat.mul_lt_mul'' hd asLn2_lt
  rw [← pow_add] at h2
  calc _ < 2 ^ (32 * 9 + 32 * 8) := h2
    _ = 2 ^ (32 * 9) * 2 ^ (32 * 8 + 0) := by rw [← pow_add]

/-! ## `x ≥ 2^-26` -/

/-- The accurate path for `x ≥ 2^-26`, from the word `xb` of `x`. -/
def gLpAcc (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of log1p(x) for x >= 2^-26, in multi-word integer"
      <| Gen.noted "arithmetic (32-bit limbs). Decode x = M * 2^(E - 1075)."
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
  let C ⇐ Gen.noted "\nNatural logarithm: T = floor(|d| * floor(log(2) * 2^256) /"
      <| Gen.noted "2^256) = log1p(x) * 2^256, then round T * 2^-256 to double."
      (constLimbs Mathri.Real.ln2N256 8)
  let P ⇐ mulLimbs c.1 d.2 C
  let T ⇐ gShr c P 8 0 9
  gOutT c.1 c.2.1 dc.2.2.2.2 T

/-- **The accurate path for `x ≥ 2^-26` as a word program.** -/
private theorem gLpAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData}
    (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LpPre D w) :
    Spec ρ₀ (gLpAcc D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (lpAcc D w)) ∧ lpAcc D w < 2 ^ 64) := by
  obtain ⟨hE0, hE1, hV0, hV1, hwf, hS21, hT194⟩ := hP
  set V := lpV w with hVd
  obtain ⟨-, hq2, hj, -⟩ := asRed_spec hV0 hV1
  have hK : lpK w ≤ 1022 := by unfold lpK; omega
  have hKQ : lpK w + asQ V + 1024 < 2 ^ 13 := by omega
  set S := asLogV D (lpK w) V with hSd
  unfold gLpAcc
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
  refine Spec.gen_step (gConst_spec ρ₀ (c := Mathri.Real.ln2N256) (n := 8) asLn2_lt) (fun _ _ => trivial)
    fun C vs7 e7 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hdL.mono (by ext_tac), hC.mono hv⟩) fun P vs8 e8 hPm => ?_
  have hTo : (S.1 - S.2) * Mathri.Real.ln2N256 / 2 ^ (32 * 8 + 0) = lpTo D w := rfl
  have hTlt : lpTo D w < 2 ^ (32 * 9) := by rw [← hTo]; exact lp_T_lt hdL.lt
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 8 (by norm_num) 9 (by rw [hTo]; exact hTlt))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPm.mono hv⟩) fun T vs9 e9 hT => ?_
  rw [hTo] at hT
  exact Spec.last (gOutT_spec ρ₀ (arcS w) hT.2.1 (Or.inr hT194))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), hsg.mono (by ext_tac),
      Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2]⟩)
    fun o vs hv h => ⟨h, l64OutT_lt hTlt (Or.inr hT194) _⟩

/-- The accurate path on the input word `inp 0`. -/
def gLpAccX (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gLpAcc D x

/-- The accurate path for `x ≥ 2^-26` as MathriIR, on the word on top of the context. -/
def lpAccIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gLpAccX D 0).1 (gLpAccX D 0).2

private theorem lpAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData}
    (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {Γ : List Ty}
    (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W) (hP : LpPre D W.toNat) :
    (lpAccIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lpAcc D W.toNat) := by
  have hS : Spec ρ (gLpAccX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lpAcc D W.toNat)) ∧ lpAcc D W.toNat < 2 ^ 64) := by
    unfold gLpAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gLpAcc_spec ρ hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold lpAccIR
  generalize hG : gLpAccX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lpAcc D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path for `x ≥ 2^-26` as the cold C function `log1p_accurate`. -/
def lpAccCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "log1p_accurate" .cold
    (lpAccIR D [.u64]) (.tcons (.var .zero) .tnil)

/-- What `lpAccCall` computes, as a function of the word. -/
def lpAccF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lpAccCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lpAccCall_ir (D : L64AccData) : AccIR64 (lpAccCall D) (lpAccF D) := by
  intro Γ ρ w
  rw [lpAccF, lpAccCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `x ≥ 2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log1p_tmd`), for checked data. -/
theorem lpAccCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) : LpAccSpec (lpAccF D) := by
  intro x hx hlo hpos
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  have hE : lpAccF D (F64.bits64 x) = ExecFloat.Binary.ofNatBits (lpAcc D (F64.bits64 x).toNat) := by
    rw [lpAccF, lpAccCall, call_top]
    exact lpAccIR_eval _ hL hH _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact lpPre_of hI hD hx hlo hpos)
  rw [hE, sp64_bits]
  exact lpAcc_spec hI hD hx hlo hpos

/-! ## `-1 < x ≤ -2^-26` -/

/-- The accurate path for `-1 < x ≤ -2^-26`, from the word `xb` of `x`. -/
def gLpNAcc (DA : ArcAccData) (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of log1p(x) for -1 < x <= -2^-26, in"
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
  let C ⇐ Gen.noted "\nNatural logarithm: T = floor(|d| * floor(log(2) * 2^256) / 2^256)"
      <| Gen.noted "= |log1p(x)| * 2^256, then round to double with the sign of x."
      (constLimbs Mathri.Real.ln2N256 8)
  let P ⇐ mulLimbs c.1 d.2 C
  let T ⇐ gShr c P 8 0 9
  gOutT c.1 c.2.1 dc.2.2.2.2 T

/-- **The accurate path for `-1 < x ≤ -2^-26` as a word program.** -/
private theorem gLpNAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LpNPre DA D w) :
    Spec ρ₀ (gLpNAcc DA D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (lpNAcc DA D w)) ∧ lpNAcc DA D w < 2 ^ 64) := by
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
  unfold gLpNAcc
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
  refine Spec.gen_step (gConst_spec ρ₀ (c := Mathri.Real.ln2N256) (n := 8) asLn2_lt) (fun _ _ => trivial)
    fun C vs12 e12 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hdL.mono (by ext_tac), hC.mono hv⟩) fun P vs13 e13 hPm => ?_
  have hTo : ((Su.1 - Su.2) - (Sp.1 - Sp.2)) * Mathri.Real.ln2N256 / 2 ^ (32 * 8 + 0) =
      lpNTo DA D w := rfl
  have hTlt : lpNTo DA D w < 2 ^ (32 * 9) := by rw [← hTo]; exact lp_T_lt hdL.lt
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 8 (by norm_num) 9 (by rw [hTo]; exact hTlt))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPm.mono hv⟩) fun T vs14 e14 hT => ?_
  rw [hTo] at hT
  exact Spec.last (gOutT_spec ρ₀ (arcS w) hT.2.1 (Or.inr hT194))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), hsg.mono (by ext_tac),
      Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2]⟩)
    fun o vs hv h => ⟨h, l64OutT_lt hTlt (Or.inr hT194) _⟩

/-- The accurate path on the input word `inp 0`. -/
def gLpNAccX (DA : ArcAccData) (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gLpNAcc DA D x

/-- The accurate path for `-1 < x ≤ -2^-26` as MathriIR, on the word on top of the context. -/
def lpNAccIR (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gLpNAccX DA D 0).1 (gLpNAccX DA D 0).2

private theorem lpNAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {DA : ArcAccData}
    {D : L64AccData} (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true)
    {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W) (hP : LpNPre DA D W.toNat) :
    (lpNAccIR DA D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lpNAcc DA D W.toNat) := by
  have hS : Spec ρ (gLpNAccX DA D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lpNAcc DA D W.toNat)) ∧ lpNAcc DA D W.toNat < 2 ^ 64) := by
    unfold gLpNAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gLpNAcc_spec ρ hDA hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold lpNAccIR
  generalize hG : gLpNAccX DA D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lpNAcc DA D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path for `-1 < x ≤ -2^-26` as the cold C function `log1p_accurate_neg`. -/
def lpNAccCall (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "log1p_accurate_neg" .cold
    (lpNAccIR DA D [.u64]) (.tcons (.var .zero) .tnil)

/-- What `lpNAccCall` computes, as a function of the word. -/
def lpNAccF (DA : ArcAccData) (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lpNAccCall DA D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lpNAccCall_ir (DA : ArcAccData) (D : L64AccData) : AccIR64 (lpNAccCall DA D) (lpNAccF DA D) := by
  intro Γ ρ w
  rw [lpNAccF, lpNAccCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `-1 < x ≤ -2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log1p_tmd`), for checked data. -/
theorem lpNAccCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) {DA : ArcAccData} (hDA : ArcAccInst DA)
    (hDL : ArcLinOK DA = true) : LpNAccSpec (lpNAccF DA D) := by
  intro x hx hlo hneg h1
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  have hE : lpNAccF DA D (F64.bits64 x) =
      ExecFloat.Binary.ofNatBits (lpNAcc DA D (F64.bits64 x).toNat) := by
    rw [lpNAccF, lpNAccCall, call_top]
    exact lpNAccIR_eval _ hDL hL hH _ (word_cons_zero .nil _)
      (by rw [sp64_bits]; exact lpNPre_of hI hD hDA hx hlo hneg h1)
  rw [hE, sp64_bits]
  exact lpNAcc_spec hI hD hDA hx hlo hneg h1

end Mathri.Log1p
