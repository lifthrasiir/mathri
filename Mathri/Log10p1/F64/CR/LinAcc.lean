/-
The accurate paths of the correctly rounded binary64 `log10p1` for `|x| ≥ 2^-26` as straight-line
word programs, printed as cold C functions: those of `log1p_cr` (`Mathri.Log1p.gLpAcc`, `gLpNAcc`)
with the product by `⌊log10 2·2^256⌋` (`Mathri.Log10.lg2N256`) in place of `⌊log 2·2^256⌋`:

* `gLgpAcc` (`log10p1_accurate`, `x ≥ 2^-26`): the decoding, `K` and `V` (`Mathri.Log1p.gLpV`),
  `asinh_cr`'s reduction and kernel of `log2 (V/2^376)`, `log2`'s sign and magnitude, the product by
  `C` shifted by 256 bits, `log2`'s output; then `Mathri.TMD.log10p1HardY` when the word is
  `Mathri.TMD.log10p1HardX`;
* `gLgpNAcc` (`log10p1_accurate_neg`, `-1 < x ≤ -2^-26`): the kernel on `atanh_cr`'s `V` of
  `u = (1 + a)/(1 - a)` and on the `V` of `1 + a`, the two differences, their difference, the
  product by `C`, and the output with the sign of `x`.

They keep the promises of the accurate paths (`lgpAccCall_spec`, `lgpNAccCall_spec`, axiom
`Mathri.TMD.log10p1_tmd`).
-/
module

public import Mathri.Log10p1.F64.CR.AccSpec
public import Mathri.Log1p.F64.CR.LinAcc
public import Mathri.Log10.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan Mathri.Asinh Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64AccData L64LinOK l64HorOK gDiff gDiff_spec gOutT gOutT_spec l64OutT_lt
  L64Words L64Inst L64AccOK L64AccOK_spec AccIR64 call_top)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- What the accurate path for `x ≥ 2^-26` promises, on the word of `x`. -/
def LgpAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → 0 < val x →
    Fin64 (acc (F64.bits64 x)) ∧ val (acc (F64.bits64 x)) = Model.roundAt fmt (l10p1 (val x))

/-- What the accurate path for `-1 < x ≤ -2^-26` promises, on the word of `x`. -/
def LgpNAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → val x < 0 → -1 < val x →
    Fin64 (acc (F64.bits64 x)) ∧ val (acc (F64.bits64 x)) = Model.roundAt fmt (l10p1 (val x))

/-- `T'` from the magnitude `d` of a difference: `⌊d·⌊log10 2·2^256⌋/2^256⌋` in 9 limbs. -/
private theorem lgp_T_lt {d : ℕ} (hd : d < 2 ^ (32 * 9)) :
    d * Mathri.Log10.lg2N256 / 2 ^ (32 * 8 + 0) < 2 ^ (32 * 9) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have h2 := Nat.mul_lt_mul'' hd Mathri.Log10.lg2N256_lt
  rw [← pow_add] at h2
  calc _ < 2 ^ (32 * 9 + 32 * 8) := h2
    _ = 2 ^ (32 * 9) * 2 ^ (32 * 8 + 0) := by rw [← pow_add]

theorem xor_eq_zero64 {x y : BitVec 64} : x ^^^ y = 0 ↔ x = y :=
  ⟨fun h => by
    have : x = (x ^^^ y) ^^^ y := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [this, h]; simp, fun h => by rw [h, BitVec.xor_self]; rfl⟩

/-! ## `x ≥ 2^-26` -/

/-- The accurate path for `x ≥ 2^-26` up to its output, from the word `xb` of `x`: the constants,
the sign word and `T'`. -/
def gLgpAccT (D : L64AccData) (xb : ℕ) : Gen ((ℕ × ℕ × ℕ) × ℕ × List ℕ) := do
  let c ⇐ Gen.noted "Accurate log10(1 + x) for x >= 2^-26 in fixed point, limbs of 32 bits." gCst
  let dc ⇐ Gen.noted "Fields of x: exponent, mantissa limbs and sign." (gDec c xb)
  let v ⇐ Gen.noted "\n1 + x as an exponent K and a 12-limb V, the argument being V / 2^376."
    (gLpV c dc.2.1 dc.2.2.2.1)
  let r ⇐ Gen.noted "Table reduction of V: index j, quotient q and reduced argument P."
    (gAsRed D c v.2)
  let k ⇐ Gen.noted "Kernel: log2 of the argument as a difference of two sums."
    (gAsKer D c v.1 r.1 r.2.1 r.2.2)
  let d ⇐ Gen.noted "Magnitude and sign of the difference." (gDiff c.1 c.2.1 k.1 k.2)
  let C ⇐ Gen.noted "\nTimes log10(2): T = floor(d * floor(log10(2) * 2^256) / 2^256)."
    (constLimbs Mathri.Log10.lg2N256 8)
  let P ⇐ mulLimbs c.1 d.2 C
  let T ⇐ gShr c P 8 0 9
  pure (c, dc.2.2.2.2, T)

/-- **The accurate path for `x ≥ 2^-26` up to its output, as a word program**: `T' = lgpTo D w`. -/
theorem gLgpAccT_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData}
    (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LgpPre D w) :
    Spec ρ₀ (gLgpAccT D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Cst vs o.1 ∧ Has vs o.2.1 (if arcS w then 1 else 0) ∧ LV vs o.2.2 9 (lgpTo D w)) := by
  obtain ⟨hE0, hE1, hV0, hV1, hwf, hT194⟩ := hP
  set V := lpV w with hVd
  obtain ⟨-, hq2, hj, -⟩ := asRed_spec hV0 hV1
  have hK : lpK w ≤ 1022 := by unfold lpK; omega
  have hKQ : lpK w + asQ V + 1024 < 2 ^ 13 := by omega
  set S := asLogV D (lpK w) V with hSd
  unfold gLgpAccT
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
  have hdL : LV vs6 d.2 9 (if S.1 < S.2 then S.2 - S.1 else S.1 - S.2) := ⟨hd2, hd3, hd4⟩
  refine Spec.gen_step (gConst_spec ρ₀ (c := Mathri.Log10.lg2N256) (n := 8) Mathri.Log10.lg2N256_lt)
    (fun _ _ => trivial)
    fun C vs7 e7 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hdL.mono (by ext_tac), hC.mono hv⟩) fun P vs8 e8 hPm => ?_
  have hTo : (if S.1 < S.2 then S.2 - S.1 else S.1 - S.2) * Mathri.Log10.lg2N256 / 2 ^ (32 * 8 + 0) =
      lgpTo D w := rfl
  have hTlt : lgpTo D w < 2 ^ (32 * 9) := by rw [← hTo]; exact lgp_T_lt hdL.lt
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 8 (by norm_num) 9 (by rw [hTo]; exact hTlt))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPm.mono hv⟩) fun T vs9 e9 hT => ?_
  rw [hTo] at hT
  exact Spec.ret fun vs hv => ⟨hc.mono (by ext_tac), hsg.mono (by ext_tac), hT.mono hv⟩

/-- The accurate path for `x ≥ 2^-26`, from the word `xb` of `x`. -/
def gLgpAcc (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ gLgpAccT D xb
  let o ⇐ Gen.noted "Round to binary64 with the sign of x." (gOutT r.1.1 r.1.2.1 r.2.1 r.2.2)
  let hx ⇐ Gen.noted "\nOne hard input is listed: return its stored result instead."
    (Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.log10p1HardX)))
  let dx ⇐ Gen.emit (.xor xb hx)
  let hy ⇐ Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.log10p1HardY))
  Gen.emit (.sel dx o hy)

/-- **The accurate path for `x ≥ 2^-26` as a word program.** -/
private theorem gLgpAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData}
    (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LgpPre D w) :
    Spec ρ₀ (gLgpAcc D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (lgpAcc D w)) ∧ lgpAcc D w < 2 ^ 64) := by
  have hT194 := hP.2.2.2.2.2
  unfold gLgpAcc
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gLgpAccT_spec ρ₀ hD hH hw hP) (fun vs hv => hx.mono hv)
    fun r vs9 e9 ⟨hc, hsg, hT⟩ => ?_
  have hTlt : lgpTo D w < 2 ^ (32 * 9) := hT.lt
  refine Spec.gen_step (gOutT_spec ρ₀ (arcS w) hT.2.1 (Or.inr hT194))
    (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, hsg.mono hv,
      Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2]⟩)
    fun o vs10 e10 ho => ?_
  have hlt := l64OutT_lt hTlt (Or.inr hT194) (arcS w)
  -- the exception
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.log10p1HardX) (fun _ _ => rfl)
    fun hxw vs11 e11 hhx => ?_
  refine Spec.emit_step (w := ow w ^^^ BitVec.ofNat 64 Mathri.TMD.log10p1HardX)
    (fun vs hv => sem_xor (hx.mono (by ext_tac)) (hhx.mono hv)) fun dx vs12 e12 hdx => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.log10p1HardY) (fun _ _ => rfl)
    fun hyw vs13 e13 hhy => ?_
  have hL : lgpAcc D w < 2 ^ 64 := by
    unfold lgpAcc; split_ifs
    · unfold Mathri.TMD.log10p1HardY; norm_num
    · exact hlt
  refine Spec.last (Spec.emit (F := fun _ => lgpAcc D w < 2 ^ 64) (w := ow (lgpAcc D w))
    (fun _ _ _ => hL)) (fun vs hv => ⟨?_, hL⟩) fun o vs hv h => ⟨h.1, h.2⟩
  rw [sem_sel (hdx.mono (by ext_tac)) (ho.mono (by ext_tac)) (hhy.mono hv)]
  unfold lgpAcc
  by_cases hh : w = Mathri.TMD.log10p1HardX
  · have : ow w ^^^ BitVec.ofNat 64 Mathri.TMD.log10p1HardX = 0 := by rw [hh]; simp
    rw [this, ite_eq_left_of_eq_true _ _ (eq_true hh)]; rfl
  · have : 0 < (ow w ^^^ BitVec.ofNat 64 Mathri.TMD.log10p1HardX).toNat := by
      rw [Nat.pos_iff_ne_zero]; intro h0
      have h0' : ow w ^^^ BitVec.ofNat 64 Mathri.TMD.log10p1HardX = 0 :=
        BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [xor_eq_zero64] at h0'
      apply hh
      have := congrArg BitVec.toNat h0'
      rwa [ow_toNat hw, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Mathri.TMD.log10p1HardX; norm_num)] at this
    rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_right_of_eq_false _ _ (eq_false hh)]; rfl

/-- The accurate path on the input word `inp 0`. -/
def gLgpAccX (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gLgpAcc D x

/-- The accurate path for `x ≥ 2^-26` as MathriIR, on the word on top of the context. -/
def lgpAccIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gLgpAccX D 0).1 (gLgpAccX D 0).2

private theorem lgpAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData}
    (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {Γ : List Ty}
    (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W) (hP : LgpPre D W.toNat) :
    (lgpAccIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lgpAcc D W.toNat) := by
  have hS : Spec ρ (gLgpAccX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lgpAcc D W.toNat)) ∧ lgpAcc D W.toNat < 2 ^ 64) := by
    unfold gLgpAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gLgpAcc_spec ρ hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold lgpAccIR
  generalize hG : gLgpAccX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lgpAcc D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path for `x ≥ 2^-26` as the cold C function `log10p1_accurate`. -/
def lgpAccCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate" .cold (lgpAccIR D [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lgpAccCall` computes, as a function of the word. -/
def lgpAccF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lgpAccCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgpAccCall_ir (D : L64AccData) : AccIR64 (lgpAccCall D) (lgpAccF D) := by
  intro Γ ρ w
  rw [lgpAccF, lgpAccCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `x ≥ 2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log10p1_tmd`), for checked data. -/
theorem lgpAccCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) : LgpAccSpec (lgpAccF D) := by
  intro x hx hlo hpos
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  have hE : lgpAccF D (F64.bits64 x) = ExecFloat.Binary.ofNatBits (lgpAcc D (F64.bits64 x).toNat) := by
    rw [lgpAccF, lgpAccCall, call_top]
    exact lgpAccIR_eval _ hL hH _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact lgpPre_of hI hD hx hlo hpos)
  rw [hE, sp64_bits]
  exact lgpAcc_spec hI hD hx hlo hpos

/-! ## `-1 < x ≤ -2^-26` -/

/-- The accurate path for `-1 < x ≤ -2^-26` up to its output, from the word `xb` of `x`: the
constants, the sign word and `T'`. -/
def gLgpNAccT (DA : ArcAccData) (D : L64AccData) (xb : ℕ) : Gen ((ℕ × ℕ × ℕ) × ℕ × List ℕ) := do
  let c ⇐ Gen.noted "Accurate log10(1 + x) for -1 < x <= -2^-26. With a = -x, u = (1+a)/(1-a):"
    (Gen.noted "log2(1 - a) = log2(1 + a) - log2(u)." gCst)
  let dc ⇐ Gen.noted "Fields of x: exponent, mantissa limbs and sign." (gDec c xb)
  let vu ⇐ Gen.noted "\nlog2(u): the argument of atanh's accurate path."
    (gAtV DA c dc.2.1 dc.2.2.2.1)
  let ru ⇐ gAsRed D c vu.2
  let ku ⇐ gAsKer D c vu.1 ru.1 ru.2.1 ru.2.2
  let du ⇐ gDiff c.1 c.2.1 ku.1 ku.2
  let vp ⇐ Gen.noted "\nlog2(1 + a): as for x >= 2^-26." (gLpV c dc.2.1 dc.2.2.2.1)
  let rp ⇐ gAsRed D c vp.2
  let kp ⇐ gAsKer D c vp.1 rp.1 rp.2.1 rp.2.2
  let dp ⇐ gDiff c.1 c.2.1 kp.1 kp.2
  let d ⇐ Gen.noted "\nThe difference of the two logarithms, in magnitude."
    (gDiff c.1 c.2.1 du.2 dp.2)
  let C ⇐ Gen.noted "Times log10(2): T = floor(d * floor(log10(2) * 2^256) / 2^256)."
    (constLimbs Mathri.Log10.lg2N256 8)
  let P ⇐ mulLimbs c.1 d.2 C
  let T ⇐ gShr c P 8 0 9
  pure (c, dc.2.2.2.2, T)

/-- **The accurate path for `-1 < x ≤ -2^-26` up to its output, as a word program**:
`T' = lgpNTo DA D w`. -/
theorem gLgpNAccT_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LgpNPre DA D w) :
    Spec ρ₀ (gLgpNAccT DA D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Cst vs o.1 ∧ Has vs o.2.1 (if arcS w then 1 else 0) ∧
        LV vs o.2.2 9 (lgpNTo DA D w)) := by
  obtain ⟨hE0, hE1, hU0, hU1, hwfu, hV0, hV1, hwf, hu21, hp21, hT194⟩ := hP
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
  unfold gLgpNAccT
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
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := c.1) (one := c.2.1) (S1v := Su.1 - Su.2)
      (S2v := Sp.1 - Sp.2) hduL.2.1 hdpL.2.1)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hduL.1 (by ext_tac),
      by rw [lval_mono hduL.1 (by ext_tac), hduL.2.2], Limbs.mono hdpL.1 hv,
      by rw [lval_mono hdpL.1 hv, hdpL.2.2]⟩)
    fun d vs11 e11 ⟨_, hd2, hd3, hd4⟩ => ?_
  have hdL : LV vs11 d.2 9 (if Su.1 - Su.2 < Sp.1 - Sp.2 then (Sp.1 - Sp.2) - (Su.1 - Su.2)
      else (Su.1 - Su.2) - (Sp.1 - Sp.2)) := ⟨hd2, hd3, hd4⟩
  refine Spec.gen_step (gConst_spec ρ₀ (c := Mathri.Log10.lg2N256) (n := 8) Mathri.Log10.lg2N256_lt)
    (fun _ _ => trivial)
    fun C vs12 e12 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hdL.mono (by ext_tac), hC.mono hv⟩) fun P vs13 e13 hPm => ?_
  have hTo : (if Su.1 - Su.2 < Sp.1 - Sp.2 then (Sp.1 - Sp.2) - (Su.1 - Su.2)
      else (Su.1 - Su.2) - (Sp.1 - Sp.2)) * Mathri.Log10.lg2N256 / 2 ^ (32 * 8 + 0) =
      lgpNTo DA D w := by unfold lgpNTo Mathri.Log10.lgT; rw [hNS]
  have hTlt : lgpNTo DA D w < 2 ^ (32 * 9) := by rw [← hTo]; exact lgp_T_lt hdL.lt
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 8 (by norm_num) 9 (by rw [hTo]; exact hTlt))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPm.mono hv⟩) fun T vs14 e14 hT => ?_
  rw [hTo] at hT
  exact Spec.ret fun vs hv => ⟨hc.mono (by ext_tac), hsg.mono (by ext_tac), hT.mono hv⟩

/-- The accurate path for `-1 < x ≤ -2^-26`, from the word `xb` of `x`. -/
def gLgpNAcc (DA : ArcAccData) (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Magnitude of log10(1 + x), then round with the sign of x." (gLgpNAccT DA D xb)
  gOutT r.1.1 r.1.2.1 r.2.1 r.2.2

/-- **The accurate path for `-1 < x ≤ -2^-26` as a word program.** -/
private theorem gLgpNAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LgpNPre DA D w) :
    Spec ρ₀ (gLgpNAcc DA D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (lgpNAcc DA D w)) ∧ lgpNAcc DA D w < 2 ^ 64) := by
  have hT194 := hP.2.2.2.2.2.2.2.2.2.2
  unfold gLgpNAcc
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gLgpNAccT_spec ρ₀ hDA hD hH hw hP) (fun vs hv => hx.mono hv)
    fun r vs9 e9 ⟨hc, hsg, hT⟩ => ?_
  exact Spec.last (gOutT_spec ρ₀ (arcS w) hT.2.1 (Or.inr hT194))
    (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, hsg.mono hv,
      Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2]⟩)
    fun o vs hv h => ⟨h, l64OutT_lt hT.lt (Or.inr hT194) _⟩

/-- The accurate path on the input word `inp 0`. -/
def gLgpNAccX (DA : ArcAccData) (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gLgpNAcc DA D x

/-- The accurate path for `-1 < x ≤ -2^-26` as MathriIR, on the word on top of the context. -/
def lgpNAccIR (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gLgpNAccX DA D 0).1 (gLgpNAccX DA D 0).2

private theorem lgpNAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {DA : ArcAccData}
    {D : L64AccData} (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true)
    {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W) (hP : LgpNPre DA D W.toNat) :
    (lgpNAccIR DA D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lgpNAcc DA D W.toNat) := by
  have hS : Spec ρ (gLgpNAccX DA D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lgpNAcc DA D W.toNat)) ∧ lgpNAcc DA D W.toNat < 2 ^ 64) := by
    unfold gLgpNAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gLgpNAcc_spec ρ hDA hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold lgpNAccIR
  generalize hG : gLgpNAccX DA D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lgpNAcc DA D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path for `-1 < x ≤ -2^-26` as the cold C function `log10p1_accurate_neg`. -/
def lgpNAccCall (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate_neg" .cold (lgpNAccIR DA D [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lgpNAccCall` computes, as a function of the word. -/
def lgpNAccF (DA : ArcAccData) (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lgpNAccCall DA D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgpNAccCall_ir (DA : ArcAccData) (D : L64AccData) : AccIR64 (lgpNAccCall DA D) (lgpNAccF DA D) := by
  intro Γ ρ w
  rw [lgpNAccF, lgpNAccCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `-1 < x ≤ -2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log10p1_tmd`), for checked data. -/
theorem lgpNAccCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) {DA : ArcAccData} (hDA : ArcAccInst DA)
    (hDL : ArcLinOK DA = true) : LgpNAccSpec (lgpNAccF DA D) := by
  intro x hx hlo hneg h1
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  have hE : lgpNAccF DA D (F64.bits64 x) =
      ExecFloat.Binary.ofNatBits (lgpNAcc DA D (F64.bits64 x).toNat) := by
    rw [lgpNAccF, lgpNAccCall, call_top]
    exact lgpNAccIR_eval _ hDL hL hH _ (word_cons_zero .nil _)
      (by rw [sp64_bits]; exact lgpNPre_of hI hD hDA hx hlo hneg h1)
  rw [hE, sp64_bits]
  exact lgpNAcc_spec hI hD hDA hx hlo hneg h1

end Mathri.Log10p1
