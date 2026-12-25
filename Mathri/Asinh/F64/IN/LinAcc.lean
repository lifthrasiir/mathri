/-
The accurate paths of the binary64 `asinh_in`, `acosh_in` and `atanh_in` as straight-line word
programs (`gAsAccZ`, `gAcAccZ`, `gAtAccZ`): those of `asinh_cr`, `acosh_cr` and `atanh_cr`
(`Mathri.Asinh.gAsAcc`, …) with `log2_in`'s truncating output (`Mathri.Log2.gOutTZ`) in place of
`log2`'s rounding one (`gTailZ`). From a word `w` that meets the precondition of the `cr` program, each
gives the word `l64OutTZ T' s` (`asAccIn`, `acAccIn`, `atAccIn`); as MathriIR (`zIR`), the binary64 of
that word (`zIR_eval`).
-/
module

public import Mathri.Asinh.F64.CR.AcoshLinAcc
public import Mathri.Asinh.F64.CR.AtanhLinAcc
public import Mathri.Log2.F64.IN.LinOut

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan FloatLib.Floats
open Mathri.Log2 (L64AccData L64LinOK l64HorOK gDiff gDiff_spec gOutTZ gOutTZ_spec l64OutTZ)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The word of `asinh_in`'s accurate path: `±RZ(asinh |x|)`, from the word `w` of `x`. -/
def asAccIn (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutTZ (asTo DA D w) (arcS w)

/-- The word of `acosh_in`'s accurate path. -/
def acAccIn (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutTZ (acCRTo DA D w) (arcS w)

/-- The word of `atanh_in`'s accurate path. -/
def atAccIn (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutTZ (atCRTo DA D w) (arcS w)

/-- The common tail: `S1 - S2`, its product by `⌊log 2·2^256⌋` shifted by 257 bits, and the
truncating output with the sign word `s`. -/
def gTailZ (c : ℕ × ℕ × ℕ) (s : ℕ) (k : List ℕ × List ℕ) : Gen ℕ := do
  let d ⇐ Gen.noted "S1 - S2 = log2(u) in units of 2^-256: take its magnitude and sign"
      (gDiff c.1 c.2.1 k.1 k.2)
  let C ⇐ Gen.noted "\nT = |S1 - S2|*floor(log(2)*2^256) / 2^257, the result times 2^256, then \
      rounded toward zero"
    (constLimbs Mathri.Real.ln2N256 8)
  let P ⇐ mulLimbs c.1 d.2 C
  let T ⇐ gShr c P 8 1 9
  gOutTZ c.1 c.2.1 s T

variable {Γ₀ : List Ty}

private theorem gTailZ_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {s : ℕ} {k : List ℕ × List ℕ}
    {S1 S2 : ℕ} (b : Bool) (hS21 : S2 ≤ S1)
    (hT194 : 2 ^ 194 ≤ (S1 - S2) * Mathri.Real.ln2N256 / 2 ^ 257) :
    Spec ρ₀ (gTailZ c s k)
      (fun vs => Cst vs c ∧ Has vs s (if b then 1 else 0) ∧ LV vs k.1 9 S1 ∧ LV vs k.2 9 S2)
      (fun o vs => Has vs o (ow (l64OutTZ ((S1 - S2) * Mathri.Real.ln2N256 / 2 ^ 257) b))) := by
  unfold gTailZ
  refine Spec.start fun vs0 ⟨hc, hsg, hS1, hS2⟩ => ?_
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := c.1) (one := c.2.1) (S1v := S1) (S2v := S2) hS1.2.1 hS2.2.1)
    (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, Limbs.mono hS1.1 hv,
      by rw [lval_mono hS1.1 hv, hS1.2.2], Limbs.mono hS2.1 hv, by rw [lval_mono hS2.1 hv, hS2.2.2]⟩)
    fun d vs6 e6 ⟨_, hd2, hd3, hd4⟩ => ?_
  rw [Mathri.IR.Lin.ite_f (by omega)] at hd4
  have hdL : LV vs6 d.2 9 (S1 - S2) := ⟨hd2, hd3, hd4⟩
  refine Spec.gen_step (gConst_spec ρ₀ (c := Mathri.Real.ln2N256) (n := 8) asLn2_lt) (fun _ _ => trivial)
    fun C vs7 e7 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hdL.mono (by ext_tac), hC.mono hv⟩) fun P vs8 e8 hPm => ?_
  have hTlt : (S1 - S2) * Mathri.Real.ln2N256 / 2 ^ (32 * 8 + 1) < 2 ^ (32 * 9) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have h1 := hdL.lt
    have h2 := Nat.mul_lt_mul'' h1 asLn2_lt
    rw [← pow_add] at h2
    calc _ < 2 ^ (32 * 9 + 32 * 8) := h2
      _ ≤ 2 ^ (32 * 9) * 2 ^ (32 * 8 + 1) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 8 (by norm_num) 9 hTlt)
    (fun vs hv => ⟨hc.mono (by ext_tac), hPm.mono hv⟩) fun T vs9 e9 hT => ?_
  exact Spec.last (gOutTZ_spec ρ₀ b hT.2.1 (Or.inr hT194))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), hsg.mono (by ext_tac),
      Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2]⟩)
    fun o vs hv h => h

/-! ## The three programs -/

/-- `asinh_in`'s accurate path, from the word `xb` of `x`. -/
def gAsAccZ (DA : ArcAccData) (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "asinh toward zero: asinh|x| = log(u)/2 for u = (|x| + sqrt(x^2 + 1))^2"
    (gCst)
  let a ⇐ Gen.noted "\nDecode x: sign, 2*ea, A (|x| scaled), P2 = 2^(376 - 2*ea) and W = A^2 + P2"
    (gAsW c xb)
  let V ⇐ Gen.noted "\nV = 2*A*(A + sqrt(W)) + P2 ~= u*2^(376 - 2*ea)"
    (gAsV DA c a.2.2.1 a.2.2.2.1 a.2.2.2.2)
  let r ⇐ Gen.noted "\nlog2 of V/2^376: table reduction, then a polynomial kernel"
    (gAsRed D c V)
  let k ⇐ gAsKer D c a.2.1 r.1 r.2.1 r.2.2
  gTailZ c a.1 k

theorem gAsAccZ_spec (ρ₀ : Env Γ₀) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : AsPre DA D w) :
    Spec ρ₀ (gAsAccZ DA D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (asAccIn DA D w))) := by
  obtain ⟨hE, hV0, hV1, hwf, hS21, hT194⟩ := hP
  obtain ⟨hA0, hA1, -, -⟩ := asA_facts w hE
  obtain ⟨-, hP2, -⟩ := asP2_facts w
  have hW1 : 2 ^ 320 ≤ asA w * asA w + asP2 w := by
    have := Nat.mul_le_mul hA0 hA0; rw [← pow_add] at this; omega
  have hW2 : asA w * asA w + asP2 w < 2 ^ 380 := by
    have := Nat.mul_lt_mul'' hA1 hA1; rw [← pow_add] at this; omega
  set V := asV DA w with hVd
  obtain ⟨-, hq2, hj, -⟩ := asRed_spec hV0 hV1
  have hea : asEa w ≤ 1024 := by have := arcE_lt w; unfold asEa; omega
  have hKQ : 2 * asEa w + asQ V + 1024 < 2 ^ 13 := by omega
  set S := asLogV D (2 * asEa w) V with hSd
  unfold gAsAccZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gAsW_spec ρ₀ (c := c) hw hE) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun a vs2 e2 ⟨hsg, hea2, hA, hP2l, hW⟩ => ?_
  refine Spec.gen_step (gAsV_spec ρ₀ (c := c) hDA hW1 hW2 hV1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono hv, hP2l.mono hv, hW.mono hv⟩) fun Vl vs3 e3 hVl => ?_
  refine Spec.gen_step (gAsRed_spec ρ₀ (c := c) hD hV0 hV1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv⟩) fun r vs4 e4 ⟨hq, hjw, hPl⟩ => ?_
  refine Spec.gen_step (gAsKer_spec ρ₀ (c := c) hD hH hKQ hj hwf)
    (fun vs hv => ⟨hc.mono (by ext_tac), hea2.mono (by ext_tac), hq.mono hv, hjw.mono hv, hPl.mono hv⟩)
    fun k vs5 e5 ⟨hS1, hS2⟩ => ?_
  rw [← asLogV_eq, ← hSd] at hS1 hS2
  exact Spec.last (gTailZ_spec ρ₀ (arcS w) hS21 hT194)
    (fun vs hv => ⟨hc.mono (by ext_tac), hsg.mono (by ext_tac), hS1.mono hv, hS2.mono hv⟩)
    fun o vs hv h => h

/-- `acosh_in`'s accurate path, from the word `xb` of `x`. -/
def gAcAccZ (DA : ArcAccData) (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "acosh toward zero: acosh(x) = log(u)/2 for u = (x + sqrt(x^2 - 1))^2"
    (gCst)
  let a ⇐ Gen.noted "\nDecode x: sign, 2*ea, A (x scaled), P2 = 2^(376 - 2*ea) and W = A^2 - P2"
    (gAcCRW c xb)
  let V ⇐ Gen.noted "\nV = 2*A*(A + sqrt(W)) - P2 ~= u*2^(376 - 2*ea)"
    (gAcCRV DA c a.2.2.1 a.2.2.2.1 a.2.2.2.2)
  let r ⇐ Gen.noted "\nlog2 of V/2^376: table reduction, then a polynomial kernel"
    (gAsRed D c V)
  let k ⇐ gAsKer D c a.2.1 r.1 r.2.1 r.2.2
  gTailZ c a.1 k

theorem gAcAccZ_spec (ρ₀ : Env Γ₀) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : AcCRPre DA D w) :
    Spec ρ₀ (gAcAccZ DA D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (acAccIn DA D w))) := by
  obtain ⟨hE, hW1, hW2, hV0, hV1, hwf, hS21, hT194⟩ := hP
  obtain ⟨-, hP2, -⟩ := asP2_facts w
  have hV2 : 2 * asA w * (asA w + asSqrt DA (asA w * asA w - asP2 w)) < 2 ^ 382 := by
    have : acCRV DA w = 2 * asA w * (asA w + asSqrt DA (asA w * asA w - asP2 w)) - asP2 w := rfl
    omega
  set V := acCRV DA w with hVd
  obtain ⟨-, hq2, hj, -⟩ := asRed_spec hV0 hV1
  have hea : asEa w ≤ 1024 := by have := arcE_lt w; unfold asEa; omega
  have hKQ : 2 * asEa w + asQ V + 1024 < 2 ^ 13 := by omega
  set S := asLogV D (2 * asEa w) V with hSd
  unfold gAcAccZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gAcCRW_spec ρ₀ (c := c) hw (by omega)) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun a vs2 e2 ⟨hsg, hea2, hA, hP2l, hW⟩ => ?_
  refine Spec.gen_step (gAcCRV_spec ρ₀ (c := c) hDA hW1 hW2 hV2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono hv, hP2l.mono hv, hW.mono hv⟩) fun Vl vs3 e3 hVl => ?_
  refine Spec.gen_step (gAsRed_spec ρ₀ (c := c) hD hV0 hV1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv⟩) fun r vs4 e4 ⟨hq, hjw, hPl⟩ => ?_
  refine Spec.gen_step (gAsKer_spec ρ₀ (c := c) hD hH hKQ hj hwf)
    (fun vs hv => ⟨hc.mono (by ext_tac), hea2.mono (by ext_tac), hq.mono hv, hjw.mono hv, hPl.mono hv⟩)
    fun k vs5 e5 ⟨hS1, hS2⟩ => ?_
  rw [← asLogV_eq, ← hSd] at hS1 hS2
  exact Spec.last (gTailZ_spec ρ₀ (arcS w) hS21 hT194)
    (fun vs hv => ⟨hc.mono (by ext_tac), hsg.mono (by ext_tac), hS1.mono hv, hS2.mono hv⟩)
    fun o vs hv h => h

/-- `atanh_in`'s accurate path, from the word `xb` of `x`. -/
def gAtAccZ (DA : ArcAccData) (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "atanh toward zero: atanh|x| = log(u)/2 for u = (1 + |x|)/(1 - |x|)"
    (gCst)
  let dc ⇐ Gen.noted "\nDecode x: exponent word, 53-bit mantissa and sign"
    (gDec c xb)
  let v ⇐ Gen.noted "\nK and V with u ~= V/2^(376 - K)"
    (gAtV DA c dc.2.1 dc.2.2.2.1)
  let r ⇐ Gen.noted "\nlog2 of V/2^376: table reduction, then a polynomial kernel"
    (gAsRed D c v.2)
  let k ⇐ gAsKer D c v.1 r.1 r.2.1 r.2.2
  gTailZ c dc.2.2.2.2 k

theorem gAtAccZ_spec (ρ₀ : Env Γ₀) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : AtPre DA D w) :
    Spec ρ₀ (gAtAccZ DA D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (atAccIn DA D w))) := by
  obtain ⟨hE0, hE1, hV0, hV1, hwf, hS21, hT194⟩ := hP
  set V := atCRV DA w with hVd
  obtain ⟨-, hq2, hj, -⟩ := asRed_spec hV0 hV1
  have hK51 : atCRK w ≤ 51 := by
    obtain ⟨-, -, -, -, -, -, -, ht2, -, -, -⟩ := atCR_d_facts hE0 hE1
    unfold atCRK; omega
  have hKQ : atCRK w + asQ V + 1024 < 2 ^ 13 := by omega
  set S := asLogV D (atCRK w) V with hSd
  unfold gAtAccZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun dc vs2 e2 ⟨_, hEw, _, hm, hsg⟩ => ?_
  refine Spec.gen_step (gAtV_spec ρ₀ (c := c) hDA hE0 hE1 hV1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hEw.mono hv, hm.mono hv⟩) fun v vs3 e3 ⟨hK, hVl⟩ => ?_
  refine Spec.gen_step (gAsRed_spec ρ₀ (c := c) hD hV0 hV1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv⟩) fun r vs4 e4 ⟨hq, hjw, hPl⟩ => ?_
  refine Spec.gen_step (gAsKer_spec ρ₀ (c := c) hD hH hKQ hj hwf)
    (fun vs hv => ⟨hc.mono (by ext_tac), hK.mono (by ext_tac), hq.mono hv, hjw.mono hv, hPl.mono hv⟩)
    fun k vs5 e5 ⟨hS1, hS2⟩ => ?_
  rw [← asLogV_eq, ← hSd] at hS1 hS2
  exact Spec.last (gTailZ_spec ρ₀ (arcS w) hS21 hT194)
    (fun vs hv => ⟨hc.mono (by ext_tac), hsg.mono (by ext_tac), hS1.mono hv, hS2.mono hv⟩)
    fun o vs hv h => h

/-! ## As MathriIR -/

/-- A word program on the input word `inp 0`. -/
def gZX (g : ℕ → Gen ℕ) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  g x

/-- A word program as MathriIR, on the word on top of the context: the binary64 of its word. -/
def zIR (g : ℕ → Gen ℕ) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gZX g 0).1 (gZX g 0).2

/-- **A word program as MathriIR**: with the word `W` on top of the context, a program that gives
the word `r < 2^64` from `W` gives the binary64 of `r`. -/
theorem zIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {g : ℕ → Gen ℕ} {Γ : List Ty} (ρ : Env Γ)
    {W : BitVec 64} (hw : ρ.word 0 = W) {r : ℕ} (hlt : r < 2 ^ 64)
    (hg : ∀ xb, Spec ρ (g xb) (fun vs => Has vs xb (ow W.toNat)) (fun o vs => Has vs o (ow r))) :
    (zIR g Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits r := by
  have hS : Spec ρ (gZX g) (fun vs => vs = []) (fun o vs => Has vs o (ow r)) := by
    unfold gZX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (hg xb) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold zIR
  generalize hG : gZX g 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits r) fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

end Mathri.Asinh
