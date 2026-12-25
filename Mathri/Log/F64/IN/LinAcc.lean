/-
The accurate path of the binary64 `log_in` as one straight-line word program (`gLnAccIn`): `cr`'s
(`Mathri.Log.gLnAcc`) with `log2_in`'s truncating output (`Mathri.Log2.gOutTZ`), printed as the
cold C function `log_accurate_in` (`lnAccInCall`). On every word `log_in` passes it, it gives the
word `lnAccIn D W`, whose ends enclose `log x` (`lnAccInCall_spec`).
-/
module

public import Mathri.Log.F64.CR.LinAcc
public import Mathri.Log.F64.IN.AccOut
public import Mathri.Log2.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Log2 FloatLib.Floats

set_option maxRecDepth 20000

/-- The accurate path of `log_in`, from the word `xb` of `W`. -/
def gLnAccIn (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate path of ln x in multi-word integer" <|
    Gen.noted "arithmetic, on W: the bits of x" <|
    Gen.noted "(of x * 2^52 with the sign bit set, for a" <|
    Gen.noted "subnormal x). Table reduction first." <|
    gRed xb
  let k ⇐ Gen.noted "\nKernel: two fixed-point sums whose difference is log2(x)" <|
    gKer D r.1 r.2.1 r.2.2
  let d ⇐ Gen.noted "|difference| and its sign" <|
    gDiff k.2.2.1 k.2.2.2 k.1 k.2.1
  let C ⇐ Gen.noted "\nnatural log: times ln 2 as a 256-bit fraction," <|
    Gen.noted "dropping 8 limbs. Truncate toward zero." <|
    constLimbs Mathri.Real.ln2N256 8
  let P ⇐ mulLimbs k.2.2.1 d.2 C
  gOutTZ k.2.2.1 k.2.2.2 d.1 (P.drop 8)

/-- **The accurate path of `log_in` as a word program.** -/
private theorem gLnAccIn_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {xb Wn : ℕ} (hW : Wn < 2 ^ 64) (hP : LnPre D Wn) :
    Spec ρ₀ (gLnAccIn D xb) (fun vs => Has vs xb (ow Wn))
      (fun o vs => Has vs o (ow (lnAccIn D Wn))) := by
  obtain ⟨ha, hT⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  rw [l64AccKer_S] at hT
  set S := l64S D (l64AccRed Wn).1 (l64AccRed Wn).2.1 (l64AccRed Wn).2.2 with hS
  have hA : lnAccIn D Wn = l64OutTZ (lnT S.1 S.2) (decide (S.1 < S.2)) := rfl
  rw [hA]
  unfold gLnAccIn
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW) (fun vs hv => hx.mono hv) fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hH hK hJ hZ ha)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) (S1v := S.1) (S2v := S.2)
      hk2 hk5)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hk1 hv, by rw [lval_mono hk1 hv, hk3],
      Limbs.mono hk4 hv, by rw [lval_mono hk4 hv, hk6]⟩)
    fun d vs3 e3 ⟨hd1, hd2, hd3, hd4⟩ => ?_
  refine Spec.gen_step (constLimbs_spec ρ₀ Mathri.Real.ln2N256 8) (fun _ _ => trivial)
    fun C vs4 e4 ⟨hC1, hC2, hC3⟩ => ?_
  rw [Nat.mod_eq_of_lt ln2N256_lt] at hC3
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := k.2.2.1) d.2 C (by rw [hd3, hC2]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hd2 (by ext_tac), Limbs.mono hC1 hv⟩)
    fun P vs5 e5 ⟨hP1, hP2, hP3⟩ => ?_
  rw [lval_mono hd2 (by ext_tac), hd4, lval_mono hC1 e5, hC3] at hP3
  have hPl : (P.drop 8).length = 9 := by simp [hP2, hd3, hC2]
  have hPv : lval vs5 (P.drop 8) = lnT S.1 S.2 := by
    rw [lval_drop hP1, hP3]; rfl
  exact Spec.last (gOutTZ_spec ρ₀ (decide (S.1 < S.2)) hPl hT)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hd1.mono (by ext_tac),
      Limbs.mono (Limbs.drop hP1 8) hv, by rw [lval_mono (Limbs.drop hP1 8) hv, hPv]⟩)
    fun o vs hv h => h

/-- The accurate path of `log_in` on the input word `inp 0`. -/
def gLnAccInX (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gLnAccIn D x

/-- The accurate path of `log_in` as MathriIR, on the word on top of the context. -/
def lnAccInIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gLnAccInX D 0).1 (gLnAccInX D 0).2

private theorem lnAccInIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W)
    (hP : LnPre D W.toNat) (hlt : lnAccIn D W.toNat < 2 ^ 64) :
    (lnAccInIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lnAccIn D W.toNat) := by
  have hS : Spec ρ (gLnAccInX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lnAccIn D W.toNat))) := by
    unfold gLnAccInX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gLnAccIn_spec ρ hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold lnAccInIR
  generalize hG : gLnAccInX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lnAccIn D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path of `log_in` as the cold C function `log_accurate_in`. -/
def lnAccInCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["w"]) "log_accurate_in" .cold
    (lnAccInIR D [.u64]) (.tcons (v# 0) .tnil)

/-- What `lnAccInCall` computes, as a function of the word. -/
def lnAccInF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lnAccInCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lnAccInCall_ir (D : L64AccData) : AccIR64 (lnAccInCall D) (lnAccInF D) := by
  intro Γ ρ w
  simp only [lnAccInF, lnAccInCall, call_top]

/-- **The accurate path of `log_in` as a program encloses `log x`** (axiom
`Mathri.TMD.log_in_tmd`), for checked data, off `x = 1`. -/
theorem lnAccInCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (htmd : Mathri.TMD.LogInTMD) {x : Binary64}
    (hx : Fin64 x) (hpos : 0 < val x) (h1 : val x ≠ 1) :
    Fin64 (lnAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) ∧
      Encl (endsSF (lnAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (lnAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).1
        (endsSF (lnAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (lnAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).2
        (Real.log (val x)) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2).toNat =
    l64AccW x := rfl
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  obtain ⟨hlt, hf, he⟩ := lnAccIn_encl hI hD htmd hx hpos h1
  have hF : lnAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2) =
      ExecFloat.Binary.ofNatBits (lnAccIn D (l64AccW x)) := by
    rw [lnAccInF, lnAccInCall, call_top]
    rw [lnAccInIR_eval _ hL hH _ (word_cons_zero .nil _)
      (by rw [hw]; exact ⟨(l64AccLin_pre hI hD hx hpos).1, lnAccLin_pre hI hD hx hpos⟩)
      (by rw [hw]; exact hlt), hw]
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (lnAccIn D (l64AccW x)) : Binary64) =
      lnAccIn D (l64AccW x) := ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact hlt)
  rw [hF, hb]
  exact ⟨hf, he⟩

end Mathri.Log
