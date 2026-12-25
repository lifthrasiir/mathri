/-
The accurate path of the correctly rounded binary64 `log10` as one straight-line word program
(`gLgAcc`): from the word `W` that `cr` passes it, the word `lgAcc D W`. As `log`'s
(`Mathri.Log.F64.CR.LinAcc`), it runs the reduction, the kernel and the sign and magnitude of the
binary64 `log2` (`gRed`, `gKer`, `gDiff`), the product of `T` by the 8 limbs of
`C = ⌊log10 2·2^256⌋` (`mulLimbs`), of which it drops the 8 low limbs, and the output (`gOutT`);
then it selects `Mathri.TMD.log10HardY` when `W` is `Mathri.TMD.log10HardX`. It is printed as the cold C function `log10_accurate` (`lgAccCall`). With the data
checked, it keeps the promise of the accurate path (`lgAccCall_spec`).
-/
module

public import Mathri.IR.LinInline
public import Mathri.Log10.F64.CR.Acc
public import Mathri.Log10.F64.CR.Spec
public import Mathri.Log2.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Log2 FloatLib.Floats

set_option maxRecDepth 20000

/-- The accurate path, from the word `xb` of `W`. -/
def gLgAcc (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate log10 in fixed point: reduce the argument of the word w." (gRed xb)
  let k ⇐ Gen.noted "Kernel: log2 as a difference of two sums." (gKer D r.1 r.2.1 r.2.2)
  let d ⇐ Gen.noted "Magnitude and sign of the difference." (gDiff k.2.2.1 k.2.2.2 k.1 k.2.1)
  let C ⇐ Gen.noted
    "\nTimes log10(2) = floor(log10(2) * 2^256) / 2^256; the 8 low limbs are dropped."
    (constLimbs Mathri.Log10.lg2N256 8)
  let P ⇐ mulLimbs k.2.2.1 d.2 C
  let o ⇐ Gen.noted "Round to binary64." (gOutT k.2.2.1 k.2.2.2 d.1 (P.drop 8))
  let hx ⇐ Gen.noted "\nOne hard input is listed: return its stored result instead."
    (Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.log10HardX)))
  let dx ⇐ Gen.emit (.xor xb hx)
  let hy ⇐ Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.log10HardY))
  Gen.emit (.sel dx o hy)

private theorem xor_eq_zero64 {x y : BitVec 64} : x ^^^ y = 0 ↔ x = y :=
  ⟨fun h => by
    have : x = (x ^^^ y) ^^^ y := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [this, h]; simp, fun h => by rw [h, BitVec.xor_self]; rfl⟩

/-- What the word program needs of `W`: `|w|·2^128 ≤ 2^120`, and `T' = 0` or `T' ≥ 2^194`. -/
def LgPre (D : L64AccData) (W : ℕ) : Prop :=
  (l64W ((l64AccRed W).2.2 * D.Rn.getD (l64AccRed W).2.1 0)).1 ≤ 2 ^ 120 ∧
    (lgT (l64AccKer D W).1 (l64AccKer D W).2 = 0 ∨ 2 ^ 194 ≤ lgT (l64AccKer D W).1 (l64AccKer D W).2)

theorem lg2N256_lt : Mathri.Log10.lg2N256 < 2 ^ (32 * 8) := by unfold Mathri.Log10.lg2N256; norm_num

/-- **The accurate path as a word program.** -/
private theorem gLgAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {xb Wn : ℕ} (hW : Wn < 2 ^ 64) (hP : LgPre D Wn) :
    Spec ρ₀ (gLgAcc D xb) (fun vs => Has vs xb (ow Wn))
      (fun o vs => Has vs o (ow (lgAcc D Wn)) ∧ lgAcc D Wn < 2 ^ 64) := by
  obtain ⟨ha, hT⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  rw [l64AccKer_S] at hT
  set S := l64S D (l64AccRed Wn).1 (l64AccRed Wn).2.1 (l64AccRed Wn).2.2 with hS
  have hA : lgAccM D Wn = l64OutT (lgT S.1 S.2) (decide (S.1 < S.2)) := rfl
  unfold gLgAcc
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
  refine Spec.gen_step (constLimbs_spec ρ₀ Mathri.Log10.lg2N256 8) (fun _ _ => trivial)
    fun C vs4 e4 ⟨hC1, hC2, hC3⟩ => ?_
  rw [Nat.mod_eq_of_lt lg2N256_lt] at hC3
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := k.2.2.1) d.2 C (by rw [hd3, hC2]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hd2 (by ext_tac), Limbs.mono hC1 hv⟩)
    fun P vs5 e5 ⟨hP1, hP2, hP3⟩ => ?_
  rw [lval_mono hd2 (by ext_tac), hd4, lval_mono hC1 e5, hC3] at hP3
  have hPl : (P.drop 8).length = 9 := by simp [hP2, hd3, hC2]
  have hPv : lval vs5 (P.drop 8) = lgT S.1 S.2 := by
    rw [lval_drop hP1, hP3]; rfl
  have hTlt : lgT S.1 S.2 < 2 ^ (32 * 9) := by
    have := lval_lt (Limbs.drop hP1 8); rwa [hPl, hPv] at this
  refine Spec.gen_step (gOutT_spec ρ₀ (decide (S.1 < S.2)) hPl hT)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hd1.mono (by ext_tac),
      Limbs.mono (Limbs.drop hP1 8) hv, by rw [lval_mono (Limbs.drop hP1 8) hv, hPv]⟩)
    fun o vs6 e6 ho => ?_
  have hlt := l64OutT_lt hTlt hT (decide (S.1 < S.2))
  rw [← hA] at ho hlt
  -- the exception
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.log10HardX) (fun _ _ => rfl)
    fun hxw vs7 e7 hhx => ?_
  refine Spec.emit_step (w := ow Wn ^^^ BitVec.ofNat 64 Mathri.TMD.log10HardX)
    (fun vs hv => sem_xor (hx.mono (by ext_tac)) (hhx.mono hv)) fun dx vs8 e8 hdx => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.log10HardY) (fun _ _ => rfl)
    fun hyw vs9 e9 hhy => ?_
  have hL : lgAcc D Wn < 2 ^ 64 := by
    unfold lgAcc; split_ifs
    · unfold Mathri.TMD.log10HardY; norm_num
    · exact hlt
  refine Spec.last (Spec.emit (F := fun _ => lgAcc D Wn < 2 ^ 64) (w := ow (lgAcc D Wn))
    (fun _ _ _ => hL)) (fun vs hv => ⟨?_, hL⟩) fun o vs hv h => ⟨h.1, h.2⟩
  rw [sem_sel (hdx.mono (by ext_tac)) (ho.mono (by ext_tac)) (hhy.mono hv)]
  unfold lgAcc
  by_cases hh : Wn = Mathri.TMD.log10HardX
  · have : ow Wn ^^^ BitVec.ofNat 64 Mathri.TMD.log10HardX = 0 := by rw [hh]; simp
    rw [this, ite_eq_left hh]; rfl
  · have : 0 < (ow Wn ^^^ BitVec.ofNat 64 Mathri.TMD.log10HardX).toNat := by
      rw [Nat.pos_iff_ne_zero]; intro h0
      have h0' : ow Wn ^^^ BitVec.ofNat 64 Mathri.TMD.log10HardX = 0 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [xor_eq_zero64] at h0'
      apply hh
      have := congrArg BitVec.toNat h0'
      rwa [ow_toNat hW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Mathri.TMD.log10HardX; norm_num)] at this
    rw [ite_eq_left this, ite_eq_right hh]

/-- The accurate path on the input word `inp 0`. -/
def gLgAccX (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gLgAcc D x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def lgAccIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gLgAccX D 0).1 (gLgAccX D 0).2

/-- **The accurate path in MathriIR**: with a word `W` on top of the context that meets `LgPre`,
the chain evaluates to the binary64 of word `lgAcc D W`. -/
private theorem lgAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W)
    (hP : LgPre D W.toNat) :
    (lgAccIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lgAcc D W.toNat) := by
  have hS : Spec ρ (gLgAccX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lgAcc D W.toNat)) ∧ lgAcc D W.toNat < 2 ^ 64) := by
    unfold gLgAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gLgAcc_spec ρ hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold lgAccIR
  generalize hG : gLgAccX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lgAcc D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path as the cold C function `log10_accurate`, on the word on top of the context. -/
def lgAccCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["w"]) "log10_accurate" .cold (lgAccIR D [.u64])
    (.tcons (v# 0) .tnil)

/-- What `lgAccCall` computes, as a function of the word. -/
def lgAccF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lgAccCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgAccCall_ir (D : L64AccData) : AccIR64 (lgAccCall D) (lgAccF D) := by
  intro Γ ρ w
  simp only [lgAccF, lgAccCall, call_top]

private theorem lgAccF_eq {D : L64AccData} (hD : L64LinOK D = true) (hH : l64HorOK D.C = true)
    {w : BitVec 64} (hP : LgPre D w.toNat) :
    lgAccF D w = ExecFloat.Binary.ofNatBits (lgAcc D w.toNat) := by
  rw [lgAccF, lgAccCall, call_top]
  exact lgAccIR_eval _ hD hH _ (word_cons_zero .nil w) hP

/-- **The accurate path as a program keeps its promise** (axiom `Mathri.TMD.log10_tmd`), for checked
data. -/
theorem lgAccCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) : LgAccSpec (lgAccF D) := by
  intro x hx hpos
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2).toNat =
    l64AccW x := rfl
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  rw [lgAccF_eq hL hH (by
    rw [hw]; exact ⟨(l64AccKer_err hI hD hx hpos).1, lgAccLin_pre hI hD hx hpos⟩), hw]
  exact lgAcc_spec hI hD hx hpos

end Mathri.Log10
