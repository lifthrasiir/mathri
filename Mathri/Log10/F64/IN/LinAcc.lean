/-
The accurate path of the binary64 `log10_in` as one straight-line word program (`gLgAccIn`):
`cr`'s (`Mathri.Log10.gLgAcc`) with `log2_in`'s truncating output (`Mathri.Log2.gOutTZ`), and the
exception `Mathri.TMD.log10InHardX` selected last, printed as the cold C function
`log10_accurate_in` (`lgAccInCall`). On every word `log10_in` passes it, it gives the word
`lgAccIn D W`, whose ends enclose `log10 x` (`lgAccInCall_spec`).
-/
module

public import Mathri.Log10.F64.CR.LinAcc
public import Mathri.Log10.F64.IN.AccOut
public import Mathri.Log2.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Log2 FloatLib.Floats

set_option maxRecDepth 20000

/-- The accurate path of `log10_in`, from the word `xb` of `W`. -/
def gLgAccIn (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate log10 in fixed point: reduce the argument of the word w." (gRed xb)
  let k ⇐ Gen.noted "Kernel: log2 as a difference of two sums." (gKer D r.1 r.2.1 r.2.2)
  let d ⇐ Gen.noted "Magnitude and sign of the difference." (gDiff k.2.2.1 k.2.2.2 k.1 k.2.1)
  let C ⇐ Gen.noted
    "\nTimes log10(2) = floor(log10(2) * 2^256) / 2^256; the 8 low limbs are dropped."
    (constLimbs Mathri.Log10.lg2N256 8)
  let P ⇐ mulLimbs k.2.2.1 d.2 C
  let o ⇐ Gen.noted "Truncate toward zero to binary64." (gOutTZ k.2.2.1 k.2.2.2 d.1 (P.drop 8))
  let hx ⇐ Gen.noted "\nOne hard input is listed: return its stored result instead."
    (Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.log10InHardX)))
  let dx ⇐ Gen.emit (.xor xb hx)
  let hy ⇐ Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.log10InHardLo))
  Gen.emit (.sel dx o hy)

private theorem xor_eq_zero64 {x y : BitVec 64} : x ^^^ y = 0 ↔ x = y :=
  ⟨fun h => by
    have : x = (x ^^^ y) ^^^ y := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [this, h]; simp, fun h => by rw [h, BitVec.xor_self]; rfl⟩

/-- **The accurate path of `log10_in` as a word program.** -/
private theorem gLgAccIn_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {xb Wn : ℕ} (hW : Wn < 2 ^ 64) (hP : LgPre D Wn) :
    Spec ρ₀ (gLgAccIn D xb) (fun vs => Has vs xb (ow Wn))
      (fun o vs => Has vs o (ow (lgAccIn D Wn))) := by
  obtain ⟨ha, hT⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  rw [l64AccKer_S] at hT
  set S := l64S D (l64AccRed Wn).1 (l64AccRed Wn).2.1 (l64AccRed Wn).2.2 with hS
  have hA : lgAccInM D Wn = l64OutTZ (lgT S.1 S.2) (decide (S.1 < S.2)) := rfl
  unfold gLgAccIn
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
  refine Spec.gen_step (gOutTZ_spec ρ₀ (decide (S.1 < S.2)) hPl hT)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hd1.mono (by ext_tac),
      Limbs.mono (Limbs.drop hP1 8) hv, by rw [lval_mono (Limbs.drop hP1 8) hv, hPv]⟩)
    fun o vs6 e6 ho => ?_
  rw [← hA] at ho
  -- the exception
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.log10InHardX) (fun _ _ => rfl)
    fun hxw vs7 e7 hhx => ?_
  refine Spec.emit_step (w := ow Wn ^^^ BitVec.ofNat 64 Mathri.TMD.log10InHardX)
    (fun vs hv => sem_xor (hx.mono (by ext_tac)) (hhx.mono hv)) fun dx vs8 e8 hdx => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.log10InHardLo) (fun _ _ => rfl)
    fun hyw vs9 e9 hhy => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (w := ow (lgAccIn D Wn))
    (fun _ _ _ => trivial)) (fun vs hv => ⟨?_, trivial⟩) fun o vs hv h => h.1
  rw [sem_sel (hdx.mono (by ext_tac)) (ho.mono (by ext_tac)) (hhy.mono hv)]
  unfold lgAccIn
  by_cases hh : Wn = Mathri.TMD.log10InHardX
  · have : ow Wn ^^^ BitVec.ofNat 64 Mathri.TMD.log10InHardX = 0 := by rw [hh]; simp
    rw [this, ite_eq_left hh]; rfl
  · have : 0 < (ow Wn ^^^ BitVec.ofNat 64 Mathri.TMD.log10InHardX).toNat := by
      rw [Nat.pos_iff_ne_zero]; intro h0
      have h0' : ow Wn ^^^ BitVec.ofNat 64 Mathri.TMD.log10InHardX = 0 :=
        BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [xor_eq_zero64] at h0'
      apply hh
      have := congrArg BitVec.toNat h0'
      rwa [ow_toNat hW, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Mathri.TMD.log10InHardX; norm_num)] at this
    rw [ite_eq_left this, ite_eq_right hh]

/-- The accurate path of `log10_in` on the input word `inp 0`. -/
def gLgAccInX (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gLgAccIn D x

/-- The accurate path of `log10_in` as MathriIR, on the word on top of the context. -/
def lgAccInIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gLgAccInX D 0).1 (gLgAccInX D 0).2

private theorem lgAccInIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData}
    (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64}
    (hw : ρ.word 0 = W) (hP : LgPre D W.toNat) (hlt : lgAccIn D W.toNat < 2 ^ 64) :
    (lgAccInIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lgAccIn D W.toNat) := by
  have hS : Spec ρ (gLgAccInX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lgAccIn D W.toNat))) := by
    unfold gLgAccInX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gLgAccIn_spec ρ hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold lgAccInIR
  generalize hG : gLgAccInX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lgAccIn D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path of `log10_in` as the cold C function `log10_accurate_in`. -/
def lgAccInCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["w"]) "log10_accurate_in" .cold (lgAccInIR D [.u64])
    (.tcons (v# 0) .tnil)

/-- What `lgAccInCall` computes, as a function of the word. -/
def lgAccInF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lgAccInCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgAccInCall_ir (D : L64AccData) : AccIR64 (lgAccInCall D) (lgAccInF D) := by
  intro Γ ρ w
  simp only [lgAccInF, lgAccInCall, call_top]

/-- **The accurate path of `log10_in` as a program encloses `log10 x`** (axiom
`Mathri.TMD.log10_in_tmd`), for checked data, off the powers of ten. -/
theorem lgAccInCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (htmd : Mathri.TMD.Log10InTMD)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h1 : ExecFloat.Binary.toNatBits x ∉ Mathri.Log10.log10Pow) :
    Fin64 (lgAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) ∧
      Encl (endsSF (lgAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (lgAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).1
        (endsSF (lgAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (lgAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).2
        (Real.logb 10 (val x)) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2).toNat =
    l64AccW x := rfl
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  obtain ⟨hlt, hf, he⟩ := lgAccIn_encl hI hD htmd hx hpos h1
  have hF : lgAccInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2) =
      ExecFloat.Binary.ofNatBits (lgAccIn D (l64AccW x)) := by
    rw [lgAccInF, lgAccInCall, call_top]
    rw [lgAccInIR_eval _ hL hH _ (word_cons_zero .nil _)
      (by rw [hw]; exact ⟨(l64AccKer_err hI hD hx hpos).1, lgAccLin_pre hI hD hx hpos⟩)
      (by rw [hw]; exact hlt), hw]
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (lgAccIn D (l64AccW x)) : Binary64) =
      lgAccIn D (l64AccW x) := ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact hlt)
  rw [hF, hb]
  exact ⟨hf, he⟩

end Mathri.Log10
