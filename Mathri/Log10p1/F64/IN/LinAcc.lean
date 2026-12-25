/-
The accurate paths of the binary64 `log10p1_in` for `|x| ≥ 2^-26` as straight-line word programs,
printed as cold C functions: those of `log10p1_cr` up to `T'` (`gLgpAccT`, `gLgpNAccT`), then
`log2_in`'s truncating output (`Mathri.Log2.gOutTZ`) in place of `log2`'s rounding one:

* `gLgpAccZ` (`log10p1_accurate_in`, `x ≥ 2^-26`): the word `lgpAccIn D w`, with
  `Mathri.TMD.log10p1InHardLo` at `Mathri.TMD.log10p1InHardX`;
* `gLgpNAccZ` (`log10p1_accurate_neg_in`, `-1 < x ≤ -2^-26`): the word `lgpNAccIn DA D w`.

Each word is a strict truncation of `log10p1 x` (`lgpAccInCall_spec`, `lgpNAccInCall_spec`, axiom
`Mathri.TMD.log10p1_in_tmd`).
-/
module

public import Mathri.Log10p1.F64.CR.LinAcc
public import Mathri.Log10p1.F64.IN.Acc
public import Mathri.Log2.F64.IN.LinOut
public import Mathri.Asinh.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan Mathri.Asinh Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64AccData L64LinOK l64HorOK gOutTZ gOutTZ_spec l64OutTZ
  L64Words L64Inst L64AccOK L64AccOK_spec AccIR64 call_top)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- What the accurate path for `x ≥ 2^-26` of `log10p1_in` promises, on the word of `x`, off the
exact cases. -/
def LgpInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → 0 < val x →
    ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10p1Exact →
    TruncOK (acc (F64.bits64 x)) (l10p1 (val x))

/-- What the accurate path for `-1 < x ≤ -2^-26` of `log10p1_in` promises, on the word of `x`. -/
def LgpNInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → val x < 0 → -1 < val x →
    TruncOK (acc (F64.bits64 x)) (l10p1 (val x))

/-! ## `x ≥ 2^-26` -/

/-- The accurate path for `x ≥ 2^-26`, from the word `xb` of `x`. -/
def gLgpAccZ (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "log10(1 + x) for x >= 2^-26 as in the correctly rounded routine."
    (gLgpAccT D xb)
  let o ⇐ Gen.noted "Truncate toward zero instead of rounding." (gOutTZ r.1.1 r.1.2.1 r.2.1 r.2.2)
  let hx ⇐ Gen.noted "\nOne hard input is listed: return its stored result instead."
    (Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.log10p1InHardX)))
  let dx ⇐ Gen.emit (.xor xb hx)
  let hy ⇐ Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.log10p1InHardLo))
  Gen.emit (.sel dx o hy)

/-- **The accurate path for `x ≥ 2^-26` as a word program**: the word `lgpAccIn D w`. -/
theorem gLgpAccZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData}
    (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LgpPre D w) :
    Spec ρ₀ (gLgpAccZ D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (lgpAccIn D w))) := by
  have hT194 := hP.2.2.2.2.2
  unfold gLgpAccZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gLgpAccT_spec ρ₀ hD hH hw hP) (fun vs hv => hx.mono hv)
    fun r vs9 e9 ⟨hc, hsg, hT⟩ => ?_
  refine Spec.gen_step (gOutTZ_spec ρ₀ (arcS w) hT.2.1 (Or.inr hT194))
    (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, hsg.mono hv,
      Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2]⟩)
    fun o vs10 e10 ho => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.log10p1InHardX) (fun _ _ => rfl)
    fun hxw vs11 e11 hhx => ?_
  refine Spec.emit_step (w := ow w ^^^ BitVec.ofNat 64 Mathri.TMD.log10p1InHardX)
    (fun vs hv => sem_xor (hx.mono (by ext_tac)) (hhx.mono hv)) fun dx vs12 e12 hdx => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.log10p1InHardLo) (fun _ _ => rfl)
    fun hyw vs13 e13 hhy => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (w := ow (lgpAccIn D w))
    (fun _ _ _ => trivial)) (fun vs hv => ⟨?_, trivial⟩) fun o vs hv h => h.1
  rw [sem_sel (hdx.mono (by ext_tac)) (ho.mono (by ext_tac)) (hhy.mono hv)]
  unfold lgpAccIn
  by_cases hh : w = Mathri.TMD.log10p1InHardX
  · have : ow w ^^^ BitVec.ofNat 64 Mathri.TMD.log10p1InHardX = 0 := by rw [hh]; simp
    rw [this, ite_eq_left_of_eq_true _ _ (eq_true hh)]; rfl
  · have : 0 < (ow w ^^^ BitVec.ofNat 64 Mathri.TMD.log10p1InHardX).toNat := by
      rw [Nat.pos_iff_ne_zero]; intro h0
      have h0' : ow w ^^^ BitVec.ofNat 64 Mathri.TMD.log10p1InHardX = 0 :=
        BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [xor_eq_zero64] at h0'
      apply hh
      have := congrArg BitVec.toNat h0'
      rwa [ow_toNat hw, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Mathri.TMD.log10p1InHardX; norm_num)] at this
    rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_right_of_eq_false _ _ (eq_false hh)]

/-! ## `-1 < x ≤ -2^-26` -/

/-- The accurate path for `-1 < x ≤ -2^-26`, from the word `xb` of `x`. -/
def gLgpNAccZ (DA : ArcAccData) (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "log10(1 + x) for x <= -2^-26, truncated toward zero." (gLgpNAccT DA D xb)
  gOutTZ r.1.1 r.1.2.1 r.2.1 r.2.2

/-- **The accurate path for `-1 < x ≤ -2^-26` as a word program.** -/
theorem gLgpNAccZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : LgpNPre DA D w) :
    Spec ρ₀ (gLgpNAccZ DA D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (lgpNAccIn DA D w))) := by
  have hT194 := hP.2.2.2.2.2.2.2.2.2.2
  unfold gLgpNAccZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gLgpNAccT_spec ρ₀ hDA hD hH hw hP) (fun vs hv => hx.mono hv)
    fun r vs9 e9 ⟨hc, hsg, hT⟩ => ?_
  exact Spec.last (gOutTZ_spec ρ₀ (arcS w) hT.2.1 (Or.inr hT194))
    (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, hsg.mono hv,
      Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2]⟩)
    fun o vs hv h => h

/-! ## As MathriIR -/

set_option compiler.extract_closed false in
/-- The accurate path for `x ≥ 2^-26` as the cold C function `log10p1_accurate_in`. -/
def lgpAccInCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate_in" .cold (zIR (gLgpAccZ D) [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lgpAccInCall` computes, as a function of the word. -/
def lgpAccInF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lgpAccInCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgpAccInCall_ir (D : L64AccData) : AccIR64 (lgpAccInCall D) (lgpAccInF D) := by
  intro Γ ρ w
  rw [lgpAccInF, lgpAccInCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `x ≥ 2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log10p1_in_tmd`), for checked data. -/
theorem lgpAccInCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) : LgpInAccSpec (lgpAccInF D) := by
  intro x hx hlo hpos hex
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  obtain ⟨hlt, htr⟩ := lgpAccIn_spec hI hD hx hlo hpos hex
  have hE : lgpAccInF D (F64.bits64 x) =
      ExecFloat.Binary.ofNatBits (lgpAccIn D (F64.bits64 x).toNat) := by
    rw [lgpAccInF, lgpAccInCall, call_top]
    exact zIR_eval _ _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact hlt)
      fun xb => gLgpAccZ_spec _ hL hH (BitVec.isLt _)
        (by rw [sp64_bits]; exact lgpPre_of hI hD hx hlo hpos)
  rw [hE, sp64_bits]
  exact htr

set_option compiler.extract_closed false in
/-- The accurate path for `-1 < x ≤ -2^-26` as the cold C function `log10p1_accurate_neg_in`. -/
def lgpNAccInCall (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate_neg_in" .cold
    (zIR (gLgpNAccZ DA D) [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lgpNAccInCall` computes, as a function of the word. -/
def lgpNAccInF (DA : ArcAccData) (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lgpNAccInCall DA D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgpNAccInCall_ir (DA : ArcAccData) (D : L64AccData) :
    AccIR64 (lgpNAccInCall DA D) (lgpNAccInF DA D) := by
  intro Γ ρ w
  rw [lgpNAccInF, lgpNAccInCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `-1 < x ≤ -2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log10p1_in_tmd`), for checked data. -/
theorem lgpNAccInCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) {DA : ArcAccData} (hDA : ArcAccInst DA)
    (hDL : ArcLinOK DA = true) : LgpNInAccSpec (lgpNAccInF DA D) := by
  intro x hx hlo hneg h1
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  obtain ⟨hlt, htr⟩ := lgpNAccIn_spec hI hD hDA hx hlo hneg h1
  have hE : lgpNAccInF DA D (F64.bits64 x) =
      ExecFloat.Binary.ofNatBits (lgpNAccIn DA D (F64.bits64 x).toNat) := by
    rw [lgpNAccInF, lgpNAccInCall, call_top]
    exact zIR_eval _ _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact hlt)
      fun xb => gLgpNAccZ_spec _ hDL hL hH (BitVec.isLt _)
        (by rw [sp64_bits]; exact lgpNPre_of hI hD hDA hx hlo hneg h1)
  rw [hE, sp64_bits]
  exact htr

end Mathri.Log10p1
