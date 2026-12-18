/-
**The correctly rounded binary64 `tanh` rounds right** (`Mathri.Sinh.tanhCRFn64_spec`), with the
axiom `Mathri.TMD.tanh_tmd`.

The shell is `p0`'s (`Mathri.Sinh.tanhG`, `Mathri.Atan.fk_odd_cr` for the sign): below `2^-27`, `x`
is `RN(tanh x)` (`Mathri.Sinh.thCR_tiny`); below `1/8` the polynomial fast path
(`Mathri.Sinh.thPolyCR_spec`), below `0x40330fc1931f09ca` the exp fast path
(`Mathri.Sinh.thExpCR_spec`), either rounding right or calling the accurate path, which rounds right
(`Mathri.Sinh.thAccPoly_spec`, `Mathri.Sinh.thAccExp_spec`); from there up `±1`
(`Mathri.Sinh.thCR_one`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.CR.TanhAccSpec
public import Mathri.Sinh.F64.CR.TanhFn
public import Mathri.Sinh.F64.TanhSpec
import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.Sinh.F64.CR.TanhTiny

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (ArcAccData ArcAccInst ArcLinOK)

set_option exponentiation.threshold 2000

/-- What the polynomial branch needs of its fast path: the accurate path on the word of `a`, or
`RN(tanh a)`, on `2^-27 ≤ a < 1/8`. -/
def ThPolyCRGood (pf : (BitVec 64 → Binary64) → Binary64 → Binary64) : Prop :=
  ∀ (acc : BitVec 64 → Binary64) (a : Binary64), Fin64 a → 1 / 2 ^ 27 ≤ val a → val a < 1 / 8 →
    pf acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ∨
      (Fin64 (pf acc a) ∧ val (pf acc a) = Model.roundAt fmt (Real.tanh (val a)))

/-- The polynomial branch, around any such fast path. -/
private theorem thCR_poly_brK {pf : (BitVec 64 → Binary64) → Binary64 → Binary64}
    (hp : ThPolyCRGood pf) {I : ℕ} (EA : A64Data) {D : ArcAccData} (hA : ArcAccInst D)
    (hAL : ArcLinOK D = true) {x : Binary64} (hx : Fin64 x)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000) :
    Fin64 (F64.a64Sgn (pf (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) ∧
      val (F64.a64Sgn (pf (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) =
        Model.roundAt fmt (Real.tanh (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, -, va, -⟩ := F64.sp64_abs hx hn
  rw [F64.sp64_absW] at fa va
  have h0 : 1 / 2 ^ 27 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
    rw [va, ← th_wa_tiny]; exact F64.sp64_le (by norm_num) (by omega)
  have h1' : val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) < 1 / 8 := by
    rw [va, ← th_wa_poly]; exact F64.sp64_lt hn h1
  have hm : Fin64 (pf (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) ∧
      val (pf (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) =
        Model.roundAt fmt (Real.tanh (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)))) := by
    rcases hp (thAccF I EA D) _ fa h0 h1' with h | h
    · rw [h]; exact thAccPoly_spec EA hA hAL fa h0 h1'
    · exact h
  rw [va] at hm
  exact Atan.fk_odd_cr Real.tanh_neg hx hn hm.1 hm.2

/-- The polynomial branch. -/
private theorem thCR_poly_br {I : ℕ} (EA : A64Data) {D : ArcAccData} (hA : ArcAccInst D)
    (hAL : ArcLinOK D = true) {x : Binary64} (hx : Fin64 x)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000) :
    Fin64 (F64.a64Sgn (thPolyCRF (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) ∧
      val (F64.a64Sgn (thPolyCRF (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) =
        Model.roundAt fmt (Real.tanh (val x)) :=
  thCR_poly_brK (fun _ _ fa h0 h1 => thPolyCR_spec fa h0 h1) EA hA hAL hx h1 h2

/-- The exp branch, around any kernel and quotient. -/
private theorem thCR_exp_brK {ker : Ker64} {dv : (BitVec 64 → Binary64) → BitVec 64 → Binary64 →
    Binary64 → Binary64 → Binary64 → Binary64} (hK : ChKerGood ker) (hdv : ThDivCRGood dv) {I : ℕ} (hI : AE64Inst I)
    {EA : A64Data} (hD : A64DataOK EA = true) (hL : A64LinOK EA = true) {D : ArcAccData}
    (hA : ArcAccInst D) (hAL : ArcLinOK D = true) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca) :
    Fin64 (F64.a64Sgn (thExpCRK ker dv (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) ∧
      val (F64.a64Sgn (thExpCRK ker dv (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) =
        Model.roundAt fmt (Real.tanh (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, ta, va, -⟩ := F64.sp64_abs hx hn
  rw [F64.sp64_absW] at fa ta va
  have hlo : 1 / 8 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
    rw [va, ← th_wa_poly]; exact F64.sp64_le (by norm_num) (by omega)
  have hhi : val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) ≤ 20 := by
    have := F64.sp64_lt hn h3
    rw [th_wa_one] at this; rw [va]; exact le_of_lt (lt_of_lt_of_le this (by norm_num))
  have aa : |val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))| ≤ 2 ^ 60 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hlo)]; exact le_trans hhi (by norm_num)
  obtain ⟨fm, vm⟩ := th_m fa aa
  have kp := hK _ fm (by rw [vm]; exact (th_kb hlo hhi).1) (by rw [vm]; exact (th_kb hlo hhi).2)
  rw [vm] at kp
  have hm : Fin64 (thExpCRK ker dv (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) ∧
      val (thExpCRK ker dv (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) =
        Model.roundAt fmt (Real.tanh (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)))) := by
    rcases thExpCRK_spec hdv hlo hhi kp with h | h
    · rw [h]; exact thAccExp_spec hI hD hL hA hAL fa hlo hhi (by rw [ta]; exact h3)
    · exact h
  rw [va] at hm
  exact Atan.fk_odd_cr Real.tanh_neg hx hn hm.1 hm.2

/-- The exp branch. -/
private theorem thCR_exp_br {E : E64eWords} (hK : ChKerGood (efKer64F E)) {I : ℕ} (hI : AE64Inst I)
    {EA : A64Data} (hD : A64DataOK EA = true) (hL : A64LinOK EA = true) {D : ArcAccData}
    (hA : ArcAccInst D) (hAL : ArcLinOK D = true) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca) :
    Fin64 (F64.a64Sgn (thExpCRF E (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) ∧
      val (F64.a64Sgn (thExpCRF E (thAccF I EA D) (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) =
        Model.roundAt fmt (Real.tanh (val x)) := by
  rw [thExpCRF_eq]
  exact thCR_exp_brK hK thDivCRF_good hI hD hL hA hAL hx h1 h3

/-- The branch of `±1`. -/
private theorem thCR_one_br {x : Binary64} (hx : Fin64 x)
    (h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca) :
    Fin64 (F64.a64Sgn (d64 wOne64) x) ∧
      val (F64.a64Sgn (d64 wOne64) x) = Model.roundAt fmt (Real.tanh (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨f1, v1⟩ := th_one64
  refine Atan.fk_odd_cr Real.tanh_neg hx hn f1 ?_
  rw [v1, thCR_one]
  have := F64.sp64_le (by norm_num) (not_lt.1 h3)
  rw [th_wa_one] at this; exact this

set_option maxRecDepth 100000 in
/-- **The model rounds right**, around any polynomial fast path, kernel and quotient. -/
theorem tanhCRK_spec {pf : (BitVec 64 → Binary64) → Binary64 → Binary64} {ker : Ker64}
    {dv : (BitVec 64 → Binary64) → BitVec 64 → Binary64 → Binary64 → Binary64 → Binary64 →
      Binary64} (hp : ThPolyCRGood pf) (hK : ChKerGood ker) (hdv : ThDivCRGood dv) {I : ℕ} (hI : AE64Inst I)
    {EA : A64Data} (hD : A64DataOK EA = true) (hL : A64LinOK EA = true) {D : ArcAccData}
    (hA : ArcAccInst D) (hAL : ArcLinOK D = true) :
    TanhSpec64CR (tanhG (pf (thAccF I EA D)) (thExpCRK ker dv (thAccF I EA D))) := by
  refine ⟨fun x hx => ?_, tanhG_ends _ _⟩
  unfold tanhG
  rw [F64.sp64_absW]
  simp only [wTinyTh64, wPolyTh64, wOneTh64]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000
    · simp only [h2, ↓reduceIte]
      have := F64.sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h2
      rw [th_wa_tiny, max_eq_left (by norm_num)] at this
      exact ⟨hx, (thCR_tiny hx this).symm⟩
    · simp only [h2, ↓reduceIte]
      exact thCR_poly_brK hp EA hA hAL hx h1 h2
  · simp only [h1, ↓reduceIte]
    by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca
    · simp only [h3, ↓reduceIte]
      exact thCR_exp_brK hK hdv hI hD hL hA hAL hx h1 h3
    · have h4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000001 := by
        have := F64.sp64_fin_lt hx; omega
      simp only [h3, h4, ↓reduceIte]
      exact thCR_one_br hx h3

set_option maxRecDepth 100000 in
/-- **The model rounds right.** -/
private theorem tanhCRF64_spec {E : E64eWords} (hK : ChKerGood (efKer64F E)) {I : ℕ} (hI : AE64Inst I)
    {EA : A64Data} (hD : A64DataOK EA = true) (hL : A64LinOK EA = true) {D : ArcAccData}
    (hA : ArcAccInst D) (hAL : ArcLinOK D = true) :
    TanhSpec64CR (tanhG (thPolyCRF (thAccF I EA D)) (thExpCRF E (thAccF I EA D))) := by
  rw [thExpCRF_eq]
  exact tanhCRK_spec (fun _ _ fa h0 h1 => thPolyCR_spec fa h0 h1) hK thDivCRF_good hI hD hL hA hAL

/-- **`cr` as a program rounds right.** -/
theorem tanhCRFn64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hE : Ef64Inst E inv M l2l c3 c4) {I : ℕ} (hI : AE64Inst I) {EA : A64Data}
    (hD : A64DataOK EA = true) (hL : A64LinOK EA = true) {D : ArcAccData} (hA : ArcAccInst D)
    (hAL : ArcLinOK D = true) (name : String) : TanhSpec64CR (tanhCRFn64 E I EA D name).run := by
  rw [show (tanhCRFn64 E I EA D name).run = tanhG (thPolyCRF (thAccF I EA D)) (thExpCRF E (thAccF I EA D))
    from funext (tanhCRFn64_run E I EA D name)]
  exact tanhCRF64_spec (fun _ hx hl hhi => efKer64F_spec hE hx hl hhi) hI hD hL hA hAL

end Mathri.Sinh
