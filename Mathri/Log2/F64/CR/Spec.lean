/-
The correctly rounded binary64 `log2` of `Mathri.Log2.F64.Fn` against its promise, from the
fast path (`l64Main_spec`) and the promise of its accurate path (`L64AccSpec`).

On a finite `x > 0` the fast path's `h + l` is within `37·2^-69·|log2 x|` of `log2 x`, with
`|l| ≤ 2^-12·|log2 x|` and `|log2 x|` either `0` or at least `2^-54`. When Ziv's test passes
(`RN(h + RN(l - e))` and `RN(h + RN(l + e))`, `e = RN(h·2^-63)`, have the same word) that word is
`RN(log2 x)` (`Mathri.Sin.c64_ziv`; at `x = 1`, `h = l = 0` and it is `0`); otherwise the accurate
path runs.
-/
module

public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.Sin.F64.CR.Fast

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the accurate path promises, on the word that `cr` passes it. -/
def L64AccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x →
    Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) ∧
      val (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) =
        Model.roundAt fmt (Real.logb 2 (val x))

/-- **The accurate path as a model keeps its promise**, for checked data. -/
private theorem l64Acc_model {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) :
    L64AccSpec (fun w => ExecFloat.Binary.ofNatBits (l64Acc D w.toNat)) :=
  fun _ hx hpos => l64Acc_spec hI hD hx hpos

set_option maxRecDepth 8000 in
theorem e63_spec : Fin64 (d64 wE63) ∧ val (d64 wE63) = 1 / 2 ^ 63 := by
  obtain ⟨f, v⟩ := of_decodes (w := wE63) (q := 1 / 2 ^ 63) (by decide +kernel)
  exact ⟨f, by rw [show d64 wE63 = ExecFloat.Binary.ofNatBits wE63 from rfl, v]; push_cast; ring⟩

/-- Ziv's test at `h = l = 0`: the result is `0`. -/
private theorem zero_ziv {h l E : Binary64} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (h0 : val h = 0) (l0 : val l = 0) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = 0 := by
  have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  have p0 : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := by positivity
  have fe : Fin64 (h * E) := mul_fin fh fE (by rw [h0, zero_mul, abs_zero]; exact p0)
  have ve : val (h * E) = 0 := by rw [mul_val fe, h0, zero_mul, g0]
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (by rw [l0, ve, sub_zero, abs_zero]; exact p0)
  have v1 : val (l - h * E) = 0 := by rw [sub_val f1, l0, ve, sub_zero, g0]
  have f2 : Fin64 (h + (l - h * E)) := add_fin fh f1 (by rw [h0, v1, add_zero, abs_zero]; exact p0)
  exact ⟨f2, by rw [add_val f2, h0, v1, add_zero, g0]⟩

set_option maxRecDepth 20000 in
/-- **`cr`'s main path is correctly rounded.** -/
private theorem l64CRMainFK_spec {ker : Binary64 → Binary64 → Binary64 × Binary64}
    (hM : L64MainOK ker) {acc : BitVec 64 → Binary64}
    (hA : L64AccSpec acc) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (l64CRMainFK ker acc x) ∧
      val (l64CRMainFK ker acc x) = Model.roundAt fmt (Real.logb 2 (val x)) := by
  obtain ⟨fh, fl, hrel, hlr, hy0⟩ := hM hx hpos
  obtain ⟨fE, vE⟩ := e63_spec
  unfold l64CRMainFK
  dsimp only
  generalize ker (l64Pre x).1 (l64Pre x).2.1 = hl at fh fl hrel hlr
  obtain ⟨h, l⟩ := hl
  dsimp only at fh fl hrel hlr ⊢
  split_ifs with hb
  · exact hA x hx hpos
  · push Not at hb
    have hbits : ExecFloat.Binary.toNatBits (h + (l - h * d64 wE63)) =
        ExecFloat.Binary.toNatBits (h + (l + h * d64 wE63)) := by
      have hx : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - h * d64 wE63))) ^^^
          BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + h * d64 wE63)))) = 0 :=
        BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
      have := BitVec.xor_eq_zero_iff.1 hx
      have h1 := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at h1
      rwa [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
    have heq : h + (l - h * d64 wE63) = h + (l + h * d64 wE63) := by
      have h1 : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits
          (h + (l - h * d64 wE63))) : Binary64) = h + (l - h * d64 wE63) :=
        ExecFloat.Binary.ofNatBits_toNatBits _
      have h2 : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits
          (h + (l + h * d64 wE63))) : Binary64) = h + (l + h * d64 wE63) :=
        ExecFloat.Binary.ofNatBits_toNatBits _
      rw [← h1, ← h2, hbits]
    rcases hy0 with h0 | hlow
    · -- `x = 1`: `h = l = 0`
      rw [h0, abs_zero, mul_zero] at hrel hlr
      have l0 : val l = 0 := abs_nonpos_iff.1 hlr
      have h0' : val h = 0 := by
        rw [l0, add_zero, sub_zero] at hrel; exact abs_nonpos_iff.1 hrel
      obtain ⟨f2, v2⟩ := zero_ziv fh fl fE h0' l0
      refine ⟨f2, ?_⟩
      rw [v2, h0, roundAt_of_onGrid onGrid_zero]
    · exact Mathri.Sin.c64_ziv fh fl fE vE hrel hlr (le_trans (by norm_num) hlow)
        ((abs_logb2_le64 hx hpos).trans (by norm_num)) (by rw [heq])

/-- **`cr` around a kernel is correctly rounded.** -/
private theorem l64CRFK_spec {ker : Binary64 → Binary64 → Binary64 × Binary64}
    (hM : L64MainOK ker) {acc : BitVec 64 → Binary64}
    (hA : L64AccSpec acc) : Log2Spec64CR (l64CRFK ker acc) := by
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  unfold l64CRFK
  rw [l64Shell_pos _ hx hpos]
  exact l64CRMainFK_spec hM hA hx hpos

/-- **`cr` around a kernel program is correctly rounded**, for a kernel that keeps `L64MainOK` and
an accurate path program that computes `accF`. -/
theorem l64CRFnK_spec {kerIR : Mathri.IR.Exp [.f64, .f64, .u64, .f64] (.tup [.f64, .f64])}
    {ker : Binary64 → Binary64 → Binary64 × Binary64} (hker : L64KerIR kerIR ker)
    (hM : L64MainOK ker)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : L64AccSpec accF) (name : String) :
    Log2Spec64CR (l64CRFnK kerIR acc name).run := by
  rw [show (l64CRFnK kerIR acc name).run = l64CRFK ker accF from
    funext (l64CRFnK_run hker hacc name)]
  exact l64CRFK_spec hM hA

/-- **`cr` as a program is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem l64CRFn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : L64AccSpec accF) (name : String) :
    Log2Spec64CR (l64CRFn W acc name).run :=
  l64CRFnK_spec (l64KerIR_ok W) (fun hx hpos => l64Main_spec hI hx hpos) hacc hA name

end Mathri.Log2
