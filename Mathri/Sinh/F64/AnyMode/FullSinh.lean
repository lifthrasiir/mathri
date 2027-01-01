/-
`sinh` of the directed modes on every input (`Mathri.Sinh.sinhFull`), from any program that is faithful
between the trivial results.
-/
module

public import Mathri.Sinh.F64.AnyMode.Full
import Mathri.Sinh.F64.AnyMode.NoFma.Inst
import Mathri.Sinh.F64.AnyMode.NoFma.SinhSpec
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Sinh.F64.TanhSpec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Real.Tanh
import Mathri.Sinh.F64.IN.Tiny

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## `sinh` -/

/-- A program faithful to `sinh` in the directed modes on `2^-26 ≤ |x| < H`, by the words. -/
def SinhNear (H : ℕ) (g : Fn1D) : Prop :=
  ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x → wSinhTinyQ ≤ aw x → aw x < H →
    Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x))

/-- The rest of `sinh`: the program without FMA, and `x` itself for `±∞` and NaN. -/
def sinhFar : Fn1D := orFn (shaNfFn "sinh_any_far") (v# 0) "sinh_any_far"

/-- `sinh` in the directed modes, `near` below the word `H`. -/
def sinhFull (H : ℕ) (near : Fn1D) (name : String) : Fn1D :=
  fullFn wSinhTinyQ H wOvfQ sinhValD near sinhFar "sinh_any_far" name

private theorem neg_inf64 : -inf64 = ninf64 := by decide +kernel
private theorem w_ninf : (ExecFloat.Binary.ofNatBits
    (0x8000000000000000#64 ||| 0x7ff0000000000000#64 : BitVec 64).toNat : Binary64) = ninf64 := by
  decide +kernel

/-- The trivial results of `sinh` are those of the program without FMA. -/
private theorem sinhValD_eq (m : Mode) {x : Binary64} (h : aw x < wSinhTinyQ ∨ wOvfQ ≤ aw x) :
    sinhValD.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = shaNfF m x := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat = aw x := word64_abs_toNat x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    word64_toNat x
  change (oddVal wSinhTinyQ 0x7ff0000000000000#64).evalM m _ (.cons x .nil) = _
  unfold shaNfF
  dsimp only
  rw [hw, hux, show wNfT26.toNat = 0x3e50000000000001 from rfl, show wSignB.toNat = 2 ^ 63 from rfl,
    show Mathri.Exp.wExpAny.toNat = 0x4085900000000000 from rfl]
  rcases h with h | h
  · rw [oddVal_small (by decide) h]
    unfold wSinhTinyQ at h
    rw [ite_eq_left (by omega)]
  · have h' : ¬ aw x < wSinhTinyQ := by unfold wSinhTinyQ; unfold wOvfQ at h; omega
    rw [oddVal_big (by decide) h', w_inf, w_ninf]
    unfold wOvfQ at h
    have hl : aw x < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    have e : shNfHuge m (ExecFloat.Binary.ofNatBits (aw x)) = inf64 := by
      unfold shNfHuge
      have hb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
          (ExecFloat.Binary.ofNatBits (aw x) : Binary64))).toNat = aw x := by
        rw [word64_toNat, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by
          change _ < 2 ^ 64; omega)]
      rw [hb, show wNfTopH.toNat = 0x408633ce8fb9f87d from rfl, ite_eq_left (by omega)]
      exact Mathri.Expm1.emNfOvf_eq m
    rw [ite_eq_right (by omega : ¬ aw x < 0x3e50000000000001),
      ite_eq_right (by omega : ¬ aw x < 0x4085900000000000), e, neg_inf64]

/-- **`sinh` in the directed modes on every input**: faithful, with its ends. -/
theorem sinhFull_spec {H : ℕ} {near : Fn1D} (name : String) (hH : wSinhTinyQ < H ∧ H ≤ 0x4085e00000000000)
    (hn : SinhNear H near) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    SinhSpec64 ((sinhFull H near name).runM m) 0 := by
  obtain ⟨hH0, hH1⟩ := hH
  -- the near program, or that without FMA, or an input that is not finite
  have key : ∀ x : Binary64,
      (Fin64 x → (wSinhTinyQ ≤ aw x ∧ aw x < H ∧
          (sinhFull H near name).runM m x = near.runM m x) ∨
        (sinhFull H near name).runM m x = shaNfF m x) ∧
      (¬ Fin64 x → (sinhFull H near name).runM m x = x) := by
    intro x
    have h := fullFn_cases (val := sinhValD) (near := near) (far := sinhFar) (farName := "sinh_any_far")
      (name := name) (S := wSinhTinyQ) (H := H) (B := wOvfQ) (by decide) hH0 (by omega) (by decide) (by decide) m x
    change _ ∨ _ ∨ _ ∧ (sinhFull H near name).runM m x = _ at h
    rcases h with ⟨a, b, e⟩ | ⟨hx, h, e⟩ | ⟨-, e⟩
    · have hx : Fin64 x := fin_of_aw (by omega)
      exact ⟨fun _ => .inl ⟨a, b, e⟩, fun h => absurd hx h⟩
    · exact ⟨fun _ => .inr (e.trans (sinhValD_eq m h)), fun h => absurd hx h⟩
    · refine ⟨fun hx => .inr ?_, fun hx => ?_⟩
      · rw [e]; unfold sinhFar; rw [orFn_fin _ _ _ m hx, shaNfFn_runM]
      · rw [e]; unfold sinhFar; rw [orFn_not _ _ _ m hx]; rfl
  have big : ∀ x : Binary64, Fin64 x → (2 : ℝ) ^ 1024 ≤ |Real.sinh (val x)| →
      (sinhFull H near name).runM m x = shaNfF m x := by
    intro x hx hs
    rcases (key x).1 hx with ⟨a, b, e⟩ | e
    · exfalso
      have h700 : |val x| < 700 := by
        have := (word_cmp hx (c := 0x4085e00000000000) (by norm_num)).1 (lt_of_lt_of_le b hH1)
        rwa [show wordAbs 0x4085e00000000000 = 700 by unfold wordAbs; norm_num] at this
      have h1 : |Real.sinh (val x)| ≤ Real.exp |val x| := by
        rw [Real.abs_sinh, Real.sinh_eq]
        have a := Real.exp_pos (-|val x|)
        have b := Real.exp_pos |val x|
        linarith only [a, b]
      have h2 : Real.exp |val x| < Real.exp (1024 * Real.log 2) := Real.exp_lt_exp.2 (by
        have := Real.log_two_gt_d9; norm_num at this; linarith only [this, h700])
      have h3 : Real.exp (1024 * Real.log 2) = 2 ^ 1024 := by
        rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity)]; norm_num
      linarith only [h1, h2, h3, hs]
    · exact e
  have nf := fun (x : Binary64) (hx : Fin64 x) => shaNf_spec hm hx
  refine ⟨fun x hx hs => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [one_ulp]
    rcases (key x).1 hx with ⟨a, b, e⟩ | e <;> rw [e]
    · exact hn m hm x hx a b
    · exact (nf x hx).1 hs
  · rw [big x hx (h.trans (le_abs_self _))]; exact (nf x hx).2.1 h
  · rw [big x hx (by rw [abs_of_nonpos (h.trans (neg_nonpos.2 (by positivity)))]; exact le_neg_of_le_neg h)]
    exact (nf x hx).2.2.1 h
  · exact (key inf64).2 (by decide)
  · exact (key ninf64).2 (by decide)
  · rw [(key x).2 (nan_not_fin hx)]; exact hx
  · rcases (key x).1 hx with ⟨a, b, e⟩ | e
    · exfalso
      have hw : aw x = 0 := by
        by_contra h; exact (val_word_sign x hx).2.2.1 h h0
      rw [hw] at a; exact absurd a (by decide)
    · rw [e]; exact (nf x hx).2.2.2 h0

end Mathri.Sinh
