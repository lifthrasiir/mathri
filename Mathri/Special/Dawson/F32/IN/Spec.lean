/-
`mathri_dawsonf_in` on the kernel and the exceptions of `mathri_dawsonf_cr`, in every rounding mode:
the program (`inFn`), its Lean model (`inF`), and the proof that it encloses `F(x)` strictly
(`inFn_spec`). On `a = |x|` it takes the ends of the binary64 in the cell of `F(a)`
(`Mathri.Special.Dawson.cell_spec`, `Mathri.Erfc.erfcEnds_cell`), negated and swapped for `x < 0`; `±0` give
`[x, x]`, `+∞` `[+0, +0]`, `-∞` `[-0, -0]`, NaN NaN.
-/
module

public import Mathri.Special.Dawson.F32.CR.Spec
import Mathri.Erfc.F32.IN.CellSpec
import Mathri.F32.EndsX
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.InShellSpec
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR inf32 ninf32 zero32 EnclX)
open Mathri.Erfc (erfcEnds erfcZ erfcTailIR erfcTailIR_evalM)
open Mathri.Special.Dawson.F32.Data (Q words)

/-- The model of `mathri_dawsonf_in` in the mode `m`. -/
def inF (m : Mode) (X : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then (x, x, ())
    else
      let e := erfcEnds m (zval m X (ux &&& 0x7fffffff#32))
      if ux.toNat < (0x80000000#32).toNat then (e.1, e.2.1, ()) else (-e.2.1, -e.1, ())
  else
    if ux = 0x7f800000#32 then endsW 0#32 0#32
    else if ux = 0xff800000#32 then endsW 0x80000000#32 0x80000000#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-- The program. -/
def inFn (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I := ⟨name,
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.tcons (v# 1) (.tcons (v# 1) .tnil))
      -- [hi, lo, ux, x]
      (.unpack (.let_ "" (.and (v# 0) (.word 0x7fffffff#32)) (erfcTailIR H X (valIR Q words)))
        (.ite (.ult (v# 2) (.word 0x80000000#32)) (.tcons (v# 1) (.tcons (v# 0) .tnil))
          (.tcons (.neg (v# 0)) (.tcons (.neg (v# 1)) .tnil)))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0#32 0#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0x80000000#32 0x80000000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))⟩

/-- **The program in the mode `m` is the model.** -/
theorem inFn_runM (m : Mode) {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true)
    (name : String) (x : Binary32) :
    (inFn X H name).runM m x = ((inF m X x).1, (inF m X x).2.1) := by
  unfold inFn Fn1I.runM inF zval
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq,
    erfcTailIR_evalM m hok, valIR_evalM, endsWIR, endsW]

private theorem signBit_neg {z : Binary32} (h : F32.signBit z = false) : F32.signBit (-z) = true := by
  have h31 : ExecFloat.Binary.toNatBits z < 2 ^ 31 := by
    unfold F32.signBit at h; simpa using h
  rw [← F32.ofNatBits_xor_sign z]
  unfold F32.signBit
  rw [F32.toNatBits_ofNatBits32 _ (by rw [Mathri.F32.toNat_xor_sign h31]; omega),
    Mathri.F32.toNat_xor_sign h31]
  simp

/-- The enclosure of `-v`: the ends negated and swapped. -/
private theorem enclX_neg {lo hi : Binary32} {v : ℝ} (h : EnclX lo hi v) (hv : 0 < v) :
    EnclX (-hi) (-lo) (-v) := by
  obtain ⟨he, hs, hz, -⟩ := h
  refine ⟨F32.encl_neg he, fun hne z fz e => ?_, fun h => absurd h (by linarith only [hv]),
    fun _ hf h0 => ?_⟩
  · refine hs (fun e' => hne (by rw [e'])) (-z) (F32.neg_fin fz) ?_
    rw [F32.val_neg fz, e, neg_neg]
  · have fl : F32.Fin32 lo := by
      have := hf; unfold F32.Fin32 at this ⊢; rwa [ExecFloat.Binary.isFinite_neg] at this
    have hl0 : F32.val lo = 0 := by rw [F32.val_neg fl] at h0; linarith only [h0]
    exact signBit_neg (hz hv fl hl0)

/-- **Every finite nonzero input.** -/
theorem inF_enclX {X near : List (ℕ × ℕ)} (h : CROK X near) (hax : Mathri.TMD.DawsonfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    EnclX (inF m X x).1 (inF m X x).2.1 (dawsonR (F32.val x)) := by
  have hw := F32.bits32_lt x
  obtain ⟨haf, hap, ha31⟩ := abs_facts hx h0
  obtain ⟨zf, n, z1, z2, z3, f1, f2⟩ := cell_spec h hax m haf hap ha31
  have hE := Mathri.Erfc.erfcEnds_cell m zf z1 z2 z3 f1 f2
  have hFp := dawsonR_pos hap
  rw [F32.val_abs hx] at hE hFp
  have hnz : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact h0 ((F32.val_word_sign x hx).2.2.2 this)
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  unfold inF
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_right hnz, mask_abs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  by_cases hs : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat
  · rw [ite_eq_left hs]
    rw [abs_of_nonneg (s1 hs)] at hE; exact hE
  · rw [ite_eq_right hs]
    have hs' : ¬ ExecFloat.Binary.toNatBits x < 0x80000000 := hs
    have := enclX_neg hE hFp
    rwa [abs_of_nonpos (s2 (by omega)), dawsonR_neg, neg_neg] at this

/-- The non-finite inputs. -/
theorem inF_special (m : Mode) (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (inF m X x).1 = true ∧
        ExecFloat.Binary.isNaN (inF m X x).2.1 = true) ∧
    inF m X inf32 = (zero32, zero32, ()) ∧ inF m X ninf32 = (nzero32, nzero32, ()) := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold inF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold inF inf32 zero32 endsW; simp +decide only [ite_true, ite_false]
  · unfold inF ninf32 nzero32 endsW; simp +decide only [ite_true, ite_false]

/-- The signed zeros give `[x, x]`. -/
theorem inF_zero (m : Mode) (X : List (ℕ × ℕ)) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x = 0) : inF m X x = (x, x, ()) := by
  have hw := F32.bits32_lt x
  unfold inF
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_left (BitVec.eq_of_toNat_eq (by rw [F32.word_abs_toNat _ hw, F32.word_zero hx h0]; rfl))]

/-- **`mathri_dawsonf_in` in every mode**, from the checks and the axiom's statement. -/
theorem inFn_spec {X near : List (ℕ × ℕ)} (h : CROK X near) (hax : Mathri.TMD.DawsonfCell near)
    {H : ExHash} (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    DawsonSpec32In ((inFn X H name).runM m) := by
  rw [show (inFn X H name).runM m = fun x => ((inF m X x).1, (inF m X x).2.1) from
    funext (inFn_runM m hH name)]
  obtain ⟨s1, s2, s3⟩ := inF_special m X
  refine ⟨fun x hx => ?_, by simp only [s2], by simp only [s3], s1,
    fun x hx h0 => by simp only [inF_zero m X hx h0]⟩
  dsimp only
  by_cases h0 : F32.val x = 0
  · rw [inF_zero m X hx h0]
    have := F32.enclX_self hx
    rw [h0] at this
    rw [h0, dawsonR_zero]
    exact this
  · exact inF_enclX h hax m hx h0

end Mathri.Special.Dawson
