/-
The binary64 `tan_in`: a strict enclosure of `tan x` (`TanSpec64In`), the base of `mathri_tan_cr`
in the directed rounding modes.

    |x| < 2^-27        → z = x: `RN(tan x) = x`, and `tan x - x` has the sign of `x`
    the fast path      → z = RZ(tan x) when its test passes (`tanKerZIn`), else NaN
    otherwise          → z = the cold accurate path (`accTInCall`), the exceptions first
    then               → endsSF(z, bits(z)), `[RZ, the next away from zero]`; at `±0`, `[x, x]`
    NaN, ±∞            → [NaN, NaN]

The program is generic in the fast path (a program on `[ax, ux, x]`, as `tanCRIRG`) and in the
accurate path.
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Tan.F64.IN.FastIR
public import Mathri.Tan.F64.IN.Acc
public import Mathri.F64.EndsSIR
public import Mathri.Tan.Spec
import Mathri.Tan.F64.CR.Fn
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- The whole program, for a fast path `fast` on `[ax, ux, x]` and an accurate path `acc` whose
context holds, on top, the word of `x`. -/
def t64InIRG (fast : Exp [.u64, .u64, .f64] .f64) (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Strict enclosure of tan x: ux is the bits of x, ax the bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    -- [ax, ux, x]
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
      (.note (.rem "\nz is the truncation of tan x toward zero. For |x| < 2^-27 take z = x:") <|
       .note (.rem "RN(tan x) = x") <|
       .note (.rem "and tan x - x has the sign of x. Otherwise take the fast path and, when its") <|
       .note (.rem "test fails") <|
       .note (.rem "(NaN), the cold accurate path.") <|
      .let_ "z" (.ite (.ult (v# 0) (.word (0x3e40000000000000#64)))
          (v# 2)
          (.let_ "y" fast
            -- [y, ax, ux, x]
            (.ite (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
                (.word (0x7ff0000000000000#64)))
              (v# 0)
              (.let_ "ux1" (v# 2) acc))))
        (.note (.rem "The two ends around tan x: z and the next binary64 away from zero; [x, x]") <|
         .note (.rem "at zero.") <|
        .let_ "uz" (.bits64 (v# 0)) endsSIR))
      (.note (.rem "\nNaN or infinite x: [NaN, NaN], with the invalid flag.") <|
      .flag .invalid (v# 2)
        (.tcons (.ofBits64 (.word (0x7ff8000000000000#64)))
          (.tcons (.ofBits64 (.word (0x7ff8000000000000#64))) .tnil)))))

/-- The function of a fast path and an accurate path. -/
def t64InFnG (name : String) (fast : Exp [.u64, .u64, .f64] .f64)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) : Fn1DI :=
  ⟨name, t64InIRG fast acc⟩

set_option maxRecDepth 10000 in
theorem t64InFnG_run {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : TanFastIR fast F) (name : String) (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64)
    (x : Binary64) :
    (t64InFnG name fast acc).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if ax.toNat < (0x7ff0000000000000#64).toNat then
        let z := if ax.toNat < (0x3e40000000000000#64).toNat then x
          else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F x)) &&& 0x7fffffffffffffff#64).toNat <
              (0x7ff0000000000000#64).toNat then F x
            else acc.evalP (fun w => ExecFloat.Binary.ofNatBits w)
              (.cons ux (.cons (F x) (.cons ax (.cons ux (.cons x .nil)))))
        endsSF z (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) := by
  unfold t64InFnG Fn1DI.run Exp.eval t64InIRG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval]
  rw [hf]
  split_ifs <;> rfl

set_option maxRecDepth 10000 in
/-- **The binary64 `tan_in`**, for a fast path that keeps `TanFastZOK` and an accurate path that is
a strict truncation of `tan x` on the word of `x`. -/
theorem t64InFnG_spec {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : TanFastIR fast F) (hF : TanFastZOK F) {acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64}
    (hacc : ∀ (ρ : Env [.u64, .f64, .u64, .u64, .f64]) {x : Binary64},
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
        TruncOK (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (Real.tan (val x)))
    (name : String) : TanSpec64In (t64InFnG name fast acc).run := by
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e40000000000000#64).toNat = 996 * 2 ^ 52 := rfl
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  -- the tiny inputs
  have tiny : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52 →
      (val x = 0 → endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) = (x, x)) ∧
      EnclX (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1
        (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2 (Real.tan (val x)) := by
    intro x hx ht
    by_cases h0 : val x = 0
    · have hz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0 := by
        apply BitVec.eq_of_toNat_eq
        rw [word64_abs_toNat, show (0 : BitVec 64).toNat = 0 from rfl]
        by_contra hc
        exact (val_word_sign _ hx).2.2.1 hc h0
      have he := endsSF_zero_mag x hz
      refine ⟨fun _ => he, ?_⟩
      rw [he, h0, Real.tan_zero]
      refine ⟨by rw [← h0]; exact encl_self hx, fun h => absurd rfl h, fun h => absurd h (lt_irrefl 0),
        fun h => absurd h (lt_irrefl 0)⟩
    refine ⟨fun h => absurd h h0, enclX_ends ?_⟩
    have hlt := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
    rw [e27] at hlt
    have hrn := roundAt_tan_tiny64 (onGrid_val hx) h0 hlt
    have hn : Nearest x (Real.tan (val x)) := nearest_of_rn hrn.symm
    -- `tan x - x` has the sign of `x`
    have hpi : (1 : ℝ) / 2 ^ 27 < Real.pi / 2 := by linarith only [Real.pi_gt_three]
    have hpos : 0 < val x → val x < Real.tan (val x) := fun h =>
      Real.lt_tan h (by linarith only [hpi, (abs_lt.1 hlt).2])
    have hneg : val x < 0 → Real.tan (val x) < val x := fun h => by
      have := Real.lt_tan (neg_pos.2 h) (by linarith only [hpi, (abs_lt.1 hlt).1])
      rw [Real.tan_neg] at this; linarith only [this]
    have hne : Real.tan (val x) - val x ≠ 0 := by
      rcases lt_or_gt_of_ne h0 with h | h
      · linarith only [hneg h]
      · linarith only [hpos h]
    refine endsOK_of_near hx h0 hn (by rw [sub_self, abs_zero]; exact abs_pos.2 hne) ?_
    refine signW_of_val hx h0 (fun h => ?_) (fun h => ?_)
    · linarith only [hpos h]
    · linarith only [hneg h]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    rw [t64InFnG_run hf]
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    simp only
    rw [word64_abs_toNat, c1, c2]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
    · simp only [ht, ↓reduceIte]
      exact (tiny x hx ht).2
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [e27] at hlo
    have hfast := hF hx hlo
    generalize F x = y at hfast ⊢
    rw [word64_abs_toNat]
    refine enclX_trunc ?_
    by_cases hy : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 2047 * 2 ^ 52
    · simp only [hy, ↓reduceIte]
      have hyf : Fin64 y := (fin_iff_word64 y).2 (by have := toNatBits_lt64 y; omega)
      rcases hfast with h | h
      · exact absurd hyf h
      · exact h
    · simp only [hy, ↓reduceIte]
      exact hacc _ (word_cons_zero _ _) hx hlo
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    rw [t64InFnG_run hf]
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [word64_abs_toNat, c1]
    simp only [hf1, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  · -- zeros
    rw [t64InFnG_run hf]
    have hfw := (fin_iff_word64 x).1 hx
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52 := by
      by_contra hc
      have := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 ^ ((996 : ℕ) - 1023 : ℤ) := two_zpow_pos _
      linarith
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [word64_abs_toNat, c1, c2]
    simp only [hf1, ht, ↓reduceIte]
    exact (tiny x hx ht).1 h0

set_option compiler.extract_closed false in
/-- The function, on the faithful family's table. -/
def t64InFn (name : String) : Fn1DI :=
  t64InFnG name (tanFastIR (kerCall "tan_in_tight_kernel" (tanKerZTIR Mathri.Sin.F64.TableData.T.ws)))
    (accTInCall _)

/-- **The binary64 `tan_in`** (axiom `Mathri.TMD.tan_in_tmd`). -/
theorem t64InFn_spec (name : String) : TanSpec64In (t64InFn name).run :=
  t64InFnG_spec (tanFastIR_eval (kerCall_eval _ (tanKerZTIR_eval T_rot)))
    (tanFastZT_ok c64CWT_ok (tanKerZT_ok (c64FKPT_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)))
    (fun ρ _ hw hx hlo => accTInCall_eval _ ρ hw hx hlo) name

end Mathri.Tan
