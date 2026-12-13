/-
The binary64 `sin_in`: a strict enclosure of `sin x` (`SinSpec64In`), the base of `mathri_sin_cr`
in the directed rounding modes.

    |x| < 2^-26        → endsSF(x, bits(-x)): `RN(sin x) = x`, and `sin x - x` has the sign of `-x`
    the fast path      → z = RZ(sin x) when its test passes (`c64FKerZ`), else NaN
    otherwise          → z = the cold accurate path (`accInCall`), the exceptions first
    then               → endsSF(z, bits(z)), `[RZ, the next away from zero]`
    NaN, ±∞            → [NaN, NaN]

The program is generic in the fast path (a program on `[ax, ux, x]`: the faithful family's
reductions and the kernel of `sin_in`, or none without FMA) and in the accurate path.
-/
module

public import Mathri.Sin.F64.IN.FastIR
public import Mathri.Sin.F64.IN.Acc
import Mathri.Sin.F64.CR.Fn
public import Mathri.Sin.Spec
public import Mathri.F64.EndsSIR
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- A fast path program on `[ax, ux, x]` computes `F`. -/
def SinFastIR (fast : Exp [.u64, .u64, .f64] .f64) (F : Binary64 → Binary64) : Prop :=
  ∀ x : Binary64, fast.evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = F x

/-- A fast path's promise for `sin_in`: on a finite `x` with `|x| ≥ 2^-26`, a non-finite value or
a strict truncation of `sin x`. -/
def SinFastZOK (F : Binary64 → Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → ¬ Fin64 (F x) ∨ TruncOK (F x) (Real.sin (val x))

/-- The fast path for a kernel program: Cody–Waite below `2^30`, else Payne–Hanek. -/
def d1FastIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .ite (.ult (v# 0) (.word (0x41d0000000000000#64))) (d1CWIR kerIR) (d1PHIR kerIR)

theorem d1FastIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) :
    SinFastIR (d1FastIR kerIR) (c64FastG d1CWF ker) := by
  intro x
  unfold d1FastIR c64FastG
  simp only [Exp.evalP, Env.get, d1PHIR_eval hk, decide_eq_true_eq]
  rw [d1CWIR_eval hk]

/-- No fast path: a NaN, so that every input goes to the accurate path. -/
def nanFastIR : Exp [.u64, .u64, .f64] .f64 := .ofBits64 (.word (0x7ff8000000000000#64))

theorem nanFastIR_eval :
    SinFastIR nanFastIR (fun _ => ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) :=
  fun _ => rfl

theorem nanFast_ok : SinFastZOK (fun _ => ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) :=
  fun _ _ => Or.inl (show ¬ Fin64 (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) by decide)

/-- The whole program, for a fast path `fast` on `[ax, ux, x]` and an accurate path `acc` whose
context holds, on top, the word of `x`. -/
def s64InIRG (fast : Exp [.u64, .u64, .f64] .f64)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    -- [ax, ux, x]
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
      (.ite (.ult (v# 0) (.word (0x3e50000000000000#64)))
        (.let_ (v# 2) (.let_ (.bits64 (.neg64 (v# 3))) endsSIR))
        (.let_ fast
          -- [y, ax, ux, x]
          (.let_ (.ite (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
              (.word (0x7ff0000000000000#64)))
            (v# 0)
            (.let_ (v# 2) acc))
          (.let_ (.bits64 (v# 0)) endsSIR))))
      (.flag .invalid (v# 2)
        (.tcons (.ofBits64 (.word (0x7ff8000000000000#64)))
          (.tcons (.ofBits64 (.word (0x7ff8000000000000#64))) .tnil)))))

/-- The function of a fast path and an accurate path. -/
def s64InFnG (name : String) (fast : Exp [.u64, .u64, .f64] .f64)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) : Fn1DI :=
  ⟨name, s64InIRG fast acc⟩

set_option maxRecDepth 10000 in
private theorem s64InFnG_run {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : SinFastIR fast F) (name : String)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) (x : Binary64) :
    (s64InFnG name fast acc).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if ax.toNat < (0x7ff0000000000000#64).toNat then
        if ax.toNat < (0x3e50000000000000#64).toNat then
          endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))
        else
          let y := F x
          let z := if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat <
              (0x7ff0000000000000#64).toNat then y
            else acc.evalP (fun w => ExecFloat.Binary.ofNatBits w)
              (.cons ux (.cons y (.cons ax (.cons ux (.cons x .nil)))))
          endsSF z (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) := by
  unfold s64InFnG Fn1DI.run Exp.eval s64InIRG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval]
  rw [hf]
  split_ifs <;> rfl

set_option maxRecDepth 10000 in
/-- **The binary64 `sin_in`**, for a fast path that keeps `SinFastZOK` and an accurate path that is
a strict truncation of `sin x` on the word of `x`. -/
theorem s64InFnG_spec {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : SinFastIR fast F) (hF : SinFastZOK F) {acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64}
    (hacc : ∀ (ρ : Env [.u64, .f64, .u64, .u64, .f64]) {x : Binary64},
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → Fin64 x → 1 / 2 ^ 26 ≤ |val x| →
        TruncOK (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (Real.sin (val x)))
    (name : String) : SinSpec64In (s64InFnG name fast acc).run := by
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  -- the tiny inputs
  have tiny : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 →
      (val x = 0 → endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x))) = (x, x)) ∧
      EnclX (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))).1
        (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))).2 (Real.sin (val x)) := by
    intro x hx ht
    have fn := neg_fin hx
    have vn := val_neg hx
    by_cases h0 : val x = 0
    · have hz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)) &&& 0x7fffffffffffffff#64 = 0 := by
        apply BitVec.eq_of_toNat_eq
        rw [hax, show (0 : BitVec 64).toNat = 0 from rfl]
        by_contra hc
        exact absurd (by rw [vn, h0, neg_zero]) ((val_word_sign _ fn).2.2.1 hc)
      have he := endsSF_zero_mag x hz
      refine ⟨fun _ => he, ?_⟩
      rw [he, h0, Real.sin_zero]
      refine ⟨by rw [← h0]; exact encl_self hx, fun h => absurd rfl h, fun h => absurd h (lt_irrefl 0),
        fun h => absurd h (lt_irrefl 0)⟩
    refine ⟨fun h => absurd h h0, enclX_ends ?_⟩
    have hlt := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
    rw [e26] at hlt
    have hrn := roundAt_sin_tiny64 (onGrid_val hx) h0 hlt
    have hn : Nearest x (Real.sin (val x)) := nearest_of_rn hrn.symm
    -- `sin x - x` has the sign of `-x`
    have hpos : 0 < val x → Real.sin (val x) < val x := Real.sin_lt
    have hneg : val x < 0 → val x < Real.sin (val x) := fun h => by
      have := Real.sin_lt (neg_pos.2 h)
      rw [Real.sin_neg] at this; linarith only [this]
    have hne : Real.sin (val x) - val x ≠ 0 := by
      rcases lt_or_gt_of_ne h0 with h | h
      · linarith only [hneg h]
      · linarith only [hpos h]
    refine endsOK_of_near hx h0 hn (by rw [sub_self, abs_zero]; exact abs_pos.2 hne) ?_
    refine signW_of_val fn (by rw [vn]; exact neg_ne_zero.2 h0) (fun h => ?_) (fun h => ?_)
    · rw [vn] at h; linarith only [hneg (neg_pos.1 h)]
    · rw [vn] at h; linarith only [hpos (neg_neg_iff_pos.1 h)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    rw [s64InFnG_run hf]
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    simp only
    rw [hax, c1, c2]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · simp only [ht, ↓reduceIte]
      exact (tiny x hx ht).2
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    have hfast := hF hx hlo
    generalize F x = y at hfast ⊢
    rw [hax]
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
    rw [s64InFnG_run hf]
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  · -- zeros
    rw [s64InFnG_run hf]
    have hfw := (fin_iff_word64 x).1 hx
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 := by
      by_contra hc
      have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 ^ ((997 : ℕ) - 1023 : ℤ) := two_zpow_pos _
      linarith
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [hax, c1, c2]
    simp only [hf1, ht, ↓reduceIte]
    exact (tiny x hx ht).1 h0

set_option compiler.extract_closed false in
/-- The function, on the faithful family's table. -/
def s64InFn (name : String) : Fn1DI :=
  s64InFnG name (d1FastIR (kerCall "sin_in_kernel" (c64FKerZIR Mathri.Sin.F64.TableData.T.ws)))
    (accInCall _)

/-- **The binary64 `sin_in`** (axiom `Mathri.TMD.sin_in_tmd`). -/
theorem s64InFn_spec (name : String) : SinSpec64In (s64InFn name).run :=
  s64InFnG_spec (d1FastIR_eval (kerCall_eval _ (c64FKerZIR_eval _)))
    (fun hx hlo => c64FastZ_spec c64CW_ok (c64FKerZ_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok) hx hlo)
    (fun ρ _ hw hx hlo => accInCall_eval _ ρ hw hx hlo) name

set_option compiler.extract_closed false in
/-- The FMA-free function: the accurate path alone (it has no FMA). -/
def s64InNfFn (name : String) : Fn1DI := s64InFnG name nanFastIR (accInCall _)

/-- **The binary64 `sin_in` without FMA** (axiom `Mathri.TMD.sin_in_tmd`). -/
theorem s64InNfFn_spec (name : String) : SinSpec64In (s64InNfFn name).run :=
  s64InFnG_spec nanFastIR_eval nanFast_ok (fun ρ _ hw hx hlo => accInCall_eval _ ρ hw hx hlo) name

end Mathri.Sin
