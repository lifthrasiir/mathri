/-
The binary64 `sin_in` without FMA, with a fast path: the program of `Mathri.Sin.F64.IN.Fn`
(`s64InFnG`) with Payne–Hanek without FMA on `|x|` (`nfPHR`), the two parts `(s0, t)` of the kernel
of `mathri_sin_cr` without FMA (`nfCRKP`), and the test and step toward zero of `sin_in`
(`zStep`) with `e = 3·2^-60`, the width of that kernel's Ziv test.

The two parts are within `41·2^-64·|sin X|` of `sin X` and `|t| ≤ 2^-10·|sin X|` (`nfCRKP_ok`),
which `zStep_ok` takes for `K = 41·2^-64 ≤ 2^-58`, `e = 3·2^-60`.
-/
module

public import Mathri.Sin.F64.IN.Fn
public import Mathri.Sin.F64.CR.NoFma.Fn
import Mathri.Sin.F64.IN.Near

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 10000 in
private theorem nfZ_E60 : Fin64 (ExecFloat.Binary.ofNatBits wE60 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wE60 : Binary64) = 3 / 2 ^ 60 := by
  have := of_decodes (w := wE60) (q := 3 / 2 ^ 60) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-! ## The kernel -/

/-- The kernel of `sin_in` without FMA at the table entry `i mod 256`: the test and the step toward
zero (`zStep`, `e = 3·2^-60`) on `(s0, t)` from `nfCRKP`. -/
def nfKerZ (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  zStep (ExecFloat.Binary.ofNatBits wE60) (nfCRKP ws i rh rl).1 (nfCRKP ws i rh rl).2

/-- **The promise of a kernel of `sin_in` without FMA**: on the reduction `nfPH_spec` gives, a
non-finite value (the test failed) or a strict truncation of `sin X`. -/
def NfKerZOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126 → 1 / 2 ^ 61 ≤ |Real.sin X| →
    ¬ Fin64 (ker i rh rl) ∨ TruncOK (ker i rh rl) (Real.sin X)

/-- **The kernel of `sin_in` without FMA keeps its promise.** -/
theorem nfKerZ_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) : NfKerZOK (nfKerZ T.ws) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨fh, fl, hrel, hlr⟩ := nfCRKP_ok hok hcr hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨fE, vE⟩ := nfZ_E60
  have hs1 := Real.abs_sin_le_one X
  exact zStep_ok fh fl fE vE (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hrel hlr hlow (by linarith only [hs1])

/-- The kernel of `sin_in` without FMA. In the context `[rl, rh, i, …]`. -/
def nfKerZIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Fast kernel of sin_in without FMA: the sine of the reduced argument as h + l.") <|
  .unpack (names := ["h", "l"]) (nfCRKPIR ws)
  (.note (.rem "\ny = h + l rounded, d the part that the rounding lost.") <|
    .let_ "y" (.add64 (v# 1) (v# 0))
  (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  (.let_ "ud" (.bits64 (v# 0))
  (.let_ "uy" (.bits64 (v# 2))
    (.note (.rem "If |d| is above the error bound |h*3*2^-60|, the sign of d tells on which side \
        of y the sine lies: step y one word toward zero if it is on the zero side. Else NaN: the \
        accurate path decides.") <|
     .ite (.ult (.and (.bits64 (.mul64 (v# 5) (.f64 wE60))) (.word 0x7fffffffffffffff#64))
        (.and (v# 1) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.isub (v# 0) (.shr (.xor (v# 1) (v# 0)) 63)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))))

theorem nfKerZIR_eval (ws : List (BitVec 64)) : D1KerIR (nfKerZIR ws) (nfKerZ ws) := by
  intro Γ i rh rl ρ
  simp only [nfKerZIR, Exp.evalP, Env.pushT, nfCRKPIR_eval]
  simp only [Env.get, mask_ofNat, decide_eq_true_eq, nfKerZ, zStep, stepZ]
  rfl

/-! ## The fast path -/

set_option maxRecDepth 10000 in
/-- **The fast path without FMA is a strict truncation of `sin x` or not finite.** -/
theorem nfFastZ_ok {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : NfKerZOK ker) :
    SinFastZOK (nfCRFast ker) := by
  intro x hx hlo
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hlow := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
  unfold nfCRFast
  rw [hux, c4]
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_spec hx hlo
  have hlow' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact hlow
    · rw [Real.sin_neg, abs_neg]; exact hlow
  have hres := hk hidx frh frl hh hl hrh0 (X := (|val x|))
    (r := |val x| - K * Real.pi / 128) (by congr 1; ring) hr hred hlow'
  obtain ⟨hE1, -, -⟩ := nf_word hx hlo
  obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 997) (by norm_num) hE1
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ↓reduceIte]
    rw [abs_of_nonneg (hpos hs)] at hres
    exact hres
  · simp only [hs, ↓reduceIte]
    have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    rw [hn, Real.sin_neg] at hres
    have hfn : ∀ y : Binary64, Fin64 (-y) ↔ Fin64 y := fun y => by
      unfold Fin64; rw [ExecFloat.Binary.isFinite_neg]
    rcases hres with h | h
    · left; rwa [hfn]
    · right
      have := truncOK_neg h
      rwa [neg_neg] at this

theorem nfFastZIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) :
    SinFastIR (nfPHIR kerIR) (nfCRFast ker) := fun x => by
  rw [nfPHIR_eval hk]; rfl

/-! ## The function -/

set_option compiler.extract_closed false in
/-- The FMA-free `sin_in`, on the faithful family's table. -/
def s64InNfFastFn (name : String) : Fn1DI :=
  s64InFnG name (nfPHIR (kerCall "sin_in_nf_kernel" (nfKerZIR Mathri.Sin.F64.TableData.T.ws)))
    (accInCall _)

/-- **The binary64 `sin_in` without FMA, with its fast path** (axiom `Mathri.TMD.sin_in_tmd`). -/
theorem s64InNfFastFn_spec (name : String) : SinSpec64In (s64InNfFastFn name).run :=
  s64InFnG_spec (nfFastZIR_eval (kerCall_eval _ (nfKerZIR_eval _)))
    (nfFastZ_ok (nfKerZ_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok))
    (fun ρ _ hw hx hlo => accInCall_eval _ ρ hw hx hlo) name

end Mathri.NoFma
