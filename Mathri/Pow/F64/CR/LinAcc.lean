/-
The accurate path of the correctly rounded binary64 `pow` as one straight-line word program
(`gPow`): from the word `W` of `x > 0` as the binary64 `log2` passes it (`l64AccW`) and the word
`wy` of `y`, the word `paAcc D W wy`:

    the reduction of `log2` (`Mathri.Log2.gRed`), then `S1`, `S2` in 11 limbs (`gPLog`);
    `Toff` in 9 limbs (`gPT`);
    `R` in 9 limbs (`gPExp`);
    the word (`gPOut`), from `R` and the top limb of `Toff`.

It is printed as the cold C function `pow_accurate` (`paAccCall`).
-/
import Mathri.IR.LinInline
import Mathri.Pow.F64.CR.LinOut

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin
open Mathri.Log2 (ow ow_toNat l64HorOK l64AccRed l64AccRed_bounds l64W gRed gRed_spec)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## What the word program needs -/

/-- What the word program needs of the data. -/
def paLinOK (D : PAccData) : Bool :=
  (List.range 128).all (fun i => decide (D.Rn.getD i 0 < 2 ^ 64) && decide (D.Lam.getD i 0 < 2 ^ 340)) &&
    l64HorOK D.C && paHorLinOK D.C &&
    (List.range 64).all (fun i => decide (D.A0.getD i 0 < 2 ^ 256) && decide (D.A1.getD i 0 < 2 ^ 256)) &&
    paHorELinOK D.E

theorem paLinOK_spec {D : PAccData} (h : paLinOK D = true) :
    (∀ i < 128, D.Rn.getD i 0 < 2 ^ 64 ∧ D.Lam.getD i 0 < 2 ^ 340) ∧ l64HorOK D.C = true ∧
      paHorLinOK D.C = true ∧ (∀ i < 64, D.A0.getD i 0 < 2 ^ 256 ∧ D.A1.getD i 0 < 2 ^ 256) ∧
      paHorELinOK D.E = true := by
  simp only [paLinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- What the word program needs of `W` and `wy`: `|w|·2^128 ≤ 2^120`, the exponent of `y` in
`[953, 1086]`, and `T < 2^267`. -/
def PPre (D : PAccData) (W wy : ℕ) : Prop :=
  (l64W ((l64AccRed W).2.2 * D.Rn.getD (l64AccRed W).2.1 0)).1 ≤ 2 ^ 120 ∧
    953 ≤ wy / 2 ^ 52 % 2048 ∧ wy / 2 ^ 52 % 2048 ≤ 1086 ∧
    paTAbs (paLog D W).1 (paLog D W).2 wy < 2 ^ 267

/-! ## The program -/

/-- The accurate path, from the words `xb` of `W` and `yb` of `wy`. -/
def gPow (D : PAccData) (xb yb : ℕ) : Gen ℕ := do
  let r ← gRed xb
  let k ← gPLog D r.1 r.2.1 r.2.2
  let Tf ← gPT k.2.2.1 k.2.2.2 k.1 k.2.1 yb
  let R ← gPExp k.2.2.1 D Tf
  gPOut k.2.2.1 k.2.2.2 R (Tf.getD 8 0)

theorem paToff_lt {S1 S2 wy : ℕ} (h : paTAbs S1 S2 wy < 2 ^ 267) : paToff S1 S2 wy < 2 ^ 268 := by
  unfold paToff; split_ifs <;> omega

/-- **The accurate path as a word program.** -/
theorem gPow_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : PAccData} (hL : paLinOK D = true)
    {xb yb Wn Wy : ℕ} (hW : Wn < 2 ^ 64) (hWy : Wy < 2 ^ 64) (hP : PPre D Wn Wy) :
    Spec ρ₀ (gPow D xb yb) (fun vs => Has vs xb (ow Wn) ∧ Has vs yb (ow Wy))
      (fun o vs => Has vs o (ow (paAcc D Wn Wy))) := by
  obtain ⟨hT, hH, hHL, hA, hE⟩ := paLinOK_spec hL
  obtain ⟨ha, hbe1, hbe2, hTlt⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  unfold gPow
  refine Spec.start fun vs0 ⟨hx, hy⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW) (fun vs hv => hx.mono hv) fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gPLog_spec ρ₀ (fun i hi => (hT i hi).1) (fun i hi => (hT i hi).2) hH hHL hK hJ hZ ha)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  rw [← paLog_S] at hk3 hk6
  refine Spec.gen_step (gPT_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) (wy := yb) hWy hk2 hk5 hbe1 hbe2)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hk1 hv, Limbs.mono hk4 hv, hy.mono (by ext_tac), by
      rw [lval_mono hk1 hv, lval_mono hk4 hv, hk3, hk6]; exact hTlt.le⟩)
    fun Tf vs3 e3 ⟨hT1, hT2, hT3⟩ => ?_
  rw [lval_mono hk1 e3, lval_mono hk4 e3, hk3, hk6, ← paT] at hT3
  set TO := paT D Wn Wy with hTO
  have hTOlt : TO < 2 ^ 268 := paToff_lt hTlt
  refine Spec.gen_step (gPExp_spec ρ₀ (mask := k.2.2.1) (fun i hi => (hA i hi).1) (fun i hi => (hA i hi).2) hE hT2)
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hT1 hv⟩)
    fun R vs4 e4 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hT1 e4, hT3] at hR3
  have hie := limb_has hT1 (k := 8) (by omega)
  rw [hT3, Nat.mod_eq_of_lt (by omega : TO / 2 ^ (32 * 8) < 2 ^ 32)] at hie
  refine Spec.last (gPOut_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) hR2 (IE := TO / 2 ^ 256) (by omega))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hR1 hv,
      by rw [lval_mono hR1 hv]; exact hR4, hie.mono (by ext_tac)⟩)
    fun o vs hv ho => ?_
  rw [lval_mono hR1 hv, hR3] at ho
  exact ho

/-! ## MathriIR -/

/-- The accurate path on the input words `inp 0` (`W`) and `inp 1` (`wy`). -/
def gPowX (D : PAccData) : Gen ℕ := do
  let xb ← Gen.emit (.inp 0)
  let yb ← Gen.emit (.inp 1)
  gPow D xb yb

/-- The accurate path of `pow` as MathriIR, on the two words on top of the context. -/
def paAccIR (D : PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gPowX D 0).1 (gPowX D 0).2

theorem paAcc_lt64 {D : PAccData} (W wy : ℕ) (h : paTAbs (paLog D W).1 (paLog D W).2 wy < 2 ^ 267)
    (hR : paExp D (paT D W wy) < 7 * 2 ^ 256) : paAcc D W wy < 2 ^ 64 := by
  have := paToff_lt h
  exact paOut_lt64 hR (by unfold paT at *; omega)

/-- **The accurate path of `pow` in MathriIR**: on the words `W`, `wy` on top of the context, under
`PPre`, the word `paAcc D W wy` (modulo `2^64`). -/
theorem paAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : PAccData} (hL : paLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {wx wy : BitVec 64} (h0 : ρ.word 0 = wx) (h1 : ρ.word 1 = wy)
    (hP : PPre D wx.toNat wy.toNat) :
    (paAccIR D Γ).evalP pool ρ = ow (paAcc D wx.toNat wy.toNat) := by
  have hS : Spec ρ (gPowX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (paAcc D wx.toNat wy.toNat))) := by
    unfold gPowX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wx) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wy) (fun _ _ => by rw [← h1]; rfl) fun yb vs2 e2 hyb => ?_
    have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
    exact Spec.last (gPow_spec ρ hL wx.isLt wy.isLt hP)
      (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac), by rw [ow']; exact hyb.mono hv⟩)
      fun _ _ _ h => h
  generalize hG : gPowX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold paAccIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = ow (paAcc D wx.toNat wy.toNat))
    fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

set_option compiler.extract_closed false in
/-- The accurate path of `pow` as the cold C function `pow_accurate`, on the words `W` and `wy`
(pushed last first, so that `W` is `inp 0`). -/
def paAccCall (D : PAccData) {Γ : List Ty} (ex ey : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) "pow_accurate" .cold (paAccIR D [.u64, .u64]) (.tcons ey (.tcons ex .tnil))

theorem paAccCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : PAccData} (hL : paLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) (ex ey : Exp Γ .u64)
    (hP : PPre D (ex.evalP pool ρ).toNat (ey.evalP pool ρ).toNat) :
    (paAccCall D ex ey).evalP pool ρ = ow (paAcc D (ex.evalP pool ρ).toNat (ey.evalP pool ρ).toNat) := by
  unfold paAccCall
  simp only [Exp.evalP]
  exact paAccIR_eval pool hL _ rfl rfl hP

end Mathri.Pow
