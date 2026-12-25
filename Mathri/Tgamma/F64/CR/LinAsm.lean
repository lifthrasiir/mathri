/-
`tgamma`'s accurate word program around the engine of `log |Γ(x)|`: `gTgAcc D eng` runs `eng`,
which leaves `V` (`log |Γ(x)|·2^192`) as a signed value in 8 limbs, then `tgCellA` on its sign and
magnitude (`gTgCell`); `tgAccWordIR` is that program in MathriIR.

`tgAccIR D` is the accurate path, the engine `Mathri.Lgamma.lgEngineIR` continued by it: it
computes `tg_accurate_word D w r wt` (`tgAccIR_eval`) and has no `fail` node (`tgAccIR_fails`).
-/
module

public import Mathri.Tgamma.F64.CR.LinTg
public import Mathri.Pow.F64.CR.LinAcc
public import Mathri.Lgamma.F64.CR.LinEngine
public import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.IR.Lin Mathri.Lgamma

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2500

/-- The engine, then the cell of `|Γ(x)|`. The engine leaves `V` as a signed value in 8 limbs
(`Mathri.Lgamma.SV`). -/
def gTgAcc (D : Pow.PAccData) (eng : Gen (List ℕ)) : Gen ℕ := do
  let v ⇐ eng
  let c ⇐ Gen.noted "Sign and magnitude of V = log|Gamma(x)| * 2^192, then the cell of |Gamma(x)|."
    gCst
  let r ⇐ gAbs c v
  gTgCell D c (r.2.take 7) r.1

theorem gTgAcc_spec (ρ₀ : Env Γ₀) {D : Pow.PAccData}
    (hA0 : ∀ i < 64, D.A0.getD i 0 < 2 ^ 256) (hA1 : ∀ i < 64, D.A1.getD i 0 < 2 ^ 256)
    (hE : Pow.paHorELinOK D.E = true) {eng : Gen (List ℕ)} {P : List (BitVec 64) → Prop}
    {V : ℤ} (hV : |V| < 2 ^ 202) (heng : Spec ρ₀ eng P (fun v vs => SV vs v V)) :
    Spec ρ₀ (gTgAcc D eng) P (fun o vs => Has vs o (ow (tgCellA D V))) := by
  unfold gTgAcc
  refine Spec.bind (Spec.NamedOf.spec heng) fun v => ?_
  refine Spec.start fun vs1 hv1 => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs2 e2 hc => ?_
  refine Spec.gen_step (gAbs_spec ρ₀ (c := c) (x := v) (a := V))
    (fun vs hv => ⟨hc.mono hv, hv1.mono (by ext_tac)⟩) fun r vs3 e3 ⟨hs, hm⟩ => ?_
  have hAb : V.natAbs < 2 ^ 202 := by
    rw [Int.abs_eq_natAbs] at hV; exact_mod_cast hV
  have h7 : LV vs3 (r.2.take 7) 7 V.natAbs :=
    hm.take 7 (by norm_num) (lt_trans hAb (by norm_num))
  have eS : (if 0 < (ow (if decide (V < 0) = true then 1 else 0)).toNat then -(V.natAbs : ℤ)
      else (V.natAbs : ℤ)) = V := by
    by_cases h : V < 0
    · simp only [h, decide_true, ite_true]
      rw [show (ow 1).toNat = 1 from rfl, ite_eq_left Nat.one_pos]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      rw [show (ow 0).toNat = 0 from rfl, ite_eq_right (Nat.lt_irrefl 0)]; omega
  refine Spec.last (gTgCell_spec ρ₀ hA0 hA1 hE (c := c) (A := r.2.take 7) (s := r.1)
      (A' := V.natAbs) (S := ow (if decide (V < 0) = true then 1 else 0)) hAb)
    (fun vs hv => ⟨hc.mono (by ext_tac), h7.mono hv, hs.mono hv⟩)
    fun o vs _ h => by rwa [eS] at h

/-! ## MathriIR -/

/-- The accurate word program of `tgamma` in MathriIR, the engine reading its inputs from `Γ`. -/
def tgAccWordIR (D : Pow.PAccData) (eng : Gen (List ℕ)) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gTgAcc D eng 0).1 (gTgAcc D eng 0).2

theorem tgAccWordIR_fails (pool : ℕ → FloatLib.Floats.Binary32) (D : Pow.PAccData)
    (eng : Gen (List ℕ)) {Γ : List Ty} (ρ : Env Γ) :
    (tgAccWordIR D eng Γ).failsP pool ρ = false :=
  Exp.failsP_of_hasFail pool _ (Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

theorem tgAccWordIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : Pow.PAccData}
    (hL : Pow.paLinOK D = true) {eng : Gen (List ℕ)} {Γ : List Ty} (ρ : Env Γ) {V : ℤ}
    (hV : |V| < 2 ^ 202) (heng : Spec ρ eng (fun vs => vs = []) (fun v vs => SV vs v V)) :
    (tgAccWordIR D eng Γ).evalP pool ρ = ow (tgCellA D V) := by
  simp only [Pow.paLinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hL
  have hS := gTgAcc_spec ρ (D := D) (fun i hi => (hL.1.2 i hi).1) (fun i hi => (hL.1.2 i hi).2)
    hL.2 hV heng
  unfold tgAccWordIR
  generalize hG : gTgAcc D eng 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = ow (tgCellA D V))
    fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

/-! ## The accurate path -/

/-- **The accurate path of `tgamma`** on the words `w` of `x`, `r` of `RN(1/|x|)` and `wt` of
`x - round(x)`: the cell of `|Γ(x)|`. -/
def tg_accurate_word (D : Pow.PAccData) (w r wt : ℕ) : ℕ := tgCellA D (lgV D w r wt).1

/-- `tg_accurate_word` in MathriIR, on the input words of the engine (`Mathri.Lgamma.LgEnv`). -/
def tgAccIR (D : Pow.PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  lgEngineIR D fun P => tgAccWordIR D (P >>= fun o => pure o.1) Γ

theorem tgAccIR_fails (pool : ℕ → FloatLib.Floats.Binary32) (D : Pow.PAccData) {Γ : List Ty}
    (ρ : Env Γ) : (tgAccIR D Γ).failsP pool ρ = false :=
  Exp.failsP_of_hasFail pool _
    (lgEngineIR_hasFail D _ fun _ => Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-- `hV` follows from `lgL_spec` in `tgamma`'s range: `tgV_lt`. -/
theorem tgAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : Pow.PAccData} (hD : LgData D)
    {Γ : List Ty} (ρ : Env Γ) {w r wt lx lt : ℕ} (hρ : LgEnv ρ w r wt lx lt)
    (hin : LgIn w r wt lx lt) (hV : |(lgV D w r wt).1| < 2 ^ 202) :
    (tgAccIR D Γ).evalP pool ρ = ow (tg_accurate_word D w r wt) := by
  refine lgEngineIR_eval pool hD _ ρ hρ hin _ fun P hP => ?_
  refine tgAccWordIR_eval pool hD.lin ρ hV (Spec.bind hP fun o => ?_)
  exact Spec.pure fun _ h => h.1

/-- Below `2^53` in magnitude the engine's exponent is `0`. -/
theorem lgV_snd_eq_zero (D : Pow.PAccData) {w : ℕ} (r wt : ℕ)
    (hw : w % 2 ^ 63 < 0x4340000000000000) : (lgV D w r wt).2 = 0 := by
  have he : (wME w).2.2 ≤ 0 := by
    have : wE (w % 2 ^ 63) ≤ 1075 := by unfold wE; omega
    rw [wME_eq]; dsimp only; omega
  unfold lgV lgL
  dsimp only
  split
  · rfl
  · split_ifs <;> first | rfl | (unfold stirV; dsimp only; rw [ite_eq_left he])

/-- `|V| < 2^202` from the engine's error bound (`lgL_spec`) and `|L| ≤ 1000`, `L` the
logarithm (`log |Γ(x)| < 800` where `tgamma` takes it). -/
theorem tgV_lt (D : Pow.PAccData) {w : ℕ} (r wt : ℕ) (hw : w % 2 ^ 63 < 0x4340000000000000)
    {L : ℝ} (hL : |L| ≤ 1000)
    (hV : |((lgV D w r wt).1 : ℝ) * 2 ^ ((lgV D w r wt).2 : ℤ) / 2 ^ 192 - L| ≤ |L| / 2 ^ 124) :
    |(lgV D w r wt).1| < 2 ^ 202 := by
  rw [lgV_snd_eq_zero D r wt hw, Nat.cast_zero, zpow_zero, mul_one] at hV
  set V := (lgV D w r wt).1
  have h1 : |L| / 2 ^ 124 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hL.trans (by norm_num)
  have h2 : |(V : ℝ) / 2 ^ 192| ≤ 1001 := by
    have := abs_sub_abs_le_abs_sub ((V : ℝ) / 2 ^ 192) L
    linarith only [this, hV, h1, hL]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192), div_le_iff₀ (by positivity)] at h2
  have h3 : |(V : ℝ)| < 2 ^ 202 := lt_of_le_of_lt h2 (by norm_num)
  exact_mod_cast h3

end Mathri.Tgamma
