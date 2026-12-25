/-
The accurate path of `log |Γ|` in MathriIR, up to the value `(V, E)` of `Mathri.Lgamma.lgL`
(`log |Γ(x)| ≈ V·2^(E - 192)`), shared by `lgamma` and `tgamma`.

`lgEngineIR D fin Γ` reads five words on top of the context (from the top: `lt`, `lx`, `wt`,
`r`, `w`; see `LgIn`), branches on the path of `x` and calls `fin` on the straight-line word
program of that path, which leaves the registers of `V` (8 limbs, two's complement) and the word
of `E`. `lgEngineIR_eval` says that any `fin` whose chain means the same result for every program
leaving `(V, E)` gives that result.
-/
module

public import Mathri.Lgamma.F64.CR.LinPath
public import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The branches -/

/-- The index of the zero cell of `|x|`. -/
def lgZidxGen : Gen ℕ := do
  let w ⇐ Gen.noted "Index of the zero cell of |x| (near a zero of log|Gamma|), 28 if none." <|
    Gen.emit (.inp 4)
  let m ⇐ Gen.emit (.const (ow (2 ^ 63 - 1)))
  let a ⇐ Gen.emit (.and w m)
  gZIdx a

/-- `lgZidxGen` as an expression. -/
def lgZidxE (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (lgZidxGen 0).1 (lgZidxGen 0).2

/-- **The accurate path of `log |Γ|`** up to `(V, E)`, continued by `fin`. -/
def lgEngineIR (D : PAccData) {t : Ty} {Γ : List Ty} (fin : Gen (List ℕ × ℕ) → Exp Γ t) :
    Exp Γ t :=
  let a : Exp Γ .u64 := .and (wordAt Γ 4) (.word (ow (2 ^ 63 - 1)))
  let half : Exp Γ .u64 := .word (ow 0x3fe0000000000000)
  let thirty2 : Exp Γ .u64 := .word (ow 0x4040000000000000)
  .ite (.ult (.word (ow (2 ^ 63 - 1))) (wordAt Γ 4))
    (.ite (.ult (lgZidxE Γ) (.word (ow 28))) (fin lgPZero)
      (.ite (.ult a half) (fin (lgPSmall D))
        (.ite (.ult a thirty2) (fin (lgPReflC D)) (fin (lgPReflS D)))))
    (.ite (.ult a thirty2) (.ite (.ult a half) (fin (lgPSmall D)) (fin lgPCell))
      (fin (lgPStir D)))

theorem lgEngineIR_hasFail (D : PAccData) {t : Ty} {Γ : List Ty}
    (fin : Gen (List ℕ × ℕ) → Exp Γ t) (h : ∀ P, (fin P).hasFail = false) :
    (lgEngineIR D fin).hasFail = false := by
  have hz : (lgZidxE Γ).hasFail = false := compile_nf _ (fun _ _ x => x) _ _ _
  have hw : (wordAt Γ 4).hasFail = false := by unfold wordAt; split <;> rfl
  simp only [lgEngineIR, Exp.hasFail, h, hz, hw, Bool.or_self]

/-! ## The programs mean the model -/

private theorem lgZidxE_eval (pool : ℕ → Binary32) {Γ : List Ty} (ρ : Env Γ) {w r wt lx lt : ℕ}
    (hρ : LgEnv ρ w r wt lx lt) (hw : w < 2 ^ 64) :
    (lgZidxE Γ).evalP pool ρ = ow (zIdxM (w % 2 ^ 63)) := by
  have hS : Spec ρ lgZidxGen (fun vs => vs = [])
      (fun o vs => Has vs o (ow (zIdxM (w % 2 ^ 63)))) := by
    unfold lgZidxGen
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := ow w) (fun _ _ => by exact hρ.w) fun wr vs1 e1 hwr => ?_
    refine Spec.emit_step (w := ow (2 ^ 63 - 1)) (fun _ _ => rfl) fun m vs2 e2 hm => ?_
    refine Spec.emit_step (w := ow (w % 2 ^ 63))
      (fun vs hv => by
        rw [sem_and (hwr.mono (by ext_tac)) (hm.mono hv), ow_and hw (by norm_num)])
      fun ar vs3 e3 ha => ?_
    exact Spec.last (gZIdx_spec ρ (A := w % 2 ^ 63)
        (lt_trans (Nat.mod_lt _ (by positivity)) (by norm_num)))
      (fun vs hv => ha.mono hv) fun _ _ _ h => h
  unfold lgZidxE
  generalize hG : lgZidxGen 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = ow (zIdxM (w % 2 ^ 63)))
    fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

/-- **The accurate path of `log |Γ|`**: if the continuation means `res` on every program that
leaves `lgV D w r wt`, so does the engine. -/
theorem lgEngineIR_eval (pool : ℕ → Binary32) {D : PAccData} (hD : LgData D) {t : Ty}
    {Γ : List Ty} (fin : Gen (List ℕ × ℕ) → Exp Γ t) (ρ : Env Γ) {w r wt lx lt : ℕ}
    (hρ : LgEnv ρ w r wt lx lt) (hin : LgIn w r wt lx lt) (res : t.denote)
    (hfin : ∀ P, Spec ρ P (fun vs => vs = []) (LgPost (lgV D w r wt)) →
      (fin P).evalP pool ρ = res) :
    (lgEngineIR D fin).evalP pool ρ = res := by
  have hw := hin.w64
  set a := w % 2 ^ 63 with ha
  have ha63 : a < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  have hm63 : (2 ^ 63 - 1 : ℕ) < 2 ^ 64 := by norm_num
  have hA : (Exp.and (wordAt Γ 4) (.word (ow (2 ^ 63 - 1)))).evalP pool ρ = ow a := by
    change (wordAt Γ 4).evalP pool ρ &&& ow (2 ^ 63 - 1) = ow a
    rw [wordAt_eval, hρ.w, ow_and hw (by norm_num)]
  have cneg : (Exp.ult (.word (ow (2 ^ 63 - 1))) (wordAt Γ 4)).evalP pool ρ =
      decide (2 ^ 63 ≤ w) := by
    change decide ((ow (2 ^ 63 - 1)).toNat < ((wordAt Γ 4).evalP pool ρ).toNat) = _
    rw [wordAt_eval, hρ.w, ow_toNat hm63, ow_toNat hw, decide_eq_decide]; omega
  have cz : (Exp.ult (lgZidxE Γ) (.word (ow 28))).evalP pool ρ = decide (zIdxM a < 28) := by
    change decide (((lgZidxE Γ).evalP pool ρ).toNat < (ow 28).toNat) = _
    have hz := zIdxM_le a
    rw [lgZidxE_eval pool ρ hρ hw, ← ha, ow_toNat (by omega), ow_toNat (by norm_num)]
  have clt : ∀ b : ℕ, b < 2 ^ 64 →
      (Exp.ult (.and (wordAt Γ 4) (.word (ow (2 ^ 63 - 1)))) (.word (ow b))).evalP pool ρ =
        decide (a < b) := by
    intro b hb
    change decide (((Exp.and (wordAt Γ 4) (.word (ow (2 ^ 63 - 1)))).evalP pool ρ).toNat <
      (ow b).toNat) = _
    rw [hA, ow_toNat (by omega), ow_toNat hb]
  have ite_ev : ∀ (c : Exp Γ .bool) (x y : Exp Γ t),
      (Exp.ite c x y).evalP pool ρ = if c.evalP pool ρ then x.evalP pool ρ else y.evalP pool ρ :=
    fun _ _ _ => rfl
  unfold lgEngineIR
  dsimp only
  simp only [ite_ev, cneg, cz, clt 0x3fe0000000000000 (by norm_num),
    clt 0x4040000000000000 (by norm_num), decide_eq_true_eq]
  -- the model, path by path
  have hxf : wFix w = if 2 ^ 63 ≤ w then -(magW a : ℤ) else (magW a : ℤ) := wFix_eq w
  have hwme : wME w = (decide (2 ^ 63 ≤ w), wM a, (wE a : ℤ) - 1075) := wME_eq w
  by_cases hn : 2 ^ 63 ≤ w
  · rw [ite_eq_left hn]
    rw [ite_eq_left hn] at hxf
    by_cases hz : zIdxM a < 28
    · rw [ite_eq_left hz]
      refine hfin _ ?_
      have e : lgV D w r wt = (let z := F64.CR.AccData.zcells.getD (zIdxM a) []
          zVal z (-(magW a : ℤ) * 2 ^ (z.getD 0 0).toNat - z.getD 1 0), 0) := by
        unfold lgV lgL
        dsimp only
        rw [hxf, zc_neg, ite_eq_left hz]
      rw [e]
      exact lgPZero_spec ρ hρ hw hz
    · rw [ite_eq_right hz]
      have hzn : (F64.CR.AccData.zcells.filterMap fun z => zEval z (wFix w)).head? = none := by
        rw [hxf, zc_neg, ite_eq_right hz]
      have h32 : ¬ (32 * 2 ^ 192 : ℤ) ≤ wFix w := by rw [hxf]; omega
      have h191 : ¬ (2 ^ 191 : ℤ) ≤ wFix w := by rw [hxf]; omega
      by_cases hh : a < 0x3fe0000000000000
      · rw [ite_eq_left hh]
        refine hfin _ ?_
        have hs : (-2 ^ 191 : ℤ) < wFix w := by
          have : (magW a : ℤ) < 2 ^ 191 := by exact_mod_cast magW_lt_half hh
          rw [hxf]; omega
        have e : lgV D w r wt = (gEval (2 ^ 192 + wFix w).toNat - lgLn D a, 0) := by
          unfold lgV lgL
          dsimp only
          rw [hzn]
          dsimp only
          rw [ite_eq_right h32, ite_eq_right h191, ite_eq_left hs]
        rw [e]
        exact lgPSmall_spec ρ hD hρ hin hh
      · rw [ite_eq_right hh]
        have hs : ¬ (-2 ^ 191 : ℤ) < wFix w := by
          have : (2 ^ 191 : ℤ) ≤ magW a := by exact_mod_cast magW_ge_half (not_lt.1 hh)
          rw [hxf]; omega
        have hneg : (-wFix w) = (magW a : ℤ) := by rw [hxf, neg_neg]
        have e : lgV D w r wt = (gEval (2 ^ 192 + wFix wt).toNat +
            gEval (2 ^ 192 - wFix wt).toNat - lgLn D (wt % 2 ^ 63) -
            (if (32 * 2 ^ 192 : ℤ) ≤ magW a then
              (stirV (wM a) ((wE a : ℤ) - 1075) (lgRho a r) (lgLn D a) true).1
            else gEval (2 ^ 192 - wFix w).toNat), 0) := by
          unfold lgV lgL
          dsimp only
          rw [hzn]
          dsimp only
          rw [ite_eq_right h32, ite_eq_right h191, ite_eq_right hs, hneg, ← ha]
          have hwa : wME a = (decide (2 ^ 63 ≤ a), wM a, (wE a : ℤ) - 1075) := by
            rw [wME_eq, Nat.mod_eq_of_lt ha63]
          rw [hwa]
        by_cases ht : a < 0x4040000000000000
        · rw [ite_eq_left ht]
          refine hfin _ ?_
          have hm : ¬ (32 * 2 ^ 192 : ℤ) ≤ magW a := by
            have : (magW a : ℤ) < 32 * 2 ^ 192 := by exact_mod_cast magW_lt_32 ht
            omega
          have eA : (2 ^ 192 - wFix w).toNat = 2 ^ 192 + magW a := by
            rw [hxf, sub_neg_eq_add]
            exact Int.toNat_natCast (2 ^ 192 + magW a)
          rw [e, ite_eq_right hm, eA]
          exact lgPReflC_spec ρ hD hρ hin hn (not_lt.1 hh) hz ht
        · rw [ite_eq_right ht]
          refine hfin _ ?_
          have hm : (32 * 2 ^ 192 : ℤ) ≤ magW a := by
            exact_mod_cast magW_ge_32 (not_lt.1 ht)
          rw [e, ite_eq_left hm]
          exact lgPReflS_spec ρ hD hρ hin hn hz (not_lt.1 ht)
  · rw [ite_eq_right hn]
    rw [ite_eq_right hn] at hxf
    have hzn : (F64.CR.AccData.zcells.filterMap fun z => zEval z (wFix w)).head? = none :=
      zc_nonneg (by rw [hxf]; exact Int.natCast_nonneg _)
    have haw : a = w := Nat.mod_eq_of_lt (by omega)
    by_cases ht : a < 0x4040000000000000
    · rw [ite_eq_left ht]
      have h32 : ¬ (32 * 2 ^ 192 : ℤ) ≤ wFix w := by
        have : (magW a : ℤ) < 32 * 2 ^ 192 := by exact_mod_cast magW_lt_32 ht
        rw [hxf]; omega
      by_cases hh : a < 0x3fe0000000000000
      · rw [ite_eq_left hh]
        refine hfin _ ?_
        have m : (magW a : ℤ) < 2 ^ 191 := by exact_mod_cast magW_lt_half hh
        have h191 : ¬ (2 ^ 191 : ℤ) ≤ wFix w := by rw [hxf]; omega
        have hs : (-2 ^ 191 : ℤ) < wFix w := by rw [hxf]; omega
        have e : lgV D w r wt = (gEval (2 ^ 192 + wFix w).toNat - lgLn D a, 0) := by
          unfold lgV lgL
          dsimp only
          rw [hzn]
          dsimp only
          rw [ite_eq_right h32, ite_eq_right h191, ite_eq_left hs]
        rw [e]
        exact lgPSmall_spec ρ hD hρ hin hh
      · rw [ite_eq_right hh]
        refine hfin _ ?_
        have m : (2 ^ 191 : ℤ) ≤ magW a := by exact_mod_cast magW_ge_half (not_lt.1 hh)
        have h191 : (2 ^ 191 : ℤ) ≤ wFix w := by rw [hxf]; exact m
        have e : lgV D w r wt = (gEval (magW a), 0) := by
          unfold lgV lgL
          dsimp only
          rw [hzn]
          dsimp only
          rw [ite_eq_right h32, ite_eq_left h191, hxf, Int.toNat_natCast]
        rw [e]
        exact lgPCell_spec ρ hρ hw (not_lt.1 hh) ht
    · rw [ite_eq_right ht]
      refine hfin _ ?_
      have h32 : (32 * 2 ^ 192 : ℤ) ≤ wFix w := by
        rw [hxf]; exact_mod_cast magW_ge_32 (not_lt.1 ht)
      have e : lgV D w r wt =
          ((stirV (wM a) ((wE a : ℤ) - 1075) (lgRho a r) (lgLn D a) false).1,
            (stirV (wM a) ((wE a : ℤ) - 1075) (lgRho a r) (lgLn D a) false).2) := by
        unfold lgV lgL
        dsimp only
        rw [hzn]
        dsimp only
        rw [ite_eq_left h32, hwme, ← ha, ← haw]
      rw [e]
      exact lgPStir_spec ρ hD hρ hin (not_lt.1 ht)

end Mathri.Lgamma
