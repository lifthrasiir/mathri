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
public import Mathri.IR.LinInline
public import Mathri.IR.LinNoFail
import all Mathri.IR.LinInline
import all Mathri.IR.LinNoFail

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

/-! ## The engine as a C function

`lgEngineC D fin` calls `lg_engine`, which leaves the 8 limbs of `V` and the word of `E`
(`lgEngTup`), and continues with `fin`, whose word programs read them back as inputs (`gEngIn`): the
paths are printed once, whatever follows them and however many programs do. -/

/-- The registers of `(V, E)`. -/
def lgRegs (o : List ℕ × ℕ) : List ℕ :=
  [o.1.getD 0 0, o.1.getD 1 0, o.1.getD 2 0, o.1.getD 3 0, o.1.getD 4 0, o.1.getD 5 0,
    o.1.getD 6 0, o.1.getD 7 0, o.2]

/-- A path program that returns `(V, E)` as a tuple of 9 words. -/
def lgEngTup (Γ : List Ty) (P : Gen (List ℕ × ℕ)) : Exp Γ (.tup (List.replicate 9 .u64)) :=
  compileT stdPol (fun Γ' m σ => tupE Γ' m σ (lgRegs (P 0).2)) Γ (P 0).1

/-- The registers of `(V, E)` read back from the 9 words on top of the context. -/
def gEngIn : Gen (List ℕ × ℕ) := do
  let a0 ⇐ Gen.emit (.inp 8)
  let a1 ⇐ Gen.emit (.inp 7)
  let a2 ⇐ Gen.emit (.inp 6)
  let a3 ⇐ Gen.emit (.inp 5)
  let a4 ⇐ Gen.emit (.inp 4)
  let a5 ⇐ Gen.emit (.inp 3)
  let a6 ⇐ Gen.emit (.inp 2)
  let a7 ⇐ Gen.emit (.inp 1)
  let e ⇐ Gen.emit (.inp 0)
  return ([a0, a1, a2, a3, a4, a5, a6, a7], e)

/-- The body of `lg_engine`, on the parameters `w`, `r`, `wt`, `lx`, `lt`. -/
def lgEngBody (D : PAccData) :
    Exp (wordsCtx 5 []) (.tup (List.replicate 9 .u64)) :=
  lgEngineIR D (lgEngTup _)

/-- **The accurate path of `log |Γ|`** as the C function `lg_engine`, continued by `fin`. -/
def lgEngineC (D : PAccData) {t : Ty} {Γ : List Ty} (fin : Exp (wordsCtx 9 Γ) t) : Exp Γ t :=
  .unpack (ts := List.replicate 9 .u64)
    (.call (ps := List.replicate 5 .u64) (params := ["w", "r", "wt", "lx", "lt"]) "lg_engine" .cold
      (lgEngBody D)
      (.tcons (wordAt Γ 4) (.tcons (wordAt Γ 3) (.tcons (wordAt Γ 2) (.tcons (wordAt Γ 1)
        (.tcons (wordAt Γ 0) .tnil))))))
    fin (names := ["v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "e"])

theorem lgEngineC_hasFail (D : PAccData) {t : Ty} {Γ : List Ty} (fin : Exp (wordsCtx 9 Γ) t)
    (h : fin.hasFail = false) : (lgEngineC D fin).hasFail = false := by
  have hb : (lgEngBody D).hasFail = false := lgEngineIR_hasFail D _ fun P => by
    unfold lgEngTup
    rw [compileT_eq]
    exact compileI_nf _ _ _ _ (fun _ _ _ => tupE_nf _ _ _ _) _ _ _ _
  have hw : ∀ j, (wordAt Γ j).hasFail = false := fun j => by unfold wordAt; split <;> rfl
  simp only [lgEngineC, Exp.hasFail, hb, hw, h, Bool.or_self]

/-- Limbs from their values. -/
theorem LV.ofLimbs {vs : List (BitVec 64)} : ∀ (l : List ℕ) {v : ℕ}, v < 2 ^ (32 * l.length) →
    (∀ k < l.length, Has vs (l.getD k 0) (ow (v / 2 ^ (32 * k) % 2 ^ 32))) → LV vs l l.length v
  | [], v, hv, _ => by
      refine ⟨by simp [Limbs], rfl, ?_⟩
      have : v = 0 := by simpa using hv
      rw [this]; rfl
  | i :: l, v, hv, h => by
      have h0 := h 0 (by simp)
      simp only [List.getD_cons_zero, Nat.mul_zero, pow_zero, Nat.div_one] at h0
      have hl : (i :: l).length = l.length + 1 := rfl
      rw [hl, Nat.mul_succ, Nat.pow_add] at hv
      have ih := LV.ofLimbs (vs := vs) l (v := v / 2 ^ 32)
        ((Nat.div_lt_iff_lt_mul (by positivity)).2 hv) fun k hk => by
          have := h (k + 1) (by simp; omega)
          rwa [List.getD_cons_succ, Nat.mul_succ, Nat.add_comm, Nat.pow_add,
            ← Nat.div_div_eq_div_mul] at this
      have e0 : (vs.getD i 0).toNat = v % 2 ^ 32 := by rw [h0.2, ow_toNat (by omega)]
      refine ⟨Limbs.cons.2 ⟨⟨h0.1, by rw [e0]; omega⟩, ih.1⟩, by rw [hl, ih.2.1], ?_⟩
      rw [lval, ih.2.2, e0]; omega

/-- The 9 words of `(V, E) = v`. -/
def lgTupV (v : ℤ × ℕ) : Ty.denoteL (List.replicate 9 .u64) :=
  let l (k : ℕ) : BitVec 64 := ow (w256 v.1 / 2 ^ (32 * k) % 2 ^ 32)
  (l 0, l 1, l 2, l 3, l 4, l 5, l 6, l 7, ow v.2, ())

private theorem lgEngTup_eval (pool : ℕ → Binary32) {Γ : List Ty} (ρ : Env Γ)
    (P : Gen (List ℕ × ℕ)) {v : ℤ × ℕ} (hP : Spec ρ P (fun vs => vs = []) (LgPost v)) :
    (lgEngTup Γ P).evalP pool ρ = lgTupV v := by
  unfold lgEngTup
  have h0 := hP [] rfl
  rw [List.length_nil] at h0
  generalize P 0 = G at h0 ⊢
  obtain ⟨ws, hrun, h1, h2⟩ := h0
  rw [List.nil_append] at hrun h1 h2
  refine compileT_spec pool _ ρ
    (fun u : Ty.denote (.tup (List.replicate 9 .u64)) => u = lgTupV v) _ _ fun Γ' _ _ _ ρ' _ hr hi => ?_
  change (tupE Γ' _ _ (lgRegs G.2)).evalP pool ρ' = lgTupV v
  rw [tupE_eval pool hr hi, hrun]
  have hk : ∀ k < 8, ws.getD (G.2.1.getD k 0) 0 = ow (w256 v.1 / 2 ^ (32 * k) % 2 ^ 32) :=
    fun k h => (h1.1.limb h).2
  simp only [lgRegs, tupOf, lgTupV, hk 0 (by norm_num), hk 1 (by norm_num), hk 2 (by norm_num),
    hk 3 (by norm_num), hk 4 (by norm_num), hk 5 (by norm_num), hk 6 (by norm_num),
    hk 7 (by norm_num), h2.2]

private theorem gEngIn_spec {Γ : List Ty} (ρ : Env Γ) {v : ℤ × ℕ} (hv : |v.1| < 2 ^ 255) :
    Spec (Env.pushT (ts := List.replicate 9 .u64) (lgTupV v) ρ) gEngIn (fun vs => vs = [])
      (LgPost v) := by
  set ρ' := Env.pushT (ts := List.replicate 9 .u64) (lgTupV v) ρ with hρ'
  have w0 : ρ'.word 0 = ow v.2 := rfl
  have w1 : ρ'.word 1 = ow (w256 v.1 / 2 ^ (32 * 7) % 2 ^ 32) := rfl
  have w2 : ρ'.word 2 = ow (w256 v.1 / 2 ^ (32 * 6) % 2 ^ 32) := rfl
  have w3 : ρ'.word 3 = ow (w256 v.1 / 2 ^ (32 * 5) % 2 ^ 32) := rfl
  have w4 : ρ'.word 4 = ow (w256 v.1 / 2 ^ (32 * 4) % 2 ^ 32) := rfl
  have w5 : ρ'.word 5 = ow (w256 v.1 / 2 ^ (32 * 3) % 2 ^ 32) := rfl
  have w6 : ρ'.word 6 = ow (w256 v.1 / 2 ^ (32 * 2) % 2 ^ 32) := rfl
  have w7 : ρ'.word 7 = ow (w256 v.1 / 2 ^ (32 * 1) % 2 ^ 32) := rfl
  have w8 : ρ'.word 8 = ow (w256 v.1 / 2 ^ (32 * 0) % 2 ^ 32) := rfl
  clear_value ρ'
  unfold gEngIn
  refine Spec.start fun vs0 _ => ?_
  refine Spec.emit_step (fun _ _ => by exact w8) fun a0 vs1 e1 h0 => ?_
  refine Spec.emit_step (fun _ _ => by exact w7) fun a1 vs2 e2 h1 => ?_
  refine Spec.emit_step (fun _ _ => by exact w6) fun a2 vs3 e3 h2 => ?_
  refine Spec.emit_step (fun _ _ => by exact w5) fun a3 vs4 e4 h3 => ?_
  refine Spec.emit_step (fun _ _ => by exact w4) fun a4 vs5 e5 h4 => ?_
  refine Spec.emit_step (fun _ _ => by exact w3) fun a5 vs6 e6 h5 => ?_
  refine Spec.emit_step (fun _ _ => by exact w2) fun a6 vs7 e7 h6 => ?_
  refine Spec.emit_step (fun _ _ => by exact w1) fun a7 vs8 e8 h7 => ?_
  refine Spec.emit_step (fun _ _ => by exact w0) fun e vs9 e9 he => ?_
  refine Spec.ret fun vs hx => ⟨⟨LV.ofLimbs _ (w256_lt _) fun k hk => ?_, hv⟩, he.mono hx⟩
  have hk8 : k < 8 := hk
  interval_cases k
  · exact h0.mono (by ext_tac)
  · exact h1.mono (by ext_tac)
  · exact h2.mono (by ext_tac)
  · exact h3.mono (by ext_tac)
  · exact h4.mono (by ext_tac)
  · exact h5.mono (by ext_tac)
  · exact h6.mono (by ext_tac)
  · exact h7.mono (by ext_tac)

/-- **The engine as a C function**: if the continuation means `res` whenever its inputs are those
of `lgV D w r wt`, so does the whole. -/
theorem lgEngineC_eval (pool : ℕ → Binary32) {D : PAccData} (hD : LgData D) {t : Ty}
    {Γ : List Ty} (fin : Exp (wordsCtx 9 Γ) t) (ρ : Env Γ) {w r wt lx lt : ℕ}
    (hρ : LgEnv ρ w r wt lx lt) (hin : LgIn w r wt lx lt) (res : t.denote)
    (hfin : ∀ ρ' : Env (wordsCtx 9 Γ),
      Spec ρ' gEngIn (fun vs => vs = []) (LgPost (lgV D w r wt)) → fin.evalP pool ρ' = res) :
    (lgEngineC D fin).evalP pool ρ = res := by
  have h5 : LgEnv (Env.pushT (ts := List.replicate 5 .u64)
      (ρ.word 4, ρ.word 3, ρ.word 2, ρ.word 1, ρ.word 0, ()) .nil) w r wt lx lt :=
    ⟨hρ.lt, hρ.lx, hρ.wt, hρ.r, hρ.w⟩
  have hc : (lgEngBody D).evalP pool (Env.pushT (ts := List.replicate 5 .u64)
      (ρ.word 4, ρ.word 3, ρ.word 2, ρ.word 1, ρ.word 0, ()) .nil) = lgTupV (lgV D w r wt) :=
    lgEngineIR_eval pool hD _ _ h5 hin _ fun P hP => lgEngTup_eval pool _ P hP
  -- some path runs, so its postcondition bounds `V`
  have hV : |(lgV D w r wt).1| < 2 ^ 255 := by
    by_contra hn
    have key : ∀ b : Bool, (lgEngineIR D (t := .bool) (Γ := Γ) fun _ => .bconst false).evalP pool ρ =
        b := fun b => lgEngineIR_eval pool hD (t := .bool) _ ρ hρ hin b fun P hP => by
      obtain ⟨_, _, h⟩ := hP [] rfl
      exact absurd h.1.2 hn
    exact absurd ((key true).symm.trans (key false)) (by decide)
  have hw := wordAt_eval pool ρ
  unfold lgEngineC
  generalize lgEngBody D = B at hc ⊢
  have e : ∀ B : Exp (wordsCtx 5 []) (.tup (List.replicate 9 .u64)),
      (Exp.unpack (ts := List.replicate 9 .u64)
        (.call (ps := List.replicate 5 .u64) (params := ["w", "r", "wt", "lx", "lt"]) "lg_engine" .cold B
          (.tcons (wordAt Γ 4) (.tcons (wordAt Γ 3) (.tcons (wordAt Γ 2) (.tcons (wordAt Γ 1)
            (.tcons (wordAt Γ 0) .tnil)))))) fin
        (names := ["v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "e"])).evalP pool ρ = fin.evalP pool
      (Env.pushT (ts := List.replicate 9 .u64) (B.evalP pool
        (Env.pushT (ts := List.replicate 5 .u64) ((wordAt Γ 4).evalP pool ρ,
          (wordAt Γ 3).evalP pool ρ, (wordAt Γ 2).evalP pool ρ, (wordAt Γ 1).evalP pool ρ,
          (wordAt Γ 0).evalP pool ρ, ()) .nil)) ρ) := fun _ => rfl
  rw [e, hw, hw, hw, hw, hw, hc]
  exact hfin _ (gEngIn_spec ρ hV)

end Mathri.Lgamma
