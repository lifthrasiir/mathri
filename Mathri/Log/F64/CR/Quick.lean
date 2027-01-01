/-
The fast path of the correctly rounded binary64 `log`, `log2` and `log10` with fewer operations than that of
`Mathri.Log.F64.CR.FastFn`, on the same kernel:

* in base 2 the front of `Mathri.Log.F64.CR.Base2`, without its products by `1` and `0`;
* Ziv's test compares `lb = h + (l - w) < h + (l + w) = ub` as numbers, not as words: no move to the integer
  registers (`w >= 0`, so that `lb <= ub`; `Mathri.Log.lfNear_test`).

`lf64QFn_cr` says of it what `lfFn_cr` says of the other.
-/
module

public import Mathri.Log.F64.CR.Base2
public import Mathri.Log.F64.CR.NoFma.Fn
public import Mathri.IR.Cold
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.P1.Spec
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log

open Mathri.Log.LFN Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `a` from `v`, `lo` and `t`: `lcrA` in round-to-nearest. -/
def lfAQ (e : Bool) (P : LFWords) (v lo t : Binary64) : Binary64 :=
  if e then lo else ExecFloat.Binary.fma v (d64 P.c0h) (-t) + ExecFloat.Binary.fma v (d64 P.c0l) lo

/-- **The kernel** of `lfCore` behind the front of `two`. -/
noncomputable def lfCoreQ (two e : Bool) (P : LFWords) (x : Binary64) : Binary64 × Binary64 :=
  lfHL P (lfV P x) (lcrSQ .nearest two P x) (lfT e P x)
    (lfAQ e P (lfV P x) (lcrLoQ .nearest two P x) (lfT e P x))

/-- The fast path of `cr`. -/
noncomputable def lf64MainQ (two e : Bool) (P : LFWords) (x slow : Binary64) : Binary64 :=
  let r := lfCoreQ two e P x
  let w := lfE P (lfV P x * lfV P x) r.1
  if r.1 + (r.2 - w) < r.1 + (r.2 + w) then slow else r.1 + r.2

/-! ## The programs -/

/-- The kernel bound around `body`: `[l, v2, h, …, x, …]`, `x` the variable 15 (`lfCoreIR`). -/
def lfCoreQIR (two e : Bool) (P : LFWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t) : Exp (.f64 :: Γ) t :=
  lfFrontQIR two P
    -- [lo, s, kf, v, …, x]
    (.let_ "v" (v# 3) (.let_ "s" (v# 2)
      (if e then .let_ "t" (v# 1) (.let_ "a" (v# 3) (lfHLIR P body))
      else .note (.rem "\nbase other than e: t + a = v times the slope c0h + c0l of the log at 1") <|
       .let_ "t" (.mul64 (v# 1) (.f64 P.c0h))
        (.let_ "a" (.add64 (.fma64 (v# 2) (.f64 P.c0h) (.neg64 (v# 0))) (.fma64 (v# 2) (.f64 P.c0l) (v# 3)))
          (lfHLIR P body)))))

theorem lfCoreQIR_eval (two e : Bool) (P : LFWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t) (pool : Nat → Binary32) (x : Binary64)
    (ρ : Env Γ) : (lfCoreQIR two e P body).evalP pool (.cons x ρ) = body.evalP pool
      (.cons (lfCoreQ two e P x).2 (.cons (lfV P x * lfV P x) (.cons (lfCoreQ two e P x).1
        (.cons (lfAQ e P (lfV P x) (lcrLoQ .nearest two P x) (lfT e P x)) (.cons (lfT e P x)
          (.cons (lcrSQ .nearest two P x) (.cons (lfV P x) (.cons (lcrLoQ .nearest two P x)
            (.cons (lcrSQ .nearest two P x) (.cons (cvt64F (lfK x)) (.cons (lfV P x) (.cons (lfI x)
              (.cons (lfK x) (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd)
                (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x ρ)))))))))))))))) := by
  unfold lfCoreQIR lfHLIR lfCoreQ
  rw [lfFrontQIR_eval]
  cases e <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get, lfAQ, lfT, lfHL]
    generalize lcrSQ .nearest two P x = s
    generalize lcrLoQ .nearest two P x = lo
    generalize lfV P x = v
    rfl

/-- `cr`, `g` its slow path, printed as the cold function `cold`. -/
def lf64QFn (two e : Bool) (P : LFWords) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Fast path on positive normal x; the slow function on all other inputs") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
    (lfCoreQIR two e P
      -- w: [l, v2, h, …]
      (.note (.rem "Ziv's test: if h + (l - w) and h + (l + w) round apart, the slow path") <|
       .let_ "w" (.fma64 (v# 1) (.f64 P.cE) (.mul64 (.ofBits64 (.and (.bits64 (v# 2))
          (.word 0x7fffffffffffffff#64))) (.f64 wP70)))
        (.ite (.expect (.lt64 (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
            (.add64 (v# 3) (.add64 (v# 1) (v# 0)))) false)
          (g.cold cold (v# 16)) (.add64 (v# 3) (v# 1)))))
    (g.cold cold (v# 0))⟩

theorem lf64QFn_run (two e : Bool) (P : LFWords) (g : Fn1D) (cold name : String) (x : Binary64) :
    (lf64QFn two e P g cold name).run x =
      lq64G (fun x => lf64MainQ two e P x (g.run x)) g.run x := by
  unfold lf64QFn Fn1D.run Exp.eval lq64G
  simp only [Exp.evalP, lfCoreQIR_eval, Fn1D.cold_eval, Env.get, decide_eq_true_eq]
  rfl

/-! ## The error -/

private theorem lcrS_nearest (P : LFWords) (x : Binary64) : lcrS .nearest P x = lfS P x := rfl

private theorem add_nearest (a b : Binary64) : ExecFloat.Binary.add a b .nearest = a + b := rfl

private theorem lcrA_nearest (e : Bool) (P : LFWords) (v lo t : Binary64) :
    lcrA .nearest e P v lo t = lfAQ e P v lo t := by
  unfold lcrA lfAQ
  rw [add_nearest]

private theorem lfAQ_lo (e : Bool) (P : LFWords) (x : Binary64) :
    lfAQ e P (lfV P x) (lfLo P x) (lfT e P x) = lfRest e P x := by
  cases e
  · simp only [lfAQ, lfRest, lfA, lfT, Bool.false_eq_true, ↓reduceIte]
  · simp only [lfAQ, lfRest, ↓reduceIte]

private theorem lcrLo_nearest (P : LFWords) (x : Binary64) : lcrLo .nearest P x = lfLo P x := rfl

/-- **The kernel** is close to `log_b x` (`lfCore_near`). -/
theorem lfCoreQ_near {two e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (h2 : two = true → LFBase2 P) (hW : LFWidth P L)
    {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    ∃ c δ M : ℝ, LFNearP P.cE (lfCoreQ two e P x).1 (lfCoreQ two e P x).2 (lfV P x * lfV P x)
      (Real.log (val x) / L) c δ M := by
  have h := lfFront hP he hx hn h1
  obtain ⟨⟨_, _, _, _, c0h, c0l, hI⟩, ⟨B, φ, cE, _, _, _, _, _, _, hQ⟩⟩ := hP
  obtain ⟨-, hL2, -, -, -, -, -, -, hcl, hc0, hc1⟩ := lfBase_spec hI.base hI.hL
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨-, d3⟩, d4⟩ := hd
  obtain ⟨fc, vc⟩ := of_decodes d3
  obtain ⟨fcl, vcl⟩ := of_decodes d4
  obtain ⟨k, r, hr⟩ := lfRed_spec hI hx hn
  obtain ⟨fs, vs, fl, vl, fl0, bl⟩ := lcrSQ_spec .nearest h2 hr
  obtain ⟨fa, va⟩ := lcrA_congr .nearest (e := e) (P := P) h.fv h.ft fl0 fl vl fc vc fcl vcl
    (h.hv.trans (by norm_num)) h.htb bl (by rw [abs_of_nonneg (by linarith only [hc0])]; linarith only [hc1])
    (hcl.trans (by norm_num))
  rw [lcrS_nearest] at vs
  rw [lcrA_nearest, lcrA_nearest, lcrLo_nearest, lfAQ_lo] at va
  rw [lcrA_nearest] at fa
  unfold lfCoreQ
  generalize lcrSQ .nearest two P x = s at *
  generalize lfAQ e P (lfV P x) (lcrLoQ .nearest two P x) (lfT e P x) = a at *
  obtain ⟨fh, fl, fv2, rv2, rh, -, c1, c2⟩ :=
    lfCore_spec hQ h.fv fs h.ft fa h.hv (by rw [vs]; exact h.hsg) (by rw [vs]; exact h.hsb) h.htb h.ht
      (by rw [vs]; exact h.hM0) (by rw [vs, va]; exact h.ha) (by rw [vs, va]; exact h.hY)
  obtain ⟨fE, wE, hB0, hB1, hφ, hc1, hc⟩ := lfPoly_bnd hQ
  have hM1 : |val s + val (lfT e P x)| ≤ 1101 :=
    (abs_add_le _ _).trans (by rw [vs]; linarith only [h.hsb, h.htb])
  exact ⟨_, _, _, lfNear_of fh fl fv2 fE wE hL2 hB0 hB1 hφ hc1 hc (hW.le wE) (lf_vv h.hv).1
    (lf_vv h.hv).2 (by rw [vs]; exact h.hvM) (by rw [vs]; exact h.hM0) hM1 (mul_self_nn fv2) rv2 rh c1
    (c2.trans (by linarith only [abs_nonneg (val s + val (lfT e P x))]))⟩

/-- At `x = 1` the kernel gives `+0`. -/
noncomputable def lfOneOKQ (two e : Bool) (P : LFWords) : Bool :=
  ExecFloat.Binary.toNatBits ((lfCoreQ two e P (d64 wOne64)).1 + (lfCoreQ two e P (d64 wOne64)).2) == 0

theorem lfCoreQ_one {two e : Bool} {P : LFWords} (h : lfOneOKQ two e P = true) {x : Binary64}
    (hx : Fin64 x) (hx1 : val x = 1) :
    Fin64 ((lfCoreQ two e P x).1 + (lfCoreQ two e P x).2) ∧
      val ((lfCoreQ two e P x).1 + (lfCoreQ two e P x).2) = 0 := by
  have h2 := beq_iff_eq.1 h
  rw [← lf_eq_one hx hx1] at h2
  generalize (lfCoreQ two e P x).1 + (lfCoreQ two e P x).2 = y at h2
  have h3 : y = d64 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h2]
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [h3]
  exact ⟨f, by rw [v]; norm_num⟩

/-- **The test** with the width of the fast path with FMA. -/
theorem lfNear_testQ {P : LFWords} {h l v2 : Binary64} {Y c δ M : ℝ} (k : LFNearP P.cE h l v2 Y c δ M)
    (hlt : ¬ h + (l - lfE P v2 h) < h + (l + lfE P v2 h)) :
    Fin64 (h + l) ∧ val (h + l) = Model.roundAt fmt Y := by
  obtain ⟨f70, w70⟩ := of_decodes (w := wP70) (q := 1 / 2 ^ 70) (by decide +kernel)
  push_cast at w70
  have hh := k.hh.1
  have hM1 := k.hM1
  have hM0 := k.hM0
  obtain ⟨fab, vab⟩ := lfAbs_spec k.fh
  obtain ⟨fw, rw'⟩ := lf_mul fab f70 (by
    rw [vab, w70, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 70)]
    linarith only [hh, hM1])
  rw [vab, w70] at rw'
  have hq0 := k.hw.1
  have hq1 : |val v2 * (c / 2 ^ 53)| ≤ 1 := by
    rw [abs_of_nonneg hq0]; linarith only [k.hw.2, hM1]
  have bw := (rw'.abs_le (X := 1) (by
    rw [abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 70)]
    linarith only [hh, hM1])).2
  have fe : Fin64 (lfE P v2 h) := fma_fin k.fv2 k.fE fw (big64 (by
    have := abs_add_le (val v2 * (c / 2 ^ 53)) (val (lfAbs h * d64 wP70))
    rw [k.vE]
    exact this.trans (by linarith only [hq1, bw])))
  have re : Rnd (val (lfE P v2 h)) (val v2 * (c / 2 ^ 53) + val (lfAbs h * d64 wP70)) := by
    have := rn_err (val v2 * val (d64 P.cE) + val (lfAbs h * d64 wP70))
    rw [← show val (lfE P v2 h) = _ from fma_val fe, k.vE] at this
    exact this
  obtain ⟨k0, k1, k2⟩ := k.hE _ _ rw' (by
    rw [Rnd] at re
    exact re.trans (by
      have := abs_nonneg (val v2 * (c / 2 ^ 53) + val (lfAbs h * d64 wP70))
      linarith only [this]))
  exact ziv_mid_lt k.fh k.fl fe k.hY k0 k1 (k.hl.trans (by linarith only [hM1]))
    (by linarith only [hh, hM1]) k2 hlt

/-- **`cr` is correctly rounded**, around a slow path `g` that is. -/
theorem lf64QFn_cr {two e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (h2 : two = true → LFBase2 P) (hW : LFWidth P L) (h1 : lfOneOKQ two e P = true) {g : Fn1D}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x →
      Fin64 (g.run x) ∧ val (g.run x) = Model.roundAt fmt (Real.log (val x) / L)) ∧
      Log2SpecEnds64 g.run) (cold name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 ((lf64QFn two e P g cold name).run x) ∧
      val ((lf64QFn two e P g cold name).run x) = Model.roundAt fmt (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lf64QFn two e P g cold name).run := by
  rw [show (lf64QFn two e P g cold name).run = lq64G (fun x => lf64MainQ two e P x (g.run x)) g.run from
    funext (lf64QFn_run two e P g cold name)]
  refine ⟨fun x hx hpos => ?_, lq64G_ends _ hg.2⟩
  unfold lq64G
  split_ifs with hc
  · unfold lf64MainQ
    dsimp only
    split_ifs with ht
    · exact hg.1 x hx hpos
    · by_cases hx1 : val x = 1
      · obtain ⟨f, v⟩ := lfCoreQ_one h1 hx hx1
        refine ⟨f, ?_⟩
        rw [v, hx1, Real.log_one, zero_div]
        exact (roundAt_of_onGrid onGrid_zero).symm
      · obtain ⟨c, δ, M, h⟩ := lfCoreQ_near hP he h2 hW hx (lq64_cond hc).2 hx1
        exact lfNear_testQ h ht
  · exact hg.1 x hx hpos

/-- `lf64QFn_cr` in base `e`. -/
theorem lf64QFn_log {P : LFWords} (hP : LFAll P 1) (hW : LFWidth P 1) (h1 : lfOneOKQ false true P = true)
    {g : Fn1D} (hg : LogSpec64CR g.run) (cold name : String) :
    LogSpec64CR (lf64QFn false true P g cold name).run := by
  unfold LogSpec64CR at hg ⊢
  have h := lf64QFn_cr hP (fun _ => rfl) (by simp) hW h1 (g := g) (by simpa only [div_one] using hg) cold name
  simpa only [div_one] using h

end Mathri.Log
