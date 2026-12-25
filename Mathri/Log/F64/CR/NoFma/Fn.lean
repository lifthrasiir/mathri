/-
The fast path of the correctly rounded binary64 `log`, `log2` and `log10` without FMA: on a normal
`x > 0`, `h + l` of the kernel of `Mathri.Log.F64.CR.NoFma.Ker` and the rounding test of
`Mathri.Log.F64.CR.FastEnd`,

    e = v2·cE + |h|·2^-70
    h + l     unless h + (l - e) < h + (l + e), else the slow path

The rest of the inputs, the slow path's own shell included, is the slow path's
(`Mathri.Log.LFN.lf64FnN_cr`).
-/
module

public import Mathri.Log.F64.CR.NoFma.Ker
public import Mathri.Log.F64.CR.FastSpec
import Mathri.Log2.F64.P1.Spec
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log.LFN

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- The width of the test without FMA. -/
def lfEN (N : LFWordsN) (v2 h : Binary64) : Binary64 := v2 * d64 N.cE + lfAbs h * d64 wP70

/-- The fast path. -/
def lf64MainN (e : Bool) (P : LFWords) (N : LFWordsN) (x slow : Binary64) : Binary64 :=
  let r := lfCoreN e P N x
  let w := lfEN N (lfV2N P x) r.1
  if r.1 + (r.2 - w) < r.1 + (r.2 + w) then slow
  else r.1 + r.2

/-! ## The program -/

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def lf64FnN (e : Bool) (P : LFWords) (N : LFWordsN) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Fast path on positive normal x; the slow function on all other inputs") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
    (lfCoreNIR e P N
      -- w: [l, v2, h, …]
      (.note (.rem "Ziv's test: if h + (l - w) and h + (l + w) round apart, the slow path") <|
       .let_ "w" (.add64 (.mul64 (v# 1) (.f64 N.cE)) (.mul64 (.ofBits64 (.and (.bits64 (v# 2))
          (.word 0x7fffffffffffffff#64))) (.f64 wP70)))
        (.ite (.expect (.lt64 (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
            (.add64 (v# 3) (.add64 (v# 1) (v# 0)))) false)
          (g.cold cold (v# 17)) (.add64 (v# 3) (v# 1)))))
    (g.cold cold (v# 0))⟩

theorem lf64FnN_run (e : Bool) (P : LFWords) (N : LFWordsN) (g : Fn1D) (cold name : String)
    (x : Binary64) : (lf64FnN e P N g cold name).run x =
      lq64G (fun x => lf64MainN e P N x (g.run x)) g.run x := by
  unfold lf64FnN Fn1D.run Exp.eval lq64G
  simp only [Exp.evalP, lfCoreNIR_eval, Fn1D.cold_eval, Env.get, decide_eq_true_eq]
  rfl

/-! ## The error -/

/-- **The test** for a kernel under `LFNearP`, with two roundings in the width. -/
theorem lfNear_test {hd l v2 : Binary64} {N : LFWordsN} {Y c δ M : ℝ} (h : LFNearP N.cE hd l v2 Y c δ M)
    (hlt : ¬ hd + (l - lfEN N v2 hd) < hd + (l + lfEN N v2 hd)) :
    Fin64 (hd + l) ∧ val (hd + l) = Model.roundAt fmt Y := by
  obtain ⟨f70, w70⟩ := of_decodes (w := wP70) (q := 1 / 2 ^ 70) (by decide +kernel)
  push_cast at w70
  have hh := h.hh.1
  have hM1 := h.hM1
  have hM0 := h.hM0
  obtain ⟨fab, vab⟩ := lfAbs_spec h.fh
  obtain ⟨fw, rw'⟩ := lf_mul fab f70 (by
    rw [vab, w70, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 70)]
    linarith only [hh, hM1])
  rw [vab, w70] at rw'
  have hq0 := h.hw.1
  have hq1 : |val v2 * (c / 2 ^ 53)| ≤ 1 := by
    rw [abs_of_nonneg hq0]; linarith only [h.hw.2, hM1]
  obtain ⟨fm, rm⟩ := lf_mul h.fv2 h.fE (by rw [h.vE]; exact hq1.trans (by norm_num))
  rw [h.vE] at rm
  have bw := (rw'.abs_le (X := 1) (by
    rw [abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 70)]
    linarith only [hh, hM1])).2
  have bm := (rm.abs_le hq1).2
  obtain ⟨fe, re⟩ := lf_add fm fw (by
    have := abs_add_le (val (v2 * d64 N.cE)) (val (lfAbs hd * d64 wP70))
    linarith only [this, bw, bm])
  change Fin64 (lfEN N v2 hd) at fe
  change Rnd (val (lfEN N v2 hd)) _ at re
  set w := lfEN N v2 hd
  have hq2 : 0 ≤ val (lfAbs hd * d64 wP70) := by
    rw [mul_val fw]; refine rn_ge onGrid_zero ?_
    rw [vab, w70]; positivity
  have he : |val w - (val v2 * (c / 2 ^ 53) + val (lfAbs hd * d64 wP70))| ≤
      |val v2 * (c / 2 ^ 53) + val (lfAbs hd * d64 wP70)| / 2 ^ 51 + 1 / 2 ^ 198 := by
    rw [abs_of_nonneg (add_nonneg hq0 hq2)]
    rw [Rnd, abs_of_nonneg hq0] at rm
    obtain ⟨m1, m2⟩ := abs_le.1 rm
    have hs0 : |val (v2 * d64 N.cE) + val (lfAbs hd * d64 wP70)| ≤
        (val v2 * (c / 2 ^ 53) + val (lfAbs hd * d64 wP70)) + (val v2 * (c / 2 ^ 53) / 2 ^ 53 + 1 / 2 ^ 200) := by
      rw [abs_le]; constructor <;> linarith only [m1, m2, hq0, hq2]
    have d := (re.abs_le hs0).1
    obtain ⟨d1, d2⟩ := abs_le.1 d
    exact abs_le.2 ⟨by linarith only [m1, m2, d1, d2, hq0, hq2],
      by linarith only [m1, m2, d1, d2, hq0, hq2]⟩
  obtain ⟨k0, k1, k2⟩ := h.hE _ _ rw' he
  exact ziv_mid_lt h.fh h.fl fe h.hY k0 k1 (h.hl.trans (by linarith only [hM1]))
    (by linarith only [hh, hM1]) k2 hlt

/-- At `x = 1` the kernel gives `+0`. -/
def lfOneOKN (e : Bool) (P : LFWords) (N : LFWordsN) : Bool :=
  ExecFloat.Binary.toNatBits ((lfCoreN e P N (d64 wOne64)).1 + (lfCoreN e P N (d64 wOne64)).2) == 0

theorem lfCoreN_one {e : Bool} {P : LFWords} {N : LFWordsN} (h : lfOneOKN e P N = true) {x : Binary64}
    (hx : Fin64 x) (hx1 : val x = 1) :
    Fin64 ((lfCoreN e P N x).1 + (lfCoreN e P N x).2) ∧
      val ((lfCoreN e P N x).1 + (lfCoreN e P N x).2) = 0 := by
  have h2 := beq_iff_eq.1 h
  rw [← lf_eq_one hx hx1] at h2
  generalize (lfCoreN e P N x).1 + (lfCoreN e P N x).2 = y at h2
  have h3 : y = d64 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h2]
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [h3]
  exact ⟨f, by rw [v]; norm_num⟩

/-- **The program is correctly rounded**, around a slow path `g` that is. -/
theorem lf64FnN_cr {e : Bool} {P : LFWords} {N : LFWordsN} {L : ℝ} (hP : LFAllN P N L)
    (he : e = true → L = 1) (h1 : lfOneOKN e P N = true) {g : Fn1D}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x →
      Fin64 (g.run x) ∧ val (g.run x) = Model.roundAt fmt (Real.log (val x) / L)) ∧
      Log2SpecEnds64 g.run) (cold name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 ((lf64FnN e P N g cold name).run x) ∧
      val ((lf64FnN e P N g cold name).run x) = Model.roundAt fmt (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lf64FnN e P N g cold name).run := by
  rw [show (lf64FnN e P N g cold name).run = lq64G (fun x => lf64MainN e P N x (g.run x)) g.run from
    funext (lf64FnN_run e P N g cold name)]
  refine ⟨fun x hx hpos => ?_, lq64G_ends _ hg.2⟩
  unfold lq64G
  split_ifs with hc
  · unfold lf64MainN
    dsimp only
    split_ifs with ht
    · exact hg.1 x hx hpos
    · by_cases hx1 : val x = 1
      · obtain ⟨f, v⟩ := lfCoreN_one h1 hx hx1
        refine ⟨f, ?_⟩
        rw [v, hx1, Real.log_one, zero_div]
        exact (roundAt_of_onGrid onGrid_zero).symm
      · obtain ⟨c, δ, M, h⟩ := lfCoreN_near hP he hx (lq64_cond hc).2 hx1
        exact lfNear_test h ht
  · exact hg.1 x hx hpos

/-- `lf64FnN_cr` in base `e`. -/
theorem lf64FnN_log {P : LFWords} {N : LFWordsN} (hP : LFAllN P N 1) (h1 : lfOneOKN true P N = true)
    {g : Fn1D} (hg : LogSpec64CR g.run) (cold name : String) :
    LogSpec64CR (lf64FnN true P N g cold name).run := by
  unfold LogSpec64CR at hg ⊢
  have h := lf64FnN_cr hP (fun _ => rfl) h1 (g := g) (by simpa only [div_one] using hg) cold name
  simpa only [div_one] using h

end Mathri.Log.LFN
