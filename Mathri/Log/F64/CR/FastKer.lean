/-
The kernel of the fast paths of the binary64 correctly rounded logarithms on its own
(`Mathri.Log.F64.CR.FastFn`), as the pair `h`, `l` with `h + l ≈ log_b x`, for the programs that end it
otherwise than by the rounding test: `p0`, which returns `h + l`, and the interval version.

`lfCore_near`: `h + l` is within `cE·2^-53·v² + 2^-70·|h|` of `log_b x`, with room for the rounding of
`l ∓ e` for an `e` of that size, on every normal `x ≠ 1`.
-/
module

public import Mathri.Log.F64.CR.FastLg
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `t`: `v`, or its product by the head of `1/log b`. -/
def lfT (e : Bool) (P : LFWords) (x : Binary64) : Binary64 :=
  if e then lfV P x else lfV P x * d64 P.c0h

/-- `a`, the rest but the polynomial. -/
def lfRest (e : Bool) (P : LFWords) (x : Binary64) : Binary64 := if e then lfLo P x else lfA P x

/-- **The kernel** on a positive normal `x`. -/
noncomputable def lfCore (e : Bool) (P : LFWords) (x : Binary64) : Binary64 × Binary64 :=
  lfHL P (lfV P x) (lfS P x) (lfT e P x) (lfRest e P x)

/-! ## The program -/

/-- The front in either base, `[a, t, s, v]` bound around `body` on top of `x`'s context. -/
def lfFrontEIR (e : Bool) (P : LFWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 ::
      .u64 :: .u64 :: .f64 :: Γ) t) : Exp (.f64 :: Γ) t :=
  lfFrontIR P
    -- [lo, s, kf, v, …, x]
    (.let_ "v" (v# 3) (.let_ "s" (v# 2)
      (if e then .let_ "t" (v# 1) (.let_ "a" (v# 3) body)
      else .note (.rem "\nbase other than e: t + a = v times the slope c0h + c0l of the log at 1") <|
       .let_ "t" (.mul64 (v# 1) (.f64 P.c0h))
        (.let_ "a" (.add64 (.fma64 (v# 2) (.f64 P.c0h) (.neg64 (v# 0))) (.fma64 (v# 2) (.f64 P.c0l) (v# 3)))
          body))))

/-- `h`, `v2` and `l` bound around `body`, on `[a, t, s, v]`. -/
def lfHLIR (P : LFWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t :=
  -- h: [a, t, s, v]
  .note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  -- v2: [h, a, t, s, v]
  (.let_ "v2" (.mul64 (v# 4) (v# 4))
  -- l: [v2, h, a, t, s, v]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 5) (.f64 P.p5) (.f64 P.p4)) (.fma64 (v# 5) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 5) (.f64 P.p1) (.f64 P.p0)))
      (.add64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3)) (v# 2)))
  -- [l, v2, h, a, t, s, v]
  body))

/-- **The kernel bound around `body`**: `[l, v2, h, …, x, …]`, `x` the variable 15. -/
def lfCoreIR (e : Bool) (P : LFWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t) : Exp (.f64 :: Γ) t :=
  lfFrontEIR e P (lfHLIR P body)

theorem lfCoreIR_eval (e : Bool) (P : LFWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t) (pool : Nat → Binary32) (x : Binary64)
    (ρ : Env Γ) : (lfCoreIR e P body).evalP pool (.cons x ρ) = body.evalP pool
      (.cons (lfCore e P x).2 (.cons (lfV P x * lfV P x) (.cons (lfCore e P x).1
        (.cons (lfRest e P x) (.cons (lfT e P x) (.cons (lfS P x) (.cons (lfV P x)
          (.cons (lfLo P x) (.cons (lfS P x) (.cons (cvt64F (lfK x)) (.cons (lfV P x) (.cons (lfI x)
            (.cons (lfK x) (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd)
              (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x ρ)))))))))))))))) := by
  unfold lfCoreIR lfFrontEIR lfHLIR
  rw [lfFrontIR_eval]
  cases e <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get]
    rfl

/-! ## The error -/

/-- The front in either base. -/
theorem lfFront {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    LFFront L (lfV P x) (lfS P x) (lfT e P x) (lfRest e P x) (Real.log (val x) / L) := by
  cases e
  · simp only [lfT, lfRest, Bool.false_eq_true, ↓reduceIte]
    exact lfLg_front hP hx hn h1
  · have hL := he rfl
    subst hL
    simp only [lfT, lfRest, ↓reduceIte, div_one]
    exact lfLn_front hP hx hn h1

/-- The constant of the test is at most `4.65/L`. -/
def LFWidth (P : LFWords) (L : ℝ) : Prop :=
  ∃ c : ℚ, decodes P.cE (c / 2 ^ 53) = true ∧ (c : ℝ) * L ≤ 465 / 100

/-- What a kernel's `h + l` is of `Y`, with `δ` a bound of its error, `v2` close to `v²`, `M` the size
of the result and `c·2^-53` the constant `E` of the test. -/
structure LFNearP (E : Nat) (h l v2 : Binary64) (Y c δ M : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  fv2 : Fin64 v2
  fE : Fin64 (d64 E)
  vE : val (d64 E) = c / 2 ^ 53
  hw : 0 ≤ val v2 * (c / 2 ^ 53) ∧ val v2 * (c / 2 ^ 53) ≤ M / 9 / 2 ^ 53
  hM0 : 1 / 2 ^ 60 ≤ M
  hM1 : M ≤ 1101
  hh : |val h| ≤ M * (1 + 1 / 2 ^ 50) ∧ M * (1 - 1 / 2 ^ 50) ≤ |val h|
  hl : |val l| ≤ M / 24
  hY : |val h + val l - Y| ≤ δ
  hδ : δ + (|val l| + (val v2 * (c / 2 ^ 53) + |val h| / 2 ^ 70)) / 2 ^ 53 + 1 / 2 ^ 200 ≤
    val v2 * (c / 2 ^ 53) + |val h| / 2 ^ 70
  hE : ∀ w e : ℝ, Rnd w (|val h| * (1 / 2 ^ 70)) →
    |e - (val v2 * (c / 2 ^ 53) + w)| ≤ |val v2 * (c / 2 ^ 53) + w| / 2 ^ 51 + 1 / 2 ^ 198 →
      0 ≤ e ∧ e ≤ 1 ∧ δ + (|val l| + e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ e

/-- `LFNearP` of the kernel on `x`. -/
abbrev LFNear (e : Bool) (P : LFWords) (x : Binary64) (Y c δ M : ℝ) : Prop :=
  LFNearP P.cE (lfCore e P x).1 (lfCore e P x).2 (lfV P x * lfV P x) Y c δ M

private theorem rnd_self (x : ℝ) : Rnd x x := by rw [Rnd, sub_self, abs_zero]; positivity

/-- **`LFNearP`** from the errors of a kernel (`Mathri.Log.lfCore_spec`), with `st` the exact `s + t` and
`W = v²`. -/
theorem lfNear_of {E : Nat} {h l v2 : Binary64} {L B φ cE W Y st : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (fv2 : Fin64 v2) (fE : Fin64 (d64 E)) (wE : val (d64 E) = cE / 2 ^ 53) (hL2 : L ≤ 24 / 10)
    (hB0 : 1 / 5 ≤ B) (hB1 : B ≤ 3 / 4) (hφ : 0 ≤ φ) (hc1 : cE ≤ 16)
    (hc : 52 / 10 * B + φ + 1 / 100 ≤ 99 / 100 * cE) (hcL : cE * L ≤ 465 / 100) (hW0 : 0 ≤ W)
    (hW1 : W ≤ 1 / 2 ^ 14) (hvM : W ≤ |st| * L / 45) (hM0 : 1 / 2 ^ 60 ≤ |st|) (hM1 : |st| ≤ 1101)
    (rv0 : 0 ≤ val v2) (rv2 : Rnd (val v2) W) (rh : Rnd (val h) st)
    (c1 : |val h + val l - Y| ≤ (41 / 10 * B + φ) / 2 ^ 53 * W + (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * |st|)
    (c2 : |val l| ≤ 102 / 100 * B * W + |st| / 2 ^ 21) :
    LFNearP E h l v2 Y cE ((41 / 10 * B + φ) / 2 ^ 53 * W + (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * |st|) |st| := by
  have rv := abs_le.1 rv2
  rw [abs_of_nonneg hW0] at rv
  have rh' := rh
  rw [Rnd] at rh'
  have hb1 := abs_sub_abs_le_abs_sub (val h) st
  have hb2 := abs_sub_abs_le_abs_sub st (val h)
  rw [abs_sub_comm st] at hb2
  have hE := fun (w e : ℝ) (hw : Rnd w (|val h| * (1 / 2 ^ 70))) he =>
    lf_width21 (e := e) (by linarith only [hB0]) hφ hc hc1 hW0 hW1 rfl hM0
      (hM1.trans (by norm_num)) rv2 rh hw he le_rfl c2
  obtain ⟨k0, -, k2, -⟩ := hE _ (val v2 * (cE / 2 ^ 53) + |val h| * (1 / 2 ^ 70)) (rnd_self _)
    (by rw [sub_self, abs_zero]; positivity)
  have hc0 : 0 ≤ cE := by linarith only [hc, hB0, hφ]
  have hvM' : W ≤ 24 / 450 * |st| := by
    have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg st)
    linarith only [this, hvM]
  have hBW : B * W ≤ 3 / 4 * (24 / 450 * |st|) := mul_le_mul hB1 hvM' hW0 (by norm_num)
  have hcW : cE * W ≤ 465 / 4500 * |st| := by
    have h1 := mul_le_mul_of_nonneg_left hvM hc0
    have h2 := mul_le_mul_of_nonneg_left hcL (abs_nonneg st)
    linarith only [h1, h2]
  refine ⟨fh, fl, fv2, fE, wE, ⟨mul_nonneg rv0 (by positivity), ?_⟩, hM0, hM1,
    ⟨by linarith only [hb1, rh', hM0], by linarith only [hb2, rh', hM0]⟩, ?_, c1, ?_,
    fun w e hw he => let ⟨a, b, c, _⟩ := hE w e hw he; ⟨a, b, c⟩⟩
  · have h1 := mul_le_mul_of_nonneg_right rv.2 hc0
    linarith only [h1, hcW, hc1, hc0, hM0]
  · exact c2.trans (by linarith only [hBW, hM0])
  · rw [show |val h| * (1 / 2 ^ 70) = |val h| / 2 ^ 70 by ring] at k2
    exact k2

theorem mul_self_nn {v : Binary64} (f : Fin64 (v * v)) : 0 ≤ val (v * v) := by
  rw [mul_val f]; exact rn_ge onGrid_zero (mul_self_nonneg _)

/-- What `lfNear_of` needs of the checks of an instance. -/
theorem lfPoly_bnd {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) : Fin64 (d64 P.cE) ∧ val (d64 P.cE) = cE / 2 ^ 53 ∧
      1 / 5 ≤ (B : ℝ) ∧ (B : ℝ) ≤ 3 / 4 ∧ (0 : ℝ) ≤ φ + κ ∧ (cE : ℝ) ≤ 16 ∧
      52 / 10 * (B : ℝ) + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE := by
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fE, wE⟩ := of_decodes hd.2
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, hκ⟩, hc1⟩, hc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace hφ := cast hφ; replace hκ := cast hκ
  replace hc1 := cast hc1; replace hc := cast hc
  push_cast at hB0 hB1 hφ hκ hc1 hc wE
  exact ⟨fE, wE, hB0, hB1, add_nonneg hφ hκ, hc1, hc⟩

theorem lf_vv {v : ℝ} (hv : |v| ≤ 23 / 4000) : 0 ≤ v * v ∧ v * v ≤ 1 / 2 ^ 14 := by
  refine ⟨mul_self_nonneg _, ?_⟩
  rw [← abs_mul_abs_self]
  have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]

/-- `LFWidth` for the constant that an instance decodes to. -/
theorem LFWidth.le {P : LFWords} {L : ℝ} (hW : LFWidth P L) {cE : ℝ} (wE : val (d64 P.cE) = cE / 2 ^ 53) :
    cE * L ≤ 465 / 100 := by
  obtain ⟨c, hd, hc⟩ := hW
  obtain ⟨-, w⟩ := of_decodes hd
  push_cast at w
  have : (c : ℝ) = cE := (div_left_inj₀ (by norm_num)).1 (w.symm.trans wE)
  rw [← this]; exact hc

/-- **The kernel** is close to `log_b x`. -/
theorem lfCore_near {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (hW : LFWidth P L)
    {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    ∃ c δ M : ℝ, LFNear e P x (Real.log (val x) / L) c δ M := by
  have h := lfFront hP he hx hn h1
  obtain ⟨⟨_, _, _, _, _, _, hI⟩, ⟨B, φ, cE, _, _, _, _, _, _, hQ⟩⟩ := hP
  obtain ⟨-, hL2, -⟩ := lfBase_spec hI.base hI.hL
  obtain ⟨fh, fl, fv2, rv2, rh, -, c1, c2⟩ :=
    lfCore_spec hQ h.fv h.fs h.ft h.fa h.hv h.hsg h.hsb h.htb h.ht h.hM0 h.ha h.hY
  obtain ⟨fE, wE, hB0, hB1, hφ, hc1, hc⟩ := lfPoly_bnd hQ
  have hM1 : |val (lfS P x) + val (lfT e P x)| ≤ 1101 :=
    (abs_add_le _ _).trans (by linarith only [h.hsb, h.htb])
  exact ⟨_, _, _, lfNear_of fh fl fv2 fE wE hL2 hB0 hB1 hφ hc1 hc (hW.le wE) (lf_vv h.hv).1
    (lf_vv h.hv).2 h.hvM h.hM0 hM1 (mul_self_nn fv2) rv2 rh c1
    (c2.trans (by linarith only [abs_nonneg (val (lfS P x) + val (lfT e P x))]))⟩

end Mathri.Log
