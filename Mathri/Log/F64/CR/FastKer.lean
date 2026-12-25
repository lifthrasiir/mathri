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

/-- `h` and `l` from `v`, `s`, `t` and `a`. -/
noncomputable def lfHL (P : LFWords) (v s t a : Binary64) : Binary64 × Binary64 :=
  (s + t, lfL P v (v * v) (((s - (s + t)) + t) + a))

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
    (.let_ (v# 3) (.let_ (v# 2)
      (if e then .let_ (v# 1) (.let_ (v# 3) body)
      else .let_ (.mul64 (v# 1) (.f64 P.c0h))
        (.let_ (.add64 (.fma64 (v# 2) (.f64 P.c0h) (.neg64 (v# 0))) (.fma64 (v# 2) (.f64 P.c0l) (v# 3)))
          body))))

/-- `h`, `v2` and `l` bound around `body`, on `[a, t, s, v]`. -/
def lfHLIR (P : LFWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t :=
  -- h: [a, t, s, v]
  .let_ (.add64 (v# 2) (v# 1))
  -- v2: [h, a, t, s, v]
  (.let_ (.mul64 (v# 4) (v# 4))
  -- l: [v2, h, a, t, s, v]
  (.let_ (.fma64 (v# 0)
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

/-- The constant of the test is at most `4.2/L`. -/
def LFWidth (P : LFWords) (L : ℝ) : Prop :=
  ∃ c : ℚ, decodes P.cE (c / 2 ^ 53) = true ∧ (c : ℝ) * L ≤ 42 / 10

/-- What the kernel gives on a normal `x ≠ 1`, with `δ` a bound of its error, `W = v²`, `M` the size
of the result and `c·2^-53` the constant of the test. -/
structure LFNear (e : Bool) (P : LFWords) (x : Binary64) (Y c δ M : ℝ) : Prop where
  fh : Fin64 (lfCore e P x).1
  fl : Fin64 (lfCore e P x).2
  fv2 : Fin64 (lfV P x * lfV P x)
  fE : Fin64 (d64 P.cE)
  vE : val (d64 P.cE) = c / 2 ^ 53
  hw : 0 ≤ val (lfV P x * lfV P x) * (c / 2 ^ 53) ∧
    val (lfV P x * lfV P x) * (c / 2 ^ 53) ≤ M / 10 / 2 ^ 53
  hM0 : 1 / 2 ^ 60 ≤ M
  hM1 : M ≤ 1101
  hh : |val (lfCore e P x).1| ≤ M * (1 + 1 / 2 ^ 50) ∧ M * (1 - 1 / 2 ^ 50) ≤ |val (lfCore e P x).1|
  hl : |val (lfCore e P x).2| ≤ M / 24
  hY : |val (lfCore e P x).1 + val (lfCore e P x).2 - Y| ≤ δ
  hδ : δ + (|val (lfCore e P x).2| + (val (lfV P x * lfV P x) * (c / 2 ^ 53) +
    |val (lfCore e P x).1| / 2 ^ 70)) / 2 ^ 53 + 1 / 2 ^ 200 ≤
      val (lfV P x * lfV P x) * (c / 2 ^ 53) + |val (lfCore e P x).1| / 2 ^ 70

private theorem rnd_self (x : ℝ) : Rnd x x := by rw [Rnd, sub_self, abs_zero]; positivity

/-- **The kernel** is close to `log_b x`. -/
theorem lfCore_near {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (hW : LFWidth P L)
    {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    ∃ c δ M : ℝ, LFNear e P x (Real.log (val x) / L) c δ M := by
  have h := lfFront hP he hx hn h1
  obtain ⟨⟨_, _, _, _, _, _, hI⟩, ⟨B, φ, cE, _, _, _, _, _, _, hQ⟩⟩ := hP
  obtain ⟨-, hL2, -⟩ := lfBase_spec hI.base hI.hL
  obtain ⟨fh, fl, fv2, rv2, rh, hh, c1, c2⟩ :=
    lfCore_spec hQ h.fv h.fs h.ft h.fa h.hv h.hsg h.hsb h.htb h.ht h.hM0 h.ha h.hY
  have hd := hQ.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fE, wE⟩ := of_decodes hd.2
  have hb := hQ.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, hκ⟩, hc1⟩, hc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace hφ := cast hφ; replace hκ := cast hκ
  replace hc1 := cast hc1; replace hc := cast hc
  push_cast at hB0 hB1 hφ hκ hc1 hc wE c1
  have hcL : (cE : ℝ) * L ≤ 42 / 10 := by
    obtain ⟨c, hd, hc⟩ := hW
    obtain ⟨-, w⟩ := of_decodes hd
    push_cast at w
    have : (c : ℝ) = cE := by
      have h := w.symm.trans wE
      exact (div_left_inj₀ (by norm_num)).1 h
    rwa [← this]
  have hvM := h.hvM
  have hM0 := h.hM0
  have hM1 : |val (lfS P x) + val (lfT e P x)| ≤ 1101 :=
    (abs_add_le _ _).trans (by linarith only [h.hsb, h.htb])
  have hv := h.hv
  have k1 : (lfCore e P x).1 = lfS P x + lfT e P x := rfl
  have k2 : (lfCore e P x).2 = lfL P (lfV P x) (lfV P x * lfV P x)
    (((lfS P x - (lfS P x + lfT e P x)) + lfT e P x) + lfRest e P x) := rfl
  rw [← k2] at fl c1 c2
  rw [← k1] at fh rh hh c1
  clear k1 k2
  set hd' := (lfCore e P x).1
  set l := (lfCore e P x).2
  set v := lfV P x
  set s := lfS P x
  set t := lfT e P x
  set a := lfRest e P x
  set M := |val s + val t| with hM
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  have rv := abs_le.1 rv2
  rw [abs_of_nonneg hW0] at rv
  have rv0 : 0 ≤ val (v * v) := by
    rw [mul_val fv2]; exact rn_ge onGrid_zero hW0
  have rh' := rh
  rw [Rnd, ← hM] at rh'
  have hb1 := abs_sub_abs_le_abs_sub (val hd') (val s + val t)
  have hb2 := abs_sub_abs_le_abs_sub (val s + val t) (val hd')
  rw [abs_sub_comm (val s + val t)] at hb2
  rw [← hM] at hb1 hb2
  obtain ⟨-, -, k2⟩ := lf_width (φ := φ) (by linarith only [hB0]) hφ (by linarith only [hc]) hc1
    hW0 hW1 hM hM0 (hM1.trans (by norm_num)) rv2 rh (rnd_self _) (rnd_self _) le_rfl c2
  have hvM' : val v * val v ≤ 24 / 450 * M := by
    have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val s + val t))
    rw [← hM] at this
    linarith only [this, hvM]
  have hBW : (B : ℝ) * (val v * val v) ≤ 3 / 4 * (24 / 450 * M) :=
    mul_le_mul hB1 hvM' hW0 (by norm_num)
  have hc0 : (0 : ℝ) ≤ cE := by linarith only [hc, hB0, hφ]
  have hcW : (cE : ℝ) * (val v * val v) ≤ 42 / 450 * M := by
    have h1 := mul_le_mul_of_nonneg_left hvM hc0
    have h2 := mul_le_mul_of_nonneg_left hcL (abs_nonneg (val s + val t))
    rw [← hM] at h2
    linarith only [h1, h2]
  refine ⟨cE, (41 / 10 * (B : ℝ) + φ) / 2 ^ 53 * (val v * val v) +
    (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * M, M, ⟨fh, fl, fv2, fE, by rw [wE], ⟨mul_nonneg rv0 (by positivity), ?_⟩, hM0, hM1,
    ⟨by linarith only [hb1, rh', hM0], by linarith only [hb2, rh', hM0]⟩, ?_,
    c1.trans (le_of_eq (by ring)), ?_⟩⟩
  · have h1 := mul_le_mul_of_nonneg_right rv.2 hc0
    linarith only [h1, hcW, hc1, hc0, hM0]
  · exact c2.trans (by linarith only [hBW, hM0])
  · have e1 : ∀ z : ℝ, z * (1 / 2 ^ 70) = z / 2 ^ 70 := fun z => by ring
    rw [e1] at k2
    exact k2

end Mathri.Log
