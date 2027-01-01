/-
The tail of the kernel of the logarithms to a base other than `e` in any rounding mode, with two operations
fewer: `t` is the rounded `v·C0h`, so that `(s - h) + t` and the error of `t` add up to `v·C0h + (s - h)`,
one FMA:

    l0 = fma(v, C0h, s - h) + fma(v, C0l, lo)      for ((s - h) + t) + (fma(v, C0h, -t) + fma(v, C0l, lo))

`s - h` is exact, and what is left of the sum is so small that its rounding does not count. `lfLQ_spec` (round
to nearest) and `lcrLQ_spec` (any mode) have the bounds of `lfCore_spec` and `lcrKer_spec`.
-/
module

public import Mathri.Log.F64.CR.Base2
public import Mathri.Log.F64.CR.FastKer
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `l0`, what `h` lacks of `s + v·C0 + lo`. -/
noncomputable def lcrL0 (m : Mode) (e : Bool) (P : LFWords) (v s t lo : Binary64) : Binary64 :=
  if e then ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub s (lcrH m s t) m) t m) lo m
  else ExecFloat.Binary.add (ExecFloat.Binary.fma v (d64 P.c0h) (ExecFloat.Binary.sub s (lcrH m s t) m) m)
    (ExecFloat.Binary.fma v (d64 P.c0l) lo m) m

/-- The tail `l` from `l0`. -/
noncomputable def lcrLQ (m : Mode) (P : LFWords) (v l0 : Binary64) : Binary64 :=
  let v2 := ExecFloat.Binary.mul v v m
  ExecFloat.Binary.fma v2
    (ExecFloat.Binary.fma v2
      (ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4) m)
        (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2) m) m)
      (ExecFloat.Binary.fma v (d64 P.p1) (d64 P.p0) m) m) l0 m

/-- `l0` in round-to-nearest. -/
def lfL0 (e : Bool) (P : LFWords) (v s t lo : Binary64) : Binary64 :=
  if e then ((s - (s + t)) + t) + lo
  else ExecFloat.Binary.fma v (d64 P.c0h) (s - (s + t)) + ExecFloat.Binary.fma v (d64 P.c0l) lo

/-! ## The program -/

/-- `l0` from variables: `h`, `a`, `t`, `s`, `v`, where `a` is `lo` in base `e` and `mm` in another. -/
def lcrL0IR {Γ : List Ty} (e : Bool) (P : LFWords) (h a t s v : Exp Γ .f64) : Exp Γ .f64 :=
  if e then .add64 (.add64 (.sub64 s h) t) a else .add64 (.fma64 v (.f64 P.c0h) (.sub64 s h)) a

/-- `t` and `a` bound around `body` on `[lo, s, kf, v, …]`: `[a, t, lo, s, kf, v, …]`. -/
def lcrTAIR (e : Bool) (P : LFWords) {Γ : List Ty} {τ : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  if e then .let_ "t" (v# 3) (.let_ "a" (v# 1) body)
  else .note (.rem "\nbase other than e: t is v times c0h, the slope of the log at 1, rounded; a adds c0l") <|
    .let_ "t" (.mul64 (v# 3) (.f64 P.c0h)) (.let_ "a" (.fma64 (v# 4) (.f64 P.c0l) (v# 1)) body)

/-- The kernel `h`, `l` bound around `body` on `[a, t, lo, s, kf, v, …]`: `[l, v2, h, a, t, lo, s, kf, v, …]`. -/
def lcrHLIR (e : Bool) (P : LFWords) {Γ : List Ty} {τ : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  .note (.rem (if e then "\nh + l ~ log from s (table, exponent), t = v, a (low part), poly in v"
    else "\nh + l ~ log from s (table, exponent), v*c0h (exact, with s - h), a (low part), poly in v")) <|
  .let_ "h" (.add64 (v# 3) (v# 1))
  -- v2: [h, a, t, lo, s, kf, v]
  (.let_ "v2" (.mul64 (v# 6) (v# 6))
  -- l: [v2, h, a, t, lo, s, kf, v]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 7) (.f64 P.p5) (.f64 P.p4)) (.fma64 (v# 7) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 7) (.f64 P.p1) (.f64 P.p0)))
      (lcrL0IR e P (v# 1) (v# 2) (v# 3) (v# 5) (v# 7)))
  body))

/-- `a`, in the mode `m`. -/
noncomputable def lcrMM (m : Mode) (e : Bool) (P : LFWords) (v lo : Binary64) : Binary64 :=
  if e then lo else ExecFloat.Binary.fma v (d64 P.c0l) lo m

/-- The whole kernel around `body` in the mode `m`. -/
theorem lcrHLIR_evalM (e : Bool) (P : LFWords) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {τ : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ)
    (lo s kf v : Binary64) (ρ : Env Γ) :
    (lcrTAIR e P (lcrHLIR e P body)).evalM m pool (.cons lo (.cons s (.cons kf (.cons v ρ)))) =
      body.evalM m pool (.cons (lcrLQ m P v (lcrL0 m e P v s (lcrT m e P v) lo))
        (.cons (ExecFloat.Binary.mul v v m) (.cons (lcrH m s (lcrT m e P v)) (.cons (lcrMM m e P v lo)
          (.cons (lcrT m e P v) (.cons lo (.cons s (.cons kf (.cons v ρ))))))))) := by
  cases e <;>
  · simp only [lcrTAIR, lcrHLIR, lcrL0IR, lcrL0, lcrT, lcrMM, Exp.evalM, Env.get, Bool.false_eq_true,
      ↓reduceIte]
    rfl

/-! ## The parts -/

/-- What the front gives of `tl = v·C0h - t`, real, and `mm = fma(v, C0l, lo)`, for `s` and `lo` of either
front. -/
theorem lcrPartsQ (m : Mode) {two : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L)
    (h2 : two = true → LFBase2 P) {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x ≠ 1) :
    Fin64 (d64 P.c0h) ∧ Fin64 (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLoQ m two P x) m) ∧
      |val (lcrV m P x) * val (d64 P.c0h) - val (lcrT m false P (lcrV m P x)) +
        val (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLoQ m two P x) m)| ≤
          |val (lcrSQ m two P x) + val (lcrT m false P (lcrV m P x))| / 2 ^ 25 ∧
      |val (lcrSQ m two P x) + val (lcrT m false P (lcrV m P x)) +
        (val (lcrV m P x) * val (d64 P.c0h) - val (lcrT m false P (lcrV m P x)) +
          val (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLoQ m two P x) m)) +
        lfG L (val (lcrV m P x)) - Real.log (val x) / L| ≤
          |val (lcrSQ m two P x) + val (lcrT m false P (lcrV m P x))| * (1 / 2 ^ 70 + 1 / 2 ^ 76) ∧
      RndM (val (lcrA m false P (lcrV m P x) (lcrLo m P x) (lcrT m false P (lcrV m P x))))
        (val (lcrV m P x) * val (d64 P.c0h) - val (lcrT m false P (lcrV m P x)) +
          val (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLoQ m two P x) m)) ∧
      val (lcrSQ m two P x) = val (lcrS m P x) ∧
      |val (lcrV m P x) * val (d64 P.c0h) - val (lcrT m false P (lcrV m P x))| ≤
        |val (lcrSQ m two P x) + val (lcrT m false P (lcrV m P x))| / 2 ^ 45 := by
  obtain ⟨F, key, -, fm, bm, ra, btl⟩ := lcrLg_parts m hP hx hn h1
  have hM0 := F.hM0
  obtain ⟨⟨_, _, _, _, c0h, c0l, hI⟩, -⟩ := hP
  obtain ⟨-, -, -, -, -, -, -, -, hcl, -, -⟩ := lfBase_spec hI.base hI.hL
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨-, d3⟩, d4⟩ := hd
  obtain ⟨fc, vc⟩ := of_decodes d3
  obtain ⟨fcl, vcl⟩ := of_decodes d4
  obtain ⟨k, r, hr⟩ := lfRed_spec hI hx hn
  obtain ⟨fs, vs, fl, vl, fl0, bl⟩ := lcrSQ_spec m h2 hr
  have hb : |val (lcrV m P x) * val (d64 P.c0l) + val (lcrLo m P x)| ≤ 2 := by
    have a1 := abs_add_le (val (lcrV m P x) * val (d64 P.c0l)) (val (lcrLo m P x))
    rw [abs_mul, vcl] at a1
    have a2 := mul_le_mul (F.hv.trans (by norm_num : (23 : ℝ) / 4000 ≤ 1))
      (hcl.trans (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1)) (abs_nonneg _) zero_le_one
    rw [vcl]
    linarith only [a1, a2, bl]
  have big : ∀ {y : ℝ}, |y| ≤ 2 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans
    ((by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨-, v2⟩ := fmaM_val m F.fv fcl fl0 (big hb)
  obtain ⟨f3, v3⟩ := fmaM_val m F.fv fcl fl (by rw [vl]; exact big hb)
  have e2 : val (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLoQ m two P x) m) =
      val (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLo m P x) m) := by rw [v2, v3, vl]
  rw [e2, vs]
  refine ⟨fc, f3, bm, ?_, ra, rfl, btl⟩
  generalize val (lcrV m P x) * val (d64 P.c0h) - val (lcrT m false P (lcrV m P x)) +
    val (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLo m P x) m) = w at *
  generalize val (lcrA m false P (lcrV m P x) (lcrLo m P x) (lcrT m false P (lcrV m P x))) = a at *
  generalize val (lcrS m P x) + val (lcrT m false P (lcrV m P x)) = st at *
  have a1 := (ra.abs_le bm).1
  have a2 := abs_add_le (st + a + lfG L (val (lcrV m P x)) - Real.log (val x) / L) (w - a)
  rw [show st + a + lfG L (val (lcrV m P x)) - Real.log (val x) / L + (w - a) =
    st + w + lfG L (val (lcrV m P x)) - Real.log (val x) / L by ring, abs_sub_comm w] at a2
  linarith only [a1, a2, key, hM0]

/-! ## `h` and `s - h` -/

theorem lcrH_sub (m : Mode) {s t : Binary64} (fs : Fin64 s) (ft : Fin64 t)
    (hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)) (hsb : |val s| ≤ 1100) (htb : |val t| ≤ 1)
    (hts : val s = 0 ∨ |val t| ≤ |val s|) :
    Fin64 (lcrH m s t) ∧ RndM (val (lcrH m s t)) (val s + val t) ∧ |val (lcrH m s t)| ≤ 1102 ∧
      Fin64 (ExecFloat.Binary.sub s (lcrH m s t) m) ∧
      val (ExecFloat.Binary.sub s (lcrH m s t) m) = val s - val (lcrH m s t) := by
  have hst1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have big : ∀ {y : ℝ}, |y| ≤ 2 ^ 13 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  unfold lcrH
  obtain ⟨fh, rh⟩ := lcr_add m fs ft (hst1.trans (by norm_num))
  have hH : |val (ExecFloat.Binary.add s t m)| ≤ 1102 := by
    have := (rh.abs_le hst1).2; linarith only [this]
  have hg : OnGrid (val s - val (ExecFloat.Binary.add s t m)) := by
    rw [(addM_spec m fs ft (big (hst1.trans (by norm_num)))).2]
    rcases eq_or_ne (val s) 0 with h0 | h0
    · rw [h0, zero_add, roundAtM_of_onGrid m (onGrid_val ft), zero_sub]
      exact onGrid_neg (onGrid_val ft)
    · refine f2s_first_onGrid m (onGrid_val fs) (onGrid_val ft) (hts.resolve_left h0) ?_
      obtain ⟨n, hn⟩ := hsg
      have hn0 : n ≠ 0 := by
        intro h; rw [h, Int.cast_zero, zero_mul] at hn; exact h0 hn
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h2 : (2 : ℝ) ^ (-42 : ℤ) ≤ |val s| := by
        rw [hn, abs_mul, abs_of_pos (two_zpow_pos _)]
        exact le_mul_of_one_le_left (two_zpow_pos _).le h1
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h2
  obtain ⟨fd, vd⟩ := subM_exact m fs fh (by
    have := abs_sub (val s) (val (ExecFloat.Binary.add s t m))
    exact big (by linarith only [this, hsb, hH])) hg
  exact ⟨fh, rh, hH, fd, vd⟩

/-! ## The tail in any mode -/

/-- The quintic in the mode `m`. -/
theorem lcrLQ_quint (m : Mode) {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v l0 : Binary64} (fv : Fin64 v)
    (hv : |val v| ≤ 23 / 4000) (fl0 : Fin64 l0) (bl0 : |val l0| ≤ 4) :
    RndM (val (ExecFloat.Binary.mul v v m)) (val v * val v) ∧ ∃ q : ℝ,
      |q - quintR p0 p1 p2 p3 p4 p5 (val v)| ≤ 41 / 10 * (B : ℝ) / 2 ^ 53 ∧ |q| ≤ 102 / 100 * (B : ℝ) ∧
      Fin64 (lcrLQ m P v l0) ∧
      RndM (val (lcrLQ m P v l0)) (val (ExecFloat.Binary.mul v v m) * q + val l0) := by
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := hd
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace b0 := cast b0; replace b1 := cast b1
  replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  push_cast at hB0 hB1 b0 b1 b2 b3 b4 b5
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hv1 : |val v| ≤ 1 := hv.trans (by norm_num)
  have hW1 : |val v * val v| ≤ 1 / 2 ^ 14 := by
    rw [abs_mul]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  unfold lcrLQ
  dsimp only
  obtain ⟨fv2, rv2⟩ := lcr_mul m fv fv (hW1.trans (by norm_num))
  set v2 := ExecFloat.Binary.mul v v m
  have hv2 : |val v2| ≤ 1 := by have := (rv2.abs_le hW1).2; linarith only [this]
  have ge : ∀ {x : Binary64} {q : ℚ}, val x = q → |(q : ℝ)| ≤ B → |val x| ≤ 1 :=
    fun h1 h2 => by rw [h1]; linarith only [h2, hB1]
  obtain ⟨g1, r1⟩ := lcr_fma m fv f5 f4 hv1 (ge w5 b5) (ge w4 b4) (by norm_num)
  obtain ⟨g2, r2⟩ := lcr_fma m fv f3 f2 hv1 (ge w3 b3) (ge w2 b2) (by norm_num)
  obtain ⟨g4, r4⟩ := lcr_fma m fv f1 f0 hv1 (ge w1 b1) (ge w0 b0) (by norm_num)
  rw [w5, w4] at r1; rw [w3, w2] at r2; rw [w1, w0] at r4
  have small : ∀ {x : Binary64} {p q : ℝ}, RndM (val x) (val v * p + q) → |p| ≤ B → |q| ≤ B →
      |val x| ≤ 2 := by
    intro x p q r hp hq
    have h1 : |val v * p + q| ≤ 1 * B + B := by
      have := abs_add_le (val v * p) q
      rw [abs_mul] at this
      have h2 := mul_le_mul hv1 hp (abs_nonneg _) zero_le_one
      linarith only [this, h2, hq]
    have := (r.abs_le h1).2
    linarith only [this, hB1]
  have bt1 := small r1 b5 b4
  have bt2 := small r2 b3 b2
  have bt4 := small r4 b1 b0
  obtain ⟨g3, r3⟩ := lcr_fma m fv2 g1 g2 hv2 bt1 bt2 (by norm_num)
  have bt3 : |val (ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4) m)
      (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2) m) m)| ≤ 8 := by
    have h1 := abs_add_le (val v2 * val (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4) m))
      (val (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2) m))
    rw [abs_mul] at h1
    have h2 := mul_le_mul hv2 bt1 (abs_nonneg _) zero_le_one
    have := (r3.abs_le (X := 4) (by linarith only [h1, h2, bt2])).2
    linarith only [this]
  obtain ⟨g5, r5⟩ := lcr_fma m fv2 g3 g4 hv2 bt3 bt4 (by norm_num)
  obtain ⟨hqQ, hq, -⟩ := lf_quintM hB0 hB1 hv' b0 b1 b2 b3 b4 b5 rv2 r1 r2 r3 r4 r5
  obtain ⟨fl, rl⟩ := lcr_fma m fv2 g5 fl0 hv2 (hq.trans (by linarith only [hB1] : _ ≤ (1 : ℝ))) bl0
    (by norm_num)
  exact ⟨rv2, _, hqQ, hq, fl, rl⟩

/-- **The sum** in round-to-nearest, for a small `a` (`lf_sum`). -/
private theorem lf_sumT {B φ κ ka W v2 q Q G M h e1 a l0 l Y st : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 3 / 4)
    (hW0 : 0 ≤ W) (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M)
    (hv2 : Rnd v2 W) (hqQ : |q - Q| ≤ 205 / 100 * B / 2 ^ 53) (hq : |q| ≤ 101 / 100 * B)
    (hG : |W * Q - G| ≤ φ / 2 ^ 53 * W) (hh : Rnd h st) (he1 : h + e1 = st) (ha : |a| ≤ M / 2 ^ 25 + M / 2 ^ 80)
    (hY : |st + a + G - Y| ≤ ka * M + κ / 2 ^ 53 * W) (hl0 : Rnd l0 (e1 + a)) (hl : Rnd l (v2 * q + l0)) :
    |h + l - Y| ≤ (41 / 10 * B + φ + κ) / 2 ^ 53 * W + (ka + 1 / 2 ^ 76) * M ∧
      |l| ≤ 102 / 100 * B * W + M / 2 ^ 23 ∧ |l0| ≤ M / 2 ^ 23 := by
  rw [Rnd, ← hM] at hh
  have be1 : |e1| ≤ M / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show e1 = -(h - st) by linarith only [he1], abs_neg]; exact hh
  have be : |e1 + a| ≤ M / 2 ^ 25 + M / 2 ^ 51 := by
    have := abs_add_le e1 a
    linarith only [this, be1, ha, hM0]
  obtain ⟨d0, b0⟩ := hl0.abs_le be
  have b0' : |l0| ≤ M / 2 ^ 25 + M / 2 ^ 50 := by linarith only [b0, hM0]
  have dv : |v2 - W| ≤ W / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := hv2; rwa [Rnd, abs_of_nonneg hW0] at this
  have c0 : |v2 * q - W * Q| ≤ (W / 2 ^ 53 + 1 / 2 ^ 200) * (101 / 100 * B) +
      W * (205 / 100 * B / 2 ^ 53) := by
    have e : v2 * q - W * Q = (v2 - W) * q + W * (q - Q) := by ring
    rw [e]
    have h1 := abs_add_le ((v2 - W) * q) (W * (q - Q))
    rw [abs_mul, abs_mul, abs_of_nonneg hW0] at h1
    have m1 := mul_le_mul dv hq (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left hqQ hW0
    linarith only [h1, m1, m2]
  have c1 : |v2 * q| ≤ (W + W / 2 ^ 53 + 1 / 2 ^ 200) * (101 / 100 * B) := by
    rw [abs_mul]
    have := abs_sub_abs_le_abs_sub v2 W
    rw [abs_of_nonneg hW0] at this
    exact mul_le_mul (by linarith only [this, dv]) hq (abs_nonneg _) (by positivity)
  have hBW : 0 ≤ B * W := mul_nonneg hB0 hW0
  have c2 : |v2 * q + l0| ≤ 1011 / 1000 * (B * W) + (M / 2 ^ 25 + M / 2 ^ 50) + B / 2 ^ 199 := by
    have := abs_add_le (v2 * q) l0
    linarith only [this, c1, b0', hBW, hB0]
  obtain ⟨dl, bl⟩ := hl.abs_le c2
  refine ⟨?_, by linarith only [bl, hBW, hB1, hM0], by linarith only [b0', hM0]⟩
  have e : h + l - Y = (l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G) + (l0 - (e1 + a)) +
      (st + a + G - Y) := by rw [← he1]; ring
  rw [e]
  have a1 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G) + (l0 - (e1 + a)))
    (st + a + G - Y)
  have a2 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G)) (l0 - (e1 + a))
  have a3 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q)) (W * Q - G)
  have a4 := abs_add_le (l - (v2 * q + l0)) (v2 * q - W * Q)
  linarith only [a1, a2, a3, a4, dl, c0, hG, d0, hY, hBW, hB0, hB1, hM0]

/-- `l0` in a base other than `e`: `X`, what `v·C0` and `s` leave under `h`, and `mm`. -/
theorem lcrL0_spec (m : Mode) {P : LFWords} {v s t lo : Binary64} (fv : Fin64 v)
    (fs : Fin64 s) (ft : Fin64 t) (hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)) (hsb : |val s| ≤ 1100)
    (htb : |val t| ≤ 1) (hts : val s = 0 ∨ |val t| ≤ |val s|) (hM0 : 1 / 2 ^ 60 ≤ |val s + val t|)
    (fc : Fin64 (d64 P.c0h))
    (fm : Fin64 (ExecFloat.Binary.fma v (d64 P.c0l) lo m))
    (bm : |val v * val (d64 P.c0h) - val t + val (ExecFloat.Binary.fma v (d64 P.c0l) lo m)| ≤
      |val s + val t| / 2 ^ 25)
    (bw : |val v * val (d64 P.c0h) - val t| ≤ |val s + val t| / 2 ^ 45) :
    Fin64 (lcrL0 m false P v s t lo) ∧ |val (lcrL0 m false P v s t lo)| ≤ 4 ∧ ∃ a : ℝ,
      val (lcrL0 m false P v s t lo) =
        Model.roundAt fmt ((val s + val t - val (lcrH m s t)) + a) m ∧
      |a| ≤ |val s + val t| / 2 ^ 25 + |val s + val t| / 2 ^ 80 ∧
      |a - (val v * val (d64 P.c0h) - val t + val (ExecFloat.Binary.fma v (d64 P.c0l) lo m))| ≤
        |val s + val t| / 2 ^ 90 := by
  obtain ⟨fh, rh, hH, fd, vd⟩ := lcrH_sub m fs ft hsg hsb htb hts
  have hst1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  simp only [lcrL0, Bool.false_eq_true, ↓reduceIte]
  have big : ∀ {y : ℝ}, |y| ≤ 2 ^ 13 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  set d := ExecFloat.Binary.sub s (lcrH m s t) m
  set mm := ExecFloat.Binary.fma v (d64 P.c0l) lo m
  have dh := (rh.abs_le (le_refl _)).1
  rw [abs_sub_comm] at dh
  have e : val v * val (d64 P.c0h) + val d =
      (val s + val t - val (lcrH m s t)) + (val v * val (d64 P.c0h) - val t) := by rw [vd]; ring
  have bX : |val v * val (d64 P.c0h) + val d| ≤ |val s + val t| / 2 ^ 44 := by
    rw [e]
    have := abs_add_le (val s + val t - val (lcrH m s t)) (val v * val (d64 P.c0h) - val t)
    linarith only [this, dh, bw, hM0]
  obtain ⟨fX, vX⟩ := fmaM_val m fv fc fd (big (bX.trans (by linarith only [hst1])))
  have rX := lcr_rnd m (val v * val (d64 P.c0h) + val d)
  rw [← vX] at rX
  set X := ExecFloat.Binary.fma v (d64 P.c0h) d m
  obtain ⟨d1, b1⟩ := rX.abs_le bX
  have bmm : |val mm| ≤ |val s + val t| / 2 ^ 24 := by
    have := abs_sub (val v * val (d64 P.c0h) - val t + val mm) (val v * val (d64 P.c0h) - val t)
    rw [add_sub_cancel_left] at this
    linarith only [this, bm, bw, abs_nonneg (val s + val t)]
  have bs : |val X + val mm| ≤ 1 := by
    have := abs_add_le (val X) (val mm); linarith only [this, b1, bmm, hst1]
  obtain ⟨f0, v0⟩ := addM_spec m fX fm (big (bs.trans (by norm_num)))
  have r0 := lcr_rnd m (val X + val mm)
  rw [← v0] at r0
  have hd : |val X - (val s + val t - val (lcrH m s t)) + val mm -
      (val v * val (d64 P.c0h) - val t + val mm)| ≤ |val s + val t| / 2 ^ 90 := by
    rw [show val X - (val s + val t - val (lcrH m s t)) + val mm -
      (val v * val (d64 P.c0h) - val t + val mm) = val X - (val v * val (d64 P.c0h) + val d) by
        rw [e]; ring]
    linarith only [d1, hM0]
  refine ⟨f0, by have := (r0.abs_le bs).2; linarith only [this],
    val X - (val s + val t - val (lcrH m s t)) + val mm, by rw [v0]; congr 1; ring, ?_, hd⟩
  have := abs_sub_abs_le_abs_sub (val X - (val s + val t - val (lcrH m s t)) + val mm)
    (val v * val (d64 P.c0h) - val t + val mm)
  linarith only [this, hd, bm, abs_nonneg (val s + val t)]

/-- **The kernel in any mode**, in a base other than `e`, with the bounds of `lcrKer_spec`. -/
theorem lcrLQ_spec (m : Mode) {two : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L)
    (h2 : two = true → LFBase2 P) {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) {v s t lo : Binary64} (ev : v = lcrV m P x)
    (es : s = lcrSQ m two P x) (et : t = lcrT m false P v) (el : lo = lcrLoQ m two P x) :
    Fin64 (lcrH m s t) ∧ Fin64 (lcrLQ m P v (lcrL0 m false P v s t lo)) ∧ |val (lcrH m s t)| ≤ 1102 ∧
      |val (lcrH m s t) - (val s + val t)| ≤ |val s + val t| / 2 ^ 52 + 1 / 2 ^ 199 ∧
      |val (lcrH m s t) + val (lcrLQ m P v (lcrL0 m false P v s t lo)) - Real.log (val x) / L| ≤
        (83 / 10 * B + φ) / 2 ^ 53 * (val v * val v) + (1 / 2 ^ 70 + 1 / 2 ^ 72) * |val s + val t| ∧
      |val (lcrLQ m P v (lcrL0 m false P v s t lo))| ≤
        103 / 100 * B * (val v * val v) + |val s + val t| / 2 ^ 20 := by
  have F := (lcrFrontQ m (e := false) hP (by simp) h2 hx hn h1).1
  obtain ⟨fc, fm, bm, key, -, -, bw⟩ := lcrPartsQ m hP h2 hx hn h1
  rw [← ev, ← et, ← es, ← el] at F key bm
  rw [← ev, ← et, ← es] at bw
  rw [← ev, ← el] at fm
  have hM0 := F.hM0
  obtain ⟨fh, rh, hH, -, -⟩ := lcrH_sub m F.fs F.ft F.hsg F.hsb F.htb F.hts
  obtain ⟨fl0, bl0, a, v0, ba, da⟩ := lcrL0_spec m F.fv F.fs F.ft F.hsg F.hsb F.htb F.hts hM0 fc fm bm bw
  obtain ⟨rv2, q, hqQ, hq, fl, rl⟩ := lcrLQ_quint m hQ F.fv F.hv fl0 bl0
  have hb := hQ.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1
  push_cast at hB0 hB1
  have hG := hQ.poly (val v) F.hv
  have r0 := lcr_rnd m ((val s + val t - val (lcrH m s t)) + a)
  rw [← v0] at r0
  have M0 := abs_nonneg (val s + val t)
  obtain ⟨c1, c2⟩ := lf_sumM (M := |val s + val t|) (Y := Real.log (val x) / L)
    (e1 := val s + val t - val (lcrH m s t)) (a := a) (le_trans (by norm_num) hB0) hB1
    (mul_self_nonneg (val v)) rfl hM0 rv2 hqQ hq hG rh (by rw [RndM, sub_self, abs_zero]; positivity)
    (ba.trans (by linarith only [M0])) (by
      generalize val v * val (d64 P.c0h) - val t + val (ExecFloat.Binary.fma v (d64 P.c0l) lo m) = w at *
      have := abs_add_le (val s + val t + w + lfG L (val v) - Real.log (val x) / L) (a - w)
      rw [show val s + val t + w + lfG L (val v) - Real.log (val x) / L + (a - w) =
        val s + val t + a + lfG L (val v) - Real.log (val x) / L by ring] at this
      linarith only [this, key, da, M0]) r0 rl
  exact ⟨fh, fl, hH, (rh.abs_le le_rfl).1, c1, c2⟩

/-- **The kernel** `h + l` of `lcrEnd` in any mode, without its test. -/
theorem lcrKer_spec (m : Mode) {P : LFWords} {L : ℝ} {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (F : LCRFront L v s t a Y) :
    Fin64 (lcrH m s t) ∧ Fin64 (lcrL m P v s t a) ∧ |val (lcrH m s t)| ≤ 1102 ∧
      |val (lcrH m s t) - (val s + val t)| ≤ |val s + val t| / 2 ^ 52 + 1 / 2 ^ 199 ∧
      |val (lcrH m s t) + val (lcrL m P v s t a) - Y| ≤ (83 / 10 * B + φ) / 2 ^ 53 * (val v * val v) +
        (1 / 2 ^ 70 + 1 / 2 ^ 72) * |val s + val t| ∧
      |val (lcrL m P v s t a)| ≤ 103 / 100 * B * (val v * val v) + |val s + val t| / 2 ^ 20 := by
  have hM0 := F.hM0
  have hst1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [F.hsb, F.htb])
  obtain ⟨fh, rh, hH, fd, vd⟩ := lcrH_sub m F.fs F.ft F.hsg F.hsb F.htb F.hts
  have hd1 : val (ExecFloat.Binary.sub s (lcrH m s t) m) + val t = val s + val t - val (lcrH m s t) := by
    rw [vd]; ring
  have hsmall : |val s + val t - val (lcrH m s t)| ≤ 1 := by
    have := (rh.abs_le hst1).1
    rw [abs_sub_comm]; linarith only [this]
  obtain ⟨fe, re⟩ := lcr_add m fd F.ft (by rw [hd1]; exact hsmall.trans (by norm_num))
  rw [hd1] at re
  have hs2 : |val (ExecFloat.Binary.add (ExecFloat.Binary.sub s (lcrH m s t) m) t m) + val a| ≤ 3 := by
    have a1 := abs_add_le (val (ExecFloat.Binary.add (ExecFloat.Binary.sub s (lcrH m s t) m) t m)) (val a)
    linarith only [a1, (re.abs_le hsmall).2, F.ha, hst1]
  obtain ⟨fl0, rl0⟩ := lcr_add m fe F.fa (hs2.trans (by norm_num))
  obtain ⟨rv2, q, hqQ, hq, fl, rl⟩ := lcrLQ_quint m hQ F.fv F.hv fl0
    (by have := (rl0.abs_le hs2).2; linarith only [this])
  have hb := hQ.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1
  push_cast at hB0 hB1
  obtain ⟨c1, c2⟩ := lf_sumM (M := |val s + val t|) (le_trans (by norm_num) hB0) hB1
    (mul_self_nonneg (val v)) rfl hM0 rv2 hqQ hq (hQ.poly (val v) F.hv) rh re F.ha F.hY rl0 rl
  exact ⟨fh, fl, hH, (rh.abs_le le_rfl).1, c1, c2⟩

/-- **The kernel in any mode** and base. -/
theorem lcrTail_spec (m : Mode) {two e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L)
    (he : e = true → L = 1) (h2 : two = true → LFBase2 P) {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) {v s t lo : Binary64} (ev : v = lcrV m P x)
    (es : s = lcrSQ m two P x) (et : t = lcrT m e P v) (el : lo = lcrLoQ m two P x) :
    Fin64 (lcrH m s t) ∧ Fin64 (lcrLQ m P v (lcrL0 m e P v s t lo)) ∧ |val (lcrH m s t)| ≤ 1102 ∧
      |val (lcrH m s t) - (val s + val t)| ≤ |val s + val t| / 2 ^ 52 + 1 / 2 ^ 199 ∧
      |val (lcrH m s t) + val (lcrLQ m P v (lcrL0 m e P v s t lo)) - Real.log (val x) / L| ≤
        (83 / 10 * B + φ) / 2 ^ 53 * (val v * val v) + (1 / 2 ^ 70 + 1 / 2 ^ 72) * |val s + val t| ∧
      |val (lcrLQ m P v (lcrL0 m e P v s t lo))| ≤
        103 / 100 * B * (val v * val v) + |val s + val t| / 2 ^ 20 := by
  cases e
  · exact lcrLQ_spec m hP h2 hQ hx hn h1 ev es et el
  · have F := (lcrFrontQ m hP he h2 hx hn h1).1
    subst ev es et el
    have K := lcrKer_spec m hQ F
    have e1 : lcrL m P (lcrV m P x) (lcrSQ m two P x) (lcrT m true P (lcrV m P x))
        (lcrA m true P (lcrV m P x) (lcrLoQ m two P x) (lcrT m true P (lcrV m P x))) =
          lcrLQ m P (lcrV m P x) (lcrL0 m true P (lcrV m P x) (lcrSQ m two P x)
            (lcrT m true P (lcrV m P x)) (lcrLoQ m two P x)) := by
      simp only [lcrL, lcrLQ, lcrL0, lcrA, ↓reduceIte]
    rw [e1] at K
    exact K

/-! ## Round to nearest -/

private theorem lcrH_nearest (s t : Binary64) : lcrH .nearest s t = s + t := rfl

private theorem sub_nearest (a b : Binary64) : ExecFloat.Binary.sub a b .nearest = a - b := rfl

private theorem add_nearest (a b : Binary64) : ExecFloat.Binary.add a b .nearest = a + b := rfl

private theorem lcrL0_nearest (P : LFWords) (v s t lo : Binary64) :
    lcrL0 .nearest false P v s t lo = lfL0 false P v s t lo := by
  simp only [lcrL0, lfL0, Bool.false_eq_true, ↓reduceIte, lcrH_nearest, sub_nearest, add_nearest]

private theorem lcrV_nearest (P : LFWords) (x : Binary64) : lcrV .nearest P x = lfV P x := rfl

private theorem lcrS_nearest (P : LFWords) (x : Binary64) : lcrS .nearest P x = lfS P x := rfl

private theorem lcrLo_nearest (P : LFWords) (x : Binary64) : lcrLo .nearest P x = lfLo P x := rfl

private theorem mul_nearest (a b : Binary64) : ExecFloat.Binary.mul a b .nearest = a * b := rfl

private theorem lcrT_nearest (P : LFWords) (x : Binary64) :
    lcrT .nearest false P (lfV P x) = lfT false P x := by
  simp only [lcrT, lfT, Bool.false_eq_true, ↓reduceIte, mul_nearest]

private theorem lcrA_nearest (P : LFWords) (x : Binary64) :
    lcrA .nearest false P (lfV P x) (lfLo P x) (lfT false P x) = lfRest false P x := by
  simp only [lcrA, lfRest, lfA, lfT, Bool.false_eq_true, ↓reduceIte, add_nearest]

/-- **The kernel in round-to-nearest**, in a base other than `e`, with the bounds of `lfCore_spec`. -/
theorem lfLQ_spec {two : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L)
    (h2 : two = true → LFBase2 P) {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) {v s t lo : Binary64} (ev : v = lfV P x)
    (es : s = lcrSQ .nearest two P x) (et : t = lfT false P x) (el : lo = lcrLoQ .nearest two P x) :
    val s = val (lfS P x) ∧ Fin64 (s + t) ∧ Fin64 (lfL P v (v * v) (lfL0 false P v s t lo)) ∧ Fin64 (v * v) ∧
      Rnd (val (v * v)) (val v * val v) ∧ Rnd (val (s + t)) (val s + val t) ∧
      |val (s + t) + val (lfL P v (v * v) (lfL0 false P v s t lo)) - Real.log (val x) / L| ≤
        (41 / 10 * (B : ℝ) + φ) / 2 ^ 53 * (val v * val v) +
          (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * |val s + val t| ∧
      |val (lfL P v (v * v) (lfL0 false P v s t lo))| ≤
        102 / 100 * B * (val v * val v) + |val s + val t| / 2 ^ 23 := by
  have F := (lcrFrontQ .nearest (e := false) hP (by simp) h2 hx hn h1).1
  have hY := (lfFront (e := false) hP (by simp) hx hn h1).hY
  obtain ⟨fc, fm, bm, -, ra, vs, bw⟩ := lcrPartsQ .nearest hP h2 hx hn h1
  rw [lcrV_nearest, lcrT_nearest] at F bm ra bw
  rw [lcrV_nearest] at fm
  rw [lcrLo_nearest, lcrA_nearest] at ra
  rw [lcrS_nearest] at vs
  rw [← vs] at hY
  rw [← ev, ← et, ← es, ← el] at F bm
  rw [← ev, ← et, ← es] at bw hY
  rw [← ev, ← et, ← el] at ra
  rw [← ev, ← el] at fm
  rw [← es] at vs
  have hM0 := F.hM0
  have M0 := abs_nonneg (val s + val t)
  have hst1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [F.hsb, F.htb])
  obtain ⟨fh, rh⟩ := lf_add F.fs F.ft (hst1.trans (by norm_num))
  obtain ⟨fl0, bl0, a, v0, ba, da⟩ := lcrL0_spec .nearest F.fv F.fs F.ft F.hsg F.hsb F.htb F.hts hM0 fc fm
    bm bw
  rw [lcrL0_nearest] at fl0 bl0 v0
  rw [lcrH_nearest] at v0
  have hv' : |val v| ≤ 3 / 512 := F.hv.trans (by norm_num)
  have hW1 : |val v * val v| ≤ 1 / 2 ^ 14 := by
    rw [abs_mul]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lf_mul F.fv F.fv (hW1.trans (by norm_num))
  have hv2 : |val (v * v)| ≤ 1 := by have := (rv2.abs_le hW1).2; linarith only [this]
  have hb := hQ.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1
  push_cast at hB0 hB1
  obtain ⟨q, fq, hqQ, hq, hlq⟩ := lfL_quint hQ F.fv F.hv fv2 rv2 (lfL0 false P v s t lo)
  obtain ⟨fl, rl⟩ := lf_fma fv2 fq fl0 hv2 (hq.trans (by linarith only [hB1] : _ ≤ (1 : ℝ))) bl0 (by norm_num)
  rw [← hlq] at fl rl
  have r0 : Rnd (val (lfL0 false P v s t lo)) ((val s + val t - val (s + t)) + a) := by
    rw [Rnd, v0]; exact rn_err _
  obtain ⟨c1, c2, -⟩ := lf_sumT (M := |val s + val t|) (Y := Real.log (val x) / L) (κ := 0)
    (ka := 9 / 10 / 2 ^ 70 + 1 / 2 ^ 77 + 1 / 2 ^ 89) (e1 := val s + val t - val (s + t)) (a := a)
    (le_trans (by norm_num) hB0) hB1 (mul_self_nonneg (val v)) rfl hM0 rv2 hqQ hq (hQ.poly (val v) F.hv) rh
    (by ring) ba (by
      generalize val v * val (d64 P.c0h) - val t + val (ExecFloat.Binary.fma v (d64 P.c0l) lo .nearest) = w at *
      have a1 := (ra.abs_le bm).1
      have a2 := abs_add_le (val s + val t + val (lfRest false P x) + lfG L (val v) - Real.log (val x) / L)
        ((w - val (lfRest false P x)) + (a - w))
      have a3 := abs_add_le (w - val (lfRest false P x)) (a - w)
      rw [show val s + val t + val (lfRest false P x) + lfG L (val v) - Real.log (val x) / L +
        ((w - val (lfRest false P x)) + (a - w)) =
          val s + val t + a + lfG L (val v) - Real.log (val x) / L by ring] at a2
      rw [abs_sub_comm w] at a3
      push_cast at hY
      linarith only [a1, a2, a3, hY, da, hM0]) r0 rl
  refine ⟨vs, fh, fl, fv2, rv2, rh, c1.trans ?_, c2⟩
  rw [add_zero]
  linarith only [M0]

end Mathri.Log
