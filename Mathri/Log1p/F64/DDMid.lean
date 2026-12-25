/-
The middle tiers (`p4`, `p12`) of the binary64 functions of `log(1 + x)`: the kernel of
`Mathri.Log1p.F64.DDFn` without its compensation, on the same tables, with a shorter polynomial. On the
same domain and `X + T = 1 + x`, and `v`, `s`, `lo`, `d` of `Mathri.Log.F64.CR.FastDD`:

    h  = s + v          (base e)     fma(v, C0h, s)     (another)
    l0 = lo + d                      fma(d, C0h, lo)
    h + fma(v2, q(v), l0)            q a quartic (p4) or a cubic (p12)

`h` loses its rounding error, and `d ≈ (T/X)·(1 + v)` stands for `log(1 + T/X)`: an ulp or two each. The
rest is the polynomial's error, `φ·2^-53·v²` (`dmMain_spec`).
-/
module

public import Mathri.Log1p.F64.DDSpec
import Mathri.Log1p.F64.CR.FastArg
import Mathri.Log1p.Real
import Mathri.Log.F64.CR.FastDDErr
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- The polynomial: the quartic `p0 … p4` if `q4`, else the cubic `p0 … p3`. -/
def dmQ (q4 : Bool) (P : LFWords) (v v2 : Binary64) : Binary64 :=
  let hi := ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2)
  ExecFloat.Binary.fma v2 (if q4 then ExecFloat.Binary.fma v2 (d64 P.p4) hi else hi)
    (ExecFloat.Binary.fma v (d64 P.p1) (d64 P.p0))

/-- The head. -/
def dmH (e : Bool) (P : LFWords) (X : Binary64) : Binary64 :=
  if e then lfS P X + lfV P X else ExecFloat.Binary.fma (lfV P X) (d64 P.c0h) (lfS P X)

/-- The small terms. -/
def dmL0 (e : Bool) (P : LFWords) (X T : Binary64) : Binary64 :=
  if e then lfLo P X + lfD P X T else ExecFloat.Binary.fma (lfD P X T) (d64 P.c0h) (lfLo P X)

/-- `log(X + T)/L`. -/
def dmMain (e q4 : Bool) (P : LFWords) (X T : Binary64) : Binary64 :=
  dmH e P X + ExecFloat.Binary.fma (lfV P X * lfV P X) (dmQ q4 P (lfV P X) (lfV P X * lfV P X))
    (dmL0 e P X T)

/-! ## The program -/

/-- The kernel on `[X, T, …]`. -/
def dmIR (e q4 : Bool) (P : LFWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  lfFrontIR P
    -- d: [lo, s, kf, v, iw, kk, u, ix, X, T, …]
    (.let_ (.mul64 (v# 9) (.mul64 (.ofBits64 (.shl (.isub (.word 2047#64) (v# 5)) 52))
      (l64TabIR P.R (v# 4))))
    -- v2: [d, lo, s, kf, v, …]
    (.let_ (.mul64 (v# 4) (v# 4))
    -- h: [v2, d, lo, s, kf, v, …]
    (.let_ (if e then .add64 (v# 3) (v# 5) else .fma64 (v# 5) (.f64 P.c0h) (v# 3))
    -- l0: [h, v2, d, lo, s, kf, v, …]
    (.let_ (if e then .add64 (v# 3) (v# 2) else .fma64 (v# 2) (.f64 P.c0h) (v# 3))
    -- [l0, h, v2, d, lo, s, kf, v, …]
    (.add64 (v# 1) (.fma64 (v# 2)
      (.fma64 (v# 2)
        (if q4 then .fma64 (v# 2) (.f64 P.p4) (.fma64 (v# 7) (.f64 P.p3) (.f64 P.p2)) else
          .fma64 (v# 7) (.f64 P.p3) (.f64 P.p2))
        (.fma64 (v# 7) (.f64 P.p1) (.f64 P.p0))) (v# 0)))))))

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def ddMidFn (e q4 : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, lpShellIR lo (dmIR e q4 P) (g.cold cold (v# 0))⟩

theorem dmIR_eval (e q4 : Bool) (P : LFWords) {Γ : List Ty} (pool : Nat → Binary32)
    (X T : Binary64) (ρ : Env Γ) :
    (dmIR e q4 P).evalP pool (.cons X (.cons T ρ)) = dmMain e q4 P X T := by
  unfold dmIR
  rw [lfFrontIR_eval]
  cases e <;> cases q4 <;>
    simp only [l64TabIR, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get] <;> rfl

theorem ddMidFn_run (e q4 : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String)
    (x : Binary64) : (ddMidFn e q4 P lo g cold name).run x =
      if lpDom lo x then dmMain e q4 P (lfOnePlus x).1 (lfOnePlus x).2 else g.run x := by
  unfold ddMidFn
  rw [fn1d_run, lpShellIR_eval]
  refine if_congr Iff.rfl ?_ ?_
  · rw [dmIR_eval]
  · rw [Fn1D.cold_eval]; simp only [Exp.evalP, Env.get]

/-! ## The error -/

/-- The polynomial of an instance: the words decode, the coefficients are at most `3/4`, and
`v²·Q(v)` is within `φ·2^-53·v²` of the rest of the logarithm. -/
structure DMPoly (q4 : Bool) (P : LFWords) (G : ℝ → ℝ) (φ : ℚ) (p0 p1 p2 p3 p4 : ℚ) : Prop where
  dec : (decodes P.p0 p0 && decodes P.p1 p1 && decodes P.p2 p2 && decodes P.p3 p3 &&
    decodes P.p4 p4) = true
  bnd : (decide (0 ≤ φ) && decide (|p0| ≤ 3 / 4) && decide (|p1| ≤ 3 / 4) && decide (|p2| ≤ 3 / 4) &&
    decide (|p3| ≤ 3 / 4) && decide (|p4| ≤ 3 / 4)) = true
  cub : q4 = false → p4 = 0
  poly : ∀ v : ℝ, |v| ≤ 23 / 4000 →
    |v * v * quintR p0 p1 p2 p3 p4 0 v - G v| ≤ φ / 2 ^ 53 * (v * v)

/-- One product of the polynomial against the exact one. -/
private theorem step_real {W v2 b B c C r : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 2 ^ 14)
    (rv : Rnd v2 W) (hb : |b| ≤ 2) (hbB : |b - B| ≤ 4 / 2 ^ 53) (hc : |c| ≤ 77 / 100)
    (hcC : |c - C| ≤ 1 / 2 ^ 53) (rr : Rnd r (v2 * b + c)) :
    |r - (W * B + C)| ≤ 2 / 2 ^ 53 ∧ |r| ≤ 78 / 100 := by
  rw [Rnd, abs_of_nonneg hW0] at rv
  have e : r - (W * B + C) = (r - (v2 * b + c)) + ((v2 - W) * b + W * (b - B)) + (c - C) := by ring
  have a1 := abs_add_le ((r - (v2 * b + c)) + ((v2 - W) * b + W * (b - B))) (c - C)
  have a2 := abs_add_le (r - (v2 * b + c)) ((v2 - W) * b + W * (b - B))
  have a3 := abs_add_le ((v2 - W) * b) (W * (b - B))
  rw [abs_mul, abs_mul, abs_of_nonneg hW0] at a3
  have m1 := mul_le_mul rv hb (abs_nonneg _) (by positivity)
  have m2 := mul_le_mul hW1 hbB (abs_nonneg _) (by norm_num)
  have hv2 : |v2| ≤ 1 / 2 ^ 13 := by
    have := abs_sub_abs_le_abs_sub v2 W
    rw [abs_of_nonneg hW0] at this
    linarith only [this, rv, hW1]
  have m3 := mul_le_mul hv2 hb (abs_nonneg _) (by norm_num)
  have a4 := abs_add_le (v2 * b) c
  rw [abs_mul] at a4
  rw [Rnd] at rr
  have a5 := abs_sub_abs_le_abs_sub r (v2 * b + c)
  exact ⟨by rw [e]; linarith only [a1, a2, a3, m1, m2, rr, a4, m3, hc, hcC, hW1],
    by linarith only [a5, rr, a4, m3, hc]⟩

/-- **The polynomial** within `2·2^-53`. -/
theorem dmQ_spec {q4 : Bool} {P : LFWords} {G : ℝ → ℝ} {φ p0 p1 p2 p3 p4 : ℚ}
    (hP : DMPoly q4 P G φ p0 p1 p2 p3 p4) {v v2 : Binary64} (fv : Fin64 v)
    (hv : |val v| ≤ 23 / 4000) (fv2 : Fin64 v2) (rv2 : Rnd (val v2) (val v * val v)) :
    Fin64 (dmQ q4 P v v2) ∧
      |val (dmQ q4 P v v2) - quintR p0 p1 p2 p3 p4 0 (val v)| ≤ 2 / 2 ^ 53 ∧
      |val (dmQ q4 P v v2)| ≤ 78 / 100 := by
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩ := hd
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨-, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩ := hb
  have cast : ∀ {x : ℚ}, |x| ≤ 3 / 4 → |(x : ℝ)| ≤ 3 / 4 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  replace b0 := cast b0; replace b1 := cast b1; replace b2 := cast b2; replace b3 := cast b3
  replace b4 := cast b4
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  have hv2 : |val v2| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  -- a linear part
  have lin : ∀ {a b : Binary64} {A B : ℚ}, Fin64 a → Fin64 b → val a = A → val b = B →
      |(A : ℝ)| ≤ 3 / 4 → |(B : ℝ)| ≤ 3 / 4 → Fin64 (ExecFloat.Binary.fma v a b) ∧
        |val (ExecFloat.Binary.fma v a b) - (val v * A + B)| ≤ 1 / 2 ^ 53 ∧
        |val (ExecFloat.Binary.fma v a b)| ≤ 77 / 100 := by
    intro a b A B fa fb ha hb hA hB
    obtain ⟨f, r⟩ := lf_fma (A := 1) (B := 1) (C := 1) fv fa fb (by linarith only [hv])
      (by rw [ha]; linarith only [hA]) (by rw [hb]; linarith only [hB]) (by norm_num)
    rw [ha, hb] at r
    have h1 := abs_add_le (val v * (A : ℝ)) B
    rw [abs_mul] at h1
    have h2 := mul_le_mul hv hA (abs_nonneg _) (by norm_num)
    obtain ⟨r1, r2⟩ := r.abs_le (X := 76 / 100) (by linarith only [h1, h2, hB])
    exact ⟨f, by linarith only [r1], by linarith only [r2]⟩
  obtain ⟨g1, r1, s1⟩ := lin f1 f0 w1 w0 b1 b0
  obtain ⟨g2, r2, s2⟩ := lin f3 f2 w3 w2 b3 b2
  unfold dmQ
  dsimp only
  set lo := ExecFloat.Binary.fma v (d64 P.p1) (d64 P.p0)
  set hi := ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2)
  cases q4
  · have h4 := hP.cub rfl
    subst h4
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨g, r⟩ := lf_fma (A := 1) (B := 1) (C := 1) fv2 g2 g1 hv2 (by linarith only [s2])
      (by linarith only [s1]) (by norm_num)
    obtain ⟨k1, k2⟩ := step_real hW0 hW1 rv2 (B := val v * p3 + p2)
      (C := val v * p1 + p0) (by linarith only [s2]) (by linarith only [r2]) s1 r1 r
    refine ⟨g, ?_, k2⟩
    convert k1 using 2
    unfold quintR; push_cast; ring
  · simp only [↓reduceIte]
    obtain ⟨g3, r3⟩ := lf_fma (A := 1) (B := 1) (C := 1) fv2 f4 g2 hv2
      (by rw [w4]; linarith only [b4]) (by linarith only [s2]) (by norm_num)
    rw [w4] at r3
    obtain ⟨j1, j2⟩ := step_real hW0 hW1 rv2 (b := (p4 : ℝ)) (B := p4) (by linarith only [b4])
      (by rw [sub_self, abs_zero]; positivity) s2 r2 r3
    obtain ⟨g, r⟩ := lf_fma (A := 1) (B := 1) (C := 1) fv2 g3 g1 hv2 (by linarith only [j2])
      (by linarith only [s1]) (by norm_num)
    obtain ⟨k1, k2⟩ := step_real hW0 hW1 rv2
      (B := val v * val v * p4 + (val v * p3 + p2)) (C := val v * p1 + p0)
      (by linarith only [j2]) (by linarith only [j1]) s1 r1 r
    refine ⟨g, ?_, k2⟩
    convert k1 using 2
    unfold quintR; push_cast; ring

/-- The error on real numbers, `M = |s + v·c|`, `c` near `1/L`: `z` near `h + l`. The head is
within `β·2^-53·M`, `β = 1` where one rounding makes it. -/
private theorem dm_real {L c Kk s lo v W v2 q Q φ Φ β δ d D h l0 l r G ℓ M : ℝ}
    (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10) (hc0 : 0 ≤ c) (hc1 : c ≤ 3 / 2)
    (hcL : |c * L - 1| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 99) (hM : M = |s + v * c|) (hv : |v| ≤ 23 / 4000)
    (hW : W = v * v) (hvM : |v| ≤ 297 / 100 * (M * L)) (hWM : W ≤ 17 / 1000 * (M * L))
    (hsM : |s| ≤ 4 * M) (hlo : |lo| ≤ |s| / 2 ^ 29) (hK : |(s + lo) * L - Kk| ≤ |s| / 2 ^ 72)
    (hδ : |δ| ≤ 101 / 100 / 2 ^ 53) (hD : D = δ * (1 + v)) (rd : Rnd d D)
    (hβ : β ≤ 4) (rh : |h - (s + v * c)| ≤ β / 2 ^ 53 * M + 1 / 2 ^ 198)
    (r0 : |l0 - (lo + d * c)| ≤ |lo + d * c| / 2 ^ 53 + 2 / 2 ^ 106)
    (rv : Rnd v2 W) (hq : |q| ≤ 78 / 100) (hqQ : |q - Q| ≤ 4 / 2 ^ 53)
    (rl : |l - (v2 * q + l0)| ≤ 101 / 100 * (|v2 * q| + |v2 * q + l0|) / 2 ^ 53 + 1 / 2 ^ 198)
    (rr : Rnd r (h + l))
    (hG : G * L = Real.log (1 + v) - v) (hφ : |W * Q - G| ≤ φ / 2 ^ 53 * W) (hφ0 : 0 ≤ φ)
    (hΦ : φ * L * (17 / 1000) ≤ Φ)
    (hℓ : ℓ = Kk + Real.log (1 + v) + Real.log (1 + δ)) (hℓ0 : 1 / 2 ^ 27 ≤ |ℓ|) :
    |r - ℓ / L| ≤ (Φ + β + 51 / 10) / 2 ^ 53 * M ∧ 96 / 100 * M ≤ |ℓ / L| ∧
      |h| ≤ 2 * M ∧ |l| ≤ M := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hM0 : 0 ≤ M := hM ▸ abs_nonneg _
  have hW0 : 0 ≤ W := hW ▸ mul_self_nonneg v
  have hW1 : W ≤ 1 / 2 ^ 14 := by
    rw [hW, ← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  have hML : M * L ≤ 24 / 10 * M := by
    have := mul_le_mul_of_nonneg_left hL2 hM0; linarith only [this]
  have hv1 := abs_le.1 hv
  -- division by `L`
  have dv : ∀ {x e : ℝ}, |x| ≤ e * L → |x / L| ≤ e := fun h => by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]; exact h
  have hLe : ∀ {e : ℝ}, 0 ≤ e → e ≤ 3 / 2 * e * L := fun he => by
    have := mul_le_mul_of_nonneg_left hL1 he; linarith only [this, he]
  -- `log(1 + δ)`
  have hlin := log1p_lin (x := δ) (by linarith only [hδ])
  have hδ2 : 2 * δ ^ 2 ≤ 3 / 2 ^ 106 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg δ) hδ 2
    linarith only [this]
  have bD : |D| ≤ 102 / 100 / 2 ^ 53 := by
    rw [hD, abs_mul]
    have h1 : |1 + v| ≤ 1006 / 1000 := by
      rw [abs_le]; constructor <;> linarith only [hv1.1, hv1.2]
    have := mul_le_mul hδ h1 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨ed, bd⟩ := rd.abs_le bD
  -- the part of `T`
  have hcL' : |c - 1 / L| ≤ 3 / 2 / 2 ^ 54 := by
    rw [show c - 1 / L = (c * L - 1) / L by field_simp]
    refine dv (hcL.trans ?_)
    linarith only [hL1]
  have T1 : |d * c - Real.log (1 + δ) / L| ≤ 300 / 100 / 2 ^ 53 * M + 1 / 2 ^ 103 := by
    have e : d * c - Real.log (1 + δ) / L = (d - D) * c + D * (c - 1 / L) + δ * v / L +
        -((Real.log (1 + δ) - δ) / L) := by rw [hD]; field_simp; ring
    rw [e]
    have a1 := abs_add_le ((d - D) * c + D * (c - 1 / L) + δ * v / L)
      (-((Real.log (1 + δ) - δ) / L))
    have a2 := abs_add_le ((d - D) * c + D * (c - 1 / L)) (δ * v / L)
    have a3 := abs_add_le ((d - D) * c) (D * (c - 1 / L))
    rw [abs_neg] at a1
    rw [abs_mul, abs_mul, abs_of_nonneg hc0] at a3
    have m1 := mul_le_mul ed hc1 hc0 (by norm_num)
    have m2 := mul_le_mul bD hcL' (abs_nonneg _) (by norm_num)
    have m3 : |δ * v / L| ≤ 300 / 100 / 2 ^ 53 * M := by
      refine dv ?_
      rw [abs_mul]
      have h1 := mul_le_mul hδ hvM (abs_nonneg _) (by norm_num)
      have h2 : 0 ≤ M * L := mul_nonneg hM0 hL0.le
      linarith only [h1, h2]
    have m4 : |(Real.log (1 + δ) - δ) / L| ≤ 3 / 2 * (3 / 2 ^ 106) :=
      dv ((hlin.trans hδ2).trans (hLe (by norm_num)))
    linarith only [a1, a2, a3, m1, m2, m3, m4]
  -- the exact parts
  have T2 : |v * (c - 1 / L)| ≤ 745 / 1000 / 2 ^ 53 * M := by
    rw [show v * (c - 1 / L) = v * (c * L - 1) / L by field_simp]
    refine dv ?_
    rw [abs_mul]
    have h1 := mul_le_mul hvM hcL (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ M * L := mul_nonneg hM0 hL0.le
    linarith only [h1, h2]
  have T3 : |((s + lo) * L - Kk) / L| ≤ 6 / 2 ^ 72 * M := by
    refine dv (hK.trans ?_)
    have := mul_le_mul_of_nonneg_left hL1 hM0
    linarith only [this, hsM, hM0]
  have T4 : φ / 2 ^ 53 * W ≤ Φ / 2 ^ 53 * M := by
    have h1 := mul_le_mul_of_nonneg_left hWM hφ0
    have h2 := mul_le_mul_of_nonneg_right hΦ hM0
    linarith only [h1, h2]
  have e1 : s + v * c + lo + d * c + W * Q - ℓ / L = v * (c - 1 / L) + ((s + lo) * L - Kk) / L +
      (d * c - Real.log (1 + δ) / L) + (W * Q - G) := by
    have : G = (Real.log (1 + v) - v) / L := by rw [← hG]; field_simp
    rw [hℓ, this]; field_simp; ring
  have E1 : |s + v * c + lo + d * c + W * Q - ℓ / L| ≤
      (Φ + 3746 / 1000) / 2 ^ 53 * M + 1 / 2 ^ 103 := by
    rw [e1]
    have a1 := abs_add_le (v * (c - 1 / L) + ((s + lo) * L - Kk) / L +
      (d * c - Real.log (1 + δ) / L)) (W * Q - G)
    have a2 := abs_add_le (v * (c - 1 / L) + ((s + lo) * L - Kk) / L) (d * c - Real.log (1 + δ) / L)
    have a3 := abs_add_le (v * (c - 1 / L)) (((s + lo) * L - Kk) / L)
    linarith only [a1, a2, a3, T1, T2, T3, T4, hφ, hM0]
  -- the size of the result, and `M` from below
  have hdc : |d * c| ≤ 160 / 100 / 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg hc0]
    have := mul_le_mul bd hc1 hc0 (by norm_num); linarith only [this]
  have hGb : |G| ≤ 18 / 1000 * M := by
    have h1 : |G * L| ≤ 58 / 10000 * |v| := by rw [hG]; exact log_rest hv
    rw [abs_mul, abs_of_pos hL0] at h1
    refine le_of_mul_le_mul_right ?_ hL0
    linarith only [h1, hvM, mul_nonneg hM0 hL0.le]
  have e2 : ℓ / L - (s + v * c) = lo - v * (c - 1 / L) - ((s + lo) * L - Kk) / L +
      Real.log (1 + δ) / L + G := by
    have : G = (Real.log (1 + v) - v) / L := by rw [← hG]; field_simp
    rw [hℓ, this]; field_simp; ring
  have E2 : |ℓ / L - (s + v * c)| ≤ 19 / 1000 * M + 2 / 2 ^ 53 := by
    rw [e2]
    have a1 := abs_add_le (lo - v * (c - 1 / L) - ((s + lo) * L - Kk) / L + Real.log (1 + δ) / L) G
    have a2 := abs_add_le (lo - v * (c - 1 / L) - ((s + lo) * L - Kk) / L) (Real.log (1 + δ) / L)
    have a3 := abs_sub (lo - v * (c - 1 / L)) (((s + lo) * L - Kk) / L)
    have a4 := abs_sub lo (v * (c - 1 / L))
    have m1 : |Real.log (1 + δ) / L| ≤ 3 / 2 * (102 / 100 / 2 ^ 53) := by
      refine dv (le_trans ?_ (hLe (by norm_num)))
      have := abs_sub_abs_le_abs_sub (Real.log (1 + δ)) δ
      linarith only [this, hlin, hδ2, hδ]
    linarith only [a1, a2, a3, a4, m1, T2, T3, hGb, hlo, hsM, hM0]
  have hM1 : 1 / 2 ^ 29 ≤ M := by
    have h1 : 1 / 2 ^ 27 ≤ |ℓ / L| * (24 / 10) := by
      rw [abs_div, abs_of_pos hL0, div_mul_eq_mul_div, le_div_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg ℓ)
      linarith only [this, hℓ0, hL2]
    have h2 := abs_sub_abs_le_abs_sub (ℓ / L) (s + v * c)
    rw [← hM] at h2
    linarith only [h1, h2, E2]
  -- the roundings
  have hβM : β / 2 ^ 53 * M ≤ 4 / 2 ^ 53 * M :=
    mul_le_mul_of_nonneg_right (by linarith only [hβ]) hM0
  rw [Rnd, abs_of_nonneg hW0] at rv
  have hWM' : W ≤ 41 / 1000 * M := by linarith only [hWM, hML, hM0]
  have b0 : |lo + d * c| ≤ M / 2 ^ 20 := by
    have := abs_add_le lo (d * c); linarith only [this, hdc, hlo, hsM, hM1]
  have x0 : |l0 - (lo + d * c)| ≤ M / 2 ^ 72 := by linarith only [r0, b0, hM1]
  have y0 : |l0| ≤ 101 / 100 * M / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub l0 (lo + d * c); linarith only [this, x0, b0, hM0]
  have hv2 : |v2| ≤ 42 / 1000 * M := by
    have := abs_sub_abs_le_abs_sub v2 W
    rw [abs_of_nonneg hW0] at this
    linarith only [this, rv, hWM', hM1]
  have bq : |v2 * q| ≤ 34 / 1000 * M := by
    rw [abs_mul]
    have := mul_le_mul hv2 hq (abs_nonneg _) (by positivity); linarith only [this, hM0]
  have bl : |v2 * q + l0| ≤ 35 / 1000 * M := by
    have := abs_add_le (v2 * q) l0; linarith only [this, bq, y0, hM1]
  have x1 : |l - (v2 * q + l0)| ≤ 72 / 1000 / 2 ^ 53 * M := by linarith only [rl, bq, bl, hM1]
  have y1 : |l| ≤ 36 / 1000 * M := by
    have := abs_sub_abs_le_abs_sub l (v2 * q + l0); linarith only [this, x1, bl, hM0]
  have bh : |h| ≤ 1001 / 1000 * M := by
    have := abs_sub_abs_le_abs_sub h (s + v * c)
    rw [← hM] at this; linarith only [this, rh, hβM, hM1]
  have br : |h + l| ≤ 1038 / 1000 * M := by
    have := abs_add_le h l; linarith only [this, bh, y1, hM1]
  obtain ⟨x2, -⟩ := rr.abs_le br
  have x3 : |v2 * q - W * Q| ≤ 20 / 100 / 2 ^ 53 * M := by
    have e : v2 * q - W * Q = (v2 - W) * q + W * (q - Q) := by ring
    rw [e]
    have a1 := abs_add_le ((v2 - W) * q) (W * (q - Q))
    rw [abs_mul, abs_mul, abs_of_nonneg hW0] at a1
    have m1 := mul_le_mul rv hq (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left hqQ hW0
    have h200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 90 * M := by linarith only [hM1]
    linarith only [a1, m1, m2, hWM', h200, hM0]
  refine ⟨?_, ?_, by linarith only [bh, hM0], by linarith only [y1, hM1]⟩
  · have e : r - ℓ / L = (r - (h + l)) + (h - (s + v * c)) + (l - (v2 * q + l0)) +
        (v2 * q - W * Q) + (l0 - (lo + d * c)) + (s + v * c + lo + d * c + W * Q - ℓ / L) := by ring
    rw [e]
    have a1 := abs_add_le ((r - (h + l)) + (h - (s + v * c)) + (l - (v2 * q + l0)) +
        (v2 * q - W * Q) + (l0 - (lo + d * c))) (s + v * c + lo + d * c + W * Q - ℓ / L)
    have a2 := abs_add_le ((r - (h + l)) + (h - (s + v * c)) + (l - (v2 * q + l0)) +
        (v2 * q - W * Q)) (l0 - (lo + d * c))
    have a3 := abs_add_le ((r - (h + l)) + (h - (s + v * c)) + (l - (v2 * q + l0))) (v2 * q - W * Q)
    have a4 := abs_add_le ((r - (h + l)) + (h - (s + v * c))) (l - (v2 * q + l0))
    have a5 := abs_add_le (r - (h + l)) (h - (s + v * c))
    linarith only [a1, a2, a3, a4, a5, x0, x1, x2, x3, rh, E1, hM1]
  · have := abs_sub_abs_le_abs_sub (s + v * c) (ℓ / L)
    rw [abs_sub_comm, ← hM] at this
    linarith only [this, E2, hM1]

/-- An instance of a middle tier: base `L`, the words `P`, the domain from `lo` (as `LpInst`), the error
`β·2^-53` of the head, and the bound `2^N` ulp. -/
structure DmInst (e q4 : Bool) (P : LFWords) (L : ℝ) (lo : BitVec 64) (β : ℝ) (N : ℕ) : Prop where
  base : e = true → L = 1
  lo_le : 0x3e50000000000000 ≤ lo.toNat
  lo_lt : lo.toNat < 0x4340000000000000
  inst : ∃ Llo Lhi ch cl c0h c0l φ p0 p1 p2 p3 p4 : ℚ, ∃ Φ : ℝ,
    LFInst P L Llo Lhi ch cl c0h c0l ∧ DMPoly q4 P (lfG L) φ p0 p1 p2 p3 p4 ∧
      |(c0l : ℝ)| * L ≤ 1 / 2 ^ 55 ∧ (φ : ℝ) * L * (17 / 1000) ≤ Φ ∧ Φ + β + 51 / 10 ≤ 96 / 100 * 2 ^ N

/-- The constant of the base. -/
theorem dm_const {e : Bool} {L c0h c0l : ℝ} (hb : e = true → L = 1) (hL1 : 69 / 100 ≤ L)
    (hc : |(c0h + c0l) * L - 1| ≤ 1 / 2 ^ 99) (hcl : |c0l| * L ≤ 1 / 2 ^ 55) (hc0 : 4 / 10 ≤ c0h)
    (hc1 : c0h ≤ 3 / 2) : |(if e then 1 else c0h) * L - 1| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 99 ∧
      0 ≤ (if e then 1 else c0h) ∧ (if e then 1 else c0h) ≤ 3 / 2 := by
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, by linarith only [hc0], hc1⟩
    rw [show c0h * L - 1 = (c0h + c0l) * L - 1 - c0l * L by ring]
    have := abs_sub ((c0h + c0l) * L - 1) (c0l * L)
    rw [abs_mul c0l, abs_of_pos (by linarith only [hL1] : 0 < L)] at this
    linarith only [this, hc, hcl]
  · simp only [↓reduceIte]
    rw [hb rfl]; norm_num

/-- `|v|`, `|s|`, `|lo|` and the head's error against `|s + v·c|`. -/
theorem dm_size {P : LFWords} {L c : ℝ} {X v s lo : Binary64} {k : ℤ} {r : ℝ}
    (h : LFRedV P L X k r v s lo) (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hcL : |c * L - 1| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 99) (hc0 : 0 ≤ c) :
    |val v| ≤ 297 / 100 * (|val s + val v * c| * L) ∧
      val v * val v ≤ 17 / 1000 * (|val s + val v * c| * L) ∧
      |val s| ≤ 4 * |val s + val v * c| ∧ |val v * c| ≤ 298 / 100 * |val s + val v * c| ∧
      |val lo| ≤ |val s| / 2 ^ 29 ∧
      |(val s + val lo) * L - (k * Real.log 2 - Real.log r)| ≤ |val s| / 2 ^ 72 := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hv := h.hv
  have hvv : val v * val v ≤ 23 / 4000 * |val v| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have k1 : |val v * c| * L ≤ (1 + 1 / 2 ^ 54) * |val v| ∧
      (1 - 1 / 2 ^ 54) * |val v| ≤ |val v * c| * L := by
    rw [abs_mul, abs_of_nonneg hc0]
    obtain ⟨j1, j2⟩ := abs_le.1 hcL
    have h0 := abs_nonneg (val v)
    have i1 := mul_le_mul_of_nonneg_left j1 h0
    have i2 := mul_le_mul_of_nonneg_left j2 h0
    constructor <;> linarith only [i1, i2, h0]
  rcases h.hs with ⟨s0, l0, hk⟩ | ⟨s1, l1, l, e0, e1⟩
  · rw [s0, l0, hk, zero_add]
    refine ⟨by linarith only [k1.2, abs_nonneg (val v)],
      by linarith only [k1.2, hvv, abs_nonneg (val v)], by rw [abs_zero]; positivity,
      by linarith only [abs_nonneg (val v * c)], by norm_num, by norm_num⟩
  · have hM0 := abs_sub_abs_le_abs_sub (val s) (-(val v * c))
    rw [abs_neg, sub_neg_eq_add] at hM0
    have hM1 := mul_le_mul_of_nonneg_right hM0 hL0.le
    refine ⟨by linarith only [hM1, k1.1, s1, hv], by linarith only [hM1, k1.1, s1, hv, hvv], ?_, ?_, l1, ?_⟩
    · refine le_of_mul_le_mul_right ?_ hL0
      linarith only [hM1, k1.1, s1, hv]
    · refine le_of_mul_le_mul_right ?_ hL0
      linarith only [hM1, k1.1, s1, hv]
    · have := abs_add_le ((val s + l) * L - (k * Real.log 2 - Real.log r)) ((val lo - l) * L)
      rw [show (val s + l) * L - (k * Real.log 2 - Real.log r) + (val lo - l) * L =
        (val s + val lo) * L - (k * Real.log 2 - Real.log r) by ring, abs_mul _ L, abs_of_pos hL0] at this
      have m1 := mul_le_mul e0 hL2 hL0.le (by positivity)
      linarith only [this, m1, e1, abs_nonneg (val s)]

/-- **A middle tier**, from the operations of a program: the front's `v`, `s`, `lo` and `d`, then `v2`,
the polynomial `q`, the head `h`, the small terms `l0` and the tail `l`. -/
theorem dm_core {q4 : Bool} {P : LFWords} {L β : ℝ} {N : ℕ} {φ p0 p1 p2 p3 p4 : ℚ} {Φ c : ℝ}
    {X T v s lo v2 q h l0 l : Binary64} {k : ℤ} {r : ℝ} (hR : LFRedV P L X k r v s lo)
    (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10) (hcL : |c * L - 1| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 99)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 3 / 2) (hQ : DMPoly q4 P (lfG L) φ p0 p1 p2 p3 p4)
    (hΦ : (φ : ℝ) * L * (17 / 1000) ≤ Φ) (hN : Φ + β + 51 / 10 ≤ 96 / 100 * 2 ^ N)
    (hβ : β ≤ 4) (k1 : 2 ^ (-1022 : ℤ) ≤ val X) (k2 : val X ≤ 2 ^ (1020 : ℤ)) (fT : Fin64 T)
    (k3 : |val T| ≤ (101 / 100 : ℝ) / 2 ^ 53 * val X) (h27 : 1 / 2 ^ 27 ≤ |Real.log (val X + val T)|)
    (rv2 : Rnd (val v2) (val v * val v)) (hq : |val q| ≤ 78 / 100)
    (hqQ : |val q - quintR p0 p1 p2 p3 p4 0 (val v)| ≤ 4 / 2 ^ 53) (fh : Fin64 h) (fl : Fin64 l)
    (rh : |val h - (val s + val v * c)| ≤ β / 2 ^ 53 * |val s + val v * c| + 1 / 2 ^ 198)
    (r0 : |val l0 - (val lo + val (lfD P X T) * c)| ≤
      |val lo + val (lfD P X T) * c| / 2 ^ 53 + 2 / 2 ^ 106)
    (rl : |val l - (val v2 * val q + val l0)| ≤
      101 / 100 * (|val v2 * val q| + |val v2 * val q + val l0|) / 2 ^ 53 + 1 / 2 ^ 198)
    (hb : |val h + val l| ≤ 2 ^ 13) :
    Fin64 (h + l) ∧ |val (h + l) - Real.log (val X + val T) / L| ≤
      2 ^ (N : ℤ) * ulp (Real.log (val X + val T) / L) := by
  have hL0 : 0 < L := by linarith only [hL1]
  obtain ⟨-, -, hδ, rd, hℓ⟩ := lfD_spec hR (by norm_num) k1 k2 fT k3
  obtain ⟨m1, m2, m3, -, m4, m5⟩ := dm_size hR hL1 hL2 hcL hc0
  obtain ⟨fr, rr⟩ := lf_add fh fl hb
  have hφ0 : 0 ≤ (φ : ℝ) := by
    have hb := hQ.bnd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact_mod_cast hb.1.1.1.1.1
  obtain ⟨g1, g2, -, -⟩ := dm_real hL1 hL2 hc0 hc1 hcL rfl hR.hv rfl m1 m2 m3 m4 m5 hδ rfl rd hβ rh
    r0 rv2 hq hqQ rl rr (by rw [lfG, div_mul_cancel₀ _ hL0.ne']) (hQ.poly _ hR.hv) hφ0 hΦ hℓ h27
  refine ⟨fr, g1.trans ?_⟩
  have hu := ulp_ge (Real.log (val X + val T) / L)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [zpow_natCast]
  have hN0 : (0 : ℝ) < 2 ^ N := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hN0.le)
  have j1 := mul_le_mul_of_nonneg_right hN (abs_nonneg (val s + val v * c))
  have j2 := mul_le_mul_of_nonneg_left g2 hN0.le
  linarith only [j1, j2]

/-- **A middle tier on `x`** in its domain: within `2^N` ulp. -/
theorem dmMain_spec {e q4 : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} {N : ℕ}
    (hI : DmInst e q4 P L lo 1 N) {x : Binary64} (hd : lpDom lo x) :
    Fin64 (dmMain e q4 P (lfOnePlus x).1 (lfOnePlus x).2) ∧
      |val (dmMain e q4 P (lfOnePlus x).1 (lfOnePlus x).2) - Real.log (1 + val x) / L| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / L) := by
  obtain ⟨hb, hl, hl2, Llo, Lhi, ch, cl, c0h, c0l, φ, p0, p1, p2, p3, p4, Φ, hT, hQ, hcl, hΦ, hN⟩ := hI
  obtain ⟨hf, h26, -, h1, -⟩ := lpDom_spec hl hl2 hd
  obtain ⟨fX, fT, k1, k2, k3, hXT⟩ := lpArg hl hl2 hd
  obtain ⟨h27, -⟩ := lp_ell hf (lp_ge_m1 hf h1) h26
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, -, hc0, hc1⟩ := lfBase_spec hT.base hT.hL
  obtain ⟨k, r, h⟩ := lfRed_spec hT fX k1
  rw [← hXT] at h27 ⊢
  generalize (lfOnePlus x).1 = X at *
  generalize (lfOnePlus x).2 = T at *
  obtain ⟨fd, bd, -⟩ := lfD_spec h.toV (by norm_num) k1 k2 fT k3
  have hv := h.hv
  have fv := h.fv
  have hW0 : 0 ≤ val (lfV P X) * val (lfV P X) := mul_self_nonneg _
  have hvv : val (lfV P X) * val (lfV P X) ≤ 23 / 4000 * |val (lfV P X)| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  obtain ⟨fv2, rv2⟩ := lf_mul fv fv (by rw [abs_of_nonneg hW0]; linarith only [hvv, hv])
  have hv2 : |val (lfV P X * lfV P X)| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; linarith only [hvv, hv])).2
    linarith only [this]
  obtain ⟨fq, hqQ, hq⟩ := dmQ_spec hQ fv hv fv2 rv2
  have hdec := hT.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fc, vc⟩ := of_decodes hdec.1.2
  have hlo1 : |val (lfLo P X)| ≤ 1 := by
    rcases h.hs with ⟨-, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0]; norm_num
    · linarith only [l1, h.hsb]
  obtain ⟨hcL, hc0', hc1'⟩ := dm_const hb hL1 hc hcl hc0 hc1
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = if e then 1 else (c0h : ℝ) := ⟨_, rfl⟩
  rw [← hcd] at hcL hc0' hc1'
  have hvc : |val (lfV P X) * c| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hc0']
    have := mul_le_mul hv hc1' hc0' (by norm_num); linarith only [this]
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 13 → |x| ≤ 2 ^ (1023 : ℤ) := fun h => big64 (h.trans (by norm_num))
  -- the head and the small terms
  have hh : Fin64 (dmH e P X) ∧ Rnd (val (dmH e P X)) (val (lfS P X) + val (lfV P X) * c) := by
    have b := abs_add_le (val (lfS P X)) (val (lfV P X) * c)
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcd
      simp only [dmH, Bool.false_eq_true, ↓reduceIte]
      rw [hcd] at b hvc ⊢
      have f := fma_fin fv fc h.fs (big (by
        rw [vc, add_comm]; linarith only [b, hvc, h.hsb]))
      exact ⟨f, by rw [Rnd, fma_val f, vc, add_comm (val (lfS P X))]; exact rn_err _⟩
    · simp only [↓reduceIte] at hcd
      simp only [dmH, ↓reduceIte]
      rw [hcd, mul_one] at b hvc ⊢
      exact lf_add h.fs fv (by linarith only [b, hvc, h.hsb])
  have hl0 : Fin64 (dmL0 e P X T) ∧ Rnd (val (dmL0 e P X T)) (val (lfLo P X) + val (lfD P X T) * c) := by
    have b := abs_add_le (val (lfLo P X)) (val (lfD P X T) * c)
    have b2 : |val (lfD P X T) * c| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg hc0']
      have := mul_le_mul bd hc1' hc0' (by norm_num); linarith only [this]
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcd
      simp only [dmL0, Bool.false_eq_true, ↓reduceIte]
      rw [hcd] at b b2 ⊢
      have f := fma_fin fd fc h.flo (big (by rw [vc, add_comm]; linarith only [b, b2, hlo1]))
      exact ⟨f, by rw [Rnd, fma_val f, vc, add_comm (val (lfLo P X))]; exact rn_err _⟩
    · simp only [↓reduceIte] at hcd
      simp only [dmL0, ↓reduceIte]
      rw [hcd, mul_one] at b b2 ⊢
      exact lf_add h.flo fd (by linarith only [b, b2, hlo1])
  have hl0b : |val (dmL0 e P X T)| ≤ 5 := by
    have b := abs_add_le (val (lfLo P X)) (val (lfD P X T) * c)
    have b2 : |val (lfD P X T) * c| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg hc0']
      have := mul_le_mul bd hc1' hc0' (by norm_num); linarith only [this]
    have := (hl0.2.abs_le (X := 4) (by linarith only [b, b2, hlo1])).2
    linarith only [this]
  obtain ⟨fl, rl⟩ := lf_fma (A := 1) (B := 1) (C := 5) fv2 fq hl0.1 hv2 (by linarith only [hq]) hl0b
    (by norm_num)
  have hlb : |val (ExecFloat.Binary.fma (lfV P X * lfV P X) (dmQ q4 P (lfV P X) (lfV P X * lfV P X))
      (dmL0 e P X T))| ≤ 7 := by
    have b := abs_add_le (val (lfV P X * lfV P X) * val (dmQ q4 P (lfV P X) (lfV P X * lfV P X)))
      (val (dmL0 e P X T))
    rw [abs_mul] at b
    have := mul_le_mul hv2 hq (abs_nonneg _) (by norm_num)
    have := (rl.abs_le (X := 6) (by linarith only [b, this, hl0b])).2
    linarith only [this]
  have hhb : |val (dmH e P X)| ≤ 1102 := by
    have b := abs_add_le (val (lfS P X)) (val (lfV P X) * c)
    have := (hh.2.abs_le (X := 1101) (by linarith only [b, hvc, h.hsb])).2
    linarith only [this]
  refine dm_core (β := 1) h.toV hL1 hL2 hcL hc0' hc1' hQ hΦ hN (by norm_num) k1 k2 fT k3 h27
    rv2 hq (hqQ.trans (by norm_num)) hh.1 fl (hh.2.trans (by linarith only))
    (hl0.2.trans (by linarith only)) (rl.trans ?_)
    ((abs_add_le _ _).trans (by linarith only [hlb, hhb]))
  linarith only [abs_nonneg (val (lfV P X * lfV P X) * val (dmQ q4 P (lfV P X) (lfV P X * lfV P X))),
    abs_nonneg (val (lfV P X * lfV P X) * val (dmQ q4 P (lfV P X) (lfV P X * lfV P X)) + val (dmL0 e P X T))]

end Mathri.Log1p
