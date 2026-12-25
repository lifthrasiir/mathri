/-
The middle tiers of `Mathri.Log1p.F64.DDMid` without FMA, on the same data and the front of
`Mathri.Log1p.F64.NoFma.Fn`, with every FMA a product and a sum:

    h  = s + v          (base e)     s + v·C0h      (another)
    l0 = lo + d                      lo + d·C0h
    h + (v2·q(v) + l0)

In another base the product `v·C0h` rounds too: the head is within `4·2^-53·|h|` instead of one half ulp,
and the tier of the quartic is `p5` instead of `p4` (`dmMainN_spec`).
-/
module

public import Mathri.Log1p.F64.DDMid
public import Mathri.Log1p.F64.NoFma.Fn
import Mathri.Log1p.F64.DDQuick
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- The polynomial. -/
def dmQN (q4 : Bool) (P : LFWords) (v v2 : Binary64) : Binary64 :=
  let hi := v * d64 P.p3 + d64 P.p2
  v2 * (if q4 then v2 * d64 P.p4 + hi else hi) + (v * d64 P.p1 + d64 P.p0)

/-- The head. -/
def dmHN (e : Bool) (P : LFWords) (X : Binary64) : Binary64 :=
  lpnS P X + (if e then lpnV P X else lpnV P X * d64 P.c0h)

/-- The small terms. -/
def dmL0N (e : Bool) (P : LFWords) (X T : Binary64) : Binary64 :=
  lpnLo P X + (if e then lfD P X T else lfD P X T * d64 P.c0h)

/-- `log(X + T)/L`. -/
def dmMainN (e q4 : Bool) (P : LFWords) (X T : Binary64) : Binary64 :=
  dmHN e P X + (lpnV P X * lpnV P X * dmQN q4 P (lpnV P X) (lpnV P X * lpnV P X) + dmL0N e P X T)

/-! ## The program -/

/-- The kernel on `[X, T, …]`. -/
def dmNIR (e q4 : Bool) (P : LFWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  lnFrontIR P
    -- v2: [d, lo, s, kf, v, …]
    (.let_ "v2" (.mul64 (v# 4) (v# 4))
    -- h: [v2, d, lo, s, kf, v, …]
    (.note (.rem "h + l0 ~ s + lo + (v + d)/ln b; add v^2 times a polynomial in v") <|
     .let_ "h" (.add64 (v# 3) (if e then v# 5 else .mul64 (v# 5) (.f64 P.c0h)))
    -- l0: [h, v2, d, lo, s, kf, v, …]
    (.let_ "l0" (.add64 (v# 3) (if e then v# 2 else .mul64 (v# 2) (.f64 P.c0h)))
    -- [l0, h, v2, d, lo, s, kf, v, …]
    (.add64 (v# 1) (.add64 (.mul64 (v# 2)
      (.add64 (.mul64 (v# 2)
        (if q4 then .add64 (.mul64 (v# 2) (.f64 P.p4)) (.add64 (.mul64 (v# 7) (.f64 P.p3)) (.f64 P.p2)) else
          .add64 (.mul64 (v# 7) (.f64 P.p3)) (.f64 P.p2)))
        (.add64 (.mul64 (v# 7) (.f64 P.p1)) (.f64 P.p0)))) (v# 0))))))

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def dnMidFn (e q4 : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, lpShellIR true lo (dmNIR e q4 P) (lpRestPIR e .sum P (g.cold cold (v# 0)))⟩

theorem dmNIR_eval (e q4 : Bool) (P : LFWords) {Γ : List Ty} (pool : Nat → Binary32)
    (X T : Binary64) (ρ : Env Γ) :
    (dmNIR e q4 P).evalP pool (.cons X (.cons T ρ)) = dmMainN e q4 P X T := by
  unfold dmNIR
  rw [lnFrontIR_eval]
  cases e <;> cases q4 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get] <;> rfl

theorem dnMidFn_run (e q4 : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String)
    (x : Binary64) : (dnMidFn e q4 P lo g cold name).run x =
      if lpDom lo x then dmMainN e q4 P (lpOnePlusQ x).1 (lpOnePlusQ x).2 else
        lpRestP e .sum P x (g.run x) := by
  unfold dnMidFn
  rw [fn1d_run, lpShellIR_eval, lpOnePlusB_true]
  refine if_congr Iff.rfl ?_ ?_
  · rw [dmNIR_eval]
  · rw [lpRestPIR_eval, Fn1D.cold_eval]; simp only [Exp.evalP, Env.get]

/-! ## The error -/

/-- **The polynomial** within `4·2^-53`. -/
theorem dmQN_spec {q4 : Bool} {P : LFWords} {G : ℝ → ℝ} {φ p0 p1 p2 p3 p4 : ℚ}
    (hP : DMPoly q4 P G φ p0 p1 p2 p3 p4) {v v2 : Binary64} (fv : Fin64 v)
    (hv : |val v| ≤ 23 / 4000) (fv2 : Fin64 v2) (rv2 : Rnd (val v2) (val v * val v)) :
    Fin64 (dmQN q4 P v v2) ∧
      |val (dmQN q4 P v v2) - quintR p0 p1 p2 p3 p4 0 (val v)| ≤ 4 / 2 ^ 53 ∧
      |val (dmQN q4 P v v2)| ≤ 78 / 100 := by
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
  obtain ⟨dv2, uv2⟩ := rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)
  -- `RN(RN(a·b) + c)` against `A·B + C`
  have step : ∀ {a b c : Binary64} {A B C : ℝ}, Fin64 a → Fin64 b → Fin64 c → |val a| ≤ 58 / 10000 →
      |val a - A| ≤ 101 / 100 / 2 ^ 67 → |A| ≤ 58 / 10000 → |val b| ≤ 77 / 100 →
      |val b - B| ≤ 2 / 2 ^ 53 → |val c| ≤ 77 / 100 → |val c - C| ≤ 11 / 10 / 2 ^ 53 →
      Fin64 (a * b + c) ∧ |val (a * b + c) - (A * B + C)| ≤ 2 / 2 ^ 53 ∧
        |val (a * b + c)| ≤ |val c| + 5 / 1000 := by
    intro a b c A B C fa fb fc ha hA hA' hb hB hc hC
    have hab : |val a * val b| ≤ 45 / 10000 := by
      rw [abs_mul]; have := mul_le_mul ha hb (abs_nonneg _) (by norm_num); linarith only [this]
    obtain ⟨g1, r1⟩ := lf_mul fa fb (by linarith only [hab])
    obtain ⟨e1, u1⟩ := r1.abs_le hab
    have t1 := abs_add_le (val (a * b)) (val c)
    obtain ⟨g2, r2⟩ := lf_add g1 fc (by linarith only [t1, u1, hc])
    obtain ⟨e2, u2⟩ := r2.abs_le (X := 78 / 100) (by linarith only [t1, u1, hc])
    have u3 := (r2.abs_le (t1.trans (add_le_add_left u1 _))).2
    refine ⟨g2, ?_, by linarith only [u3, hc]⟩
    have e : val (a * b + c) - (A * B + C) = (val (a * b + c) - (val (a * b) + val c)) +
        (val (a * b) - val a * val b) + ((val a - A) * val b + A * (val b - B)) + (val c - C) := by ring
    rw [e]
    have a1 := abs_add_le ((val (a * b + c) - (val (a * b) + val c)) +
        (val (a * b) - val a * val b) + ((val a - A) * val b + A * (val b - B))) (val c - C)
    have a2 := abs_add_le ((val (a * b + c) - (val (a * b) + val c)) +
        (val (a * b) - val a * val b)) ((val a - A) * val b + A * (val b - B))
    have a3 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
    have a4 := abs_add_le ((val a - A) * val b) (A * (val b - B))
    rw [abs_mul, abs_mul] at a4
    have m1 := mul_le_mul hA hb (abs_nonneg _) (by norm_num)
    have m2 := mul_le_mul hA' hB (abs_nonneg _) (by norm_num)
    linarith only [a1, a2, a3, a4, m1, m2, e1, e2, hC]
  -- a linear part
  have lin : ∀ {a b : Binary64} {A B : ℚ}, Fin64 a → Fin64 b → val a = A → val b = B →
      |(A : ℝ)| ≤ 3 / 4 → |(B : ℝ)| ≤ 3 / 4 → Fin64 (v * a + b) ∧
        |val (v * a + b) - (val v * A + B)| ≤ 1 / 2 ^ 53 ∧ |val (v * a + b)| ≤ 756 / 1000 := by
    intro a b A B fa fb ha hb hA hB
    have hab : |val v * val a| ≤ 44 / 10000 := by
      rw [abs_mul, ha]; have := mul_le_mul hv hA (abs_nonneg _) (by norm_num); linarith only [this]
    obtain ⟨g1, r1⟩ := lf_mul fv fa (by linarith only [hab])
    obtain ⟨e1, u1⟩ := r1.abs_le hab
    have t1 := abs_add_le (val (v * a)) (val b)
    rw [hb] at t1
    obtain ⟨g2, r2⟩ := lf_add g1 fb (by rw [hb]; linarith only [t1, u1, hB])
    rw [hb] at r2
    obtain ⟨e2, u2⟩ := r2.abs_le (X := 755 / 1000) (by linarith only [t1, u1, hB])
    refine ⟨g2, ?_, by linarith only [u2]⟩
    rw [ha] at e1
    have a1 := abs_add_le (val (v * a + b) - (val (v * a) + B)) (val (v * a) - val v * A)
    rw [show val (v * a + b) - (val (v * a) + B) + (val (v * a) - val v * A) =
      val (v * a + b) - (val v * A + B) by ring] at a1
    linarith only [a1, e1, e2]
  obtain ⟨g1, r1, s1⟩ := lin f1 f0 w1 w0 b1 b0
  obtain ⟨g2, r2, s2⟩ := lin f3 f2 w3 w2 b3 b2
  unfold dmQN
  dsimp only
  have hA' : |val v * val v| ≤ 58 / 10000 := by rw [abs_of_nonneg hW0]; linarith only [hW1]
  have ha : |val v2| ≤ 58 / 10000 := by linarith only [uv2]
  have hA : |val v2 - val v * val v| ≤ 101 / 100 / 2 ^ 67 := by linarith only [dv2]
  cases q4
  · have h4 := hP.cub rfl
    subst h4
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨g, k1, k2⟩ := step fv2 g2 g1 ha hA hA' (by linarith only [s2])
      (r2.trans (by norm_num)) (by linarith only [s1]) (r1.trans (by norm_num))
    refine ⟨g, ?_, by linarith only [k2, s1]⟩
    refine le_trans (le_of_eq ?_) (k1.trans (by norm_num))
    congr 1; unfold quintR; push_cast; ring
  · simp only [↓reduceIte]
    obtain ⟨g3, j1, j2⟩ := step (B := p4) fv2 f4 g2 ha hA hA' (by rw [w4]; linarith only [b4])
      (by rw [w4, sub_self, abs_zero]; positivity) (by linarith only [s2]) (r2.trans (by norm_num))
    obtain ⟨g, k1, k2⟩ := step fv2 g3 g1 ha hA hA' (by linarith only [j2, s2]) j1
      (by linarith only [s1]) (r1.trans (by norm_num))
    refine ⟨g, ?_, by linarith only [k2, s1]⟩
    refine le_trans (le_of_eq ?_) (k1.trans (by norm_num))
    congr 1; unfold quintR; push_cast; ring

/-- `a + b·c`, or `a + b` for `c = 1`, with one rounding more in the first. -/
private theorem prod_add {e : Bool} {a b w : Binary64} {c0 c A B : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fw : Fin64 w) (hw : val w = c0) (hc : c = if e then 1 else c0) (hA : |val a| ≤ A)
    (hB : |val b * c| ≤ B) (hA1 : A ≤ 2000) (hB1 : B ≤ 8) :
    Fin64 (a + (if e then b else b * w)) ∧ |val (a + (if e then b else b * w)) - (val a + val b * c)| ≤
      |val a + val b * c| / 2 ^ 53 + (if e then 0 else 1001 / 1000 * |val b * c|) / 2 ^ 53 + 1 / 2 ^ 198 := by
  have t := abs_add_le (val a) (val b * c)
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    subst hc
    obtain ⟨f1, r1⟩ := lf_mul fb fw (by rw [hw]; linarith only [hB, hB1])
    rw [hw] at r1
    obtain ⟨e1, u1⟩ := r1.abs_le le_rfl
    have t2 := abs_add_le (val a) (val (b * w))
    obtain ⟨f2, r2⟩ := lf_add fa f1 (by linarith only [t2, u1, hA, hB, hA1, hB1])
    refine ⟨f2, ?_⟩
    rw [Rnd] at r2
    have t3 := abs_add_le (val (a + b * w) - (val a + val (b * w))) (val (b * w) - val b * c)
    rw [show val (a + b * w) - (val a + val (b * w)) + (val (b * w) - val b * c) =
      val (a + b * w) - (val a + val b * c) by ring] at t3
    have t4 := abs_add_le (val a + val b * c) (val (b * w) - val b * c)
    rw [show val a + val b * c + (val (b * w) - val b * c) = val a + val (b * w) by ring] at t4
    linarith only [t3, t4, r2, e1, abs_nonneg (val b * c)]
  · simp only [↓reduceIte] at hc ⊢
    subst hc
    rw [mul_one] at hB t ⊢
    obtain ⟨f, r⟩ := lf_add fa fb (by linarith only [t, hA, hB, hA1, hB1])
    refine ⟨f, ?_⟩
    rw [Rnd] at r
    linarith only [r]

/-- **A middle tier on `x`** in its domain, without FMA: within `2^N` ulp. -/
theorem dmMainN_spec {e q4 : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} {N : ℕ}
    (hI : DmInst e q4 P L lo (if e then 1 else 4) N) {x : Binary64} (hd : lpDom lo x) :
    Fin64 (dmMainN e q4 P (lpOnePlusQ x).1 (lpOnePlusQ x).2) ∧
      |val (dmMainN e q4 P (lpOnePlusQ x).1 (lpOnePlusQ x).2) - Real.log (1 + val x) / L| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / L) := by
  obtain ⟨hb, hl, hl2, Llo, Lhi, ch, cl, c0h, c0l, φ, p0, p1, p2, p3, p4, Φ, hT, hQ, hcl, hΦ, hN⟩ := hI
  obtain ⟨fX, fT, k1, k2, k3, h27, hT'⟩ := lpArgQ hl hl2 hd
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, -, hc0, hc1⟩ := lfBase_spec hT.base hT.hL
  obtain ⟨k, r, h⟩ := lpnRed_spec hT fX k1
  generalize Real.log (1 + val x) = ℓ' at *
  generalize (lpOnePlusQ x).1 = X at *
  generalize (lpOnePlusQ x).2 = T at *
  obtain ⟨fd, bd, -⟩ := lfD_spec h (by norm_num) k1 (.inl k2) fT k3
  have hv := h.hv
  have fv := h.fv
  have hW0 : 0 ≤ val (lpnV P X) * val (lpnV P X) := mul_self_nonneg _
  have hvv : val (lpnV P X) * val (lpnV P X) ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lf_mul fv fv (by rw [abs_of_nonneg hW0]; linarith only [hvv])
  have hv2 : |val (lpnV P X * lpnV P X)| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hvv)).2
    linarith only [this]
  obtain ⟨fq, hqQ, hq⟩ := dmQN_spec hQ fv hv fv2 rv2
  have hdec := hT.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fc, vc⟩ := of_decodes hdec.1.2
  have hlo1 : |val (lpnLo P X)| ≤ 1 := by
    rcases h.hs with ⟨-, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0]; norm_num
    · linarith only [l1, h.hsb]
  obtain ⟨hcL, hc0', hc1'⟩ := dm_const hb hL1 hc hcl hc0 hc1
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = if e then 1 else (c0h : ℝ) := ⟨_, rfl⟩
  rw [← hcd] at hcL hc0' hc1'
  obtain ⟨-, -, -, hvM, -⟩ := dm_size h hL1 hL2 hcL hc0'
  have hvc : |val (lpnV P X) * c| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hc0']
    have := mul_le_mul hv hc1' hc0' (by norm_num); linarith only [this]
  -- `d` is of order `2^-53`
  obtain ⟨-, -, hδ, rd, -⟩ := lfD_spec h (by norm_num) k1 (.inl k2) fT k3
  have bd2 : |val (lfD P X T)| ≤ 21 / 10 / 2 ^ 53 := by
    have b : |val T / val X * (1 + val (lpnV P X))| ≤ 205 / 100 / 2 ^ 53 := by
      rw [abs_mul]
      have h1 : |1 + val (lpnV P X)| ≤ 1006 / 1000 := by
        obtain ⟨i1, i2⟩ := abs_le.1 hv
        rw [abs_le]; constructor <;> linarith only [i1, i2]
      have := mul_le_mul hδ h1 (abs_nonneg _) (by norm_num); linarith only [this]
    have := (rd.abs_le b).2; linarith only [this]
  have hdc : |val (lfD P X T) * c| ≤ 318 / 100 / 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg hc0']
    have := mul_le_mul bd2 hc1' hc0' (by norm_num); linarith only [this]
  -- the head and the small terms
  obtain ⟨fh, rh⟩ : Fin64 (dmHN e P X) ∧ |val (dmHN e P X) - _| ≤ _ :=
    prod_add (e := e) h.fs fv fc vc hcd h.hsb hvc (by norm_num) (by norm_num)
  obtain ⟨fl0, rl0⟩ : Fin64 (dmL0N e P X T) ∧ |val (dmL0N e P X T) - _| ≤ _ :=
    prod_add (e := e) h.flo fd fc vc hcd hlo1 hdc (by norm_num) (by norm_num)
  have ite0 : ∀ {y b : ℝ}, 0 ≤ y → y ≤ b → (if e then 0 else 1001 / 1000 * y) ≤ 1001 / 1000 * b := by
    intro y b h0 h1; split_ifs <;> linarith only [h0, h1]
  have rh' : |val (dmHN e P X) - (val (lpnS P X) + val (lpnV P X) * c)| ≤
      (if e then 1 else 4) / 2 ^ 53 * |val (lpnS P X) + val (lpnV P X) * c| + 1 / 2 ^ 198 := by
    refine rh.trans ?_
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [hvM, abs_nonneg (val (lpnS P X) + val (lpnV P X) * c)]
    · simp only [↓reduceIte]; linarith only
  have r0' : |val (dmL0N e P X T) - (val (lpnLo P X) + val (lfD P X T) * c)| ≤
      |val (lpnLo P X) + val (lfD P X T) * c| / 2 ^ 53 + 4 / 2 ^ 106 :=
    by
    have := ite0 (abs_nonneg _) hdc
    linarith only [this, rl0]
  have hl0b : |val (dmL0N e P X T)| ≤ 3 := by
    have b := abs_add_le (val (lpnLo P X)) (val (lfD P X T) * c)
    have b2 := abs_sub_abs_le_abs_sub (val (dmL0N e P X T)) (val (lpnLo P X) + val (lfD P X T) * c)
    linarith only [b, b2, r0', hlo1, hdc]
  have hhb : |val (dmHN e P X)| ≤ 1102 := by
    have b := abs_add_le (val (lpnS P X)) (val (lpnV P X) * c)
    have b2 := abs_sub_abs_le_abs_sub (val (dmHN e P X)) (val (lpnS P X) + val (lpnV P X) * c)
    have b3 := ite0 (abs_nonneg _) hvc
    linarith only [b, b2, b3, rh, h.hsb, hvc]
  -- the tail
  have bq : |val (lpnV P X * lpnV P X) * val (dmQN q4 P (lpnV P X) (lpnV P X * lpnV P X))| ≤ 78 / 100 := by
    rw [abs_mul]; have := mul_le_mul hv2 hq (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fp, rp⟩ := lf_mul fv2 fq (by linarith only [bq])
  obtain ⟨ep, up⟩ := rp.abs_le le_rfl
  have b5 := abs_add_le (val (lpnV P X * lpnV P X * dmQN q4 P (lpnV P X) (lpnV P X * lpnV P X)))
    (val (dmL0N e P X T))
  obtain ⟨fl, rl⟩ := lf_add fp fl0 (by linarith only [b5, up, bq, hl0b])
  have hlb := (rl.abs_le (X := 4) (by linarith only [b5, up, bq, hl0b])).2
  refine dm_core h hL1 hL2 hcL hc0' hc1' hQ hΦ hN (by split_ifs <;> norm_num) k1 k2 fT k3 hT' h27
    rv2 hq hqQ fh fl rh' r0' ?_ ((abs_add_le _ _).trans (by linarith only [hlb, hhb]))
  set p := val (lpnV P X * lpnV P X) * val (dmQN q4 P (lpnV P X) (lpnV P X * lpnV P X))
  set y := val (lpnV P X * lpnV P X * dmQN q4 P (lpnV P X) (lpnV P X * lpnV P X))
  set l := val (lpnV P X * lpnV P X * dmQN q4 P (lpnV P X) (lpnV P X * lpnV P X) + dmL0N e P X T)
  rw [Rnd] at rl
  have a1 := abs_add_le (l - (y + val (dmL0N e P X T))) (y - p)
  rw [show l - (y + val (dmL0N e P X T)) + (y - p) = l - (p + val (dmL0N e P X T)) by ring] at a1
  have a2 := abs_add_le (p + val (dmL0N e P X T)) (y - p)
  rw [show p + val (dmL0N e P X T) + (y - p) = y + val (dmL0N e P X T) by ring] at a2
  linarith only [a1, a2, rl, ep, abs_nonneg p, abs_nonneg (p + val (dmL0N e P X T))]

end Mathri.Log1p
