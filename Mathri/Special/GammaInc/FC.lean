/-
The series and the fraction, `a ≥ 1`: what the kernel checks of a certificate of the program's polynomial (`FCert`), what follows for its
pair (`FCert.near`), and from there to `P` or `Q` and the complement (`fcPQ_near`).
-/
module

public import Mathri.Special.GammaInc.KernT
public import Mathri.Special.GammaInc.TemKer
public import Mathri.Special.GammaInc.Tem
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Cheb

set_option exponentiation.threshold 2000

/-- `avS` with a last place. -/
def avSg : SL.AV := ⟨2 ^ 256 + 1, 0, 10 * 2 ^ 203, 0, 200⟩

/-- `avS` within `e/8·2^-53`, with a last place. -/
def avE (e : ℕ) : SL.AV := ⟨2 ^ 256 + 1, 0, e * 2 ^ 200, 0, 200⟩

/-- `FCertW` with `s` within `g/8·2^-53`, and a low word up to `κ/4·2^-49` of the value. -/
structure FCertE (g κ w : ℕ) (q : Poly) (os : List SL.Stp) (co : List ℕ) (i j : ℕ) (B : Sb) (Y f h l u : ℕ) : Prop where
  c : ∃ m k m' e E : ℕ, rndTOK ⟨2 ^ 256, 0⟩ os [avE g, avY Y f] co i j m k m' e = true ∧ polyTOK os [syS, syY] co i j B 150 (pmap (rsc rt2pi) q) E = true ∧
    4 * m' * 2 ^ 49 * 10000 ≤ κ * w * 2 ^ 256 ∧ (e + E * 2 ^ 166 + 2 ^ 194) * 10000 ≤ h * 2 ^ 203 ∧ (l + 1) * 2 ^ 256 ≤ k * 10000 ∧ (m + m') * 10000 ≤ (u - 1) * 2 ^ 256
  u1 : 1 ≤ u ∧ u ≤ 10000 ∧ h ≤ 100000 ∧ κ ≤ 5

/-- A certificate for `q/√(2π)`: rounding errors for `|y| ≤ Y·2^-256` within `f/8·2^-53`, the polynomial, the bounds `[l, u]/10^4` of the value and
the sum of the errors, `h/10^4·2^-53`; the low word is at most `2^-49` of the value where that is at least `w/10^4`. -/
structure FCertW (w : ℕ) (q : Poly) (os : List SL.Stp) (co : List ℕ) (i j : ℕ) (B : Sb) (Y f h l u : ℕ) : Prop where
  c : ∃ m k m' e E : ℕ, rndTOK ⟨2 ^ 256, 0⟩ os [avSg, avY Y f] co i j m k m' e = true ∧ polyTOK os [syS, syY] co i j B 150 (pmap (rsc rt2pi) q) E = true ∧
    m' * 2 ^ 49 * 10000 ≤ w * 2 ^ 256 ∧ (e + E * 2 ^ 166 + 2 ^ 194) * 10000 ≤ h * 2 ^ 203 ∧ (l + 1) * 2 ^ 256 ≤ k * 10000 ∧ (m + m') * 10000 ≤ (u - 1) * 2 ^ 256
  u1 : 1 ≤ u ∧ u ≤ 10000 ∧ h ≤ 100000

@[inherit_doc FCertW]
abbrev FCert (q : Poly) (os : List SL.Stp) (co : List ℕ) (i j : ℕ) (B : Sb) (Y f h l u : ℕ) : Prop := FCertW l q os co i j B Y f h l u

theorem FCertE.near {g κ w : ℕ} {q : Poly} {os : List SL.Stp} {co : List ℕ} {i j : ℕ} {B : Sb} {Y f h l u : ℕ} (H : FCertE g κ w q os co i j B Y f h l u) (w1 : w ≤ 10000 ∨ w = l) {s y : Binary64} {t z : ℝ}
    (ht : |t| ≤ 2) (hz : |z| ≤ 2) (fs : Fin64 s) (fy : Fin64 y) (s1 : |(B.A + B.B * t) / B.E| ≤ 1)
    (es : |val s - (B.A + B.B * t) / B.E| ≤ (g : ℝ) / 8 / 2 ^ 53) (y1 : |(B.a + B.b * z) / B.D| * 2 ^ 256 ≤ Y)
    (ey : |val y - (B.a + B.b * z) / B.D| ≤ (f : ℝ) / 8 / 2 ^ 53) (gs : ∃ k : ℤ, val s * 2 ^ 200 = k) (gy : ∃ k : ℤ, val y * 2 ^ 200 = k) (sgn : 0 < ev q t z)
    (hw : ∀ X : ℝ, X = ev q t z / 2 ^ 86 / √(2 * Real.pi) → (l : ℝ) / 10000 ≤ X → (w : ℝ) / 10000 ≤ X) :
    let r := SL.run (SL.flat os) ([s, y] ++ co.map SL.word)
    ∃ X : ℝ, X = ev q t z / 2 ^ 86 / √(2 * Real.pi) ∧ (l : ℝ) / 10000 ≤ X ∧ X ≤ u / 10000 ∧ Fin64 (r.getD i (SL.word 0)) ∧ Fin64 (r.getD j (SL.word 0)) ∧ |val (r.getD j (SL.word 0))| ≤ (κ : ℝ) / 4 / 2 ^ 49 * |X| ∧
      |val (r.getD i (SL.word 0)) + val (r.getD j (SL.word 0)) - X| ≤ (h : ℝ) / 10000 / 2 ^ 53 := by
  intro r
  obtain ⟨⟨m, k, m', e, E, h1, h2, h3, h4, h5, h6⟩, u1, u2, hh, κ5⟩ := H
  have g : SL.Goods 0 [avE g, avY Y f] [s, y] [(B.A + B.B * t) / B.E, (B.a + B.b * z) / B.D] := by
    refine ⟨⟨fs, ⟨?_, ?_, ?_, fun _ => gs⟩⟩, ⟨fy, ⟨?_, ?_, ?_, fun _ => gy⟩⟩, trivial⟩
    · refine (mul_le_mul_of_nonneg_right s1 (by norm_num [SL.S])).trans ?_; norm_num [avE, SL.S]
    · simp only [avE]; have := mul_nonneg (abs_nonneg ((B.A + B.B * t) / B.E : ℝ)) (by norm_num [SL.S] : (0 : ℝ) ≤ SL.S); simpa using this
    · refine (mul_le_mul_of_nonneg_right es (by norm_num [SL.S])).trans (le_of_eq ?_)
      simp only [avE, SL.S, pow_zero, mul_one]; push_cast; ring
    · simp only [avY, pow_zero, mul_one]; refine le_trans (le_of_eq ?_) y1; norm_num [SL.S]
    · simp only [avY]; have := mul_nonneg (abs_nonneg ((B.a + B.b * z) / B.D : ℝ)) (by norm_num [SL.S] : (0 : ℝ) ≤ SL.S); simpa using this
    · refine (mul_le_mul_of_nonneg_right ey (by norm_num [SL.S])).trans (le_of_eq ?_)
      simp only [avY, SL.S, pow_zero, mul_one]; push_cast; ring
  have ok : SL.Cfg.Ok ⟨2 ^ 256, 0⟩ 0 := ⟨le_refl _, zero_le_one, by rw [zero_mul]; exact Nat.cast_nonneg _, Or.inl rfl⟩
  obtain ⟨f1, f2, b1, b2, b3, b4⟩ := kernT_near ok h1 h2 ht hz g (fun π => sys_sy π)
  change Fin64 (r.getD i (SL.word 0)) at f1
  change Fin64 (r.getD j (SL.word 0)) at f2
  change |val (r.getD i (SL.word 0))| ≤ _ at b1
  change _ ≤ |val (r.getD i (SL.word 0))| at b2
  change |val (r.getD j (SL.word 0))| ≤ _ at b3
  change |val (r.getD i (SL.word 0)) + val (r.getD j (SL.word 0)) - _| ≤ _ at b4
  generalize r.getD i (SL.word 0) = p1 at *
  generalize r.getD j (SL.word 0) = p2 at *
  rw [ev_sc] at b4
  generalize ev q t z = T at *
  have RT := rt2pi_near
  have r3 : (rt2pi : ℝ) = 7359186146747302452 := by norm_num [rt2pi]
  have e2 : (rt2pi : ℝ) * T / 2 ^ 150 = rt2pi / 2 ^ 64 * (T / 2 ^ 86) := by ring
  rw [e2] at b4
  have pi0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have T0 : 0 < T / 2 ^ 86 := by positivity
  generalize T / 2 ^ 86 = V at *
  have h3' : 4 * (m' : ℝ) * 2 ^ 49 * 10000 ≤ κ * w * 2 ^ 256 := by exact_mod_cast h3
  have h4' : ((e : ℝ) + E * 2 ^ 166 + 2 ^ 194) * 10000 ≤ h * 2 ^ 203 := by exact_mod_cast h4
  have h5' : ((l : ℝ) + 1) * 2 ^ 256 ≤ k * 10000 := by exact_mod_cast h5
  have h6' : ((m : ℝ) + m') * 10000 ≤ (u - 1) * 2 ^ 256 := by
    have : ((u - 1 : ℕ) : ℝ) = u - 1 := by push_cast [Nat.cast_sub u1]; ring
    rw [← this]; exact_mod_cast h6
  have u2' : (u : ℝ) ≤ 10000 := by exact_mod_cast u2
  have hh' : (h : ℝ) ≤ 100000 := by exact_mod_cast hh
  have H1 : (e : ℝ) / 2 ^ 256 + E / 2 ^ 90 + 1 / 2 ^ 62 ≤ h / 10000 / 2 ^ 53 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h4' (by positivity : (0 : ℝ) ≤ 2 ^ 207)
    linarith only [this]
  have H0 : (h : ℝ) / 10000 / 2 ^ 53 ≤ 1 / 2 ^ 49 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [hh']
  have B1 : |val p1| ≤ ((u : ℝ) - 1) / 10000 - m' / 2 ^ 256 := by
    refine b1.trans ?_
    rw [le_sub_iff_add_le, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]; exact h6'
  have m0 : (0 : ℝ) ≤ m' / 2 ^ 256 := by positivity
  have lo : ((l : ℝ) + 1) / 10000 ≤ |val p1| := le_trans ((div_le_div_iff₀ (by positivity) (by positivity)).2 h5') b2
  have M1 : (m' : ℝ) / 2 ^ 256 ≤ (κ : ℝ) / 4 / 2 ^ 49 * (w / 10000) := by
    rw [div_le_iff₀ (by positivity)]; linarith only [h3']
  have l1 : (l : ℝ) ≤ 10000 := by
    have : ((l : ℝ) + 1) / 10000 ≤ (u - 1) / 10000 := by linarith only [lo, B1, m0]
    rw [div_le_div_iff_of_pos_right (by norm_num)] at this; linarith only [this, u2']
  have wr : (w : ℝ) ≤ 10000 := w1.elim (fun h => by exact_mod_cast h) (fun h => by rw [h]; exact l1)
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have M2 : (m' : ℝ) / 2 ^ 256 ≤ 1 / 100000 := by
    have κ5' : (κ : ℝ) ≤ 5 := by exact_mod_cast κ5
    have n : (κ : ℝ) / 4 / 2 ^ 49 ≤ 1 / 100000 := by rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num; linarith only [κ5']
    have := mul_le_mul n (show (w : ℝ) / 10000 ≤ 1 by rw [div_le_one (by norm_num)]; exact wr) (by positivity) (by norm_num)
    linarith only [M1, this]
  have n49 : (1 : ℝ) / 2 ^ 49 ≤ 1 / 100000 := by norm_num
  have n64 : (1 : ℝ) / 2 ^ 64 ≤ 1 / 100000 := by norm_num
  have n62 : (0 : ℝ) < 1 / 2 ^ 62 := by positivity
  have b5 : |val p1 + val p2 - rt2pi / 2 ^ 64 * V| ≤ 1 / 2 ^ 49 := b4.trans (by linarith only [H1, H0, n62])
  have b6 := abs_le.1 b5
  have p2' := abs_le.1 b3
  have c1 : (39 : ℝ) / 100 ≤ rt2pi / 2 ^ 64 := by rw [r3, le_div_iff₀ (by positivity)]; norm_num
  have V3 : V ≤ 3 := by
    have a := mul_le_mul_of_nonneg_right c1 T0.le
    have := le_abs_self (val p1)
    have : (u : ℝ) / 10000 ≤ 1 := by rw [div_le_one (by norm_num)]; exact u2'
    linarith only [a, b6.1, p2'.2, M2, B1, le_abs_self (val p1), this, m0, n49]
  have d : |rt2pi / 2 ^ 64 * V - V / √(2 * Real.pi)| ≤ 3 / 2 ^ 64 := by
    rw [show (rt2pi : ℝ) / 2 ^ 64 * V - V / √(2 * Real.pi) = (rt2pi / 2 ^ 64 - 1 / √(2 * Real.pi)) * V by ring, abs_mul, abs_of_pos T0]
    exact (mul_le_mul RT V3 T0.le (by positivity)).trans (le_of_eq (by ring))
  have b7 : |val p1 + val p2 - V / √(2 * Real.pi)| ≤ h / 10000 / 2 ^ 53 := by
    refine (abs_sub_le _ _ _).trans ((add_le_add b4 d).trans ?_)
    have : (3 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 62 := by norm_num
    linarith only [this, H1]
  have X0 : 0 < V / √(2 * Real.pi) := by positivity
  have hw := hw _ rfl
  generalize V / √(2 * Real.pi) = X at *
  have b8 := abs_le.1 (b7.trans H0)
  have p1p : 0 ≤ val p1 := by
    by_contra h
    rw [abs_of_neg (not_le.1 h)] at lo
    linarith only [lo, l0, b8.1, p2'.2, M2, n49, X0]
  rw [abs_of_nonneg p1p] at lo B1
  have L : (l : ℝ) / 10000 ≤ X := by linarith only [lo, b8.2, p2'.1, M2, n49]
  refine ⟨X, rfl, L, by linarith only [B1, b8.1, p2'.2, n49], f1, f2, ?_, b7⟩
  rw [abs_of_pos X0]
  exact b3.trans (M1.trans (mul_le_mul_of_nonneg_left (hw L) (by positivity)))

@[inherit_doc FCertE.near]
theorem FCertW.near {w : ℕ} {q : Poly} {os : List SL.Stp} {co : List ℕ} {i j : ℕ} {B : Sb} {Y f h l u : ℕ} (H : FCertW w q os co i j B Y f h l u) (w1 : w ≤ 10000 ∨ w = l) {s y : Binary64} {t z : ℝ}
    (ht : |t| ≤ 2) (hz : |z| ≤ 2) (fs : Fin64 s) (fy : Fin64 y) (s1 : |(B.A + B.B * t) / B.E| ≤ 1)
    (es : |val s - (B.A + B.B * t) / B.E| ≤ 10 / 2 ^ 53) (y1 : |(B.a + B.b * z) / B.D| * 2 ^ 256 ≤ Y)
    (ey : |val y - (B.a + B.b * z) / B.D| ≤ (f : ℝ) / 8 / 2 ^ 53) (gs : ∃ k : ℤ, val s * 2 ^ 200 = k) (gy : ∃ k : ℤ, val y * 2 ^ 200 = k) (sgn : 0 < ev q t z)
    (hw : ∀ X : ℝ, X = ev q t z / 2 ^ 86 / √(2 * Real.pi) → (l : ℝ) / 10000 ≤ X → (w : ℝ) / 10000 ≤ X) :
    let r := SL.run (SL.flat os) ([s, y] ++ co.map SL.word)
    ∃ X : ℝ, X = ev q t z / 2 ^ 86 / √(2 * Real.pi) ∧ (l : ℝ) / 10000 ≤ X ∧ X ≤ u / 10000 ∧ PNear (r.getD i (SL.word 0)) (r.getD j (SL.word 0)) X ((h : ℝ) / 10000 / 2 ^ 53) := by
  intro r
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7⟩ := FCertE.near (g := 80) (κ := 4) ⟨by
      obtain ⟨m, k, m', e, E, c1, c2, c3, c⟩ := H.c
      exact ⟨m, k, m', e, E, c1, c2, by linarith only [c3], c⟩, H.u1.1, H.u1.2.1, H.u1.2.2, by norm_num⟩ w1 ht hz fs fy s1 (es.trans (by norm_num)) y1 ey gs gy sgn hw
  exact ⟨X, h1, h2, h3, h4, h5, h6.trans (le_of_eq (by norm_num)), h7⟩

/-- The last step. -/
def fcPQ (b : Bool) (K : Ker64) (E El Sh Sl gh gl : Binary64) : Binary64 :=
  let m := pMul b Sh Sl gh gl
  tailE b K E El m.1 m.2

theorem fcPQ_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {E El Sh Sl gh gl : Binary64} {W X g Y η ρ : ℝ} (H : ENear E El W) (W0 : 0 ≤ W) (hE : val E ≤ 745)
    (hS : PNear Sh Sl X (η / 2 ^ 53)) (hg : PNear gh gl g (1 / 2 ^ 100 * g)) (X0 : 1 / 4 ≤ X) (X1 : X ≤ 1) (g0 : 1 / 2 ^ 16 ≤ g) (g1 : g ≤ 1)
    (hρ : η ≤ ρ * X) (ρ7 : ρ + W * (33 / 16384) + 53 / 100 ≤ 6999 / 1000) (Y0 : 0 < Y) (Y1 : Y ≤ 1 / 2) (hY : |X * g * Real.exp (-W) - Y| ≤ 1 / 2 ^ 60 * Y) :
    Close64 (fcPQ b K E El Sh Sl gh gl) Y 3 ∧ Close64 (comp (fcPQ b K E El Sh Sl gh gl)) (1 - Y) 3 := by
  have Xp : 0 < X := by linarith only [X0]
  have gp : 0 < g := lt_of_lt_of_le (by positivity) g0
  have ρ0 : ρ ≤ 7 := by have := mul_nonneg W0 (by norm_num : (0 : ℝ) ≤ 33 / 16384); linarith only [this, ρ7]
  have hη : η / 2 ^ 53 ≤ ρ / 2 ^ 53 * X := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hρ (by positivity)
  have k7 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ρ0 (by positivity : (0 : ℝ) ≤ 2 ^ 53)) Xp.le
  have n7 := mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 50) Xp.le
  obtain ⟨f1, f2, -, h2, h3⟩ := pMul_near b hS hg ⟨by rw [abs_of_pos Xp]; exact le_trans (by norm_num) X0, by rw [abs_of_pos Xp]; exact X1.trans (by norm_num)⟩
    ⟨by rw [abs_of_pos gp]; exact le_trans (by norm_num) g0, by rw [abs_of_pos gp]; exact g1.trans (by norm_num)⟩ (by rw [abs_of_pos Xp]; linarith only [hη, k7, n7])
    (by rw [abs_of_pos gp]; exact mul_le_mul_of_nonneg_right (by norm_num) gp.le)
  have G0 : 0 < X * g := mul_pos Xp gp
  rw [abs_of_pos G0] at h2 h3
  rw [abs_of_pos gp, abs_of_pos Xp] at h3
  obtain ⟨r1, r2⟩ := finish b hK (C := ρ + 1 / 100) H W0 hE (le_trans (by norm_num) (mul_le_mul X0 g0 (by positivity) Xp.le)) ((mul_le_mul X1 g1 gp.le zero_le_one).trans (le_of_eq (one_mul 1))) f1 f2
    (h2.trans (mul_le_mul_of_nonneg_right (by norm_num) G0.le)) (by
      have a := mul_le_mul_of_nonneg_right hη gp.le
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 94 ≤ 1 / 100 / 2 ^ 53) G0.le
      have e : (ρ + 1 / 100) / 2 ^ 53 * (X * g) = ρ / 2 ^ 53 * X * g + 1 / 100 / 2 ^ 53 * (X * g) := by ring
      rw [e]; linarith only [h3, a, n]) hY (by linarith only [ρ7])
  refine ⟨r1, ?_⟩
  obtain ⟨f, k⟩ := abs_close (e := 4) Y0 (Y1.trans (by norm_num)) r1 r2 (by
    have := mul_le_mul (show ρ + 1 / 100 + W * (33 / 16384) + 152 / 100 ≤ 8 by linarith only [ρ7]) Y1 Y0.le (by norm_num); linarith only [this]) (by norm_num)
  exact comp_near f Y0.le k (.inl ⟨Y1, by norm_num⟩)

end Mathri.Special.GammaInc
