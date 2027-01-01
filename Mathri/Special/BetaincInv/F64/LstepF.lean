/-
The step of the logarithmic form (`lst_core`), from the residual and the slope.
-/
module

public import Mathri.Special.BetaincInv.F64.Asm
public import Mathri.Special.BetaincInv.SReal
import Mathri.Special.BetaincInv.LogStep
public import Mathri.Special.BetaincInv.F64.ResF
import Mathri.Special.BetaincInv.F64.LstepS
import Mathri.Special.BetaincInv.F64.FwdD
import Mathri.Special.BetaincInv.LogR
import Mathri.Special.BetaincInv.F64.Fin
import Mathri.Special.BetaincInv.F64.Enc
import Mathri.F64.Exact
import Mathri.Special.GammaIncInv.F64.StepOk
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv
open Mathri.Special.GammaIncInv.F64 (absD absD_val rnd_mono_le)
open Mathri.Special.BetaincReg.F32 (lgF)

private theorem p1000 {x : ℝ} (h : x ≤ 2 ^ 10) : x ≤ 2 ^ 1000 := h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- What the check says. -/
theorem chk_ok {b z e : Binary64} (fb : Fin64 b) (fz : Fin64 z) (b0 : 0 < val b) (z0 : 0 < val z) (fe : Fin64 e) (e1 : |val e| ≤ 2 ^ 900) (bz : val b * val z ≤ 2)
    (hc : decide (((absD e) * (if (decide ((d64 0x3ff0000000000000) < b * z)) = true then b * z else (d64 0x3ff0000000000000))) < (d64 0x3ea0000000000000)) = true) :
    |val e| ≤ 1 / 2 ^ 21 := by
  obtain ⟨o1, o2⟩ := one_num
  obtain ⟨c1, c2⟩ := of_decodes (w := 0x3ea0000000000000) (q := 1 / 2 ^ 21) (by decide +kernel)
  push_cast at c2
  have p := mul_pos b0 z0
  obtain ⟨f1, -, v1⟩ := op_mul fb fz (by rw [abs_of_pos p]; exact p1000 (by linarith only [bz]))
  rw [abs_of_pos p] at v1
  have v1' := (abs_le.1 v1).2
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m, m = (if (decide ((d64 0x3ff0000000000000) < b * z)) = true then b * z else (d64 0x3ff0000000000000)) := ⟨_, rfl⟩
  rw [← hm] at hc
  have M : Fin64 m ∧ 1 ≤ val m ∧ val m ≤ 4 := by
    rw [hm]
    split_ifs with h
    · have := (lt_iff o1 f1).1 (of_decide_eq_true h)
      rw [o2] at this
      exact ⟨f1, this.le, by linarith only [v1', bz, t]⟩
    · exact ⟨o1, o2.ge, by rw [o2]; norm_num⟩
  obtain ⟨m1, m2, m3⟩ := M
  obtain ⟨a1, a2⟩ := absD_val fe
  have e0 := abs_nonneg (val e)
  have B : |val (absD e) * val m| ≤ 2 ^ 1000 := by
    rw [a2, abs_mul, abs_abs, abs_of_pos (by linarith only [m2] : 0 < val m)]
    exact (mul_le_mul e1 m3 (by linarith only [m2]) (by positivity)).trans (by norm_num)
  obtain ⟨g1, g2, -⟩ := op_mul a1 m1 B
  have h := (lt_iff g1 c1).1 (of_decide_eq_true hc)
  rw [show val (d64 0x3ea0000000000000) = _ from c2, g2] at h
  have h := rnd_mono_le (onGrid_pow 21 (by norm_num)) h
  rw [a2] at h
  exact (le_mul_of_one_le_right e0 m2).trans h.le

/-- The second derivative over the first. -/
theorem h_ok {a b z s : Binary64} {S : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fz : Fin64 z) (fs : Fin64 s) (a0 : 0 < val a) (a1 : val a ≤ 1) (b0 : 0 < val b) (z0 : 0 < val z)
    (z1 : val z ≤ 1 / 2) (bz : val b * val z ≤ 1 + 1 / 2 ^ 20) (S0 : 0 < S) (S1 : S ≤ 1) (hs : |val s - S| ≤ 1 / 2 ^ 40 * S) :
    Fin64 (((a * (d64 0x3ff0000000000000 - z)) - (b * z)) - (a * s)) ∧
    |val (((a * (d64 0x3ff0000000000000 - z)) - (b * z)) - (a * s)) - (val a - (val a + val b) * val z - val a * S)| ≤ 1 / 2 ^ 39 ∧
    |val a - (val a + val b) * val z - val a * S| ≤ 3 := by
  obtain ⟨o1, o2⟩ := one_num
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 := by norm_num
  have p := mul_pos b0 z0
  have az : val a * (1 - val z) ≤ 1 ∧ 0 ≤ val a * (1 - val z) :=
    ⟨(mul_le_of_le_one_left (by linarith only [z1]) a1).trans (by linarith only [z0]), mul_nonneg a0.le (by linarith only [z1])⟩
  have aS : val a * S ≤ 1 ∧ 0 ≤ val a * S := ⟨(mul_le_of_le_one_left S0.le a1).trans S1, by positivity⟩
  obtain ⟨f1, e1⟩ := Mathri.Special.F64.subN o1 fz (X := 1) (Y := val z) (ex := 0) (ey := 0) (by rw [o2, sub_self, abs_zero]) (by rw [sub_self, abs_zero])
    (show |1 - val z| ≤ 1 by rw [abs_le]; constructor <;> linarith only [z0, z1]) (p1000 (by norm_num))
  obtain ⟨f2, e2⟩ := Mathri.Special.F64.mulN fa f1 (X := val a) (ex := 0) (A := 1) (B := 1) (by rw [sub_self, abs_zero]) e1 (by rw [abs_of_pos a0]; exact a1)
    (by rw [abs_le]; constructor <;> linarith only [z0, z1]) (p1000 (by linarith only [t]))
  obtain ⟨f3, e3⟩ := Mathri.Special.F64.mulN fb fz (X := val b) (Y := val z) (ex := 0) (ey := 0) (A := val b) (B := val z) (by rw [sub_self, abs_zero]) (by rw [sub_self, abs_zero])
    (abs_of_pos b0).le (abs_of_pos z0).le (p1000 (by linarith only [bz]))
  have e2' : |val (a * (d64 0x3ff0000000000000 - z)) - val a * (1 - val z)| ≤ 3 / 2 ^ 53 := e2.trans (by linarith only [t])
  have e3' : |val (b * z) - val b * val z| ≤ 2 / 2 ^ 53 := e3.trans (by linarith only [t, bz])
  obtain ⟨f4, e4⟩ := Mathri.Special.F64.subN f2 f3 e2' e3' (A := 2) (abs_le.2 ⟨by linarith only [az.2, bz], by linarith only [az.1, p]⟩) (p1000 (by norm_num))
  obtain ⟨f5, e5⟩ := Mathri.Special.F64.mulN fa fs (X := val a) (ex := 0) (A := 1) (B := 1) (by rw [sub_self, abs_zero]) (hs.trans (mul_le_of_le_one_right (by positivity) S1))
    (by rw [abs_of_pos a0]; exact a1) (by rw [abs_of_pos S0]; exact S1) (p1000 (by norm_num))
  have H : val a * (1 - val z) - val b * val z - val a * S = val a - (val a + val b) * val z - val a * S := by ring
  have B : |val a * (1 - val z) - val b * val z - val a * S| ≤ 3 := abs_le.2 ⟨by linarith only [az.2, bz, aS.1], by linarith only [az.1, p, aS.2]⟩
  obtain ⟨f6, e6⟩ := Mathri.Special.F64.subN f4 f5 e4 e5 B (p1000 (by linarith only [t]))
  rw [H] at e6 B
  exact ⟨f6, e6.trans (by linarith only [t]), B⟩

/-- The second order. -/
theorem t_ok {h e : Binary64} {H : ℝ} (fh : Fin64 h) (fe : Fin64 e) (hh : |val h - H| ≤ 1 / 2 ^ 39) (H3 : |H| ≤ 3) (e1 : |val e| ≤ 1 / 2 ^ 21) :
    Fin64 (e * (d64 0x3ff0000000000000 - ((d64 0x3fe0000000000000 * h) * e))) ∧
    |val (e * (d64 0x3ff0000000000000 - ((d64 0x3fe0000000000000 * h) * e))) - (val e - H * val e ^ 2 / 2)| ≤ 1 / 2 ^ 70 := by
  obtain ⟨o1, o2⟩ := one_num
  obtain ⟨h1, h2⟩ := half_num
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 := by norm_num
  obtain ⟨f1, d1⟩ := Mathri.Special.F64.mulN h1 fh (X := 1 / 2) (ex := 0) (A := 1 / 2) (by rw [h2, sub_self, abs_zero]) hh (by norm_num [abs_of_pos]) H3 (p1000 (by norm_num))
  have d1' : |val (d64 0x3fe0000000000000 * h) - 1 / 2 * H| ≤ 1 / 2 ^ 39 := d1.trans (by linarith only [t])
  have H2 : |1 / 2 * H| ≤ 3 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [H3]
  obtain ⟨f2, d2⟩ := Mathri.Special.F64.mulN f1 fe (Y := val e) (ey := 0) d1' (by rw [sub_self, abs_zero]) H2 e1 (p1000 (by norm_num))
  have d2' : |val ((d64 0x3fe0000000000000 * h) * e) - 1 / 2 * H * val e| ≤ 1 / 2 ^ 59 := d2.trans (by linarith only [t])
  have s1 : |1 / 2 * H * val e| ≤ 1 / 2 ^ 20 := by rw [abs_mul]; exact (mul_le_mul H2 e1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have s2 : |1 - 1 / 2 * H * val e| ≤ 1 + 1 / 2 ^ 20 := by have := abs_le.1 s1; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  obtain ⟨f3, d3⟩ := Mathri.Special.F64.subN o1 f2 (X := 1) (ex := 0) (by rw [o2, sub_self, abs_zero]) d2' s2 (p1000 (by norm_num))
  have d3' : |val (d64 0x3ff0000000000000 - ((d64 0x3fe0000000000000 * h) * e)) - (1 - 1 / 2 * H * val e)| ≤ 11 / 10 / 2 ^ 53 := d3.trans (by linarith only [t])
  obtain ⟨f4, d4⟩ := Mathri.Special.F64.mulN fe f3 (X := val e) (ex := 0) (by rw [sub_self, abs_zero]) d3' e1 s2 (p1000 (by norm_num))
  refine ⟨f4, ?_⟩
  rw [show val e - H * val e ^ 2 / 2 = val e * (1 - 1 / 2 * H * val e) by ring]
  exact d4.trans (by linarith only [t])

/-- The numbers at the end. -/
private theorem end_num {z x y S M : ℝ} (h1 : |x - M| ≤ 69741 / 10000 / 2 ^ 53 * z) (h2 : |S - M| ≤ 1 / 2 ^ 60 * z) (h3 : |y - x| ≤ 1 / 2 ^ 60 * x)
    (h4 : |M - z| ≤ 1 / 2 ^ 21 * (1 + 1 / 2 ^ 6) * z) : |S - y| ≤ 699 / 100 / 2 ^ 53 * y ∧ |y - z| ≤ 1 / 2 ^ 20 * z := by
  have h1 := abs_le.1 h1; have h2 := abs_le.1 h2; have h3 := abs_le.1 h3; have h4 := abs_le.1 h4
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **The end of a step**: `t` takes `z` to within 6.9745 units of the root. -/
theorem step_end (f : Bool) {z t : Binary64} {x y : ℝ} (fz : Fin64 z) (ft : Fin64 t) (z0 : 1 / 2 ^ 1000 ≤ val z) (z1 : val z ≤ 1 / 2) (nx : Nx (1 / 2 ^ 60) x y)
    (k1 : |val t| ≤ 1 / 2 ^ 21 * (1 + 1 / 2 ^ 7)) (k2 : |x - mv (val z) (val t)| ≤ 69741 / 10000 / 2 ^ 53 * val z) : StepTo z (finT f z t) y := by
  have p0 : 0 < val z := lt_of_lt_of_le (by positivity) z0
  have hz1 : val z < 1 := by linarith only [z1]
  obtain ⟨fo, S, o1, o2⟩ := fin_ok f fz ft z0 (z1.trans (by norm_num)) (k1.trans (by norm_num))
  have mz := mv_close p0 hz1 (t := 0) (T := val t) (by norm_num) (k1.trans (by norm_num))
  rw [mv_zero, sub_zero] at mz
  have mz' : |mv (val z) (val t) - val z| ≤ 1 / 2 ^ 21 * (1 + 1 / 2 ^ 6) * val z := by
    refine mz.trans ((mul_le_mul_of_nonneg_left k1 (by have : 0 < 1 - val z := by linarith only [z1]
                                                       positivity)).trans ?_)
    linarith only [p0, mul_pos p0 p0]
  obtain ⟨r1, r2⟩ := end_num k2 o2 nx.1 mz'
  have r2' := abs_le.1 r2
  have y0 : 0 < y := by linarith only [r2'.1, p0]
  obtain ⟨n1, n2⟩ := round_enc y0 (by norm_num) r1
  rw [← o1] at n1 n2
  -- the result is positive and below 3/4
  have near : |val (finT f z t) - y| ≤ 1 / 2 ^ 40 * y + 1 / 2 ^ 1070 := by
    have a := roundAt_err S
    rw [← o1, show (Mathri.F64.u : ℝ) = 1 / 2 ^ 53 from u_val, show (η : ℝ) = 1 / 2 ^ 1075 by unfold η; norm_num] at a
    have b := abs_le.1 r1
    have c : |S| ≤ 2 * y := abs_le.2 ⟨by linarith only [b.1, y0], by linarith only [b.2, y0]⟩
    have d := abs_sub_le (val (finT f z t)) S y
    linarith only [a, c, d, r1, y0, show (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1070 by norm_num]
  have near := abs_le.1 near
  have tz : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 1000) := by norm_num
  exact ⟨⟨fo, sb_pos fo (by linarith only [near.1, r2'.1, z0, tz, p0]), by linarith only [near.2, r2'.2, z1, tz, show (1 : ℝ) / 2 ^ 1000 ≤ 1 by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)], n1, n2⟩, r2⟩

/-- **The step**, from the residual `R` and the slope `s` over `a`. -/
theorem lst_core (f : Bool) {a b z R g s : Binary64} {P x y : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fz : Fin64 z) (a0 : 0 < val a) (a1 : val a ≤ 1) (b0 : 0 < val b)
    (z0 : 1 / 2 ^ 1000 ≤ val z) (z1 : val z ≤ 1 / 2) (hr : val z * (val a + val b) ≤ 1 + 1 / 2 ^ 30) (rt : Root (val a) (val b) P x) (nx : Nx (1 / 2 ^ 60) x y)
    (H : ResOk (val a) (val b) P (val z) R g) (fs : Fin64 s) (hs : |val s - 1 / qr (val a) (val b) (val z)| ≤ 1 / 2 ^ 40 * (1 / qr (val a) (val b) (val z)))
    (q0 : 1 ≤ qr (val a) (val b) (val z)) (q1 : qr (val a) (val b) (val z) ≤ 21) {h e t : Binary64}
    (hh : h = ((a * (d64 0x3ff0000000000000 - z)) - (b * z)) - (a * s)) (he : e = R / s) (ht : t = e * (d64 0x3ff0000000000000 - ((d64 0x3fe0000000000000 * h) * e)))
    (hc : decide (((absD e) * (if (decide ((d64 0x3ff0000000000000) < b * z)) = true then b * z else (d64 0x3ff0000000000000))) < (d64 0x3ea0000000000000)) = true) :
    StepTo z (finT f z t) y := by
  obtain ⟨u, E, fR, -, -, td, g3, E0, hE, u9⟩ := H
  have p0 : 0 < val z := lt_of_lt_of_le (by positivity) z0
  have hz1 : val z < 1 := by linarith only [z1]
  obtain ⟨q, hq⟩ : ∃ q, q = qr (val a) (val b) (val z) := ⟨_, rfl⟩
  have LS := fun {e t σ : ℝ} => log_step (e := e) (t := t) (σ := σ) a0 b0 p0 a1 z1 (hr.trans (by norm_num)) rt
  have qa : val a / qr (val a) (val b) (val z) = val a * (1 / q) := by rw [hq]; ring
  rw [qa] at LS
  rw [← hq] at hs q0 q1 hE
  have Q0 : 0 < q := by linarith only [q0]
  have S0 : 0 < 1 / q := by positivity
  have S1 : 1 / q ≤ 1 := by rw [div_le_one Q0]; exact q0
  have bz : val b * val z ≤ 1 + 1 / 2 ^ 20 := by linarith only [hr, mul_pos a0 p0]
  obtain ⟨w, hw⟩ : ∃ w, w = E * q := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have hw1 : w * (1 - val z) ≤ 675 / 100 / 2 ^ 53 := by rw [hw]; linarith only [hE]
  have w2 : w ≤ 14 / 2 ^ 53 := by linarith only [hw1, mul_le_mul_of_nonneg_left z1 w0]
  obtain ⟨v, hv⟩ : ∃ v, v = u * q := ⟨_, rfl⟩
  have v0 := abs_nonneg v
  have uS : u / (1 / q) = v := by rw [hv]; field_simp
  have uv : |u| * q = |v| := by rw [hv, abs_mul, abs_of_pos Q0]
  have ex : (E + 1 / 2 ^ 48 * |u|) / (1 / q) = w + 1 / 2 ^ 48 * |v| := by rw [← uv, hw]; field_simp
  have v9 : |v| ≤ 2 ^ 500 * 21 := by rw [← uv]; exact mul_le_mul u9 q1 Q0.le (by positivity)
  have big : (2 : ℝ) ^ 500 * 21 * 2 + 1 ≤ 2 ^ 900 := by norm_num
  obtain ⟨fe, ee⟩ := Mathri.Special.F64.divN fR fs g3 le_rfl S0 hs (by positivity) (by norm_num) (show |u / (1 / q)| ≤ |v| by rw [uS])
    (by rw [ex]; linarith only [v9, big, w2, v0])
  rw [← he] at fe ee
  rw [ex, uS] at ee
  have t9 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 := by norm_num
  have ev : |val e| ≤ 1 / 2 ^ 21 := chk_ok fb fz b0 p0 fe (by
    have := abs_sub_abs_le_abs_sub (val e) v
    linarith only [this, ee, w2, v9, v0, t9, big]) (by linarith only [bz]) hc
  have v1 : |v| ≤ 1 / 2 ^ 21 * (1 + 1 / 2 ^ 10) := by
    have := abs_sub_abs_le_abs_sub v (val e)
    rw [abs_sub_comm] at this
    linarith only [this, ee, ev, w2, t9, v0]
  obtain ⟨fh, eh, H3⟩ := h_ok fa fb fz fs a0 a1 b0 p0 z1 bz S0 S1 hs
  rw [← hh] at fh eh
  obtain ⟨ft, et⟩ := t_ok fh fe eh H3 ev
  rw [← ht] at ft et
  obtain ⟨H, hH⟩ : ∃ H, H = val a - (val a + val b) * val z - val a * (1 / q) := ⟨_, rfl⟩
  rw [← hH] at et H3 LS
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (1 + 1 / 2 ^ 16) * w + 1 / 2 ^ 59 := ⟨_, rfl⟩
  have tσ : |val t - (v - H * v ^ 2 / 2)| ≤ σ := by
    have i : val t - (v - H * v ^ 2 / 2) = (val t - (val e - H * val e ^ 2 / 2)) + (val e - v) * (1 - H * ((val e + v) / 2)) := by ring
    have c : |1 - H * ((val e + v) / 2)| ≤ 1 + 1 / 2 ^ 19 := by
      have k : |(val e + v) / 2| ≤ 1 / 2 ^ 21 * (1 + 1 / 2 ^ 10) := by
        rw [abs_div, abs_two]; have := abs_add_le (val e) v; linarith only [this, ev, v1]
      have := mul_le_mul H3 k (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this
      have := abs_le.1 this
      rw [abs_le]; constructor <;> linarith only [this.1, this.2]
    have d : |val e - v| ≤ (1 + 1 / 2 ^ 18) * w + 1 / 2 ^ 60 := ee.trans (by linarith only [v1, t9])
    rw [i, hσ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul d c (abs_nonneg _) (by positivity)
    linarith only [this, et, w0, w2]
  obtain ⟨k1, k2⟩ := LS (e := v) (t := val t) (σ := σ) (by
    rw [show val a * (1 / q) * v = val a * u by rw [hv]; field_simp, td]; ring) v1 tσ (by rw [hσ]; linarith only [w2])
  refine step_end f fz ft z0 z1 nx k1 (k2.trans ?_)
  have c := mul_le_mul_of_nonneg_left hw1 p0.le
  have zz := mul_pos p0 p0
  rw [hσ]; linarith only [c, zz, p0]

/-- The program's slope over `a`. -/
noncomputable def lsS (f : Bool) (a b z R0 R1 l0 l1 : Binary64) : Binary64 :=
  scD (xp2 f ((b * lgF (d64 0x3ff0000000000000 - z) ((d64 0x3ff0000000000000 - (d64 0x3ff0000000000000 - z)) - z)) * d64 0x3ff71547652b82fe, d64 0x0)).2.2
    (xp2 f ((b * lgF (d64 0x3ff0000000000000 - z) ((d64 0x3ff0000000000000 - (d64 0x3ff0000000000000 - z)) - z)) * d64 0x3ff71547652b82fe, d64 0x0)).1 / (lresT f a b z R0 R1 l0 l1).2.1

/-- The program's first order. -/
noncomputable def lsE (f : Bool) (a b z R0 R1 l0 l1 : Binary64) : Binary64 := (lresT f a b z R0 R1 l0 l1).1 / lsS f a b z R0 R1 l0 l1

/-- **The step of the logarithmic form.** -/
theorem lstep_ok (f : Bool) {a b ph pl qh ql z R0 R1 l0 l1 : Binary64} {P x y : ℝ} (G : Giv a b ph pl qh ql P x y) (fz : Fin64 z) (z0 : 1 / 2 ^ 1000 ≤ val z)
    (z2 : val z < 1 / 2 + 1 / 2 ^ 10) (a1 : val a ≤ 1) (hr : decide (d64 0x3ff0000000000000 < z * (a + b)) = false) (hp : preT f a b ph pl qh ql = (R0, R1, l0, l1, ()))
    (hc : (lstepT f a b z R0 R1 l0 l1).2.1 = true) : StepTo z (lstepT f a b z R0 R1 l0 l1).1 y := by
  have A0 := G.dom.a0
  have B0 := G.dom.b0
  have p0 : 0 < val z := lt_of_lt_of_le (by positivity) z0
  obtain ⟨o1, o2⟩ := one_num
  obtain ⟨h1, h2⟩ := half_num
  obtain ⟨fr, er⟩ := zab_near G.fa G.fb fz A0 B0 ((le_max_left _ _).trans G.dom.hi) ((le_max_right _ _).trans G.dom.hi) p0 (by linarith only [z2])
  have r1 : val (z * (a + b)) ≤ 1 := by
    have := of_decide_eq_false hr
    rw [lt_iff o1 fr, o2] at this; exact not_lt.1 this
  have hr' : val z * (val a + val b) ≤ 1 + 1 / 2 ^ 30 := by
    have := (abs_le.1 er).1
    linarith only [this, r1, show (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 80 by norm_num]
  have hc' : (if (if decide (d64 0x3fe0000000000000 < z) = true then false else true) = true then
      decide (((absD (lsE f a b z R0 R1 l0 l1)) * (if (decide ((d64 0x3ff0000000000000) < b * z)) = true then b * z else (d64 0x3ff0000000000000))) < (d64 0x3ea0000000000000))
      else false) = true := hc
  have z1 : val z ≤ 1 / 2 := by
    by_contra k
    rw [decide_eq_true ((lt_iff h1 fz).2 (by rw [h2]; exact not_le.1 k))] at hc'
    simp only [ite_true, Bool.false_eq_true, ite_false] at hc'
  rw [decide_eq_false (p := d64 0x3fe0000000000000 < z) (by rw [lt_iff h1 fz, h2]; exact not_lt.2 z1)] at hc'
  simp only [Bool.false_eq_true, ite_false, ite_true] at hc'
  have H := res_ok f G fz p0 z1 a1 hr' hp
  have b9 := (G.dom.small a1).2.2.1
  have bz : val b * val z ≤ 1 + 1 / 2 ^ 20 := by linarith only [hr', mul_pos A0 p0]
  obtain ⟨q0, q1, -⟩ := qr_bd A0 B0 p0 (by linarith only [z1]) (by linarith only [hr', z1])
  have j0 := jr_low A0 B0 p0 (by linarith only [z1]) a1 z1 (hr'.trans (by norm_num))
  have H' := H
  obtain ⟨-, -, -, fg, hg, -⟩ := H'
  obtain ⟨fs, hs⟩ := sl_ok f G.fb fz fg A0 p0 z1 B0 b9 bz j0 (q1.trans (by norm_num)) q0 hg rfl
  exact lst_core f G.fa G.fb fz A0 a1 B0 z0 z1 hr' G.rt G.nx H fs hs q0 (q1.trans (by norm_num)) rfl rfl rfl hc'

end Mathri.Special.BetaincInv.F64
