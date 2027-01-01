/-
**The density** (`dens_ok`): the program's `(g, E)` against `κ e^S` of `Mathri.Special.BetaincReg.Dens`.
-/
module

public import Mathri.Special.BetaincInv.F64.DensD
public import Mathri.Special.BetaincInv.F64.DensE
public import Mathri.Special.BetaincInv.F64.DensM
public import Mathri.Special.BetaincReg.F32.Pref
import Mathri.Special.BetaincInv.F64.Asm
import Mathri.Special.BetaincReg.F32.ExpE
import Mathri.Special.GammaIncInv.F64.StepOk
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaIncInv.F64 Mathri.Special.GammaInc Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32 Mathri.Special.BetaincInv Mathri.Special.GammaInc.F64

/-- `8 ≤ a`. -/
def g8 (a : Binary64) : Bool := if (decide (a < (d64 0x4020000000000000))) = true then false else true
/-- `8 ≤ a + b`, as far as that matters. -/
def gR (a b : Binary64) : Bool := if g8 a = true then true else (if g8 b = true then true else (decide ((d64 0x4020000000000000) < a + b)))
/-- Whether `1 + d/a` is the argument. -/
def gQ (a D : Binary64) : Bool := if g8 a = true then (if (decide (D * (cN 1 / a) < (d64 0xbfe0000000000000))) = true then false else true) else false
/-- `b x + a (1-x)`. -/
def sumF (a b D : Binary64) : Binary64 :=
  (((d64 0x4000000000000000) * a) * (b * (cN 1 / (a + b)))) + (D * ((b - a) * (cN 1 / (a + b))))
/-- Whether the form near the mean is used. -/
def gM (a b D : Binary64) : Bool :=
  if g8 a = true then (if g8 b = true then (decide (((d64 0x4008800000000000) * (absD D)) < sumF a b D)) else false) else false
/-- The factor of the arguments. -/
def oR (a b : Binary64) : Binary64 := if gR a b = true then a + b else cN 1

theorem c1_eq : cN 1 = d64 0x3ff0000000000000 := congrArg ExecFloat.Binary.ofNatBits (by decide +kernel)
theorem c0_eq : cN 0 = d64 0x0 := congrArg ExecFloat.Binary.ofNatBits (by decide +kernel)

theorem densT_eq (f : Bool) (a b x : Binary64) : densT f a b x =
    (rF (g8 a) (g8 b) (gR a b) a b (a + b) * gF (g8 a) (g8 b) (gR a b) a b (a + b),
      (if gM a b (ddT f a b x) = true then -(eSF a (ddT f a b x) + eSF b (-ddT f a b x)) else
        expE (gQ a (ddT f a b x)) (g8 a) (g8 b) (gR a b) a b ((x * oR a b) / (if g8 a = true then a else cN 1))
          ((t2s (d64 0x3ff0000000000000) (-x)).1 * oR a b) (ddT f a b x)), ()) := by
  unfold rF gF nF expE logF gM sumF oR gQ
  rw [c1_eq, c0_eq]
  rfl

private theorem n8 : Fin64 (d64 0x4020000000000000) ∧ val (d64 0x4020000000000000) = 8 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
private theorem n2 : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
private theorem nh : Fin64 (d64 0xbfe0000000000000) ∧ val (d64 0xbfe0000000000000) = -(1 / 2) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
private theorem n49 : Fin64 (d64 0x4008800000000000) ∧ val (d64 0x4008800000000000) = 49 / 16 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4008800000000000) (q := 49 / 16) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩

theorem g8_iff {a : Binary64} (fa : Fin64 a) : g8 a = true ↔ 8 ≤ val a := by
  unfold g8
  rw [show (8 : ℝ) = val (d64 0x4020000000000000) from n8.2.symm]
  by_cases h : a < d64 0x4020000000000000
  · rw [decide_eq_true h]; rw [lt_iff fa n8.1] at h; exact ⟨fun k => absurd k (by decide), fun k => absurd h (not_lt.2 k)⟩
  · rw [decide_eq_false h]; rw [lt_iff fa n8.1] at h; exact ⟨fun _ => not_lt.1 h, fun _ => by decide⟩

/-- The rounded sum. -/
theorem sum_near {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (a0 : 1 / 2 ^ 149 ≤ val a) (a1 : val a ≤ 2 ^ 128) (b0 : 1 / 2 ^ 149 ≤ val b) (b1 : val b ≤ 2 ^ 128) :
    Fin64 (a + b) ∧ val (a + b) = Model.roundAt fmt (val a + val b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * (1001 / 1000) * (val a + val b) := by
  have p : 0 < val a + val b := by have : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
                                   linarith only [this, a0, b0]
  have n : (2 : ℝ) ^ 128 * 2 ≤ 2 ^ 1000 := by norm_num
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 149) := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  obtain ⟨f, v, e⟩ := op_add fa fb (by rw [abs_of_pos p]; linarith only [a1, b1, n])
  rw [abs_of_pos p] at e
  generalize (1 : ℝ) / 2 ^ 149 = t1 at *
  exact ⟨f, v, e.trans (by linarith only [t, a0, b0, t0])⟩

/-- The flags. -/
theorem flg_ok {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (a0 : 1 / 2 ^ 149 ≤ val a) (a1 : val a ≤ 2 ^ 128) (b0 : 1 / 2 ^ 149 ≤ val b) (b1 : val b ≤ 2 ^ 128) :
    Flg (g8 a) (g8 b) (gR a b) (val a) (val b) ∧ (gR a b = false → val (a + b) ≤ 8) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < val b := lt_of_lt_of_le (by positivity) b0
  obtain ⟨fr, vr, er⟩ := sum_near fa fb a0 a1 b0 b1
  have ha := g8_iff fa
  have hb := g8_iff fb
  have lo : gR a b = false → val (a + b) ≤ 8 := fun h => by
    unfold gR at h
    by_contra c
    rw [decide_eq_true ((lt_iff n8.1 fr).2 (by rw [n8.2]; exact not_le.1 c))] at h
    cases g8 a <;> cases g8 b <;> simp at h
  refine ⟨⟨ha, hb, fun h => by unfold gR; rw [h]; rfl, fun h => by unfold gR; rw [h]; cases g8 a <;> rfl, fun h => ?_, fun h => ?_⟩, lo⟩
  · by_contra c
    have c := not_le.1 c
    have n1 : g8 a = false := by rw [← Bool.not_eq_true, ha]; intro k; linarith only [k, c, bp]
    have n3 : g8 b = false := by rw [← Bool.not_eq_true, hb]; intro k; linarith only [k, c, ap]
    unfold gR at h
    rw [n1, n3] at h
    simp only [Bool.false_eq_true, ite_false] at h
    have h := (lt_iff n8.1 fr).1 (of_decide_eq_true h)
    have k := Model.roundAt_mono fmt c.le
    rw [roundAt_of_onGrid (show OnGrid (8 : ℝ) by simpa using onGrid_int 8 (by norm_num)), ← vr] at k
    rw [n8.2] at h; linarith only [h, k]
  · have := lo h
    have := (abs_le.1 er).1
    norm_num at this ⊢; linarith only [this, ‹val (a + b) ≤ 8›]

/-- `1/(a+b)`, as a factor. -/
theorem ir_near {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (a0 : 1 / 2 ^ 149 ≤ val a) (a1 : val a ≤ 2 ^ 128) (b0 : 1 / 2 ^ 149 ≤ val b) (b1 : val b ≤ 2 ^ 128) :
    Fin64 (cN 1 / (a + b)) ∧ |val (cN 1 / (a + b)) - 1 / (val a + val b)| ≤ 1 / 2 ^ 51 * (1 / (val a + val b)) := by
  obtain ⟨fr, -, er⟩ := sum_near fa fb a0 a1 b0 b1
  have rp : 0 < val a + val b := by have : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
                                    linarith only [this, a0, b0]
  have er := abs_le.1 er
  have Rl : (1 - 1 / 2 ^ 52) * (val a + val b) ≤ val (a + b) := by norm_num at er ⊢; linarith only [er.1, rp]
  have Rp : 0 < val (a + b) := lt_of_lt_of_le (mul_pos (by norm_num) rp) Rl
  have R0 : 1 / 2 ^ 149 ≤ val (a + b) := by
    have : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
    generalize (1 : ℝ) / 2 ^ 149 = t at *
    norm_num at Rl; linarith only [Rl, a0, b0, this]
  obtain ⟨f, e⟩ := inv_num (Z := a + b) ⟨fr, rfl⟩ R0
  refine ⟨f, ?_⟩
  have r2 : val a + val b ≤ 2 ^ 129 := by norm_num at a1 b1 ⊢; linarith only [a1, b1]
  generalize val a + val b = r at *
  have i0 : 0 < 1 / r := by positivity
  have k : |1 / val (a + b) - 1 / r| ≤ 11 / 10 / 2 ^ 53 * (1 / r) := by
    rw [show 1 / val (a + b) - 1 / r = (r - val (a + b)) / (val (a + b)) * (1 / r) by field_simp, abs_mul, abs_of_pos i0]
    refine mul_le_mul_of_nonneg_right ?_ i0.le
    rw [abs_div, abs_of_pos Rp, div_le_iff₀ Rp, abs_le]; norm_num at er Rl ⊢; constructor <;> linarith only [er.1, er.2, Rl, rp]
  have t : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 * (1 / r) := by
    have : (1 : ℝ) / 2 ^ 129 ≤ 1 / r := one_div_le_one_div_of_le rp r2
    have q : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 129) := by norm_num
    generalize (1 : ℝ) / 2 ^ 1070 = u1 at *
    generalize (1 : ℝ) / 2 ^ 129 = u2 at *
    linarith only [this, q]
  have a := abs_sub_le (val (cN 1 / (a + b))) (1 / val (a + b)) (1 / r)
  have b := (abs_le.1 k).2
  generalize (1 : ℝ) / 2 ^ 1070 = u1 at *
  norm_num at e k t b ⊢; norm_num at a; linarith only [a, e, k, t, b, inv_pos.2 rp]

/-- **The sum** `b x + a (1-x)`. -/
theorem sumF_near {a b D : Binary64} {δ : ℝ} (fa : Fin64 a) (fb : Fin64 b) (a0 : 1 / 2 ^ 149 ≤ val a) (a1 : val a ≤ 2 ^ 128) (b0 : 1 / 2 ^ 149 ≤ val b) (b1 : val b ≤ 2 ^ 128)
    (fD : Fin64 D) (hD : |val D - δ| ≤ 1 / 2 ^ 50 * val a + 1 / 2 ^ 50 * |δ|) (hd : |δ| ≤ 2 ^ 129) :
    Fin64 (sumF a b D) ∧ |val (sumF a b D) - (2 * val a * (val b / (val a + val b)) + δ * ((val b - val a) / (val a + val b)))| ≤
      1 / 2 ^ 46 * (val a + |δ|) + 1 / 2 ^ 800 := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < val b := lt_of_lt_of_le (by positivity) b0
  obtain ⟨fi, ei⟩ := ir_near fa fb a0 a1 b0 b1
  obtain ⟨r, hr⟩ : ∃ r, r = val a + val b := ⟨_, rfl⟩
  rw [← hr] at ei ⊢
  have rp : 0 < r := by rw [hr]; positivity
  have i0 : 0 < 1 / r := by positivity
  have d0 := abs_nonneg δ
  have L : (2 : ℝ) ^ 140 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t98 : (1 : ℝ) / 2 ^ 900 * 2 ^ 90 ≤ 1 / 2 ^ 800 := by norm_num
  have p90 : (0 : ℝ) < 1 / 2 ^ 900 := by positivity
  have B1 : val b * (1 / r) ≤ 1 := by rw [mul_one_div, div_le_one rp, hr]; linarith only [ap]
  have b00 : 0 < val b * (1 / r) := by positivity
  unfold sumF
  obtain ⟨f1, e1⟩ := Mathri.Special.F64.mulN n2.1 fa (X := 2) (Y := val a) (ex := 0) (ey := 0) (A := 2) (B := val a) (by rw [n2.2, sub_self, abs_zero]) (by rw [sub_self, abs_zero])
    (by norm_num) (abs_of_pos ap).le (le_trans (by norm_num at a1 ⊢; linarith only [a1]) L)
  obtain ⟨f2, e2⟩ := Mathri.Special.F64.mulN fb fi (X := val b) (Y := 1 / r) (ex := 0) (A := val b) (B := 1 / r) (by rw [sub_self, abs_zero]) ei (abs_of_pos bp).le (abs_of_pos i0).le
    (le_trans (by rw [show (val b + 0) * (1 / r + 1 / 2 ^ 51 * (1 / r)) = (1 + 1 / 2 ^ 51) * (val b * (1 / r)) by ring]; exact (mul_le_mul_of_nonneg_left B1 (by norm_num)).trans (by norm_num)) L)
  have e2' : |val (b * (cN 1 / (a + b))) - val b * (1 / r)| ≤ 6 / 2 ^ 52 + 1 / 2 ^ 900 := e2.trans (by
    rw [show val b * (1 / 2 ^ 51 * (1 / r)) + 1 / r * 0 + 0 * (1 / 2 ^ 51 * (1 / r)) + 1 / 2 ^ 53 * ((val b + 0) * (1 / r + 1 / 2 ^ 51 * (1 / r))) + 1 / 2 ^ 1000 =
      (1 / 2 ^ 51 + 1 / 2 ^ 53 * (1 + 1 / 2 ^ 51)) * (val b * (1 / r)) + 1 / 2 ^ 1000 by ring]
    exact add_le_add ((mul_le_mul_of_nonneg_left B1 (by norm_num)).trans (by norm_num)) t)
  have e2'' : |val (b * (cN 1 / (a + b))) - val b * (1 / r)| ≤ 7 / 2 ^ 52 := e2'.trans (by linarith only [t9])
  have e1' : |val (d64 0x4000000000000000 * a) - 2 * val a| ≤ 2 / 2 ^ 53 * val a + 1 / 2 ^ 900 := e1.trans (by linarith only [t])
  have s1 : 2 * val a * (val b * (1 / r)) ≤ 2 * val a := mul_le_of_le_one_right (by positivity) B1
  obtain ⟨f3, e3⟩ := Mathri.Special.F64.mulN f1 f2 (A := 2 * val a) (B := 1) e1' e2'' (abs_of_pos (by positivity)).le (by rw [abs_of_pos b00]; exact B1)
    (le_trans (by norm_num at a1 t9 ⊢; linarith only [a1, t9]) L)
  have e3' : |val (d64 0x4000000000000000 * a * (b * (cN 1 / (a + b)))) - 2 * val a * (val b * (1 / r))| ≤ 20 / 2 ^ 52 * val a + 1 / 2 ^ 898 :=
    e3.trans (by norm_num at t ⊢; linarith only [t, ap])
  -- the other product
  have q1 : |val b - val a| ≤ r := by rw [hr, abs_le]; constructor <;> linarith only [ap, bp]
  have rL : r ≤ 2 ^ 129 := by rw [hr]; norm_num at a1 b1 ⊢; linarith only [a1, b1]
  obtain ⟨g1, h1⟩ := Mathri.Special.F64.subN fb fa (X := val b) (Y := val a) (ex := 0) (ey := 0) (A := r) (by rw [sub_self, abs_zero]) (by rw [sub_self, abs_zero]) q1
    (le_trans (by norm_num at rL ⊢; linarith only [rL]) L)
  have r149 : 1 / 2 ^ 149 ≤ r := by rw [hr]; linarith only [a0, bp]
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * r := by
    have q : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 149) := by norm_num
    generalize (1 : ℝ) / 2 ^ 149 = u2 at *
    linarith only [q, r149]
  have h1' : |val (b - a) - (val b - val a)| ≤ 11 / 10 / 2 ^ 53 * r := h1.trans (by generalize (1 : ℝ) / 2 ^ 1000 = u2 at *; norm_num at t2 ⊢; linarith only [t2, rp])
  have one : r * (1 / r) = 1 := by field_simp
  obtain ⟨g2, h2⟩ := Mathri.Special.F64.mulN g1 fi (A := r) (B := 1 / r) h1' ei q1 (abs_of_pos i0).le
    (le_trans (by rw [show (r + 11 / 10 / 2 ^ 53 * r) * (1 / r + 1 / 2 ^ 51 * (1 / r)) = (1 + 11 / 10 / 2 ^ 53) * (1 + 1 / 2 ^ 51) * (r * (1 / r)) by ring, one]; norm_num) L)
  have h2' : |val ((b - a) * (cN 1 / (a + b))) - (val b - val a) * (1 / r)| ≤ 7 / 2 ^ 52 := h2.trans (by
    rw [show r * (1 / 2 ^ 51 * (1 / r)) + 1 / r * (11 / 10 / 2 ^ 53 * r) + 11 / 10 / 2 ^ 53 * r * (1 / 2 ^ 51 * (1 / r)) +
      1 / 2 ^ 53 * ((r + 11 / 10 / 2 ^ 53 * r) * (1 / r + 1 / 2 ^ 51 * (1 / r))) + 1 / 2 ^ 1000 =
      (1 / 2 ^ 51 + 11 / 10 / 2 ^ 53 + 11 / 10 / 2 ^ 53 * (1 / 2 ^ 51) + 1 / 2 ^ 53 * ((1 + 11 / 10 / 2 ^ 53) * (1 + 1 / 2 ^ 51))) * (r * (1 / r)) + 1 / 2 ^ 1000 by ring, one]
    have := t.trans t9; generalize (1 : ℝ) / 2 ^ 1000 = u2 at *; norm_num at this ⊢; linarith only [this])
  have q2 : |(val b - val a) * (1 / r)| ≤ 1 := by
    rw [abs_mul, abs_of_pos i0]; exact (mul_le_mul_of_nonneg_right q1 i0.le).trans one.le
  obtain ⟨g3, h3⟩ := Mathri.Special.F64.mulN fD g2 (A := |δ|) (B := 1) hD h2' le_rfl q2 (le_trans (by norm_num at hd a1 ⊢; linarith only [hd, a1, d0, ap]) L)
  have h3' : |val (D * ((b - a) * (cN 1 / (a + b)))) - δ * ((val b - val a) * (1 / r))| ≤ 5 / 2 ^ 50 * (val a + |δ|) + 1 / 2 ^ 900 := h3.trans (by
    norm_num at t ⊢; linarith only [t, ap, d0])
  have q3 : |2 * val a * (val b * (1 / r)) + δ * ((val b - val a) * (1 / r))| ≤ 2 * val a + |δ| := by
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_of_pos (by positivity)]; exact s1) ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right d0 q2
  have t898 : (1 : ℝ) / 2 ^ 898 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 895 := by norm_num
  have t895 : (1 : ℝ) / 2 ^ 895 * 4 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 800 := by norm_num
  have t895' : (1 : ℝ) / 2 ^ 895 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨f4, e4⟩ := Mathri.Special.F64.addN f3 g3 e3' h3' q3 (le_trans (by norm_num at a1 hd t898 t895' ⊢; linarith only [a1, hd, t898, t895', ap, d0]) L)
  refine ⟨f4, ?_⟩
  rw [show 2 * val a * (val b / r) + δ * ((val b - val a) / r) = 2 * val a * (val b * (1 / r)) + δ * ((val b - val a) * (1 / r)) by ring]
  have p895 : (0 : ℝ) < 1 / 2 ^ 895 := by positivity
  generalize (1 : ℝ) / 2 ^ 1000 = u2 at *
  generalize (1 : ℝ) / 2 ^ 898 = u3 at *
  generalize (1 : ℝ) / 2 ^ 900 = u4 at *
  generalize (1 : ℝ) / 2 ^ 895 = u5 at *
  generalize (1 : ℝ) / 2 ^ 800 = u6 at *
  refine e4.trans ?_
  norm_num; linarith only [ap, d0, t898, t895, p895]

/-- **The choice of the form.** -/
theorem gM_ok {a b D : Binary64} {x : ℝ} (fa : Fin64 a) (fb : Fin64 b) (a8 : 8 ≤ val a) (a1 : val a ≤ 2 ^ 128) (b8 : 8 ≤ val b) (b1 : val b ≤ 2 ^ 128) (x0 : 0 < x) (x1 : x ≤ 1 / 2)
    (fD : Fin64 D) (hD : |val D - ((val a + val b) * x - val a)| ≤ 1001 / 1000 / 2 ^ 53 * |(val a + val b) * x - val a| +
      1 / 2 ^ 102 * (val b * x + val a * (1 - x)) + 1 / 2 ^ 430) :
    (gM a b D = true → 305 / 100 * |(val a + val b) * x - val a| ≤ val b * x + val a * (1 - x)) ∧
      (gM a b D = false → val b * x + val a * (1 - x) ≤ 307 / 100 * |(val a + val b) * x - val a|) := by
  have ap : 0 < val a := by linarith only [a8]
  have bp : 0 < val b := by linarith only [b8]
  have bx := mul_pos bp x0
  have ax := mul_le_mul_of_nonneg_left x1 ap.le
  have bx2 := mul_le_mul_of_nonneg_left x1 bp.le
  have ax0 := mul_pos ap x0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (val a + val b) * x - val a := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = val b * x + val a * (1 - x) := ⟨_, rfl⟩
  have id : 2 * val a * (val b / (val a + val b)) + δ * ((val b - val a) / (val a + val b)) = S := by rw [hδ, hS]; field_simp; ring
  rw [← hδ, ← hS] at hD ⊢
  have d0 := abs_nonneg δ
  have dS : |δ| ≤ S := by rw [abs_le]; constructor <;> linarith only [hδ, hS, bx, ax, ap]
  have Sa : val a ≤ 2 * S := by linarith only [hS, bx, ax]
  have S4 : 4 ≤ S := by linarith only [Sa, a8]
  have t4 : (1 : ℝ) / 2 ^ 430 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t8 : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have l149 : (1 : ℝ) / 2 ^ 149 ≤ 8 := by rw [div_le_iff₀ (by positivity)]; norm_num
  have hd : |δ| ≤ 2 ^ 129 := by rw [abs_le]; norm_num at a1 b1 ⊢; constructor <;> linarith only [hδ, bx2, bx, ax, ax0, a1, b1, ap]
  have sa : S ≤ |δ| + 2 * val a := by linarith only [hδ, hS, ax0, le_abs_self δ]
  obtain ⟨f1, e1⟩ := sumF_near fa fb (l149.trans a8) a1 (l149.trans b8) b1 fD (hD.trans (by norm_num at t4 ⊢; linarith only [t4, sa, a8, d0])) hd
  rw [id] at e1
  have e1' : |val (sumF a b D) - S| ≤ 1 / 2 ^ 40 * S := e1.trans (by norm_num at t8 ⊢; linarith only [t8, Sa, dS, S4])
  have hD' : |val D - δ| ≤ 1 / 2 ^ 40 * S := hD.trans (by norm_num at t4 ⊢; linarith only [t4, dS, S4, d0])
  obtain ⟨fd, vd⟩ := absD_val fD
  have D1 := abs_sub_abs_le_abs_sub (val D) δ
  have D2 := abs_sub_abs_le_abs_sub δ (val D)
  rw [abs_sub_comm] at D2
  have D0 := abs_nonneg (val D)
  have SL : S ≤ 2 ^ 130 := by norm_num at a1 b1 ⊢; linarith only [hS, bx2, ax0, a1, b1]
  have L : (2 : ℝ) ^ 140 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f2, -, e2⟩ := op_mul n49.1 fd (by
    rw [n49.2, vd, abs_of_nonneg (by positivity)]; refine le_trans ?_ L; norm_num at SL D1 hD' ⊢; linarith only [SL, D1, hD', dS])
  rw [n49.2, vd, abs_of_nonneg (by positivity : 0 ≤ 49 / 16 * |val D|)] at e2
  have e2 := abs_le.1 e2
  have e1' := abs_le.1 e1'
  have hg : gM a b D = decide ((d64 0x4008800000000000) * (absD D) < sumF a b D) := by
    unfold gM; rw [(g8_iff fa).2 a8, (g8_iff fb).2 b8]; simp only [ite_true]
  rw [hg]
  constructor
  · intro h
    have h := (lt_iff f2 f1).1 (of_decide_eq_true h)
    norm_num at e1' e2 hD' t10; linarith only [h, e1'.2, e2.1, hD', D2, t10, S4, D0]
  · intro h
    have h := not_lt.1 (fun k => of_decide_eq_false h ((lt_iff f2 f1).2 k))
    norm_num at e1' e2 hD' t10; linarith only [h, e1'.1, e2.2, hD', D1, t10, S4, D0]

/-- **The density.** -/
theorem dens_ok (f : Bool) {a b z : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fz : Fin64 z) (a0 : 1 / 2 ^ 149 ≤ val a) (a1 : val a ≤ 2 ^ 128) (b0 : 1 / 2 ^ 149 ≤ val b)
    (b1 : val b ≤ 2 ^ 128) (z0 : 1 / 2 ^ 1000 ≤ val z) (z1 : val z ≤ 1 / 2) (hS : 305 / 100 * |(val a + val b) * val z - val a| ≤ val b * val z + val a * (1 - val z) → val b * val z + val a * (1 - val z) ≤ 2 ^ 102) :
    ∃ κ s g E, densT f a b z = (g, E, ()) ∧ Bd 546 482 κ ∧ κ ≤ 2 ^ 151 ∧ dn (val a) (val b) (val z) = κ * Real.exp s ∧ s ≤ 50 ∧ Fin64 g ∧ |val g - κ| ≤ 1 / 2 ^ 31 * κ ∧
      Fin64 E ∧ |val E - s| ≤ (27200 * (50 - s) + 400000) / 2 ^ 52 := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < val b := lt_of_lt_of_le (by positivity) b0
  have zp : 0 < val z := lt_of_lt_of_le (by positivity) z0
  have y0 : 0 < 1 - val z := by linarith only [z1]
  obtain ⟨F, r8⟩ := flg_ok fa fb a0 a1 b0 b1
  obtain ⟨fr, vr, er⟩ := sum_near fa fb a0 a1 b0 b1
  have rp : 0 < val a + val b := by positivity
  have PA : PaIn (g8 a) (g8 b) (gR a b) a b (a + b) (val a) (val b) := ⟨⟨fa, rfl⟩, ⟨fb, rfl⟩, ⟨fr, (abs_of_pos rp).le, er.trans (by push_cast; linarith only [rp])⟩, a0, a1, b0, b1, F, r8⟩
  obtain ⟨n1, c1⟩ := gF_near PA
  obtain ⟨n2, c2⟩ := rF_near PA
  have n3 := n2.mul n1 ((c2.mul c1).mid (by norm_num) (by norm_num)) (by norm_num)
  have c3 := c1.mul c2
  have up := size_up ap bp zp (by linarith only [z1]) F
  obtain ⟨fD, hD⟩ := dd_ok f fa fb fz (le_trans (by norm_num) a0) a1 (le_trans (by norm_num) b0) b1 zp z1
  rw [densT_eq]
  generalize ddT f a b z = D at *
  have S0 := mul_pos bp zp
  have S1 := mul_pos ap y0
  have dS : |(val a + val b) * val z - val a| ≤ val b * val z + val a * (1 - val z) := by rw [abs_le]; constructor <;> linarith only [S0, S1]
  have N0 : 0 ≤ 50 - BetaincReg.sE (g8 a) (g8 b) (gR a b) (val a) (val b) (val z) := by linarith only [up]
  have hN : -(50 - BetaincReg.sE (g8 a) (g8 b) (gR a b) (val a) (val b) (val z)) ≤ BetaincReg.sE (g8 a) (g8 b) (gR a b) (val a) (val b) (val z) := by linarith only []
  refine ⟨kD (g8 a) (g8 b) (gR a b) (val a) (val b), BetaincReg.sE (g8 a) (g8 b) (gR a b) (val a) (val b) (val z), _, _, rfl, c3, (kD_up F ap bp).trans (by norm_num at a1 ⊢; linarith only [a1]), dn_kD F ap bp zp (by linarith only [z1]), up, n3.1, ?_, ?_⟩
  · have := n3.2.2
    rw [mul_comm √_] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num) c3.pos.le)
  by_cases hm : gM a b D = true
  · rw [ite_eq_left hm]
    have h2 : g8 a = true ∧ g8 b = true := by
      unfold gM at hm
      cases h1 : g8 a <;> cases h2 : g8 b <;> rw [h1, h2] at hm <;> first | (simp at hm; done) | simp
    have a8 := (g8_iff fa).1 h2.1
    have b8 := (g8_iff fb).1 h2.2
    have k := (gM_ok fa fb a8 a1 b8 b1 zp z1 fD hD).1 hm
    have e := F.ce h2.1
    rw [h2.1, h2.2, e] at hN ⊢
    exact mid_near ⟨fa, rfl⟩ ⟨fb, rfl⟩ a8 a1 b8 b1 zp z1 fD hD (by linarith only [abs_nonneg ((val a + val b) * val z - val a)]) k (hS k) hN
  rw [ite_eq_right hm]
  have hm := Bool.eq_false_iff.2 hm
  have S16 : val b * val z + val a * (1 - val z) ≤ 307 / 100 * |(val a + val b) * val z - val a| + 16 := by
    have d1 := le_abs_self ((val a + val b) * val z - val a)
    have d2 := neg_abs_le ((val a + val b) * val z - val a)
    have d0 := abs_nonneg ((val a + val b) * val z - val a)
    have i1 := mul_pos ap zp
    have i2 := mul_le_mul_of_nonneg_left z1 bp.le
    by_cases h1 : 8 ≤ val a
    · by_cases h2 : 8 ≤ val b
      · linarith only [(gM_ok fa fb h1 a1 h2 b1 zp z1 fD hD).2 hm]
      · linarith only [not_le.1 h2, d2, i2, d0]
    · linarith only [not_le.1 h1, d1, i1, d0]
  have hεb : 1001 / 1000 / 2 ^ 53 * |(val a + val b) * val z - val a| + 1 / 2 ^ 102 * (val b * val z + val a * (1 - val z)) + 1 / 2 ^ 430 ≤
      1 / 2 ^ 52 * |(val a + val b) * val z - val a| + 1 / 2 ^ 90 := by
    have t4 : (1 : ℝ) / 2 ^ 430 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at t4 ⊢; linarith only [S16, t4, abs_nonneg ((val a + val b) * val z - val a)]
  -- the arguments of the logarithms
  have z5 : 1 / 2 ^ 1005 ≤ val z := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) z0
  have hR : Fin64 (oR a b) ∧ |val (oR a b) - oz (gR a b) (val a + val b)| ≤ 1 / 2 ^ 53 * (1001 / 1000) * oz (gR a b) (val a + val b) ∧
      1 ≤ oz (gR a b) (val a + val b) ∧ oz (gR a b) (val a + val b) ≤ 2 ^ 130 := by
    unfold oR oz
    cases hg : gR a b with
    | true => simp only [ite_true]; exact ⟨fr, er, by linarith only [F.e1 hg], by norm_num at a1 b1 ⊢; linarith only [a1, b1]⟩
    | false =>
      obtain ⟨o1, o2⟩ := cN_spec (n := 1) (by norm_num)
      simp only [Bool.false_eq_true, ite_false]; exact ⟨o1, by rw [o2, Nat.cast_one, sub_self, abs_zero]; positivity, le_rfl, by norm_num⟩
  obtain ⟨fR, eR, R1, R2⟩ := hR
  have hE : ∀ {A : Binary64}, Fin64 A → (g8 A = true → gR a b = true) → val A ≤ val a + val b → Fin64 (if g8 A = true then A else cN 1) ∧ val (if g8 A = true then A else cN 1) = oz (g8 A) (val A) ∧
      1 ≤ oz (g8 A) (val A) ∧ oz (g8 A) (val A) ≤ oz (gR a b) (val a + val b) := fun {A} fA h h' => by
    cases hg : g8 A with
    | true => rw [h hg]; unfold oz; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; exact ⟨fA, rfl, by linarith only [(g8_iff fA).1 hg], h'⟩
    | false =>
      obtain ⟨o1, o2⟩ := cN_spec (n := 1) (by norm_num)
      rw [show oz false (val A) = 1 by simp [oz]]
      simp only [Bool.false_eq_true, ite_false]; exact ⟨o1, by rw [o2, Nat.cast_one], le_rfl, R1⟩
  obtain ⟨u1, u2, u3, u4⟩ := hE fa F.ce (by linarith only [bp])
  obtain ⟨v1, v2, v3, v4⟩ := hE fb F.de (by linarith only [ap])
  obtain ⟨X1, X2, -, -⟩ := arg_near fz fR ⟨u1, u2⟩ z5 (by linarith only [z1]) (by rw [sub_self, abs_zero]; positivity) eR R1 R2 u3 u4
  obtain ⟨o1, o2⟩ := one_num
  obtain ⟨y1, y2, y3, y4⟩ := t2s_any o1 (neg_fin fz) (by rw [o2, val_neg fz, abs_neg, abs_one, abs_of_pos zp]; constructor <;> linarith only [z1, show (1 : ℝ) ≤ 2 ^ 900 from one_le_pow₀ (by norm_num)])
  have eY : |val (t2s (d64 0x3ff0000000000000) (-z)).1 - (1 - val z)| ≤ 1 / 2 ^ 53 * (1001 / 1000) * (1 - val z) := by
    rw [o2, val_neg fz] at y3 y4
    rw [show val (t2s (d64 0x3ff0000000000000) (-z)).1 - (1 - val z) = -val (t2s (d64 0x3ff0000000000000) (-z)).2 by linarith only [y3], abs_neg]
    rw [abs_of_pos (by linarith only [z1] : 0 < 1 + -val z)] at y4
    have t10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at t10 y4 ⊢; linarith only [t10, y4, z1]
  generalize (t2s (d64 0x3ff0000000000000) (-z)).1 = Y at *
  have y5 : 1 / 2 ^ 1005 ≤ 1 - val z := le_trans (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 1005))) (by norm_num)) (by linarith only [z1] : (1 / 2 : ℝ) ≤ 1 - val z)
  obtain ⟨Y1, Y2, Y3, Y4⟩ := arg_near y1 fR ⟨v1, v2⟩ y5 (by linarith only [zp]) eY eR R1 R2 v3 v4
  obtain ⟨W, hW, w1⟩ : ∃ W, (Nr 5 W (hzz (g8 b) (gR a b) (val b) (val a + val b) (1 - val z)) ∧ Bd 1005 390 (hzz (g8 b) (gR a b) (val b) (val a + val b) (1 - val z))) ∧
      ∀ g e, expE g (g8 a) (g8 b) e a b ((z * oR a b) / (if g8 a = true then a else cN 1)) (Y * oR a b) D =
        expE g (g8 a) (g8 b) e a b ((z * oR a b) / (if g8 a = true then a else cN 1)) W D := by
    cases hg : g8 b with
    | true => rw [hg] at Y1 Y2; exact ⟨_, ⟨Y1, Y2⟩, fun g e => rfl⟩
    | false => exact ⟨_, ⟨by unfold hzz; rw [show oz false (val b) = 1 by simp [oz], div_one]; exact Y3, by unfold hzz; rw [show oz false (val b) = 1 by simp [oz], div_one]; exact Y4⟩, fun g e => rfl⟩
  rw [w1]
  have qq : g8 a = true → Fin64 (D * (cN 1 / a)) := fun hg => by
    have a8 := (g8_iff fa).1 hg
    refine (quot_near a8 (inv_num ⟨fa, rfl⟩ a0) (δ := val D) ⟨fD, by rw [sub_self, abs_zero]; positivity⟩ ?_).1
    have := abs_sub_abs_le_abs_sub (val D) ((val a + val b) * val z - val a)
    have t4 : (1 : ℝ) / 2 ^ 430 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have sb := mul_le_mul_of_nonneg_left z1 bp.le
    have sa := mul_pos ap zp
    norm_num at hD a1 b1 t4 ⊢; linarith only [this, hD, dS, a1, b1, sa, sb, t4, abs_nonneg ((val a + val b) * val z - val a)]
  refine expE_near ⟨fa, rfl⟩ ⟨fb, rfl⟩ a0 a1 b0 b1 zp z1 fD hD hεb F (fun h => (gM_ok fa fb h.1 a1 h.2 b1 zp z1 fD hD).2 hm) ⟨X1, X2⟩ hW (fun hg => ?_) (fun hg hc => ?_) N0 hN
  · unfold gQ at hg
    have hc : g8 a = true := by
      by_contra h; rw [ite_eq_right h] at hg; exact absurd hg (by decide)
    refine ⟨hc, ?_⟩
    by_contra h
    rw [ite_eq_left hc, decide_eq_true ((lt_iff (qq hc) nh.1).2 (by rw [nh.2]; exact not_le.1 h))] at hg
    exact absurd hg (by decide)
  · unfold gQ at hg
    by_contra h
    rw [ite_eq_left hc, decide_eq_false (fun k => h (by have := (lt_iff (qq hc) nh.1).1 k; rw [nh.2] at this; exact this.le))] at hg
    exact absurd hg (by decide)

end Mathri.Special.BetaincInv.F64
