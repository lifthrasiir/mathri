/-
**The kernel for `a, b ≥ 8`** (`k2_ok`): `D = (a + b)·x - a` says on which side of the mean `x` is; the low side (`lowK`) gives `I` or `1 - I`.
Parameters above `2^600` are scaled by `2^-400`.
-/
module

public import Mathri.Special.BetaincReg.F64.Side
public import Mathri.Special.BetaincReg.F64.Low5
public import Mathri.Special.BetaincReg.F64.Dif
import Mathri.Special.BetaincReg.F64.ScaleP
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.F64.EndsX
import Mathri.F64.Exact
import Mathri.Special.F64.EllMain
import Mathri.Special.F64.RootScale
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- One of two powers of 2. -/
def k2p (t : Bool) (w : BitVec 64) : Binary64 := if t then d64 w.toNat else d64 0x3ff0000000000000

def k2Big (a b : Binary64) : Bool := decide (d64 0x6570000000000000 < if b < a then a else b)

/-- `D`, scaled by `2^-140` for large parameters. -/
def k2D (β : Bool) (a b x : Binary64) (t : Bool) : Pair :=
  let xg := x * k2p t 0x5030000000000000
  let ae := a * k2p t 0x26f0000000000000
  dfD β ae (b * k2p t 0x26f0000000000000) (if xg < d64 0x0cb0000000000000 then d64 0x0cb0000000000000 else xg) (ae * k2p t 0x5030000000000000)

/-- `d ≤ 0`, at least `-2^460`, and unscaled. -/
def k2E (d : Pair) (t : Bool) : Pair :=
  pSc (if d.1 < d64 0xdcb0000000000000 then (d64 0xdcb0000000000000, d64 0) else d) (k2p t 0x48b0000000000000)

/-- The low side for `I` or, with `cm`, for `1 - I`. -/
noncomputable def k2L (β : Bool) (a b x : Binary64) (y : Pair) (t cm : Bool) (d : Pair) : KR :=
  let r := lowK β (if cm then b else a) (if cm then a else b) (k2p t 0x26f0000000000000) (k2p t 0x58f0000000000000) (k2p t 0x4c70000000000000)
    (k2p t 0x3370000000000000) (if cm then y else (x, d64 0)) (if cm then (x, d64 0) else y) (k2E (if cm then pNeg d else d) t)
  (r.1.1, r.1.2, r.2, cm)

noncomputable def K2 (β : Bool) (a b x : Binary64) (y : Pair) : KR :=
  k2L β a b x y (k2Big a b) (decide (d64 0 < (k2D β a b x (k2Big a b)).1)) (k2D β a b x (k2Big a b))

/-- The scales. -/
structure K2S (t : Bool) (s : ℝ) (m : ℕ) : Prop where
  hs : s = 1 / 2 ^ (2 * m)
  fe : Fin64 (k2p t 0x26f0000000000000)
  ve : val (k2p t 0x26f0000000000000) = s
  ff : Fin64 (k2p t 0x58f0000000000000)
  vf : val (k2p t 0x58f0000000000000) = 2 ^ (2 * m)
  f1 : Fin64 (k2p t 0x4c70000000000000)
  v1 : val (k2p t 0x4c70000000000000) = 2 ^ m
  g1 : Fin64 (k2p t 0x3370000000000000)
  w1 : val (k2p t 0x3370000000000000) = 1 / 2 ^ m
  fg : Fin64 (k2p t 0x5030000000000000)
  fp : Fin64 (k2p t 0x48b0000000000000)
  hm : t = false ∧ m = 0 ∧ val (k2p t 0x5030000000000000) = 1 ∧ val (k2p t 0x48b0000000000000) = 1 ∨
    t = true ∧ m = 200 ∧ val (k2p t 0x5030000000000000) = 2 ^ 260 ∧ val (k2p t 0x48b0000000000000) = 2 ^ 140

theorem k2s (t : Bool) : ∃ s m, K2S t s m := by
  cases t with
  | false =>
    obtain ⟨f, v⟩ := d64_one
    exact ⟨1, 0, by norm_num, f, v, f, v.trans (by norm_num), f, v.trans (by norm_num), f, v.trans (by norm_num), f, f, .inl ⟨rfl, rfl, v, v⟩⟩
  | true =>
    have k : ∀ {w : ℕ} {q : ℚ} {z : ℝ}, decodes w q = true → (q : ℝ) = z → Fin64 (d64 w) ∧ val (d64 w) = z := fun h e => ⟨(of_decodes h).1, (of_decodes h).2.trans e⟩
    obtain ⟨a1, a2⟩ := k (w := 0x26f0000000000000) (q := 1 / 2 ^ 400) (z := 1 / 2 ^ (2 * 200)) (by decide +kernel) (by norm_num)
    obtain ⟨b1, b2⟩ := k (w := 0x58f0000000000000) (q := 2 ^ 400) (z := 2 ^ (2 * 200)) (by decide +kernel) (by norm_num)
    obtain ⟨c1, c2⟩ := k (w := 0x4c70000000000000) (q := 2 ^ 200) (z := 2 ^ 200) (by decide +kernel) (by norm_num)
    obtain ⟨d1, d2⟩ := k (w := 0x3370000000000000) (q := 1 / 2 ^ 200) (z := 1 / 2 ^ 200) (by decide +kernel) (by norm_num)
    obtain ⟨e1, e2⟩ := k (w := 0x5030000000000000) (q := 2 ^ 260) (z := 2 ^ 260) (by decide +kernel) (by norm_num)
    obtain ⟨g1, g2⟩ := k (w := 0x48b0000000000000) (q := 2 ^ 140) (z := 2 ^ 140) (by decide +kernel) (by norm_num)
    exact ⟨1 / 2 ^ (2 * 200), 200, rfl, a1, a2, b1, b2, c1, c2, d1, d2, e1, g1, .inr ⟨rfl, rfl, e2, g2⟩⟩

variable {t : Bool} {s : ℝ} {m : ℕ}

/-- **`D`**, scaled. -/
theorem k2D_ok (β : Bool) (S : K2S t s m) {a b x : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (a0 : 8 ≤ val a) (b0 : 8 ≤ val b)
    (x0 : 1 / 2 ^ 1074 ≤ val x) (x1 : val x ≤ 1) (h0 : t = false → val a ≤ 2 ^ 600 ∧ val b ≤ 2 ^ 600) (h1 : t = true → 2 ^ 600 ≤ val a + val b) :
    ∃ T, Da (1 / 2 ^ 100 * |T| + 1 / 2 ^ 248) (k2D β a b x t) T ∧ Nm (k2D β a b x t) ∧
      |T * val (k2p t 0x48b0000000000000) - ((val a + val b) * val x - val a)| * 2 + val (k2p t 0x48b0000000000000) / 2 ^ 248 ≤ 1 / 2 ^ 108 := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have ma := val_le_1024 fa
  have mb := val_le_1024 fb
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x0cb0000000000000) (q := 1 / 2 ^ 820) (by decide +kernel)
  have v8 : val (d64 0x0cb0000000000000) = 1 / 2 ^ 820 := by have q : val (d64 0x0cb0000000000000) = _ := v8; rw [q]; push_cast; rfl
  -- a parameter by a power of 2
  have up : ∀ {z c : Binary64} {k : ℕ}, Fin64 z → Fin64 c → val c = 2 ^ k → 0 ≤ val z → val z * 2 ^ k ≤ 2 ^ 1000 → Fin64 (z * c) ∧ val (z * c) = val z * 2 ^ k :=
    fun {z c k} fz fc vc z0 z1 => by
      obtain ⟨g1, g2⟩ := Mathri.Special.RootFaithful.scale_exact fz fc (m := (k : ℤ)) (by rw [vc, zpow_natCast])
        (Mathri.Special.RootFaithful.onGrid_scale_up (onGrid_val fz) (by positivity)) (by rw [zpow_natCast, abs_of_nonneg (by positivity)]; exact_mod_cast z1)
      exact ⟨g1, by rw [g2, zpow_natCast]⟩
  have dn : ∀ {z : Binary64}, Fin64 z → 8 ≤ val z → val z ≤ 2 ^ 1024 → t = true → Fin64 (z * k2p t 0x26f0000000000000) ∧
      val (z * k2p t 0x26f0000000000000) = val z * (1 / 2 ^ 400) :=
    fun {z} fz z0 z1 ht => by
      have ve : val (k2p t 0x26f0000000000000) = 1 / 2 ^ 400 := by
        rcases S.hm with q | q
        · rw [q.1] at ht; exact absurd ht (by decide)
        · rw [S.ve, S.hs, q.2.1]
      obtain ⟨f, v, -⟩ := op_mul fz S.fe (by
        rw [ve, abs_of_pos (by positivity)]; exact (mul_le_mul_of_nonneg_right z1 (by positivity)).trans (by norm_num))
      refine ⟨f, ?_⟩
      rw [v, ve]
      refine roundAt_of_onGrid ?_
      have e1 : val z * (1 / 2 ^ 400) = val z * 2 ^ (-(400 : ℤ)) := by rw [zpow_neg]; norm_num
      rw [e1]
      refine Mathri.Special.RootFaithful.onGrid_scale_down (k := 3) (onGrid_val fz) ?_ (by norm_num)
      rw [abs_of_pos (by linarith only [z0])]
      exact le_trans (by norm_num) z0
  unfold k2D
  rcases S.hm with ⟨rfl, rfl, vg, vp⟩ | ⟨rfl, rfl, vg, vp⟩
  · obtain ⟨a1, b1⟩ := h0 rfl
    have one : ∀ {z c : Binary64}, Fin64 z → Fin64 c → val c = 1 → 0 ≤ val z → val z ≤ 2 ^ 1000 → Fin64 (z * c) ∧ val (z * c) = val z := fun {z c} fz fc vc z0 z1 => by
      have := up (k := 0) fz fc (by rw [vc, pow_zero]) z0 (by rwa [pow_zero, mul_one])
      rwa [pow_zero, mul_one] at this
    have ve := S.ve
    rw [S.hs] at ve
    have ve : val (k2p false 0x26f0000000000000) = 1 := by rw [ve]; norm_num
    have e600 : (2 : ℝ) ^ 600 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have e624 : (2 : ℝ) ^ 600 ≤ 2 ^ 624 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    obtain ⟨g1, w1⟩ := one fa S.fe ve (by linarith only [a0]) (a1.trans e600)
    obtain ⟨g2, w2⟩ := one fb S.fe ve (by linarith only [b0]) (b1.trans e600)
    obtain ⟨g3, w3⟩ := one g1 S.fg vg (by rw [w1]; linarith only [a0]) (by rw [w1]; exact a1.trans e600)
    obtain ⟨g4, w4⟩ := one fx S.fg vg xp.le (x1.trans (one_le_pow₀ (by norm_num)))
    rw [w1] at w3
    rw [vp]
    have key : ∀ {z : Binary64}, Fin64 z → 1 / 2 ^ 820 ≤ val z → val z ≤ 1 → |val z - val x| ≤ 1 / 2 ^ 820 →
        ∃ T, Da (1 / 2 ^ 100 * |T| + 1 / 2 ^ 248) (dfD β (a * k2p false 0x26f0000000000000) (b * k2p false 0x26f0000000000000) z
          (a * k2p false 0x26f0000000000000 * k2p false 0x5030000000000000)) T ∧ Nm (dfD β (a * k2p false 0x26f0000000000000) (b * k2p false 0x26f0000000000000) z
          (a * k2p false 0x26f0000000000000 * k2p false 0x5030000000000000)) ∧
          |T * 1 - ((val a + val b) * val x - val a)| * 2 + 1 / 2 ^ 248 ≤ 1 / 2 ^ 108 := fun {z} fz z0 z1 hz => by
      have r := dfD_spec β g1 g2 fz g3 (by rw [w1]; linarith only [a0]) (by rw [w1]; exact a1.trans e624) (by rw [w2]; linarith only [b0])
          (by rw [w2]; exact b1.trans e624)
        (by rw [w1, w2]; linarith only [a0, b0]) z0 (z1.trans (one_le_pow₀ (by norm_num))) (by rw [w3]; exact le_trans (by norm_num) a0)
            (by rw [w3]; exact a1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      refine ⟨_, r.1, r.2, ?_⟩
      rw [w1, w2, w3, mul_one, show (val a + val b) * val z - val a - ((val a + val b) * val x - val a) = (val a + val b) * (val z - val x) by ring, abs_mul,
        abs_of_pos (by linarith only [a0, b0] : 0 < val a + val b)]
      have := mul_le_mul (add_le_add a1 b1) hz (abs_nonneg _) (by positivity)
      refine (add_le_add_left (mul_le_mul_of_nonneg_right this (by norm_num)) _).trans (by norm_num)
    dsimp only
    split_ifs with q <;> rw [lt_iff g4 f8, w4, v8] at q
    · refine key f8 (le_of_eq v8.symm) (by rw [v8]; exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) ?_
      rw [v8, abs_of_pos (sub_pos.2 q)]; linarith only [xp]
    · exact key g4 (by rw [w4]; exact not_lt.1 q) (by rw [w4]; exact x1) (by rw [w4, sub_self, abs_zero]; positivity)
  · have ab := h1 rfl
    obtain ⟨g1, w1⟩ := dn fa a0 ma rfl
    obtain ⟨g2, w2⟩ := dn fb b0 mb rfl
    have a624 : val a * (1 / 2 ^ 400) ≤ 2 ^ 624 := (mul_le_mul_of_nonneg_right ma (by positivity)).trans (by norm_num)
    have b624 : val b * (1 / 2 ^ 400) ≤ 2 ^ 624 := (mul_le_mul_of_nonneg_right mb (by positivity)).trans (by norm_num)
    have a624' : val a * (1 / 2 ^ 400) * 2 ^ 260 ≤ 2 ^ 884 := (mul_le_mul_of_nonneg_right a624 (by positivity)).trans (by norm_num)
    obtain ⟨g3, w3⟩ := up g1 S.fg vg (by rw [w1]; positivity) (by rw [w1]; exact a624'.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have x2 : val x * 2 ^ 260 ≤ 2 ^ 260 := mul_le_of_le_one_left (by positivity) x1
    obtain ⟨g4, w4⟩ := up fx S.fg vg xp.le (x2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [w1] at w3
    have x3 : 1 / 2 ^ 820 ≤ val x * 2 ^ 260 := le_trans (by norm_num) (mul_le_mul_of_nonneg_right x0 (by positivity))
    dsimp only
    rw [ite_eq_right (by rw [lt_iff g4 f8, w4, v8, not_lt]; exact x3)]
    have r := dfD_spec β g1 g2 g4 g3 (by rw [w1]; positivity) (by rw [w1]; exact a624) (by rw [w2]; positivity) (by rw [w2]; exact b624)
      (by rw [w1, w2, ← add_mul]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right ab (by positivity))) (by rw [w4]; exact x3) (by rw [w4]; exact x2)
      (by rw [w3]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400))
          (by positivity : (0 : ℝ) ≤ 2 ^ 260)))
      (by rw [w3]; exact a624'.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    refine ⟨_, r.1, r.2, ?_⟩
    have e : ((val a * (1 / 2 ^ 400) + val b * (1 / 2 ^ 400)) * (val x * 2 ^ 260) - val a * (1 / 2 ^ 400) * 2 ^ 260) * 2 ^ 140 = (val a + val b) * val x - val a := by
      have : (1 : ℝ) / 2 ^ 400 * 2 ^ 260 * 2 ^ 140 = 1 := by norm_num
      linear_combination ((val a + val b) * val x - val a) * this
    rw [vp, w1, w2, w3, w4, e, sub_self, abs_zero]; norm_num

/-- **`d`** as the low side takes it. -/
theorem k2E_ok (S : K2S t s m) {d : Pair} {T D A : ℝ} (h : Da (1 / 2 ^ 100 * |T| + 1 / 2 ^ 248) d T) (n : Nm d) (neg : val d.1 ≤ 0)
    (hT : |T * val (k2p t 0x48b0000000000000) - D| * 2 + val (k2p t 0x48b0000000000000) / 2 ^ 248 ≤ 1 / 2 ^ 108)
    (h0 : t = false → A ≤ 2 ^ 600) (h1 : A ≤ 2 ^ 1024) :
    Fin64 (k2E d t).1 ∧ val (k2E d t).1 ≤ 0 ∧ -val (k2E d t).1 ≤ 2 ^ 460 * 2 ^ m ∧ -val (k2E d t).1 ≤ (1 + 1 / 2 ^ 30) * -D + 1 / 2 ^ 30 ∧
      ((∃ D0, Dw 0 (k2E d t) D0 ∧ Nm (k2E d t) ∧ |D0 - D| ≤ 1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) ∨ 2 ^ 100 * A ≤ (-val (k2E d t).1) ^ 2) := by
  obtain ⟨j, vj, j1, jA⟩ : ∃ j : ℕ, val (k2p t 0x48b0000000000000) = 2 ^ j ∧ j ≤ m ∧ (2 : ℝ) ^ 100 * A ≤ (2 ^ 460 * 2 ^ j) ^ 2 ∧ j ≤ 140 := by
    rcases S.hm with ⟨g1, g2, -, g3⟩ | ⟨g1, g2, -, g3⟩
    · refine ⟨0, by rw [g3, pow_zero], by omega, ?_, by norm_num⟩
      have := h0 g1; norm_num at this ⊢; linarith only [this]
    · refine ⟨140, g3, by omega, ?_, le_rfl⟩
      norm_num at h1 ⊢; linarith only [h1]
  obtain ⟨jA, j2⟩ := jA
  rw [vj] at hT
  have J0 : (0 : ℝ) < 2 ^ j := by positivity
  have J1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have J2 : (2 : ℝ) ^ j ≤ 2 ^ 140 := pow_le_pow_right₀ (by norm_num) j2
  have J3 : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) j1
  obtain ⟨fc, vc⟩ := of_decodes (w := 0xdcb0000000000000) (q := -2 ^ 460) (by decide +kernel)
  have vc : val (d64 0xdcb0000000000000) = -2 ^ 460 := by have q : val (d64 0xdcb0000000000000) = _ := vc; rw [q]; push_cast; rfl
  have n' : |val d.2| ≤ |val d.1| / 2 ^ 53 := n
  have al : |val d.1| = -val d.1 := abs_of_nonpos neg
  have Q0 : 0 ≤ -val d.1 * 2 ^ j := mul_nonneg (by linarith only [neg]) J0.le
  -- the pair times `2^j`
  have E : |(val d.1 + val d.2) * 2 ^ j - D| ≤ 1 / 2 ^ 100 * |D| + 1 / 2 ^ 108 := by
    have q := mul_le_mul_of_nonneg_right h.err J0.le
    rw [← abs_of_pos J0, ← abs_mul, abs_of_pos J0, sub_mul] at q
    have w := (abs_sub_le _ _ _).trans (add_le_add_left q |T * 2 ^ j - D|)
    have w2 := abs_sub_abs_le_abs_sub (T * 2 ^ j) D
    rw [abs_mul, abs_of_pos J0] at w2
    refine w.trans ?_
    rw [show (1 / 2 ^ 100 * |T| + 1 / 2 ^ 248) * 2 ^ j = 1 / 2 ^ 100 * (|T| * 2 ^ j) + 2 ^ j / 2 ^ 248 by ring]
    have := abs_nonneg (T * 2 ^ j - D)
    generalize |T * 2 ^ j - D| = δ at *
    generalize (2 : ℝ) ^ j / 2 ^ 248 = η at *
    norm_num at hT ⊢; linarith only [w2, hT, this]
  have E2 : |val d.1 * 2 ^ j - D| ≤ 1 / 2 ^ 53 * (-val d.1 * 2 ^ j) + (1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) := by
    have q := mul_le_mul_of_nonneg_right n' J0.le
    rw [al, ← abs_of_pos J0, ← abs_mul, abs_of_pos J0] at q
    have := (abs_sub _ _).trans (add_le_add E q)
    rw [show (val d.1 + val d.2) * 2 ^ j - D - val d.2 * 2 ^ j = val d.1 * 2 ^ j - D by ring] at this
    linarith only [this]
  have E3 : -val d.1 * 2 ^ j ≤ (1 + 1 / 2 ^ 30) * -D + 1 / 2 ^ 30 := by
    have q := abs_le.1 E2
    rcases le_total D 0 with g | g
    · rw [abs_of_nonpos g] at q
      norm_num at q ⊢; linarith only [q.1, g, Q0]
    · rw [abs_of_nonneg g] at q
      norm_num at q ⊢; linarith only [q.1, g, Q0]
  unfold k2E
  by_cases c : d.1 < d64 0xdcb0000000000000
  · rw [ite_eq_left c]
    rw [lt_iff h.fh fc, vc] at c
    obtain ⟨f, v⟩ := Mathri.Special.RootFaithful.scale_exact fc S.fp (m := (j : ℤ)) (by rw [vj, zpow_natCast])
      (Mathri.Special.RootFaithful.onGrid_scale_up (onGrid_val fc) (by positivity)) (by
        rw [vc, zpow_natCast, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos J0]
        have := (mul_le_mul_of_nonneg_left J2 (by positivity : (0 : ℝ) ≤ 2 ^ 460)).trans (by norm_num : (2 : ℝ) ^ 460 * 2 ^ 140 ≤ 2 ^ 1000)
        exact_mod_cast this)
    rw [zpow_natCast, vc] at v
    have v' : -val (d64 0xdcb0000000000000 * k2p t 0x48b0000000000000) = 2 ^ 460 * 2 ^ j := by rw [v]; ring
    have p : (0 : ℝ) < 2 ^ 460 * 2 ^ j := by positivity
    refine ⟨f, ?_, ?_, ?_, .inr ?_⟩
    · show val (d64 0xdcb0000000000000 * k2p t 0x48b0000000000000) ≤ 0; linarith only [v', p]
    · show -val (d64 0xdcb0000000000000 * k2p t 0x48b0000000000000) ≤ _; rw [v']; exact mul_le_mul_of_nonneg_left J3 (by positivity)
    · show -val (d64 0xdcb0000000000000 * k2p t 0x48b0000000000000) ≤ _; rw [v']
      exact (mul_le_mul_of_nonneg_right (by linarith only [c]) J0.le).trans E3
    · show _ ≤ (-val (d64 0xdcb0000000000000 * k2p t 0x48b0000000000000)) ^ 2; rw [v']; exact jA
  · rw [ite_eq_right c]
    rw [lt_iff h.fh fc, vc, not_lt] at c
    have Q1 : -val d.1 * 2 ^ j ≤ 2 ^ 460 * 2 ^ j := mul_le_mul_of_nonneg_right (by linarith only [c]) J0.le
    have hb : |val d.1| * 2 ^ j ≤ 2 ^ 1000 := by
      rw [al]; exact Q1.trans ((mul_le_mul_of_nonneg_left J2 (by positivity)).trans (by norm_num))
    obtain ⟨u1, u2⟩ := Da.up h.self S.fp vj hb
    obtain ⟨f, v⟩ := Mathri.Special.RootFaithful.scale_exact h.fh S.fp (m := (j : ℤ)) (by rw [vj, zpow_natCast])
      (Mathri.Special.RootFaithful.onGrid_scale_up (onGrid_val h.fh) (by positivity)) (by
        rw [zpow_natCast, abs_mul, abs_of_pos J0]; exact_mod_cast hb)
    rw [zpow_natCast] at v
    have v' : -val (d.1 * k2p t 0x48b0000000000000) = -val d.1 * 2 ^ j := by rw [v]; ring
    refine ⟨f, ?_, ?_, ?_, .inl ⟨_, Da.mono u1 (by rw [zero_div, zero_mul, zero_mul, zero_mul]), u2 n, E⟩⟩
    · show val (d.1 * k2p t 0x48b0000000000000) ≤ 0; linarith only [v', Q0]
    · show -val (d.1 * k2p t 0x48b0000000000000) ≤ _; rw [v']; exact Q1.trans (mul_le_mul_of_nonneg_left J3 (by positivity))
    · show -val (d.1 * k2p t 0x48b0000000000000) ≤ _; rw [v']; exact E3

/-- **The kernel for two parameters at least 8**: the smaller of `I` and `1 - I`, but for a few values of about 1/2. -/
theorem k2_low (β : Bool) (a b x : Binary64) (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (a0 : 8 ≤ val a) (b0 : 8 ≤ val b) (x0 : 0 < val x) (x1 : val x < 1) :
    LowRes (((K2 β a b x (t2s (d64 0x3ff0000000000000) (-x))).1, (K2 β a b x (t2s (d64 0x3ff0000000000000) (-x))).2.1), (K2 β a b x (t2s (d64 0x3ff0000000000000) (-x))).2.2.1)
      (if (K2 β a b x (t2s (d64 0x3ff0000000000000) (-x))).2.2.2 = true then 1 - betainc (val a) (val b) (val x) else betainc (val a) (val b) (val x)) := by
  have ap : 0 < val a := by linarith only [a0]
  have bp : 0 < val b := by linarith only [b0]
  have xl : 1 / 2 ^ 1074 ≤ val x := by
    have g := abs_ge_of_grid (onGrid_val fx) x0.ne'
    rwa [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div, abs_of_pos x0] at g
  have yl : 1 / 2 ^ 1074 ≤ 1 - val x := by
    have := lt_one_le fx (by rw [abs_of_pos x0]; exact x1)
    rw [abs_of_pos x0] at this
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 53)]
  -- `1 - x`
  have hY : Dw 0 (t2s (d64 0x3ff0000000000000) (-x)) (1 - val x) ∧ Nm (t2s (d64 0x3ff0000000000000) (-x)) := by
    have fn := neg_fin fx
    have q : (1 : ℝ) ≤ 2 ^ 899 := one_le_pow₀ (by norm_num)
    obtain ⟨g1, g2, ts⟩ := t2s_x d64_one.1 fn (by rw [d64_one.2, abs_one]; exact q) (by rw [val_neg fx, abs_neg, abs_of_pos x0]; exact x1.le.trans q)
    have s := ts.sum
    rw [d64_one.2, val_neg fx, ← sub_eq_add_neg] at s
    exact ⟨⟨g1, g2, ts.err.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)), by rw [s, sub_self, abs_zero]; positivity⟩, ts.err⟩
  have hX := Dw.single fx d64_zero.1 d64_zero.2
  generalize t2s (d64 0x3ff0000000000000) (-x) = y at *
  -- the scale
  obtain ⟨f6, v6⟩ := of_decodes (w := 0x6570000000000000) (q := 2 ^ 600) (by decide +kernel)
  have v6 : val (d64 0x6570000000000000) = 2 ^ 600 := by have q : val (d64 0x6570000000000000) = _ := v6; rw [q]; push_cast; rfl
  have hbig : (k2Big a b = false → val a ≤ 2 ^ 600 ∧ val b ≤ 2 ^ 600) ∧ (k2Big a b = true → 2 ^ 600 ≤ val a + val b) := by
    unfold k2Big
    rw [decide_eq_false_iff_not, decide_eq_true_eq]
    split_ifs with q <;> rw [lt_iff fb fa] at q
    · rw [lt_iff f6 fa, v6]; exact ⟨fun k => ⟨not_lt.1 k, q.le.trans (not_lt.1 k)⟩, fun k => by linarith only [k, bp]⟩
    · rw [lt_iff f6 fb, v6]; exact ⟨fun k => ⟨(not_lt.1 q).trans (not_lt.1 k), not_lt.1 k⟩, fun k => by linarith only [k, ap]⟩
  unfold K2
  generalize k2Big a b = t at *
  obtain ⟨s, m, S⟩ := k2s t
  obtain ⟨T, h1, h2, h3⟩ := k2D_ok β S fa fb fx a0 b0 xl x1.le hbig.1 hbig.2
  generalize k2D β a b x t = d at *
  have hm : m = 0 ∧ val a ≤ 2 ^ 600 ∧ val b ≤ 2 ^ 600 ∨ m = 200 ∧ 2 ^ 600 ≤ val a + val b := by
    rcases S.hm with ⟨q, q2, -⟩ | ⟨q, q2, -⟩
    · exact .inl ⟨q2, hbig.1 q⟩
    · exact .inr ⟨q2, hbig.2 q⟩
  have co := betainc_add_betainc ap bp x0.le x1.le
  by_cases c : d64 0 < d.1
  · -- above the mean
    rw [decide_eq_true c]
    show LowRes (((k2L β a b x y t true d).1, (k2L β a b x y t true d).2.1), (k2L β a b x y t true d).2.2.1) (1 - _)
    unfold k2L
    simp only [ite_true]
    rw [lt_iff d64_zero.1 h1.fh, d64_zero.2] at c
    have n1 : val (pNeg d).1 ≤ 0 := by show val (-d.1) ≤ 0; rw [val_neg h1.fh]; linarith only [c]
    obtain ⟨g1, g2, g3, g4, g5⟩ := k2E_ok S (D := (val b + val a) * (1 - val x) - val b) (A := val b) (by have := Da.neg h1; rwa [← abs_neg T] at this) (Nm.neg h1 h2) n1
      (by rwa [show -T * val (k2p t 0x48b0000000000000) - ((val b + val a) * (1 - val x) - val b) = -(T * val (k2p t 0x48b0000000000000) - ((val a + val b) * val x -
          val a)) by ring, abs_neg])
      (fun q => (hbig.1 q).2) (val_le_1024 fb)
    have L : LowPre b a (k2p t 0x26f0000000000000) (k2p t 0x4c70000000000000) y (x, d64 0) (k2E (pNeg d) t) s (1 - val x) ((val b + val a) * (1 - val x) - val b) m :=
      { fa := fb, fc := fa, a0 := b0, c0 := a0, hs := S.hs, hm := hm.imp (fun q => ⟨q.1, q.2.2, q.2.1⟩) (fun q => ⟨q.1, by rw [add_comm]; exact q.2⟩), fe := S.fe,
          ve := S.ve
        ff := S.f1, vf := S.v1, xl := yl, x1 := by linarith only [x0], hx := hY.1, nx := hY.2, hy := by rw [sub_sub_cancel]; exact hX.1, ny := hX.2, hD := rfl, neg := g2
        l1 := g3, l2 := g4, hd := g5, fd := g1 }
    have r := lowK_ok β L S.ff S.vf S.g1 S.w1
    rw [show betainc (val b) (val a) (1 - val x) = 1 - betainc (val a) (val b) (val x) by linarith only [co]] at r
    exact r
  · rw [decide_eq_false c]
    show LowRes (((k2L β a b x y t false d).1, (k2L β a b x y t false d).2.1), (k2L β a b x y t false d).2.2.1) _
    unfold k2L
    simp only [Bool.false_eq_true, ite_false]
    rw [lt_iff d64_zero.1 h1.fh, d64_zero.2, not_lt] at c
    obtain ⟨g1, g2, g3, g4, g5⟩ := k2E_ok S (A := val a) h1 h2 c h3 (fun q => (hbig.1 q).1) (val_le_1024 fa)
    have L : LowPre a b (k2p t 0x26f0000000000000) (k2p t 0x4c70000000000000) (x, d64 0) y (k2E d t) s (val x) ((val a + val b) * val x - val a) m :=
      { fa := fa, fc := fb, a0 := a0, c0 := b0, hs := S.hs, hm := hm, fe := S.fe, ve := S.ve
        ff := S.f1, vf := S.v1, xl := xl, x1 := x1, hx := hX.1, nx := hX.2, hy := hY.1, ny := hY.2, hD := rfl, neg := g2
        l1 := g3, l2 := g4, hd := g5, fd := g1 }
    exact lowK_ok β L S.ff S.vf S.g1 S.w1

/-- **The kernel for two parameters of at least 8.** -/
theorem k2_ok (β : Bool) : K2OK (K2 β) := by
  intro a b x fa fb fx a0 b0 x0 x1
  have r := k2_low β a b x fa fb fx a0 b0 x0 x1
  have V0 := betainc_nonneg (by linarith only [a0] : 0 < val a) (by linarith only [b0] : 0 < val b) x0.le x1.le
  generalize K2 β a b x (t2s (d64 0x3ff0000000000000) (-x)) = k at *
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := r
  cases c : k.2.2.2 with
  | true =>
    rw [c] at k8 k9 k10
    simp only [ite_true] at k8 k9 k10
    rw [sub_sub_cancel] at k10
    refine ⟨K, k1, k2, k3, k4, k5, k6, k7, fun q => absurd q (by simp), fun _ => ⟨by norm_num; linarith only [k8], k10.trans ?_, .inl (k10.trans ?_)⟩⟩ <;>
      norm_num <;> linarith only [k8]
  | false =>
    rw [c] at k8 k9 k10
    simp only [Bool.false_eq_true, ite_false] at k8 k9 k10
    refine ⟨K, k1, k2, k3, k4, k5, k6, k7, fun _ => k9.trans ?_, fun q => absurd q (by simp)⟩
    norm_num; linarith only [V0]

end Mathri.Special.BetaincReg.F64
