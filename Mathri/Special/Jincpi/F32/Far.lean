/-
The far path of the binary32 `jincpi`: `J_1(πa)` from `a = 31/4` on, by the amplitude and the phase of `j1f`
(`Mathri.Special.BesselJ.F32.far_core`) at `X = πa`. The reduction of `X` modulo π is that of `a` modulo 1, exact in the 64-bit
word `G`: `a + 1/4 = k + (G mod 2^63)/2^63`, `k` of the parity of `G >> 63` (`gV_ok`).
-/
module

public import Mathri.Special.Jincpi.F32.Fn
public import Mathri.Special.BesselJ.F32.FarSpec
public import Mathri.Special.Jincpi.F32.Dist
public import Mathri.F32.Word
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.Cvt
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Jincpi.F32

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Poly Mathri.Special.BesselJ Mathri.Special.BesselJ.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The word `G` for `b = n/2^21 < 2^31`. -/
theorem gV_toNat (md : Mode) {b : Binary64} (fb : Fin64 b) {n : ℕ} (hn : val b = n / 2 ^ 21) (hb : n < 2 ^ 46) :
    (gV md b).toNat = (n * 2 ^ 42 + 2 ^ 61) % 2 ^ 64 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := w31) (q := 2147483648) (by decide +kernel)
  push_cast at v1
  have hn' : (n : ℝ) ≤ 2 ^ 46 := by exact_mod_cast hb.le
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : val b + val (ExecFloat.Binary.ofNatBits w31 : Binary64) = ((n + 2 ^ 52 : ℕ) : ℤ) * (2 : ℝ) ^ (-21 : ℤ) := by
    rw [hn, v1]; push_cast; norm_num; ring
  have s0 : 0 ≤ val b + val (ExecFloat.Binary.ofNatBits w31 : Binary64) := by rw [hn, v1]; positivity
  obtain ⟨f2, v2⟩ := addM_spec md fb f1 (by rw [abs_of_nonneg s0, hn, v1, div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]; linarith only [hn'])
  rw [roundAtM_of_onGrid md ⟨((n + 2 ^ 52 : ℕ) : ℤ), -21, e, by rw [abs_of_nonneg (by positivity)]; norm_cast; omega, by norm_num⟩, e] at v2
  have w := toNatBits_mod_normal _ f2 ((n + 2 ^ 52 : ℕ) : ℤ) (-21) v2 (by norm_cast; omega) (by norm_cast; omega) (by norm_num)
  change (ExecFloat.Binary.toNatBits (add64M md b (ExecFloat.Binary.ofNatBits w31)) : ℤ) % _ = _ at w
  unfold gV
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (0x2000000000000000#64).toNat = 2 ^ 61 from rfl]
  push_cast at w
  omega

/-- `|x|` and its word. -/
theorem abs_word (x : Binary32) :
    (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) = ExecFloat.Binary.abs x := by
  rw [← F32.toNatBits_abs]; exact ExecFloat.Binary.ofNatBits_toNatBits _

private theorem w24 : F32.wordAbs32 (0x4b800000#32).toNat = 2 ^ 24 := by
  rw [show (0x4b800000#32).toNat = 0x4b800000 from rfl]; unfold F32.wordAbs32; norm_num

/-- **The reduction**, exact: `a + 1/4 = k + (G mod 2^63)/2^63`. -/
theorem gV_ok (md : Mode) {x : Binary32} (hx : F32.Fin32 x) {a : ℝ} (ha : a = |F32.val x|) (h0 : 31 / 4 ≤ a) :
    let G := gV md (aE md (F32.wordOf x &&& 0x7fffffff#32))
    ∃ k : ℤ, k % 2 = ((G.toNat / 2 ^ 63 : ℕ) : ℤ) ∧ a + 1 / 4 = k + ((G.toNat % 2 ^ 63 : ℕ) : ℝ) / 2 ^ 63 := by
  intro G
  have hc := F32.word_cmp32 hx (c := (0x4b800000#32).toNat) (by decide +kernel)
  rw [w24, ← ha] at hc
  have hG : G = gV md (aE md (F32.wordOf x &&& 0x7fffffff#32)) := rfl
  clear_value G
  unfold aE at hG
  by_cases h : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat
  · rw [ite_eq_left h, abs_word] at hG
    obtain ⟨fb, vb⟩ := extM_spec md (F32.abs_fin hx)
    rw [F32.val_abs hx, ← ha] at vb
    rw [F32.ax_toNat] at h
    obtain ⟨j, hj⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 2 (by rw [← ha]; norm_num; linarith only [h0])
    have e : a = (j.natAbs : ℝ) / 2 ^ 21 := by
      rw [ha, hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((2 : ℤ) - 23)), Nat.cast_natAbs, Int.cast_abs]; norm_num; ring
    have b : j.natAbs < 2 ^ 46 := by
      have := hc.1 h
      rw [e, div_lt_iff₀ (by positivity)] at this
      have : (j.natAbs : ℝ) < 2 ^ 46 := this.trans (by norm_num)
      exact_mod_cast this
    have g := gV_toNat md fb (vb.trans e) b
    rw [← hG] at g
    generalize j.natAbs = n at *
    refine ⟨((n * 2 ^ 42 + 2 ^ 61) / 2 ^ 63 : ℕ), by omega, ?_⟩
    have m : G.toNat % 2 ^ 63 = (n * 2 ^ 42 + 2 ^ 61) % 2 ^ 63 := by omega
    have d := Nat.div_add_mod (n * 2 ^ 42 + 2 ^ 61) (2 ^ 63)
    have d' := congrArg (Nat.cast (R := ℝ)) d
    rw [m, e]
    generalize (n * 2 ^ 42 + 2 ^ 61) / 2 ^ 63 = q at *
    generalize (n * 2 ^ 42 + 2 ^ 61) % 2 ^ 63 = r at *
    push_cast at d' ⊢
    field_simp
    linarith only [d']
  · rw [ite_eq_right h] at hG
    have z : Fin64 (extM md (ExecFloat.Binary.ofNatBits (0#32).toNat)) ∧ val (extM md (ExecFloat.Binary.ofNatBits (0#32).toNat)) = 0 := by
      have f : F32.Fin32 (ExecFloat.Binary.ofNatBits (0#32).toNat : Binary32) := by decide +kernel
      obtain ⟨f1, v1⟩ := extM_spec md f
      refine ⟨f1, v1.trans ?_⟩
      exact (F32.val_word_sign _ f).2.2.2 (by decide +kernel)
    have g := gV_toNat md z.1 (n := 0) (z.2.trans (by norm_num)) (by norm_num)
    rw [← hG] at g
    rw [F32.ax_toNat] at h
    have l : 2 ^ 24 ≤ a := by
      rcases (not_lt.1 h).eq_or_lt with e | e
      · exact (hc.2.1 e.symm).ge
      · exact (hc.2.2 e).le
    obtain ⟨j, hj⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 (by rw [← ha]; exact_mod_cast l)
    have e : a = ((|j| : ℤ) : ℝ) * 2 := by
      rw [ha, hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((24 : ℤ) - 23)), Int.cast_abs]; norm_num
    refine ⟨2 * |j|, by omega, ?_⟩
    rw [show G.toNat % 2 ^ 63 = 2 ^ 61 by omega, e]; push_cast; norm_num; ring

/-- `(2/π)/a`, near enough to be a factor and the variable of the polynomials. -/
theorem q_ok (md : Mode) {a : Binary64} {X : ℝ} (fa : Fin64 a) (hX : X = Real.pi * val a) (h0 : 1 / 2 ^ 31 ≤ val a) (h1 : val a ≤ 2 ^ 128) :
    Fin64 (div64M md (ExecFloat.Binary.ofNatBits wQ) a) ∧
      |val (div64M md (ExecFloat.Binary.ofNatBits wQ) a) - 2 * (1 / X)| ≤ 1 / X * (21 / 4 / 2 ^ 53) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wQ) (q := 5734161139222659 / 2 ^ 53) (by decide +kernel)
  set Q : ℝ := ((5734161139222659 / 2 ^ 53 : ℚ) : ℝ) with hQ
  have hp := Real.pi_pos
  have p4 := Real.pi_lt_four
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have X0 : 0 < X := by rw [hX]; positivity
  have l := Mathri.Real.piLo_lt
  have u := Mathri.Real.lt_piHi
  have l' : 2 - 9 / 8 / 2 ^ 53 ≤ 5734161139222659 / 2 ^ 53 * Mathri.Real.piLo := by decide +kernel
  have u' : 5734161139222659 / 2 ^ 53 * Mathri.Real.piHi ≤ 2 + 9 / 8 / 2 ^ 53 := by decide +kernel
  have l2 := (Rat.cast_le (K := ℝ)).2 l'
  have u2 := (Rat.cast_le (K := ℝ)).2 u'
  rw [Rat.cast_mul, ← hQ] at l2 u2
  push_cast at l2 u2
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have Q1 : Q ≤ 1 := by rw [hQ]; norm_num
  clear_value Q
  have e1 : |Q * Real.pi - 2| ≤ 9 / 8 / 2 ^ 53 := by
    have a1 := mul_le_mul_of_nonneg_left l.le Q0.le
    have a2 := mul_le_mul_of_nonneg_left u.le Q0.le
    rw [abs_le]; constructor <;> linarith only [a1, a2, l2, u2]
  have e2 : Q / val a - 2 * (1 / X) = 1 / X * (Q * Real.pi - 2) := by rw [hX]; field_simp
  have w0 : 0 < 1 / X := by positivity
  have e3 : |Q / val a - 2 * (1 / X)| ≤ 1 / X * (9 / 8 / 2 ^ 53) := by
    rw [e2, abs_mul, abs_of_pos w0]; exact mul_le_mul_of_nonneg_left e1 w0.le
  have qp : 0 < Q / val a := by positivity
  have qb : Q / val a ≤ 2 ^ 32 := by
    rw [div_le_iff₀ a0]
    norm_num at h0 ⊢; linarith only [Q1, h0]
  obtain ⟨f, v⟩ := divM_spec md f1 fa a0.ne' (by rw [v1, abs_of_pos qp]; exact qb.trans (by norm_num))
  refine ⟨f, ?_⟩
  have r := rnM_err md (Q / val a)
  rw [v1] at v
  rw [← v, abs_of_pos qp] at r
  have wl : 1 / 2 ^ 130 ≤ 1 / X := by
    refine one_div_le_one_div_of_le X0 ?_
    have := mul_le_mul p4.le h1 a0.le (by norm_num)
    rw [hX]; norm_num at this ⊢; linarith only [this]
  have t := abs_sub_le (val (div64M md (ExecFloat.Binary.ofNatBits wQ) a)) (Q / val a) (2 * (1 / X))
  have b := (abs_le.1 e3).2
  norm_num at r t e3 b wl ⊢; linarith only [r, t, e3, b, wl, w0]

/-- What the constants have to give at `πa`. -/
def FarsOK (W : FarW) : Prop :=
  W.D.toNat = 2 ^ 61 ∧ ∀ {x : Binary32}, F32.Fin32 x → ∀ {a : ℝ}, a = |F32.val x| → 31 / 4 ≤ a → ∃ Z R, wOK W Z = true ∧ rgOK Z 1 R = true ∧
    (R.lo : ℝ) ≤ Real.pi * a ∧
    ∀ n : ℤ, (R.H : ℝ) / 2 ^ R.Q ≤ |Real.pi * a + ph Z.K Z.c (Real.pi * a) - (4 * n + 1) * (Real.pi / 4)|

/-- **`J_1(πa)` from `31/4` on.** -/
theorem farJ_ok (md : Mode) (fma : Bool) {D : Dt} (hD : FarsOK D.W) {x : Binary32} (hx : F32.Fin32 x) {a : ℝ} (ha : a = |F32.val x|)
    (h0 : 31 / 4 ≤ a) {q : Binary64} (fq : Fin64 q) (eq : |val q - 2 * (1 / (Real.pi * a))| ≤ 1 / (Real.pi * a) * (21 / 4 / 2 ^ 53)) :
    let v := farJ md fma D (F32.wordOf x &&& 0x7fffffff#32) (mul64M md (ExecFloat.Binary.ofNatBits w8) q)
    Fin64 v ∧ |val v - jR 1 (Real.pi * a)| ≤ 147 / 100 / 2 ^ 26 * |jR 1 (Real.pi * a)| ∧ |jR 1 (Real.pi * a)| ≤ 1 := by
  obtain ⟨-, hR⟩ := hD
  obtain ⟨Z, R, hW, hg, lo, dist⟩ := hR hx ha h0
  obtain ⟨k, hk, ek⟩ := gV_ok md hx ha h0
  have hp := Real.pi_pos
  have a0 : 0 < a := by linarith only [h0]
  have X0 : 0 < Real.pi * a := by positivity
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have a1 : a ≤ 2 ^ 128 := by
    have := F32.abs_val_lt x hx
    rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) from rfl, zpow_natCast, ← ha] at this; exact this.le
  have X1 : Real.pi * a ≤ 2 ^ 130 := by
    have := mul_le_mul p4.le a1 a0.le (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have X2 : 23 ≤ Real.pi * a := by
    have := mul_le_mul p3.le h0 (by norm_num) hp.le
    linarith only [this]
  set w := 1 / (Real.pi * a) with hw
  have w0 : 0 < w := by positivity
  have w1 : w ≤ 1 := by rw [hw, div_le_one X0]; linarith only [X2]
  have wl : 1 / 2 ^ 130 ≤ w := one_div_le_one_div_of_le X0 X1
  obtain ⟨f8, v8⟩ := of_decodes (w := w8) (q := 8) (by decide +kernel)
  have qb : |val q| ≤ 3 * w := by
    have := abs_le_of_sub eq
    rw [abs_of_pos (by positivity : 0 < 2 * w)] at this
    linarith only [this, w0]
  push_cast at v8
  have b8 : |8 * val q| ≤ 24 * w := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [qb]
  obtain ⟨fy, vy⟩ := mulM_spec md f8 fq (by rw [v8]; exact b8.trans (by norm_num; linarith only [w1]))
  rw [v8, roundAtM_of_onGrid md (by
    obtain ⟨m, e, h, hm, he⟩ := onGrid_val fq
    exact ⟨m, e + 3, by rw [h, zpow_add₀ two_ne_zero]; norm_num; ring, hm, by omega⟩)] at vy
  have key := far_core md fma hW (y := false) (ν := 1) le_rfl hg lo X1 (fun m => by
    have := dist (m + 1)
    rw [show ((4 : ℝ) * ((m + 1 : ℤ) : ℝ) + 1) = 4 * m + (offZ false 1 : ℕ) by push_cast [offZ]; ring] at this
    exact this) (yy := mul64M md (ExecFloat.Binary.ofNatBits w8) q) fy (by
      rw [← hw]
      rw [vy, show 8 * val q - 16 * w = 8 * (val q - 2 * w) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith only [eq]) hk (by
      rw [redF_toInt]
      generalize (gV md (aE md (F32.wordOf x &&& 0x7fffffff#32))).toNat % 2 ^ 63 = g at ek ⊢
      have e : Real.pi * a + Real.pi * ((offD false 1 * 2 ^ 61 : ℕ) / 2 ^ 63) - Real.pi / 2 - k * Real.pi -
          Real.pi * ((2 * (g : ℤ) - (2 ^ 63 - 1) : ℤ) / 2 ^ 64) = -(Real.pi / 2 ^ 64) := by
        rw [show a = k + (g : ℝ) / 2 ^ 63 - 1 / 4 by linarith only [ek]]
        push_cast [offD]; norm_num; ring
      rw [e, abs_neg, abs_of_pos (by positivity)]
      linarith only [hp])
  exact key

end Mathri.Special.Jincpi.F32
