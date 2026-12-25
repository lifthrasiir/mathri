/-
The kernel of `Mathri.Sinh.Sel` in binary64: the reduction by `log 2`, the powers of two, the two
polynomials, and `A·S + (B·C + B)`, within `2^-25` of `sinh x` (from `2^-12` up) and of `cosh x`, relatively,
below the overflow threshold.
-/
module

public import Mathri.Sinh.F32.P0.SelFn
public import Mathri.F64.Ops
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp2.F32.Kernel
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathri.Sinh.F32.P0.SelReal

@[expose] public section

namespace Mathri.Sinh.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem rerr (v : ℝ) :
    |Model.roundAt fmt v - v| ≤ 1 / 9007199254740992 * |v| + 1 / 2 ^ 200 := weaken_η (roundAt_err v)

/-! ## The reduction -/

private theorem consts : (Fin64 (d64 wInv) ∧ val (d64 wInv) = 3248660424278399 / 2 ^ 51) ∧
    (Fin64 (d64 wSH) ∧ val (d64 wSH) = 6755399441055744 + ((0 : ℤ) : ℝ)) ∧
    Fin64 (d64 wNL) ∧ val (d64 wNL) = -(6243314768165359 / 2 ^ 53) := by
  have h1 := of_decodes (w := wInv) (q := 3248660424278399 / 2 ^ 51) (by decide +kernel)
  have h2 := of_decodes (w := wSH) (q := 6755399441055744) (by decide +kernel)
  have h3 := of_decodes (w := wNL) (q := -(6243314768165359 / 2 ^ 53)) (by decide +kernel)
  push_cast at h1 h2 h3
  exact ⟨h1, ⟨h2.1, by rw [h2.2]; norm_num⟩, h3⟩

/-- **The reduction.** -/
theorem red_spec {x : Binary64} (fd : Fin64 x) (hxa : |val x| ≤ 90) :
    ∃ (n : ℤ) (z : ℝ), |n| ≤ 131 ∧ val x = n * Real.log 2 + z ∧ |z| ≤ 3467 / 10000 ∧
      Fin64 (rF x) ∧ |val (rF x) - z| ≤ 1 / 2 ^ 46 ∧
      (ExecFloat.Binary.toNatBits (sF x) : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, f3, v3⟩ := consts
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have l1' : (235865763225513294137944142764154484399 / 2 ^ 128 : ℝ) ≤ Real.log 2 := by
    have := l1; unfold Mathri.Real.ln2Lo at this; push_cast at this; exact this
  have l2' : Real.log 2 ≤ (235865763225513294137944142764154484401 / 2 ^ 128 : ℝ) := by
    have := l2; unfold Mathri.Real.ln2Hi at this; push_cast at this; exact this
  obtain ⟨X, vd⟩ : ∃ X, val x = X := ⟨_, rfl⟩
  rw [vd] at hxa ⊢
  obtain ⟨X1, X2⟩ := abs_le.1 hxa
  have hp : |X * (3248660424278399 / 2 ^ 51)| ≤ 130 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2 ^ 51)]; norm_num; linarith only [hxa]
  have fs : Fin64 (sF x) := fma_fin fd f1 f2 (by
    rw [vd, v1, v2]
    refine ((abs_add_le _ _).trans (add_le_add hp le_rfl)).trans (le_trans ?_ two64_le)
    norm_num [abs_of_pos])
  obtain ⟨n, hn, hnp, fk, vk, hmod⟩ := Mathri.Exp.stepS_of (s := sF x) (N := 130) (b := 0) f2 v2 (by norm_num) fs
    (by unfold sF; rw [fma_val fs, vd, v1, v2]) hp (by norm_num)
  have hn' : |n| ≤ 131 := by
    have : |(n : ℝ)| ≤ ((131 : ℤ) : ℝ) := hn.trans (by norm_num)
    rw [← Int.cast_abs] at this; exact_mod_cast this
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨p1, p2⟩ := abs_le.1 hnp
  -- `z = X - n·log 2`
  have hL : |Real.log 2 * (3248660424278399 / 2 ^ 51) - 1| ≤ 1 / 2 ^ 50 := by
    rw [abs_le]; norm_num at l1' l2' ⊢; constructor <;> linarith only [l1', l2']
  have hz : |X - n * Real.log 2| ≤ 3467 / 10000 := by
    have e : X - n * Real.log 2 = -(Real.log 2 * ((n : ℝ) - X * (3248660424278399 / 2 ^ 51))) -
        X * (Real.log 2 * (3248660424278399 / 2 ^ 51) - 1) := by ring
    have h1 : |Real.log 2 * ((n : ℝ) - X * (3248660424278399 / 2 ^ 51))| ≤ 6932 / 10000 * (1 / 2) :=
      pm (by rw [abs_of_nonneg (by linarith only [l1', show (0 : ℝ) ≤ 235865763225513294137944142764154484399 / 2 ^ 128 by norm_num])]
             norm_num at l2' ⊢; linarith only [l2']) hnp
    have h2 := pm hxa hL
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    norm_num [-abs_mul] at h1 h2 ⊢; linarith only [h1, h2]
  refine ⟨n, X - n * Real.log 2, hn', by ring, hz, ?_⟩
  -- `r`
  have hNL : |-(6243314768165359 / 2 ^ 53) + Real.log 2| ≤ 1 / 2 ^ 54 := by
    rw [abs_le]; norm_num at l1' l2' ⊢; constructor <;> linarith only [l1', l2']
  have hv : |(n : ℝ) * -(6243314768165359 / 2 ^ 53) + X - (X - n * Real.log 2)| ≤ 131 * (1 / 2 ^ 54) := by
    rw [show (n : ℝ) * -(6243314768165359 / 2 ^ 53) + X - (X - n * Real.log 2) =
      n * (-(6243314768165359 / 2 ^ 53) + Real.log 2) by ring]
    exact pm (hn.trans (by norm_num)) hNL
  have hsz : |(n : ℝ) * -(6243314768165359 / 2 ^ 53) + X| ≤ 1 := by
    have := abs_le_of_sub hv; norm_num [-abs_mul] at this ⊢; linarith only [this, hz]
  have fr : Fin64 (rF x) := fma_fin fk f3 fd (by
    rw [vk, v3, vd]; exact hsz.trans (le_trans (by norm_num) two64_le))
  have er := rerr ((n : ℝ) * -(6243314768165359 / 2 ^ 53) + X)
  have vr : val (rF x) = Model.roundAt fmt ((n : ℝ) * -(6243314768165359 / 2 ^ 53) + X) := by
    unfold rF; rw [fma_val fr, vk, v3, vd]
  rw [← vr] at er
  refine ⟨fr, ?_, by rw [hmod]; ring⟩
  have t := abs_add_le (val (rF x) - ((n : ℝ) * -(6243314768165359 / 2 ^ 53) + X))
    ((n : ℝ) * -(6243314768165359 / 2 ^ 53) + X - (X - n * Real.log 2))
  rw [sub_add_sub_cancel] at t
  norm_num [-abs_mul, -neg_mul, -mul_neg] at er hv hsz ⊢; linarith only [t, er, hv, hsz]

/-! ## The powers of two -/

/-- `tp = 2^(n-1)` and `tm = 2^(-n-1)`. -/
theorem pow_spec {x : Binary64} {n : ℤ} (hn : |n| ≤ 131)
    (h : (ExecFloat.Binary.toNatBits (sF x) : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    (Fin64 (tpF x) ∧ val (tpF x) = 2 ^ (n - 1)) ∧ Fin64 (tmF x) ∧ val (tmF x) = 2 ^ (-n - 1) := by
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  have hw := toNatBits_lt64 (sF x)
  set w := ExecFloat.Binary.toNatBits (sF x)
  have hu : (uF x).toNat = w % 4096 * 2 ^ 52 := by
    unfold uF
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    change w % 2 ^ 64 * 2 ^ 52 % 2 ^ 64 = _
    omega
  have hm : ((w % 4096 : ℕ) : ℤ) = n % 4096 := by omega
  have e1 : (0x3fe0000000000000#64 + uF x).toNat = (n - 1 + 1023).toNat * 2 ^ 52 := by
    rw [BitVec.toNat_add, hu]
    change (0x3fe0000000000000 + _) % 2 ^ 64 = _
    omega
  have e2 : (0x3fe0000000000000#64 - uF x).toNat = (-n - 1 + 1023).toNat * 2 ^ 52 := by
    rw [BitVec.toNat_sub, hu]
    change (2 ^ 64 - _ + 0x3fe0000000000000) % 2 ^ 64 = _
    omega
  unfold tpF tmF
  rw [e1, e2]
  exact ⟨Mathri.Exp2.e2Scale_spec (n - 1) (by omega) (by omega), Mathri.Exp2.e2Scale_spec (-n - 1) (by omega) (by omega)⟩

/-! ## The polynomials -/

private theorem pconsts : (Fin64 (d64 wS3) ∧ val (d64 wS3) = 750594367360723 / 4503599627370496) ∧
    (Fin64 (d64 wS5) ∧ val (d64 wS5) = 150719007164479 / 18014398509481984) ∧
    (Fin64 (d64 wC6) ∧ val (d64 wC6) = 200553154834729 / 144115188075855872) ∧
    (Fin64 (d64 wC4) ∧ val (d64 wC4) = 6004799503160661 / 144115188075855872) ∧
    Fin64 (d64 wC2) ∧ val (d64 wC2) = 1 / 2 := by
  have h1 := of_decodes (w := wS3) (q := 750594367360723 / 4503599627370496) (by decide +kernel)
  have h2 := of_decodes (w := wS5) (q := 150719007164479 / 18014398509481984) (by decide +kernel)
  have h3 := of_decodes (w := wC6) (q := 200553154834729 / 144115188075855872) (by decide +kernel)
  have h4 := of_decodes (w := wC4) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
  have h5 := of_decodes (w := wC2) (q := 1 / 2) (by decide +kernel)
  push_cast at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- `r²`. -/
private theorem sq_spec {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 3468 / 10000) :
    Fin64 (r * r) ∧ |val (r * r) - val r ^ 2| ≤ 1 / 9007199254740992 * val r ^ 2 + 1 / 2 ^ 200 ∧
      |val (r * r)| ≤ 121 / 1000 ∧ val r ^ 2 ≤ 1203 / 10 ^ 4 := by
  obtain ⟨f, e, -⟩ := rn_mul fr fr hr hr (by norm_num)
  have e' := weaken_η e
  have h2 : val r ^ 2 ≤ 1203 / 10 ^ 4 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans (by norm_num)
  rw [show val r * val r = val r ^ 2 by ring, abs_of_nonneg (a := val r ^ 2) (sq_nonneg _)] at e'
  refine ⟨f, e', ?_, h2⟩
  have := abs_le_of_sub e'
  rw [abs_of_nonneg (a := val r ^ 2) (sq_nonneg _)] at this
  norm_num at this ⊢; linarith only [this, h2]

theorem polS_spec {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 3468 / 10000) :
    Fin64 (polS r) ∧ |val (polS r) - Real.sinh (val r)| ≤ |val r| * (143 / 10 ^ 10) + 1 / 2 ^ 190 ∧
      |val (polS r)| ≤ 36 / 100 := by
  obtain ⟨⟨f3, v3⟩, ⟨f5, v5⟩, -⟩ := pconsts
  obtain ⟨fw, ew, aw, h2⟩ := sq_spec fr hr
  have hr0 := abs_nonneg (val r)
  unfold polS
  -- the inner polynomial
  obtain ⟨fi, ei, -⟩ := rn_fma fw f5 f3 aw (by rw [v5, abs_of_pos (by norm_num)] : _ ≤ (150719007164479 / 18014398509481984 : ℝ))
    (by rw [v3, abs_of_pos (by norm_num)] : _ ≤ (750594367360723 / 4503599627370496 : ℝ)) (by norm_num)
  have ei' := weaken_η ei
  rw [v5, v3] at ei'
  set w := r * r
  set i := ExecFloat.Binary.fma w (d64 wS5) (d64 wS3)
  have hi : |val i - (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * val r ^ 2)| ≤ 1 / 2 ^ 54 := by
    have t := abs_add_le (val i - (val w * (150719007164479 / 18014398509481984) + 750594367360723 / 4503599627370496))
      ((val w - val r ^ 2) * (150719007164479 / 18014398509481984))
    rw [show val i - (val w * (150719007164479 / 18014398509481984) + 750594367360723 / 4503599627370496) +
      (val w - val r ^ 2) * (150719007164479 / 18014398509481984) =
      val i - (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * val r ^ 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 150719007164479 / 18014398509481984)] at t
    have s1 := abs_add_le (val w * (150719007164479 / 18014398509481984)) (750594367360723 / 4503599627370496)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 150719007164479 / 18014398509481984),
      abs_of_pos (by norm_num : (0 : ℝ) < 750594367360723 / 4503599627370496)] at s1
    norm_num at t ei' ew s1 ⊢; linarith only [t, ei', ew, s1, aw, h2]
  have hi1 : |val i| ≤ 17 / 100 := by
    have := abs_le_of_sub hi
    rw [abs_of_nonneg (a := 750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * val r ^ 2)
      (by positivity)] at this
    norm_num at this ⊢; linarith only [this, h2]
  -- `r³`
  obtain ⟨fk, ek, -⟩ := rn_mul fr fw hr aw (by norm_num)
  have ek' := weaken_η ek
  set k := r * w
  have hrw : |val r * val w| ≤ |val r| * (121 / 1000) := pm le_rfl aw
  have hk : |val k - val r ^ 3| ≤ |val r| / 2 ^ 54 + 1 / 2 ^ 199 := by
    have t := abs_add_le (val k - val r * val w) (val r * (val w - val r ^ 2))
    rw [show val k - val r * val w + val r * (val w - val r ^ 2) = val k - val r ^ 3 by ring] at t
    have m := pm (le_refl |val r|) ew
    have m2 := mul_le_mul_of_nonneg_left h2 hr0
    have m3 : |val r| * (1 / 2 ^ 200) ≤ 1 / 2 ^ 201 := by norm_num; linarith only [hr]
    norm_num [-abs_mul] at t ek' m m2 m3 hrw ⊢; linarith only [t, ek', m, m2, m3, hrw, hr0]
  have hk1 : |val k| ≤ |val r| * (122 / 1000) + 1 / 2 ^ 199 := by
    have := abs_le_of_sub ek'; norm_num [-abs_mul] at this ⊢; linarith only [this, hrw, hr0]
  -- the sum
  obtain ⟨fy, ey, -⟩ := rn_fma fk fi fr (hk1.trans (by norm_num; linarith only [hr]) : _ ≤ (1 : ℝ))
    (hi1.trans (by norm_num) : _ ≤ (1 : ℝ)) (hr.trans (by norm_num) : _ ≤ (1 : ℝ)) (by norm_num)
  have ey' := weaken_η ey
  set y := ExecFloat.Binary.fma k i r
  have hki := pm hk1 hi1
  have hs : |val k * val i + val r| ≤ |val r| * (11 / 10) + 1 / 2 ^ 199 := by
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at hki ⊢; linarith only [hki, hr0]
  have hr3 : |val r ^ 3| ≤ |val r| * (1203 / 10 ^ 4) := by
    rw [show val r ^ 3 = val r * val r ^ 2 by ring]
    exact pm le_rfl (by rw [abs_of_nonneg (sq_nonneg _)]; exact h2)
  have hy : |val y - (val r + val r ^ 3 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * val r ^ 2))| ≤
      |val r| / 2 ^ 51 + 1 / 2 ^ 191 := by
    set P : ℝ := 750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * val r ^ 2
    rw [show val y - (val r + val r ^ 3 * P) = (val y - (val k * val i + val r)) +
      ((val k - val r ^ 3) * val i + val r ^ 3 * (val i - P)) by ring]
    have t1 := abs_add_le (val y - (val k * val i + val r)) ((val k - val r ^ 3) * val i + val r ^ 3 * (val i - P))
    have t2 := abs_add_le ((val k - val r ^ 3) * val i) (val r ^ 3 * (val i - P))
    have m1 := pm hk hi1
    have m2 := pm hr3 hi
    norm_num [-abs_mul] at ey' hs m1 m2 ⊢; linarith only [t1, t2, ey', hs, m1, m2, hr0]
  have hp := polS_real hr
  have tot : |val y - Real.sinh (val r)| ≤ |val r| * (143 / 10 ^ 10) + 1 / 2 ^ 190 := by
    have t := abs_add_le (val y - (val r + val r ^ 3 * (750594367360723 / 4503599627370496 +
      150719007164479 / 18014398509481984 * val r ^ 2))) (val r + val r ^ 3 * (750594367360723 / 4503599627370496 +
      150719007164479 / 18014398509481984 * val r ^ 2) - Real.sinh (val r))
    rw [sub_add_sub_cancel] at t
    norm_num at t hy hp ⊢; linarith only [t, hy, hp, hr0]
  refine ⟨fy, tot, ?_⟩
  have := abs_le_of_sub tot
  have s := (small_real hr).1
  norm_num at this ⊢; linarith only [this, s, hr]

theorem polC_spec {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 3468 / 10000) :
    Fin64 (polC r) ∧ |val (polC r) - (Real.cosh (val r) - 1)| ≤ 13 / 10 ^ 10 ∧ |val (polC r)| ≤ 8 / 100 := by
  obtain ⟨-, -, ⟨f6, v6⟩, ⟨f4, v4⟩, f2, v2⟩ := pconsts
  obtain ⟨fw, ew, aw, h2⟩ := sq_spec fr hr
  have hr0 := sq_nonneg (val r)
  unfold polC
  obtain ⟨fi, ei, -⟩ := rn_fma fw f6 f4 aw (by rw [v6]; norm_num [abs_of_pos] : _ ≤ (1 / 100 : ℝ))
    (by rw [v4]; norm_num [abs_of_pos] : _ ≤ (1 / 20 : ℝ)) (by norm_num)
  have ei' := weaken_η ei
  rw [v6, v4] at ei'
  set w := r * r
  set i := ExecFloat.Binary.fma w (d64 wC6) (d64 wC4)
  have ew' : |val w - val r ^ 2| ≤ 1 / 2 ^ 55 := by norm_num at ew ⊢; linarith only [ew, h2]
  have hi : |val i - (1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2)| ≤ 1 / 2 ^ 50 := by
    have s1 := abs_add_le (val w * (200553154834729 / 144115188075855872)) (6004799503160661 / 144115188075855872)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200553154834729 / 144115188075855872),
      abs_of_pos (by norm_num : (0 : ℝ) < 6004799503160661 / 144115188075855872)] at s1
    obtain ⟨a1, a2⟩ := abs_le.1 ei'
    obtain ⟨b1, b2⟩ := abs_le.1 ew'
    rw [abs_le]; norm_num at a1 a2 b1 b2 s1 ⊢
    constructor <;> linarith only [a1, a2, b1, b2, s1, aw]
  have hi1 : |val i| ≤ 5 / 100 := by
    have := abs_le_of_sub hi
    rw [abs_of_nonneg (a := 1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2) (by positivity)] at this
    norm_num at this ⊢; linarith only [this, h2]
  obtain ⟨fj, ej, -⟩ := rn_fma fw fi f2 aw hi1 (by rw [v2]; norm_num [abs_of_pos] : _ ≤ (1 / 2 : ℝ)) (by norm_num)
  have ej' := weaken_η ej
  rw [v2] at ej'
  set j := ExecFloat.Binary.fma w i (d64 wC2)
  have hr2 : |val r ^ 2| ≤ 1203 / 10 ^ 4 := by rw [abs_of_nonneg hr0]; exact h2
  have hj : |val j - (1 / 2 + val r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2))| ≤ 1 / 2 ^ 48 := by
    set P : ℝ := 1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2
    rw [show val j - (1 / 2 + val r ^ 2 * P) = (val j - (val w * val i + 1 / 2)) +
      ((val w - val r ^ 2) * val i + val r ^ 2 * (val i - P)) by ring]
    have t1 := abs_add_le (val j - (val w * val i + 1 / 2)) ((val w - val r ^ 2) * val i + val r ^ 2 * (val i - P))
    have t2 := abs_add_le ((val w - val r ^ 2) * val i) (val r ^ 2 * (val i - P))
    have m1 := pm ew' hi1
    have m2 := pm hr2 hi
    have s1 := (abs_add_le (val w * val i) (1 / 2)).trans (add_le_add (pm aw hi1) (abs_of_pos (by norm_num)).le)
    norm_num [-abs_mul] at ej' m1 m2 s1 ⊢; linarith only [t1, t2, ej', m1, m2, s1]
  have hj1 : |val j| ≤ 51 / 100 := by
    have := abs_le_of_sub hj
    have hP : val r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2) ≤ 1203 / 10 ^ 4 * (5 / 100) :=
      mul_le_mul h2 (by norm_num; linarith only [h2]) (by positivity) (by norm_num)
    rw [abs_of_nonneg (a := 1 / 2 + val r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2))
      (by positivity)] at this
    norm_num at this hP ⊢; linarith only [this, hP]
  obtain ⟨fy, ey, -⟩ := rn_mul fw fj aw hj1 (by norm_num)
  have ey' := weaken_η ey
  set y := w * j
  have hy : |val y - val r ^ 2 * (1 / 2 + val r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2))| ≤
      1 / 2 ^ 47 := by
    set P : ℝ := 1 / 2 + val r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2)
    rw [show val y - val r ^ 2 * P = (val y - val w * val j) +
      ((val w - val r ^ 2) * val j + val r ^ 2 * (val j - P)) by ring]
    have t1 := abs_add_le (val y - val w * val j) ((val w - val r ^ 2) * val j + val r ^ 2 * (val j - P))
    have t2 := abs_add_le ((val w - val r ^ 2) * val j) (val r ^ 2 * (val j - P))
    have m1 := pm ew' hj1
    have m2 := pm hr2 hj
    have s1 := pm aw hj1
    norm_num [-abs_mul] at ey' m1 m2 s1 ⊢; linarith only [t1, t2, ey', m1, m2, s1]
  have hp := polC_real hr
  have tot : |val y - (Real.cosh (val r) - 1)| ≤ 13 / 10 ^ 10 := by
    have t := abs_add_le (val y - val r ^ 2 * (1 / 2 + val r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2)))
      (val r ^ 2 * (1 / 2 + val r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * val r ^ 2)) - (Real.cosh (val r) - 1))
    rw [sub_add_sub_cancel] at t
    norm_num at t hy hp ⊢; linarith only [t, hy, hp]
  refine ⟨fy, tot, ?_⟩
  obtain ⟨-, s2, s3⟩ := small_real hr
  have := abs_le_of_sub tot
  rw [abs_of_nonneg (by linarith only [s2] : 0 ≤ Real.cosh (val r) - 1)] at this
  norm_num at this ⊢; linarith only [this, s3]

/-! ## The sum -/

private theorem big_le : (2 : ℝ) ^ 140 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `A·S + (B·C + B)` in binary64, for either order of the two sums of powers. -/
private theorem comb_spec {Af Bf r : Binary64} {A B M : ℝ} (fA : Fin64 Af) (fB : Fin64 Bf) (fr : Fin64 r)
    (hM : 1 ≤ M) (hM2 : M ≤ 2 ^ 135) (hA : |A| ≤ M) (hB : |B| ≤ M)
    (ha : |val Af - A| ≤ 1 / 9007199254740992 * |A| + 1 / 2 ^ 200)
    (hb : |val Bf - B| ≤ 1 / 9007199254740992 * |B| + 1 / 2 ^ 200) (hr : |val r| ≤ 3468 / 10000) :
    Fin64 (comb Af Bf r) ∧ |val (comb Af Bf r) - (A * Real.sinh (val r) + B * Real.cosh (val r))| ≤
      |A| * (|val r| * (143 / 10 ^ 10) + 1 / 2 ^ 190) + |B| * (13 / 10 ^ 10) + M / 2 ^ 50 := by
  obtain ⟨fS, eS, aS⟩ := polS_spec fr hr
  obtain ⟨fC, eC, aC⟩ := polC_spec fr hr
  have aA : |val Af| ≤ 2 * M := by have := abs_le_of_sub ha; norm_num at this; linarith only [this, hA, hM]
  have aB : |val Bf| ≤ 2 * M := by have := abs_le_of_sub hb; norm_num at this; linarith only [this, hB, hM]
  have m1 := pm aB aC
  have m2 := pm aA aS
  unfold comb
  have ft : Fin64 (ExecFloat.Binary.fma Bf (polC r) Bf) := fma_fin fB fC fB
    ((abs_add_le _ _).trans (le_trans (by norm_num [-abs_mul] at hM2 ⊢; linarith only [m1, aB, hM2, hM]) big_le))
  have et := rerr (val Bf * val (polC r) + val Bf)
  rw [← fma_val ft] at et
  set t := ExecFloat.Binary.fma Bf (polC r) Bf
  have s1 := abs_add_le (val Bf * val (polC r)) (val Bf)
  have at' : |val t| ≤ 3 * M := by
    have := abs_le_of_sub et; norm_num [-abs_mul] at this; linarith only [this, s1, m1, aB, hM]
  have fy : Fin64 (ExecFloat.Binary.fma Af (polS r) t) := fma_fin fA fS ft
    ((abs_add_le _ _).trans (le_trans (by norm_num [-abs_mul] at hM2 ⊢; linarith only [m2, at', hM2, hM]) big_le))
  have ey := rerr (val Af * val (polS r) + val t)
  rw [← fma_val fy] at ey
  exact ⟨fy, comb_real hM hA hB ha hb eS eC aS aC et ey⟩

/-- What the kernel's arguments are. -/
private theorem ker_args {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 90) :
    ∃ (n : ℤ) (z A B : ℝ), A = 2 ^ (n - 1) + 2 ^ (-n - 1) ∧ B = 2 ^ (n - 1) - 2 ^ (-n - 1) ∧
      val x = n * Real.log 2 + z ∧ |z| ≤ 3467 / 10000 ∧ Fin64 (rF x) ∧ |val (rF x) - z| ≤ 1 / 2 ^ 46 ∧
      |val (rF x)| ≤ 3468 / 10000 ∧ 1 ≤ A ∧ |B| ≤ A ∧ A ≤ 2 ^ 135 ∧
      Fin64 (tpF x + tmF x) ∧ |val (tpF x + tmF x) - A| ≤ 1 / 9007199254740992 * |A| + 1 / 2 ^ 200 ∧
      Fin64 (tpF x - tmF x) ∧ |val (tpF x - tmF x) - B| ≤ 1 / 9007199254740992 * |B| + 1 / 2 ^ 200 := by
  obtain ⟨n, z, hn, hX, hz, fr, er, hw⟩ := red_spec hx hxa
  obtain ⟨⟨fp, vp⟩, fm, vm⟩ := pow_spec hn hw
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨a1, a2, -, -⟩ := pow_real n rfl rfl
  have p1 : (2 : ℝ) ^ (n - 1) ≤ 2 ^ 131 := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  have p2 : (2 : ℝ) ^ (-n - 1) ≤ 2 ^ 131 := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  have hA : (2 : ℝ) ^ (n - 1) + 2 ^ (-n - 1) ≤ 2 ^ 135 := by norm_num at p1 p2 ⊢; linarith only [p1, p2]
  have hb : (2 : ℝ) ^ 135 ≤ 2 ^ (1023 : ℤ) := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) big_le
  have fA : Fin64 (tpF x + tmF x) := add_fin fp fm (by
    rw [vp, vm, abs_of_nonneg (by linarith only [a1])]; exact hA.trans hb)
  have fB : Fin64 (tpF x - tmF x) := sub_fin fp fm (by rw [vp, vm]; exact a2.trans (hA.trans hb))
  refine ⟨n, z, _, _, rfl, rfl, hX, hz, fr, er, ?_, a1, a2, hA, fA, ?_, fB, ?_⟩
  · have := abs_le_of_sub er; norm_num at this ⊢; linarith only [this, hz]
  · rw [add_val fA, vp, vm]; exact rerr _
  · rw [sub_val fB, vp, vm]; exact rerr _

/-- **`sinhf`'s kernel** from `2^-12` up. -/
theorem sinh_ker {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 90) (hl : 1 / 4096 ≤ |val x|) :
    Fin64 (sinhK x) ∧
      |val (sinhK x) - Real.sinh (val x)| ≤
        1 / 2 ^ 25 * |Real.sinh (val x)| := by
  obtain ⟨n, z, A, B, eA, eB, hX, hz, fr, er, ar, a1, a2, a3, fA, hA, fB, hB⟩ := ker_args hx hxa
  have aA : |A| = A := abs_of_nonneg (by linarith only [a1])
  obtain ⟨fy, ey⟩ := comb_spec fA fB fr a1 a3 aA.le a2 hA hB ar
  refine ⟨fy, sinh_rel eA eB hX hz er hl (ey.trans ?_)⟩
  rw [aA]
  norm_num; linarith only [a1]

/-- **`coshf`'s kernel.** -/
theorem cosh_ker {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 90) :
    Fin64 (coshK x) ∧
      |val (coshK x) - Real.cosh (val x)| ≤
        1 / 2 ^ 25 * |Real.cosh (val x)| := by
  obtain ⟨n, z, A, B, eA, eB, hX, hz, fr, er, ar, a1, a2, a3, fA, hA, fB, hB⟩ := ker_args hx hxa
  have aA : |A| = A := abs_of_nonneg (by linarith only [a1])
  obtain ⟨fy, ey⟩ := comb_spec fB fA fr a1 a3 a2 aA.le hB hA ar
  refine ⟨fy, cosh_rel eA eB hX hz er ?_⟩
  rw [add_comm (A * Real.cosh (val (rF x)))]
  refine ey.trans ?_
  rw [aA]
  norm_num; linarith only [a1, a2]

end Mathri.Sinh.Sel
