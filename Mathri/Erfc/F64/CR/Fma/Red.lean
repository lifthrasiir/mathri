/-
The reduction and `e^ζ` of the fast path of the binary64 `erfc_cr` with FMA, in every rounding
mode, for `7/16 ≤ x ≤ 26.5` (the FMA variant of `Mathri.Erfc.cfRed_spec`, `cfExp_spec`):

    Xh = x·x,  Xl = fma(x, x, -Xh)                     Xh + Xl = x² exactly (`twoProd400`)
    sh = fma(Xh, 1/(2 log 2), 1.5·2^43),  kf = sh - 1.5·2^43 = N/512
    t1 = fma(kf, L1, -Xh) (exact),  a = fma(kf, L2, -Xl),  zh = t1 + a
    wl = fma(zh², zh-polynomial, a)                the polynomial by `Mathri.Exp10m1.hornerFM`

`t1 + a` is within `2^-64` of `ζ = N·log 2/256 - x²` (`cfRedF_spec`), and `t1 + wl` within
`2^-63` of `e^ζ - 1` (`cfExpF_spec`).
-/
module

public import Mathri.Erfc.F64.CR.FastRed
public import Mathri.Erf.F64.Fma.Poly
public import Mathri.Erf.F64.Fma.TwoProd
import Mathri.F64.Err
import Mathri.Exp.F64.AnyMode.Red
import Mathri.Exp2.F64.AnyMode.Red

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.NoFma (IsMul onGrid_isMul)
open Mathri.Erf (twoProd400)
open Mathri.Exp10m1 (hornerR hornerE hornerB hU hH hornerFM hornerFM_err)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `x² = Xh + Xl` exactly: `Xh = x·x`, `Xl = fma(x, x, -Xh)`. -/
noncomputable def cfSqF (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  (mul64M m x x, fma64M m x x (-(mul64M m x x)))

/-- `sh = fma(Xh, INV, SH)`. -/
noncomputable def cfShF (m : Mode) (Xh : Binary64) : Binary64 :=
  fma64M m Xh (f64w wInv) (f64w wSH)

/-- `kf = N/512`. -/
noncomputable def cfKfF (m : Mode) (x : Binary64) : Binary64 :=
  sub64M m (cfShF m (cfSqF m x).1) (f64w wSH)

/-- `t1 = fma(kf, L1, -Xh)`, exact. -/
noncomputable def cfT1F (m : Mode) (x : Binary64) : Binary64 :=
  fma64M m (cfKfF m x) (f64w wL1) (-(cfSqF m x).1)

/-- `a = fma(kf, L2, -Xl)`. -/
noncomputable def cfAF (m : Mode) (x : Binary64) : Binary64 :=
  fma64M m (cfKfF m x) (f64w wL2) (-(cfSqF m x).2)

/-- `wl = fma(zh², P(zh), a)`, `zh = t1 + a`. -/
noncomputable def cfWlF (m : Mode) (t1 a : Binary64) : Binary64 :=
  let zh := add64M m t1 a
  fma64M m (mul64M m zh zh) (hornerFM m zh expCs6) a

/-! ## The reduction -/

theorem onGrid_pt {x : ℝ} {p : ℤ} {e : ℤ} (hx : x = (p : ℝ) * 2 ^ e) (hp : |p| < 2 ^ 53)
    (he : -1074 ≤ e) : OnGrid x :=
  ⟨p, e, hx, hp, he⟩

/-- **The reduction**: `N ≈ 256·x²/log 2` from the word of `sh`, `kf = N/512`, `t1` exact and
`t1 + a` within `2^-64` of `N·log 2/256 - x²`. -/
theorem cfRedF_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : 7 / 16 ≤ val x)
    (h2 : val x ≤ 53 / 2) :
    ∃ N : ℕ, N ≤ 512000 ∧
      (bits64 (cfShF m (cfSqF m x).1) &&& 0x7ffffffffffff#64).toNat = N ∧
      Fin64 (cfT1F m x) ∧ |val (cfT1F m x)| ≤ 272 / 100000 ∧
      (val (cfT1F m x) = 0 ∨ (2 : ℝ) ^ (-55 : ℤ) ≤ |val (cfT1F m x)|) ∧
      Fin64 (cfAF m x) ∧
      |val (cfAF m x)| ≤ 45 / 2 ^ 20 ∧
      |val (cfT1F m x) + val (cfAF m x) - (N * Real.log 2 / 256 - val x ^ 2)| ≤ 1 / 2 ^ 64 := by
  have hx0 : (0 : ℝ) < val x := by linarith only [h1]
  have hxa : |val x| = val x := abs_of_pos hx0
  have hx2 : val x * val x ≤ 703 := by nlinarith only [h1, h2]
  have hx2' : (3 : ℝ) / 16 ≤ val x * val x := by nlinarith only [h1]
  have hxsq : val x ^ 2 = val x * val x := sq _
  -- `Xh`, `Xl`
  obtain ⟨fXh, fXl, vXl⟩ := twoProd400 m fx fx (by
    rw [abs_of_nonneg (mul_self_nonneg _)]; exact hx2.trans (by norm_num)) (Or.inr ⟨by
      rw [hxa]; linarith only [h1], by rw [hxa]; linarith only [h1]⟩)
  obtain ⟨-, vXh⟩ := mulM_spec m fx fx (by
    rw [abs_of_nonneg (mul_self_nonneg _)]; exact hx2.trans (by norm_num))
  simp only [cfT1F, cfAF, cfKfF, cfSqF, mul64M, fma64M, sub64M]
  generalize hXhd : ExecFloat.Binary.mul x x m = Xh at *
  generalize hXld : ExecFloat.Binary.fma x x (-Xh) m = Xl at *
  -- `Xh` against `x²`
  have hXhb : (3 : ℝ) / 16 ≤ val Xh ∧ val Xh ≤ 784 := by
    have := roundAtM_between m (g0 := 3 / 16) (g1 := 784) (z := val x * val x)
      (onGrid_pt (p := 3) (e := -4) (by norm_num) (by norm_num) (by norm_num))
      (onGrid_pt (p := 784) (e := 0) (by norm_num) (by norm_num) (by norm_num))
      hx2' (by linarith only [hx2])
    rw [← vXh] at this; exact this
  have hXherr : |val Xh - val x * val x| ≤ 1 / 2 ^ 42 := by
    have h0 := roundAtM_err m (val x * val x)
    rw [← vXh, abs_of_nonneg (mul_self_nonneg (val x))] at h0
    have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    have hη := η_le
    rw [hu] at h0
    have h3 := mul_le_mul_of_nonneg_left hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [h0, h3, hη]
  have hXl : val Xl = val x * val x - val Xh := vXl
  have hXlb : |val Xl| ≤ 1 / 2 ^ 42 := by rw [hXl, abs_sub_comm]; exact hXherr
  have hsum : val Xh + val Xl = val x ^ 2 := by rw [hXl, hxsq]; ring
  -- the constants
  obtain ⟨fI, vI⟩ := wInv_spec
  obtain ⟨fS, vS⟩ := Mathri.Exp2.wSH43_spec
  obtain ⟨f1, v1⟩ := wL1_spec
  obtain ⟨f2, v2⟩ := wL2_spec
  obtain ⟨hl1, hl2, hinv, -, hL⟩ := Mathri.Exp.lg_bounds
  have hXa : |val Xh * (3248660424278399 / 2 ^ 52)| < 1000 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [hXhb.1]) (by norm_num))]
    have := mul_le_mul_of_nonneg_right hXhb.2 (by norm_num : (0 : ℝ) ≤
        3248660424278399 / 2 ^ 52)
    linarith only [this]
  -- `sh`
  obtain ⟨fsh, vsh⟩ := fmaM_val m fXh fI fS (by
    rw [vI, vS]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 13194139533312)]
    have : (1000 : ℝ) + 13194139533312 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hXa, this])
  rw [vI, vS] at vsh
  obtain ⟨n, hn1, hn2, hXn, fk, vk, hbits⟩ := Mathri.Exp2.grid_red (s :=
      cfShF m Xh) m hXa fsh vsh
  set kf := ExecFloat.Binary.sub (cfShF m Xh) (f64w wSH) m with hkf
  have hk : kf = ExecFloat.Binary.sub (cfShF m Xh) (d64 Mathri.Exp2.wSH43) m := rfl
  rw [← hk] at vk fk
  have hXpos : (1 / 10 : ℝ) ≤ val Xh * (3248660424278399 / 2 ^ 52) := by
    have h2 : (3 / 16 : ℝ) * (3248660424278399 / 2 ^ 52) ≤ val Xh * (3248660424278399 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_right hXhb.1 (by norm_num)
    linarith only [h2]
  have hn0 : 0 ≤ n := by
    have h3 := (abs_le.1 hXn).2
    have : (0 : ℝ) ≤ n := by linarith only [hXpos, h3]
    exact_mod_cast this
  have hN : ((n.toNat : ℕ) : ℝ) = n := by
    rw [show ((n.toNat : ℕ) : ℝ) = ((n.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg hn0]
  refine ⟨n.toNat, by omega, low51 hbits hn0, ?_⟩
  have hN0 : (0 : ℝ) ≤ n := by exact_mod_cast hn0
  have hN1 : (n : ℝ) ≤ 512000 := by exact_mod_cast hn2
  -- `A = kf·L1`, exactly
  obtain ⟨fA, vA⟩ := mulM_exact (m := m) fk f1 (by
    rw [vk, v1, abs_of_nonneg (by positivity)]
    have : (n : ℝ) / 512 * (11908177887 / 2 ^ 33) ≤ 1000 * 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith only [hN1] : (n : ℝ) / 512 ≤ 1000)
        (by norm_num : (0 : ℝ) ≤ 11908177887 / 2 ^ 33)
      linarith only [this]
    exact this.trans (by norm_num)) (by
    rw [vk, v1]
    refine ⟨n * 11908177887, -42, ?_, ?_, by norm_num⟩
    · rw [show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; push_cast; ring
    · rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith only [hn2])
  set A := ExecFloat.Binary.mul kf (f64w wL1) m
  rw [vk, v1] at vA
  have hAm : IsMul (-54) (val A) := by
    rw [vA]; refine ⟨n * 11908177887 * 2 ^ 12, ?_⟩
    rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num]; push_cast; ring
  have hXm : IsMul (-55) (val Xh) := by
    obtain ⟨q, hq⟩ := exists_int_of_le (onGrid_val fXh) (-3) (by
      rw [abs_of_nonneg (by linarith only [hXhb.1])]
      rw [show (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 by norm_num]; linarith only [hXhb.1])
    exact ⟨q, by rw [hq]; norm_num⟩
  obtain ⟨hNL, hNB, hD⟩ := red_D hl1 hl2 hinv hL (by linarith only [hXhb.1]) hXhb.2
    (by rw [sub_self, abs_zero]; positivity) hXn hN0 hN1
  rw [← vA] at hD hNL
  have hDm : IsMul (-55) (val A - val Xh) := (hAm.mono (by norm_num)).sub hXm
  have gD : OnGrid (val A - val Xh) := onGrid_isMul (K := -55) (by norm_num) hDm hD
    (by norm_num)
  -- `t1`, exact
  obtain ⟨fT, vT⟩ := fmaM_val m fk f1 (neg_fin fXh) (by
    rw [val_neg fXh, vk, v1]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℝ) / 512 * (11908177887 / 2 ^ 33) ≤ 1000 * 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith only [hN1] : (n : ℝ) / 512 ≤ 1000)
        (by norm_num : (0 : ℝ) ≤ 11908177887 / 2 ^ 33)
      linarith only [this]
    rw [abs_of_nonneg (by linarith only [hXhb.1] : (0 : ℝ) ≤ val Xh)]
    linarith only [this, hXhb.2, (by norm_num : (1000 * 2 + 784 : ℝ) ≤ 2 ^ (1023 : ℤ))])
  have hT1v : val (ExecFloat.Binary.fma kf (f64w wL1) (-Xh) m) = val A - val Xh := by
    rw [vT, val_neg fXh, vk, v1, ← vA, ← sub_eq_add_neg]
    exact roundAtM_of_onGrid m gD
  -- `B = kf·L2`, `a = fma(kf, L2, -Xl)`
  have hXl1 : |val (-Xl)| ≤ 1 / 2 ^ 42 := by rw [val_neg fXl, abs_neg]; exact hXlb
  obtain ⟨fa, ea, -⟩ := rm_fma (m := m) fk f2 (neg_fin fXl) (A := 1000) (B := 1 / 2 ^ 34)
    (C := 1 / 2 ^ 42) (by rw [vk, abs_of_nonneg (by positivity)]; linarith only [hN1])
    (by rw [v2]; norm_num) hXl1 (by norm_num)
  have hae : |val kf * val (f64w wL2) + val (-Xl)| ≤ 1 / 2 ^ 23 := by
    rw [vk, v2, val_neg fXl]
    have b1 : |(n : ℝ) / 512 * (1253299021052141 / 2 ^ 85)| ≤ 1 / 2 ^ 24 := by
      rw [abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_right (by linarith only [hN1] : (n : ℝ) / 512 ≤ 1000)
        (by norm_num : (0 : ℝ) ≤ 1253299021052141 / 2 ^ 85)
      refine this.trans ?_; norm_num
    have b2 := abs_sub ((n : ℝ) / 512 * (1253299021052141 / 2 ^ 85)) (val Xl)
    rw [← sub_eq_add_neg]
    linarith only [b1, b2, hXlb]
  have ea' : |val (ExecFloat.Binary.fma kf (f64w wL2) (-Xl) m) -
      (val kf * val (f64w wL2) + val (-Xl))| ≤ 1 / 2 ^ 74 := by
    have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    have hη := η_le
    rw [hu] at ea
    have := mul_le_mul_of_nonneg_left hae (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h3 := abs_nonneg (val kf * val (f64w wL2) + val (-Xl))
    nlinarith only [ea, this, hη, hae, h3]
  rw [hT1v]
  refine ⟨fT, ?_, ?_, fa, ?_, ?_⟩
  · exact (abs_le.2 ⟨by linarith only [(abs_le.1 hD).1], (abs_le.1 hD).2⟩)
  · rcases hDm.ge with h | h
    · exact Or.inl h
    · exact Or.inr h
  · have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma kf (f64w wL2) (-Xl) m))
      (val kf * val (f64w wL2) + val (-Xl))
    have h45 : (1 : ℝ) / 2 ^ 23 + 1 / 2 ^ 74 ≤ 45 / 2 ^ 20 := by norm_num
    linarith only [this, ea', hae, h45]
  · rw [hN]
    have e : val A - val Xh + val (ExecFloat.Binary.fma kf (f64w wL2) (-Xl) m) -
        ((n : ℝ) * Real.log 2 / 256 - val x ^ 2) =
        (val (ExecFloat.Binary.fma kf (f64w wL2) (-Xl) m) - (val kf * val (f64w wL2) + val (-Xl))) +
        (val A + (n : ℝ) / 512 * (1253299021052141 / 2 ^ 85) - n * Real.log 2 / 256) +
          (val x ^ 2 - (val Xh + val Xl)) := by
      rw [vk, v2, val_neg fXl]; ring
    rw [e, hsum, sub_self, add_zero]
    refine (abs_add_le _ _).trans ?_
    linarith only [ea', hNL, (by norm_num : (1 : ℝ) / 2 ^ 74 + 1 / 2 ^ 68 ≤ 1 / 2 ^ 64)]

/-! ## `e^ζ` -/

/-- **`1 + t1 + wl ≈ e^ζ`**: for `t1` and `a` within `2^-64` of `ζ`. -/
theorem cfExpF_spec (m : Mode) {t1 a : Binary64} {ζ : ℝ} (ft1 : Fin64 t1) (fa : Fin64 a)
    (ht1 : |val t1| ≤ 272 / 100000) (ha : |val a| ≤ 45 / 2 ^ 20)
    (hd : |val t1 + val a - ζ| ≤ 1 / 2 ^ 64) :
    Fin64 (cfWlF m t1 a) ∧ |val (cfWlF m t1 a)| ≤ 50 / 2 ^ 20 ∧
      |val t1 + val (cfWlF m t1 a) - (Real.exp ζ - 1)| ≤ 1 / 2 ^ 63 := by
  have hη := η_le
  have ht1b : |val t1| ≤ 1 := ht1.trans (by norm_num)
  have hab : |val a| ≤ 1 := ha.trans (by norm_num)
  obtain ⟨fz, ez, bz⟩ := rm_add (m := m) ft1 fa ht1b hab (by norm_num)
  set zh := ExecFloat.Binary.add t1 a m
  rw [u_eq] at ez
  have ez' : |val zh - (val t1 + val a)| ≤ 1 / 2 ^ 52 * |val t1 + val a| + 1 / 2 ^ 199 := by
    linarith only [ez, hη]
  -- `|zh| ≤ 0.003`
  have hy : |val t1 + val a| ≤ 2765 / 1000000 := by
    have := abs_add_le (val t1) (val a); linarith only [this, ht1, ha]
  have hz : |val zh| ≤ 3 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val zh) (val t1 + val a)
    have h2 := mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [this, ez', hy, h2]
  have h8 : ∀ c ∈ [(1 / 2 : ℚ), 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
      4803839602528529 / 2 ^ 59, 6405119470038039 / 2 ^ 62], |c| ≤ 8 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;> subst h <;> norm_num
  have hzR : |val zh| ≤ ((3 / 1000 : ℚ) : ℝ) := by push_cast; exact hz
  obtain ⟨fq, eq⟩ := hornerFM_err m (R := 3 / 1000) (by norm_num) (by norm_num) fz hzR
    expCs6_decodes h8 (by simp)
  have hE : (hornerE (3 / 1000) [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
      4803839602528529 / 2 ^ 59, 6405119470038039 / 2 ^ 62] : ℝ) ≤ 1 / 2 ^ 52 := by
    have : hornerE (3 / 1000) [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
        4803839602528529 / 2 ^ 59, 6405119470038039 / 2 ^ 62] ≤ 1 / 2 ^ 52 := by
      simp only [hornerE, hornerB, hU, hH]; norm_num
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; exact this
  set q := hornerFM m zh expCs6
  set P := hornerR (val zh) [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
    4803839602528529 / 2 ^ 59, 6405119470038039 / 2 ^ 62]
  have hPe : P = 1 / 2 + val zh * ((6004799503160661 / 2 ^ 55) + val zh * ((6004799503160661 / 2 ^
    57) +
      val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62)))) := by
    simp only [P, hornerR]; push_cast; ring
  have hP : |P| ≤ 501 / 1000 := by
    have hzh := abs_le.1 hz
    have i3 : |(4803839602528529 / 2 ^ 59 : ℝ) + val zh * (6405119470038039 / 2 ^ 62)| ≤
        1 / 100 :=
      by
      rw [abs_le]; constructor <;> nlinarith only [hzh.1, hzh.2]
    have m3 : |val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62))| ≤
        3 / 1000 * (1 / 100) := by rw [abs_mul]; exact mul_le_mul hz i3 (abs_nonneg _) (by norm_num)
    have i2 : |(6004799503160661 / 2 ^ 57 : ℝ) + val zh * ((4803839602528529 / 2 ^ 59) +
        val zh * (6405119470038039 / 2 ^ 62))| ≤ 1 / 20 := by
      have a1 := abs_add_le (6004799503160661 / 2 ^ 57 : ℝ) (val zh * ((4803839602528529 / 2 ^ 59) +
        val zh * (6405119470038039 / 2 ^ 62)))
      have c : |(6004799503160661 / 2 ^ 57 : ℝ)| ≤ 1 / 23 := by norm_num [abs_le]
      linarith only [a1, m3, c]
    have m2 : |val zh * ((6004799503160661 / 2 ^ 57) + val zh * ((4803839602528529 / 2 ^ 59) +
        val zh * (6405119470038039 / 2 ^ 62)))| ≤ 3 / 1000 * (1 / 20) := by
      rw [abs_mul]; exact mul_le_mul hz i2 (abs_nonneg _) (by norm_num)
    have hc : |(6004799503160661 / 2 ^ 55 : ℝ) + val zh * ((6004799503160661 / 2 ^ 57) +
        val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62)))| ≤ 1 / 5 :=
          by
      have a1 := abs_add_le (6004799503160661 / 2 ^ 55 : ℝ) (val zh * ((6004799503160661 / 2 ^ 57) +
        val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62))))
      have c : |(6004799503160661 / 2 ^ 55 : ℝ)| ≤ 1 / 6 + 1 / 1000 := by norm_num [abs_le]
      linarith only [a1, m2, c]
    have m1 : |val zh * ((6004799503160661 / 2 ^ 55) + val zh * ((6004799503160661 / 2 ^ 57) +
        val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62))))| ≤
        3 / 1000 * (1 / 5) := by rw [abs_mul]; exact mul_le_mul hz hc (abs_nonneg _) (by norm_num)
    rw [hPe]
    have a1 := abs_add_le (1 / 2 : ℝ) (val zh * ((6004799503160661 / 2 ^ 55) + val zh *
      ((6004799503160661 / 2 ^ 57) + val zh * ((4803839602528529 / 2 ^ 59) +
        val zh * (6405119470038039 / 2 ^ 62)))))
    have c : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    linarith only [a1, m1, c]
  have hq : |val q - P| ≤ 1 / 2 ^ 52 := eq.trans hE
  have hzb : |val zh| ≤ 1 := hz.trans (by norm_num)
  obtain ⟨fs, es, bs⟩ := rm_mul (m := m) fz fz hzb hzb (by norm_num)
  set s := ExecFloat.Binary.mul zh zh m
  have hqb : |val q| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val q) P; linarith only [this, hq, hP]
  obtain ⟨fw, ew, -⟩ := rm_fma (m := m) fs fq fa bs hqb hab (by norm_num)
  rw [u_eq] at es ew
  have es' : |val s - val zh * val zh| ≤ 1 / 2 ^ 52 * |val zh * val zh| + 1 / 2 ^ 199 := by
    linarith only [es, hη]
  have ew' : |val (ExecFloat.Binary.fma s q a m) - (val a + val s * val q)| ≤
      1 / 2 ^ 52 * |val a + val s * val q| + 1 / 2 ^ 199 := by
    rw [add_comm (val a)]; linarith only [ew, hη]
  have hT := expT6 hz
  rw [← hPe] at hT
  obtain ⟨r1, r2, -⟩ := exp_real (p := val s * val q) ht1 ha hd ez' hT hP hq es'
    (by rw [sub_self, abs_zero]; positivity) ew'
  have hw : cfWlF m t1 a = ExecFloat.Binary.fma s q a m := rfl
  rw [hw]
  exact ⟨fw, r2, r1⟩

end Mathri.Erfc
