/-
The kernel of the binary64 `exp` (`Mathri.Exp.efKer64`) with its reduction and its polynomial on
FMAs (`efKer64F`): `s = fma(x, INV, SH)` in place of `RN(RN(x·INV) + SH)`, and
`q = z·fma(z, fma(z, C4, C3), C2)` in place of `z·(C2 + z·(C3 + z·C4))`. Two roundings fewer on the
reduction and two on the polynomial shorten the dependency chain by three operations; the kernel
keeps the promise of `exp2`'s kernels (`Mathri.Exp2.E64KerOK`) on `x/log 2` (`efKer64F_spec`) under
the obligations of `efKer64`'s instances (`Ef64Inst`), with the same proof: `s - SH` is still the
integer nearest to `x·INV` (`ef64F_s`), and the polynomial's roundings are a subset of the old ones
(`ef64PolyF`, through `ef64P_real` with exact products).
-/
module

public import Mathri.Exp.F64.Kernel
public import Mathri.Exp.F64.Red
import Mathri.Exp.F64.Err
public import Mathri.Exp2.F64.Kernel
public import Mathri.Exp2.F64.Spec
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel on FMAs: `(th, fl, sb)`. -/
def efKer64F (E : E64eWords) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let s := ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52)
  let kd := s - d64 wSH52
  let zh := ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x
  let z := ExecFloat.Binary.fma (-kd) (d64 E.wL2L) zh
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t0h := tabF E.W.T0h (sb >>> 6)
  let t0l := tabF E.W.T0l (sb >>> 6)
  let t1h := tabF E.W.T1h sb
  let t1l := tabF E.W.T1l sb
  let th := t0h * t1h
  let tl := ExecFloat.Binary.fma t0h t1h (-th) + (t0h * t1l + t0l * t1h)
  let q := z * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3)) (d64 E.wC2)
  let tz := th * z
  (th, ExecFloat.Binary.fma tz q tz + tl, sb)

/-- The kernel on `x` on top of the context: the tuple `(th, fl, sb)`. -/
def efKer64FIR (E : E64eWords) : Ker64IR := fun {_} =>
  -- s: [s, x]
  .note (.rem "Kernel for e^x: s = 1.5*2^52 + k with k about x*4096/log(2).") <|
  .let_ "s" (.fma64 (v# 0) (.f64 E.wInv) (.f64 wSH52))
  -- kd: [kd, s, x]
  (.let_ "kd" (.sub64 (v# 0) (.f64 wSH52))
  -- zh: [zh, kd, s, x]
  (.note (.rem "Cody-Waite reduction: z = x - k*log(2)/4096.") <|
    .let_ "zh" (.fma64 (.neg64 (v# 0)) (.f64 E.wL2H) (v# 2))
  -- z: [z, zh, kd, s, x]
  (.let_ "z" (.fma64 (.neg64 (v# 1)) (.f64 E.wL2L) (v# 0))
  -- sb: [sb, z, zh, kd, s, x]
  (.note (.rem "T0[i0]*T1[i1] = th + tl is 2^(j/4096), the indices from the low bits of s.") <|
    .let_ "sb" (.bits64 (v# 3))
  -- t0h, t0l, t1h, t1l: [sb, z, …]
  (.let_ "t0h" (tabIR E.W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR E.W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR E.W.T1h (v# 2))
  (.let_ "t1l" (tabIR E.W.T1l (v# 3))
  -- th: [t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "th" (.mul64 (v# 3) (v# 1))
  -- tl: [th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "tl" (.add64
      (.fma64 (v# 4) (v# 2)
        (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 4) (v# 1))
        (.mul64 (v# 3) (v# 2))))
  -- q: [tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.note (.rem "q is about (e^z - 1 - z)/z.") <|
    .let_ "q" (.mul64 (v# 7)
      (.fma64 (v# 7) (.fma64 (v# 7) (.f64 E.wC4) (.f64 E.wC3)) (.f64 E.wC2)))
  -- tz: [q, tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "tz" (.mul64 (v# 2)
      (v# 8))
  -- [tz, q, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.note (.rem "Return (th, fl, sb): th + fl is about the value before scaling by 2^ie.") <|
    .tcons (v# 3)
    (.tcons (.add64 (.fma64 (v# 0) (v# 1) (v# 0))
        (v# 2))
    (.tcons (v# 8) .tnil)))))))))))))))

theorem efKer64FIR_Eval (E : E64eWords) : Ker64IR.Eval (efKer64FIR E) (efKer64F E) := by
  intro pool Γ x ρ
  simp only [efKer64FIR, tabIR, Exp.evalP, Env.get]
  rfl

/-! ## The reduction -/

/-- The constants against `log 2`. -/
private theorem ef64F_consts {inv : ℚ} {M : ℕ} {l2l : ℚ}
    (hinv : 4096 / Mathri.Real.ln2Lo - 1 / 2 ^ 43 ≤ inv ∧
      inv ≤ 4096 / Mathri.Real.ln2Hi + 1 / 2 ^ 43)
    (hl2 : Mathri.Real.ln2Hi / 4096 - 1 / 2 ^ 120 ≤ (M : ℚ) / 2 ^ 65 + l2l ∧
      (M : ℚ) / 2 ^ 65 + l2l ≤ Mathri.Real.ln2Lo / 4096 + 1 / 2 ^ 120) :
    |(inv : ℝ) - 4096 / Real.log 2| ≤ 1 / 2 ^ 43 ∧
      |(M : ℝ) / 2 ^ 65 + l2l - Real.log 2 / 4096| ≤ 1 / 2 ^ 120 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have a1 : 4096 / (Mathri.Real.ln2Hi : ℝ) ≤ 4096 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) Mathri.Real.log2_pos l2
  have a2 : 4096 / Real.log 2 ≤ 4096 / (Mathri.Real.ln2Lo : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hl0 l1
  have i1 : 4096 / (Mathri.Real.ln2Lo : ℝ) - 1 / 2 ^ 43 ≤ inv := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.1; push_cast at this; exact this
  have i2 : (inv : ℝ) ≤ 4096 / (Mathri.Real.ln2Hi : ℝ) + 1 / 2 ^ 43 := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.2; push_cast at this; exact this
  have j1 : (Mathri.Real.ln2Hi : ℝ) / 4096 - 1 / 2 ^ 120 ≤ (M : ℝ) / 2 ^ 65 + l2l := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.1; push_cast at this; exact this
  have j2 : (M : ℝ) / 2 ^ 65 + l2l ≤ (Mathri.Real.ln2Lo : ℝ) / 4096 + 1 / 2 ^ 120 := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.2; push_cast at this; exact this
  constructor
  · rw [abs_le]; constructor
    · linarith only [i1, a2]
    · linarith only [i2, a1]
  · rw [abs_le]; constructor
    · linarith only [j1, l2]
    · linarith only [j2, l1]


set_option maxHeartbeats 1000000 in
/-- `s = RN(x·INV + SH)` (one FMA) is `SH + k` with `k` the integer nearest to `x·INV`. -/
theorem ef64F_s {x c : Binary64} {X C : ℝ} (hx : Fin64 x) (hc : Fin64 (c)) (hXv : val x = X)
    (hCv : val c = C) (hX : |X| ≤ 746) (hC : |C| ≤ 5910) :
    ∃ k : ℤ, |(k : ℝ)| ≤ 4408863 ∧ |(k : ℝ) - X * C| ≤ 1 / 2 + 1 / 2 ^ 30 ∧
      Fin64 (ExecFloat.Binary.fma x c (d64 wSH52) - d64 wSH52) ∧ val (ExecFloat.Binary.fma x c (d64 wSH52) - d64 wSH52) = k ∧
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x c (d64 wSH52)) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  obtain ⟨hSf, hSv⟩ := wSH52_spec
  have hXC : |X * C| ≤ 4408860 := (pm hX hC).trans (by norm_num)
  set p := X * C with hpd
  have hp : |p - X * C| ≤ 1 / 2 ^ 30 := by rw [hpd, sub_self, abs_zero]; norm_num
  have hpa : |p| ≤ 4408861 := by linarith only [hXC]
  set SH : ℝ := 6755399441055744 with hSHd
  have hsf : Fin64 (ExecFloat.Binary.fma x c (d64 wSH52)) := fma_fin hx hc hSf (by
    rw [hSv, hXv, hCv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744),
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    have h2 : (4408860 : ℝ) + 6755399441055744 ≤ 2 ^ (1023 : ℕ) := by norm_num
    linarith only [hXC, h2])
  have hsv : val (ExecFloat.Binary.fma x c (d64 wSH52)) = Model.roundAt fmt (p + SH) := by
    rw [fma_val hsf, hSv, hXv, hCv]
  -- the nearest integer
  set k0 : ℤ := ⌊p + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ p + 1 / 2 := Int.floor_le _
  have hk0b : p + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hpa' := abs_le.1 hpa
  have hk0lo : -4408863 < k0 := by
    have : (-4408863 : ℝ) < k0 := by linarith only [hk0b, hpa'.1]
    exact_mod_cast this
  have hk0hi : k0 < 4408863 := by
    have : (k0 : ℝ) < 4408863 := by linarith only [hk0a, hpa'.2]
    exact_mod_cast this
  have hg : OnGrid (SH + k0) := by
    have := onGrid_int (6755399441055744 + k0) (by rw [abs_lt]; constructor <;> omega)
    rw [hSHd]; push_cast at this; exact this
  have hnear := round_nearest hg (p + SH)
  have hgz : |SH + k0 - (p + SH)| ≤ 1 / 2 := by
    rw [show SH + k0 - (p + SH) = k0 - p by ring, abs_le]
    constructor <;> linarith only [hk0a, hk0b]
  rw [← hsv] at hnear
  have hs1 : |val (ExecFloat.Binary.fma x c (d64 wSH52)) - (p + SH)| ≤ 1 / 2 := hnear.trans hgz
  -- `s` is an integer
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (ExecFloat.Binary.fma x c (d64 wSH52))| := by
    have := (abs_le.1 hs1).1
    have h52 : (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 := by norm_num
    rw [h52, abs_of_nonneg (by rw [hSHd] at this; linarith only [this, hpa'.1])]
    rw [hSHd] at this; linarith only [this, hpa'.1]
  obtain ⟨n, hn⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (p + SH)) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hn
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (ExecFloat.Binary.fma x c (d64 wSH52)) = SH + k := by rw [hn, hkd, hSHd]; push_cast; ring
  have hkp : |(k : ℝ) - p| ≤ 1 / 2 := by
    rw [hsk, show SH + k - (p + SH) = (k : ℝ) - p by ring] at hs1; exact hs1
  have hka : |(k : ℝ)| ≤ 4408863 := by
    have := abs_le_of_sub hkp; linarith only [this, hpa]
  have hk1 : -4408863 ≤ k := by
    have : (-4408863 : ℝ) ≤ k := (abs_le.1 hka).1
    exact_mod_cast this
  have hk2 : k ≤ 4408863 := by
    have : (k : ℝ) ≤ 4408863 := (abs_le.1 hka).2
    exact_mod_cast this
  -- kd = s - SH = k, exactly
  have hkdf : Fin64 (ExecFloat.Binary.fma x c (d64 wSH52) - d64 wSH52) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k - 6755399441055744 = (k : ℝ) by rw [hSHd]; ring,
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    refine hka.trans ?_; norm_num)
  have hkdv : val (ExecFloat.Binary.fma x c (d64 wSH52) - d64 wSH52) = k := by
    have e : val (ExecFloat.Binary.fma x c (d64 wSH52)) - val (d64 wSH52) = k := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [e]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega)), e]
  refine ⟨k, hka, ?_, hkdf, hkdv, ?_⟩
  · have e : (k : ℝ) - X * C = ((k : ℝ) - p) + (p - X * C) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hkp, hp]
  · have := toNatBits_mod_normal (ExecFloat.Binary.fma x c (d64 wSH52)) hsf n 0
      (by rw [hn, zpow_zero, mul_one]) (by omega) (by omega) (by norm_num)
    rw [this]; omega


/-- The real part of the reduction: `z = x - k·log 2/4096` and the bounds on it. -/
private theorem ef64F_zt {X L Y : ℝ} {k : ℤ} (hL1 : 6931 / 10000 < L) (hL2 : L < 6932 / 10000)
    (hY : X = L * Y) (hk : |(k : ℝ) - 4096 * Y| ≤ 1 / 2 + 1 / 2 ^ 29) :
    |X - k * L / 4096| ≤ 6932 / 10000 / 4096 * (1 / 2 + 1 / 2 ^ 29) ∧
      (k ≠ 0 → 1 / 16384 ≤ |X|) := by
  have e : X - k * L / 4096 = L / 4096 * (4096 * Y - k) := by rw [hY]; ring
  constructor
  · rw [e, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L / 4096), abs_sub_comm]
    exact mul_le_mul (by linarith only [hL2]) hk (abs_nonneg _) (by norm_num)
  · intro hk0
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have h1 : 1 / 2 - 1 / 2 ^ 29 ≤ |4096 * Y| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (4096 * Y); linarith only [this, hk1, hk]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4096)] at h1
    rw [hY, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L)]
    have := mul_le_mul hL1.le (show (1 / 2 - 1 / 2 ^ 29) / 4096 ≤ |Y| by linarith only [h1])
      (by norm_num) (by linarith only [hL1])
    linarith only [this]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The integer `k` of the reduction, with `kd = k`, and the real bounds on `x - k·log 2/4096`. -/
theorem ef64F_k {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l : ℚ} (hR : Ef64RedInst E inv M l2l)
    {x : Binary64} (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x)
    (hhi : val x < 1024 * Real.log 2) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧ |(k : ℝ)| ≤ 4408863 ∧
      Fin64 (ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) - d64 wSH52) ∧
      val (ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) - d64 wSH52) = k ∧
      |val x - k * Real.log 2 / 4096| ≤ 6932 / 10000 / 4096 * (1 / 2 + 1 / 2 ^ 29) ∧
      (k ≠ 0 → 1 / 16384 ≤ |val x|) ∧
      |(k : ℝ) - 4096 * (val x / Real.log 2)| ≤ 1 / 2 + 1 / 2 ^ 29 ∧
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52)) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  set X := val x with hXd
  set L := Real.log 2 with hLd
  have hL1 : 6931 / 10000 < L := by have := Real.log_two_gt_d9; linarith only [this]
  have hL2 : L < 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have hdec := hR.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨fI, vI⟩ := of_decodes d1
  obtain ⟨fH, vH⟩ := of_decodes d2
  obtain ⟨fL, vL⟩ := of_decodes d3
  push_cast at vH
  obtain ⟨hinv, hl2⟩ := ef64F_consts hR.inv hR.l2
  rw [← hLd] at hinv hl2
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 67 := by
    have := (Rat.cast_le (K := ℝ)).2 hR.l2l_le; push_cast at this; exact this
  have hXa : |X| ≤ 746 := by
    rw [abs_le]; constructor
    · have := mul_lt_mul_of_neg_left hL2 (by norm_num : (-1075 : ℝ) < 0)
      linarith only [this, hlo]
    · have := mul_lt_mul_of_pos_left hL2 (by norm_num : (0 : ℝ) < 1024)
      linarith only [this, hhi]
  have h4L : 4096 / L < 59097 / 10 := by
    rw [div_lt_iff₀ (by linarith only [hL1])]; linarith only [hL1]
  have h4L0 : 0 < 4096 / L := div_pos (by norm_num) (by linarith only [hL1])
  have hIa : |(inv : ℝ)| ≤ 5910 := by
    have := abs_le.1 hinv
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, h4L, h4L0]
  obtain ⟨k, hka, hkXC, hkdf, hkdv, hmod⟩ := ef64F_s hx fI rfl vI hXa hIa
  set kd := ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) - d64 wSH52 with hkdd
  -- k against X/L
  set Y := X / L with hYd
  have hY : X = L * Y := by rw [hYd]; field_simp
  have hXY : X * (4096 / L) = 4096 * Y := by rw [hYd]; ring
  have hk : |(k : ℝ) - 4096 * Y| ≤ 1 / 2 + 1 / 2 ^ 29 := by
    have h1 : |X * inv - X * (4096 / L)| ≤ 746 * (1 / 2 ^ 43) := by
      rw [← mul_sub]; exact pm hXa hinv
    have e : (k : ℝ) - 4096 * Y = ((k : ℝ) - X * inv) + (X * inv - X * (4096 / L)) := by
      rw [← hXY]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hkXC, h1]
  have hYlo : -1075 < Y := by rw [hYd, lt_div_iff₀ (by linarith only [hL1])]; exact hlo
  have hYhi : Y < 1024 := by rw [hYd, div_lt_iff₀ (by linarith only [hL1])]; exact hhi
  have hk1 : -4403200 ≤ k := by
    have : (-4403201 : ℝ) < k := by have := (abs_le.1 hk).1; linarith only [this, hYlo]
    have : (-4403201 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 4194304 := by
    have : (k : ℝ) < 4194305 := by have := (abs_le.1 hk).2; linarith only [this, hYhi]
    have : k < (4194305 : ℤ) := by exact_mod_cast this
    omega
  obtain ⟨hzt, hbig⟩ := ef64F_zt hL1 hL2 hY hk
  exact ⟨k, hk1, hk2, hka, hkdf, hkdv, hzt, hbig, hk, hmod⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem ef64F_red {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l : ℚ} (hR : Ef64RedInst E inv M l2l)
    {x : Binary64} (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x)
    (hhi : val x < 1024 * Real.log 2) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧
      Fin64 (ExecFloat.Binary.fma (-(ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) - d64 wSH52)) (d64 E.wL2L)
        (ExecFloat.Binary.fma (-(ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) - d64 wSH52)) (d64 E.wL2H) x)) ∧
      |val (ExecFloat.Binary.fma (-(ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) - d64 wSH52)) (d64 E.wL2L)
        (ExecFloat.Binary.fma (-(ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) - d64 wSH52)) (d64 E.wL2H) x)) -
          (val x - k * Real.log 2 / 4096)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 96 ∧
      |val x - k * Real.log 2 / 4096| ≤ 6932 / 10000 / 4096 * (1 / 2 + 1 / 2 ^ 29) ∧
      |(k : ℝ) - 4096 * (val x / Real.log 2)| ≤ 1 / 2 + 1 / 2 ^ 29 ∧
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52)) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  obtain ⟨k, hk1, hk2, hka, hkdf, hkdv, hzt, hbig, hk, hmod⟩ := ef64F_k hR hx hlo hhi
  set X := val x with hXd
  set L := Real.log 2 with hLd
  set kd := ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) - d64 wSH52 with hkdd
  have hdec := hR.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨-, d2⟩, d3⟩ := hdec
  obtain ⟨fH, vH⟩ := of_decodes d2
  obtain ⟨fL, vL⟩ := of_decodes d3
  push_cast at vH
  obtain ⟨-, hl2⟩ := ef64F_consts hR.inv hR.l2
  rw [← hLd] at hl2
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 67 := by
    have := (Rat.cast_le (K := ℝ)).2 hR.l2l_le; push_cast at this; exact this
  -- zh = x - k·L2H, exactly
  have hkdn : val (-kd) = -k := by rw [val_neg hkdf, hkdv]
  have hdl : |(k : ℝ) * (L / 4096 - ((M : ℝ) / 2 ^ 65 + l2l))| ≤ 4408863 * (1 / 2 ^ 120) := by
    refine pm hka ?_; rw [abs_sub_comm]; exact hl2
  have hdh : |(k : ℝ) * (L / 4096 - (M : ℝ) / 2 ^ 65)| ≤ 4408863 * (1 / 2 ^ 67 + 1 / 2 ^ 120) := by
    refine pm hka ?_
    have e : L / 4096 - (M : ℝ) / 2 ^ 65 = -((M : ℝ) / 2 ^ 65 + l2l - L / 4096) + l2l := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [hl2, hl2l]
  have ezh : -(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X =
      (X - k * L / 4096) + k * (L / 4096 - (M : ℝ) / 2 ^ 65) := by ring
  have hzha : |-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X| < 1 / 8192 := by
    rw [ezh]; refine lt_of_le_of_lt (abs_add_le _ _) ?_; linarith only [hzt, hdh]
  have hzhf : Fin64 (ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x) :=
    fma_fin (neg_fin hkdf) fH hx (by
      rw [hkdn, vH]; refine hzha.le.trans ?_
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hzhv : val (ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x) =
      -(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X := by
    rw [fma_exact hzhf (by rw [hkdn, vH]; exact ef64_zh_grid (onGrid_val hx) k M hzha hbig), hkdn,
      vH]
  -- z
  set zh := ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x with hzhd
  have ez : -(k : ℝ) * l2l + (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X) =
      (X - k * L / 4096) + k * (L / 4096 - ((M : ℝ) / 2 ^ 65 + l2l)) := by ring
  have hza : |-(k : ℝ) * l2l + (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X)| ≤ 1 / 8192 := by
    rw [ez]; refine (abs_add_le _ _).trans ?_; linarith only [hzt, hdl]
  have hzf : Fin64 (ExecFloat.Binary.fma (-kd) (d64 E.wL2L) zh) :=
    fma_fin (neg_fin hkdf) fL hzhf (by
      rw [hkdn, vL, hzhv]; refine hza.trans ?_
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hzv := fma_val hzf
  rw [hkdn, vL, hzhv] at hzv
  have hr := rnd_m13 hza
  rw [← hzv] at hr
  refine ⟨k, hk1, hk2, hzf, ?_, hzt, ?_, hmod⟩
  · have e : val (ExecFloat.Binary.fma (-kd) (d64 E.wL2L) zh) - (X - k * L / 4096) =
        (val (ExecFloat.Binary.fma (-kd) (d64 E.wL2L) zh) -
          (-(k : ℝ) * l2l + (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X))) +
          k * (L / 4096 - ((M : ℝ) / 2 ^ 65 + l2l)) := by rw [ez]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hr, hdl]
  · exact hk


/-! ## The polynomial and the kernel -/

set_option maxHeartbeats 1000000 in
/-- The polynomial `q = z·fma(z, fma(z, C4, C3), C2)`: finite, within `2^-66` of the exact one, and that
within `3·2^-68` of `e^zt - 1` for `zt` within `2^-67 + 2^-72` of `z`. -/
theorem ef64PolyF {E : E64eWords} {c3 c4 : ℚ}
    (hdec : (decodes E.wC2 (1 / 2) && decodes E.wC3 c3 && decodes E.wC4 c4) = true)
    (hc3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50) (hc4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 50)
    {z : Binary64} (hzf : Fin64 z) (hz : |val z| ≤ 7 / 81920) {zt : ℝ}
    (hzz : |val z - zt| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 72) (hzt : |zt| ≤ 1 / 8192) :
    Fin64 (z * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3)) (d64 E.wC2)) ∧
      |val (z * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3)) (d64 E.wC2)) -
        (1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)| ≤ 1 / 2 ^ 66 ∧
      |1 / 2 * val z + (c3 : ℝ) * val z ^ 2 + c4 * val z ^ 3| ≤ 1 / 20000 ∧
      |val z * (1 + (1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)) - (Real.exp zt - 1)| ≤
        3 / 2 ^ 68 := by
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d2, d3⟩, d4⟩ := hdec
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  push_cast at v2
  have r3 : |(c3 : ℝ) - 1 / 6| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ) - 1 / 24| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b2 : |val (d64 E.wC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 E.wC3)| ≤ 17 / 100 := by
    rw [v3]; have := abs_le_of_sub r3; norm_num at this ⊢; linarith only [this]
  have b4 : |val (d64 E.wC4)| ≤ 1 / 20 := by
    rw [v4]; have := abs_le_of_sub r4; norm_num at this ⊢; linarith only [this]
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  obtain ⟨g3, e3, a3⟩ := rn_fma hzf f4 f3 hz1 b4 b3 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rn_fma hzf g3 f2 hz1 a3 b2 (by norm_num)
  obtain ⟨g0, e0, -⟩ := rn_mul hzf g1 hz1 a1 (by norm_num)
  have b3' := b3; have b4' := b4
  rw [v3] at b3'; rw [v4] at b4'
  have e3' : |val (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3)) - ((c3 : ℝ) + val z * c4)| ≤
      u * |(c3 : ℝ) + val z * c4| + η := by
    have h := e3; simp only [v4, v3] at h
    rwa [add_comm (val z * (c4 : ℝ))] at h
  have e1' : |val (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3)) (d64 E.wC2)) -
      (1 / 2 + val z * val (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3)))| ≤
      u * |1 / 2 + val z * val (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3))| + η := by
    have h := e1; simp only [v2] at h
    rwa [add_comm (val z * val (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3)))] at h
  rw [v2] at b2
  obtain ⟨hs, hsa⟩ := ef64P_real hz b2 b3' b4'
    (q4 := val z * c4) (by rw [sub_self, abs_zero]; positivity) (weaken_η e3')
    (q2 := val z * val (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3)))
    (by rw [sub_self, abs_zero]; positivity) (weaken_η e1') (weaken_η e0)
  exact ⟨g0, hs, hsa, ef64_hE hzz hzt (ef64Approx hz r3 r4)⟩


set_option maxHeartbeats 1000000 in
/-- The last operations: `tz = th·z`, `m = fma(tz, q, tz)`, `fl = m + tl`, and the kernel's error. -/
private theorem ef64FlF {th tl z q : Binary64} {T sex Ez : ℝ} (fth : Fin64 th) (ftl : Fin64 tl)
    (fz : Fin64 z) (fq : Fin64 q) (h1 : 1 ≤ val th) (h2 : val th ≤ 2)
    (htl : |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |val th + val tl - T| ≤ 1 / 2 ^ 70) (hz : |val z| ≤ 7 / 81920)
    (hss : |val q - sex| ≤ 1 / 2 ^ 66) (hsa : |sex| ≤ 1 / 20000)
    (hE : |val z * (1 + sex) - Ez| ≤ 3 / 2 ^ 68) :
    Fin64 (ExecFloat.Binary.fma (th * z) q (th * z) + tl) ∧
      |val th + val (ExecFloat.Binary.fma (th * z) q (th * z) + tl) - T * (1 + Ez)| ≤
        44 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |val (ExecFloat.Binary.fma (th * z) q (th * z) + tl)| ≤ T * (1 + Ez) / 2 ^ 12 := by
  have htha : |val th| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val th by linarith only [h1])]; exact h2
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  have hqa : |val q| ≤ 1 := by
    have := abs_le_of_sub hss; linarith only [this, hsa]
  have htla : |val tl| ≤ 1 := by linarith only [htl, h2]
  obtain ⟨g1, e1, a1⟩ := rn_mul fth fz htha hz1 (by norm_num)
  replace a1 : |val (th * z)| ≤ 5 := a1.trans (by norm_num)
  have hthz : |val th * val z| ≤ 1 / 4096 :=
    (pm htha hz).trans (by norm_num)
  have e1' : |val (th * z) - val th * val z| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200 := by
    rw [mul_val g1]; exact rnd_m12 hthz
  have hm : |val (th * z) * val q + val (th * z)| ≤ 5 * 2 + 5 := by
    refine (abs_add_le _ _).trans ?_
    have := pm a1 hqa; linarith only [this, a1]
  have g2 : Fin64 (ExecFloat.Binary.fma (th * z) q (th * z)) := fma_fin g1 fq g1 (hm.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
  have hm' : val (th * z) * val q + val (th * z) = val (th * z) * (1 + val q) := by ring
  have v2 : val (ExecFloat.Binary.fma (th * z) q (th * z)) =
      Model.roundAt fmt (val (th * z) * (1 + val q)) := by rw [fma_val g2, hm']
  have e2 : |val (ExecFloat.Binary.fma (th * z) q (th * z)) - val (th * z) * (1 + val q)| ≤
      1 / 9007199254740992 * |val (th * z) * (1 + val q)| + 1 / 2 ^ 200 := by
    rw [v2]; exact weaken_η (roundAt_err _)
  have e2' : |val (th * z) * (1 + val q)| ≤ 1 / 8192 →
      |val (ExecFloat.Binary.fma (th * z) q (th * z)) - val (th * z) * (1 + val q)| ≤
        1 / 2 ^ 67 + 1 / 2 ^ 200 := fun h => by rw [v2]; exact rnd_m13 h
  have a2 : |val (ExecFloat.Binary.fma (th * z) q (th * z))| ≤ 30 := by
    have := abs_le_of_sub e2
    have h3 : |val (th * z) * (1 + val q)| ≤ 5 * 2 := pm a1 ((abs_add_le _ _).trans (by
      rw [abs_one]; linarith only [hqa]))
    linarith only [this, h3]
  obtain ⟨g3, e3, -⟩ := rn_add g2 ftl a2 htla (by norm_num)
  have e3' : |val (ExecFloat.Binary.fma (th * z) q (th * z)) + val tl| ≤ 1 / 8192 →
      |val (ExecFloat.Binary.fma (th * z) q (th * z) + tl) -
        (val (ExecFloat.Binary.fma (th * z) q (th * z)) + val tl)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 200 :=
    fun h => by rw [add_val g3]; exact rnd_m13 h
  obtain ⟨r1, r2⟩ := ef64Main_real h1 htl hH hz hss hsa hE (weaken_η e1) e1' (e2.trans (by norm_num))
    (fun h => (e2' (by linarith only [h])).trans (by norm_num))
    (weaken_η e3) e3'
  exact ⟨g3, r1, r2⟩


set_option maxHeartbeats 1000000 in
/-- **The kernel** keeps the promise of `exp2`'s kernels on `x/log 2`. -/
theorem efKer64F_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {x : Binary64} (hx : Fin64 x)
    (hlo : -1075 * Real.log 2 < val x) (hhi : val x < 1024 * Real.log 2) :
    E64KerOK (val x / Real.log 2) (efKer64F E x) := by
  obtain ⟨a1, a2, a3, a4, hB⟩ := hI.base
  obtain ⟨k, hk1, hk2, hzf, hzz, hzt, hkY, hmod⟩ := ef64F_red hI.red hx hlo hhi
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52))) k hk1 hk2 hmod
  obtain ⟨hl0, -, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨hl0', -, -⟩ := e64Tab_spec (by norm_num) hB.tab1
  obtain ⟨-, hl1, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨-, hl1', -⟩ := e64Tab_spec (by norm_num) hB.tab1
  set kd := ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) - d64 wSH52 with hkdd
  set z := ExecFloat.Binary.fma (-kd) (d64 E.wL2L) (ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x)
    with hzd
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52))) with hsbd
  have t0 : tabF E.W.T0h (sb >>> 6) = tabW E.W.T0h i0 := by unfold tabF; rw [hl0, hx0]
  have t0' : tabF E.W.T0l (sb >>> 6) = tabW E.W.T0l i0 := by unfold tabF; rw [hl1, hx0]
  have t1 : tabF E.W.T1h sb = tabW E.W.T1h i1 := by unfold tabF; rw [hl0', hx1]
  have t1' : tabF E.W.T1l sb = tabW E.W.T1l i1 := by unfold tabF; rw [hl1', hx1]
  set th := tabW E.W.T0h i0 * tabW E.W.T1h i1 with hthd
  set tl := e64TlF (tabW E.W.T0h i0) (tabW E.W.T0l i0) (tabW E.W.T1h i1) (tabW E.W.T1l i1)
    with htld
  set q := z * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3)) (d64 E.wC2) with hqd
  have hK : efKer64F E x = (th, ExecFloat.Binary.fma (th * z) q (th * z) + tl, sb) := by
    simp only [efKer64F]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := e64Tab_prod hB hi0 hi1
  set zt := val x - k * Real.log 2 / 4096 with hztd
  have hz : |val z| ≤ 7 / 81920 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  have hzt' : |zt| ≤ 1 / 8192 := by linarith only [hzt]
  obtain ⟨fq, hss, hsa, hE⟩ := ef64PolyF hI.dec hI.c3 hI.c4 hzf hz (hzz.trans (by norm_num)) hzt'
  obtain ⟨ffl, hfl, hfla⟩ := ef64FlF fth ftl hzf fq h1 h2 htl (hH.trans (by norm_num)) hz hss hsa hE
  -- `x/log 2 - ie = i0/64 + i1/4096 + zt/log 2`
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x / Real.log 2 - ie = (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt / Real.log 2 := by
    rw [hztd, hkr]; field_simp; ring
  have h2X : (2 : ℝ) ^ (val x / Real.log 2 - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (1 + (Real.exp zt - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.exp_eq_two_rpow zt]
    ring
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨hk3, hk4⟩ := abs_le.1 hkY
  refine ⟨ie, ?_, ?_, hsc, fth, ffl, ?_, ?_⟩
  · linarith only [hk3, hkr, hi0r, hi1r]
  · linarith only [hk4, hkr, hi0p, hi1p]
  · rw [h2X]; exact hfl
  · rw [h2X]; exact hfla

end Mathri.Exp
