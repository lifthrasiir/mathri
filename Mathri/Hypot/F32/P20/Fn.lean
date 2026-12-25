/-
`hypotf` within `2^20` ulp: `α·max(|x|, |y|) + β·min(|x|, |y|)` in binary32 (`hypotfP20_spec`).

The larger and the smaller are taken by their words (`Mathri.Hypot.F32.hiW`), and the smaller not below
`2^-24` of the larger (`clampW`): `β·min` never underflows beside a normal `max`, which an x86 takes a
hundred cycles for. That moves the norm by less than `h/2^24`.

The line is `Mathri.Hypot.ab_real`, within `h/25`; binary32 adds `h/2^21` and `2^-148`
(`Mathri.Hypot.F32.dot_spec`), and `2^24·(1/25 + 2^-20) + 2 < 2^20`. Near the largest finite value the
last addition may give `+∞`, where `Mathri.Hypot.F32.coarse_spec` allows it.
-/
module

public import Mathri.Hypot.F32.Coarse
public import Mathri.Hypot.F32.Dot
public import Mathri.Hypot.F32.Words
public import Mathri.Hypot.Lines
import Mathri.F32.Decode
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `α = 62943/65536` in binary32. -/
def wAlphaF : Nat := 0x3f75df00

/-- `β = 3259/8192` in binary32. -/
def wBetaF : Nat := 0x3ecbb000

/-- The line `A·M + B·m` of the coefficient words `wa`, `wb`. -/
def lineF32 (wa wb : Nat) (M m : Binary32) : Binary32 :=
  (ExecFloat.Binary.ofNatBits wa : Binary32) * M + (ExecFloat.Binary.ofNatBits wb : Binary32) * m

/-- `24·2^23`. -/
def wClampP20 : BitVec 32 := 0x0c000000#32

/-- The kernel: `α·max + β·min` of `|x|` and `|y|`. -/
def abK (x y : Binary32) : Binary32 :=
  lineF32 wAlphaF wBetaF (ExecFloat.Binary.ofNatBits (hiW (wAbs x) (wAbs y)).toNat)
    (ExecFloat.Binary.ofNatBits (clampW wClampP20 (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))).toNat)

/-- `hypot` within `2^20` ulp. -/
def hypotfP20 : Binary32 → Binary32 → Binary32 := hShell abK

set_option maxRecDepth 8000 in
/-- The kernel on `M ≥ m ≥ 0`. -/
private theorem ab_core {M m : Binary32} (fM : Fin32 M) (fm : Fin32 m) (hm0 : 0 ≤ val m)
    (hmM : val m ≤ val M) :
    (Fin32 (lineF32 wAlphaF wBetaF M m) ∧ |val (lineF32 wAlphaF wBetaF M m) - norm (val M) (val m)| ≤
        (1 / 25 + 1 / 2 ^ 21) * norm (val M) (val m) + 2 * 2 ^ (-149 : ℤ)) ∨
      (lineF32 wAlphaF wBetaF M m = inf32 ∧
        max32 < (1 + (1 / 25 + 1 / 2 ^ 21)) * norm (val M) (val m) + 2 * 2 ^ (-149 : ℤ)) := by
  obtain ⟨fα, vα⟩ := of_decodes (w := wAlphaF) (q := 62943 / 65536) (by decide +kernel)
  obtain ⟨fβ, vβ⟩ := of_decodes (w := wBetaF) (q := 3259 / 8192) (by decide +kernel)
  push_cast at vα vβ
  have hd := dot_spec fM fm hm0 hmM fα fβ (by rw [vα]; norm_num) (by rw [vα]; norm_num)
    (by rw [vβ]; norm_num) (by rw [vβ]; norm_num)
  rw [vα, vβ] at hd
  have hab := abs_le.1 (ab_real hm0 hmM)
  have hη := eta_two
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hh0 : 0 ≤ norm (val M) (val m) := Real.sqrt_nonneg _
  unfold norm at hh0 ⊢
  rw [max32_eq]
  unfold lineF32
  generalize Real.sqrt (val M ^ 2 + val m ^ 2) = h at *
  generalize 62943 / 65536 * val M + 3259 / 8192 * val m = S at *
  generalize (2 : ℝ) ^ (-149 : ℤ) = a at *
  generalize η = e0 at *
  rcases hd with ⟨f, -, e⟩ | ⟨hi, hgt⟩
  · left
    refine ⟨f, ?_⟩
    have e' := abs_le.1 e
    generalize val _ = z at e'
    rw [abs_le]; constructor
    · linarith only [e'.1, hab.1, hab.2, hη, hh0]
    · linarith only [e'.2, hab.1, hab.2, hη, hh0]
  · right
    refine ⟨hi, ?_⟩
    generalize (Model.posMaxFinite fmt).toReal = P at hgt ⊢
    linarith only [hgt, hab.2, hη, hh0, hη0]

/-- A word `24·2^23` lower is at most `2^-23` of the value. -/
private theorem clamp_le {h : ℕ} (h1 : 24 * 2 ^ 23 < h) :
    wordVal (h - 24 * 2 ^ 23) ≤ wordVal h / 2 ^ 23 := by
  rw [wordVal_normal (n := h) (by omega)]
  have a := (wordAbs32_bounds h).1
  obtain ⟨d, hd⟩ : ∃ d, h / 2 ^ 23 = d + 23 := ⟨h / 2 ^ 23 - 23, by omega⟩
  have b := wordVal_le (show h - 24 * 2 ^ 23 ≤ d * 2 ^ 23 by omega)
  refine b.trans ?_
  rw [wordVal_normal (by omega)]
  rw [hd] at a
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right a (by norm_num))
  unfold wordAbs32
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), add_zero, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
  congr 1; push_cast; ring

/-- The clamp moves the norm by at most `2^-24` of it. -/
private theorem norm_clamp {X Y Y' : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h1 : Y ≤ Y') (h2 : Y' ≤ X / 2 ^ 23) :
    norm X Y ≤ norm X Y' ∧ norm X Y' ≤ norm X Y * (1 + 1 / 2 ^ 24) := by
  refine ⟨Real.sqrt_le_sqrt (by linarith only [pow_le_pow_left₀ hY h1 2]), ?_⟩
  have hN : X ≤ norm X Y := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg Y])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hN (by norm_num))
  unfold norm
  rw [Real.sqrt_le_left (mul_nonneg hX (by norm_num))]
  have := pow_le_pow_left₀ (hY.trans h1) h2 2
  have q := sq_nonneg X
  have e : (X * (1 + 1 / 2 ^ 24)) ^ 2 = X ^ 2 * (1 + 1 / 2 ^ 24) ^ 2 := by ring
  have e2 : (X / 2 ^ 23) ^ 2 = X ^ 2 / 2 ^ 46 := by ring
  rw [e]; rw [e2] at this
  norm_num at this ⊢
  linarith only [this, q]

set_option maxRecDepth 8000 in
private theorem abK_spec {x y : Binary32} (hx : Fin32 x) (hy : Fin32 y) :
    (Fin32 (abK x y) ∧ |val (abK x y) - norm (val x) (val y)| ≤
        (1 / 25 + 1 / 2 ^ 20) * norm (val x) (val y) + 2 * 2 ^ (-149 : ℤ)) ∨
      (abK x y = inf32 ∧
        max32 < (1 + (1 / 25 + 1 / 2 ^ 20)) * norm (val x) (val y) + 2 * 2 ^ (-149 : ℤ)) := by
  have hh := (fin_iff_hi x y).2 ⟨hx, hy⟩
  have hlh := lo_le_hi (wAbs x) (wAbs y)
  rw [norm_sorted hx hy]
  unfold abK
  generalize hiW (wAbs x) (wAbs y) = h at *
  generalize loW (wAbs x) (wAbs y) = l at *
  have hc := clampW_spec (K := wClampP20) (k := 24) rfl (by norm_num) hlh (by omega)
  have hL : (clampW wClampP20 l h).toNat ≤ h.toNat := by
    rcases hc with ⟨e, -⟩ | ⟨e, -, -⟩ <;> rw [e] <;> omega
  obtain ⟨fM, vM⟩ := val_word32 hh
  obtain ⟨fm, vm⟩ := val_word32 (hL.trans_lt hh)
  have key := ab_core fM fm (by rw [vm]; exact wordVal_nonneg _) (by rw [vm, vM]; exact wordVal_le hL)
  rw [vM, vm] at key
  have hN : norm (wordVal h.toNat) (wordVal l.toNat) ≤
        norm (wordVal h.toNat) (wordVal (clampW wClampP20 l h).toNat) ∧
      norm (wordVal h.toNat) (wordVal (clampW wClampP20 l h).toNat) ≤
        norm (wordVal h.toNat) (wordVal l.toNat) * (1 + 1 / 2 ^ 24) := by
    rcases hc with ⟨e, -⟩ | ⟨e, c1, c2⟩
    · rw [e]
      have : 0 ≤ norm (wordVal h.toNat) (wordVal l.toNat) := Real.sqrt_nonneg _
      exact ⟨le_rfl, by linarith only [this]⟩
    · have k := clamp_le c1
      rw [← e] at k
      exact norm_clamp (wordVal_nonneg _) (wordVal_nonneg _) (wordVal_lt c2).le k
  have n0 : 0 ≤ norm (wordVal h.toNat) (wordVal l.toNat) := Real.sqrt_nonneg _
  generalize norm (wordVal h.toNat) (wordVal l.toNat) = N at *
  generalize norm (wordVal h.toNat) (wordVal (clampW wClampP20 l h).toNat) = N' at *
  obtain ⟨n1, n2⟩ := hN
  rcases key with ⟨f, e⟩ | ⟨i, e⟩
  · refine .inl ⟨f, ?_⟩
    have e' := abs_le.1 e
    rw [abs_le]; constructor
    · linarith only [e'.1, n1, n2, n0]
    · linarith only [e'.2, n1, n2, n0]
  · exact .inr ⟨i, by linarith only [e, n1, n2, n0]⟩

set_option maxRecDepth 8000 in
/-- **`hypot` within `2^20` ulp.** -/
theorem hypotfP20_spec : HypotSpec32 hypotfP20 20 := by
  refine coarse_spec (ε := 1 / 25 + 1 / 2 ^ 20) (K := 2) (fun x y hx hy => abK_spec hx hy) ?_
    (by norm_num) (by norm_num) (by norm_num)
  intro x y hx hy hx0 hy0
  have z : ∀ {v : Binary32}, Fin32 v → val v = 0 → wAbs v = 0#32 := fun f h => by
    have e := abs_val_wAbs f
    rw [h, abs_zero] at e
    apply BitVec.eq_of_toNat_eq
    by_contra hc
    exact absurd (wordVal_lt (Nat.pos_of_ne_zero hc)) (not_lt.2 (e ▸ wordVal_nonneg _))
  unfold abK
  rw [z hx hx0, z hy hy0]
  decide

end Mathri.Hypot.F32
