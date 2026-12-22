/-
The binary32 `tgamma`'s finite inputs without a pole, by path (`Mathri.Tgamma.Path`):

* `ker_spec`: on the kernel's path (`onKer`), `x` lies in the axiom's domain (but for the integers
  `1 … 14`), and the binary64 to round is within `kerB(x)·|Γ(x)|` of `Γ(x)`, of magnitude at most
  `2^128 - 2^105` (so its rounding stays finite);
* `off_spec`: on every other path, its rounding is the rounding of `Γ(x)` in every mode.
-/
module

public import Mathri.Tgamma.F32.Kernel
public import Mathri.Tgamma.F32.Tiny
public import Mathri.Tgamma.F32.Bound
public import Mathri.Tgamma.F32.Cell
public import Mathri.F32.Directed
import Mathri.Tgamma.F32.Path
import Mathri.Tgamma.F32.Sign
import Mathri.Tgamma.F32.Ovf
import Mathri.Tgamma.F32.Pow2
import Mathri.Real.GammaBounds
import Mathri.F32.Cmp
import Mathri.F32.Cell
import Mathri.F32.CellNeg
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (TMod)
open Mathri.Pow (yShift)

set_option exponentiation.threshold 2000

/-- The relative accuracy of the kernel at `x` (`Mathri.TMD.tgB`). -/
noncomputable def kerB (x : ℝ) : ℝ :=
  if |x| < 1 / 2 ^ 18 then 1 / 2 ^ 50 else if -5 / 2 ≤ x ∧ x < 13 / 2 then 1 / 2 ^ 48 else 1 / 2 ^ 46

/-- The accuracy of the kernel at `x` with a polynomial of relative error `ep` (`PolyOKe`). -/
noncomputable def kerBe (ep : ℝ) (x : ℝ) : ℝ := kerB x + 2 * (ep - 11 / 2 ^ 53)

/-! ## Words and values -/

theorem vXHI : F32.wordAbs32 wXHI = 574097 / 16384 := by unfold F32.wordAbs32 wXHI; norm_num
private theorem vNeg : F32.wordAbs32 wNeg = 85 / 2 := by unfold F32.wordAbs32 wNeg; norm_num
private theorem vPow2 : F32.wordAbs32 wPow2 = 1 / 2 ^ 40 := by unfold F32.wordAbs32 wPow2; norm_num
private theorem vSmall : F32.wordAbs32 wSmall = 1 / 2 ^ 18 := by
  unfold F32.wordAbs32 wSmall; norm_num
private theorem vMin : F32.wordAbs32 (2 ^ 23) = 1 / 2 ^ 126 := by unfold F32.wordAbs32; norm_num

/-- A subnormal magnitude word `a` is `|x| = a·2^-149`. -/
private theorem sub_abs {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23) :
    |F32.val x| = (ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) * (1 / 2 ^ 149) := by
  have hw := F32.bits32_lt x
  rw [F32.val_of_word_sub x (by omega), abs_mul, abs_mul]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity),
    show ExecFloat.Binary.toNatBits x % 2 ^ 23 = ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega]
  norm_num

/-- Comparing `|x|` with a normal constant word. -/
private theorem cmp_lt {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |F32.val x| < F32.wordAbs32 c :=
  (F32.word_cmp32 hx hc).1 h

theorem cmp_ge {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : F32.wordAbs32 c ≤ |F32.val x| := by
  rcases h.eq_or_lt with h' | h'
  · exact ((F32.word_cmp32 hx hc).2.1 h'.symm).ge
  · exact ((F32.word_cmp32 hx hc).2.2 h').le

/-- `|x| ≤ 2^-128` exactly below the word `0x00200001`. -/
theorem sub128_iff {x : Binary32} (hx : F32.Fin32 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x00200001 ↔ |F32.val x| ≤ 1 / 2 ^ 128 := by
  constructor
  · intro h
    rw [sub_abs (by omega)]
    have : ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) ≤ 2 ^ 21 := by
      exact_mod_cast (show ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 2 ^ 21 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 2 ^ 149 by norm_num)
    norm_num at this ⊢; linarith only [this]
  · intro h; by_contra h'; push Not at h'
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) (2 ^ 23) with h2 | h2
    · rw [sub_abs h2] at h
      have : ((2 ^ 21 + 1 : ℕ) : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ 21 + 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega)
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 2 ^ 149 by norm_num)
      norm_num at this h; linarith only [this, h]
    · have := cmp_ge hx (le_refl _) h2
      rw [vMin] at this
      have : (1 : ℝ) / 2 ^ 128 < 1 / 2 ^ 126 := by norm_num
      linarith

/-- The powers of two `2^-e`, `41 ≤ e ≤ 127`, by their words. -/
theorem pow2_word {x : Binary32} (hx : F32.Fin32 x)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wPow2)
    (h2 : 0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 = 0 ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x00400000) :
    ∃ e : ℕ, 41 ≤ e ∧ e ≤ 127 ∧ |F32.val x| = 1 / 2 ^ e := by
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 31 with ha
  rcases Nat.lt_or_ge a (2 ^ 23) with hs | hs
  · have h4 : a = 0x00400000 := by rcases h3 with h | h <;> omega
    refine ⟨127, by norm_num, le_refl _, ?_⟩
    rw [sub_abs (by omega), ← ha, h4]; norm_num
  · have hm : a % 2 ^ 23 = 0 := by rcases h3 with h | h <;> omega
    rw [F32.abs_val_word hx hs]
    unfold F32.wordAbs32
    rw [hm]
    unfold wPow2 at h1
    have hb1 : 1 ≤ a / 2 ^ 23 := by omega
    have hb2 : a / 2 ^ 23 ≤ 86 := by omega
    refine ⟨127 - a / 2 ^ 23, by omega, by omega, ?_⟩
    have : ((a / 2 ^ 23 : ℕ) : ℤ) - 150 = -((127 - a / 2 ^ 23 : ℕ) : ℤ) - 23 := by omega
    rw [this, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]
    push_cast; field_simp; norm_num

/-- A kernel word is no power of two `2^-k`, `k ≥ 41`. -/
private theorem not_pow2 {x : Binary32} (hx : F32.Fin32 x)
    (h2 : 0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h3 : ¬ (ExecFloat.Binary.toNatBits x % 2 ^ 31 < wPow2 ∧
      (ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 = 0 ∨
        ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x00400000))) :
    ∀ k : ℕ, 41 ≤ k → |F32.val x| ≠ 1 / 2 ^ k := by
  intro k hk hv
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 31 with ha
  have hk' : (1 : ℝ) / 2 ^ k ≤ 1 / 2 ^ 41 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℝ) ^ 41 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith only [this]
  rcases Nat.lt_or_ge a wPow2 with hp | hp
  · have hn : a % 2 ^ 23 ≠ 0 ∧ a ≠ 0x00400000 := by
      constructor <;> intro h <;> exact h3 ⟨hp, by tauto⟩
    rcases Nat.lt_or_ge a (2 ^ 23) with hs | hs
    · rw [sub_abs hs, ← ha] at hv
      -- `a·2^-149 = 2^-k`: `a = 2^(149 - k)`, a power of two strictly between `2^21` and `2^23`
      rcases Nat.lt_or_ge 149 k with hk1 | hk1
      · have : (1 : ℝ) / 2 ^ k < 1 / 2 ^ 149 := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have : (2 : ℝ) ^ 149 < 2 ^ k := pow_lt_pow_right₀ (by norm_num) hk1
          linarith only [this]
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
        nlinarith
      · have e : (a : ℝ) = ((2 ^ (149 - k) : ℕ) : ℝ) := by
          have : (2 : ℝ) ^ 149 = 2 ^ (149 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
          field_simp at hv; push_cast; nlinarith
        have e' : a = 2 ^ (149 - k) := by exact_mod_cast e
        have l1 : 2 ^ 21 < 2 ^ (149 - k) := by omega
        have l2 : 2 ^ (149 - k) < 2 ^ 23 := by omega
        have j1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 l1
        have j2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 l2
        have : 149 - k = 22 := by omega
        rw [this] at e'
        exact hn.2 (by rw [e']; norm_num)
    · -- normal: `M·2^(be-150)` with `2^23 < M < 2^24` is no power of two
      rw [F32.abs_val_word hx hs] at hv
      unfold F32.wordAbs32 at hv
      have hM1 : (2 : ℝ) ^ 23 + 1 ≤ ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ 23 + 1 ≤ 2 ^ 23 + a % 2 ^ 23 by omega)
      have hM2 : ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
        exact_mod_cast (show 2 ^ 23 + a % 2 ^ 23 < 2 ^ 24 by omega)
      set j : ℤ := -(k : ℤ) - (((a / 2 ^ 23 : ℕ) : ℤ) - 150) with hj
      have hMj : ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) = 2 ^ j := by
        rw [← ha] at hv
        have h2e : (0 : ℝ) < 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := by positivity
        rw [hj, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, eq_div_iff h2e.ne', hv, one_div]
      rcases le_or_gt j 23 with hj1 | hj1
      · have : (2 : ℝ) ^ j ≤ 2 ^ (23 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj1
        norm_num at this; linarith only [this, hM1, hMj]
      · have : (2 : ℝ) ^ (24 : ℤ) ≤ 2 ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at this; linarith only [this, hM2, hMj]
  · have := cmp_ge hx (by unfold wPow2; norm_num) hp
    rw [vPow2] at this
    have : (1 : ℝ) / 2 ^ 41 < 1 / 2 ^ 40 := by norm_num
    linarith

/-! ## The kernel's path -/

/-- **The kernel's path**: the axiom's domain, and the binary64 to round within `kerBe(x)·|Γ(x)|`
of `Γ(x)`, at most `2^128 - 2^105` in magnitude, for a polynomial of relative error `ep ≤ 1/100`. -/
theorem ker_spec_gen (m : Mode) (W : TgWords) {cs : List ℚ} {E ep : ℚ} {G : TMod}
    (hP : PolyOKe W cs E ep) (hep1 : (ep : ℝ) ≤ 1 / 100)
    (hT : TinyOK G) (hE : EndsOK cs E) {x : Binary32} (hx : F32.Fin32 x)
    (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true) :
    (1 / 2 ^ 128 < |F32.val x| ∧ -85 / 2 ≤ F32.val x ∧ F32.val x < 574097 / 16384 ∧
      ∀ k : ℕ, 41 ≤ k → |F32.val x| ≠ 1 / 2 ^ k) ∧
    Fin64 (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
    |val (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - Real.Gamma (F32.val x)| ≤
      kerBe ep (F32.val x) * |Real.Gamma (F32.val x)| ∧
    |Real.Gamma (F32.val x)| ≤ 2 ^ 128 - 2 ^ 105 := by
  have hepR : (11 / 2 ^ 53 : ℝ) ≤ ep := by
    have h := (Rat.cast_le (K := ℝ)).2 hP.ep_ge; push_cast at h; exact h
  have hw := F32.bits32_lt x
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) with hux
  have hs : ux.toNat = ExecFloat.Binary.toNatBits x := F32.word32_toNat x
  have ha : (ux &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ hw
  have hK := (onKer_iff ux).1 hk
  rw [hs, ha] at hK
  have hcore := core_ker m W ux ((onKer_iff ux).1 hk)
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 31 with had
  obtain ⟨k1, k2, k3⟩ := hK
  have h0 : F32.val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
  -- the domain
  have hsub : 0x00200001 ≤ a := by
    by_contra h; push Not at h
    unfold wPow2 at k3; exact k3 ⟨by omega, Or.inl h⟩
  have hlo : 1 / 2 ^ 128 < |F32.val x| := by
    by_contra h; push Not at h; have := (sub128_iff hx).2 h; omega
  have hneg : -85 / 2 ≤ F32.val x := by
    rcases le_or_gt 0 (F32.val x) with h | h
    · linarith only [h]
    · have hw1 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        by_contra h'; push Not at h'; have := hs1 h'; linarith only [this, h]
      have : a ≤ wNeg := by by_contra h'; push Not at h'; exact k2 ⟨hw1, h'⟩
      rcases this.eq_or_lt with h' | h'
      · have := (F32.word_cmp32 hx (c := wNeg) (by unfold wNeg; norm_num)).2.1 h'
        rw [vNeg, abs_of_neg h] at this; linarith only [this]
      · have := cmp_lt hx (by unfold wNeg; norm_num) h'
        rw [vNeg, abs_of_neg h] at this; linarith only [this]
  have hhi : F32.val x < 574097 / 16384 := by
    rcases le_or_gt (F32.val x) 0 with h | h
    · linarith only [h]
    · have hw1 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
        by_contra h'; push Not at h'; have := hs2 h'; linarith only [this, h]
      have : a < wXHI := by by_contra h'; push Not at h'; exact k1 ⟨hw1, h'⟩
      have := cmp_lt hx (by unfold wXHI; norm_num) this
      rw [vXHI, abs_of_pos h] at this; exact this
  have hpow := not_pow2 hx hsub (fun h => k3 ⟨h.1, Or.inr h.2⟩)
  refine ⟨⟨hlo, hneg, hhi, hpow⟩, ?_⟩
  have hdom := abs_gamma_dom hP.approx hE hx hlo hhi hreg
  -- the kernel
  rw [hcore]
  have hz : ofW ux = x := by
    show (ExecFloat.Binary.ofNatBits ux.toNat : Binary32) = x
    rw [hs, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hz]
  unfold kerM
  rw [ha, show (BitVec.ofNat 32 wSmall).toNat = wSmall from rfl]
  by_cases hsm : a < wSmall
  · rw [ite_eq_left hsm]
    have hX := cmp_lt hx (by unfold wSmall; norm_num) hsm
    rw [vSmall] at hX
    obtain ⟨f, e⟩ := tiny_err m hT hx h0 hX
    refine ⟨f, ?_, hdom⟩
    unfold kerBe kerB; rw [ite_eq_left hX]
    refine e.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith only [hepR]
  · rw [ite_eq_right hsm]
    have hX := cmp_ge hx (by unfold wSmall; norm_num) (not_lt.1 hsm)
    rw [vSmall] at hX
    obtain ⟨f, e⟩ := genM_err_gen m W hP hep1 hx hX hneg (by linarith only [hhi]) hreg
    refine ⟨f, ?_, hdom⟩
    unfold kerBe kerB; rw [ite_eq_right (not_lt.2 hX)]; exact e

/-- **The kernel's path** for the long polynomial: within `kerB(x)·|Γ(x)|`. -/
theorem ker_spec (m : Mode) (W : TgWords) {cs : List ℚ} {E : ℚ} {G : TMod} (hP : PolyOK W cs E)
    (hT : TinyOK G) (hE : EndsOK cs E) {x : Binary32} (hx : F32.Fin32 x)
    (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true) :
    (1 / 2 ^ 128 < |F32.val x| ∧ -85 / 2 ≤ F32.val x ∧ F32.val x < 574097 / 16384 ∧
      ∀ k : ℕ, 41 ≤ k → |F32.val x| ≠ 1 / 2 ^ k) ∧
    Fin64 (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
    |val (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - Real.Gamma (F32.val x)| ≤
      kerB (F32.val x) * |Real.Gamma (F32.val x)| ∧
    |Real.Gamma (F32.val x)| ≤ 2 ^ 128 - 2 ^ 105 := by
  obtain ⟨h1, h2, h3, h4⟩ := ker_spec_gen (ep := 11 / 2 ^ 53) m W hP (by push_cast; norm_num) hT hE
    hx hreg hk
  refine ⟨h1, h2, ?_, h4⟩
  unfold kerBe at h3
  push_cast at h3
  simpa only [sub_self, mul_zero, add_zero] using h3

/-! ## The other paths -/

private theorem wTiny_spec : Fin64 (f64w wTiny) ∧ val (f64w wTiny) = 1 / 2 ^ 160 := by
  have := of_decodes (w := wTiny) (q := 1 / 2 ^ 160) (by decide +kernel); simpa using this

private theorem wMTiny_spec : Fin64 (f64w wMTiny) ∧ val (f64w wMTiny) = -(1 / 2 ^ 160) := by
  have := of_decodes (w := wMTiny) (q := -(1 / 2 ^ 160)) (by decide +kernel); simpa using this

private theorem g0 : F32.g25 0 = 0 := by unfold F32.g25; norm_num
private theorem g1 : F32.g25 (0 + 1) = 1 / 2 ^ 150 := by unfold F32.g25; norm_num

/-- Below `-42.5`: `±2^-160` and `Γ(x)` lie in the cell `0` of the grid, with one sign. -/
theorem negTiny_cell {x : Binary32} (hx : F32.Fin32 x)
    (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) (hw1 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)
    (ha : wNeg < ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    CellOK 0 (negTinyM (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32))
      (Real.Gamma (F32.val x)) := by
  have hw := F32.bits32_lt x
  obtain ⟨-, hs2, -, -⟩ := F32.val_word_sign x hx
  have hxn : F32.val x < -85 / 2 := by
    have hc := (F32.word_cmp32 hx (c := wNeg) (by unfold wNeg; norm_num)).2.2 ha
    rw [vNeg] at hc
    have := hs2 hw1
    rcases this.eq_or_lt with h | h
    · rw [h, abs_zero] at hc; linarith only [hc]
    · rw [abs_of_neg h] at hc; linarith only [hc]
  have hxn0 : F32.val x < 0 := by linarith only [hxn]
  have hG := abs_gamma_negTiny hx hxn hreg
  have hG0 : Real.Gamma (F32.val x) ≠ 0 := _root_.Real.Gamma_ne_zero hreg
  have hni : ∀ n : ℕ, |F32.val x| ≠ n := fun n h =>
    hreg n (by rw [abs_of_neg hxn0] at h; linarith only [h])
  have h150 := word_lt_150 hx hni
  have hsg := gamma_neg_word hx hreg
  have hbit := negTiny_bit (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
    (by rw [F32.word_abs_toNat _ hw]; unfold wNeg at ha; omega)
    (by rw [F32.word_abs_toNat _ hw]; exact h150)
  rw [F32.word_abs_toNat _ hw] at hbit
  unfold gnegW at hsg
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsg
  unfold negTinyM
  have hpos : 0 < |Real.Gamma (F32.val x)| := abs_pos.2 hG0
  by_cases hb : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) >>>
      ((yShift (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)).toNat % 32) &&&
        1#32) = 1#32
  · rw [ite_eq_left hb]
    have hodd := hbit.1 hb
    have hGp : 0 < Real.Gamma (F32.val x) := by
      rcases lt_or_gt_of_ne hG0 with h | h
      · have := (hsg.1 h).2; rw [hodd] at this; exact absurd this (by decide)
      · exact h
    obtain ⟨zf, zv⟩ := wTiny_spec
    refine ⟨zf, by rw [zv]; norm_num,
      ⟨fun h => by rw [zv] at h; norm_num at h, fun h => absurd h (not_lt.2 hGp.le)⟩, ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [zv, F32.maxR, F32.posMax_eq]; norm_num
    · rw [g0, zv]; norm_num
    · rw [g1, zv]; norm_num
    · rw [g0]; exact hpos
    · rw [g1]; exact hG
  · rw [ite_eq_right hb]
    have hev : floorOddW (ExecFloat.Binary.toNatBits x % 2 ^ 31) = false := by
      cases h : floorOddW (ExecFloat.Binary.toNatBits x % 2 ^ 31)
      · rfl
      · exact absurd (hbit.2 h) hb
    have hGn : Real.Gamma (F32.val x) < 0 := hsg.2 ⟨hw1, hev⟩
    obtain ⟨zf, zv⟩ := wMTiny_spec
    refine ⟨zf, by rw [zv]; norm_num, ⟨fun _ => hGn, fun _ => by rw [zv]; norm_num⟩, ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [zv, F32.maxR, F32.posMax_eq]; norm_num
    · rw [g0, zv]; norm_num
    · rw [g1, zv]; norm_num
    · rw [g0]; exact hpos
    · rw [g1]; exact hG

/-- Below `-42.5`: `rnd(±2^-160)`, of the sign of `Γ(x)`. -/
private theorem negTiny_isRound (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) (hw1 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)
    (ha : wNeg < ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    F32.IsRound m (Real.Gamma (F32.val x))
      (rndM m (negTinyM (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32))) :=
  isRound_of_cellOK m (negTiny_cell hx hreg hw1 ha)

/-- **The other paths**: the rounding of the binary64 is the rounding of `Γ(x)` in every mode. -/
theorem off_spec (m : Mode) (W : TgWords) {cs : List ℚ} {E ep : ℚ} (hP : PolyOKe W cs E ep)
    (hE : EndsOK cs E) {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = false) :
    F32.IsRound m (Real.Gamma (F32.val x))
      (rndM m (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) := by
  have hw := F32.bits32_lt x
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) with hux
  have hs : ux.toNat = ExecFloat.Binary.toNatBits x := F32.word32_toNat x
  have ha : (ux &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ hw
  have hK : ¬ KerW ux.toNat (ux &&& 0x7fffffff#32).toNat := fun h => by
    rw [(onKer_iff ux).2 h] at hk; exact Bool.noConfusion hk
  rw [core_other m W ux hK]
  have h0 : F32.val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
  have hz : ofW ux = x := by
    show (ExecFloat.Binary.ofNatBits ux.toNat : Binary32) = x
    rw [hs, ExecFloat.Binary.ofNatBits_toNatBits]
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 31 with had
  unfold KerW at hK
  rw [hs, ha] at hK
  by_cases c1 : ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ wXHI ≤ a
  · -- overflow
    rw [other_huge m ux (by rw [hs]; exact c1.1) (by rw [ha]; exact c1.2)]
    have hp : 0 ≤ F32.val x := hs1 c1.1
    have hv := cmp_ge hx (by unfold wXHI; norm_num) c1.2
    rw [vXHI, abs_of_nonneg hp] at hv
    have := gamma_xhi hP.approx hE hv
    exact huge_isRound m (by linarith only [this])
  by_cases c2 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ wNeg < a
  · rw [other_negTiny m ux (by rw [hs]; exact c2.1) (by rw [ha]; exact c2.2)]
    exact negTiny_isRound m hx hreg c2.1 c2.2
  have c3 : a < wPow2 ∧ (a < 0x00200001 ∨ a % 2 ^ 23 = 0 ∨ a = 0x00400000) := by
    by_contra h; exact hK ⟨c1, c2, h⟩
  by_cases c4 : a < 0x00200001
  · rw [other_subR m ux (by rw [ha]; exact c4), hs]
    have hle := (sub128_iff hx).1 c4
    have hax : 0 < |F32.val x| := abs_pos.2 h0
    have hinv : 2 ^ 128 ≤ 1 / |F32.val x| := by
      rw [le_div_iff₀ hax]
      have := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 ^ 128 by norm_num)
      norm_num at this ⊢; linarith only [this]
    have hq : |F32.val x| ≤ 1 / 4 := hle.trans (by norm_num)
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left hp]
      have hxp : 0 < F32.val x := lt_of_le_of_ne (hs1 hp) (Ne.symm h0)
      rw [abs_of_pos hxp] at hinv hq
      obtain ⟨g1, -⟩ := Mathri.Real.gamma_small_pos hxp hq
      exact huge_isRound m (by linarith only [g1, hinv])
    · rw [ite_eq_right hp]
      have hxn : F32.val x < 0 := lt_of_le_of_ne (hs2 (by omega)) h0
      rw [abs_of_neg hxn] at hinv hq
      obtain ⟨-, g2⟩ := Mathri.Real.gamma_small_neg hxn (by linarith only [hq])
      exact nhuge_isRound m (by linarith only [g2, hinv])
  · obtain ⟨e, he1, he2, hv⟩ := pow2_word hx c3.1 (by omega) (by
      rcases c3.2 with h | h | h
      · exact absurd h c4
      · exact Or.inl h
      · exact Or.inr h)
    rw [other_pow2 m ux (by rw [ha]; exact c3.1) (by rw [ha]; omega), hz]
    exact pow2_isRound m hx e he1 he2 hv

end Mathri.Tgamma
