/-
The tiny (and for `atanpi` the huge) inputs of the binary64 `asinpi` and `atanpi`, correctly rounded, by the
rounding test of `Mathri.IR.Exp.quickLin` in front of the slow path:

* `2^-950 ≤ |x| < 2^-32`: `x/π`, where both roundings agree;
* `atanpi`, `|x| ≥ 2^54`: `±1/2`, less than `2^-55` away.
-/
module

public import Mathri.F64.QuickLin
public import Mathri.Atanpi.Spec
public import Mathri.Atanpi.Spec64
import Mathri.Atanpi.F64.MulZReal
import Mathri.Atanpi.F64.MulReal
import Mathri.Atanpi.F64.CR.Spec
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Real.ArcTiny

@[expose] public section

namespace Mathri.Atanpi

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `ch = RN(1/π)`, `lo` and `hi` around `1/π - ch`; `2^-950` and `2^-32`; no constant for a large `x`. -/
def asinpiLin : LinQ :=
  { ch := 0x3fd45f306dc9c883, lo := 0xbc76b81ec5417060, hi := 0xbc76a81ec541704c,
    hP := 0, uP := 0, hN := 0, uN := 0,
    L := 0x0490000000000000, S := 0x3df0000000000000, B := 0x7ff0000000000000 }

/-- The same, and `±1/2` from `2^54` up. -/
def atanpiLin : LinQ :=
  { asinpiLin with
    hP := 0x3fe0000000000000, uP := wOne64, hN := 0x3fe0000000000000, uN := 0xbff0000000000000,
    B := 0x4350000000000000 }

theorem asinpiLin_ok : asinpiLin.Ok := ⟨by decide, by decide, by decide⟩

theorem atanpiLin_ok : atanpiLin.Ok := ⟨by decide, by decide, by decide⟩

private theorem vch : Fin64 (d64 asinpiLin.ch) ∧ val (d64 asinpiLin.ch) = 5734161139222659 / 2 ^ 54 := by
  have := of_decodes (w := asinpiLin.ch) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vlo : Fin64 (d64 asinpiLin.lo) ∧ val (d64 asinpiLin.lo) = -3197445892782128 / 2 ^ 107 := by
  have := of_decodes (w := asinpiLin.lo) (q := -3197445892782128 / 2 ^ 107) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vhi : Fin64 (d64 asinpiLin.hi) ∧ val (d64 asinpiLin.hi) = -3188649799759910 / 2 ^ 107 := by
  have := of_decodes (w := asinpiLin.hi) (q := -3188649799759910 / 2 ^ 107) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem ip_lo : (5734161139222659 : ℝ) / 2 ^ 54 + -3197445892782128 / 2 ^ 107 + 1 / 2 ^ 65 ≤
    1 / Real.pi := by
  have h := (abs_le.1 ip_close2).2
  norm_num at h ⊢; linarith only [h]

private theorem ip_hi : 1 / Real.pi + 1 / 2 ^ 65 ≤
    (5734161139222659 : ℝ) / 2 ^ 54 + -3188649799759910 / 2 ^ 107 := by
  have h := (abs_le.1 ip_close2).1
  norm_num at h ⊢; linarith only [h]

/-- `g X/π` against `X/π` for a tiny `X`, `g` within `|X|³/2` of the identity. -/
private theorem tiny_near {X g : ℝ} (h : |X| < 1 / 2 ^ 32) (hg : |g - X| ≤ |X| ^ 3 / 2) :
    |g / Real.pi - 1 / Real.pi * X| ≤ |X| * (15 / 16 / 2 ^ 65) := by
  have aX := abs_nonneg X
  have hp : 0 < 1 / Real.pi := by positivity
  rw [show g / Real.pi - 1 / Real.pi * X = (g - X) * (1 / Real.pi) by ring, abs_mul, abs_of_pos hp]
  have h2 : |X| ^ 2 ≤ (1 / 2 ^ 32) ^ 2 := pow_le_pow_left₀ aX h.le 2
  have h3 : |X| ^ 3 / 2 ≤ |X| * (1 / 2 ^ 65) := by
    have := mul_le_mul_of_nonneg_left h2 aX
    rw [show |X| ^ 3 = |X| * |X| ^ 2 by ring]
    norm_num at this ⊢; linarith only [this]
  refine (mul_le_mul (hg.trans h3) ip_close.2.2 hp.le (by positivity)).trans ?_
  norm_num; linarith only [aX]

/-- What a block on `[2^-950, 2^-32)` returns on the inputs there. -/
private theorem tiny_at {p : LinQ} (hp : p.Ok) (ec : p.ch = asinpiLin.ch) (el : p.lo = asinpiLin.lo)
    (eh : p.hi = asinpiLin.hi) {x : Binary64} (hx : Fin64 x) (ht : LinTiny p x)
    (h0 : 1 / 2 ^ 950 ≤ |val x|) (h1 : |val x| < 1 / 2 ^ 32) (he : linY p x = linZ p x) {g : ℝ}
    (hg : |g - val x| ≤ |val x| ^ 3 / 2) :
    Fin64 (linY p x) ∧ val (linY p x) = Model.roundAt fmt (g / Real.pi) :=
  linY_tiny hp (c := 1 / Real.pi) (ec ▸ vch) (el ▸ vlo) (eh ▸ vhi) (by norm_num) (by norm_num) (by norm_num)
    ip_lo ip_hi hx ht h0 (h1.le.trans (by norm_num)) (tiny_near h1 hg) he

private theorem wL : wordAbs asinpiLin.L = 1 / 2 ^ 950 := by unfold wordAbs asinpiLin; norm_num
private theorem wS : wordAbs asinpiLin.S = 1 / 2 ^ 32 := by unfold wordAbs asinpiLin; norm_num

/-- **What the block of `asinpi` returns** on the inputs it takes. -/
theorem asinpiLin_at {x : Binary64} (h : LinTakes asinpiLin x) :
    Fin64 x ∧ val x ≠ 0 ∧ |val x| < 1 ∧ Fin64 (linY asinpiLin x) ∧
      val (linY asinpiLin x) = Model.roundAt fmt (asinpiR (val x)) := by
  obtain ⟨hx, c⟩ := linTakes_spec asinpiLin_ok (by decide) h
  rcases c with ⟨t, h0, h1⟩ | ⟨f, -⟩
  · rw [wL] at h0
    rw [wS] at h1
    refine ⟨hx, fun e => ?_, h1.trans (by norm_num),
      tiny_at asinpiLin_ok rfl rfl rfl hx t h0 h1 h.2 (Mathri.Real.arcsin_sub_le (h1.trans (by norm_num)))⟩
    rw [e, abs_zero] at h0; norm_num at h0
  · exact absurd f (not_linFar rfl x)

/-- **What the block of `atanpi` returns** on the inputs it takes. -/
theorem atanpiLin_at {x : Binary64} (h : LinTakes atanpiLin x) :
    Fin64 x ∧ val x ≠ 0 ∧ Fin64 (linY atanpiLin x) ∧
      val (linY atanpiLin x) = Model.roundAt fmt (atanpiR (val x)) := by
  obtain ⟨hx, c⟩ := linTakes_spec atanpiLin_ok (by decide) h
  rcases c with ⟨t, h0, h1⟩ | ⟨f, hB⟩
  · rw [show atanpiLin.L = asinpiLin.L from rfl, wL] at h0
    rw [show atanpiLin.S = asinpiLin.S from rfl, wS] at h1
    refine ⟨hx, fun e => ?_,
      tiny_at atanpiLin_ok rfl rfl rfl hx t h0 h1 h.2 (Mathri.Real.arctan_sub_le (h1.trans (by norm_num)))⟩
    rw [e, abs_zero] at h0; norm_num at h0
  · rw [show wordAbs atanpiLin.B = 2 ^ 54 by unfold wordAbs atanpiLin; norm_num] at hB
    have e := linY_far atanpiLin_ok f
    have hsgn := sign_word hx (le_trans (by decide) f.1)
    refine ⟨hx, fun ev => by rw [ev, abs_zero] at hB; norm_num at hB, ?_⟩
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [abs_of_pos (hsgn.1 hp)] at hB
      rw [e, ite_eq_left hp, rn_atanpi_big hB, show ExecFloat.Binary.fma (d64 atanpiLin.hP) (d64 atanpiLin.uP)
        (d64 atanpiLin.uP * d64 atanpiLin.lo) = d64 0x3fe0000000000000 by decide +kernel]
      have m := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
      exact ⟨m.1, m.2.trans (by norm_num)⟩
    · rw [abs_of_neg (hsgn.2 (by have := toNatBits_lt64 x; omega))] at hB
      rw [e, ite_eq_right hp, show atanpiR (val x) = -atanpiR (-val x) by rw [atanpiR_neg, neg_neg],
        Model.roundAt_neg_nearest, rn_atanpi_big hB, show ExecFloat.Binary.fma (d64 atanpiLin.hN) (d64 atanpiLin.uN)
        (d64 atanpiLin.uN * d64 atanpiLin.lo) = d64 0xbfe0000000000000 by decide +kernel]
      have m := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
      exact ⟨m.1, m.2.trans (by norm_num)⟩

/-- **A correctly rounded `asinpi` stays one** with the block in front of its slow path. -/
theorem asinpiLin_sound {f : Fn1D} (name : String) (h : AsinpiSpec64CR f.run) :
    AsinpiSpec64CR (f.quickLin asinpiLin name).run := by
  have key := quickLin_run f asinpiLin_ok name
  have nt : ∀ x, ¬ (Fin64 x ∧ |val x| < 1) ∨ val x = 0 → (f.quickLin asinpiLin name).run x = f.run x := by
    intro x hx
    refine (key x).resolve_right fun c => ?_
    have r := asinpiLin_at c.1
    exact hx.elim (absurd ⟨r.1, r.2.2.1⟩) (absurd · r.2.1)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have p1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have m1 := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  refine ⟨fun x hx hl => ?_, fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · rcases key x with e | ⟨c, e⟩
    · rw [e]; exact h1 x hx hl
    · rw [e]; exact (asinpiLin_at c).2.2.2
  · rw [nt x (.inl fun c => hx ⟨c.1, c.2.le⟩)]; exact h2 x hx
  · rw [nt x (.inr h0)]; exact h3 x hx h0
  · rw [nt _ (.inl fun c => by have := c.2; rw [p1.2] at this; norm_num at this)]; exact h4
  · rw [nt _ (.inl fun c => by have := c.2; rw [m1.2] at this; norm_num at this)]; exact h5

/-- **A correctly rounded `atanpi` stays one** with the block in front of its slow path. -/
theorem atanpiLin_sound {f : Fn1D} (name : String) (h : AtanpiSpec64CR f.run) :
    AtanpiSpec64CR (f.quickLin atanpiLin name).run := by
  have key := quickLin_run f atanpiLin_ok name
  have nt : ∀ x, ¬ Fin64 x ∨ val x = 0 → (f.quickLin atanpiLin name).run x = f.run x := by
    intro x hx
    refine (key x).resolve_right fun c => ?_
    have r := atanpiLin_at c.1
    exact hx.elim (absurd r.1) (absurd · r.2.1)
  obtain ⟨hm, hnan, hinf, hninf, h0⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx hv => ?_⟩
  · rcases key x with e | ⟨c, e⟩
    · rw [e]; exact hm x hx
    · rw [e]; exact (atanpiLin_at c).2.2
  · rw [nt x (.inl (F64.nan_not_fin hx))]; exact hnan x hx
  · rw [nt _ (.inl (by decide))]; exact hinf
  · rw [nt _ (.inl (by decide))]; exact hninf
  · rw [nt x (.inr hv)]; exact h0 x hx hv

end Mathri.Atanpi
