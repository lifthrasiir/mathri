/-
The fast paths of the binary64 `log`, `log2` and `log10` (`Mathri.Log.F64.CR.FastFn`) round correctly on
every normal `x`, given that the slow path does (`lfMain_spec`): at `x = 1`, where every value is `0`,
the program is evaluated (`lfOneOK`). The whole function is correctly rounded and keeps the slow
path's ends (`lfF_spec`).
-/
module

public import Mathri.Log.F64.CR.FastLg
import Mathri.Log2.F64.P1.Spec
import Mathri.F64.Bits
public import Mathri.Log.Spec
import Mathri.Log2.F64.Red

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## `x = 1`, and the whole function -/

/-- At `x = 1` the fast path gives `+0`, whatever the slow path is. -/
noncomputable def lfOneOK (e : Bool) (P : LFWords) : Bool :=
  ExecFloat.Binary.toNatBits (lf64Main e P (d64 wOne64) (d64 0x7ff8000000000000)) == 0

private theorem lfEnd_one {P : LFWords} {v s t a slow : Binary64}
    (h : ExecFloat.Binary.toNatBits (lfEnd P v s t a (d64 0x7ff8000000000000)) = 0) :
    ExecFloat.Binary.toNatBits (lfEnd P v s t a slow) = 0 := by
  unfold lfEnd lfEndF at h ⊢
  split_ifs at h ⊢ with hc
  · exact absurd h (by decide +kernel)
  · exact h

private theorem lfMain_zero {e : Bool} {P : LFWords} {x : Binary64} (slow : Binary64)
    (h : ExecFloat.Binary.toNatBits (lf64Main e P x (d64 0x7ff8000000000000)) = 0) :
    ExecFloat.Binary.toNatBits (lf64Main e P x slow) = 0 := by
  cases e
  · unfold lf64Main lfLg at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact lfEnd_one h
  · unfold lf64Main lfLn at h ⊢
    simp only [↓reduceIte] at h ⊢
    exact lfEnd_one h

private theorem lfMain_one {e : Bool} {P : LFWords} (h : lfOneOK e P = true) (slow : Binary64) :
    Fin64 (lf64Main e P (d64 wOne64) slow) ∧ val (lf64Main e P (d64 wOne64) slow) = 0 := by
  have h0 := lfMain_zero slow (beq_iff_eq.1 h)
  generalize lf64Main e P (d64 wOne64) slow = y at h0
  have h1 : y = d64 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h0]
  rw [h1]
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- The binary64 of value `1` is `1`. -/
private theorem eq_one {x : Binary64} (hx : Fin64 x) (h : val x = 1) : x = d64 wOne64 := by
  obtain ⟨w1, w2, wv⟩ := l64_word hx (by rw [h]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
  have h1 : wordAbs wOne64 = 1 := by unfold wordAbs wOne64; norm_num
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x]
  congr 1
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) wOne64 with hl | hl | hl
  · have := wordAbs_lt w1 hl; linarith only [this, wv, h, h1]
  · exact hl
  · have := wordAbs_lt (by unfold wOne64; norm_num) hl; linarith only [this, wv, h, h1]

/-- **The fast path rounds correctly** on every normal `x`, if the slow path does. -/
theorem lfMain_spec {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (h1 : lfOneOK e P = true) {x slow : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.log (val x) / L)) :
    Fin64 (lf64Main e P x slow) ∧ val (lf64Main e P x slow) = Model.roundAt fmt (Real.log (val x) / L) := by
  by_cases hx1 : val x = 1
  · have h2 := lfMain_one h1 slow
    generalize hy : d64 wOne64 = y at h2
    have hxy : y = x := by rw [← hy]; exact (eq_one hx hx1).symm
    subst hxy
    refine ⟨h2.1, ?_⟩
    rw [h2.2, hx1, Real.log_one, zero_div]
    exact (roundAt_of_onGrid onGrid_zero).symm
  · cases e
    · rw [show lf64Main false P x slow = lfLg P x slow by
        simp only [lf64Main, Bool.false_eq_true, ↓reduceIte]]
      exact lfLg_spec hP hx hn hx1 hs
    · rw [show lf64Main true P x slow = lfLn P x slow by simp only [lf64Main, ↓reduceIte]]
      have hL := he rfl
      subst hL
      rw [div_one] at hs ⊢
      exact lfLn_spec hP hx hn hx1 hs

/-- **The whole function**, from a slow path that rounds correctly and keeps the ends. -/
theorem lfF_spec {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (h1 : lfOneOK e P = true) {slow : Binary64 → Binary64}
    (hs : ∀ x : Binary64, Fin64 x → 0 < val x →
      Fin64 (slow x) ∧ val (slow x) = Model.roundAt fmt (Real.log (val x) / L))
    (hends : Log2SpecEnds64 slow) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (lf64F e P slow x) ∧
      val (lf64F e P slow x) = Model.roundAt fmt (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lf64F e P slow) := by
  refine ⟨fun x hx hpos => ?_, lq64G_ends _ hends⟩
  unfold lf64F lq64G
  split_ifs with hc
  · exact lfMain_spec hP he h1 hx (lq64_cond hc).2 (hs x hx hpos)
  · exact hs x hx hpos

/-- **The program is correctly rounded**, around a slow path `g` that is. -/
theorem lfFn_cr {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (h1 : lfOneOK e P = true) {g : Fn1D}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x →
      Fin64 (g.run x) ∧ val (g.run x) = Model.roundAt fmt (Real.log (val x) / L)) ∧
      Log2SpecEnds64 g.run) (cold name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 ((lf64Fn e P g cold name).run x) ∧
      val ((lf64Fn e P g cold name).run x) = Model.roundAt fmt (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lf64Fn e P g cold name).run := by
  rw [show (lf64Fn e P g cold name).run = lf64F e P g.run from funext (lf64Fn_run e P g cold name)]
  exact lfF_spec hP he h1 hg.1 hg.2

/-- `lfFn_cr` in base `e`. -/
theorem lfFn_log {P : LFWords} (hP : LFAll P 1) (h1 : lfOneOK true P = true) {g : Fn1D}
    (hg : LogSpec64CR g.run) (cold name : String) : LogSpec64CR (lf64Fn true P g cold name).run := by
  unfold LogSpec64CR at hg ⊢
  have h := lfFn_cr hP (fun _ => rfl) h1 (g := g) (by simpa only [div_one] using hg) cold name
  simpa only [div_one] using h

end Mathri.Log
