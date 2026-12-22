/-
The binary64 `erfc_p5` (`Mathri.Erfc.c64QFn`): within `2^5` ulp of `erfc x` on every finite input
in round-to-nearest, and in the directed modes below `|x| = 26` (`MATHRI_RM_ALT64` runs the
program of round-to-nearest from there, as `erfc_p0`). Its small path takes the pair of `erf_p4`
(`Mathri.Erf.PairQ`, `2^-49` relative): `(1 - s) - l` in two roundings of the mode costs about
`2^-50` more relative, below `2^-48`; the rest is `erfc_p0`.
-/
module

public import Mathri.Erfc.F64.P5.Fn
public import Mathri.Erf.F64.P4.Pair
public import Mathri.Erf.F64.P4.Spec
public import Mathri.Erfc.Spec
public import Mathri.Promise.Alt64
import Mathri.Erfc.F64.Big
import Mathri.Erfc.F64.Small
import Mathri.Erfc.F64.Range
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf.F64.P4.Data (words)

set_option exponentiation.threshold 2000

private theorem one_spec' : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact_mod_cast this

/-- **The small path**: `(1 - s) - l` from the pair of `erf_p4`, in any mode, `2^5` ulp. -/
theorem c64QSmall_spec (nf : Bool) (m : Mode) {x : Binary64} (fx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wBig64) (hx : val x < 7 / 16) :
    Fin64 (c64QSmall nf m words x) ∧
      |val (c64QSmall nf m words x) - erfc (val x)| ≤ (2 : ℝ) ^ (5 : ℤ) * ulp (erfc (val x)) := by
  obtain ⟨fs, fl, es, hl, hs2⟩ := Erf.e64QKer_pair nf m fx h1 h2
  unfold c64QSmall
  generalize Erf.e64QKerM nf m words x = q at fs fl es hl hs2
  obtain ⟨s, l⟩ := q
  dsimp only at *
  simp only [sub64M]
  have hB : (Erf.e64QB : ℝ) = 1 / 2 ^ 49 := by unfold Erf.e64QB; push_cast; ring
  rw [hB] at es
  have hE1 := neg_one_lt_erf (val x)
  have hE2 : erf (val x) ≤ 4648 / 10000 := (strictMono_erf.monotone hx.le).trans erf_716_small
  have he : erfc (val x) = 1 - erf (val x) := rfl
  have hEV : |erf (val x)| ≤ 1 - erf (val x) := by
    rcases le_or_gt 0 (erf (val x)) with h | h
    · rw [abs_of_nonneg h]; linarith only [hE2]
    · rw [abs_of_neg h]; linarith only [h]
  have hV : 1 / 2 ≤ 1 - erf (val x) := by linarith only [hE2]
  obtain ⟨f1, v1⟩ := one_spec'
  have hη := η_le
  have hu := u_eq
  have hSE : 3 * |val s| ≤ 4 * (|erf (val x)| + 1 / 2 ^ 49 * |erf (val x)|) := by
    have a1 := abs_sub_abs_le_abs_sub (val s + val l) (erf (val x))
    have a2 := abs_sub (val s + val l) (val l)
    rw [add_sub_cancel_right] at a2
    linarith only [a1, a2, es, hl]
  have hs0 : |val s| ≤ 2 := hs2
  have hr : |val (f64w wOne64) - val s| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1]
    have : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
        _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := abs_sub (1 : ℝ) (val s)
    rw [abs_one] at this
    linarith only [this, hs0]
  obtain ⟨fH, eH⟩ := subM_err m f1 fs hr
  set H : Binary64 := ExecFloat.Binary.sub (f64w wOne64) s m with hHd
  clear_value H
  rw [v1, hu] at eH
  -- `|1 - s|` against `1 - erf x`
  have hA : |1 - val s| ≤ 134 / 100 * (1 - erf (val x)) := by
    have e : 1 - val s = (1 - erf (val x)) + (-(val s + val l - erf (val x)) + val l) := by ring
    have a1 := abs_add_le (1 - erf (val x)) (-(val s + val l - erf (val x)) + val l)
    have a2 := abs_add_le (-(val s + val l - erf (val x))) (val l)
    rw [abs_neg] at a2
    have a3 : |1 - erf (val x)| = 1 - erf (val x) :=
      abs_of_pos (by linarith only [hV] : (0 : ℝ) < 1 - erf (val x))
    rw [e]
    have b1 : |val l| ≤ (|erf (val x)| + 1 / 2 ^ 49 * |erf (val x)|) / 3 := by
      linarith only [hl, hSE]
    linarith only [a1, a2, a3, es, b1, hEV, abs_nonneg (erf (val x))]
  have hHb : |val H| ≤ 135 / 100 * (1 - erf (val x)) := by
    have a := abs_sub_abs_le_abs_sub (val H) (1 - val s)
    have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992))
    linarith only [a, eH, this, hA, hη, hV]
  have hLb : |val l| ≤ 34 / 100 * (1 - erf (val x)) := by
    linarith only [hl, hSE, hEV, abs_nonneg (erf (val x))]
  have hr2 : |val H - val l| ≤ 2 ^ (1023 : ℤ) := by
    have : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
        _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have a := abs_sub (val H) (val l)
    have hs : 1 - erf (val x) ≤ 2 := by linarith only [hE1]
    linarith only [a, hHb, hLb, this, hs, hV]
  obtain ⟨fR, eR⟩ := subM_err m fH fl hr2
  refine ⟨fR, ?_⟩
  set R : Binary64 := ExecFloat.Binary.sub H l m with hRd
  clear_value R
  rw [hu] at eR
  have hHL : |val H - val l| ≤ 17 / 10 * (1 - erf (val x)) := by
    have a := abs_sub (val H) (val l)
    linarith only [a, hHb, hLb, hV]
  have hq1 := mul_le_mul_of_nonneg_left hHL (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992))
  have hq2 := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992))
  have hEB : 1 / 2 ^ 49 * |erf (val x)| ≤ 1 / 2 ^ 49 * (1 - erf (val x)) :=
    mul_le_mul_of_nonneg_left hEV (by norm_num)
  have hU := ulp_ge (erfc (val x))
  have h53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [h53, he, abs_of_pos (by linarith only [hV] : (0 : ℝ) < 1 - erf (val x))] at hU
  have h5 : (2 : ℝ) ^ (5 : ℤ) = 32 := by norm_num
  rw [h5, he]
  have e : val R - (1 - erf (val x)) = (val R - (val H - val l)) + (val H - (1 - val s)) +
      -(val s + val l - erf (val x)) := by ring
  have a1 := abs_add_le (val R - (val H - val l) + (val H - (1 - val s)))
    (-(val s + val l - erf (val x)))
  rw [abs_neg] at a1
  have a2 := abs_add_le (val R - (val H - val l)) (val H - (1 - val s))
  rw [e]
  linarith only [a1, a2, eR, eH, hq1, hq2, es, hEB, hU, hη, hV]

private theorem up5 {a v : ℝ} (h : a ≤ ulp v) : a ≤ (2 : ℝ) ^ (5 : ℤ) * ulp v := by
  refine h.trans ?_
  have h1 : (1 : ℝ) ≤ 2 ^ (5 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have h0 : 0 ≤ ulp v := (mul_nonneg (by positivity) (abs_nonneg v)).trans (ulp_ge v)
  exact le_mul_of_one_le_left h0 h1

private theorem wa (w : ℕ) (q : ℝ) (h : wordAbs w = q) {x : Binary64} (hx : Fin64 x)
    (hw : 2 ^ 52 ≤ w) (hl : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w) : |val x| < q :=
  h ▸ (word_cmp hx hw).1 hl

/-- **The small paths**: `|x| < 2^-30` as `erfc_p0`, then `erfc_p5`'s. -/
theorem c64QSmallF_spec (nf dir : Bool) {m : Mode} (hm : dir = false ∧ m = .nearest ∨
      dir = true ∧ (m = .down ∨ m = .up ∨ m = .towardZero))
    {x : Binary64} (fx : Fin64 x) {ax : BitVec 64}
    (hax : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wBig64) (hx : val x < 7 / 16) :
    Fin64 (c64QSmallF nf dir m words x ax) ∧
      |val (c64QSmallF nf dir m words x ax) - erfc (val x)| ≤
        (2 : ℝ) ^ (5 : ℤ) * ulp (erfc (val x)) := by
  have hE2 : erf (val x) ≤ 4648 / 10000 := (strictMono_erf.monotone hx.le).trans erf_716_small
  have h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |erfc (val x)| := by
    rw [abs_of_pos (erfc_pos _)]
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 := by norm_num
    have he : erfc (val x) = 1 - erf (val x) := rfl
    rw [he]; exact this.trans (by linarith only [hE2])
  unfold c64QSmallF
  rw [hax]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wTiny64
  · rw [ite_eq_left ht]
    have hx30 : |val x| ≤ 2 ^ (-30 : ℤ) := by
      have := (word_cmp fx (c := Erf.wTiny64) (by unfold Erf.wTiny64; norm_num)).1 ht
      have e : wordAbs Erf.wTiny64 = 2 ^ (-30 : ℤ) := by unfold wordAbs Erf.wTiny64; norm_num
      rw [e] at this; exact this.le
    obtain ⟨a, b⟩ := finC_ok dir hm h0 (c64Tiny_spec m fx hx30)
    exact ⟨a, up5 b⟩
  · rw [ite_eq_right ht]
    exact c64QSmall_spec nf m fx ht hb hx

/-- **Every finite input**: in round-to-nearest, and in the directed modes below `|x| = 26`. -/
theorem c64QF_fin (nf dir : Bool) {m : Mode} (hm : dir = false ∧ m = .nearest ∨
      dir = true ∧ (m = .down ∨ m = .up ∨ m = .towardZero))
    {x : Binary64} (hx : Fin64 x) (halt : dir = true → ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt) :
    Fin64 (c64QF nf dir m words Erfc.F64.Data.words x) ∧
      |val (c64QF nf dir m words Erfc.F64.Data.words x) - erfc (val x)| ≤
        (2 : ℝ) ^ (5 : ℤ) * ulp (erfc (val x)) := by
  have hlt := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hA
  have hB : (bits64 x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 A :=
    BitVec.eq_of_toNat_eq (by rw [word64_abs_toNat, BitVec.toNat_ofNat]; omega)
  have hAn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  have hsg := val_word_sign x hx
  unfold c64QF
  dsimp only
  rw [hB, hAn, sp64_bits, ite_eq_left (by omega : A < 0x7ff0000000000000)]
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x8000000000000000
  · rw [ite_eq_left hs]
    by_cases h1 : A < w716
    · rw [ite_eq_left h1]
      have := wa w716 (7 / 16) (by unfold wordAbs w716; norm_num) hx (by unfold w716; norm_num) h1
      exact c64QSmallF_spec nf dir hm hx hAn (by unfold w716 Erf.wBig64 at *; omega)
        (abs_lt.1 this).2
    · rw [ite_eq_right h1]
      by_cases h2 : A < wZero
      · rw [ite_eq_left h2]
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, hm⟩
        · obtain ⟨a, b⟩ := c64BigF_rn hx rfl hs (not_lt.1 h1) h2
          exact ⟨a, up5 b⟩
        · obtain ⟨a, b⟩ := c64BigF_dir hm hx rfl hs (not_lt.1 h1) (halt rfl)
          exact ⟨a, up5 b⟩
      · rw [ite_eq_right h2]
        have := word_ge hx (c := wZero) (by unfold wZero; norm_num) h2
        rw [show wordAbs wZero = 109 / 4 by unfold wordAbs wZero; norm_num,
          abs_of_nonneg (hsg.1 hs)] at this
        obtain ⟨a, b⟩ := c64_zero this
        exact ⟨a, up5 b⟩
  · rw [ite_eq_right hs]
    have hx0 : val x ≤ 0 := hsg.2.1 (by omega)
    by_cases hb : A < Erf.wBig64
    · rw [ite_eq_left hb]
      exact c64QSmallF_spec nf dir hm hx hAn hb (by linarith only [hx0])
    · rw [ite_eq_right hb]
      have := word_ge hx (c := Erf.wBig64) (by unfold Erf.wBig64; norm_num) hb
      rw [show wordAbs Erf.wBig64 = 95 / 16 by unfold wordAbs Erf.wBig64; norm_num,
        abs_of_nonpos hx0] at this
      obtain ⟨a, b⟩ := c64_two (x := x) (by linarith only [this])
      exact ⟨a, up5 b⟩

/-! ## The ends -/

theorem c64QF_nan (nf dir : Bool) (m : Mode) {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (c64QF nf dir m words Erfc.F64.Data.words x) = true := by
  have h := sp64_nan_word hx
  unfold c64QF
  dsimp only
  rw [word64_abs_toNat, ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
    ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
  decide

theorem c64QF_inf (nf dir : Bool) (m : Mode) :
    c64QF nf dir m words Erfc.F64.Data.words (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
      ExecFloat.Binary.ofNatBits 0 := by
  unfold c64QF
  dsimp only
  rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
  rfl

theorem c64QF_ninf (nf dir : Bool) (m : Mode) :
    c64QF nf dir m words Erfc.F64.Data.words (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
      ExecFloat.Binary.ofNatBits 0x4000000000000000 := by
  unfold c64QF
  dsimp only
  rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
  rfl

theorem c64QF_zero (nf dir : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    c64QF nf dir m words Erfc.F64.Data.words x = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
  have hz := sp64_zero hx h0
  have hw := toNatBits_lt64 x
  have hx' : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (show ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 by omega)
    with h | h <;> rw [hx', h] <;> cases nf <;> cases dir <;> cases m <;> rfl

theorem c64QF_ends (nf dir : Bool) (m : Mode) :
    ErfcEnds64 (c64QF nf dir m words Erfc.F64.Data.words) :=
  ⟨fun _ hx => c64QF_nan nf dir m hx, c64QF_inf nf dir m, c64QF_ninf nf dir m,
    fun _ hx h0 => c64QF_zero nf dir m hx h0⟩

/-! ## The programs -/

/-- **Round-to-nearest**: within `2^5` ulp of `erfc x`. -/
theorem c64Q_rn_spec (nf : Bool) (name : String) :
    ErfcSpec64 (c64QFn nf false words Erfc.F64.Data.words name).run 5 := by
  have h : (c64QFn nf false words Erfc.F64.Data.words name).run =
      c64QF nf false .nearest words Erfc.F64.Data.words := by
    funext x; rw [← Fn1D.runM_nearest, c64QFn_runM]
  rw [h]
  exact ⟨fun x hx => c64QF_fin nf false (Or.inl ⟨rfl, rfl⟩) hx (fun h => absurd h (by decide)),
    c64QF_ends _ _ _⟩

private theorem alt_cond {x : Binary64} :
    alt64Cond (BitVec.ofNat 64 wAlt) x ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt := by
  unfold alt64Cond
  rw [word64_abs_toNat, show (BitVec.ofNat 64 wAlt).toNat = wAlt from rfl]

/-- **Within `2^5` ulp in every mode of C**, as `Mathri.AltMode64`: the program of
round-to-nearest, and below `|x| = 26` in the directed modes the program of `fixDD`. -/
theorem erfcQ_alt64_spec (nf : Bool) (f g : String) (m : Mode) (hm : m.InC) :
    ErfcSpec64 ((c64QFn nf false words Erfc.F64.Data.words f).runAlt64
      (c64QFn nf true words Erfc.F64.Data.words g) (BitVec.ofNat 64 wAlt) m) 5 := by
  obtain ⟨hf, hends⟩ := c64Q_rn_spec nf f
  by_cases hn : m = .nearest
  · have : (c64QFn nf false words Erfc.F64.Data.words f).runAlt64
        (c64QFn nf true words Erfc.F64.Data.words g) (BitVec.ofNat 64 wAlt) m =
        (c64QFn nf false words Erfc.F64.Data.words f).run := by
      funext x; unfold Fn1D.runAlt64; rw [ite_eq_right (fun h => absurd hn h.1)]
    rw [this]; exact ⟨hf, hends⟩
  have hd : m = .down ∨ m = .up ∨ m = .towardZero := by
    rcases hm with h | h
    · exact absurd h hn
    · exact h
  have hin : ∀ x, ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt →
      (c64QFn nf false words Erfc.F64.Data.words f).runAlt64
        (c64QFn nf true words Erfc.F64.Data.words g) (BitVec.ofNat 64 wAlt) m x =
        c64QF nf true m words Erfc.F64.Data.words x := fun x hx => by
    unfold Fn1D.runAlt64; rw [ite_eq_left ⟨hn, alt_cond.2 hx⟩, c64QFn_runM]
  have hout : ∀ x, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt →
      (c64QFn nf false words Erfc.F64.Data.words f).runAlt64
        (c64QFn nf true words Erfc.F64.Data.words g) (BitVec.ofNat 64 wAlt) m x =
        (c64QFn nf false words Erfc.F64.Data.words f).run x := fun x hx => by
    unfold Fn1D.runAlt64; rw [ite_eq_right fun h => hx (alt_cond.1 h.2)]
  obtain ⟨hnan, hinf, hninf, hz⟩ := hends
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt
    · rw [hin x hc]
      exact c64QF_fin nf true (Or.inr ⟨rfl, hd⟩) hx (fun _ => hc)
    · rw [hout x hc]; exact hf x hx
  · have := sp64_nan_word hx
    rw [hout x (by unfold wAlt; omega)]; exact hnan x hx
  · rw [hout _ (by rw [sp64_inf_val]; unfold wAlt; omega)]; exact hinf
  · rw [hout _ (by rw [sp64_ninf_val]; unfold wAlt; omega)]; exact hninf
  · rw [hin x (by rw [sp64_zero hx h0]; unfold wAlt; omega)]; exact c64QF_zero nf true m hx h0

end Mathri.Erfc
