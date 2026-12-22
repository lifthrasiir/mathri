/-
The fast `mathri_lgammaf_p0` (`Mathri.Lgamma.lgFastFn`) in round-to-nearest: within an ulp
(`LgammaSpec32 _ 0`) with no axiom beyond the slow program's.

On the kernel's domain `y` is `tgammaf`'s binary64 kernel, within `kerB(x)·|Γ(x)| ≤ 2^-46·|Γ(x)|`
of `Γ(x)` (`Mathri.Lgamma.ker_err`), and the logarithm `L` of `|y|` within `2^26` binary64 ulp
(`Mathri.Log.LogSpec64`), so within `2^-26·|log |y|| + 2^-1048` of it (`ulp_le_abs64`). Where
the result `l'` has `|l'| ≥ 2^-16` this puts `l'` within `2^-25·|l|` of `l = log |Γ(x)|`
(`fast_real`): the rounding of `l'` on its words (`Mathri.F32.rndBF`), a binary32 at least as close
as `RN(l')`, is then within an ulp of `l` (`Mathri.F32.faithful_of_le`). Anywhere else the program
is the slow one.
-/
module

public import Mathri.Lgamma.F32.P0.FastFn
public import Mathri.Lgamma.F32.Ker
public import Mathri.Log.Spec
import Mathri.Lgamma.F32.Ends
import Mathri.Lgamma.F32.Exc
import Mathri.Tgamma.F32.Close
import Mathri.Pow.F64.P12.Spec
import Mathri.F32.RndB
import Mathri.F64.Word
import Mathri.F32.EFT
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (TMod)
open Mathri.Tgamma (TgWords PolyOK TinyOK EndsOK kerM kerB)

set_option exponentiation.threshold 2000

/-- `2^-176 ≤ g ≤ 2^150` puts `log g` within `±123`. -/
private theorem log_bounds {g : ℝ} (h0 : 1 / 2 ^ 176 ≤ g) (h1 : g ≤ 2 ^ 150) : |Real.log g| ≤ 123 := by
  have hg : 0 < g := lt_of_lt_of_le (by norm_num) h0
  have l2 := Real.log_two_lt_d9
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log g ≤ 150 * Real.log 2 := by
    have := Real.log_le_log hg h1; rw [Real.log_pow] at this; push_cast at this; linarith only [this]
  have hd : -(176 * Real.log 2) ≤ Real.log g := by
    have := Real.log_le_log (by norm_num) h0
    rw [one_div, Real.log_inv, Real.log_pow] at this; push_cast at this; linarith only [this]
  rw [abs_le]; constructor <;> linarith only [hu, hd, l2, hl2]

/-- **The real step.** From `|k - g| ≤ ε·g` (`ε ≤ 2^-46`), the logarithm's `|l' - log k| ≤
2^-26·|log k| + 2^-1048` and `2^-16 ≤ |l'|`: `l'` is within `2^-25·|log g|` of `log g`, and
`|l'| ≤ 124`. -/
private theorem fast_real {g k l ε : ℝ} (hg0 : 1 / 2 ^ 176 ≤ g) (hg1 : g ≤ 2 ^ 150) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2 ^ 46) (hk : |k - g| ≤ ε * g)
    (hl : |l - Real.log k| ≤ 1 / 2 ^ 26 * |Real.log k| + 1 / 2 ^ 1048) (hθ : 1 / 2 ^ 16 ≤ |l|) :
    |l - Real.log g| ≤ 1 / 2 ^ 25 * |Real.log g| ∧ |l| ≤ 124 ∧ |Real.log g| ≤ 123 := by
  have hgp : 0 < g := lt_of_lt_of_le (by norm_num) hg0
  obtain ⟨-, hlr⟩ := log_rel hgp hε0 (hε.trans (by norm_num)) hk
  have hb := log_bounds hg0 hg1
  have hδ : ε * (1 + 1 / 2 ^ 38) ≤ 2 / 2 ^ 46 := by
    have := mul_le_mul_of_nonneg_right hε (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 38 by positivity)
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 46 * (1 + 1 / 2 ^ 38) ≤ 2 / 2 ^ 46)]
  have h1 := abs_sub_abs_le_abs_sub (Real.log k) (Real.log g)
  have h2 := abs_sub_le l (Real.log k) (Real.log g)
  have h3 := abs_sub_abs_le_abs_sub l (Real.log k)
  refine ⟨?_, ?_, hb⟩
  · linarith only [h1, h2, h3, hl, hlr, hδ, hθ]
  · linarith only [h1, h3, hl, hlr, hδ, hb]

/-- **The fast program, from the specs of its parts.** -/
theorem lgFastF_close {TW : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} (hQ : PolyOK TW cs E)
    (hT : TinyOK G) (hE : EndsOK cs E) {Lf : Binary64 → Binary64} {p : ℤ} (hp : p ≤ 26)
    (hL : Mathri.Log.LogSpec64 Lf p) {slowF : Binary32 → Binary32} (hs : LgammaSpec32 slowF 0)
    {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    (|lgam (F32.val x)| ≤ F32.maxR →
      F32.Fin32 (lgFastF TW Lf slowF x) ∧
        |F32.val (lgFastF TW Lf slowF x) - lgam (F32.val x)| ≤
          2 ^ (0 : ℤ) * F32.ulp (lgam (F32.val x))) ∧
    (F32.maxR < |lgam (F32.val x)| → Mathri.Tgamma.Ovf (lgam (F32.val x)) (lgFastF TW Lf slowF x)) := by
  have hw := F32.bits32_lt x
  unfold lgFastF
  dsimp only
  -- `1` and `2`
  by_cases h1 : F32.val x = 1
  · have hu := word_one hx h1
    rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits one32) by rw [hu]; rfl, endsF_const.2.2.2.2.1]
    rw [h1, show lgam 1 = 0 by unfold lgam; simp]
    exact Mathri.Tgamma.isRound_close .nearest (isRound_zero .nearest)
  by_cases h2 : F32.val x = 2
  · have hu := word_two hx h2
    rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits two32) by rw [hu]; rfl, endsF_const.2.2.2.2.2]
    rw [h2, show lgam 2 = 0 by unfold lgam; simp]
    exact Mathri.Tgamma.isRound_close .nearest (isRound_zero .nearest)
  rw [endsF_reg hx hreg h1 h2]
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) with hux
  by_cases hc : ExecFloat.Binary.abs (lgFastL TW Lf ux) < f64w wTheta
  · rw [ite_eq_left hc]
    exact hs.1 x hx hreg
  rw [ite_eq_right hc]
  have hθ := of_decodes (w := wTheta) (q := 1 / 2 ^ 16) (by decide +kernel)
  have hz0 := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  have hs' : ux.toNat = ExecFloat.Binary.toNatBits x := F32.word32_toNat x
  have ha : (ux &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ hw
  have hzx : Mathri.Tgamma.ofW ux = x := by
    show (ExecFloat.Binary.ofNatBits ux.toNat : Binary32) = x
    rw [hs', ExecFloat.Binary.ofNatBits_toNatBits]
  have h0 : F32.val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
  -- the region
  have hreg_b : lgRegionB ux (ux &&& 0x7fffffff#32) = true := by
    by_contra hnr
    apply hc
    have e : lgFastL TW Lf ux = f64w wZero64 := by
      unfold lgFastL; simp only []; rw [ite_eq_right hnr]
    rw [e, lt_iff (abs_fin hz0.1) hθ.1, val_abs hz0.1, hz0.2, hθ.2]
    norm_num
  have hlohi : -85 / 2 ≤ F32.val x ∧ F32.val x < 574097 / 16384 := by
    unfold lgRegionB at hreg_b
    rw [hs', ha, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
      show (BitVec.ofNat 32 Tgamma.wXHI).toNat = Tgamma.wXHI from rfl,
      show (BitVec.ofNat 32 Tgamma.wNeg).toNat = Tgamma.wNeg from rfl] at hreg_b
    by_cases hpos : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left hpos] at hreg_b
      have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < Tgamma.wXHI := by simpa using hreg_b
      have hX0 : 0 < F32.val x := lt_of_le_of_ne (hs1 hpos) (Ne.symm h0)
      have := (F32.word_cmp32 hx (c := Tgamma.wXHI) (by unfold Tgamma.wXHI; norm_num)).1 hlt
      rw [Tgamma.vXHI, abs_of_pos hX0] at this
      exact ⟨by linarith only [hX0], this⟩
    · rw [ite_eq_right hpos] at hreg_b
      have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ Tgamma.wNeg := by simpa using hreg_b
      have hXn : F32.val x < 0 := lt_of_le_of_ne (hs2 (not_lt.1 hpos)) h0
      have hv : F32.wordAbs32 Tgamma.wNeg = 85 / 2 := by
        unfold F32.wordAbs32 Tgamma.wNeg; norm_num
      have hc2 := F32.word_cmp32 hx (c := Tgamma.wNeg) (by unfold Tgamma.wNeg; norm_num)
      have : |F32.val x| ≤ 85 / 2 := by
        rw [← hv]
        rcases hle.eq_or_lt with h | h
        · exact (hc2.2.1 h).le
        · exact (hc2.1 h).le
      rw [abs_of_neg hXn] at this
      exact ⟨by linarith only [this], by linarith only [hXn]⟩
  obtain ⟨hlo, hhi⟩ := hlohi
  obtain ⟨fk, ek, hG⟩ := ker_err .nearest hQ hT hE hx hreg hlo hhi
  have e1 : lgFastL TW Lf ux =
      Lf (ExecFloat.Binary.abs (kerM .nearest TW (axW x) (extM .nearest x))) := by
    unfold lgFastL; simp only []; rw [ite_eq_left hreg_b, hzx]; rfl
  set k := kerM .nearest TW (axW x) (extM .nearest x) with hkd
  set g := |Real.Gamma (F32.val x)| with hgd
  obtain ⟨hε0, hε⟩ := kerB_le (F32.val x)
  have hg0 : 1 / 2 ^ 176 ≤ g := abs_gamma_ge (by linarith only [hlo]) hreg
  have hgp : 0 < g := lt_of_lt_of_le (by norm_num) hg0
  have fa := abs_fin fk
  have va := val_abs fk
  have hvg : |val (ExecFloat.Binary.abs k) - g| ≤ kerB (F32.val x) * g := by
    rw [va]; exact (abs_abs_sub_abs_le_abs_sub _ _).trans ek
  have hvpos : 0 < val (ExecFloat.Binary.abs k) := by
    have h1 := (abs_le.1 hvg).1
    have h2 := mul_le_mul_of_nonneg_right hε hgp.le
    have h3 : (1 : ℝ) / 2 ^ 46 * g ≤ 1 / 2 * g :=
      mul_le_mul_of_nonneg_right (by norm_num) hgp.le
    linarith only [h1, h2, h3, hgp]
  obtain ⟨fl, el⟩ := hL.1 _ fa hvpos
  rw [e1] at hc ⊢
  set v := ExecFloat.Binary.abs k with hvd
  set l' := Lf v with hl'd
  have hulp := Mathri.Pow.ulp_le_abs64 (Real.log (val v))
  have h2p : (2 : ℝ) ^ p ≤ 2 ^ (26 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
  have hu0 : 0 ≤ F64.ulp (Real.log (val v)) := (by positivity : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ)).trans (ulp64_ge_min _)
  have hlr : |val l' - Real.log (val v)| ≤ 1 / 2 ^ 26 * |Real.log (val v)| + 1 / 2 ^ 1048 := by
    refine el.trans ?_
    refine (mul_le_mul_of_nonneg_right h2p hu0).trans ?_
    refine (mul_le_mul_of_nonneg_left hulp (by positivity)).trans ?_
    rw [show ((2 : ℝ) ^ (26 : ℤ)) = 2 ^ 26 by norm_num]
    linarith only []
  -- the guard
  have hfa := abs_fin fl
  have hguard : 1 / 2 ^ 16 ≤ |val l'| := by
    have h := not_lt.1 ((lt_iff hfa hθ.1).not.1 hc)
    rw [val_abs fl, hθ.2] at h
    push_cast at h; exact h
  obtain ⟨hyF, hl124, hlg⟩ := fast_real hg0 hG hε0 hε hvg (by rw [va] at hlr ⊢; exact hlr) hguard
  rw [hl'd] at hyF hl124
  have hl : lgam (F32.val x) = Real.log g := rfl
  have hM : (124 : ℝ) ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; norm_num
  have hmax : |val l'| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]; norm_num; linarith only [hl124]
  obtain ⟨rf, rv⟩ := F32.rndBF_spec .nearest fl hmax
  rw [hl] at *
  refine ⟨fun _ => ⟨rf, ?_⟩, fun h' => absurd h' (not_lt.2 (by linarith only [hlg, hM]))⟩
  rw [zpow_zero, one_mul]
  exact F32.faithful_of_le rv (hyF.trans (by have := F32.half_ulp_rel (Real.log g); norm_num at this ⊢; linarith only [this]))

/-- **The ends** are `endsF`'s. -/
theorem lgFastF_ends (TW : TgWords) (Lf : Binary64 → Binary64) (slowF : Binary32 → Binary32) :
    LgammaEnds32 (lgFastF TW Lf slowF) := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩ <;> unfold lgFastF
  · exact endsF_nan hx _
  · exact endsF_const.1 _
  · exact endsF_const.2.1 _
  · exact endsF_const.2.2.1 _
  · exact endsF_const.2.2.2.1 _
  · exact endsF_const.2.2.2.2.1 _
  · exact endsF_const.2.2.2.2.2 _
  · exact endsF_pole hx hn hv _

/-- **The fast `mathri_lgammaf_p0` in round-to-nearest**, from the specs of its parts: the
kernel's checks, the logarithm `L` (within `2^p ≤ 2^26` ulp) and the slow program. -/
theorem lgFastFn_spec {TW : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} (hQ : PolyOK TW cs E)
    (hT : TinyOK G) (hE : EndsOK cs E) {L : Mathri.IR.Exp [.f64] .f64} {Lf : Binary64 → Binary64}
    {p : ℤ} (hp : p ≤ 26) (hLs : Mathri.Log.LogSpec64 Lf p)
    (hL : ∀ v, L.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v .nil) = Lf v)
    {slow : Mathri.IR.Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hS : ∀ x, slow.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = slowF x)
    (hs : LgammaSpec32 slowF 0) (ln name : String) :
    LgammaSpec32 (lgFastFn ln L TW slow name).run 0 := by
  rw [show (lgFastFn ln L TW slow name).run = lgFastF TW Lf slowF from
    funext (lgFastFn_run ln L TW slow Lf slowF name hL hS)]
  exact ⟨fun x hx hreg => lgFastF_close hQ hT hE hp hLs hs hx hreg, lgFastF_ends TW Lf slowF⟩

end Mathri.Lgamma
