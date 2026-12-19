/-
The numerator and the denominator of the binary64 `tanh` program of every mode
(`Mathri.Sinh.thaND`) on binary64 numbers, from the kernel of `exp_cr` on `-2a`:

* `thaPh_spec`: `q = 2^(ie - 1)` by the word, `P = th·q` exact (a scaling by a power of two),
  `F = fl·q` rounded, `Ph = P + F` rounded and `Pl = F - (Ph - P)` with `Ph - P` exact
  (`Mathri.F64.f2s_first_onGrid`): `Ph + Pl` within `18·2^-65·A + 2^-103` of `A = e^(-2a)/2`;
* `thaNDF_spec`: `nh = 1/2 - Ph` and `dh = 1/2 + Ph` rounded, `1/2 - nh` and `dh - 1/2` exact
  (`f2s_first_onGrid` again), the low parts rounded: the hypotheses of the quotient
  (`Mathri.Sinh.thaDiv_spec`), `N/D` within `2^-59` of `(1/2 - A)/(1/2 + A)`.

The real-number steps are in `Mathri.Sinh.F64.AnyMode.TanhNDErr`.
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhFn
import Mathri.Sinh.F64.AnyMode.TanhNDErr
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- What the exp path's numerator and denominator satisfy, against `T`: the hypotheses of the
quotient (`Mathri.Sinh.thaDiv_spec`). -/
def ThaND (nh nl dh dl : Binary64) (T : ℝ) : Prop :=
  Fin64 nh ∧ Fin64 nl ∧ Fin64 dh ∧ Fin64 dl ∧ 1 / 2 ≤ val dh ∧ val dh ≤ 1 ∧ 0 ≤ val nh ∧
    val nh ≤ 1 / 2 ∧ |val nl| ≤ 1 / 2 ^ 50 ∧ |val dl| ≤ 1 / 2 ^ 50 ∧
    |(val nh + val nl) / (val dh + val dl) - T| ≤ 1 / 2 ^ 59 ∧ 1 / 9 ≤ T

/-- The numerator and the denominator from `Ph + Pl`. -/
noncomputable def thaNDF (m : Mode) (Ph Pl : Binary64) :
    Binary64 × Binary64 × Binary64 × Binary64 :=
  let nh := ExecFloat.Binary.sub (d64 wHalfC) Ph m
  let dh := ExecFloat.Binary.add (d64 wHalfC) Ph m
  (nh, ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wHalfC) nh m) Ph m)
      Pl m,
    dh, ExecFloat.Binary.add (ExecFloat.Binary.sub Ph (ExecFloat.Binary.sub dh (d64 wHalfC) m) m)
      Pl m)

/-- `Ph` and `Pl` from a kernel's `(th, fl, sb)`. -/
noncomputable def thaPh (m : Mode) (k : Binary64 × Binary64 × BitVec 64) : Binary64 × Binary64 :=
  let q := scaleF (d64 wHalfC) k.2.2
  let P := ExecFloat.Binary.mul k.1 q m
  let F := ExecFloat.Binary.mul k.2.1 q m
  let Ph := ExecFloat.Binary.add P F m
  (Ph, ExecFloat.Binary.sub F (ExecFloat.Binary.sub Ph P m) m)

theorem thaND_eq (m : Mode) (k : Binary64 × Binary64 × BitVec 64) :
    thaND m k = thaNDF m (thaPh m k).1 (thaPh m k).2 := rfl

theorem half_spec'' : Fin64 (d64 wHalfC) ∧ val (d64 wHalfC) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalfC) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem b1023 {x : ℝ} (h : |x| ≤ 4) : |x| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **The numerator and the denominator** from `Ph + Pl` within `18·2^-65·A + 2^-103` of `A`. -/
theorem thaNDF_spec (m : Mode) {Ph Pl : Binary64} (fPh : Fin64 Ph) (fPl : Fin64 Pl)
    (h0 : 0 ≤ val Ph) (h1 : val Ph ≤ 41 / 100) (hPl : |val Pl| ≤ 1 / 2 ^ 52) {A : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 3903 / 10000)
    (hV : |val Ph + val Pl - A| ≤ 18 * A / 2 ^ 65 + 1 / 2 ^ 103) :
    ThaND (thaNDF m Ph Pl).1 (thaNDF m Ph Pl).2.1 (thaNDF m Ph Pl).2.2.1 (thaNDF m Ph Pl).2.2.2
      ((1 / 2 - A) / (1 / 2 + A)) := by
  obtain ⟨fh, vh⟩ := half_spec''
  have gh : OnGrid (1 / 2 : ℝ) := by rw [← vh]; exact onGrid_val fh
  have gPh := onGrid_val fPh
  have aPh : |val Ph| ≤ 41 / 100 := by rw [abs_of_nonneg h0]; exact h1
  have aPh' : |val Ph| ≤ |(1 : ℝ) / 2| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [aPh]
  have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |(1 : ℝ) / 2| := by norm_num
  unfold thaNDF
  dsimp only
  -- `nh`
  obtain ⟨fnh, vnh⟩ := subM_spec m fh fPh (b1023 (by rw [vh, abs_le]; constructor <;> linarith only [h0, h1]))
  rw [vh] at vnh
  set nh := ExecFloat.Binary.sub (d64 wHalfC) Ph m
  have hnh0 : 0 ≤ val nh := by
    rw [vnh, ← roundAtM_of_onGrid m onGrid_zero]
    exact Model.roundAt_mono fmt (by linarith only [h1]) m
  have hnh1 : val nh ≤ 1 / 2 := by
    rw [vnh]
    calc Model.roundAt fmt (1 / 2 - val Ph) m ≤ Model.roundAt fmt (1 / 2) m :=
          Model.roundAt_mono fmt (by linarith only [h0]) m
      _ = 1 / 2 := roundAtM_of_onGrid m gh
  have hn := weakM (show |val nh - (1 / 2 - val Ph)| ≤ 2 * u * |1 / 2 - val Ph| + 2 * η by
    rw [vnh]; exact roundAtM_err m _)
  -- `1/2 - nh`, exactly
  have g1 : OnGrid (1 / 2 - val nh) := by
    have := f2s_first_onGrid m gh (onGrid_neg gPh) (by rw [abs_neg]; exact aPh') h1000
    rwa [← sub_eq_add_neg, ← vnh] at this
  obtain ⟨fe1, ve1⟩ := subM_exact m fh fnh
    (b1023 (by rw [vh, abs_le]; constructor <;> linarith only [hnh0, hnh1])) (by rw [vh]; exact g1)
  rw [vh] at ve1
  -- `e2`, `nl`
  obtain ⟨fe2, ee2⟩ := subM_err m fe1 fPh
    (b1023 (by rw [ve1, abs_le]; constructor <;> linarith only [hnh0, hnh1, h0, h1]))
  rw [ve1] at ee2
  have ee2' := weakM ee2
  have ae2 : |val (ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wHalfC) nh m) Ph m)| ≤ 2 := by
    have k1 := abs_le_of_sub ee2'
    have k2 : |1 / 2 - val nh - val Ph| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hnh0, hnh1, h0, h1]
    linarith only [k1, k2]
  obtain ⟨fnl, enl⟩ := subM_err m fe2 fPl (b1023 (by
    have := abs_sub (val (ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wHalfC) nh m) Ph m))
      (val Pl)
    linarith only [this, ae2, hPl]))
  obtain ⟨anl, eN⟩ := thaN_real h0 h1 hPl hn ee2' (weakM enl)
  -- `dh`
  obtain ⟨fdh, vdh⟩ := addM_spec m fh fPh (b1023 (by rw [vh, abs_le]; constructor <;> linarith only [h0, h1]))
  rw [vh] at vdh
  set dh := ExecFloat.Binary.add (d64 wHalfC) Ph m
  have hdh1 : 1 / 2 ≤ val dh := by
    rw [vdh]
    calc (1 : ℝ) / 2 = Model.roundAt fmt (1 / 2) m := (roundAtM_of_onGrid m gh).symm
      _ ≤ Model.roundAt fmt (1 / 2 + val Ph) m := Model.roundAt_mono fmt (by linarith only [h0]) m
  have hdh2 : val dh ≤ 1 := by
    rw [vdh]
    calc Model.roundAt fmt (1 / 2 + val Ph) m ≤ Model.roundAt fmt 1 m :=
          Model.roundAt_mono fmt (by linarith only [h1]) m
      _ = 1 := roundAtM_of_onGrid m onGrid_one
  have hd := weakM (show |val dh - (1 / 2 + val Ph)| ≤ 2 * u * |1 / 2 + val Ph| + 2 * η by
    rw [vdh]; exact roundAtM_err m _)
  -- `dh - 1/2`, exactly
  have g2 : OnGrid (val dh - 1 / 2) := by
    have := f2s_first_onGrid m gh gPh aPh' h1000
    rw [← vdh] at this
    have := onGrid_neg this
    rwa [neg_sub] at this
  obtain ⟨fd0, vd0⟩ := subM_exact m fdh fh
    (b1023 (by rw [vh, abs_le]; constructor <;> linarith only [hdh1, hdh2])) (by rw [vh]; exact g2)
  rw [vh] at vd0
  obtain ⟨fd1, ed1⟩ := subM_err m fPh fd0
    (b1023 (by rw [vd0, abs_le]; constructor <;> linarith only [hdh1, hdh2, h0, h1]))
  rw [vd0] at ed1
  have ed1' := weakM ed1
  have ad1 : |val (ExecFloat.Binary.sub Ph (ExecFloat.Binary.sub dh (d64 wHalfC) m) m)| ≤ 2 := by
    have k1 := abs_le_of_sub ed1'
    have k2 : |val Ph - (val dh - 1 / 2)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hdh1, hdh2, h0, h1]
    linarith only [k1, k2]
  obtain ⟨fdl, edl⟩ := addM_err m fd1 fPl (b1023 (by
    have := abs_add_le (val (ExecFloat.Binary.sub Ph (ExecFloat.Binary.sub dh (d64 wHalfC) m) m))
      (val Pl)
    linarith only [this, ad1, hPl]))
  obtain ⟨adl, eD⟩ := thaD_real h0 h1 hPl hd ed1' (weakM edl)
  -- the ratio
  have hV' := abs_le.1 hV
  have eN' := abs_le.1 eN
  have eD' := abs_le.1 eD
  have hN : |val nh + val (ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub
      (d64 wHalfC) nh m) Ph m) Pl m) - (1 / 2 - A)| ≤ 18 * A / 2 ^ 65 + 1 / 2 ^ 100 := by
    rw [abs_le]; constructor <;> linarith only [hV'.1, hV'.2, eN'.1, eN'.2]
  have hD : |val dh + val (ExecFloat.Binary.add (ExecFloat.Binary.sub Ph
      (ExecFloat.Binary.sub dh (d64 wHalfC) m) m) Pl m) - (1 / 2 + A)| ≤
      18 * A / 2 ^ 65 + 1 / 2 ^ 100 := by
    rw [abs_le]; constructor <;> linarith only [hV'.1, hV'.2, eD'.1, eD'.2]
  have hT9 : 1 / 9 ≤ (1 / 2 - A) / (1 / 2 + A) := by
    rw [le_div_iff₀ (by linarith only [hA0])]; linarith only [hA1]
  exact ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, anl, adl, thaRatio_real hA0 hA1 hN hD, hT9⟩

set_option maxHeartbeats 1000000 in
/-- **`Ph + Pl` against `A`** from a kernel within `13·2^-65·th` of `K`, `K·2^(ie - 1) = A`. -/
theorem thaPh_spec (m : Mode) {k : Binary64 × Binary64 × BitVec 64} {ie : ℤ}
    (hsc : (k.2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52)) (hie1 : -60 ≤ ie) (hie2 : ie ≤ 1)
    (fth : Fin64 k.1) (ffl : Fin64 k.2.1) (t1 : 1 ≤ val k.1) (t2 : val k.1 ≤ 2)
    (hfl : |val k.2.1| ≤ val k.1 / 2 ^ 12) {K A : ℝ}
    (hK : |val k.1 + val k.2.1 - K| ≤ 13 * val k.1 / 2 ^ 65) (hA : K * 2 ^ (ie - 1) = A)
    (hA0 : 1 / 2 ^ 60 ≤ A) (hA1 : A ≤ 3903 / 10000) :
    Fin64 (thaPh m k).1 ∧ Fin64 (thaPh m k).2 ∧ 0 ≤ val (thaPh m k).1 ∧
      val (thaPh m k).1 ≤ 41 / 100 ∧ |val (thaPh m k).2| ≤ 1 / 2 ^ 52 ∧
      |val (thaPh m k).1 + val (thaPh m k).2 - A| ≤ 18 * A / 2 ^ 65 + 1 / 2 ^ 103 := by
  obtain ⟨th, fl, sb⟩ := k
  dsimp only at hsc fth ffl t1 t2 hfl hK ⊢
  obtain ⟨fh, vh⟩ := half_spec''
  have hQ := two_zpow_pos (ie - 1)
  have hq1 : (2 : ℝ) ^ (-61 : ℤ) ≤ 2 ^ (ie - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hq2 : (2 : ℝ) ^ (ie - 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have ehq : (1 : ℝ) / 2 * 2 ^ ie = 2 ^ (ie - 1) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  -- `q`
  have hsF : scaleF (d64 wHalfC) sb = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (d64 wHalfC)) + BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    unfold scaleF; rw [hsc]
  obtain ⟨fq, vq⟩ := scale_word fh ie (by rw [vh]; norm_num) (by rw [vh, ehq]; exact le_trans (by norm_num) hq1)
    (by rw [vh, ehq]; exact lt_of_le_of_lt hq2 (by norm_num))
  rw [← hsF, vh, ehq] at vq
  rw [← hsF] at fq
  unfold thaPh
  dsimp only
  set q := scaleF (d64 wHalfC) sb
  -- `P`, exactly
  have hth : |val th| = val th := abs_of_pos (by linarith only [t1])
  obtain ⟨fP, vP⟩ := mulM_spec m fth fq (by
    rw [vq, abs_mul, hth, abs_of_pos hQ]
    have := mul_le_mul t2 hq2 hQ.le (by norm_num)
    exact this.trans (by norm_num))
  rw [vq, roundAtM_mul_two_zpow m (ie - 1) (by rw [hth]; exact le_trans (by norm_num) t1)
    (by rw [abs_mul, hth, abs_of_pos hQ]
        have := mul_le_mul t1 hq1 (by positivity) (by linarith only [t1])
        exact le_trans (by norm_num) this),
    roundAtM_of_onGrid m (onGrid_val fth)] at vP
  set P := ExecFloat.Binary.mul th q m
  -- `F`
  have afl : |val fl| ≤ 1 := hfl.trans (by linarith only [t2])
  obtain ⟨fF, eF⟩ := mulM_err m ffl fq (by
    rw [vq, abs_mul, abs_of_pos hQ]
    have := mul_le_mul afl hq2 hQ.le (by norm_num)
    exact this.trans (by norm_num))
  rw [vq] at eF
  set F := ExecFloat.Binary.mul fl q m
  obtain ⟨hPF, hPA1, hPA2, hF⟩ := thaV_real t1 hfl hQ hK hA hA0 (weakM eF)
  rw [← vP] at hPF hPA1 hPA2
  -- `Ph`, `Ph - P` exactly, `Pl`
  have aP : |val P| ≤ 4 / 5 := by rw [abs_of_pos (by linarith only [hPA1, hA0])]; linarith only [hPA2, hA1]
  have aF : |val F| ≤ 1 / 100 := hF.trans (by linarith only [hA1])
  obtain ⟨fPh, vPh⟩ := addM_spec m fP fF (b1023 (by
    have := abs_add_le (val P) (val F); linarith only [this, aP, aF]))
  have ePh := weakM (show |val (ExecFloat.Binary.add P F m) - (val P + val F)| ≤
    2 * u * |val P + val F| + 2 * η by rw [vPh]; exact roundAtM_err m _)
  set Ph := ExecFloat.Binary.add P F m
  have gD : OnGrid (val Ph - val P) := by
    have := f2s_first_onGrid m (onGrid_val fP) (onGrid_val fF) (by
      rw [abs_of_pos (by linarith only [hPA1, hA0] : (0 : ℝ) < val P)]
      linarith only [hF, hPA1, hA0]) (by
      rw [abs_of_pos (by linarith only [hPA1, hA0] : (0 : ℝ) < val P)]
      exact le_trans (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 61)
        (by linarith only [hA0, hPA1]))
    rw [← vPh] at this
    have := onGrid_neg this
    rwa [neg_sub] at this
  have aPh : |val Ph| ≤ 1 := by
    have k1 := abs_le_of_sub ePh
    have k2 := abs_add_le (val P) (val F)
    linarith only [k1, k2, aP, aF]
  obtain ⟨fD, vD⟩ := subM_exact m fPh fP (b1023 (by
    have := abs_sub (val Ph) (val P); linarith only [this, aPh, aP])) gD
  obtain ⟨fPl, ePl⟩ := subM_err m fF fD (b1023 (by
    rw [vD]
    have k1 := abs_sub (val F) (val Ph - val P)
    have k2 := abs_sub (val Ph) (val P)
    linarith only [k1, k2, aF, aPh, aP]))
  obtain ⟨d1, d2, d3, d4⟩ := thaPh_real hPF hA0 hA1 ePh vD (weakM ePl)
  refine ⟨fPh, fPl, d2, d3, d4, ?_⟩
  have := abs_add_le (val Ph + val (ExecFloat.Binary.sub F (ExecFloat.Binary.sub Ph P m) m) -
    (val P + val F)) (val P + val F - A)
  rw [show val Ph + val (ExecFloat.Binary.sub F (ExecFloat.Binary.sub Ph P m) m) -
    (val P + val F) + (val P + val F - A) =
    val Ph + val (ExecFloat.Binary.sub F (ExecFloat.Binary.sub Ph P m) m) - A by ring] at this
  linarith only [this, d1, hPF]

end Mathri.Sinh
