/-
The main arm of the binary32 `log2p1` programs (`Mathri.Log2p1.lpMainM`) in any rounding mode, for
a finite `-1 < x` with `|x| ≥ 2^-13`, around a kernel within `eK·|log2 vh| + 16η` of `log2 vh`:
within `(eK·(1 + 2^-9) + 1.25·2^-52)·|log2 (1 + x)|` of `log2 (1 + x)` (`lpMain_err`), and exact
when `1 + x = 2^k` and the kernel is exact there (`lpMain_exact`).

* Below `2^24`, `v = 1 + x` is exact (`onGrid_one_add`), `vh` its rounding to binary32 (within
  `2^-23` relatively), `v - vh` exact by Sterbenz's lemma, and `c` the rounded `γ = (v - vh)/vh`,
  `|γ| ≤ 2^-23·(1 + 2^-22)` (`lpFront`).
* From `2^24`, `vh = x` and `c` is within `(1 + 2^-20)·2^-52` of `γ = 1/x` (`lpFrontBig`).

Then `log2 (1 + x) = log2 vh + log2 (1 + γ)`, and `Mathri.Log2p1.corr_err`, `assemble` give the
bound.
-/
module

public import Mathri.Log2p1.F32.Fn
public import Mathri.Log2p1.Spec
import Mathri.Log2p1.F32.Word
import Mathri.Log2p1.F32.Ops
import Mathri.Log2p1.F32.Corr
import Mathri.Log2p1.Real
import Mathri.F64.ModeDiv
import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The constants -/

theorem wOne_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  simpa using this

theorem lpW_t1 : Fin64 (f64w lpW.t1) ∧ |val (f64w lpW.t1) - 1 / Real.log 2| ≤ 1 / 2 ^ 53 := by
  obtain ⟨f, v⟩ := of_decodes (w := lpW.t1) (q := 3248660424278399 / 2 ^ 51) (by decide +kernel)
  refine ⟨f, ?_⟩
  obtain ⟨h1, h2⟩ := lam_mem
  have a : -(1 : ℚ) / 2 ^ 53 ≤ 3248660424278399 / 2 ^ 51 - lamHi := by
    norm_num [lamHi, Mathri.Real.ln2Lo]
  have b : (3248660424278399 / 2 ^ 51 : ℚ) - lamLo ≤ 1 / 2 ^ 53 := by
    norm_num [lamLo, Mathri.Real.ln2Hi]
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a' b'
  rw [v, abs_le]
  constructor <;> linarith only [a', b', h1, h2]

theorem lpW_t2 : Fin64 (f64w lpW.t2) ∧ |val (f64w lpW.t2) + 1 / Real.log 2 / 2| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := lpW.t2) (q := -3248660424278399 / 2 ^ 52) (by decide +kernel)
  refine ⟨f, ?_⟩
  obtain ⟨h1, h2⟩ := lam_mem
  have a : -(1 : ℚ) / 2 ^ 54 ≤ -3248660424278399 / 2 ^ 52 + lamLo / 2 := by
    norm_num [lamLo, Mathri.Real.ln2Hi]
  have b : (-3248660424278399 / 2 ^ 52 : ℚ) + lamHi / 2 ≤ 1 / 2 ^ 54 := by
    norm_num [lamHi, Mathri.Real.ln2Lo]
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a' b'
  rw [v, abs_le]
  constructor <;> linarith only [a', b', h1, h2]

/-! ## The front -/

/-- `1 + x ≥ 2^-24` for a binary32 `x > -1`. -/
theorem one_add_ge {x : Binary32} (hx : F32.Fin32 x) (hl : -1 < F32.val x) :
    1 / 2 ^ 24 ≤ 1 + F32.val x := by
  rcases le_or_gt (-1 / 2) (F32.val x) with h | h
  · linarith only [h]
  · have ha : (2 : ℝ) ^ (-1 : ℤ) ≤ |F32.val x| := by
      rw [abs_of_neg (by linarith only [h])]; norm_num; linarith only [h]
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-1) ha
    rw [hn] at hl ⊢
    norm_num at hl ⊢
    have h1 : (-16777216 : ℝ) < n := by
      have := mul_lt_mul_of_pos_right hl (by norm_num : (0 : ℝ) < 2 ^ 24)
      rw [mul_assoc] at this; norm_num at this; linarith only [this]
    have h2 : (-16777215 : ℤ) ≤ n := by
      have : (-16777216 : ℤ) < n := by exact_mod_cast h1
      omega
    have h3 : (-16777215 : ℝ) ≤ n := by exact_mod_cast h2
    nlinarith only [h3]

variable (m : Mode)

/-- **The front below `2^24`**: `vh` is within `2^-23` of `1 + x` relatively, and `c` is the
rounded `(1 + x - vh)/vh`. -/
theorem lpFront {x : Binary32} (hx : F32.Fin32 x) (hl : -1 < F32.val x)
    (hs : 1 / 2 ^ 13 ≤ |F32.val x|) (hb : F32.val x < 2 ^ 24) :
    F32.Fin32 (lpVh m (F32.wordOf x) x) ∧
      |F32.val (lpVh m (F32.wordOf x) x) - (1 + F32.val x)| ≤ (1 + F32.val x) / 2 ^ 23 ∧
      Fin64 (lpC m (F32.wordOf x) x) ∧
      |val (lpC m (F32.wordOf x) x) -
          (1 + F32.val x - F32.val (lpVh m (F32.wordOf x) x)) / F32.val (lpVh m (F32.wordOf x) x)| ≤
        2 * u * |(1 + F32.val x - F32.val (lpVh m (F32.wordOf x) x)) /
          F32.val (lpVh m (F32.wordOf x) x)| + 2 * η := by
  have hbig : lpBig (F32.wordOf x) = false := by
    rw [lpBig_eq hx]; simp only [decide_eq_false_iff_not, not_le]; exact hb
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨f1, v1⟩ := wOne_spec
  have hV := one_add_ge hx hl
  have hVb : 1 + F32.val x < 2 ^ 24 + 1 := by linarith only [hb]
  have hsum : |val (f64w wOne) + val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, vX, abs_of_pos (by linarith only [hV])]
    exact hVb.le.trans (by norm_num)
  obtain ⟨fv, vv⟩ := addM_exact m f1 fX hsum
    (by rw [v1, vX]; exact onGrid_one_add hx hs hl hb)
  rw [v1, vX] at vv
  set v := add64M m (f64w wOne) (extM m x) with hvd
  have hvh : lpVh m (F32.wordOf x) x = rndM m v := by
    unfold lpVh; rw [hbig]; rfl
  obtain ⟨fh, eh⟩ := rnd32M_rel m fv
    (by rw [vv, abs_of_pos (by linarith only [hV])]; exact le_trans (by norm_num) hV)
    (by rw [vv, abs_of_pos (by linarith only [hV])]; exact hVb.le.trans (by norm_num))
  rw [vv, abs_of_pos (by linarith only [hV] : (0 : ℝ) < 1 + F32.val x)] at eh
  rw [← hvh] at fh eh
  set vh := lpVh m (F32.wordOf x) x with hvhd
  refine ⟨fh, eh, ?_⟩
  obtain ⟨fd, vd⟩ := extM_spec m fh
  have hlo : (1 + F32.val x) * (1 - 1 / 2 ^ 23) ≤ F32.val vh := by
    have := (abs_le.1 eh).1; linarith only [this]
  have hhi : F32.val vh ≤ (1 + F32.val x) * (1 + 1 / 2 ^ 23) := by
    have := (abs_le.1 eh).2; linarith only [this]
  have hvh0 : 0 < F32.val vh := lt_of_lt_of_le (by nlinarith only [hV]) hlo
  -- `v - vh`, exact
  have hst : Model.roundAt fmt (val v - val (extM m vh)) = val v - val (extM m vh) := by
    refine sterbenz (onGrid_val fv) (onGrid_val fd) ?_ ?_ <;> rw [vv, vd] <;> nlinarith only [hlo, hhi, hV]
  have hg : OnGrid (val v - val (extM m vh)) := by
    have := onGrid_roundAt (val v - val (extM m vh)); rwa [hst] at this
  have hdb : |val v - val (extM m vh)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vv, vd]
    refine (show |1 + F32.val x - F32.val vh| ≤ 2 ^ 24 + 1 by
      rw [abs_sub_comm]; refine eh.trans ?_
      have : (1 + F32.val x) / 2 ^ 23 ≤ (2 ^ 24 + 1) / 2 ^ 23 := by gcongr
      linarith only [this]).trans (by norm_num)
  obtain ⟨fdd, vdd⟩ := subM_exact m fv fd hdb hg
  rw [vv, vd] at vdd
  -- `c`
  have hq : |val (sub64M m v (extM m vh)) / val (extM m vh)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vdd, vd, abs_div, abs_of_pos hvh0, div_le_iff₀ hvh0]
    have : |1 + F32.val x - F32.val vh| ≤ F32.val vh := by
      rw [abs_sub_comm]; refine eh.trans ?_
      nlinarith only [hlo, hV]
    refine this.trans ?_
    have h1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    nlinarith only [h1, hvh0]
  obtain ⟨fc, ec⟩ := divM_err m fdd fd (by rw [vd]; exact hvh0.ne') hq
  rw [vdd, vd] at ec
  exact ⟨fc, ec⟩

/-- **The front from `2^24`**: `vh = x`, and `c` is within `(1 + 2^-20)·2^-52` of `1/x`. -/
theorem lpFrontBig {x : Binary32} (hx : F32.Fin32 x) (hb : 2 ^ 24 ≤ F32.val x) :
    F32.Fin32 (lpVh m (F32.wordOf x) x) ∧ F32.val (lpVh m (F32.wordOf x) x) = F32.val x ∧
      Fin64 (lpC m (F32.wordOf x) x) ∧
      |val (lpC m (F32.wordOf x) x) - 1 / F32.val x| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 52 := by
  have hbig : lpBig (F32.wordOf x) = true := by
    rw [lpBig_eq hx]; simp only [decide_eq_true_eq]; exact hb
  have hvh : lpVh m (F32.wordOf x) x = rndM m (extM m x) := by
    unfold lpVh; rw [hbig]; rfl
  obtain ⟨fh, eh⟩ := rnd32M_ext m hx
  rw [← hvh] at fh eh
  refine ⟨fh, eh, ?_⟩
  set vh := lpVh m (F32.wordOf x) x with hvhd
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨f1, v1⟩ := wOne_spec
  have hxm : F32.val x ≤ 2 ^ 128 := by
    have := Model.abs_toReal_le_posMaxFinite_of_isFinite _ hx
    have h2 : (Model.posMaxFinite F32.fmt).toReal ≤ 2 ^ 128 := by rw [F32.posMax_eq]; norm_num
    exact (le_abs_self _).trans (this.trans h2)
  have hsum : |val (f64w wOne) + val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, vX, abs_of_pos (by linarith only [hb])]
    exact (show 1 + F32.val x ≤ 2 ^ 129 by linarith only [hxm]).trans (by norm_num)
  obtain ⟨fv, ev⟩ := addM_err m f1 fX hsum
  rw [v1, vX, abs_of_pos (by linarith only [hb] : (0 : ℝ) < 1 + F32.val x)] at ev
  set v := add64M m (f64w wOne) (extM m x) with hvd
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  have hη0 : 0 ≤ η := by positivity
  rw [hu] at ev
  have hv1 := (abs_le.1 ev).1
  have hv2 := (abs_le.1 ev).2
  obtain ⟨fd, vd⟩ := extM_spec m fh
  rw [eh] at vd
  have hst : Model.roundAt fmt (val v - val (extM m vh)) = val v - val (extM m vh) := by
    refine sterbenz (onGrid_val fv) (onGrid_val fd) ?_ ?_ <;> rw [vd] <;> nlinarith only [hv1, hv2, hb, hη]
  have hg : OnGrid (val v - val (extM m vh)) := by
    have := onGrid_roundAt (val v - val (extM m vh)); rwa [hst] at this
  -- `d = v - x`, with `|d - 1| ≤ 2^-52·(1 + x) + 2η`
  have hd1 : |val v - F32.val x - 1| ≤ 1 / 2 ^ 52 * (1 + F32.val x) + 2 * η := by
    rw [show val v - F32.val x - 1 = val v - (1 + F32.val x) by ring]; exact ev
  have hdb : |val v - val (extM m vh)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vd]
    have := abs_le_of_sub hd1
    refine this.trans ?_
    have h2 : 1 / 2 ^ 52 * (1 + F32.val x) ≤ 2 ^ 77 + 1 := by
      have : 1 + F32.val x ≤ 2 ^ 129 := by linarith only [hxm]
      calc 1 / 2 ^ 52 * (1 + F32.val x) ≤ 1 / 2 ^ 52 * 2 ^ 129 := by gcongr
        _ ≤ 2 ^ 77 + 1 := by norm_num
    calc |(1 : ℝ)| + (1 / 2 ^ 52 * (1 + F32.val x) + 2 * η) ≤ 1 + (2 ^ 77 + 1 + 1) := by
          rw [abs_one]; linarith only [h2, hη]
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨fdd, vdd⟩ := subM_exact m fv fd hdb hg
  rw [vd] at vdd
  have hx0 : 0 < F32.val x := by linarith only [hb]
  have hq : |val (sub64M m v (extM m vh)) / val (extM m vh)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vdd, vd, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    have := abs_le_of_sub hd1
    rw [abs_one] at this
    have h1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have h3 : 1 + (1 / 2 ^ 52 * (1 + F32.val x) + 2 * η) ≤ F32.val x := by linarith only [hb]
    nlinarith only [h1, hx0, this, h3]
  obtain ⟨fc, ec⟩ := divM_err m fdd fd (by rw [vd]; exact hx0.ne') hq
  rw [vdd, vd, hu] at ec
  refine ⟨fc, ?_⟩
  -- `|c - d/x| + |d/x - 1/x|`
  have hdx : |(val v - F32.val x) / F32.val x - 1 / F32.val x| ≤
      1 / 2 ^ 52 * (1 + 1 / 2 ^ 24) + 2 * η / 2 ^ 24 := by
    rw [← sub_div, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    refine hd1.trans ?_
    have : 2 * η ≤ 2 * η / 2 ^ 24 * F32.val x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; nlinarith only [hb, hη0]
    have h2 : 1 / 2 ^ 52 * (1 + F32.val x) ≤ 1 / 2 ^ 52 * (1 + 1 / 2 ^ 24) * F32.val x := by
      nlinarith only [hb]
    linarith only [this, h2]
  have hdx2 : |(val v - F32.val x) / F32.val x| ≤ 1 / 2 ^ 23 := by
    have := abs_le_of_sub hdx
    have h1 : |1 / F32.val x| ≤ 1 / 2 ^ 24 := by
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num) hb
    linarith only [this, h1, hη]
  have e : val (div64M m (sub64M m v (extM m vh)) (extM m vh)) - 1 / F32.val x =
      (val (div64M m (sub64M m v (extM m vh)) (extM m vh)) - (val v - F32.val x) / F32.val x) +
        ((val v - F32.val x) / F32.val x - 1 / F32.val x) := by ring
  unfold lpC
  rw [← hvd, e]
  refine (abs_add_le _ _).trans ?_
  have h3 : 1 / 2 ^ 52 * |(val v - F32.val x) / F32.val x| ≤ 1 / 2 ^ 52 * (1 / 2 ^ 23) :=
    mul_le_mul_of_nonneg_left hdx2 (by norm_num)
  linarith only [ec, hdx, h3, hη, hη0]

end Mathri.Log2p1
