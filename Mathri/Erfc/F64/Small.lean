/-
The small paths of the binary64 `erfc` kernel, `|x| < 7/16` and `-95/16 < x ≤ -7/16`: `1 - erf x`
from erf's pair `s + l` (`Mathri.Erf.e64KerM`, `|l| ≤ 2^-11`) or, below `2^-30`, from
`p = c1h·x`, as a pair `(H, L)` within `2^-54 - 2^-60` (relatively) of `erfc x` (`PairC`).

* `one_sub_spec`: `H = 1 - s` rounded, `1 - H` exact (`H ≥ 1/2` and `1/2` is a grid point), and
  `t = (1 - H) - s` rounded, so that `H + t = 1 - s` within `2^-100`.
* The error of erf's pair, `(2^-54 - 2^-60)·|erf x|`, fits in that of `erfc x` since
  `erf x ≤ erf(7/16) < 0.4648`: `|erf x| ≤ erfc x - 0.07`.
-/
module

public import Mathri.Erfc.F64.Fn
import Mathri.Erf.F64.Kernel
import Mathri.Erf.F64.Tiny
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.EFT
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Erf (e64B e64KerM)
open Mathri.Erf.F64.Data (words)

set_option exponentiation.threshold 2000

/-- A pair for `V`: what the last step (`Mathri.Erf.e64Fin`) needs. -/
def PairC (V : ℝ) (p : Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - V| ≤ e64B * |V| ∧
    |val p.2| ≤ |val p.1| / 4 ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val p.1| ∧ |val p.1| ≤ 2 ^ (1000 : ℤ)

private theorem one_spec : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact_mod_cast this

/-- `1 - H` is a grid point for a grid point `1/2 ≤ H ≤ 3`. -/
theorem one_sub_grid {H : ℝ} (hH : OnGrid H) (h1 : 1 / 2 ≤ H) (h2 : H ≤ 3) : OnGrid (1 - H) := by
  rcases lt_or_ge H 1 with hl | hl
  · obtain ⟨n, hn⟩ := exists_int_of_le hH (-1) (by rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
    have hp : (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 := by norm_num
    rw [hp] at hn
    have hn1 : (2 : ℝ) ^ 52 ≤ n := by
      have : (n : ℝ) = H * 2 ^ 53 := by rw [hn]; ring
      rw [this]; linarith only [h1]
    have hn2 : (n : ℝ) < 2 ^ 53 := by
      have : (n : ℝ) = H * 2 ^ 53 := by rw [hn]; ring
      rw [this]; linarith only [hl]
    have i1 : (2 : ℤ) ^ 52 ≤ n := by exact_mod_cast hn1
    have i2 : n < (2 : ℤ) ^ 53 := by exact_mod_cast hn2
    have e : 1 - H = ((2 ^ 53 - n : ℤ) : ℝ) * 2 ^ ((-1 : ℤ) - 52) := by
      rw [hp, hn]; push_cast; ring
    rw [e]
    exact onGrid_of_int_le _ _ (by rw [abs_le]; constructor <;> omega) (by norm_num)
  · obtain ⟨n, hn⟩ := exists_int_of_le hH 0 (by rw [abs_of_pos (by linarith only [h1])]; norm_num; exact hl)
    have hp : (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 := by norm_num
    rw [hp] at hn
    have hn1 : (2 : ℝ) ^ 52 ≤ n := by
      have : (n : ℝ) = H * 2 ^ 52 := by rw [hn]; ring
      rw [this]; linarith only [hl]
    have hn2 : (n : ℝ) ≤ 3 * 2 ^ 52 := by
      have : (n : ℝ) = H * 2 ^ 52 := by rw [hn]; ring
      rw [this]; linarith only [h2]
    have i1 : (2 : ℤ) ^ 52 ≤ n := by exact_mod_cast hn1
    have i2 : n ≤ 3 * (2 : ℤ) ^ 52 := by exact_mod_cast hn2
    have e : 1 - H = ((2 ^ 52 - n : ℤ) : ℝ) * 2 ^ ((0 : ℤ) - 52) := by
      rw [hp, hn]; push_cast; ring
    rw [e]
    exact onGrid_of_int_le _ _ (by rw [abs_le]; constructor <;> omega) (by norm_num)

/-- **`1 - s` as `H + t`**: `H = 1 - s` and `t = (1 - H) - s`, rounded in the mode `m`. -/
theorem one_sub_spec (m : Mode) {s : Binary64} (fs : Fin64 s) (hs1 : -(101 / 100) ≤ val s)
    (hs2 : val s ≤ 1 / 2) :
    Fin64 (sub64M m (f64w wOne64) s) ∧ Fin64 (sub64M m (sub64M m (f64w wOne64) (sub64M m (f64w wOne64) s)) s) ∧
      1 / 2 ≤ val (sub64M m (f64w wOne64) s) ∧ val (sub64M m (f64w wOne64) s) ≤ 3 ∧
      |val (sub64M m (f64w wOne64) s) + val (sub64M m (sub64M m (f64w wOne64) (sub64M m (f64w wOne64) s)) s) -
        (1 - val s)| ≤ 1 / 2 ^ 100 ∧
      |val (sub64M m (sub64M m (f64w wOne64) (sub64M m (f64w wOne64) s)) s)| ≤ 1 / 2 ^ 49 := by
  obtain ⟨f1, v1⟩ := one_spec
  have hη := η_le
  have hu := u_eq
  have hr : |val (f64w wOne64) - val s| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_le]; constructor <;> [skip; skip] <;>
      linarith only [hs1, hs2, (by norm_num : (4 : ℝ) ≤ 2 ^ (1023 : ℤ))]
  obtain ⟨fH, vH⟩ := subM_spec m f1 fs hr
  have eH := roundAtM_err m (val (f64w wOne64) - val s)
  unfold sub64M
  rw [← vH] at eH
  generalize ExecFloat.Binary.sub (f64w wOne64) s m = H at *
  rw [v1] at eH vH
  have h1s : 1 / 2 ≤ 1 - val s := by linarith only [hs2]
  have hH1 : 1 / 2 ≤ val H := by
    have := Model.roundAt_mono fmt h1s m
    rw [roundAtM_of_onGrid m (by simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num)), ← vH]
      at this
    exact this
  have h1sa : |1 - val s| = 1 - val s := abs_of_pos (by linarith only [h1s])
  rw [h1sa] at eH
  have hH3 : val H ≤ 3 := by
    have := (abs_le.1 eH).2; rw [hu] at this; linarith only [this, hs1, hη]
  obtain ⟨fD, vD⟩ := subM_exact (m := m) f1 fH (by rw [v1, abs_le]; constructor <;>
      linarith only [hH1, hH3, (by norm_num : (4 : ℝ) ≤ 2 ^ (1023 : ℤ))])
    (by rw [v1]; exact one_sub_grid (onGrid_val fH) hH1 hH3)
  rw [v1] at vD
  generalize ExecFloat.Binary.sub (f64w wOne64) H m = D at *
  have hds : |val D - val s| ≤ 1 / 2 ^ 50 := by
    rw [vD, show 1 - val H - val s = -(val H - (1 - val s)) by ring, abs_neg]
    rw [hu] at eH; linarith only [eH, hs1, hη]
  obtain ⟨ft, et⟩ := subM_err (m := m) fD fs (hds.trans (by norm_num))
  generalize ExecFloat.Binary.sub D s m = t at *
  rw [hu] at et
  have et' : |val t - (val D - val s)| ≤ 1 / 2 ^ 101 := by
    have := mul_le_mul_of_nonneg_left hds (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992))
    linarith only [et, this, hη]
  refine ⟨fH, ft, hH1, hH3, ?_, ?_⟩
  · have e : val H + val t - (1 - val s) = val t - (val D - val s) := by rw [vD]; ring
    rw [e]; linarith only [et']
  · have := abs_sub_abs_le_abs_sub (val t) (val D - val s); linarith only [this, et', hds]

/-! ## The last step -/

/-- Round-to-nearest: `RN(H + L)`. -/
theorem finC_rn {V : ℝ} {p : Binary64 × Binary64} (h : PairC V p) :
    Fin64 (Erf.finRN .nearest p.1 p.2) ∧ |val (Erf.finRN .nearest p.1 p.2) - V| ≤ ulp V := by
  obtain ⟨f1, f2, e3, e4, -, e6⟩ := h
  have hr : |val p.1 + val p.2| ≤ 2 ^ (1023 : ℤ) := by
    have : |val p.1 + val p.2| ≤ |val p.1| + |val p.2| := abs_add_le _ _
    have h1000 : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1022 : ℤ) / 2 := by
      rw [show (2 : ℝ) ^ (1022 : ℤ) / 2 = 2 ^ (1021 : ℤ) by
        rw [show (1022 : ℤ) = 1021 + 1 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h1022 : (2 : ℝ) ^ (1022 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hp : (0 : ℝ) ≤ 2 ^ (1022 : ℤ) := by positivity
    linarith only [this, e4, e6, h1000, h1022, hp]
  obtain ⟨f, vf⟩ := addM_spec (m := .nearest) f1 f2 hr
  refine ⟨f, ?_⟩
  unfold Erf.finRN add64M
  rw [vf]
  apply F64.faithful
  have hu := ulp_ge V
  have hB : (e64B : ℝ) = 1 / 2 ^ 54 - 1 / 2 ^ 60 := by unfold e64B; push_cast; ring
  rw [hB] at e3
  have h53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [h53] at hu
  have ha : 0 ≤ |V| := abs_nonneg _
  nlinarith only [e3, hu, ha]

/-- The directed modes: `fixDD`. -/
theorem finC_dir {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {V : ℝ}
    {p : Binary64 × Binary64} (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |V|) (h : PairC V p) :
    Fin64 (fixDD m p.1 p.2) ∧ |val (fixDD m p.1 p.2) - V| ≤ ulp V := by
  obtain ⟨f1, f2, e3, e4, e5, e6⟩ := h
  have hB : (e64B : ℝ) = 1 / 2 ^ 54 - 1 / 2 ^ 60 := by unfold e64B; push_cast; ring
  rw [hB] at e3
  exact fixDD_faithful hm f1 f2 e5 e6 e4 h0 e3

/-- Either end of the small paths. -/
theorem finC_ok (dir : Bool) {m : Mode} (hm : dir = false ∧ m = .nearest ∨
      dir = true ∧ (m = .down ∨ m = .up ∨ m = .towardZero))
    {V : ℝ} {p : Binary64 × Binary64} (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |V|) (h : PairC V p) :
    Fin64 (Erf.e64Fin dir m p.1 p.2) ∧ |val (Erf.e64Fin dir m p.1 p.2) - V| ≤ ulp V := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, hm⟩
  · exact finC_rn h
  · exact finC_dir hm h0 h

/-! ## The pairs -/

/-- `erf (7/16) < 0.4648`. -/
theorem erf_716_small : erf (7 / 16 : ℝ) ≤ 4648 / 10000 := by
  have h := ((Enclosure.converges_erf (7 / 16)).contains 12).2
  have hq : (Enclosure.erf (7 / 16) 12).hi ≤ 4648 / 10000 := by decide +kernel
  have : ((Enclosure.erf (7 / 16) 12).hi : ℝ) ≤ ((4648 / 10000 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at h this; linarith only [h, this]

/-- The error budget_small: erf's pair error, the roundings, against `erfc x = 1 - erf x`. -/
theorem budget_small {E a b : ℝ} (hE2 : E ≤ 4648 / 10000)
    (ha : |a| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |E|) (hb : |b| ≤ 1 / 2 ^ 61) :
    |a + b| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |1 - E| := by
  have := abs_add_le a b
  rw [abs_of_pos (by linarith only [hE2] : (0 : ℝ) < 1 - E)]
  rcases le_or_gt 0 E with h | h
  · rw [abs_of_nonneg h] at ha; linarith only [this, ha, hb, hE2]
  · rw [abs_of_neg h] at ha; linarith only [this, ha, hb, h]

/-- **`|x| < 2^-30`**: `p = c1h·x`, `(H, (1 - H) - p)`. -/
theorem c64Tiny_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 2 ^ (-30 : ℤ)) :
    PairC (erfc (val x)) (c64Tiny m x) := by
  obtain ⟨fc, vc⟩ := of_decodes (w := wC1H) (q := (5081767996463981 : ℚ) / 2 ^ 52) (by decide +kernel)
  have hk := Erf.k0_close
  have hk' : |(2 / √Real.pi : ℝ) - 5081767996463981 / 2 ^ 52| ≤ 1 / 2 ^ 52 := by
    have : |((Erf.tC : ℕ) : ℝ) / 2 ^ 63 - 5081767996463981 / 2 ^ 52| ≤ 1 / 2 ^ 53 := by
      unfold Erf.tC; norm_num [abs_le]
    have h3 := abs_sub_le (2 / √Real.pi : ℝ) (Erf.tC / 2 ^ 63) (5081767996463981 / 2 ^ 52)
    linarith only [this, h3, hk]
  push_cast at vc
  have hx1 : |val x| ≤ 1 / 2 ^ 30 := by rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num] at hx; exact hx
  have hcb : |val (f64w wC1H)| ≤ 2 := by rw [vc]; norm_num [abs_le]
  obtain ⟨fp, ep, -⟩ := rm_mul (m := m) (B := 1 / 2 ^ 30) fc fx hcb hx1 (by norm_num)
  have hη := η_le
  have hu := u_eq
  rw [hu] at ep
  unfold c64Tiny
  dsimp only [mul64M]
  generalize ExecFloat.Binary.mul (f64w wC1H) x m = p at *
  -- `erf x` against `c1h·x`
  have hlin : |erf (val x) - 2 / √Real.pi * val x| ≤ |val x| * (1 / 2 ^ 61) := by
    rcases le_or_gt 0 (val x) with h | h
    · have := Erf.erf_lin h (by rwa [abs_of_nonneg h] at hx); rwa [abs_of_nonneg h]
    · have := Erf.erf_lin (a := -val x) (by linarith only [h]) (by rwa [abs_of_neg h] at hx)
      rw [erf_neg, abs_of_neg h] at *
      rw [show erf (val x) - 2 / √Real.pi * val x = -(-erf (val x) - 2 / √Real.pi * -val x) by ring,
        abs_neg]; exact this
  have hcx : |val (f64w wC1H) * val x - 2 / √Real.pi * val x| ≤ 1 / 2 ^ 52 * |val x| := by
    rw [← sub_mul, abs_mul, vc, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hk' (abs_nonneg _)
  have hcxb : |val (f64w wC1H) * val x| ≤ 2 * |val x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
  have hpe : |val p - erf (val x)| ≤ 1 / 2 ^ 80 := by
    have e : val p - erf (val x) = (val p - val (f64w wC1H) * val x) +
        (val (f64w wC1H) * val x - 2 / √Real.pi * val x) - (erf (val x) - 2 / √Real.pi * val x) := by ring
    rw [e]
    have a1 := abs_sub (val p - val (f64w wC1H) * val x + (val (f64w wC1H) * val x - 2 / √Real.pi * val x))
      (erf (val x) - 2 / √Real.pi * val x)
    have a2 := abs_add_le (val p - val (f64w wC1H) * val x) (val (f64w wC1H) * val x - 2 / √Real.pi * val x)
    have hx0 := abs_nonneg (val x)
    linarith only [a1, a2, ep, hcx, hlin, hcxb, hx1, hη, hx0]
  have hE1 := neg_one_lt_erf (val x)
  have hEa : |erf (val x)| ≤ 1 / 2 ^ 28 := by
    have := abs_sub_abs_le_abs_sub (erf (val x)) (2 / √Real.pi * val x)
    have hk2 : |2 / √Real.pi * val x| ≤ 2 * |val x| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_pos (by positivity)]; linarith only [Erf.k0_le]
    linarith only [this, hlin, hk2, hx1, abs_nonneg (val x)]
  have hpa : |val p| ≤ 1 / 2 ^ 27 := by
    have := abs_sub_abs_le_abs_sub (val p) (erf (val x)); linarith only [this, hpe, hEa]
  obtain ⟨fH, ft, hH1, hH3, eHt, htb⟩ := one_sub_spec m fp
    (by linarith only [(abs_le.1 hpa).1]) (by linarith only [(abs_le.1 hpa).2])
  have hHa := abs_of_pos (show (0 : ℝ) < val (sub64M m (f64w wOne64) p) by linarith only [hH1])
  unfold PairC; dsimp only
  refine ⟨fH, ft, ?_, ?_, ?_, ?_⟩
  · have hB : (e64B : ℝ) = 1 / 2 ^ 54 - 1 / 2 ^ 60 := by unfold e64B; push_cast; ring
    rw [hB]; unfold erfc
    have e : val (sub64M m (f64w wOne64) p) + val (sub64M m (sub64M m (f64w wOne64) (sub64M m (f64w wOne64) p)) p) -
        (1 - erf (val x)) = (val (sub64M m (f64w wOne64) p) +
          val (sub64M m (sub64M m (f64w wOne64) (sub64M m (f64w wOne64) p)) p) - (1 - val p)) +
        -(val p - erf (val x)) := by ring
    rw [e]
    have := abs_add_le (val (sub64M m (f64w wOne64) p) +
          val (sub64M m (sub64M m (f64w wOne64) (sub64M m (f64w wOne64) p)) p) - (1 - val p))
        (-(val p - erf (val x)))
    rw [abs_neg] at this
    rw [abs_of_pos (by linarith only [(abs_le.1 hEa).2] : (0 : ℝ) < 1 - erf (val x))]
    linarith only [this, eHt, hpe, (abs_le.1 hEa).2]
  · rw [hHa]; linarith only [htb, hH1]
  · rw [hHa]
    exact le_trans (by norm_num) hH1
  · rw [hHa]
    exact hH3.trans (by norm_num)

/-- `1 - erf x` from a kernel pair `q = (s, l)`: `H = 1 - s`, `L = ((1 - H) - s) - l`. -/
noncomputable def c64SmallP (m : Mode) (q : Binary64 × Binary64) : Binary64 × Binary64 :=
  let H := sub64M m (f64w wOne64) q.1
  (H, sub64M m (sub64M m (sub64M m (f64w wOne64) H) q.1) q.2)

/-- **`2^-30 ≤ |x|`, `-95/16 < x < 7/16`**: `(H, ((1 - H) - s) - l)` from a pair for `erf x`. -/
theorem c64SmallP_spec (m : Mode) {x : Binary64} {q : Binary64 × Binary64}
    (hq : Erf.PairOK (val x) q) (hl : |val q.2| ≤ 1 / 2 ^ 11) (hx : val x < 7 / 16) :
    PairC (erfc (val x)) (c64SmallP m q) := by
  obtain ⟨fs, fl, es, hls, -, -⟩ := hq
  have hB : (e64B : ℝ) = 1 / 2 ^ 54 - 1 / 2 ^ 60 := by unfold e64B; push_cast; ring
  rw [hB] at es
  unfold c64SmallP
  dsimp only
  obtain ⟨s, l⟩ := q
  dsimp only at *
  have hE1 := neg_one_lt_erf (val x)
  have hE2 : erf (val x) ≤ 4648 / 10000 :=
    (strictMono_erf.monotone hx.le).trans erf_716_small
  have hEa : |erf (val x)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hE1, hE2]
  have hes : |val s + val l - erf (val x)| ≤ 1 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hEa (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
    linarith only [es, this]
  have hs1 : -(101 / 100) ≤ val s := by
    have h1 := (abs_le.1 hes).1; have h2 := (abs_le.1 hl).2; linarith only [h1, h2, hE1]
  have hs2 : val s ≤ 1 / 2 := by
    have h1 := (abs_le.1 hes).2; have h2 := (abs_le.1 hl).1; linarith only [h1, h2, hE2]
  obtain ⟨fH, ft, hH1, hH3, eHt, htb⟩ := one_sub_spec m fs hs1 hs2
  generalize sub64M m (f64w wOne64) s = H at *
  generalize sub64M m (sub64M m (f64w wOne64) H) s = t at *
  have htl : |val t - val l| ≤ 1 / 2 ^ 10 := by
    have := abs_sub (val t) (val l)
    linarith only [this, htb, hl]
  obtain ⟨fL, eL⟩ := subM_err (m := m) ft fl (htl.trans (by norm_num))
  unfold sub64M
  generalize ExecFloat.Binary.sub t l m = L at *
  have hη := η_le
  rw [u_eq] at eL
  have eL' : |val L - (val t - val l)| ≤ 1 / 2 ^ 62 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left htl (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992))
    linarith only [eL, this, hη]
  have hHa := abs_of_pos (show (0 : ℝ) < val H by linarith only [hH1])
  unfold PairC; dsimp only
  refine ⟨fH, fL, ?_, ?_, ?_, ?_⟩
  · rw [hB]; unfold erfc
    have e : val H + val L - (1 - erf (val x)) = -(val s + val l - erf (val x)) +
        ((val H + val t - (1 - val s)) + (val L - (val t - val l))) := by ring
    rw [e]
    refine budget_small hE2 (by rw [abs_neg]; exact es) ?_
    have := abs_add_le (val H + val t - (1 - val s)) (val L - (val t - val l))
    linarith only [this, eHt, eL']
  · rw [hHa]
    have := abs_sub_abs_le_abs_sub (val L) (val t - val l)
    linarith only [this, eL', htl, hH1]
  · rw [hHa]
    exact le_trans (by norm_num) hH1
  · rw [hHa]
    exact hH3.trans (by norm_num)

/-- **`2^-30 ≤ |x|`, `-95/16 < x < 7/16`**: `(H, ((1 - H) - s) - l)` from erf's pair. -/
theorem c64Small_spec (m : Mode) {x : Binary64} (fx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wBig64) (hx : val x < 7 / 16) :
    PairC (erfc (val x)) (c64Small m words x) :=
  c64SmallP_spec m (Erf.e64Ker_specL m fx h1 h2).1 (Erf.e64Ker_specL m fx h1 h2).2 hx

/-- **The small paths**, finished: within an ulp of `erfc x` for `x < 7/16` and `|x| < 95/16`. -/
theorem c64SmallF_spec (dir : Bool) {m : Mode} (hm : dir = false ∧ m = .nearest ∨
      dir = true ∧ (m = .down ∨ m = .up ∨ m = .towardZero))
    {x : Binary64} (fx : Fin64 x) {ax : BitVec 64}
    (hax : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wBig64) (hx : val x < 7 / 16) :
    Fin64 (c64SmallF dir m words x ax) ∧
      |val (c64SmallF dir m words x ax) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  have hE2 : erf (val x) ≤ 4648 / 10000 := (strictMono_erf.monotone hx.le).trans erf_716_small
  have h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |erfc (val x)| := by
    rw [abs_of_pos (erfc_pos _)]
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 := by norm_num
    have he : erfc (val x) = 1 - erf (val x) := rfl
    rw [he]; exact this.trans (by linarith only [hE2])
  unfold c64SmallF
  rw [hax]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wTiny64
  · rw [ite_eq_left ht]
    have hx30 : |val x| ≤ 2 ^ (-30 : ℤ) := by
      have := (word_cmp fx (c := Erf.wTiny64) (by unfold Erf.wTiny64; norm_num)).1 ht
      have e : wordAbs Erf.wTiny64 = 2 ^ (-30 : ℤ) := by unfold wordAbs Erf.wTiny64; norm_num
      rw [e] at this; exact this.le
    exact finC_ok dir hm h0 (c64Tiny_spec m fx hx30)
  · rw [ite_eq_right ht]
    exact finC_ok dir hm h0 (c64Small_spec m fx ht hb hx)

end Mathri.Erfc
