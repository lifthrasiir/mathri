/-
The double-double `X + T = 1 + x` of the binary64 `log1p_p0` (`log1pT_spec`), exactly, for a finite
`x ≥ -1 + 2^-53`, with `X ≥ 2^-53` and `|T| ≤ 2^-52·X`:

* `|x| < 1`: `th = RN(1 + x)` and `tl = x - (th - 1)`. `th - 1` is exact: by Sterbenz from
  `th ≥ 1/2`, and below, `x < -1/2` and `th = 1 + x` itself. Then `tl` is the error of the sum;
* `1 ≤ x < 2^53`: Fast2Sum on `x + 1` (`Mathri.F64.f2s`);
* `x ≥ 2^53`: `(x, 1)`.
-/
module

public import Mathri.Log1p.F64.P0.Fn
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

private theorem wa_53 : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num

private theorem grid2 : OnGrid (2 : ℝ) := by simpa using onGrid_int 2 (by norm_num)

/-- `|tl| ≤ 2^-52·th` from `th + tl = z` and `th = RN(z)`. -/
private theorem tl_small {th tl z : ℝ} (hz : th + tl = z) (hr : th = Model.roundAt fmt z)
    (h0 : 1 / 2 ^ 53 ≤ th) : |tl| ≤ th / 2 ^ 52 := by
  have e := rn_err z
  rw [← hr, ← hz, show th - (th + tl) = -tl by ring, abs_neg] at e
  have k := abs_add_le th tl
  rw [abs_of_pos (lt_of_lt_of_le (by norm_num) h0)] at k
  have : (1 : ℝ) / 2 ^ 200 ≤ th / 2 ^ 147 := by
    rw [le_div_iff₀ (by norm_num)]; linarith only [h0]
  have k1 : |th + tl| / 2 ^ 53 ≤ (th + |tl|) / 2 ^ 53 := div_le_div_of_nonneg_right k (by norm_num)
  linarith only [e, k1, this, h0, abs_nonneg tl]

set_option maxRecDepth 8000 in
/-- **`X + T = 1 + x`**, exactly. -/
theorem log1pT_spec {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (log1pT x).1 ∧ Fin64 (log1pT x).2 ∧ val (log1pT x).1 + val (log1pT x).2 = 1 + val x ∧
      1 / 2 ^ 53 ≤ val (log1pT x).1 ∧ |val (log1pT x).2| ≤ val (log1pT x).1 / 2 ^ 52 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have gx := onGrid_val hx
  unfold log1pT
  dsimp only
  rw [sp64_absW]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000
  · have hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 := by omega
    simp only [hs, hb, ↓reduceIte]
    have ha : |val x| < 1 := by have := (word_cmp hx (by norm_num)).1 hs; rwa [wa_one] at this
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    obtain ⟨fth, vth⟩ := add_ok f1 hx (by rw [v1, abs_le]; constructor <;> linarith only [a1, a2])
    rw [v1] at vth
    set th := d64 wOne64 + x
    have hth0 : 1 / 2 ^ 53 ≤ val th := by
      rw [vth]; exact rn_ge (onGrid_pow 53 (by norm_num)) (by linarith only [h1])
    have hth2 : val th ≤ 2 := by rw [vth]; exact rn_le grid2 (by linarith only [a2])
    have hd : Fin64 (th - d64 wOne64) ∧ val (th - d64 wOne64) = val th - 1 := by
      by_cases hh : 1 / 2 ≤ val th
      · have := sub_sterb fth f1 (by rw [v1]; linarith only [hth2]) (by rw [v1]; linarith only [hh])
          (by linarith only [hth2])
        rwa [v1] at this
      · have hx2 : 1 + val x < 1 / 2 := by
          by_contra k
          exact hh (by rw [vth]; exact rn_ge (by simpa using onGrid_pow 1 (by norm_num)) (by
            linarith only [k]))
        have ex : val th = 1 + val x := by
          rw [vth, show 1 + val x = 1 - -val x by ring]
          exact sterbenz onGrid_one (onGrid_neg gx) (by linarith only [hx2]) (by linarith only [a1])
        have := sub_ex fth f1 (by rw [ex, v1, show 1 + val x - 1 = val x by ring]; exact gx)
          (by rw [ex, v1, show 1 + val x - 1 = val x by ring]; rw [abs_le]
              constructor <;> linarith only [a1, a2])
        rwa [v1] at this
    obtain ⟨fd, vd⟩ := hd
    have gtl : OnGrid (val x - val (th - d64 wOne64)) := by
      rw [vd, vth, show val x - (Model.roundAt fmt (1 + val x) - 1) =
        1 + val x - Model.roundAt fmt (1 + val x) by ring]
      exact add_err_onGrid onGrid_one gx
    obtain ⟨ftl, vtl⟩ := sub_ex hx fd gtl (by
      rw [vd, abs_le]; constructor <;> linarith only [a1, a2, hth0, hth2])
    have hsum : val th + val (x - (th - d64 wOne64)) = 1 + val x := by rw [vtl, vd]; ring
    exact ⟨fth, ftl, hsum, hth0, tl_small hsum vth hth0⟩
  · have hx1 : 1 ≤ |val x| := by have := word_ge hx (by norm_num) hs; rwa [wa_one] at this
    have hxp : 1 ≤ val x := by
      rcases le_or_gt 0 (val x) with k | k
      · rwa [abs_of_nonneg k] at hx1
      · rw [abs_of_neg k] at hx1; linarith only [hx1, h1]
    simp only [hs, ↓reduceIte]
    by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000
    · simp only [hb, ↓reduceIte]
      have hxb : |val x| < 2 ^ 53 := by
        have := (word_cmp hx (by norm_num)).1 hb; rwa [wa_53] at this
      rw [abs_of_nonneg (by linarith only [hxp])] at hxb
      obtain ⟨fth, vth⟩ := add_ok hx f1 (by rw [v1, abs_le]; constructor <;> linarith only [hxp, hxb])
      rw [v1] at vth
      set th := x + d64 wOne64
      have p53 : (2 : ℝ) ^ 53 ≤ 2 ^ (1000 : ℤ) := by
        rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have p1 : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      obtain ⟨ftl, vtl⟩ := f2s hx f1 fth (by rw [v1]; exact vth) (by rw [v1]; norm_num)
        (Or.inl (by rw [v1]; exact hxp)) (by linarith only [hxb, p53]) (by rw [v1]; exact p1)
      rw [v1] at vtl
      have hth0 : 1 ≤ val th := by rw [vth]; exact rn_ge onGrid_one (by linarith only [hxp])
      have hsum : val th + val (d64 wOne64 - (th - x)) = 1 + val x := by rw [vtl]; ring
      exact ⟨fth, ftl, hsum, le_trans (by norm_num) hth0,
        tl_small hsum (by rw [vth, add_comm]) (le_trans (by norm_num) hth0)⟩
    · simp only [hb, ↓reduceIte]
      have hxb : 2 ^ 53 ≤ |val x| := by have := word_ge hx (by norm_num) hb; rwa [wa_53] at this
      rw [abs_of_nonneg (by linarith only [hxp])] at hxb
      refine ⟨hx, f1, by rw [v1]; ring, by linarith only [hxp], ?_⟩
      rw [v1, abs_one, le_div_iff₀ (by norm_num)]; linarith only [hxb]

end Mathri.Log1p
