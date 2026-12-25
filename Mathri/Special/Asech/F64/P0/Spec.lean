/-
**The binary64 `asech_p0` is faithful** (`asechF_spec`), with no axiom, given the kernel data of the
binary64 `log2` (`Mathri.Log2.L64Inst`): `lnPN` gets `(X, c)` with `log X + c` within `2^-60·ℓ` of
`ℓ = arcosh(1/x) = log((1 + √(1 - x²))/x)` (`root_spec`, `quot_spec`), so its value before the last
rounding is within `ℓ/2^54` (`Mathri.Asinh.lnPN_spec`).
-/
module

public import Mathri.Special.Asech.F64.P0.Fn
public import Mathri.Special.Asech.Spec
import Mathri.Special.Asech.F64.P0.Real
import Mathri.Special.Asech.F64.Spec
import Mathri.Special.Acsch.F64.Spec
import Mathri.Special.Acsch.F64.P0.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.Special.F32.Via64
import Mathri.Asinh.F64.P0.NoFma.Spec
import Mathri.Asinh.F64.Spec
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Asech.P0

open Mathri.F64 Mathri.Log2 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := zero64_spec

private theorem wh : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wm400 : Fin64 (d64 0x26f0000000000000) ∧ val (d64 0x26f0000000000000) = 2 ^ (-400 : ℤ) := by
  have := of_decodes (w := 0x26f0000000000000) (q := 1 / 2 ^ 400) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [this.2, zpow_neg, one_div]; push_cast; norm_cast

private theorem zp {k : ℤ} {n : ℕ} (h : k ≤ -n) : (2 : ℝ) ^ k ≤ 1 / 2 ^ n := by
  rw [show (1 : ℝ) / 2 ^ n = 2 ^ (-(n : ℤ)) by rw [zpow_neg, zpow_natCast, one_div]]
  exact zpow_le_zpow_right₀ (by norm_num) h

private theorem bd {x z b : ℝ} (h : |x - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 200) (hz : |z| ≤ b) :
    |x| ≤ 2 * b + 1 := by
  have := abs_sub_abs_le_abs_sub x z
  have h2 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
  linarith only [h, hz, this, h2, abs_nonneg z]

private theorem small {v b : ℝ} (h : |v| ≤ b) (hb : b ≤ 1000) : |v| ≤ 2 ^ 64 :=
  h.trans (hb.trans (by norm_num))

/-- `1 - x² = A - B²`, exactly. -/
private theorem split_spec {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x < 1) :
    Fin64 (split x).1 ∧ Fin64 (split x).2 ∧ 0 ≤ val (split x).2 ∧ val (split x).2 ≤ 1 / 2 ∧
      val (split x).2 ^ 2 ≤ val (split x).1 / 4 ∧ val (split x).1 ≤ 1 ∧ 1 / 2 ^ 52 ≤ val (split x).1 ∧
      val (split x).1 - val (split x).2 ^ 2 = 1 - val x ^ 2 := by
  unfold split
  split_ifs with h
  · rw [lt_iff fx wh.1, wh.2] at h
    dsimp only
    rw [w1.2]
    exact ⟨w1.1, fx, h0.le, h.le, by nlinarith only [h, h0], le_rfl, by norm_num, rfl⟩
  · rw [lt_iff fx wh.1, wh.2, not_lt] at h
    dsimp only
    obtain ⟨fe, ve⟩ := sub_sterb w1.1 fx (by rw [w1.2]; linarith only [h]) (by rw [w1.2]; linarith only [h1])
      (by rw [w1.2]; norm_num)
    rw [w1.2] at ve
    set e := d64 0x3ff0000000000000 - x
    have he := lt_one_le (onGrid_val fx) h1
    obtain ⟨f2, v2⟩ := add_ex fe fe (by
        obtain ⟨m, k, hv, hm, hk⟩ := onGrid_val fe
        exact ⟨m, k + 1, by rw [hv, zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩)
      (small (b := 2) (by rw [ve, abs_le]; constructor <;> linarith only [h, h1]) (by norm_num))
    rw [v2, ve]
    refine ⟨f2, fe, by linarith only [h1], by linarith only [h], ?_, by linarith only [h], ?_, by ring⟩
    · have := mul_nonneg (show 0 ≤ 1 - val x by linarith only [h1]) (show 0 ≤ val x - 1 / 2 by linarith only [h])
      linarith only [this]
    · have : (1 : ℝ) / 2 ^ 52 = 2 * (1 / 2 ^ 53) := by norm_num
      linarith only [he, this]

/-- The error of Dekker's product, in the form of the other operations. -/
private theorem fms {b : Binary64} (fb : Fin64 b) (hb : |val b| ≤ 2) :
    Fin64 (b * b) ∧ |val (b * b) - val b ^ 2| ≤ |val b ^ 2| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      Fin64 (fmsN true b b (b * b)) ∧ |val (fmsN true b b (b * b)) - (val b ^ 2 - val (b * b))| ≤
        |val b ^ 2 - val (b * b)| / 2 ^ 53 + 1 / 2 ^ 200 := by
  have h2 : |val b * val b| ≤ 4 := by
    rw [abs_mul]; exact (mul_le_mul hb hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h64 : |val b| ≤ 2 ^ (64 : ℤ) := hb.trans (by norm_num)
  obtain ⟨fp, fl, el⟩ := fmsN_near true fb fb h64 h64 (h2.trans (by norm_num))
  have ep := rn_err (val b * val b)
  rw [← mul_val fp] at ep
  rw [← sq] at ep el
  refine ⟨fp, ep, fl, el.trans ?_⟩
  rw [show u = 1 / 2 ^ 53 by norm_num]
  have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  linarith only [this]

/-- **The root** `√(A - B²)`. -/
private theorem root_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hb0 : 0 ≤ val b)
    (hb1 : val b ≤ 1 / 2) (hba : val b ^ 2 ≤ val a / 4) (ha1 : val a ≤ 1) (ha0 : 1 / 2 ^ 52 ≤ val a) :
    Fin64 (rootDD a b).1 ∧ Fin64 (rootDD a b).2 ∧ 0 ≤ val (rootDD a b).1 ∧ val (rootDD a b).1 ≤ 1 ∧
      |val (rootDD a b).1 + val (rootDD a b).2 - Real.sqrt (val a - val b ^ 2)| ≤ 1 / 2 ^ 97 ∧
      |val (rootDD a b).2| ≤ 5 / 2 ^ 53 := by
  have hB0 := sq_nonneg (val b)
  obtain ⟨fp, ep, fpl, epl⟩ := fms fb (by rw [abs_of_nonneg hb0]; linarith only [hb1])
  set P := val a - val b ^ 2 with hP
  have hP0 : 1 / 2 ^ 53 ≤ P := by
    have : (1 : ℝ) / 2 ^ 53 = 1 / 2 ^ 52 / 2 := by norm_num
    linarith only [this, hP, hba, ha0]
  have hPp : 0 < P := lt_of_lt_of_le (by positivity) hP0
  have hP1 : P ≤ 1 := by linarith only [hP, ha1, hB0]
  have hE : (1 : ℝ) / 2 ^ 200 ≤ P / 2 ^ 140 := by
    refine (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 53 / 2 ^ 140).trans ?_
    exact div_le_div_of_nonneg_right hP0 (by positivity)
  unfold rootDD
  dsimp only
  have hpn : 0 ≤ val (b * b) := by
    rw [mul_val fp, ← roundAt_of_onGrid onGrid_zero]
    exact Model.roundAt_mono fmt (mul_nonneg hb0 hb0)
  have ep' := ep
  rw [abs_of_nonneg hB0] at ep'
  obtain ⟨p1, p2⟩ := abs_le.1 ep'
  set p := b * b
  obtain ⟨fa1, va1⟩ := sub_ok fa fp (small (b := 2) (by
    rw [abs_le]; constructor <;> linarith only [p1, p2, hba, hP, hP0, hE, ha1, hPp, hpn, ha0, hB0]) (by norm_num))
  have ea1 := rn_err (val a - val p)
  rw [← va1] at ea1
  have a11 : val (a - p) ≤ 1 := by rw [va1]; exact rn_le onGrid_one (by linarith only [ha1, hpn])
  have n1 : NearU 2 (val (a - p)) P := by
    unfold NearU
    rw [abs_of_pos hPp]
    rw [abs_of_nonneg (show 0 ≤ val a - val p by linarith only [p2, hba, hP, hE, hPp, ha0, hB0])] at ea1
    obtain ⟨q1, q2⟩ := abs_le.1 ea1
    rw [abs_le]; constructor <;> linarith only [q1, q2, p1, p2, hba, hP, hE, hPp]
  have a10 : 0 ≤ val (a - p) := by
    have := (abs_le.1 n1).1
    rw [abs_of_pos hPp] at this; linarith only [this, hPp]
  have ns := n1.sqrt (by norm_num) (by norm_num) hPp.le
  set R := Real.sqrt P
  have hR2 : R ^ 2 = P := Real.sq_sqrt hPp.le
  have hR0 : 1 / 2 ^ 27 ≤ R := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hP0)
  have hR1 : R ≤ 1 := Real.sqrt_le_one.2 hP1
  have hRp : 0 < R := lt_of_lt_of_le (by positivity) hR0
  have fs := sqrt_fin fa1 a10
  have vs := sqrt_val fa1 a10
  have ns4 : NearU 4 (val (ExecFloat.Binary.sqrt (a - p))) R := by
    rw [vs]
    refine (ns.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) (near_rn ?_)).mono (by norm_num)
    have := (abs_le.1 ns).1
    rw [abs_of_pos hRp] at this
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h28 : (1 : ℝ) / 2 ^ 28 = 1 / 2 ^ 27 / 2 := by norm_num
    exact (zp (n := 28) (by norm_num)).trans (by linarith only [this, h28, hR0])
  have s1 : val (ExecFloat.Binary.sqrt (a - p)) ≤ 1 := by
    rw [vs]; exact rn_le onGrid_one (Real.sqrt_le_one.2 a11)
  have s0 : 0 ≤ val (ExecFloat.Binary.sqrt (a - p)) := by
    have := Model.roundAt_mono fmt (Real.sqrt_nonneg (val (a - p)))
    rwa [roundAt_of_onGrid onGrid_zero, ← vs] at this
  set s := ExecFloat.Binary.sqrt (a - p)
  have es : |val s - R| ≤ 4 / 2 ^ 53 * R := by unfold NearU at ns4; rwa [abs_of_pos hRp] at ns4
  obtain ⟨fg, eg, fgl, egl⟩ := fms fs (by rw [abs_of_nonneg s0]; linarith only [s1])
  -- `A - s²` is exact
  have hs2 : |val s ^ 2 - P| ≤ 9 / 2 ^ 53 * P := by
    have := (ns4.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) ns4).mono
      (show (4 : ℝ) + 4 + 1 / 2 ^ 40 ≤ 9 by norm_num)
    unfold NearU at this
    rwa [← sq, ← sq, hR2, abs_of_pos hPp] at this
  obtain ⟨g1, g2⟩ := abs_le.1 hs2
  have eg' := eg
  rw [abs_of_nonneg (sq_nonneg (val s))] at eg'
  obtain ⟨g3, g4⟩ := abs_le.1 eg'
  obtain ⟨fD1, vD1⟩ := sub_sterb fa fg (by linarith only [g1, g3, hba, hP, hE, hPp])
    (by linarith only [g2, g4, hP, hE, hPp, hB0]) (ha1.trans (by norm_num))
  set g := s * s
  have bp : |val p| ≤ 2 := by
    rw [abs_of_nonneg hpn]; linarith only [p2, hba, ha1, hE, hP1]
  have bg : |val g| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [g1, g2, g3, g4, hE, hP1, hPp]
  have bA : |val a| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hP, hPp, hB0])]; exact ha1
  have bs2 : |val s ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ s0 s1
  have bb2 : |val b ^ 2| ≤ 1 := by rw [abs_of_nonneg hB0]; linarith only [hba, ha1]
  have bD : |val a - val g - val p| ≤ 5 :=
    (abs_sub _ _).trans (by linarith only [abs_sub (val a) (val g), bA, bg, bp])
  obtain ⟨fD2, vD2⟩ := sub_ok fD1 fp (small (b := 5) (by rw [vD1]; exact bD) (by norm_num))
  rw [vD1] at vD2
  have eD2 := rn_err (val a - val g - val p)
  rw [← vD2] at eD2
  have bpl := bd epl (b := 3) ((abs_sub _ _).trans (by linarith only [bb2, bp]))
  have bgl := bd egl (b := 3) ((abs_sub _ _).trans (by linarith only [bs2, bg]))
  have bM : |val (fmsN true b b p) + val (fmsN true s s g)| ≤ 14 :=
    (abs_add_le _ _).trans (by linarith only [bpl, bgl])
  obtain ⟨fM, vM⟩ := add_ok fpl fgl (small bM (by norm_num))
  have eM := rn_err (val (fmsN true b b p) + val (fmsN true s s g))
  rw [← vM] at eM
  have bD2 := bd eD2 bD
  have bM' := bd eM bM
  have bN : |val (a - g - p) - val (fmsN true b b p + fmsN true s s g)| ≤ 40 :=
    (abs_sub _ _).trans (by linarith only [bD2, bM'])
  obtain ⟨fN, vN⟩ := sub_ok fD2 fM (small bN (by norm_num))
  have eN := rn_err (val (a - g - p) - val (fmsN true b b p + fmsN true s s g))
  rw [← vN] at eN
  obtain ⟨num, -⟩ := root_num hP hB0 hba hR2 hRp hP0 ep es eg eD2 epl egl eM eN
  obtain ⟨fW, vW⟩ := add_ok fs fs (small (b := 2) (by
    rw [abs_of_nonneg (by linarith only [s0])]; linarith only [s1]) (by norm_num))
  have eW := rn_err (val s + val s)
  rw [← vW] at eW
  have bN' := bd eN bN
  have hW1 : 1 / 2 ^ 28 ≤ val (s + s) := by
    rw [vW]
    refine rn_ge (onGrid_pow 28 (by norm_num)) ?_
    have h28 : (1 : ℝ) / 2 ^ 28 = 1 / 2 ^ 27 / 2 := by norm_num
    linarith only [(abs_le.1 es).1, hR0, h28, hRp]
  have hWp : 0 < val (s + s) := lt_of_lt_of_le (by positivity) hW1
  obtain ⟨fq, vq⟩ := div_ok fN fW hWp.ne' (by
    rw [abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
    have := mul_le_mul_of_nonneg_left hW1 (by positivity : (0 : ℝ) ≤ 2 ^ 64)
    refine bN'.trans (le_trans (by norm_num) this))
  have eq := rn_err (val (a - g - p - (fmsN true b b p + fmsN true s s g)) / val (s + s))
  rw [← vq] at eq
  obtain ⟨r1, r2⟩ := root_real hR2 hR0 hR1 es num eW eq
  exact ⟨fs, fq, s0, s1, r1, r2⟩

/-- **The arguments of the logarithm.** -/
private theorem quot_spec {x s sl : Binary64} (fx : Fin64 x) (fs : Fin64 s) (fl : Fin64 sl)
    (h0 : 2 ^ (-1000 : ℤ) ≤ val x) (h1 : val x < 1) (s0 : 0 ≤ val s) (s1 : val s ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (e : |val s + val sl - R| ≤ 1 / 2 ^ 97) (el : |val sl| ≤ 5 / 2 ^ 53) :
    Fin64 (quot x s sl).1 ∧ Fin64 (quot x s sl).2 ∧ 1 / 2 ≤ val (quot x s sl).1 ∧
      |Real.log (val (quot x s sl).1) + val (quot x s sl).2 - Real.log ((1 + R) / val x)| ≤
        (if val x < 2 ^ (-400 : ℤ) then 203 / 100 / 2 ^ 53 else 1 / 2 ^ 104) + 1 / 2 ^ 95 ∧
      |val (quot x s sl).2| ≤ 1 / 2 ^ 48 := by
  have hx : 0 < val x := lt_of_lt_of_le (by positivity) h0
  unfold quot
  dsimp only
  obtain ⟨fn, vn⟩ := add_ok w1.1 fs (small (b := 2) (by
    rw [w1.2, abs_of_nonneg (by linarith only [s0])]; linarith only [s1]) (by norm_num))
  obtain ⟨fnl, vnl⟩ := f2s w1.1 fs fn vn s0 (Or.inl (by rw [w1.2]; exact s1))
    (by rw [w1.2]; exact one_le_zpow₀ (by norm_num) (by norm_num))
    (s1.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [w1.2] at vn vnl
  have en := rn_err (1 + val s)
  rw [← vn, abs_of_nonneg (show 0 ≤ 1 + val s by linarith only [s0])] at en
  have n1 : 1 ≤ val (d64 0x3ff0000000000000 + s) := by
    rw [vn]; exact rn_ge onGrid_one (by linarith only [s0])
  have n2 : val (d64 0x3ff0000000000000 + s) ≤ 2 := by
    rw [vn]
    exact rn_le (by simpa using onGrid_int 2 (by norm_num)) (by linarith only [s1])
  set n := d64 0x3ff0000000000000 + s
  set nl := s - (n - d64 0x3ff0000000000000)
  have hnl : |val nl| ≤ 201 / 100 / 2 ^ 53 := by
    rw [vnl, abs_sub_comm]
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100 / 2 ^ 53 := by norm_num
    linarith only [en, s1, this]
  have hnp : 0 < val n := by linarith only [n1]
  -- `X = n/x`
  have hq : 1 ≤ val n / val x := by rw [one_le_div hx]; linarith only [n1, h1]
  have hq2 : val n / val x ≤ 2 ^ (1001 : ℤ) := by
    rw [div_le_iff₀ hx]
    refine n2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity)))
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have fX : Fin64 (n / x) := div_fin fn fx hx.ne' (by
    rw [abs_of_pos (by linarith only [hq])]
    exact hq2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have nX := near_rn (z := val n / val x) (by
    rw [abs_of_pos (by linarith only [hq])]
    exact (zp (n := 1) (by norm_num)).trans (le_trans (by norm_num) hq))
  rw [← div_val fx fX] at nX
  unfold NearU at nX
  rw [abs_of_pos (show 0 < val n / val x by linarith only [hq])] at nX
  have hX1 : 1 / 2 ≤ val (n / x) := by linarith only [(abs_le.1 nX).1, hq]
  have hX : |val n - val (n / x) * val x| ≤ 101 / 100 / 2 ^ 53 * val n := by
    have e : val n - val (n / x) * val x = -((val (n / x) - val n / val x) * val x) := by
      field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hx]
    refine (mul_le_mul_of_nonneg_right nX hx.le).trans ?_
    rw [mul_assoc, div_mul_cancel₀ _ hx.ne']
    exact mul_le_mul_of_nonneg_right (by norm_num) hnp.le
  have hρ : |val n - val (n / x) * val x| ≤ 202 / 100 / 2 ^ 53 := by linarith only [hX, n2]
  -- the residual
  have hres : Fin64 (if x < d64 0x26f0000000000000 then d64 0 else resN true (n / x) x n) ∧
      |val (if x < d64 0x26f0000000000000 then d64 0 else resN true (n / x) x n) -
        (val n - val (n / x) * val x)| ≤
          (if val x < 2 ^ (-400 : ℤ) then 203 / 100 / 2 ^ 53 else 1 / 2 ^ 104) ∧
      |val (if x < d64 0x26f0000000000000 then d64 0 else resN true (n / x) x n)| ≤ 3 / 2 ^ 53 := by
    by_cases h : val x < 2 ^ (-400 : ℤ)
    · rw [ite_eq_left h, ite_eq_left ((lt_iff fx wm400.1).2 (by rw [wm400.2]; exact h)), w0.2, zero_sub,
        abs_neg, abs_zero]
      exact ⟨w0.1, hρ.trans (by norm_num), by positivity⟩
    · rw [ite_eq_right h, ite_eq_right (by rw [lt_iff fx wm400.1, wm400.2]; exact h)]
      rw [not_lt] at h
      have hX2 : val (n / x) ≤ 2 ^ (402 : ℤ) := by
        have h3 : val n / val x ≤ 2 ^ (401 : ℤ) := by
          rw [div_le_iff₀ hx]
          refine n2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity)))
          rw [← zpow_add₀ (by norm_num)]; norm_num
        rw [show (402 : ℤ) = 401 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
        have h4 : (1 + 1 / 2 ^ 40) / 2 ^ 53 * (val n / val x) ≤ 1 * (val n / val x) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hq])
        exact (show val (n / x) ≤ val n / val x * 2 by linarith only [(abs_le.1 nX).2, h4]).trans
          (mul_le_mul_of_nonneg_right h3 zero_le_two)
      have hXp : 0 < val (n / x) := by linarith only [hX1]
      obtain ⟨r1, r2⟩ := abs_le.1 hρ
      have hXx : 0 < val (n / x) * val x := mul_pos hXp hx
      obtain ⟨fR, vR⟩ := resN_spec true fX fx fn
        (by rw [abs_of_pos hXp]; exact (zp (n := 1) (by norm_num)).trans (by rw [pow_one]; exact hX1))
        (by rw [abs_of_pos hXp]; exact hX2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
        (by rw [abs_of_pos hx]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h)
        (by rw [abs_of_pos hx]; exact h1.le.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
        (by rw [abs_of_pos hXx]
            refine (show _ ≤ (2 : ℝ) ^ (2 : ℤ) from ?_).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
            norm_num at r1 ⊢; linarith only [r1, n2])
        (le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) n1)
        (by rw [abs_sub_comm]
            refine hρ.trans (le_trans (by norm_num) (div_le_div_of_nonneg_right n1 (by norm_num))))
      have eR := rn_err (val n - val (n / x) * val x)
      rw [← vR] at eR
      have h3 : (202 : ℝ) / 100 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 104 := by norm_num
      have h4 : (202 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 104 ≤ 3 / 2 ^ 53 := by norm_num
      have h5 := abs_sub_abs_le_abs_sub (val (resN true (n / x) x n)) (val n - val (n / x) * val x)
      have h6 : |val (resN true (n / x) x n) - (val n - val (n / x) * val x)| ≤ 1 / 2 ^ 104 := by
        linarith only [eR, hρ, h3]
      exact ⟨fR, h6, by linarith only [h5, h6, h4, hρ]⟩
  obtain ⟨fR, eR, bR⟩ := hres
  set Q := if x < d64 0x26f0000000000000 then d64 0 else resN true (n / x) x n
  -- the sums and the quotient
  have b1 : |val nl + val sl| ≤ 1 := (abs_add_le _ _).trans (by
    have : (201 : ℝ) / 100 / 2 ^ 53 + 5 / 2 ^ 53 ≤ 1 := by norm_num
    linarith only [this, hnl, el])
  obtain ⟨f1, v1⟩ := add_ok fnl fl (small b1 (by norm_num))
  have e1 := rn_err (val nl + val sl)
  rw [← v1] at e1
  have b2 : |val Q + val (nl + sl)| ≤ 4 := (abs_add_le _ _).trans (by
    have : (3 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
    linarith only [this, bd e1 b1, bR])
  obtain ⟨f2, v2⟩ := add_ok fR f1 (small b2 (by norm_num))
  have e2 := rn_err (val Q + val (nl + sl))
  rw [← v2] at e2
  obtain ⟨f3, v3⟩ := div_ok f2 fn hnp.ne' (small (b := 9) (by
    rw [abs_div, abs_of_pos hnp]
    exact (div_le_self (abs_nonneg _) n1).trans ((bd e2 b2).trans (by norm_num))) (by norm_num))
  have e3 := rn_err (val (Q + (nl + sl)) / val n)
  rw [← v3] at e3
  obtain ⟨q1, q2⟩ := quot_real hx hR e el (by rw [vnl]; ring) hnl n1 n2 hX eR bR e1 e2 e3
  exact ⟨fX, f3, hX1, q1, q2⟩

/-- `arcosh(1/v) = log((1 + √(1 - v²))/v)`. -/
private theorem asech_eq {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) :
    Real.arcosh v⁻¹ = Real.log ((1 + Real.sqrt (1 - v ^ 2)) / v) := by
  have h := Real.exp_arcosh ((one_le_inv₀ h0).2 h1)
  rw [← Real.log_exp (Real.arcosh v⁻¹), h]
  congr 1
  rw [show v⁻¹ ^ 2 - 1 = (1 - v ^ 2) / v ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq h0.le]
  field_simp

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- **`asech x`** for a finite `0 < x < 1`. -/
theorem asechK_spec (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {x : Binary64} (fx : Fin64 x)
    (h0 : 0 < val x) (h1 : val x < 1) :
    Fin64 (asechK W x) ∧ |val (asechK W x) - Real.arcosh (val x)⁻¹| ≤ ulp (Real.arcosh (val x)⁻¹) := by
  unfold asechK
  have w := Mathri.Special.Acsch.wm1000
  split_ifs with h
  · rw [lt_iff fx w.1, w.2] at h
    refine Mathri.Special.Acsch.P0.big_case hI hP fx h0 h (asech_log h0 (h.le.trans ?_))
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [lt_iff fx w.1, w.2, not_lt] at h
    dsimp only
    obtain ⟨fA, fB, b0, b1, hba, a1, a0, hsp⟩ := split_spec fx h0 h1
    obtain ⟨fs, fl, s0, s1, e, el⟩ := root_spec fA fB b0 b1 hba a1 a0
    rw [hsp] at e
    have hP0 : 1 / 2 ^ 53 ≤ 1 - val x ^ 2 := by
      rw [← hsp]
      have : (1 : ℝ) / 2 ^ 53 = 1 / 2 ^ 52 / 2 := by norm_num
      linarith only [this, hba, a0]
    rw [asech_eq h0 h1.le]
    set R := Real.sqrt (1 - val x ^ 2)
    have hR : 1 / 2 ^ 27 ≤ R * (99 / 100) := by
      have : 1 / 2 ^ 27 * (100 / 99) ≤ R := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hP0)
      linarith only [this]
    have hRp : 0 < R := by have := (by positivity : (0 : ℝ) < 1 / 2 ^ 27); linarith only [this, hR]
    have hR1 : R ≤ 1 := Real.sqrt_le_one.2 (by linarith only [sq_nonneg (val x)])
    obtain ⟨fX, fc, hX, q1, q2⟩ := quot_spec fx fs fl h h1 s0 s1 hRp.le e el
    set ℓ := Real.log ((1 + R) / val x)
    have hT : 0 < (1 + R) / val x := div_pos (by linarith only [hRp]) h0
    -- the size of `ℓ`
    have hℓ : 1 / 2 ^ 28 ≤ ℓ := by
      have k := Real.log_le_log (by linarith only [hRp] : 0 < 1 + R)
        (le_div_self (by linarith only [hRp]) h0 h1.le)
      have k2 := Real.one_sub_inv_le_log_of_pos (by linarith only [hRp] : 0 < 1 + R)
      have k3 : R / 2 ≤ 1 - (1 + R)⁻¹ := by
        have : 1 - (1 + R)⁻¹ = R / (1 + R) := by
          have : 1 + R ≠ 0 := by linarith only [hRp]
          field_simp; ring
        rw [this]
        exact div_le_div_of_nonneg_left hRp.le (by linarith only [hRp]) (by linarith only [hR1])
      have k4 : (1 : ℝ) / 2 ^ 28 = 1 / 2 ^ 27 / 2 := by norm_num
      linarith only [k, k2, k3, k4, hR, hRp]
    have hℓ1 : ℓ ≤ 750 := by
      have k := Real.log_le_log hT (show (1 + R) / val x ≤ 2 ^ (1001 : ℤ) by
        rw [div_le_iff₀ h0]
        refine le_trans (show 1 + R ≤ 2 by linarith only [hR1])
          (le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity)))
        rw [← zpow_add₀ (by norm_num)]; norm_num)
      rw [Real.log_zpow] at k; push_cast at k
      linarith only [k, Mathri.Real.log2_lt]
    have herr : (if val x < 2 ^ (-400 : ℤ) then (203 : ℝ) / 100 / 2 ^ 53 else 1 / 2 ^ 104) + 1 / 2 ^ 95 ≤
        ℓ / 2 ^ 60 := by
      split_ifs with h4
      · have k := Real.log_le_log (show (0 : ℝ) < 2 ^ (400 : ℤ) by positivity)
          (show (2 : ℝ) ^ (400 : ℤ) ≤ (1 + R) / val x by
            rw [le_div_iff₀ h0]
            refine (mul_le_mul_of_nonneg_left h4.le (by positivity)).trans ?_
            rw [← zpow_add₀ (by norm_num)]; norm_num; exact hRp.le)
        rw [Real.log_zpow] at k; push_cast at k
        have k2 : (203 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 95 ≤ 277 / 2 ^ 60 := by norm_num
        have k3 : 277 / 2 ^ 60 ≤ ℓ / 2 ^ 60 :=
          div_le_div_of_nonneg_right (by linarith only [k, Mathri.Real.log2_gt]) (by positivity)
        exact k2.trans k3
      · refine le_trans (by norm_num) (div_le_div_of_nonneg_right hℓ (by positivity : (0 : ℝ) ≤ 2 ^ 60))
    obtain ⟨fy, v, hv, ev⟩ := lnPN_spec hI hP fX
      ((zp (n := 1) (by norm_num)).trans (by rw [pow_one]; exact hX)) fc (ℓ := ℓ) hℓ hℓ1
      (q2.trans (le_trans (by norm_num) (div_le_div_of_nonneg_right hℓ (by norm_num : (0 : ℝ) ≤ 16))))
      (q1.trans herr)
    exact ⟨fy, by rw [hv]; exact rn_faithful (le_trans (by positivity) hℓ) ev⟩

/-- **`asech_p0` is faithful**, with no axiom. -/
theorem asechF_spec (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) : AsechSpec64 (asechF W) 0 := by
  refine ⟨fun x hx h0 h1 => ?_, ?_, fun x hx h0 => ?_, fun x hx => ?_⟩
  · unfold asechF asechR
    rw [ite_eq_left ((lt_iff w0.1 hx).2 (by rw [w0.2]; exact h0)),
      ite_eq_left ((lt_iff hx w1.1).2 (by rw [w1.2]; exact h1)), zpow_zero, one_mul]
    exact asechK_spec hI hP hx h0 h1
  · unfold asechF
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold asechF
    rw [ite_eq_right (by rw [lt_iff w0.1 hx, w0.2, h0]; exact lt_irrefl _), ite_eq_left ?_]
    · rfl
    · rcases zero_cases64 hx h0 with h | h <;> rw [h] <;> decide +kernel
  · have hnan : ExecFloat.Binary.isNaN (d64 0x7ff8000000000000) = true := sp64_isNaN_nan
    unfold asechF
    split_ifs with a1 a2 a4 a5
    · exfalso
      rcases cases64 x with h | h | h | h
      · rw [lt_iff w0.1 h, w0.2] at a1; rw [lt_iff h w1.1, w1.2] at a2
        exact hx ⟨h, a1.le, a2.le⟩
      · rw [h] at a2; exact absurd a2 (by decide)
      · rw [h] at a1; exact absurd a1 (by decide)
      · exact lt_nan_right h a1
    · exfalso
      have e : x = d64 0x3ff0000000000000 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← sp64_bits, a4]; rfl
      exact hx (by rw [e, w1.2]; exact ⟨w1.1, by norm_num, le_rfl⟩)
    · exact hnan
    · exfalso
      have e : ExecFloat.Binary.toNatBits (d64 (absW x).toNat) = 0 := by rw [← sp64_bits, a5]; rfl
      have e2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
        rw [sp64_absW] at e
        rwa [toNatBits_ofNatBits_lt _ (by omega)] at e
      obtain ⟨f, z⟩ := zero_of_magword e2
      exact hx ⟨f, z.ge, by rw [z]; norm_num⟩
    · exact hnan

end

end Mathri.Special.Asech.P0
