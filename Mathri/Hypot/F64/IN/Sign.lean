/-
The sign of `h - c` for the kernel of the binary64 `hypot` (`Mathri.Hypot.F64.CR.Kernel`), whose
result `c` is `RN(h)`, `h = √(X² + Y²)`, on `X ≥ Y` with `2^-480 ≤ Y`, `X ≤ 2^424` and exponent
fields at most 26 apart (`hkSgn_spec`):

    δ = (th - c) + tl          th - c exact (Sterbenz); th + tl within 10·2^-106·h of h
    |δ| > c·2^-100             → the word of δ: its sign is that of h - c
    otherwise (rare)           → D = (4xi² - (2ci·2^(fc-fx))²)·4^(fx-fy) + 4yi² modulo 2^64,
                                 with X² + Y² - c² = D·2^(2fy-2152) (`d_realk` at k = 0)

In the second case `|h - c| ≤ 75·2^-106·h`, so `|D| < 2^63` as for the midpoint test.
-/
module

public import Mathri.Hypot.F64.CR.Kernel
public import Mathri.Hypot.F64.CR.Clamp
public import Mathri.Hypot.F64.Fn
public import Mathri.F64.Interval
public import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^-100`. -/
def tW : Binary64 := ExecFloat.Binary.ofNatBits 0x39B0000000000000

set_option exponentiation.threshold 1000 in
private theorem tW_val : Fin64 tW ∧ val tW = 2 ^ (-100 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x39B0000000000000) (q := 1 / 2 ^ 100) (by decide +kernel)
  exact ⟨f, by rw [tW, v, zpow_neg, zpow_ofNat]; push_cast; ring⟩

/-- `δ = (th - c) + tl`. -/
def hkDel (nf : Bool) (X Y c : Binary64) : Binary64 := (rTh X Y - c) + rTl nf X Y

/-- The sign word of `h - c`. -/
def hkSgn (nf : Bool) (X Y c : Binary64) : BitVec 64 :=
  if decide (c * tW < absW (hkDel nf X Y c)) = true then
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hkDel nf X Y c))
  else hardDk 0#64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X))
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))

/-! ## On reals -/

set_option maxRecDepth 8000 in
/-- **The fast test**: `|δ| > c·2^-100` gives the sign of `h - c`. -/
private theorem fast_sign {h c v dv η : ℝ} (hh0 : 0 < h) (hc : |c - h| ≤ h / 2 ^ 53 + η)
    (hη : η ≤ h / 2 ^ 200) (hv : |v - (h - c)| ≤ 10 / 2 ^ 106 * h)
    (hδ : |dv - v| ≤ |v| / 2 ^ 53 + η) (hT : c / 2 ^ 100 < |dv|) :
    (0 < dv → 0 < h - c) ∧ (dv < 0 → h - c < 0) := by
  have hc' := abs_le.1 hc
  have hv' := abs_le.1 hv
  have hδ' := abs_le.1 hδ
  refine ⟨fun hp => ?_, fun hn => ?_⟩
  · rw [abs_of_pos hp] at hT
    rcases le_or_gt v 0 with hv0 | hv0
    · rw [abs_of_nonpos hv0] at hδ'
      linarith only [hδ'.2, hv0, hT, hc'.1, hη, hh0]
    · rw [abs_of_pos hv0] at hδ'
      by_contra hle
      push Not at hle
      linarith only [hδ'.2, hv'.2, hle, hT, hc'.1, hη, hh0]
  · rw [abs_of_neg hn] at hT
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at hδ'
      linarith only [hδ'.1, hv0, hT, hc'.1, hη, hh0]
    · rw [abs_of_neg hv0] at hδ'
      by_contra hle
      push Not at hle
      linarith only [hδ'.1, hv'.1, hle, hT, hc'.1, hη, hh0]

set_option maxRecDepth 8000 in
/-- **The slow case**: `|δ| ≤ c·2^-100` puts `c` within `75·2^-106·h` of `h`. -/
private theorem slow_close {h c v dv η : ℝ} (hc : |c - h| ≤ h / 2 ^ 53 + η)
    (hη : η ≤ h / 2 ^ 200) (hv : |v - (h - c)| ≤ 10 / 2 ^ 106 * h)
    (hδ : |dv - v| ≤ |v| / 2 ^ 53 + η) (hT : |dv| ≤ c / 2 ^ 100) :
    |h - c| ≤ 75 / 2 ^ 106 * h := by
  have hc' := abs_le.1 hc
  have hv' := abs_le.1 hv
  have hδ' := abs_le.1 hδ
  have hT' := abs_le.1 hT
  rw [abs_le]
  rcases le_or_gt 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0] at hδ'
    constructor <;> linarith only [hδ'.1, hδ'.2, hv'.1, hv'.2, hv0, hT'.1, hT'.2, hc'.2, hη]
  · rw [abs_of_neg hv0] at hδ'
    constructor <;> linarith only [hδ'.1, hδ'.2, hv'.1, hv'.2, hv0, hT'.1, hT'.2, hc'.2, hη]

set_option maxRecDepth 8000 in
/-- `|h² - c²| ≤ 362·2^-106·X²` for `c` within `75·2^-106·h` of `h ≤ √2·X`. -/
private theorem close_sq {h c X : ℝ} (hh : 0 < h) (hc : |h - c| ≤ 75 / 2 ^ 106 * h)
    (hX : h ^ 2 ≤ 2 * X ^ 2) : |h ^ 2 - c ^ 2| ≤ 362 / 2 ^ 106 * X ^ 2 := by
  have hc' := abs_le.1 hc
  have h2 : 0 ≤ h + c := by linarith only [hh, hc'.1, hc'.2]
  have h3 : h + c ≤ 201 / 100 * h := by linarith only [hh, hc'.1]
  rw [show h ^ 2 - c ^ 2 = (h - c) * (h + c) by ring, abs_mul, abs_of_nonneg h2]
  have := mul_le_mul hc h3 h2 (by positivity)
  have h4 : 75 / 2 ^ 106 * h * (201 / 100 * h) ≤ 151 / 2 ^ 106 * h ^ 2 := by
    rw [sq]; nlinarith only [mul_pos hh hh]
  linarith only [this, h4, hX]

/-! ## The kernel -/

set_option maxRecDepth 8000 in
/-- **The sign word of `h - c`**, `c` the kernel's result. -/
theorem hkSgn_spec (nf : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y)
    (hY : 2 ^ (-480 : ℤ) ≤ val Y) (hYX : val Y ≤ val X) (hX : val X ≤ 2 ^ (424 : ℤ))
    (hde : ExecFloat.Binary.toNatBits X / 2 ^ 52 - ExecFloat.Binary.toNatBits Y / 2 ^ 52 ≤ 26) :
    SignW (hkSgn nf X Y (hkF nf X Y))
      (Real.sqrt (val X ^ 2 + val Y ^ 2) - val (hkF nf X Y)) := by
  obtain ⟨fc, vc⟩ := hk_spec nf fX fY hY hYX hX hde
  obtain ⟨fth, ftl, hat, -, hth⟩ := root_front nf fX fY hY hYX hX
  have hp480 := two_zpow_pos (-480 : ℤ)
  have hY0 : 0 ≤ val Y := hp480.le.trans hY
  have hX0 : 0 ≤ val X := hY0.trans hYX
  set h := Real.sqrt (val X ^ 2 + val Y ^ 2) with hhdef
  set c := hkF nf X Y with hcdef
  have hS : h ^ 2 = val X ^ 2 + val Y ^ 2 := Real.sq_sqrt (by positivity)
  have hXh : val X ≤ h := by
    rw [hhdef]; exact Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (val Y)])
  have hYX2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
  have hh2 : h ^ 2 ≤ 2 * val X ^ 2 := by rw [hS]; linarith only [hYX2]
  have hh32 : h ≤ 3 / 2 * val X := by
    have : h ^ 2 ≤ (3 / 2 * val X) ^ 2 := by nlinarith only [hh2, sq_nonneg (val X)]
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num)).1 this
  have hXp : (2 : ℝ) ^ (-480 : ℤ) ≤ val X := hY.trans hYX
  have hhp : (2 : ℝ) ^ (-480 : ℤ) ≤ h := hXp.trans hXh
  have hh0 : 0 < h := hp480.trans_le hhp
  -- `η` and `u`
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hηh : η ≤ h / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hhp (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  -- `c = RN(h)`: near `h`, at least `X`, below `2X`
  have rc := roundAt_err h
  rw [← vc, hu, abs_of_pos hh0] at rc
  have rc' : |val c - h| ≤ h / 2 ^ 53 + η := by linarith only [rc]
  have hcX : val X ≤ val c := by
    have := Model.roundAt_mono fmt hXh
    rwa [roundAt_of_onGrid (onGrid_val fX), ← vc] at this
  have rca := abs_le.1 rc'
  have hc2X : val c < 2 * val X := by linarith only [rca.2, hh32, hηh, hh0, hXp, hp480]
  have hc0 : 0 < val c := hp480.trans_le (hXp.trans hcX)
  -- `th - c`, exact
  have hth' := abs_le.1 hth
  have gs := sterbenz (onGrid_val fth) (onGrid_val fc)
    (by linarith only [hth'.2, rca.1, hηh, hh0]) (by linarith only [hth'.1, rca.2, hηh, hh0])
  have hbig : (2 : ℝ) ^ (-480 : ℤ) * 2 ^ (424 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hX1 : val X ≤ 2 ^ (1000 : ℤ) := hX.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have h1000 : (2 : ℝ) ^ (1000 : ℤ) * 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1000 + 23 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have hP := two_zpow_pos (1000 : ℤ)
  have fdt : Fin64 (rTh X Y - c) := sub_fin fth fc (by
    rw [abs_le]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at h1000 ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = P at hX1 h1000 hP
    constructor <;> linarith only [hth'.1, hth'.2, rca.1, rca.2, hηh, hh0, hh32, hX1, h1000, hP])
  have vdt : val (rTh X Y - c) = val (rTh X Y) - val c := by
    rw [sub_val fdt, gs]
  -- `δ`
  have htl := hat
  have fδ : Fin64 (hkDel nf X Y c) := add_fin fdt ftl (by
    rw [vdt, abs_le]
    have hat' := abs_le.1 hat
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at h1000 ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = P at hX1 h1000 hP
    constructor <;> linarith only [hat'.1, hat'.2, rca.1, rca.2, hηh, hh0, hh32, hX1, h1000, hP])
  have vδ : val (hkDel nf X Y c) = Model.roundAt fmt (val (rTh X Y) - val c + val (rTl nf X Y)) := by
    rw [hkDel, add_val fδ, vdt]
  set v := val (rTh X Y) - val c + val (rTl nf X Y) with hvdef
  have rδ := roundAt_err v
  rw [← vδ, hu] at rδ
  have rδ' : |val (hkDel nf X Y c) - v| ≤ |v| / 2 ^ 53 + η := by linarith only [rδ]
  have hv : |v - (h - val c)| ≤ 10 / 2 ^ 106 * h := by
    rw [show v - (h - val c) = val (rTh X Y) + val (rTl nf X Y) - h by rw [hvdef]; ring]; exact hat
  -- `T = c·2^-100`
  obtain ⟨fw, vw⟩ := tW_val
  have hcT : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c * 2 ^ (-100 : ℤ) := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-480 : ℤ) * 2 ^ (-100 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (mul_le_mul_of_nonneg_right (hXp.trans hcX) (two_zpow_pos _).le)
  obtain ⟨fT, vT⟩ := scale_exact fc fw vw ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans
    (hXp.trans hcX)) hcT (by
      have : val c * 2 ^ (-100 : ℤ) ≤ val c := mul_le_of_le_one_right hc0.le
        (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
      generalize (2 : ℝ) ^ (1023 : ℤ) = C at h1000 ⊢
      generalize (2 : ℝ) ^ (1000 : ℤ) = P at hX1 h1000 hP
      linarith only [this, hc2X, hX1, h1000, hP])
  have vT' : val (c * tW) = val c / 2 ^ 100 := by
    rw [vT, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  obtain ⟨fa, va⟩ := absW_spec fδ
  unfold hkSgn
  by_cases hcmp : c * tW < absW (hkDel nf X Y c)
  · rw [ite_eq_left (decide_eq_true hcmp)]
    have hT := (lt_iff fT fa).1 hcmp
    rw [vT', va] at hT
    obtain ⟨sp, sn⟩ := fast_sign hh0 rc' hηh hv rδ' hT
    have hT0 : 0 < val c / 2 ^ 100 := by positivity
    refine signW_of_val fδ (fun h0 => ?_) sp sn
    rw [h0, abs_zero] at hT; linarith only [hT, hT0]
  rw [ite_eq_right (by rw [decide_eq_true_eq]; exact hcmp)]
  have hT : |val (hkDel nf X Y c)| ≤ val c / 2 ^ 100 := by
    rw [← vT', ← va]; exact not_lt.1 (fun h' => hcmp ((lt_iff fT fa).2 h'))
  have hcl := slow_close rc' hηh hv rδ' hT
  -- the exact test at `c`
  obtain ⟨nX, nY, nc, gyx, gxc, gc1, gx0, gx1⟩ :=
    hk_fields fX fY fc hY hYX hX hXh (lr := h) (by linarith only [hh0]) vc hc2X
  obtain ⟨x63, -, xv, xlo, xhi⟩ := word_of fX nX
  obtain ⟨y63, -, yv, -, -⟩ := word_of fY nY
  obtain ⟨c63, -, cv, -, -⟩ := word_of fc nc
  generalize hwX : ExecFloat.Binary.toNatBits X = wX at *
  generalize hwY : ExecFloat.Binary.toNatBits Y = wY at *
  generalize hwc : ExecFloat.Binary.toNatBits c = wc at *
  have hid := d_realk 0 (wX % 2 ^ 52 + 2 ^ 52) (wY % 2 ^ 52 + 2 ^ 52) (wc % 2 ^ 52 + 2 ^ 52)
    (wX / 2 ^ 52) (wY / 2 ^ 52) (wc / 2 ^ 52) gyx gxc gc1
  simp only [Nat.cast_zero, zero_mul, add_zero] at hid
  rw [← xv, ← yv, ← cv, ← hS] at hid
  have hD := hardDk_eq (k := 0#64) (kk := 0) rfl (sigW_toNat wX (by omega))
    (sigW_toNat wY (by omega)) (sigW_toNat wc (by omega)) (fld_toNat wX (by omega))
    (fld_toNat wY (by omega)) (fld_toNat wc (by omega)) gyx (by omega) gxc
  simp only [Nat.cast_zero, add_zero] at hD
  rw [hD]
  generalize ((4 * (((wX % 2 ^ 52 + 2 ^ 52 : ℕ)) : ℤ) ^ 2 - ((2 * ((wc % 2 ^ 52 + 2 ^ 52 : ℕ) : ℤ)) *
      (((wc / 2 ^ 52 - wX / 2 ^ 52 : ℕ) : ℤ) + 1)) ^ 2) * 4 ^ (wX / 2 ^ 52 - wY / 2 ^ 52) +
      4 * (((wY % 2 ^ 52 + 2 ^ 52 : ℕ)) : ℤ) ^ 2) = D at hid ⊢
  have hDb : |D| < 2 ^ 63 := by
    refine d_bound (X := val X) (by omega) xhi hX0 ?_
    have := close_sq hh0 hcl hh2
    rw [hid, abs_mul, abs_of_pos (two_zpow_pos _)] at this
    exact this
  obtain ⟨p0, p1, p2⟩ := sign_pick hh0.le hc0.le (two_zpow_pos _) hid
  refine signW_of_int hDb (fun hz => ?_) (fun hp => ?_) (fun hn => ?_)
  · rw [p0 (by exact_mod_cast hz), sub_self]
  · exact sub_pos.2 (p1 (by exact_mod_cast hp))
  · exact sub_neg.2 (p2 (by exact_mod_cast hn))

end Mathri.Hypot.F64
