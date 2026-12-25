/-
Fast path for binary64 `hypot_in` (`Mathri.Hypot.F64.IN.Spec`): pure-FP range check
(`2^-400 < Y ≤ X < 2^400`) and the 512-entry reciprocal-sqrt table from
`Mathri.Hypot.F64.CR.Fast` to eliminate `fdiv` and `fmov` domain crossings on ~99.2% of
in-range inputs.

On `¬(rLoFast < rHiFast)` we know `c = rLoFast = RN(h)`. Then `δ = (th - c) + tlFast` has
error at most `2.5·2^-63·h` from `h - c`, so whenever `|δ| > c·2^-59` the sign of `δ` is
strictly that of `h - c` and `endsF c (bits δ)` gives the strict enclosure (`enclX_rn`).
The rare remaining cases (~0.8% in-range plus out-of-range/special inputs) call the cold
fallback `hypot_in_slow` / `hypot_in_nf_slow`.
-/
module

import Mathri.Hypot.F64.EvalStep
public import Mathri.Hypot.F64.CR.Fast
public import Mathri.Hypot.F64.IN.Fn
import Mathri.F64.FastSum
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of `2^-59`. -/
def wTFast : Nat := 0x3C40000000000000

/-- `2^-59`. -/
def tWFast : Binary64 := ExecFloat.Binary.ofNatBits wTFast

set_option exponentiation.threshold 1000 in
private theorem tWFast_val : Fin64 tWFast ∧ val tWFast = 2 ^ (-59 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3C40000000000000) (q := 1 / 2 ^ 59) (by decide +kernel)
  exact ⟨f, by rw [tWFast, wTFast, v, zpow_neg, zpow_ofNat]; push_cast; ring⟩

/-- `δ = (th - c) + tlFast`. -/
def inDelFast (nf : Bool) (X Y c : Binary64) : Binary64 :=
  (rTh X Y - c) + rTlFast nf X Y

/-- Fast sign test on reals: if `|v - (h - c)| ≤ 2.5·2^-63·h` and `|dv| > c·2^-59`,
then `dv` has the exact (nonzero) sign of `h - c`. -/
private theorem fast_sign_in {h c v dv η : ℝ} (hh0 : 0 < h) (hc : |c - h| ≤ h / 2 ^ 53 + η)
    (hη : η ≤ h / 2 ^ 200) (hv : |v - (h - c)| ≤ 25 / 10 / 2 ^ 63 * h)
    (hδ : |dv - v| ≤ |v| / 2 ^ 53 + η) (hT : c / 2 ^ 59 < |dv|) :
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

/-- Fast-path strict enclosure when `¬(rLoFast < rHiFast)` and `c * 2^-59 < |δ|`. -/
private theorem inFast_encl (nf : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y)
    (hY : 2 ^ (-400 : ℤ) < val Y) (hYX : val Y ≤ val X) (hX : val X < 2 ^ (400 : ℤ))
    (hlt : ¬ rLoFast nf X Y < rHiFast nf X Y)
    (hcmp : rLoFast nf X Y * tWFast < absW (inDelFast nf X Y (rLoFast nf X Y))) :
    EnclX
      (endsF (rLoFast nf X Y) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (inDelFast nf X Y (rLoFast nf X Y))))).1
      (endsF (rLoFast nf X Y) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (inDelFast nf X Y (rLoFast nf X Y))))).2
      (Real.sqrt (val X ^ 2 + val Y ^ 2)) := by
  have hY480 : (2 : ℝ) ^ (-480 : ℤ) ≤ val Y :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hY.le
  have hX424 : val X ≤ 2 ^ (424 : ℤ) :=
    hX.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fth, ftl, fc, fh, hat, hth, lr, hr, vlo, vhi, hl1, hr1⟩ :=
    rootFast_spec nf fX fY hY480 hYX hX424
  unfold inDelFast at hcmp ⊢
  generalize rTh X Y = th at fth hat hth hcmp ⊢
  generalize rTlFast nf X Y = tl at ftl hat hcmp ⊢
  generalize rLoFast nf X Y = c at fc vlo hlt hcmp ⊢
  set h := Real.sqrt (val X ^ 2 + val Y ^ 2) with hhdef
  have hlh : val c ≤ val (rHiFast nf X Y) := by
    rw [vlo, vhi]; exact Model.roundAt_mono fmt (hl1.trans hr1)
  have heq : val c = val (rHiFast nf X Y) :=
    le_antisymm hlh (not_lt.1 (fun h' => hlt ((lt_iff fc fh).2 h')))
  have vc : val c = Model.roundAt fmt h := (pick_eq vlo (heq.trans vhi) hl1 hr1).symm
  have hp480 := two_zpow_pos (-480 : ℤ)
  have hY0 : 0 ≤ val Y := hp480.le.trans hY480
  have hX0 : 0 ≤ val X := hY0.trans hYX
  have hS : h ^ 2 = val X ^ 2 + val Y ^ 2 := Real.sq_sqrt (by positivity)
  have hXh : val X ≤ h := by
    rw [hhdef]; exact Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (val Y)])
  have hYX2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
  have hh2 : h ^ 2 ≤ 2 * val X ^ 2 := by rw [hS]; linarith only [hYX2]
  have hh32 : h ≤ 3 / 2 * val X := by
    have : h ^ 2 ≤ (3 / 2 * val X) ^ 2 := by nlinarith only [hh2, sq_nonneg (val X)]
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num)).1 this
  have hXp : (2 : ℝ) ^ (-480 : ℤ) ≤ val X := hY480.trans hYX
  have hhp : (2 : ℝ) ^ (-480 : ℤ) ≤ h := hXp.trans hXh
  have hh0 : 0 < h := hp480.trans_le hhp
  have hηh : η ≤ h / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hhp (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have rc := roundAt_err h
  rw [← vc, hu, abs_of_pos hh0] at rc
  have rc' : |val c - h| ≤ h / 2 ^ 53 + η := by linarith only [rc]
  have hcX : val X ≤ val c := by
    have := Model.roundAt_mono fmt hXh
    rwa [roundAt_of_onGrid (onGrid_val fX), ← vc] at this
  have rca := abs_le.1 rc'
  have hc2X : val c < 2 * val X := by linarith only [rca.2, hh32, hηh, hh0, hXp, hp480]
  have hc0 : 0 < val c := hp480.trans_le (hXp.trans hcX)
  -- `th - c` is exact by Sterbenz
  have hth' := abs_le.1 hth
  have gs := sterbenz (onGrid_val fth) (onGrid_val fc)
    (by linarith only [hth'.2, rca.1, hηh, hh0]) (by linarith only [hth'.1, rca.2, hηh, hh0])
  have hX1 : val X ≤ 2 ^ (1000 : ℤ) := hX424.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have h1000 : (2 : ℝ) ^ (1000 : ℤ) * 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1000 + 23 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have hP := two_zpow_pos (1000 : ℤ)
  have fdt : Fin64 (th - c) := sub_fin fth fc (by
    rw [abs_le]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at h1000 ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = P at hX1 h1000 hP
    constructor <;> linarith only [hth'.1, hth'.2, rca.1, rca.2, hηh, hh0, hh32, hX1, h1000, hP])
  have vdt : val (th - c) = val th - val c := by
    rw [sub_val fdt, gs]
  have fδ : Fin64 ((th - c) + tl) := add_fin fdt ftl (by
    rw [vdt, abs_le]
    have hat' := abs_le.1 hat
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at h1000 ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = P at hX1 h1000 hP
    constructor <;> linarith only [hat'.1, hat'.2, rca.1, rca.2, hηh, hh0, hh32, hX1, h1000, hP])
  have vδ : val ((th - c) + tl) = Model.roundAt fmt (val th - val c + val tl) := by
    rw [add_val fδ, vdt]
  set v := val th - val c + val tl with hvdef
  have rδ := roundAt_err v
  rw [← vδ, hu] at rδ
  have rδ' : |val ((th - c) + tl) - v| ≤ |v| / 2 ^ 53 + η := by linarith only [rδ]
  have hv_err : |v - (h - val c)| ≤ 25 / 10 / 2 ^ 63 * h := by
    rw [show v - (h - val c) = val th + val tl - h by rw [hvdef]; ring]
    exact hat
  -- `T = c · 2^-59`
  obtain ⟨fw, vw⟩ := tWFast_val
  have hcT : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c * 2 ^ (-59 : ℤ) := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-480 : ℤ) * 2 ^ (-59 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (mul_le_mul_of_nonneg_right (hXp.trans hcX) (two_zpow_pos _).le)
  obtain ⟨fT, vT⟩ := scale_exact fc fw vw ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans
    (hXp.trans hcX)) hcT (by
      have : val c * 2 ^ (-59 : ℤ) ≤ val c := mul_le_of_le_one_right hc0.le
        (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
      generalize (2 : ℝ) ^ (1023 : ℤ) = C at h1000 ⊢
      generalize (2 : ℝ) ^ (1000 : ℤ) = P at hX1 h1000 hP
      linarith only [this, hc2X, hX1, h1000, hP])
  have vT' : val (c * tWFast) = val c / 2 ^ 59 := by
    rw [vT, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  obtain ⟨fa, va⟩ := absW_spec fδ
  have hT := (lt_iff fT fa).1 hcmp
  rw [vT', va] at hT
  obtain ⟨sp, sn⟩ := fast_sign_in hh0 rc' hηh hv_err rδ' hT
  have hT0 : 0 < val c / 2 ^ 59 := by positivity
  have hsign : SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((th - c) + tl))) (h - val c) :=
    signW_of_val fδ (fun h0 => by rw [h0, abs_zero] at hT; linarith only [hT, hT0]) sp sn
  have hmin : (2 : ℝ) ^ (-1074 : ℤ) ≤ |h| := by
    rw [abs_of_pos hh0]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hhp
  exact enclX_rn fc hc0 vc hsign hmin

/-! ## The fast `hypot_in` model and MathriIR program -/

/-- The fast-path `hypot_in` body on sorted `(X, Y)` and original `(x, y)`. -/
def hypotInFastXY (nf : Bool) (X Y x y : Binary64) : Binary64 × Binary64 :=
  if X < ExecFloat.Binary.ofNatBits w2p400 then
    if ExecFloat.Binary.ofNatBits w2m400 < Y then
      if rLoFast nf X Y < rHiFast nf X Y then ((hypotIn nf x y).1, (hypotIn nf x y).2.1)
      else if rLoFast nf X Y * tWFast < absW (inDelFast nf X Y (rLoFast nf X Y)) then
        endsF (rLoFast nf X Y)
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (inDelFast nf X Y (rLoFast nf X Y))))
      else ((hypotIn nf x y).1, (hypotIn nf x y).2.1)
    else ((hypotIn nf x y).1, (hypotIn nf x y).2.1)
  else ((hypotIn nf x y).1, (hypotIn nf x y).2.1)

/-- The fast-path `hypot_in` model. -/
def hypotInFast (nf : Bool) (x y : Binary64) : Binary64 × Binary64 :=
  let ax := absW x
  let ay := absW y
  hypotInFastXY nf (if ax < ay then ay else ax) (if ax < ay then ax else ay) x y

/-- **`hypot_in` fast path encloses `√(x² + y²)` strictly.** -/
theorem hypotInFast_spec (nf : Bool) : HypotSpec64In (hypotInFast nf) := by
  have hin := hypotIn_spec nf
  have hslow : ∀ x y : Binary64,
      (¬((if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400) ∨
        ¬(ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y))) →
      hypotInFast nf x y = ((hypotIn nf x y).1, (hypotIn nf x y).2.1) := by
    intro x y h
    unfold hypotInFast hypotInFastXY; dsimp only
    rcases h with hX | hY
    · simp only [hX, ↓reduceIte]
    · by_cases hX : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400
      · simp only [hX, hY, ↓reduceIte]
      · simp only [hX, ↓reduceIte]
  have hrange_fin : ∀ x y : Binary64,
      (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400 →
      ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y) →
      Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) := by
    intro x y hX hY
    obtain ⟨fx, fy, -, -, hYlo, -, -, hsq⟩ := fp_range_spec hX hY
    refine ⟨fx, fy, ?_⟩
    unfold norm; rw [← hsq]
    have : val (if absW x < absW y then absW x else absW y) ≤
        Real.sqrt (val (if absW x < absW y then absW y else absW x) ^ 2 +
          val (if absW x < absW y then absW x else absW y) ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (val (if absW x < absW y then absW y else absW x))])
    exact lt_of_lt_of_le (lt_trans (two_zpow_pos (-400 : ℤ)) hYlo) this
  have hends : ∀ x y : Binary64,
      (IsInf64 x ∨ IsInf64 y) ∨
        (ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true) ∨
        (Fin64 x ∧ Fin64 y ∧ val x = 0 ∧ val y = 0) →
      hypotInFast nf x y = ((hypotIn nf x y).1, (hypotIn nf x y).2.1) := by
    intro x y h
    refine hslow x y ?_
    by_contra hc; push Not at hc
    obtain ⟨fx, fy, hpos⟩ := hrange_fin x y hc.1 hc.2
    rcases h with hinf | hnan | ⟨-, -, hx0, hy0⟩
    · rcases hinf with (rfl | rfl) | (rfl | rfl) <;>
        first | exact absurd fx (by decide)
              | exact absurd fy (by decide)
    · rcases hnan with hx | hy
      · exact nan_not_fin hx fx
      · exact nan_not_fin hy fy
    · rw [norm, hx0, hy0] at hpos; norm_num at hpos
  refine ⟨fun x y fx fy => ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold hypotInFast; dsimp only
    by_cases hX : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400
    · by_cases hY : ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y)
      · obtain ⟨-, -, fX, fY, hYlo, hYX, hXhi, hsq⟩ := fp_range_spec hX hY
        generalize (if absW x < absW y then absW y else absW x) = X at hX fX hYX hXhi hsq ⊢
        generalize (if absW x < absW y then absW x else absW y) = Y at hY fY hYlo hYX hsq ⊢
        unfold hypotInFastXY
        rw [ite_eq_left hX, ite_eq_left hY]
        by_cases hlt : rLoFast nf X Y < rHiFast nf X Y
        · rw [ite_eq_left hlt]; exact hin.1 x y fx fy
        · rw [ite_eq_right hlt]
          by_cases hcmp : rLoFast nf X Y * tWFast < absW (inDelFast nf X Y (rLoFast nf X Y))
          · rw [ite_eq_left hcmp]
            have := inFast_encl nf fX fY hYlo hYX hXhi hlt hcmp
            unfold norm; rw [← hsq]; exact this
          · rw [ite_eq_right hcmp]; exact hin.1 x y fx fy
      · unfold hypotInFastXY; rw [ite_eq_left hX, ite_eq_right hY]; exact hin.1 x y fx fy
    · unfold hypotInFastXY; rw [ite_eq_right hX]; exact hin.1 x y fx fy
  · intro x y hinf; dsimp only; rw [hends x y (.inl hinf)]; exact hin.2.1.1 x y hinf
  · intro x y hnan hni; dsimp only; rw [hends x y (.inr (.inl hnan))]; exact hin.2.1.2.1 x y hnan hni
  · intro x y fx fy hx0 hy0; dsimp only; rw [hends x y (.inr (.inr ⟨fx, fy, hx0, hy0⟩))]; exact hin.2.1.2.2 x y fx fy hx0 hy0
  · intro x y hinf; dsimp only; rw [hends x y (.inl hinf)]; exact hin.2.2.1 x y hinf
  · intro x y hnan hni; dsimp only; rw [hends x y (.inr (.inl hnan))]; exact hin.2.2.2.1 x y hnan hni
  · intro x y fx fy hx0 hy0; dsimp only; rw [hends x y (.inr (.inr ⟨fx, fy, hx0, hy0⟩))]; exact hin.2.2.2.2 x y fx fy hx0 hy0

/-- Cold helper name for the full `hypot_in` fallback. -/
def inSlowName (nf : Bool) : String :=
  if nf then "hypot_in_nf_slow" else "hypot_in_slow"

/-- Cold call to the full `hypot_in` fallback on `(x, y)`. -/
def inSlowCall (nf : Bool) {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) (inSlowName nf) .cold (hShellIRI (inKerIR nf))
    (.tcons x (.tcons y .tnil))

/-- The tail of `inFastBody` after `[hi, lo, eps, tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]`. -/
def inFastTail (nf : Bool) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64]
      (.tup [.f64, .f64]) :=
  .note (.rem
    "lo < hi: h = sqrt(X^2 + Y^2) rounded to nearest is not decided; use the full path.") <|
  .ite (.lt64 (v# 1) (v# 0))
    (inSlowCall nf (v# 16) (v# 15))
    -- δ: [δ, hi, lo, eps, tl, y0, e, th, r, Q, P, Y, X, c, ay, ax, y, x]
    (.note (.rem
       "Now c = lo is h rounded. delta approximates h - c; if |delta| > c * 2^-59") <|
     .note (.rem
       "its sign gives the side of h.") <|
     .let_ "delta" (.add64 (.sub64 (v# 6) (v# 1)) (v# 3))
      (.ite (.lt64 (.mul64 (v# 2) (.f64 wTFast))
          (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.let_ "c" (v# 2) (.let_ "wd" (.bits64 (v# 1)) endsIR))
        (inSlowCall nf (v# 17) (v# 16))))

/-- The inner kernel body of `inFastIR` in context `[Y, X, c, ay, ax, y, x]`. -/
def inFastBody (nf : Bool) :
    Exp [.f64, .f64, .bool, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Sum of squares X^2 + Y^2 = r + e: r = P + Q rounded, e its error.") <|
  .let_ "P" (.mul64 (v# 1) (v# 1))
  (.let_ "Q" (.mul64 (v# 1) (v# 1))
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (.let_ "th" (.sqrt64 (v# 0))
  (.let_ "e" (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3)))
      (.add64 (sqErrIR nf (v# 5) (v# 3)) (sqErrIR nf (v# 4) (v# 2))))
  (.note (.rem "\nsqrt(r + e) = th + tl without a division: y0 ~ 1/(2 sqrt(r)) from a table.") <|
    .let_ "y0" (rsqrt512IR (v# 2))
  (.let_ "tl" (.mul64 (.sub64 (v# 1) (rhoIR nf (v# 2) (v# 3))) (v# 0))
  (.note (.rem "Error bound eps = th * 2^-61: lo and hi enclose h after rounding.") <|
    .let_ "eps" (.mul64 (v# 3) (.f64 wEpsF))
  (.let_ "lo" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  (.let_ "hi" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
    (inFastTail nf))))))))))

/-- The fast-path `hypot_in` IR. -/
def inFastIR (nf : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  -- [y, x]
  .note (.rem "X = max(|x|, |y|), Y = min(|x|, |y|).") <|
  .let_ "ax" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  (.let_ "ay" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  (.let_ "swap" (.lt64 (v# 1) (v# 0))
  (.let_ "X" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "Y" (.ite (v# 1) (v# 3) (v# 2))
    (.note (.rem "\nFast path only for 2^-400 < Y <= X < 2^400 (false on a NaN or an infinity).") <|
     .ite (.lt64 (v# 1) (.f64 w2p400))
      (.ite (.lt64 (.f64 w2m400) (v# 0))
        (inFastBody nf)
        (inSlowCall nf (v# 6) (v# 5)))
      (inSlowCall nf (v# 6) (v# 5)))))))

/-- The fast `mathri_hypot_in` program. -/
def inFastFn (nf : Bool) (name : String) : Fn2DI := ⟨name, inFastIR nf⟩

private theorem inSlowCall_eval (nf : Bool) {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) :
    (inSlowCall nf x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      hypotIn nf (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  exact (call2_step x y).trans (hShellIRI_run (inKerIR_eval nf) _ _)

private theorem inFastTail_eval (nf : Bool)
    (hi lo eps tl y0 e th r Q P Y X : Binary64) (c : Bool) (ay ax y x : Binary64) :
    (inFastTail nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons hi (.cons lo (.cons eps (.cons tl (.cons y0 (.cons e (.cons th (.cons r (.cons Q
        (.cons P (.cons Y (.cons X (.cons c (.cons ay (.cons ax (.cons y (.cons x .nil))))))))))))))))) =
    if lo < hi then hypotIn nf x y
    else
      let δ := (th - lo) + tl
      if lo * tWFast < absW δ then
        ((endsF lo (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))).1,
          (endsF lo (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))).2, ())
      else hypotIn nf x y := by
  show _ = if lo < hi then hypotIn nf x y
    else if lo * tWFast < absW ((th - lo) + tl) then
      ((endsF lo (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((th - lo) + tl)))).1,
        (endsF lo (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((th - lo) + tl)))).2, ())
    else hypotIn nf x y
  unfold inFastTail
  refine note_step (ite_step rfl (inSlowCall_eval nf _ _ _) ?_)
  refine note_step (note_step (let_step (v := (th - lo) + tl) rfl ?_))
  refine ite_step rfl ?_ (inSlowCall_eval nf _ _ _)
  refine let_step (v := lo) rfl ?_
  refine let_step (v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((th - lo) + tl)))
    (by simp only [Exp.evalP, Env.get]) ?_
  exact endsIR_eval _ _ _

private theorem inFastBody_eval (nf : Bool) (X Y : Binary64) (c : Bool) (ay ax y x : Binary64) :
    (inFastBody nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons Y (.cons X (.cons c (.cons ay (.cons ax (.cons y (.cons x .nil))))))) =
    if rLoFast nf X Y < rHiFast nf X Y then hypotIn nf x y
    else
      let lo := rLoFast nf X Y
      let δ := inDelFast nf X Y lo
      if lo * tWFast < absW δ then
        ((endsF lo (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))).1,
          (endsF lo (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))).2, ())
      else hypotIn nf x y := by
  unfold inFastBody
  refine note_step (let_step (v := X * X) rfl (let_step (v := Y * Y) rfl ?_))
  refine let_step (v := sqR X Y) rfl (let_step (v := rTh X Y) rfl ?_)
  refine let_step (v := sqE nf X Y) (sqE_eval nf rfl rfl rfl rfl rfl) ?_
  refine note_step (let_step (v := rsqrt512 (sqR X Y)) (rsqrt512IR_eval _ _) ?_)
  refine let_step (v := rTlFast nf X Y) (by simp only [Exp.evalP, rhoIR_eval nf _ _ rfl rfl]; rfl) ?_
  refine note_step (let_step (v := rEpsFast X Y) rfl (let_step (v := rLoFast nf X Y) rfl ?_))
  refine let_step (v := rHiFast nf X Y) rfl ?_
  rw [inFastTail_eval]
  simp only [inDelFast]
  rfl

private theorem cases_triple {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable s]
    {A B : Type} (T : A × B × Unit) (E : A × B) :
    (if p then if q then if r then T else if s then (E.1, E.2, ()) else T else T else T) =
      ((if p then if q then if r then (T.1, T.2.1) else if s then E else (T.1, T.2.1) else (T.1, T.2.1)
          else (T.1, T.2.1)).1,
        (if p then if q then if r then (T.1, T.2.1) else if s then E else (T.1, T.2.1) else (T.1, T.2.1)
          else (T.1, T.2.1)).2, ()) := by
  split_ifs <;> rfl

/-- The cases of `hypotInFastXY` as triples. -/
private theorem inFastXY_triple (nf : Bool) (X Y x y : Binary64) :
    (if X < ExecFloat.Binary.ofNatBits w2p400 then
      if ExecFloat.Binary.ofNatBits w2m400 < Y then
        if rLoFast nf X Y < rHiFast nf X Y then hypotIn nf x y
        else if rLoFast nf X Y * tWFast < absW (inDelFast nf X Y (rLoFast nf X Y)) then
          ((endsF (rLoFast nf X Y)
              (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (inDelFast nf X Y (rLoFast nf X Y))))).1,
            (endsF (rLoFast nf X Y)
              (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (inDelFast nf X Y (rLoFast nf X Y))))).2, ())
        else hypotIn nf x y
      else hypotIn nf x y
    else hypotIn nf x y) =
      ((hypotInFastXY nf X Y x y).1, (hypotInFastXY nf X Y x y).2, ()) := by
  unfold hypotInFastXY
  exact cases_triple _ _

/-- The program before the ends are taken apart. -/
private theorem inFastIR_eval (nf : Bool) (x y : Binary64) :
    (inFastIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      ((hypotInFast nf x y).1, (hypotInFast nf x y).2, ()) := by
  refine Eq.trans ?_ (inFastXY_triple nf (if absW x < absW y then absW y else absW x)
    (if absW x < absW y then absW x else absW y) x y)
  unfold inFastIR
  refine note_step (let_step (v := absW x) rfl (let_step (v := absW y) rfl ?_))
  refine let_step (v := decide (absW x < absW y)) rfl ?_
  refine let_step (v := if absW x < absW y then absW y else absW x) (ite_step rfl rfl rfl) ?_
  refine let_step (v := if absW x < absW y then absW x else absW y) (ite_step rfl rfl rfl) ?_
  exact note_step (ite_step rfl (ite_step rfl (inFastBody_eval nf _ _ _ _ _ _ _)
    (inSlowCall_eval nf _ _ _)) (inSlowCall_eval nf _ _ _))

private theorem inFastFn_run (nf : Bool) (name : String) :
    (inFastFn nf name).run = hypotInFast nf := by
  funext x y
  have h := inFastIR_eval nf x y
  exact Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h)

theorem inFastFn_spec (nf : Bool) (name : String) : HypotSpec64In (inFastFn nf name).run := by
  rw [inFastFn_run]; exact hypotInFast_spec nf

end Mathri.Hypot.F64
