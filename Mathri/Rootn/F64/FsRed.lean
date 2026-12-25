/-
The reduction of the binary64 `rootn` for the fast paths of `Mathri.Pow.F64.CR.FastRed`: that of `pow`
with `y = RN(1/n)`, for a positive normal `x ≠ 1` and `0 < |n| ≤ 2^53`. With `ρ = 1 - n·y`, which an
FMA gives, or Dekker's product (`rhoF`), `1/n` is `y·(1 + ρ)` but for `ρ²/n`, so `L = log2 x·(1 + ρ)`; the correction `ρ·log2 x` goes
into the low part `ll` of the logarithm, as `ρ·sh`.
-/
module

public import Mathri.Pow.F64.CR.FastPow
public import Mathri.F64.TwoProd
import Mathri.Pow.F64.CR.FastPoly
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.SpecN
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Rootn.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddIn ddTabOK rOf In)

set_option exponentiation.threshold 2000

private theorem c1_val : Fin64 (d64 wC1h) ∧ val (d64 wC1h) = 3248660424278399 / 2251799813685248 := by
  have := of_decodes (w := wC1h) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `sh` against `s0 + log2(1 + r)`. -/
private theorem sh_near {r s0 : Binary64} (fr : Fin64 r) (fs : Fin64 s0) (hr : |val r| ≤ 3 / 1024)
    (hs : |val s0| ≤ 1100) : Fin64 (fsSh r s0) ∧
      |val (fsSh r s0) - (val s0 + Real.logb 2 (1 + val r))| ≤
        73 / 100 * val r ^ 2 + 1 / 2 ^ 51 * |val r| + 1 / 2 ^ 53 * |val s0| + 1 / 2 ^ 198 := by
  have hP := fQ_spec hr
  have hN := abs_le_of_sub (fQ_near hr)
  have hC := C1_spec
  have sq0 := sq_nonneg (val r)
  have r0 := abs_nonneg (val r)
  obtain ⟨f1, e1, -⟩ := rn_mul fr c1_val.1 hr (B := 2) (by rw [c1_val.2, abs_of_pos (by norm_num)]; norm_num)
    (by norm_num)
  have e1 := weaken_η e1
  rw [c1_val.2] at e1
  have m1 : |val r * (3248660424278399 / 2251799813685248)| ≤ 3 / 2 * |val r| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2251799813685248), mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) r0
  have b1 := abs_le_of_sub e1
  obtain ⟨f2, e2, -⟩ := rn_add fs f1 hs (B := 1) (by linarith only [b1, m1, hr]) (by norm_num)
  have e2 := weaken_η e2
  refine ⟨f2, ?_⟩
  have q1 : |val r ^ 2 * fQ (val r)| ≤ 7228 / 10000 * val r ^ 2 := by
    rw [abs_mul, abs_of_nonneg sq0, mul_comm]
    refine mul_le_mul_of_nonneg_right (hN.trans ?_) sq0
    rw [abs_of_neg (by norm_num)]; norm_num
  have c1 : |3248660424278399 / 2251799813685248 - 1 / Real.log 2| ≤ 1 / 2 ^ 55 := by
    have := abs_sub ((3248660424278399 / 2251799813685248 +
      1651415998432073 / 81129638414606681695789005144064 : ℝ) - 1 / Real.log 2)
      (1651415998432073 / 81129638414606681695789005144064)
    rw [show (3248660424278399 / 2251799813685248 + 1651415998432073 / 81129638414606681695789005144064 : ℝ) -
      1 / Real.log 2 - 1651415998432073 / 81129638414606681695789005144064 =
      3248660424278399 / 2251799813685248 - 1 / Real.log 2 by ring,
      abs_of_pos (by norm_num : (0 : ℝ) < 1651415998432073 / 81129638414606681695789005144064)] at this
    linarith only [this, hC]
  have c2 := pm (le_refl |val r|) c1
  have hd : |val s0 + val (r * d64 wC1h)| ≤ |val s0| + 2 * |val r| + 1 / 2 ^ 199 := by
    have := abs_add_le (val s0) (val (r * d64 wC1h)); linarith only [this, b1, m1, r0]
  have t1 := abs_add_le (val (s0 + r * d64 wC1h) - (val s0 + val (r * d64 wC1h)))
    (val (r * d64 wC1h) - val r * (3248660424278399 / 2251799813685248))
  have t2 := abs_add_le (val r * (3248660424278399 / 2251799813685248 - 1 / Real.log 2))
    ((val r / Real.log 2 + val r ^ 2 * fQ (val r) - Real.logb 2 (1 + val r)) - val r ^ 2 * fQ (val r))
  have t3 := abs_sub (val r / Real.log 2 + val r ^ 2 * fQ (val r) - Real.logb 2 (1 + val r))
    (val r ^ 2 * fQ (val r))
  have t4 := abs_add_le (val (s0 + r * d64 wC1h) - (val s0 + val (r * d64 wC1h)) +
      (val (r * d64 wC1h) - val r * (3248660424278399 / 2251799813685248)))
    (val r * (3248660424278399 / 2251799813685248 - 1 / Real.log 2) +
      ((val r / Real.log 2 + val r ^ 2 * fQ (val r) - Real.logb 2 (1 + val r)) - val r ^ 2 * fQ (val r)))
  rw [show val (s0 + r * d64 wC1h) - (val s0 + val (r * d64 wC1h)) +
      (val (r * d64 wC1h) - val r * (3248660424278399 / 2251799813685248)) +
    (val r * (3248660424278399 / 2251799813685248 - 1 / Real.log 2) +
      ((val r / Real.log 2 + val r ^ 2 * fQ (val r) - Real.logb 2 (1 + val r)) - val r ^ 2 * fQ (val r))) =
    val (fsSh r s0) - (val s0 + Real.logb 2 (1 + val r)) by unfold fsSh; ring] at t4
  linarith only [t1, t2, t3, t4, e1, e2, m1, hd, c2, hP, q1, sq0, r0]

/-- **The correction `ρ·sh` in `ll`.** -/
theorem inL_scale (nf : Bool) {X : ℝ} (hX : Real.logb 2 X ≠ 0) {r s0 l0 ρ : Binary64} (H : In X r s0 l0) (fρ : Fin64 ρ)
    (hρ : |val ρ| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 100) :
    InL (Real.logb 2 X * (1 + val ρ)) r s0 (ma nf ρ (fsSh r s0) l0) ∧
      |Real.logb 2 X| ≤ 1102 := by
  obtain ⟨fr, fs, ft, hr, gr, r0, cs⟩ := inL_of_in hX H
  have hr0 := abs_nonneg (val r)
  have sq0 := sq_nonneg (val r)
  have el := Mathri.Real.abs_logb2_one_add_le (hr.trans (by norm_num))
  have hs : |val s0| ≤ 1100 := by
    rcases cs with ⟨z, -⟩ | ⟨-, -, h, -⟩
    · rw [z, abs_zero]; norm_num
    · exact h
  obtain ⟨fh, eh⟩ := sh_near fr fs hr hs
  set ℓ := Real.logb 2 (1 + val r)
  have sq1 : val r ^ 2 ≤ 3 / 1024 * |val r| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hr hr0
  have bh := abs_le_of_sub eh
  have bs := abs_add_le (val s0) ℓ
  have hl0 : |val l0| ≤ 1 := by
    rcases cs with ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩
    · linarith only [h, hr]
    · exact h.trans (by norm_num)
  obtain ⟨fl, el1⟩ := ma_err nf fρ fh ft (B := 1102) (hρ.trans (by norm_num : _ ≤ (1 : ℝ)))
    (by linarith only [bh, bs, hs, el, hr, sq1]) hl0 (by norm_num)
  have xl := xtr_le nf (le_refl |val ρ * val (fsSh r s0)|)
  have p1 := pm hρ (le_refl |val (fsSh r s0)|)
  have a1 := abs_add_le (val ρ * val (fsSh r s0)) (val l0)
  -- the error against `L·(1 + ρ)`
  have key : ∀ L d : ℝ, |val s0 + val l0 + ℓ - L| ≤ d →
      |val s0 + val (ma nf ρ (fsSh r s0) l0) + ℓ - L * (1 + val ρ)| ≤
        d + (1 / 9007199254740992 * |val ρ * val (fsSh r s0) + val l0| + 1002 / 1000 / 9007199254740992 * |val ρ * val (fsSh r s0)| + 1 / 2 ^ 200) +
          (1 / 2 ^ 53 + 1 / 2 ^ 100) * (|val (fsSh r s0) - (val s0 + ℓ)| + |val l0| + d) := by
    intro L d hd
    have b1 : |val (fsSh r s0) - L| ≤ |val (fsSh r s0) - (val s0 + ℓ)| + |val l0| + d := by
      have t1 := abs_add_le (val (fsSh r s0) - (val s0 + ℓ) - val l0) (val s0 + val l0 + ℓ - L)
      have t2 := abs_sub (val (fsSh r s0) - (val s0 + ℓ)) (val l0)
      rw [show val (fsSh r s0) - (val s0 + ℓ) - val l0 + (val s0 + val l0 + ℓ - L) =
        val (fsSh r s0) - L by ring] at t1
      linarith only [t1, t2, hd]
    have b2 := pm hρ b1
    have t1 := abs_add_le (val s0 + val l0 + ℓ - L)
      ((val (ma nf ρ (fsSh r s0) l0) - (val ρ * val (fsSh r s0) + val l0)) +
        val ρ * (val (fsSh r s0) - L))
    have t2 := abs_add_le (val (ma nf ρ (fsSh r s0) l0) - (val ρ * val (fsSh r s0) + val l0))
      (val ρ * (val (fsSh r s0) - L))
    rw [show val s0 + val l0 + ℓ - L + ((val (ma nf ρ (fsSh r s0) l0) -
      (val ρ * val (fsSh r s0) + val l0)) + val ρ * (val (fsSh r s0) - L)) =
      val s0 + val (ma nf ρ (fsSh r s0) l0) + ℓ - L * (1 + val ρ) by ring] at t1
    linarith only [t1, t2, b2, hd, el1, xl, abs_nonneg (val ρ * val (fsSh r s0))]
  rcases H.cs with ⟨z1, z2, e⟩ | ⟨gs, b1, b2, b3, b4, -⟩
  · have rne : val r ≠ 0 := fun h => hX (by rw [e, h, add_zero, Real.logb_one])
    have rg := r0.resolve_left rne
    have k := key (Real.logb 2 X) 0 (by
      rw [z1, z2, e, zero_add, zero_add, sub_self, abs_zero])
    simp only [z1, z2, add_zero, abs_zero, zero_add] at k
    rw [z1, abs_zero, zero_add] at bh eh
    rw [z2, add_zero] at el1
    have ea := abs_le_of_sub el1
    refine ⟨⟨fr, fs, fl, hr, gr, r0, .inl ⟨z1, rne, ?_, ?_⟩⟩, ?_⟩
    · linarith only [ea, xl, p1, bh, el, sq1, rg]
    · linarith only [k, p1, bh, el, sq1, rg, eh, sq0]
    · rw [e]; linarith only [el, hr]
  · have k := key (Real.logb 2 X) (1 / 2 ^ 94) b4
    have ea := abs_le_of_sub el1
    refine ⟨⟨fr, fs, fl, hr, gr, r0, .inr ⟨gs, b1, b2, ?_, ?_⟩⟩, ?_⟩
    · linarith only [ea, xl, p1, a1, bh, bs, hs, el, hr, sq1, b3]
    · linarith only [k, p1, a1, bh, bs, hs, el, hr, sq1, b3, eh, sq0]
    · have := abs_sub (val s0 + val l0 + ℓ) (val s0 + val l0 + ℓ - Real.logb 2 X)
      rw [sub_sub_cancel] at this
      have t := abs_add_le (val s0 + val l0) ℓ
      have t' := abs_add_le (val s0) (val l0)
      linarith only [this, t, t', b2, b3, b4, el, hr]

/-- `ρ = 1 - n·y`, by FMA or by Dekker's product. -/
def rhoF (nf : Bool) (n y : Binary64) : Binary64 := match nf with
  | false => ExecFloat.Binary.fma (-n) y (d64 0x3ff0000000000000)
  | true => (d64 0x3ff0000000000000 - n * y) - dkP n y (n * y)

/-- On `[y, n, …]`. -/
def rhoIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 := match nf with
  | false => .fma64 (.neg64 (v# 1)) (v# 0) (.f64 0x3ff0000000000000)
  | true => .let_ "p" (.mul64 (v# 1) (v# 0))
      (.sub64 (.sub64 (.f64 0x3ff0000000000000) (v# 0)) (dkPCall (v# 2) (v# 1) (v# 0)))

theorem rhoIR_eval (nf : Bool) {pool : Nat → Binary32} {Γ : List Ty} (n y : Binary64) (ρ : Env Γ) :
    (rhoIR nf).evalP pool (.cons y (.cons n ρ)) = rhoF nf n y := by
  cases nf
  · rfl
  · simp only [rhoIR, Exp.evalP, Env.get, dkPCall_eval]; rfl

private theorem rho_spec (nf : Bool) {n y : Binary64} (fn : Fin64 n) (fy : Fin64 y) (n2 : |val n| ≤ 2 ^ 53)
    (y2 : |val y| ≤ 2) (r1 : |1 - val n * val y| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 147) :
    Fin64 (rhoF nf n y) ∧ |val (rhoF nf n y) - (1 - val n * val y)| ≤
      1 / 9007199254740992 * |1 - val n * val y| + 1 / 2 ^ 198 := by
  have h1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  cases nf
  · obtain ⟨fρ, eρ, -⟩ := rn_fma (neg_fin fn) fy h1.1 (A := 2 ^ 53) (B := 2) (C := 1)
      (by rw [val_neg fn, abs_neg]; exact n2) y2 (by rw [h1.2, abs_one]) (by norm_num)
    have eρ := weaken_η eρ
    rw [val_neg fn, h1.2, show -val n * val y + 1 = 1 - val n * val y by ring] at eρ
    exact ⟨fρ, eρ.trans (add_le_add le_rfl (by norm_num))⟩
  · obtain ⟨g1, g2⟩ := abs_le.1 r1
    obtain ⟨fp, fe, ee⟩ := dkP_near fn fy (n2.trans (by norm_num)) (y2.trans (by norm_num))
      (show |val n * val y| ≤ 2 ^ (11 : ℤ) by rw [abs_le]; constructor <;> norm_num <;> linarith only [g1, g2])
    have vp := mul_val fp
    -- `1 - 2^-53` and `1 + 2^-51` are binary64
    have o : ∀ m : ℤ, |m| < 2 ^ 53 → OnGrid ((m : ℝ) * 2 ^ (-53 : ℤ)) := fun m h => onGrid_of_int m (-53) h (by norm_num)
    have z : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    have ep := weaken_η (roundAt_err (val n * val y))
    rw [← vp] at ep
    have np : |val n * val y| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [g1, g2]
    have d1 : |1 - val (n * y)| ≤ 1 / 2 ^ 51 := by
      have := abs_sub (1 - val n * val y) (val (n * y) - val n * val y)
      rw [sub_sub_sub_cancel_right] at this
      linarith only [this, ep, r1, np]
    obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fp) (-1) (by
      rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
      refine le_trans ?_ (le_abs_self _); linarith only [(abs_le.1 d1).2])
    rw [show (-1 : ℤ) - 52 = -53 by norm_num] at hk
    have e1 : 1 - val (n * y) = ((2 ^ 53 - k : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by rw [hk, z]; push_cast; ring
    have hb : |2 ^ 53 - k| < 2 ^ 53 := by
      rw [e1, abs_mul, abs_of_pos (two_zpow_pos _), z, ← Int.cast_abs, mul_one_div,
        div_le_iff₀ (by positivity)] at d1
      have : ((|2 ^ 53 - k| : ℤ) : ℝ) < 2 ^ 53 := d1.trans_lt (by norm_num)
      exact_mod_cast this
    have fd := sub_fin h1.1 fp (by rw [h1.2]; exact d1.trans (by norm_num))
    have vd := sub_exact fd (by rw [h1.2, e1]; exact o _ hb)
    rw [h1.2] at vd
    have w : |val (dkP n y (n * y))| ≤ 1 / 2 ^ 51 := by
      have := abs_le_of_sub ee
      rw [abs_sub_comm] at ep
      linarith only [this, ep, np]
    obtain ⟨fr, er, -⟩ := rn_sub (A := 1 / 2 ^ 51) fd fe (by rw [vd]; exact d1) w (by norm_num)
    have er := weaken_η er
    rw [vd] at er
    refine ⟨fr, ?_⟩
    change |val (d64 0x3ff0000000000000 - n * y - dkP n y (n * y)) - _| ≤ _
    have t1 := abs_sub (val (d64 0x3ff0000000000000 - n * y - dkP n y (n * y)) - (1 - val (n * y) - val (dkP n y (n * y))))
      (val (dkP n y (n * y)) - (val n * val y - val (n * y)))
    have t2 := abs_sub (1 - val n * val y) (val (dkP n y (n * y)) - (val n * val y - val (n * y)))
    rw [show val (d64 0x3ff0000000000000 - n * y - dkP n y (n * y)) - (1 - val (n * y) - val (dkP n y (n * y))) -
      (val (dkP n y (n * y)) - (val n * val y - val (n * y))) =
      val (d64 0x3ff0000000000000 - n * y - dkP n y (n * y)) - (1 - val n * val y) by ring] at t1
    rw [show 1 - val n * val y - (val (dkP n y (n * y)) - (val n * val y - val (n * y))) =
      1 - val (n * y) - val (dkP n y (n * y)) by ring] at t2
    linarith only [t1, t2, er, ee]

/-- **The reciprocal**: `1/n` is `y·(1 + ρ)` but for `2^-104/|n|`. -/
theorem recip (nf : Bool) {n : Binary64} (fn : Fin64 n) (n1 : 1 ≤ |val n|) (n2 : |val n| ≤ 2 ^ 53) :
    let y := d64 0x3ff0000000000000 / n
    let ρ := rhoF nf n y
    Fin64 y ∧ Fin64 ρ ∧ 1 / 2 ^ 70 ≤ |val y| ∧ |val y| ≤ 2 ^ 64 ∧ |val ρ| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 100 ∧
      |1 / val n - val y * (1 + val ρ)| ≤ 1 / 2 ^ 104 := by
  intro y ρ
  have h1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have n0 : val n ≠ 0 := fun h => by rw [h, abs_zero] at n1; norm_num at n1
  have hp : 0 < |val n| := by linarith only [n1]
  have i1 : |1 / val n| ≤ 1 := by rw [abs_div, abs_one]; exact (div_le_one hp).2 n1
  have i2 : 1 / 2 ^ 53 ≤ |1 / val n| := by
    rw [abs_div, abs_one]; exact div_le_div_of_nonneg_left (by norm_num) hp n2
  have fy : Fin64 y := div_fin h1.1 fn n0 (by rw [h1.2]; exact i1.trans (by norm_num))
  have ey := roundAt_err (val (d64 0x3ff0000000000000) / val n)
  rw [← div_val fn fy, h1.2] at ey
  have ey := weaken_η ey
  change |val y - 1 / val n| ≤ _ at ey
  have y1 := abs_le_of_sub ey
  have y2 := abs_sub_abs_le_abs_sub (1 / val n) (val y)
  rw [abs_sub_comm] at y2
  -- `1 - n·y`
  have r1 : |1 - val n * val y| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 147 := by
    have m := mul_le_mul_of_nonneg_left ey hp.le
    rw [← abs_mul, mul_add, mul_left_comm, ← abs_mul, mul_one_div_cancel n0, abs_one] at m
    rw [show 1 - val n * val y = -(val n * (val y - 1 / val n)) by field_simp; ring, abs_neg]
    have := mul_le_mul_of_nonneg_right n2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
    norm_num at m this ⊢
    linarith only [m, this]
  obtain ⟨fρ, eρ⟩ := rho_spec nf fn fy n2 (by linarith only [y1, i1]) r1
  change Fin64 ρ at fρ
  change |val ρ - _| ≤ _ at eρ
  have bρ := abs_le_of_sub eρ
  refine ⟨fy, fρ, by linarith only [y2, ey, i1, i2], by linarith only [y1, i1], by linarith only [bρ, r1], ?_⟩
  have q1 : |(1 - val n * val y) * (1 / val n - val y)| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 147) * (1 / 2 ^ 53 + 1 / 2 ^ 200) :=
    pm r1 (by rw [abs_sub_comm]; linarith only [ey, i1])
  have q2 : |val y * (val ρ - (1 - val n * val y))| ≤ (1 + 1 / 2 ^ 52) * (1 / 2 ^ 106 + 1 / 2 ^ 190) :=
    pm (by linarith only [y1, i1]) (by linarith only [eρ, r1])
  have t := abs_sub ((1 - val n * val y) * (1 / val n - val y)) (val y * (val ρ - (1 - val n * val y)))
  rw [show (1 - val n * val y) * (1 / val n - val y) - val y * (val ρ - (1 - val n * val y)) =
    1 / val n - val y * (1 + val ρ) by field_simp; ring] at t
  refine t.trans ((add_le_add q1 q2).trans ?_)
  norm_num

/-- The reduction. -/
def rootnRed (T : List (BitVec 64)) (nf : Bool := false) : Red .u64 where
  g := pownG'
  red := .let_ "nd" (.cvt64 (v# 0))
    (.let_ "y" (.div64 (.f64 0x3ff0000000000000) (v# 0))
    (.note (.rem "rho = 1 - n*y, the error of y = 1/n, goes into the low part of log2 x") <|
     .let_ "rho" (rhoIR nf)
    (.let_ "" (v# 4)
    (ddInIR nf T (.tcons (v# 8) (.tcons (v# 2) (.tcons (v# 1)
      (.tcons (maIR nf (v# 7) (.add64 (v# 1) (.mul64 (v# 2) (.f64 wC1h))) (v# 0)) .tnil))))))))
  gF := rfl
  redF := by cases nf <;> rfl

theorem rootnRed_ok {T : List (BitVec 64)} (hT : ddTabOK T = true) (nf : Bool := false) :
    (rootnRed T nf).OK fun x n => 1 / (n.toInt : ℝ) * Real.logb 2 (val x) := by
  intro x n h
  obtain ⟨fn, hX, H, n1, n2, vn⟩ := pownG'_red hT h
  obtain ⟨fy, fρ, y1, y2, hρ, hr⟩ := recip nf fn n1 n2
  obtain ⟨HL, hL⟩ := inL_scale nf hX (H nf) fρ hρ
  unfold rootnRed
  simp only [Exp.evalP, Env.get, rhoIR_eval]
  rw [ddInIR_eval nf T x _ (f := fun r s0 ll => (d64 0x3ff0000000000000 / cvt64F n, r, s0,
    ma nf (rhoF nf (cvt64F n) (d64 0x3ff0000000000000 / cvt64F n)) (fsSh r s0) ll, ())) (fun _ _ _ _ _ _ => by
      simp only [maIR_eval, Exp.evalP, Env.get]; rfl)]
  refine ⟨_, HL, fy, y1, y2, ?_⟩
  rw [vn] at hr
  have := pm hr hL
  rw [show (1 / (n.toInt : ℝ) - val (d64 0x3ff0000000000000 / cvt64F n) *
      (1 + val (rhoF nf (cvt64F n) (d64 0x3ff0000000000000 / cvt64F n)))) * Real.logb 2 (val x) =
    1 / (n.toInt : ℝ) * Real.logb 2 (val x) - val (d64 0x3ff0000000000000 / cvt64F n) *
      (Real.logb 2 (val x) * (1 + val (rhoF nf (cvt64F n) (d64 0x3ff0000000000000 / cvt64F n)))) by ring] at this
  exact this.trans (by norm_num)

end Mathri.Rootn.F64
