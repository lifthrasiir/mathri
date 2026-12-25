/-
The `pN` tiers of the binary64 `exp10` (`Mathri.Exp.pnEFn` with `e` off): their reductions with FMA
(`pnT_lin`) and without (`pnTn_lin`), the fast path on `|x| < 304` (`pnTF_V`), and the promises, given a
faithful slow path (`pnT_p0`, `pnT_p1`, `pnT_p4`), as `exp`'s in `Mathri.Exp.F64.PnErr`. No axiom.
-/
module

public import Mathri.Exp.F64.P0.WindowFn
public import Mathri.Exp.F64.PnFn
public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.Exp10.Real
public import Mathri.Exp10.Spec
public import Mathri.Exp2.F64.PnErr
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp.F64.Red
import Mathri.Exp10.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (PnWords pnSF pnZF pnLF pnETQ pnEF pnEFn pnEFn_run pnEWFn pnEWFn_run wSH52 wSH52_spec stepRedN)

set_option exponentiation.threshold 2000

/-- `L2L10·C1`, the low part of the step in the linear term. -/
def wQLp10 : Nat := 0xbbcdc5b0a78f8364
/-- `log10 2/512` to 30 bits, and the rest. -/
def wPnL2H10 : Nat := 0x3f43441350800000
def wPnL2L10 : Nat := 0x3d4f79fef311f12b

/-- The words of a program of `exp10`. -/
def pnTV (f : Bool) (W : QuickWords) : PnWords :=
  match f with
  | true => ⟨W, wQInv10, wQL2H10, wQLp10⟩
  | false => ⟨W, wQInv10, wPnL2H10, wPnL2L10⟩

/-- The bound on the reduced argument. -/
def ρpT : ℚ := 293976 / 10 ^ 9
/-- The value of `C1`. -/
def c1T : ℚ := 2592480341699211 / 1125899906842624

private theorem le1023 {a : ℝ} (h : a ≤ 1) : a ≤ 2 ^ (1023 : ℤ) :=
  h.trans (one_le_zpow₀ (by norm_num) (by norm_num))

private theorem c1T_abs : |(c1T : ℝ)| ≤ 2302586 / 10 ^ 6 := by unfold c1T; norm_num [abs_le]

private theorem wQLp_val : Fin64 (d64 wQLp10) ∧
    val (d64 wQLp10) = -(2095034210181337 / 166153499473114484112975882535043072) := by
  have h := of_decodes (w := wQLp10) (q := -(2095034210181337 / 166153499473114484112975882535043072))
    (by decide +kernel)
  push_cast at h; exact h

/-- The low part of the linear term: `RN(-n·L' + b·tr)`. -/
private theorem pnT_low (tl : Bool) {m tr : Binary64} {n : ℤ} (fm : Fin64 m) (vm : val m = -n)
    (hn : |(n : ℝ)| ≤ 517201) (ftr : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    let a := if tl then ExecFloat.Binary.fma m (d64 wQLp10) tr else m * d64 wQLp10
    Fin64 a ∧ |val a| ≤ 1 / 2 ^ 46 ∧
      |val a - (n * (2095034210181337 / 166153499473114484112975882535043072) +
        (if tl then 1 else 0) * val tr)| ≤ 1 / 2 ^ 100 := by
  intro a
  obtain ⟨fp, vp⟩ := wQLp_val
  have h1 : |(n : ℝ) * (2095034210181337 / 166153499473114484112975882535043072)| ≤ 66 / 10 ^ 16 :=
    (pm hn (le_refl _)).trans (by norm_num [abs_of_pos])
  have e : val m * val (d64 wQLp10) =
      n * (2095034210181337 / 166153499473114484112975882535043072) := by rw [vm, vp]; ring
  cases tl
  · have hs : |val m * val (d64 wQLp10)| ≤ 1 / 2 ^ 47 := by rw [e]; exact h1.trans (by norm_num)
    have fa : Fin64 (m * d64 wQLp10) := mul_fin fm fp (le1023 (hs.trans (by norm_num)))
    have ea := rnd_lt 47 (by norm_num) hs
    rw [← mul_val fa] at ea
    refine ⟨fa, ?_, ?_⟩
    · change |val (m * d64 wQLp10)| ≤ _
      have := abs_le_of_sub ea; norm_num at this hs ⊢; linarith only [this, hs]
    · change |val (m * d64 wQLp10) - _| ≤ _
      rw [e] at ea
      rw [ite_eq_right (by simp), zero_mul, add_zero]; exact ea.trans (by norm_num)
  · have hs : |val m * val (d64 wQLp10) + val tr| ≤ 1 / 2 ^ 47 := by
      rw [e]; refine (abs_add_le _ _).trans ((add_le_add h1 htr).trans (by norm_num))
    have fa : Fin64 (ExecFloat.Binary.fma m (d64 wQLp10) tr) :=
      fma_fin fm fp ftr (le1023 (hs.trans (by norm_num)))
    have ea := rnd_lt 47 (by norm_num) hs
    rw [← fma_val fa] at ea
    refine ⟨fa, ?_, ?_⟩
    · change |val (ExecFloat.Binary.fma m (d64 wQLp10) tr)| ≤ _
      have := abs_le_of_sub ea; norm_num at this hs ⊢; linarith only [this, hs]
    · change |val (ExecFloat.Binary.fma m (d64 wQLp10) tr) - _| ≤ _
      rw [e] at ea
      rw [ite_eq_left rfl, one_mul]; exact ea.trans (by norm_num)

/-- **The reduction with FMA.** -/
theorem pnT_lin (tl : Bool) {W : QuickWords} {T : List (BitVec 64)} {c2 c3 c4 : ℚ}
    (hW : PnCoef W c1T c2 c3 c4)
    (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    let s := pnSF true (pnTV true W) x
    let k := s - d64 wSH52
    let z := pnZF true (pnTV true W) x k
    let tr := quickTrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
    Fin64 tr ∧ |val tr| ≤ 1 / 2 ^ 53 ∧
    PnLin (val x) (Real.log 2 / (512 * Real.log 10)) (ExecFloat.Binary.toNatBits s) z
      (pnLF true false tl (pnTV true W) k z tr) (c1T : ℝ) ρpT (29 / 10 ^ 16) (1 / 2 ^ 64 + 1 / 2 ^ 90)
      ((if tl then 1 else 0) * val tr) := by
  intro s k z tr
  obtain ⟨n, hn, ⟨fk, vk, fz, ez⟩, -, -, hz, hmod⟩ := quick10RedH hx hxa.le
  have hn' : |(n : ℝ)| ≤ 518400 := hn.trans (by norm_num)
  obtain ⟨ftr, htr⟩ := pnTr_le hT _ n hn' hmod
  obtain ⟨⟨f1, v1, -⟩, -⟩ := hW.vals
  obtain ⟨fa, ha, ea⟩ := pnT_low tl fk vk hn ftr htr
  set ζ := val x - n * (Real.log 2 / (512 * Real.log 10))
  have hze : |val z - ζ| ≤ 29 / 10 ^ 16 := by
    have h1 : |(n : ℝ) * -(7278894375042337 / 2 ^ 120)| ≤ 284 / 10 ^ 17 :=
      (pm hn (le_refl _)).trans (by rw [abs_neg]; norm_num [abs_of_pos])
    have h2 := abs_add_le (val z - ζ - (n : ℝ) * -(7278894375042337 / 2 ^ 120))
      ((n : ℝ) * -(7278894375042337 / 2 ^ 120))
    rw [sub_add_cancel] at h2
    exact h2.trans ((add_le_add ez h1).trans (by norm_num))
  refine ⟨ftr, htr, n, hn', ?_, fz, hze, ?_⟩
  · unfold ρpT; push_cast; exact hz
  set a := if tl then ExecFloat.Binary.fma (-k) (d64 wQLp10) tr else -k * d64 wQLp10
  have el : pnLF true false tl (pnTV true W) k z tr = ExecFloat.Binary.fma z (d64 W.wC1) a := by
    cases tl <;> rfl
  rw [el]
  have hza : |val z| ≤ 293977 / 10 ^ 9 := by have := abs_le_of_sub hze; linarith only [this, hz]
  have hs : |val z * val (d64 W.wC1) + val a| ≤ 1 / 2 ^ 10 := by
    rw [v1]
    exact (abs_add_le _ _).trans ((add_le_add (pm hza c1T_abs) ha).trans (by norm_num))
  have fl : Fin64 (ExecFloat.Binary.fma z (d64 W.wC1) a) := fma_fin fz f1 fa (le1023 (hs.trans (by norm_num)))
  have el := rnd_lt 10 (by norm_num) hs
  rw [← fma_val fl, v1] at el
  refine ⟨fl, ?_, hmod⟩
  replace ez : |val z - ζ - n * -(7278894375042337 / 2 ^ 120)| ≤ 1 / 2 ^ 98 := ez
  replace ea : |val a - (n * (2095034210181337 / 166153499473114484112975882535043072) +
      (if tl then (1 : ℝ) else 0) * val tr)| ≤ 1 / 2 ^ 100 := ea
  -- the constants cancel
  have hc : |(n : ℝ) * (-(7278894375042337 / 2 ^ 120) * c1T +
      2095034210181337 / 166153499473114484112975882535043072)| ≤ 1 / 2 ^ 99 := by
    refine (pm hn (B := 1 / 10 ^ 36) ?_).trans (by norm_num)
    unfold c1T; push_cast; norm_num [abs_le]
  have hθ := pm ez c1T_abs
  set R := (if tl then (1 : ℝ) else 0) * val tr
  rw [show val (ExecFloat.Binary.fma z (d64 W.wC1) a) - (c1T * ζ + R) =
    (val (ExecFloat.Binary.fma z (d64 W.wC1) a) - (val z * c1T + val a)) +
    (val a - (n * (2095034210181337 / 166153499473114484112975882535043072) + R)) +
    (val z - ζ - n * -(7278894375042337 / 2 ^ 120)) * c1T +
    n * (-(7278894375042337 / 2 ^ 120) * c1T +
      2095034210181337 / 166153499473114484112975882535043072) by ring]
  refine (abs_add4 _ _ _ _).trans ?_
  norm_num at el ea hθ hc ⊢
  linarith only [el, ea, hθ, hc]

private theorem wNL_red : Fin64 (d64 wPnL2H10) ∧ val (d64 wPnL2H10) = ((646456993 : ℕ) : ℝ) / 2 ^ 40 ∧
    Fin64 (d64 wPnL2L10) ∧
    val (d64 wPnL2L10) = 8859860184723755 / 39614081257132168796771975168 := by
  have h2 := of_decodes (w := wPnL2H10) (q := 646456993 / 1099511627776) (by decide +kernel)
  have h3 := of_decodes (w := wPnL2L10) (q := 8859860184723755 / 39614081257132168796771975168)
    (by decide +kernel)
  push_cast at h2 h3
  exact ⟨h2.1, by rw [h2.2]; norm_num, h3.1, h3.2⟩

/-- **The reduction without FMA.** -/
theorem pnTn_lin (tl : Bool) {W : QuickWords} {T : List (BitVec 64)} {c2 c3 c4 : ℚ}
    (hW : PnCoef W c1T c2 c3 c4)
    (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    let s := pnSF false (pnTV false W) x
    let k := s - d64 wSH52
    let z := pnZF false (pnTV false W) x k
    let tr := quickTrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
    Fin64 tr ∧ |val tr| ≤ 1 / 2 ^ 53 ∧
    PnLin (val x) (Real.log 2 / (512 * Real.log 10)) (ExecFloat.Binary.toNatBits s) z
      (pnLF false false tl (pnTV false W) k z tr) (c1T : ℝ) ρpT (1 / 2 ^ 65 + 1 / 2 ^ 73)
      (4 / 2 ^ 64) ((if tl then 1 else 0) * val tr) := by
  intro s k z tr
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨⟨f1, v1⟩, -, -⟩ := wQ10_red
  obtain ⟨f2, v2, f3, v3⟩ := wNL_red
  obtain ⟨hδ, hinv, hL0, hT0⟩ := step10 Mathri.Real.ln2_mem ln10_mem
  set Λ := Real.log 2 / (512 * Real.log 10) with hΛd
  have hΛ0 : 0 < Λ := by positivity
  obtain ⟨e1, e2⟩ := abs_le.1 hδ
  have hΛ1 : 58794920 / 10 ^ 11 ≤ Λ := by norm_num at e1 e2 ⊢; linarith only [e2]
  have hΛ2 : Λ ≤ 58794922 / 10 ^ 11 := by norm_num at e1 e2 ⊢; linarith only [e1]
  have hC : |val (d64 wQInv10)| ≤ 17009 / 10 := by rw [v1]; norm_num [abs_le]
  obtain ⟨n, hn, fr, hrz, hz, hmod⟩ := stepRedN (Λ := Λ) (N := 517201) (g := 11) hx f1 fS f2 f3 vS v2 v3
    (by norm_num) (by norm_num) (by norm_num) hΛ0
    (by norm_num at hΛ1 ⊢; linarith only [hΛ1]) (by norm_num at hΛ2 ⊢; linarith only [hΛ2])
    ((pm hxa.le hC).trans (by norm_num)) (by norm_num)
    (by
      rw [show val x * val (d64 wQInv10) - val x / Λ =
        val x * (7480317065143153 / 4398046511104 - 1 / Λ) by rw [v1]; ring]
      exact (pm hxa.le hinv).trans (by norm_num))
    (by rw [abs_of_pos (by positivity)]; norm_num)
    (by
      have : |((646456993 : ℕ) : ℝ) / 2 ^ 40 +
          8859860184723755 / 39614081257132168796771975168 - Λ| ≤ 1 / 2 ^ 118 + 53 / 10 ^ 31 := by
        rw [abs_le]; norm_num at e1 e2 ⊢; constructor <;> linarith only [e1, e2]
      refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num))
  have hn' : |(n : ℝ)| ≤ 518400 := hn.trans (by norm_num)
  have hz' : |val x - n * Λ| ≤ 293976 / 10 ^ 9 := by
    refine hz.trans ?_
    norm_num at hΛ2 ⊢; linarith only [hΛ2]
  obtain ⟨ftr, htr⟩ := pnTr_le hT _ n hn' hmod
  replace hrz : |val z - (val x - n * Λ)| ≤ 1 / 2 ^ 65 + 1 / 2 ^ 73 := hrz
  have hza : |val z| ≤ 293977 / 10 ^ 9 := by
    have := abs_le_of_sub hrz
    linarith only [this, hz', (by norm_num : (1 : ℝ) / 2 ^ 65 + 1 / 2 ^ 73 ≤ 1 / 10 ^ 15)]
  obtain ⟨fl, hl⟩ := pnLinF_spec false tl hW fr ftr htr
    ((mul_le_mul c1T_abs hza (abs_nonneg _) (by norm_num)).trans (by norm_num))
  refine ⟨ftr, htr, n, hn', ?_, fr, hrz, ?_⟩
  · unfold ρpT; push_cast; exact hz'
  have el : pnLF false false tl (pnTV false W) k z tr = pnLinF false tl W z tr := by cases tl <;> rfl
  rw [el]
  refine ⟨fl, ?_, hmod⟩
  have hθ := pm (le_trans c1T_abs (le_refl _)) hrz
  set R := (if tl then (1 : ℝ) else 0) * val tr
  rw [show val (pnLinF false tl W z tr) - (c1T * (val x - n * Λ) + R) =
    (val (pnLinF false tl W z tr) - (c1T * val z + R)) + c1T * (val z - (val x - n * Λ)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hl hθ).trans (by norm_num))

/-- **The kernel**, `B` the error of its polynomial. -/
theorem pnTTQ_ker (f tl : Bool) {d4 : Bool} {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ}
    (hI : PnInst d4 W T ln10Lo ln10Hi ρpT B c1T c2 c3 c4) (h2 : |c2| ≤ 266 / 100) (h3 : |c3| ≤ 21 / 10)
    (h4 : |c4| ≤ 13 / 10) {δ : ℝ} (hδ : 48 / 2 ^ 63 + (B : ℝ) ≤ δ / 2 ^ 63)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    PnKer (pnETQ f false tl d4 (pnTV f W) T x).1 (pnETQ f false tl d4 (pnTV f W) T x).2 ((10 : ℝ) ^ val x) δ
      (if tl then 1 else 0) := by
  have hb : (if tl then (1 : ℝ) else 0) = 0 ∨ (if tl then (1 : ℝ) else 0) = 1 := by cases tl <;> simp
  have g2 : |(c2 : ℝ)| ≤ 266 / 100 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have g3 : |(c3 : ℝ)| ≤ 21 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  have g4 : |((pnC4 d4 c4 : ℚ) : ℝ)| ≤ 13 / 10 := by
    unfold pnC4
    split_ifs
    · have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    · simp; norm_num
  have hK : ∀ e : ℝ, 0 ≤ e → e ≤ 29 / 10 ^ 16 → 2 * ((ρpT : ℝ) + e) * |(c2 : ℝ)| +
      3 * ((ρpT : ℝ) + e) ^ 2 * |(c3 : ℝ)| + 4 * ((ρpT : ℝ) + e) ^ 3 * |((pnC4 d4 c4 : ℚ) : ℝ)| ≤
        157 / 100000 := by
    intro e he0 he
    have hr : (ρpT : ℝ) + e ≤ 293977 / 10 ^ 9 := by unfold ρpT; push_cast; linarith only [he]
    have hr0 : 0 ≤ (ρpT : ℝ) + e := by unfold ρpT; push_cast; linarith only [he0]
    have m1 := mul_le_mul hr g2 (abs_nonneg _) (by norm_num)
    have m2 := mul_le_mul (pow_le_pow_left₀ hr0 hr 2) g3 (abs_nonneg _) (by norm_num)
    have m3 := mul_le_mul (pow_le_pow_left₀ hr0 hr 3) g4 (abs_nonneg _) (by norm_num)
    norm_num at m1 m2 m3 ⊢
    linarith only [m1, m2, m3]
  have hL : Real.log 10 ∈ Set.Icc (ln10Lo : ℝ) ln10Hi := ln10_mem
  have hΛ : Real.log 2 / (512 * Real.log 10) * Real.log 10 = Real.log 2 / 512 := by
    have := log10_pos; field_simp
  have hhi : (ln10Hi : ℝ) * ρpT ≤ 67691 / 10 ^ 8 := by unfold ln10Hi ρpT; norm_num
  have hc1 := c1T_abs
  have hρ : (ρpT : ℝ) = 293976 / 10 ^ 9 := by unfold ρpT; push_cast; rfl
  have hl : |(c1T : ℝ)| * ρpT ≤ 68 / 100000 := by
    rw [hρ]; exact (mul_le_mul_of_nonneg_right hc1 (by norm_num)).trans (by norm_num)
  rw [show (10 : ℝ) ^ val x = Real.exp (val x * Real.log 10) by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]]
  cases f
  · obtain ⟨-, htr, hlin⟩ := pnTn_lin tl hI.coef hI.tab hx hxa
    refine pnKer_lin false hI hL hΛ hlin hb htr hhi ?_ ?_
      (hK _ (by positivity) (by norm_num)) ?_
    · rw [hρ]; norm_num
    · norm_num at hl ⊢; linarith only [hl]
    · refine le_trans ?_ hδ; norm_num
  · obtain ⟨-, htr, hlin⟩ := pnT_lin tl hI.coef hI.tab hx hxa
    refine pnKer_lin true hI hL hΛ hlin hb htr hhi ?_ ?_
      (hK _ (by positivity) (by norm_num)) ?_
    · rw [hρ]; norm_num
    · norm_num at hl ⊢; linarith only [hl]
    · refine le_trans ?_ hδ; norm_num

/-- **The kernel without FMA**: its reduced argument is whole, and `δ` that much smaller. -/
theorem pnTTQ_kerN (tl : Bool) {d4 : Bool} {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ}
    (hI : PnInst d4 W T ln10Lo ln10Hi ρpT B c1T c2 c3 c4) (h2 : |c2| ≤ 266 / 100) (h3 : |c3| ≤ 21 / 10)
    (h4 : |c4| ≤ 13 / 10) {δ : ℝ} (hδ : 255 / 100 / 2 ^ 63 + (B : ℝ) ≤ δ / 2 ^ 63)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    PnKer (pnETQ false false tl d4 (pnTV false W) T x).1 (pnETQ false false tl d4 (pnTV false W) T x).2 ((10 : ℝ) ^ val x) δ
      (if tl then 1 else 0) := by
  have hb : (if tl then (1 : ℝ) else 0) = 0 ∨ (if tl then (1 : ℝ) else 0) = 1 := by cases tl <;> simp
  have g2 : |(c2 : ℝ)| ≤ 266 / 100 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have g3 : |(c3 : ℝ)| ≤ 21 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  have g4 : |((pnC4 d4 c4 : ℚ) : ℝ)| ≤ 13 / 10 := by
    unfold pnC4
    split_ifs
    · have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    · simp; norm_num
  have hK : ∀ e : ℝ, 0 ≤ e → e ≤ 29 / 10 ^ 16 → 2 * ((ρpT : ℝ) + e) * |(c2 : ℝ)| +
      3 * ((ρpT : ℝ) + e) ^ 2 * |(c3 : ℝ)| + 4 * ((ρpT : ℝ) + e) ^ 3 * |((pnC4 d4 c4 : ℚ) : ℝ)| ≤
        157 / 100000 := by
    intro e he0 he
    have hr : (ρpT : ℝ) + e ≤ 293977 / 10 ^ 9 := by unfold ρpT; push_cast; linarith only [he]
    have hr0 : 0 ≤ (ρpT : ℝ) + e := by unfold ρpT; push_cast; linarith only [he0]
    have m1 := mul_le_mul hr g2 (abs_nonneg _) (by norm_num)
    have m2 := mul_le_mul (pow_le_pow_left₀ hr0 hr 2) g3 (abs_nonneg _) (by norm_num)
    have m3 := mul_le_mul (pow_le_pow_left₀ hr0 hr 3) g4 (abs_nonneg _) (by norm_num)
    norm_num at m1 m2 m3 ⊢
    linarith only [m1, m2, m3]
  have hL : Real.log 10 ∈ Set.Icc (ln10Lo : ℝ) ln10Hi := ln10_mem
  have hΛ : Real.log 2 / (512 * Real.log 10) * Real.log 10 = Real.log 2 / 512 := by
    have := log10_pos; field_simp
  have hhi : (ln10Hi : ℝ) * ρpT ≤ 67691 / 10 ^ 8 := by unfold ln10Hi ρpT; norm_num
  have hc1 := c1T_abs
  have hρ : (ρpT : ℝ) = 293976 / 10 ^ 9 := by unfold ρpT; push_cast; rfl
  have hl : |(c1T : ℝ)| * ρpT ≤ 68 / 100000 := by
    rw [hρ]; exact (mul_le_mul_of_nonneg_right hc1 (by norm_num)).trans (by norm_num)
  rw [show (10 : ℝ) ^ val x = Real.exp (val x * Real.log 10) by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]]
  obtain ⟨-, htr, hlin⟩ := pnTn_lin tl hI.coef hI.tab hx hxa
  refine pnKer_lin false hI hL hΛ hlin hb htr hhi ?_ ?_
    (hK _ (by positivity) (by norm_num)) ?_
  · rw [hρ]; norm_num
  · norm_num at hl ⊢; linarith only [hl]
  · refine le_trans ?_ hδ; norm_num

/-- **The fast path**. -/
theorem pnTF_V (f tl : Bool) {d4 : Bool} {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ}
    (hI : PnInst d4 W T ln10Lo ln10Hi ρpT B c1T c2 c3 c4) (h2 : |c2| ≤ 266 / 100) (h3 : |c3| ≤ 21 / 10)
    (h4 : |c4| ≤ 13 / 10) {δ : ℝ} (hδ : 48 / 2 ^ 63 + (B : ℝ) ≤ δ / 2 ^ 63) (hδ' : δ ≤ 1000000)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    PnV (pnEF f false tl d4 (pnTV f W) T x) ((10 : ℝ) ^ val x) δ (if tl then 1 else 0) :=
  pnYF_V f (pnTTQ_ker f tl hI h2 h3 h4 hδ hx hxa) (by cases tl <;> simp) hδ'

/-! ## The whole functions -/

private theorem wordAbs_quick : wordAbs wPnHi10.toNat = 304 := by
  change wordAbs 0x4073000000000000 = 304
  unfold wordAbs; norm_num

/-- A fast path within `2^p` ulp on `|x| < 304`, `p ≥ 0`, and a faithful slow path. -/
theorem pnT_shell {fast : Binary64 → Binary64} {slow : Binary64 → Binary64} {p : ℕ}
    (hS : Exp10Spec64 slow 0)
    (hF : ∀ x : Binary64, Fin64 x → |val x| < 304 →
      Fin64 (fast x) ∧ |val (fast x) - (10 : ℝ) ^ val x| ≤ 2 ^ (p : ℤ) * ulp ((10 : ℝ) ^ val x)) :
    Exp10Spec64 (pnShellF wPnHi10 fast slow) p := by
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 304 ≤ |val x|) → pnShellF wPnHi10 fast slow x = slow x :=
    fun x hx => pnShell_slow (by decide) (by decide) wordAbs_quick _ _ hx
  obtain ⟨-, hA⟩ := log2_10_mem
  have hA0 : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases pnShell_or (by decide) (by decide) wordAbs_quick fast slow x with ⟨-, hxa, he⟩ | he
    · rw [he]; exact hF x hx hxa
    · rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx h1024
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge ((10 : ℝ) ^ val x))
      refine mul_le_mul_of_nonneg_right ?_ hu
      rw [zpow_zero, zpow_natCast]; exact one_le_pow₀ (by norm_num)
  · rw [hslow x (fun _ => le_abs.2 (.inl (by
      have := le_mul_log10_iff.1 h
      by_contra hc
      nlinarith only [this, hc, hA, hA0])))]; exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by
      have := mul_log10_le_iff.1 h
      by_contra hc
      nlinarith only [this, hc, hA, hA0])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

variable {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ} {slow : Fn1D}

/-- **`p0`**: the table's tail and degree 4, and `slow` for the tiny `x`. -/
theorem pnT_p0 (f : Bool) (hI : PnInst true W T ln10Lo ln10Hi ρpT B c1T c2 c3 c4) (h2 : |c2| ≤ 266 / 100)
    (h3 : |c3| ≤ 21 / 10) (h4 : |c4| ≤ 13 / 10) (hB : B ≤ 100 / 2 ^ 63) (hS : Exp10Spec64 slow.run 0)
    (name : String) :
    Exp10Spec64 (pnEWFn wPnHi10 f false (pnTV f W) T slow name).run 0 := by
  rw [show (pnEWFn wPnHi10 f false (pnTV f W) T slow name).run = _ from
    funext (pnEWFn_run _ f false _ (quickTab_spec hI.tab).1 slow name), pnShellWF_eq (by decide)]
  have hB' : (B : ℝ) ≤ 100 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  refine pnT_shell (p := 0) hS fun x hx hxa => ?_
  split_ifs
  · exact hS.1 x hx (by
        have hL : Real.log 10 ≤ 2303 / 1000 := by
          refine ln10_mem.2.trans ?_
          unfold ln10Hi; push_cast; norm_num
        have h2 := Real.log_two_gt_d9
        have h := mul_le_mul_of_nonneg_right (abs_lt.1 hxa).2.le log10_pos.le
        linarith only [h, hL, h2])
  · exact pnEnd_p0 (δ := 240)
      (pnTF_V f true hI h2 h3 h4 (by linarith only [hB']) (by norm_num) hx hxa) (by norm_num)

/-- **`p1`**: degree 4 without the tail. -/
theorem pnT_p1 (f : Bool) (hI : PnInst true W T ln10Lo ln10Hi ρpT B c1T c2 c3 c4) (h2 : |c2| ≤ 266 / 100)
    (h3 : |c3| ≤ 21 / 10) (h4 : |c4| ≤ 13 / 10) (hB : B ≤ 100 / 2 ^ 63) (hS : Exp10Spec64 slow.run 0)
    (name : String) :
    Exp10Spec64 (pnEFn wPnHi10 f false false true (pnTV f W) T slow name).run 1 := by
  rw [show (pnEFn wPnHi10 f false false true (pnTV f W) T slow name).run = _ from
    funext (pnEFn_run _ f false false true _ (quickTab_spec hI.tab).1 slow name)]
  have hB' : (B : ℝ) ≤ 100 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  exact pnT_shell (p := 1) hS fun x hx hxa => pnEnd_p1 (δ := 240)
    (pnTF_V f false hI h2 h3 h4 (by linarith only [hB']) (by norm_num) hx hxa) (by norm_num)

/-- **`p4`**: degree 3 without the tail. -/
theorem pnT_p4 (f : Bool) (hI : PnInst false W T ln10Lo ln10Hi ρpT B c1T c2 c3 c4) (h2 : |c2| ≤ 266 / 100)
    (h3 : |c3| ≤ 21 / 10) (h4 : |c4| ≤ 13 / 10) (hB : B ≤ 14000 / 2 ^ 63) (hS : Exp10Spec64 slow.run 0)
    (name : String) :
    Exp10Spec64 (pnEFn wPnHi10 f false false false (pnTV f W) T slow name).run 4 := by
  rw [show (pnEFn wPnHi10 f false false false (pnTV f W) T slow name).run = _ from
    funext (pnEFn_run _ f false false false _ (quickTab_spec hI.tab).1 slow name)]
  have hB' : (B : ℝ) ≤ 14000 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  exact pnT_shell (p := 4) hS fun x hx hxa => pnEnd_pN (δ := 14200)
    (pnTF_V f false hI h2 h3 h4 (by linarith only [hB']) (by norm_num) hx hxa) (by norm_num)
    (by norm_num) (by norm_num)

end Mathri.Exp10
