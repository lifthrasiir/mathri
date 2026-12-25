/-
The accurate path of the binary32 `atan2pi` programs: the word program of `atan2f`
(`Mathri.Atan2.gAtan2fG`) computes `V ≈ G·2^190` for the magnitude `G` of `atan2(y, x)`; its output
here multiplies by `P = ⌊2^349/PI2⌋ ≈ 2^160/π` (`PI2 ≈ (π/2)·2^190`) and keeps
`W = max(⌊V·P/2^160⌋, 2^130) ≈ (G/π)·2^190` (`outPiG`), within `2^-128` (relative) of it
(`a2pW_spec`), before the binary32 output of `atan2f` (to nearest, `atan2pif_accurate`, or
truncated, `atan2pif_accurate_t`).

`a2pV_spec` is `Mathri.Atan2.a2fV_spec` down to `Q = a/b ≥ 2^-48` for `x > 0`, `|y| ≤ |x|`, where
`V = θ` alone.
-/
module

public import Mathri.Atan2.F32.CR.AccSpec
public import Mathri.Atan2.F32.CR.AccOut
public import Mathri.Atan2.F32.IN.Lin
public import Mathri.Atan2.F32.IN.AccOut
import Mathri.Atan.F64.CR.AccSpecSin
import Mathri.Atan.F64.CR.LinPre
import Mathri.IR.LinInline

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.Atan (ArcAccData ArcAccInst ArcLinOK aF arcTheta arc_theta_gen)
open Mathri.Atan2 (a2fV A2Pre a2fG a2X a2Y a2fAccIRG a2fAccIRG_eval outRN outT outT_spec
  arcOut32 arcOut32_lt arcOut32T arcOut32T_spec gArcOut32_spec)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

variable {Γ₀ : List Ty}

/-! ## The output -/

/-- `P = ⌊2^349/PI2⌋ ≈ 2^160/π`. -/
def a2pP (D : ArcAccData) : ℕ := 2 ^ 349 / D.PI2

/-- `W = max(⌊V·P/2^160⌋, 2^130)`. -/
def a2pW (D : ArcAccData) (V : ℕ) : ℕ := max (V * a2pP D / 2 ^ 160) (2 ^ 130)

/-- The output `o` on `W`, from the limbs of `V`. -/
def outPiG (D : ArcAccData) (o : ℕ × ℕ × ℕ → List ℕ → Gen ℕ) (c : ℕ × ℕ × ℕ) (V : List ℕ) :
    Gen ℕ := do
  let P ⇐ Gen.noted "W = max(floor(V * P / 2^160), 2^130) with P = floor(2^349 / PI2) ~ 2^160/pi"
    (constLimbs (a2pP D) 5)
  let W ⇐ gMulShr c V P 5 0 6
  let L ⇐ Gen.noted "Clamp W from below at 2^130." (constLimbs (2 ^ 130) 6)
  let d ⇐ gSubSat c W L
  let W' ⇐ gAdd c d L
  o c (W'.take 6)

theorem a2pW_lo (D : ArcAccData) (V : ℕ) : 2 ^ 130 ≤ a2pW D V := le_max_right _ _

theorem a2pW_hi {D : ArcAccData} (hP : a2pP D < 2 ^ 159) {V : ℕ} (hV : V < 2 ^ 192) :
    a2pW D V < 2 ^ 192 := by
  unfold a2pW
  have : V * a2pP D < 2 ^ 192 * 2 ^ 160 := by
    calc V * a2pP D < 2 ^ 192 * 2 ^ 159 :=
          Nat.mul_lt_mul_of_lt_of_lt hV hP
      _ ≤ 2 ^ 192 * 2 ^ 160 := by norm_num
  have h := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2 ^ 160)).2 this
  exact max_lt h (by norm_num)

/-- **The output as a word program.** -/
theorem outPiG_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hP : a2pP D < 2 ^ 159)
    {o : ℕ × ℕ × ℕ → List ℕ → Gen ℕ} {F : ℕ → ℕ}
    (ho : ∀ (c : ℕ × ℕ × ℕ) (W : List ℕ) (Wv : ℕ), 2 ^ 130 ≤ Wv → Wv < 2 ^ 192 →
      Spec ρ₀ (o c W) (fun vs => Cst vs c ∧ LV vs W 6 Wv) (fun r vs => Has vs r (ow (F Wv))))
    (c : ℕ × ℕ × ℕ) (V : List ℕ) (Vv : ℕ) (hhi : Vv < 2 ^ 192) :
    Spec ρ₀ (outPiG D o c V) (fun vs => Cst vs c ∧ LV vs V 6 Vv)
      (fun r vs => Has vs r (ow (F (a2pW D Vv)))) := by
  unfold outPiG
  have hW := a2pW_hi hP hhi
  refine Spec.start fun vs0 ⟨hc, hV⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := a2pP D) (n := 5) (lt_trans hP (by norm_num)))
    (fun _ _ => trivial) fun P vs1 e1 hPl => ?_
  have hb : Vv * a2pP D / 2 ^ (32 * 5 + 0) < 2 ^ (32 * 6) := by
    have := (lt_of_le_of_lt (le_max_left _ _) hW : Vv * a2pP D / 2 ^ 160 < 2 ^ 192)
    simpa using this
  refine Spec.gen_step (gMulShr_spec ρ₀ (na := 6) (nb := 5) (by norm_num) 5 (r := 0) (by norm_num) 6 hb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono (by ext_tac), hPl.mono hv⟩) fun W vs2 e2 hW2 => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 130) (n := 6) (by norm_num))
    (fun _ _ => trivial) fun L vs3 e3 hL => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hW2.mono (by ext_tac), hL.mono hv⟩) fun d vs4 e4 hd => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hd.mono hv, hL.mono (by ext_tac)⟩) fun W' vs5 e5 hW' => ?_
  have e : Vv * a2pP D / 2 ^ (32 * 5 + 0) - 2 ^ 130 + 2 ^ 130 = a2pW D Vv := by
    unfold a2pW; norm_num; omega
  rw [e] at hW'
  have h6 := hW'.take 6 (by norm_num) hW
  exact Spec.last (ho c _ _ (a2pW_lo D Vv) hW) (fun vs hv => ⟨hc.mono (by ext_tac), h6.mono hv⟩)
    fun _ _ _ h => h

/-- `P < 2^159`. -/
theorem a2pP_lt {D : ArcAccData} (hD : ArcAccInst D) : a2pP D < 2 ^ 159 := by
  have h := abs_le.1 (Mathri.Atan.arc_pi' hD).1
  have hpi := pi_gt_three
  have h1 : (2 : ℝ) ^ 190 < D.PI2 := by
    have : (2 : ℝ) ^ 190 + 2 < π / 2 * 2 ^ 190 := by nlinarith only [hpi]
    linarith only [h.1, this]
  have h2 : 2 ^ 190 < D.PI2 := by exact_mod_cast h1
  unfold a2pP
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  calc 2 ^ 349 = 2 ^ 159 * 2 ^ 190 := by norm_num
    _ < 2 ^ 159 * D.PI2 := Nat.mul_lt_mul_of_pos_left h2 (by norm_num)

/-- **The value of the output**: within `2^-128` (relative) of `(G/π)·2^190` when `V` is within
`2^-130` of `G·2^190`, `2^-50 ≤ G`. -/
theorem a2pW_spec {D : ArcAccData} (hD : ArcAccInst D) {V : ℕ} {G : ℝ} (hG0 : 1 / 2 ^ 50 ≤ G)
    (hV : |(V : ℝ) - G * 2 ^ 190| ≤ G * 2 ^ 190 / 2 ^ 130) :
    |(a2pW D V : ℝ) - G * (1 / π) * 2 ^ 190| ≤ G * (1 / π) * 2 ^ 190 / 2 ^ 128 := by
  have hpi := pi_gt_three
  have hpi4 := pi_lt_four
  set ip := 1 / π with hipd
  have hip : ip * π = 1 := by rw [hipd]; field_simp
  have hip1 : ip < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi
  have hip2 : 1 / 4 < ip := one_div_lt_one_div_of_lt (by positivity) hpi4
  have hPI := abs_le.1 (Mathri.Atan.arc_pi' hD).1
  have hPlt := a2pP_lt hD
  -- `P·PI2 ≤ 2^349 < (P + 1)·PI2`
  have hPI0 : 0 < D.PI2 := by
    have : (0 : ℝ) < D.PI2 := by
      have : (2 : ℝ) < π / 2 * 2 ^ 190 := by nlinarith only [hpi]
      linarith only [hPI.1, this]
    exact_mod_cast this
  have n1 : a2pP D * D.PI2 ≤ 2 ^ 349 := Nat.div_mul_le_self _ _
  have n2 : 2 ^ 349 < (a2pP D + 1) * D.PI2 := by
    unfold a2pP
    have := Nat.lt_mul_div_succ (2 ^ 349) hPI0
    linarith only [this]
  have r1 : (a2pP D : ℝ) * D.PI2 ≤ 2 ^ 349 := by exact_mod_cast n1
  have r2 : (2 : ℝ) ^ 349 < ((a2pP D : ℝ) + 1) * D.PI2 := by exact_mod_cast n2
  have rP : (a2pP D : ℝ) < 2 ^ 159 := by exact_mod_cast hPlt
  -- `W0 = ⌊V·P/2^160⌋`
  set W0 := V * a2pP D / 2 ^ 160 with hW0
  have m1 : W0 * 2 ^ 160 ≤ V * a2pP D := Nat.div_mul_le_self _ _
  have m2 : V * a2pP D < (W0 + 1) * 2 ^ 160 := by
    have := Nat.lt_mul_div_succ (V * a2pP D) (show 0 < 2 ^ 160 by norm_num)
    rw [← hW0] at this; rw [Nat.mul_comm (W0 + 1)]; exact this
  have s1 : (W0 : ℝ) * 2 ^ 160 ≤ V * (a2pP D : ℝ) := by exact_mod_cast m1
  have s2 : (V : ℝ) * (a2pP D : ℝ) < ((W0 : ℝ) + 1) * 2 ^ 160 := by exact_mod_cast m2
  set P := (a2pP D : ℝ) with hPd
  set Q := (D.PI2 : ℝ) with hQd
  have hP0 : 0 ≤ P := by rw [hPd]; positivity
  -- `|P·π - 2^160| ≤ 4`
  have c1 : P * π * 2 ^ 189 ≤ 2 ^ 349 + 2 * P := by nlinarith only [r1, hPI.1, hP0]
  have c2 : 2 ^ 349 ≤ (P + 1) * π * 2 ^ 189 + 2 * (P + 1) := by nlinarith only [r2, hPI.2, hP0]
  have hPpi1 : P * π ≤ 2 ^ 160 + 1 := by nlinarith only [c1, rP, hP0]
  have hpi315 := pi_lt_d2
  have hPpi2 : 2 ^ 160 - 4 ≤ P * π := by nlinarith only [c2, rP, hP0, hpi315]
  -- `|P - 2^160·ip| ≤ 4·ip`
  have hPa : P ≤ 2 ^ 160 * ip + 4 * ip := by
    have : P = P * π * ip := by rw [mul_assoc, mul_comm π ip, hip, mul_one]
    rw [this]; nlinarith only [hPpi1, hip2]
  have hPb : 2 ^ 160 * ip - 4 * ip ≤ P := by
    have : P = P * π * ip := by rw [mul_assoc, mul_comm π ip, hip, mul_one]
    rw [this]; nlinarith only [hPpi2, hip2]
  set A := G * ip * 2 ^ 190 with hAd
  have hA : 2 ^ 136 ≤ A := by
    rw [hAd]
    have : 1 / 2 ^ 50 * (1 / 4) * 2 ^ 190 ≤ G * ip * 2 ^ 190 := by
      have := mul_le_mul hG0 hip2.le (by norm_num) (by linarith only [hG0])
      nlinarith only [this]
    linarith only [this, show (2 : ℝ) ^ 136 ≤ 1 / 2 ^ 50 * (1 / 4) * 2 ^ 190 by norm_num]
  have hV' := abs_le.1 hV
  have hV0 : 0 ≤ (V : ℝ) := by positivity
  have hG : 0 < G := lt_of_lt_of_le (by norm_num) hG0
  -- `|V·P/2^160 - A| ≤ A·(2^-130 + 2^-157)`
  have e1 : V * P - A * 2 ^ 160 = (V - G * 2 ^ 190) * P + G * 2 ^ 190 * (P - 2 ^ 160 * ip) := by
    rw [hAd]; ring
  have t1 : |((V : ℝ) - G * 2 ^ 190) * P| ≤ G * 2 ^ 190 / 2 ^ 130 * (2 ^ 160 * ip + 4 * ip) := by
    rw [abs_mul, abs_of_nonneg hP0]
    exact mul_le_mul hV hPa hP0 (by positivity)
  have t2 : |G * 2 ^ 190 * (P - 2 ^ 160 * ip)| ≤ G * 2 ^ 190 * (4 * ip) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith only [hPb], by linarith only [hPa]⟩)
      (by positivity)
  have t3 : |V * P - A * 2 ^ 160| ≤ A * 2 ^ 160 * (1 / 2 ^ 130 + 1 / 2 ^ 157) := by
    rw [e1]
    have hGi : 0 ≤ G * ip := by positivity
    have : G * 2 ^ 190 / 2 ^ 130 * (2 ^ 160 * ip + 4 * ip) + G * 2 ^ 190 * (4 * ip) ≤
        A * 2 ^ 160 * (1 / 2 ^ 130 + 1 / 2 ^ 157) := by
      calc G * 2 ^ 190 / 2 ^ 130 * (2 ^ 160 * ip + 4 * ip) + G * 2 ^ 190 * (4 * ip)
          = G * ip * (2 ^ 190 / 2 ^ 130 * 2 ^ 160 + 2 ^ 190 / 2 ^ 130 * 4 + 2 ^ 190 * 4) := by ring
        _ ≤ G * ip * (2 ^ 190 * 2 ^ 160 * (1 / 2 ^ 130 + 1 / 2 ^ 157)) :=
          mul_le_mul_of_nonneg_left (by norm_num) hGi
        _ = A * 2 ^ 160 * (1 / 2 ^ 130 + 1 / 2 ^ 157) := by rw [hAd]; ring
    exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans this)
  have t3' := abs_le.1 t3
  -- `|W0 - A| ≤ A/2^128`, and `W0 > 2^130`
  have hW1 : (W0 : ℝ) ≤ A + A * (1 / 2 ^ 130 + 1 / 2 ^ 157) := by
    have : (W0 : ℝ) * 2 ^ 160 ≤ (A + A * (1 / 2 ^ 130 + 1 / 2 ^ 157)) * 2 ^ 160 := by
      nlinarith only [s1, t3'.2]
    exact le_of_mul_le_mul_right this (by norm_num)
  have hW2 : A - A * (1 / 2 ^ 130 + 1 / 2 ^ 157) - 1 ≤ (W0 : ℝ) := by
    have : (A - A * (1 / 2 ^ 130 + 1 / 2 ^ 157) - 1) * 2 ^ 160 < (W0 : ℝ) * 2 ^ 160 := by
      nlinarith only [s2, t3'.1]
    exact (lt_of_mul_lt_mul_right this (by norm_num)).le
  have hWm : a2pW D V = W0 := by
    unfold a2pW
    have : (2 : ℝ) ^ 130 ≤ W0 := by nlinarith only [hW2, hA]
    have : 2 ^ 130 ≤ W0 := by exact_mod_cast this
    exact max_eq_left this
  rw [hWm, abs_le]
  constructor <;> nlinarith only [hW1, hW2, hA]

/-! ## The value `V` -/

/-- **The value of the accurate path**, as `Mathri.Atan2.a2fV_spec` with `Q ≥ 2^-48` for `x > 0`,
`|y| ≤ |x|`. -/
theorem a2pV_spec {D : ArcAccData} (hD : ArcAccInst D) {a b : Binary64} (haf : Fin64 a)
    (hbf : Fin64 b) (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a) (hab : val a ≤ val b)
    (hQ : 1 / 2 ^ 61 ≤ val a / val b) (xpos inv : Bool)
    (hQ48 : xpos = true → inv = false → 1 / 2 ^ 48 ≤ val a / val b) :
    A2Pre D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) (!xpos) inv ∧
      1 / 2 ^ 50 ≤ a2fG xpos inv (val a / val b) ∧ a2fG xpos inv (val a / val b) ≤ 39 / 10 ∧
      |(a2fV D (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) (!xpos) inv : ℝ) -
        a2fG xpos inv (val a / val b) * 2 ^ 190| ≤ a2fG xpos inv (val a / val b) * 2 ^ 190 / 2 ^ 130 := by
  by_cases hc : xpos = true ∧ inv = false
  · obtain ⟨rfl, rfl⟩ := hc
    have hQ48' := hQ48 rfl rfl
    obtain ⟨hle, hYX, hY192, hY0, hratio⟩ := Mathri.Atan2.a2_ratio haf hbf ha hab hQ
    set wa := ExecFloat.Binary.toNatBits a
    set wb := ExecFloat.Binary.toNatBits b
    set Q := val a / val b with hQd
    have hb0 : 0 < val b := lt_of_lt_of_le (zpow_pos (by norm_num) _) (ha.trans hab)
    have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
    have hQ1 : Q ≤ 1 := (div_le_one hb0).2 hab
    obtain ⟨hX1, hX2⟩ := Mathri.Atan2.a2X_bnd wb
    have hθ := arc_theta_gen hD hX1 hX2 hY0 hYX hratio hQ0 hQ1 (by rw [sub_self, abs_zero]; positivity)
    set φ := arctan Q with hφd
    have hφh := Mathri.Atan2.atan_half hQ0.le hQ1
    have hφ1 : φ ≤ π / 4 := Mathri.Real.arctan_le_pi_div_four hQ1
    have hpi4 := Real.pi_lt_d2
    have hφ49 : 1 / 2 ^ 49 ≤ φ := by linarith only [hφh, hQ48']
    have hG : a2fG true false Q = φ := rfl
    have hV : a2fV D wa wb (!true) false = arcTheta D (a2X wb) (a2Y wa wb) := rfl
    rw [hG, hV]
    have hb : |(arcTheta D (a2X wb) (a2Y wa wb) : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 130 := by
      refine hθ.trans ?_
      nlinarith only [hφ49]
    have hb' := abs_le.1 hb
    have hlo : 2 ^ 130 ≤ arcTheta D (a2X wb) (a2Y wa wb) := by
      have : (2 : ℝ) ^ 130 ≤ arcTheta D (a2X wb) (a2Y wa wb) := by nlinarith only [hb'.1, hφ49]
      exact_mod_cast this
    have hhi : arcTheta D (a2X wb) (a2Y wa wb) < 2 ^ 192 := by
      have : (arcTheta D (a2X wb) (a2Y wa wb) : ℝ) < 2 ^ 192 := by nlinarith only [hb'.2, hφ1, hpi4]
      exact_mod_cast this
    exact ⟨⟨hle, hYX, hY192, hlo, hhi⟩, le_trans (by norm_num) hφ49,
      by linarith only [hφ1, hpi4], hb⟩
  · exact Mathri.Atan2.a2fV_spec hD haf hbf ha hab hQ xpos inv
      (fun h1 h2 => absurd ⟨h1, h2⟩ hc)

/-! ## The accurate path as MathriIR -/

/-- **The accurate path to nearest**: on the words `wa`, `wb` and the bits `xneg`, `inv` on top of
the context, the word of `RN(W/2^190)`. -/
theorem a2pAccR_eval (pool : ℕ → Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    (hP : a2pP D < 2 ^ 159) {Γ : List Ty} (ρ : Env Γ) {wa wb : BitVec 64} {xneg inv : Bool}
    (h0 : ρ.word 0 = wa) (h1 : ρ.word 1 = wb) (h2 : ρ.word 2 = if xneg then 1 else 0)
    (h3 : ρ.word 3 = if inv then 1 else 0) (hPre : A2Pre D wa.toNat wb.toNat xneg inv) :
    (a2fAccIRG (outPiG D outRN) D Γ).evalP pool ρ =
      BitVec.ofNat 32 (arcOut32 (a2pW D (a2fV D wa.toNat wb.toNat xneg inv)) false) :=
  a2fAccIRG_eval (outPiG D outRN) pool (G := fun V => arcOut32 (a2pW D V) false)
    (fun ρ₀ c V Vv _ hhi => outPiG_spec ρ₀ hP
      (fun c _ _ hl hh => Spec.conseq (gArcOut32_spec ρ₀ (c := c) false hl hh)
        (fun _ h => ⟨h.1, h.2, h.1.2.2⟩) (fun _ _ h => h)) c V Vv hhi)
    (fun _ _ hhi => arcOut32_lt (a2pW_lo D _) (a2pW_hi hP hhi) false) hD ρ h0 h1 h2 h3 hPre

/-- **The accurate path truncated**: the word of `W/2^190` truncated. -/
theorem a2pAccT_eval (pool : ℕ → Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    (hP : a2pP D < 2 ^ 159) {Γ : List Ty} (ρ : Env Γ) {wa wb : BitVec 64} {xneg inv : Bool}
    (h0 : ρ.word 0 = wa) (h1 : ρ.word 1 = wb) (h2 : ρ.word 2 = if xneg then 1 else 0)
    (h3 : ρ.word 3 = if inv then 1 else 0) (hPre : A2Pre D wa.toNat wb.toNat xneg inv) :
    (a2fAccIRG (outPiG D outT) D Γ).evalP pool ρ =
      BitVec.ofNat 32 (arcOut32T (a2pW D (a2fV D wa.toNat wb.toNat xneg inv))) :=
  a2fAccIRG_eval (outPiG D outT) pool (G := fun V => arcOut32T (a2pW D V))
    (fun ρ₀ c V Vv _ hhi => outPiG_spec ρ₀ hP (fun c W Wv hl hh => outT_spec ρ₀ c W Wv hl hh)
      c V Vv hhi)
    (fun _ _ hhi => by
      have := (arcOut32T_spec (a2pW_lo D _) (a2pW_hi hP hhi)).2.2.2.2.2; omega)
    hD ρ h0 h1 h2 h3 hPre

end Mathri.Atanpi
