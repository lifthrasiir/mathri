/-
The tiny accurate path of the correctly rounded binary64 `2^x - 1`, `0 < |x| < 2^-53`, as
straight-line word programs, proved to compute their Nat models. With `y = |x|·log 2`, `2^x - 1` is
`±(y ± y²/2 + y³/6 ± …)`:

- `gT0`, `|x| < 2^-1021`: `x = m·2^-1074` with `m` the low 53 bits of the word, the result is below
  `2^-1021`, on the grid of `2^-1074`: its word is `⌊(⌊m·L/2^127⌋ + 1)/2⌋` with the sign
  (`L = ⌊log 2·2^128⌋`), `y` rounded half up (`tw0`);
- `gT1`, `2^-1021 ≤ |x| < 2^-128`: `V0 = ⌊M·L'/2^54⌋ ≈ ŷ·2^190` (`L' = ⌊log 2·2^192⌋`, `M` the
  significand, `ŷ = M·log 2/2^52`), `atan`'s output on `V0` (`RN(ŷ)`), and `1023 - e` taken from the
  exponent field (`tw1`); `y²/2` is below `2^-129·y`;
- `gT2P`, `gT2N`, `2^-128 ≤ |x| < 2^-53`: `V = V0 ± T1 + T2` with `T1 ≈ ŷ²/2·2^(e-1023)·2^190` and
  `T2 ≈ ŷ³/6·2^(2(e-1023))·2^190`, from `U = ⌊V0²/2^192⌋`, `2^S`, `S = e - 895` (`tw2`).
-/
module

public import Mathri.Atan.F64.CR.LinAtan
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.IR.Lin FloatLib.Floats
open Mathri.Atan (aF arcA arcE arcM arcS arcOut gDec gDec_spec arcE_lt arcM_lt gArcOut gArcOut_spec)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `⌊log 2·2^128⌋`. -/
def wL128 : ℕ := Mathri.Real.ln2N256 / 2 ^ 128

/-- `⌊log 2·2^192⌋` (as `Mathri.Exp2m1.wL192`). -/
def wL192T : ℕ := Mathri.Real.ln2N256 / 2 ^ 64

theorem wL128_lt : wL128 < 2 ^ 128 := by unfold wL128 Mathri.Real.ln2N256; norm_num
theorem wL192T_lt : wL192T < 2 ^ 192 := by unfold wL192T Mathri.Real.ln2N256; norm_num
theorem wL192T_le : wL192T * 10 ≤ 7 * 2 ^ 192 := by unfold wL192T Mathri.Real.ln2N256; norm_num

/-! ## The models -/

/-- `|x| < 2^-1021`: the word. -/
def tw0 (w : ℕ) : ℕ := (if arcS w then 2 ^ 63 else 0) + (w % 2 ^ 53 * wL128 / 2 ^ 127 + 1) / 2

/-- `V0 ≈ ŷ·2^190`. -/
def tV0 (w : ℕ) : ℕ := arcM w * wL192T / 2 ^ 54

/-- The word `o·2^-(1023 - e)`, from the word `o` of a result in `[1/2, 2)`. -/
def tScale (w o : ℕ) : ℕ := o - (1023 - arcE w) * 2 ^ 52

/-- `2^-1021 ≤ |x| < 2^-128`: the word. -/
def tw1 (w : ℕ) : ℕ := tScale w (arcOut (tV0 w) (arcS w))

/-- `T1 ≈ ŷ²/2·2^(e-1023)·2^190`. -/
def tT1 (w : ℕ) : ℕ := tV0 w * tV0 w / 2 ^ 192 * 2 ^ (arcE w - 895) / 2 ^ 127

/-- `T2 ≈ ŷ³/6·2^(2(e-1023))·2^190`. -/
def tT2 (w : ℕ) : ℕ :=
  tT1 w * (tV0 w * 2 ^ (arcE w - 895) / 2 ^ 128) / 2 ^ 190 * (2 ^ 64 / 3) / 2 ^ 64

/-- `V ≈ 2^190·|2^x - 1|·2^(1023 - e)`. -/
def tV2 (w : ℕ) : ℕ := if arcS w then tV0 w + tT2 w - tT1 w else tV0 w + tT1 w + tT2 w

/-- `2^-128 ≤ |x| < 2^-53`: the word. -/
def tw2 (w : ℕ) : ℕ := tScale w (arcOut (tV2 w) (arcS w))

/-! ## `|x| < 2^-1021` -/

/-- `|x| < 2^-1021`, from the word `xb` of `x`. -/
def gT0 (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "|x| < 2^-1021: the result word is |x| * log 2 on the grid of 2^-1074,"
    (Gen.noted "rounded half up, plus sign"
      (gCst))
  let m53 ⇐ Gen.noted "m = the low 53 bits of x, so |x| = m * 2^-1074; P = floor(m * log 2 *"
    (Gen.noted "2^128 / 2^127)"
      (Gen.emit (.const (ow (2 ^ 53 - 1)))))
  let m ⇐ Gen.emit (.and xb m53)
  let lo ⇐ Gen.emit (.and m c.1)
  let hi ⇐ Gen.emit (.shr m 32)
  let Cl ⇐ constLimbs wL128 4
  let P ⇐ gMulShr c [lo, hi] Cl 3 31 2
  let ph ⇐ Gen.emit (.shl (P.getD 1 0) 32)
  let pw ⇐ Gen.emit (.add (P.getD 0 0) ph)
  let t ⇐ Gen.noted "Round half up and put the sign back"
    (Gen.emit (.add pw c.2.1))
  let n ⇐ Gen.emit (.shr t 1)
  let sg ⇐ Gen.emit (.shr xb 63)
  let ss ⇐ Gen.emit (.shl sg 63)
  Gen.emit (.add n ss)

theorem tw0_lt (w : ℕ) : tw0 w < 2 ^ 64 := by
  have h1 : w % 2 ^ 53 * wL128 / 2 ^ 127 < 2 ^ 54 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc w % 2 ^ 53 * wL128 < 2 ^ 53 * 2 ^ 128 :=
          Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt _ (by norm_num)) wL128_lt.le (by positivity)
      _ = 2 ^ 54 * 2 ^ 127 := by norm_num
  unfold tw0; split_ifs <;> omega

theorem gT0_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) :
    Spec ρ₀ (gT0 xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (tw0 w))) := by
  unfold gT0
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := ow (2 ^ 53 - 1)) (fun _ _ => rfl) fun m53 vs2 e2 hm53 => ?_
  set m := w % 2 ^ 53 with hmd
  have hm : m < 2 ^ 53 := Nat.mod_lt _ (by norm_num)
  refine Spec.emit_step (w := ow m)
    (fun vs hv => by rw [sem_and (hx.mono (by ext_tac)) (hm53.mono hv), ow_and hw (by norm_num)])
    fun mi vs3 e3 hmi => ?_
  refine Spec.emit_step (w := ow (m % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hmi.mono hv) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun lo vs4 e4 hlo => ?_
  refine Spec.emit_step (w := ow (m / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hmi.mono (by ext_tac)), ow_shr (by omega)]) fun hi vs5 e5 hhi => ?_
  have lM : LV vs5 [lo, hi] 2 m := by
    have h0 := LV.single (hlo.mono (by ext_tac : Ext vs4 vs5)) (Nat.mod_lt _ (by norm_num))
    have h1 := LV.single hhi (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
    exact (h0.append h1).eq (by have := Nat.mod_add_div m (2 ^ 32); omega)
  refine Spec.gen_step (gConst_spec ρ₀ (c := wL128) (n := 4) wL128_lt) (fun _ _ => trivial)
    fun Cl vs6 e6 hCl => ?_
  have hP : m * wL128 / 2 ^ (32 * 3 + 31) < 2 ^ (32 * 2) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc m * wL128 < 2 ^ 53 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_le hm wL128_lt.le (by positivity)
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 3 (by norm_num) 2 hP)
    (fun vs hv => ⟨hc.mono (by ext_tac), lM.mono (by ext_tac), hCl.mono hv⟩) fun P vs7 e7 hPl => ?_
  set p := m * wL128 / 2 ^ (32 * 3 + 31) with hpd
  have hp54 : p < 2 ^ 54 := by
    rw [hpd, Nat.div_lt_iff_lt_mul (by positivity)]
    calc m * wL128 < 2 ^ 53 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_le hm wL128_lt.le (by positivity)
      _ = _ := by norm_num
  have hP0 := hPl.limb (k := 0) (by norm_num)
  have hP1 := hPl.limb (k := 1) (by norm_num)
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one] at hP0 hP1
  have hp1 : p / 2 ^ 32 % 2 ^ 32 = p / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [hp1] at hP1
  refine Spec.emit_step (w := ow (p / 2 ^ 32 * 2 ^ 32))
    (fun vs hv => by rw [sem_shl (hP1.mono hv), ow_shl]) fun ph vs8 e8 hph => ?_
  refine Spec.emit_step (w := ow p)
    (fun vs hv => by
      rw [sem_add (hP0.mono (by ext_tac)) (hph.mono hv), ow_add]
      congr 1; have := Nat.mod_add_div p (2 ^ 32); rw [Nat.mul_comm]; omega)
    fun pw vs9 e9 hpw => ?_
  refine Spec.emit_step (w := ow (p + 1))
    (fun vs hv => by rw [sem_add (hpw.mono hv) (hc.2.1.mono (by ext_tac)), show (1 : BitVec 64) = ow 1 from rfl, ow_add])
    fun t vs10 e10 ht => ?_
  refine Spec.emit_step (w := ow ((p + 1) / 2))
    (fun vs hv => by rw [sem_shr (ht.mono hv), ow_shr (by omega)]; rfl) fun n vs11 e11 hn => ?_
  refine Spec.emit_step (w := ow (w / 2 ^ 63))
    (fun vs hv => by rw [sem_shr (hx.mono (by ext_tac)), ow_shr hw]) fun sg vs12 e12 hsg => ?_
  refine Spec.emit_step (w := ow (if arcS w then 2 ^ 63 else 0))
    (fun vs hv => by
      rw [sem_shl (hsg.mono hv), ow_shl]
      by_cases h : 2 ^ 63 ≤ w
      · rw [show w / 2 ^ 63 = 1 by omega, arcS, ite_eq_left (decide_eq_true h)]; rfl
      · rw [show w / 2 ^ 63 = 0 by omega, arcS, ite_eq_right (by simpa using h)]; rfl)
    fun ss vs13 e13 hss => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨sem_add (hn.mono (by ext_tac)) (hss.mono hv), trivial⟩)
    fun r vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  rw [ow_add, tw0, Nat.add_comm]

/-! ## The scaling -/

/-- `o - (1023 - E)·2^52`, from the words `o` and `E`. -/
def gScale (c : ℕ × ℕ × ℕ) (o E : ℕ) : Gen ℕ := do
  let k ⇐ Gen.noted "Scale the word o by 2^-(1023 - E) through its exponent field"
    (Gen.emit (.const (ow 1023)))
  let kk ⇐ gSubW c k E
  let ks ⇐ Gen.emit (.shl kk 52)
  Gen.emit (.sub o ks)

theorem gScale_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {o E : ℕ} {O Ev : ℕ} (hO : O < 2 ^ 64)
    (hE : Ev < 2 ^ 11) (hk : (1023 - Ev) * 2 ^ 52 ≤ O) :
    Spec ρ₀ (gScale c o E) (fun vs => Cst vs c ∧ Has vs o (ow O) ∧ Has vs E (ow Ev))
      (fun r vs => Has vs r (ow (O - (1023 - Ev) * 2 ^ 52))) := by
  unfold gScale
  refine Spec.start fun vs0 ⟨hc, ho, hEw⟩ => ?_
  refine Spec.emit_step (w := ow 1023) (fun _ _ => rfl) fun k vs1 e1 hkw => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := 1023) (B := Ev) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hkw.mono hv, hEw.mono (by ext_tac)⟩) fun kk vs2 e2 hkk => ?_
  refine Spec.emit_step (w := ow ((1023 - Ev) * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (hkk.mono hv), ow_shl]) fun ks vs3 e3 hks => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨sem_sub (ho.mono (by ext_tac)) (hks.mono hv), trivial⟩)
    fun r vs _ h => ⟨h.1.1, h.1.2.trans (ow_sub hk hO)⟩

/-! ## `2^-1021 ≤ |x| < 2^-128` -/

/-- `V0`, from the limbs of `M`. -/
def gV0 (c : ℕ × ℕ × ℕ) (M : List ℕ) : Gen (List ℕ) := do
  let Cl ⇐ constLimbs wL192T 6
  gMulShr c M Cl 1 22 6

theorem tV0_lt (w : ℕ) : tV0 w < 2 ^ 191 := by
  unfold tV0
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have := arcM_lt w
  have h := wL192T_le
  calc arcM w * wL192T < 2 ^ 53 * (2 ^ 192 * 7 / 10 + 1) := by
        refine Nat.mul_lt_mul_of_lt_of_le this ?_ (by positivity); omega
    _ ≤ _ := by norm_num

theorem gV0_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {M : List ℕ} {w : ℕ} :
    Spec ρ₀ (gV0 c M) (fun vs => Cst vs c ∧ LV vs M 2 (arcM w)) (fun o vs => LV vs o 6 (tV0 w)) := by
  unfold gV0
  refine Spec.start fun vs0 ⟨hc, hM⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := wL192T) (n := 6) wL192T_lt) (fun _ _ => trivial)
    fun Cl vs1 e1 hCl => ?_
  have hb : arcM w * wL192T / 2 ^ (32 * 1 + 22) < 2 ^ (32 * 6) :=
    lt_trans (tV0_lt w) (by norm_num)
  exact Spec.last (gMulShr_spec ρ₀ (c := c) (by norm_num) 1 (by norm_num) 6 hb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hM.mono (by ext_tac), hCl.mono hv⟩) fun _ _ _ h => h

/-- `2^-1021 ≤ |x| < 2^-128`, from the word `xb` of `x`. -/
def gT1 (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "2^-1021 <= |x| < 2^-128: the x^2 term is negligible; V0 = M * log 2 (2^190"
    (Gen.noted "scale),"
      (gCst))
  let d ⇐ gDec c xb
  let V ⇐ gV0 c d.2.2.2.1
  let o ⇐ Gen.noted "Convert V0 to binary64, then scale by 2^-(1023 - e), e the exponent of x"
    (gArcOut c V d.2.2.2.2)
  gScale c o d.2.1

/-- What the scaled outputs need: `V` in `atan`'s output range, the result's exponent above
`1023 - e`. -/
structure TOutOK (w V : ℕ) : Prop where
  lt : w < 2 ^ 64
  v1 : 2 ^ 134 ≤ V
  v2 : V < 2 ^ 192
  k : (1023 - arcE w) * 2 ^ 52 ≤ arcOut V (arcS w)

theorem gT1_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : TOutOK w (tV0 w)) :
    Spec ρ₀ (gT1 xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (tw1 w))) := by
  unfold gT1
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hok.lt) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun d vs2 e2 ⟨_, hE, _, hm, hs⟩ => ?_
  refine Spec.gen_step (gV0_spec ρ₀ (c := c) (w := w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hm.mono hv⟩) fun V vs3 e3 hV => ?_
  refine Spec.gen_step (gArcOut_spec ρ₀ (c := c) (V := V) (Vv := tV0 w) (arcS w) hok.v1 hok.v2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono hv, hs.mono (by ext_tac)⟩) fun o vs4 e4 ho => ?_
  exact Spec.last (gScale_spec ρ₀ (c := c) (Mathri.Atan.arcOut_lt hok.v1 hok.v2 _) (arcE_lt w) hok.k)
    (fun vs hv => ⟨hc.mono (by ext_tac), ho.mono hv, hE.mono (by ext_tac)⟩) fun _ _ _ h => h

/-! ## `2^-128 ≤ |x| < 2^-53` -/

/-- `V0`, `T1` and `T2`, from the word `xb` of `x`; then `E` and the sign. -/
def gT2Parts (c : ℕ × ℕ × ℕ) (xb : ℕ) : Gen (List ℕ × List ℕ × List ℕ × ℕ × ℕ) := do
  let d ⇐ Gen.noted "V0 = y * 2^(1023 - e) * 2^190 with y = |x| * log 2; T1, T2: the y^2 and"
    (Gen.noted "y^3 terms"
      (gDec c xb))
  let V0 ⇐ gV0 c d.2.2.2.1
  let U ⇐ Gen.noted "\nT1 ~ V0^2 * 2^(e - 1023) / 2, the y^2/2 term (scale 2^190), from U ="
    (Gen.noted "V0^2 / 2^192"
      (gMulShr c V0 V0 6 0 6))
  let c895 ⇐ Gen.emit (.const (ow 895))
  let S ⇐ gSubW c d.2.1 c895
  let P ⇐ gPow2 c S 3
  let T1 ⇐ gMulShr c U P 3 31 6
  let R ⇐ Gen.noted "\nT2 ~ T1 * y / 3, the y^3/6 term, with K3 = floor(2^64 / 3) for the"
    (Gen.noted "division by 3"
      (gMulShr c V0 P 4 0 6))
  let Q ⇐ gMulShr c T1 R 5 30 6
  let K3 ⇐ constLimbs (2 ^ 64 / 3) 2
  let T2 ⇐ gMulShr c Q K3 2 0 6
  return (V0, T1, T2, d.2.1, d.2.2.2.2)

/-- `2^-128 ≤ |x| < 2^-53`, `x > 0`. -/
def gT2P (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "2^-128 <= |x| < 2^-53, x > 0: V = V0 + T1 + T2 ~ (2^x - 1) * 2^(1023 - e)"
    (Gen.noted "* 2^190"
      (gCst))
  let o ⇐ gT2Parts c xb
  let A1 ⇐ gAdd c o.1 o.2.1
  let A2 ⇐ gAdd c (A1.take 6) o.2.2.1
  let r ⇐ gArcOut c (A2.take 6) c.2.2
  gScale c r o.2.2.2.1

/-- `2^-128 ≤ |x| < 2^-53`, `x < 0`. -/
def gT2N (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "2^-128 <= |x| < 2^-53, x < 0: V = V0 - T1 + T2 ~ (1 - 2^x) * 2^(1023 - e)"
    (Gen.noted "* 2^190"
      (gCst))
  let o ⇐ gT2Parts c xb
  let A1 ⇐ gAdd c o.1 o.2.2.1
  let V ⇐ gSubSat c (A1.take 6) o.2.1
  let r ⇐ gArcOut c V c.2.1
  gScale c r o.2.2.2.1

theorem tT1_lt {w : ℕ} (hE : arcE w < 970) : tT1 w < 2 ^ 138 := by
  have hV := tV0_lt w
  have hU : tV0 w * tV0 w / 2 ^ 192 < 2 ^ 190 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc tV0 w * tV0 w < 2 ^ 191 * 2 ^ 191 := Nat.mul_lt_mul'' hV hV
      _ = _ := by norm_num
  have hP : 2 ^ (arcE w - 895) ≤ 2 ^ 75 := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold tT1
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc tV0 w * tV0 w / 2 ^ 192 * 2 ^ (arcE w - 895) < 2 ^ 190 * 2 ^ 75 :=
        Nat.mul_lt_mul_of_lt_of_le hU hP (by positivity)
    _ ≤ _ := by norm_num

theorem tR_lt {w : ℕ} (hE : arcE w < 970) : tV0 w * 2 ^ (arcE w - 895) / 2 ^ 128 < 2 ^ 138 := by
  have hP : 2 ^ (arcE w - 895) ≤ 2 ^ 75 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc tV0 w * 2 ^ (arcE w - 895) < 2 ^ 191 * 2 ^ 75 :=
        Nat.mul_lt_mul_of_lt_of_le (tV0_lt w) hP (by positivity)
    _ ≤ _ := by norm_num

theorem tQ_lt {w : ℕ} (hE : arcE w < 970) :
    tT1 w * (tV0 w * 2 ^ (arcE w - 895) / 2 ^ 128) / 2 ^ 190 < 2 ^ 86 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc tT1 w * (tV0 w * 2 ^ (arcE w - 895) / 2 ^ 128) < 2 ^ 138 * 2 ^ 138 :=
        Nat.mul_lt_mul'' (tT1_lt hE) (tR_lt hE)
    _ = _ := by norm_num

theorem tT2_lt {w : ℕ} (hE : arcE w < 970) : tT2 w < 2 ^ 86 := by
  unfold tT2
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc tT1 w * (tV0 w * 2 ^ (arcE w - 895) / 2 ^ 128) / 2 ^ 190 * (2 ^ 64 / 3) <
        2 ^ 86 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_le (tQ_lt hE) (by norm_num) (by norm_num)
    _ = _ := by norm_num

theorem gT2Parts_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {xb w : ℕ} (hw : w < 2 ^ 64)
    (hE : arcE w < 970) :
    Spec ρ₀ (gT2Parts c xb) (fun vs => Cst vs c ∧ Has vs xb (ow w))
      (fun o vs => LV vs o.1 6 (tV0 w) ∧ LV vs o.2.1 6 (tT1 w) ∧ LV vs o.2.2.1 6 (tT2 w) ∧
        Has vs o.2.2.2.1 (ow (arcE w))) := by
  unfold gT2Parts
  refine Spec.start fun vs0 ⟨hc, hx⟩ => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono hv⟩)
    fun d vs1 e1 ⟨_, hEw, _, hm, _⟩ => ?_
  refine Spec.gen_step (gV0_spec ρ₀ (c := c) (w := w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hm.mono hv⟩) fun V0 vs2 e2 hV0 => ?_
  have hV := tV0_lt w
  have hUb : tV0 w * tV0 w / 2 ^ (32 * 6 + 0) < 2 ^ (32 * 6) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc tV0 w * tV0 w < 2 ^ 191 * 2 ^ 191 := Nat.mul_lt_mul'' hV hV
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 6 (by norm_num) 6 hUb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV0.mono hv, hV0.mono hv⟩) fun U vs3 e3 hU => ?_
  refine Spec.emit_step (w := ow 895) (fun _ _ => rfl) fun c895 vs4 e4 h895 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := arcE w) (B := 895)
      (lt_trans (arcE_lt w) (by norm_num)) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hEw.mono (by ext_tac), h895.mono hv⟩) fun S vs5 e5 hS => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := arcE w - 895) (by omega) 3 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hS.mono hv⟩) fun P vs6 e6 hP => ?_
  have hPe : 2 ^ (arcE w - 895) % 2 ^ (32 * 3) = 2 ^ (arcE w - 895) :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [hPe] at hP
  have hT1b : tV0 w * tV0 w / 2 ^ (32 * 6 + 0) * 2 ^ (arcE w - 895) / 2 ^ (32 * 3 + 31) <
      2 ^ (32 * 6) := lt_trans (tT1_lt hE) (by norm_num)
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 3 (by norm_num) 6 hT1b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hU.mono (by ext_tac), hP.mono hv⟩) fun T1 vs7 e7 hT1 => ?_
  have hT1' : LV vs7 T1 6 (tT1 w) := hT1.eq rfl
  have hRb : tV0 w * 2 ^ (arcE w - 895) / 2 ^ (32 * 4 + 0) < 2 ^ (32 * 6) :=
    lt_trans (tR_lt hE) (by norm_num)
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 4 (by norm_num) 6 hRb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV0.mono (by ext_tac), hP.mono (by ext_tac)⟩)
    fun R vs8 e8 hR => ?_
  have hQb : tT1 w * (tV0 w * 2 ^ (arcE w - 895) / 2 ^ (32 * 4 + 0)) / 2 ^ (32 * 5 + 30) <
      2 ^ (32 * 6) := lt_trans (tQ_lt hE) (by norm_num)
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 6 hQb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hT1'.mono (by ext_tac), hR.mono hv⟩) fun Q vs9 e9 hQ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 64 / 3) (n := 2) (by norm_num)) (fun _ _ => trivial)
    fun K3 vs10 e10 hK3 => ?_
  have hT2b : tT1 w * (tV0 w * 2 ^ (arcE w - 895) / 2 ^ (32 * 4 + 0)) / 2 ^ (32 * 5 + 30) *
      (2 ^ 64 / 3) / 2 ^ (32 * 2 + 0) < 2 ^ (32 * 6) := lt_trans (tT2_lt hE) (by norm_num)
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 2 (by norm_num) 6 hT2b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hQ.mono (by ext_tac), hK3.mono hv⟩) fun T2 vs11 e11 hT2 => ?_
  have hT2' : LV vs11 T2 6 (tT2 w) := hT2.eq (by unfold tT2; norm_num)
  refine Spec.ret fun vs hv => ⟨hV0.mono (by ext_tac), hT1'.mono (by ext_tac), hT2'.mono hv,
    hEw.mono (by ext_tac)⟩

/-- What the tiny paths with `T1`, `T2` need: `2^-128 ≤ |x| < 2^-53`, and the output in range. -/
structure T2OK (w : ℕ) : Prop where
  out : TOutOK w (tV2 w)
  e : arcE w < 970

theorem gT2P_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : T2OK w) (hs : arcS w = false) :
    Spec ρ₀ (gT2P xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (tw2 w))) := by
  unfold gT2P
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gT2Parts_spec ρ₀ (c := c) hok.out.lt hok.e)
    (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun o vs2 e2 ⟨hV0, hT1, hT2, hE⟩ => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c)) (fun vs hv => ⟨hc.mono (by ext_tac), hV0.mono hv,
    hT1.mono hv⟩) fun A1 vs3 e3 hA1 => ?_
  have h1 : tV0 w + tT1 w < 2 ^ (32 * 6) := by
    have := tV0_lt w; have := tT1_lt hok.e; omega
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), (hA1.take 6 (by omega) h1).mono hv, hT2.mono (by ext_tac)⟩)
    fun A2 vs4 e4 hA2 => ?_
  have hv : tV0 w + tT1 w + tT2 w = tV2 w := by unfold tV2; rw [ite_eq_right (by rw [hs]; decide)]
  have h2 : tV0 w + tT1 w + tT2 w < 2 ^ (32 * 6) := by
    have := tV0_lt w; have := tT1_lt hok.e; have := tT2_lt hok.e; omega
  have hA2' := (hA2.take 6 (by omega) h2).eq hv
  refine Spec.gen_step (gArcOut_spec ρ₀ (c := c) (Vv := tV2 w) (arcS w) hok.out.v1 hok.out.v2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hA2'.mono hv, by rw [hs]; exact hc.2.2.mono (by ext_tac)⟩)
    fun r vs5 e5 hr => ?_
  exact Spec.last (gScale_spec ρ₀ (c := c) (Mathri.Atan.arcOut_lt hok.out.v1 hok.out.v2 _) (arcE_lt w)
      hok.out.k)
    (fun vs hv => ⟨hc.mono (by ext_tac), hr.mono hv, hE.mono (by ext_tac)⟩) fun _ _ _ h => h

theorem gT2N_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : T2OK w) (hs : arcS w = true) :
    Spec ρ₀ (gT2N xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (tw2 w))) := by
  unfold gT2N
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gT2Parts_spec ρ₀ (c := c) hok.out.lt hok.e)
    (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun o vs2 e2 ⟨hV0, hT1, hT2, hE⟩ => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c)) (fun vs hv => ⟨hc.mono (by ext_tac), hV0.mono hv,
    hT2.mono hv⟩) fun A1 vs3 e3 hA1 => ?_
  have h1 : tV0 w + tT2 w < 2 ^ (32 * 6) := by
    have := tV0_lt w; have := tT2_lt hok.e; omega
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), (hA1.take 6 (by omega) h1).mono hv, hT1.mono (by ext_tac)⟩)
    fun V vs4 e4 hV => ?_
  have hv : tV0 w + tT2 w - tT1 w = tV2 w := by unfold tV2; rw [ite_eq_left hs]
  refine Spec.gen_step (gArcOut_spec ρ₀ (c := c) (Vv := tV2 w) (arcS w) hok.out.v1 hok.out.v2)
    (fun vs hv' => ⟨hc.mono (by ext_tac), (hV.eq hv).mono hv', by rw [hs]; exact hc.2.1.mono (by ext_tac)⟩)
    fun r vs5 e5 hr => ?_
  exact Spec.last (gScale_spec ρ₀ (c := c) (Mathri.Atan.arcOut_lt hok.out.v1 hok.out.v2 _) (arcE_lt w)
      hok.out.k)
    (fun vs hv => ⟨hc.mono (by ext_tac), hr.mono hv, hE.mono (by ext_tac)⟩) fun _ _ _ h => h

end Mathri.Exp2m1
