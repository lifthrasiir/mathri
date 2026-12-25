/-
The accurate path of the correctly rounded binary64 `exp10m1` on `|x| < 1/32`, as a Nat model of the
word `w` of `x·2^512` (normal for every such `x ≠ 0`) and a straight-line word program proved to
compute it (`gAS_spec`):

    m = 2^52 + (w mod 2^52), E = the exponent field,      x·2^512 = ±m·2^(E - 1075)
    P = m·LN,                                              LN = ⌊2^126·log 10⌋
    Z = ⌊P·2^(E - 1393)/2^192⌋ ≈ 2^128·|x|·log 10            (0 when E < 1393)
    U = ⌊Z²/2^128⌋,  He ≈ 2^128·Σ (U/2^128)^i/(2i+3)!,  Ho ≈ 2^128·Σ (U/2^128)^i/(2i+2)!
    F = 2^128 + ⌊U·He/2^128⌋ ± ⌊Z·Ho/2^128⌋ (- 3 when x < 0)  ≈ 2^128·(10^x - 1)/(x·log 10)
    T = ⌊P·F/2^179⌋ ∈ [2^128, 2^130),  b = ⌊T/2^129⌋,  N = ⌊T/2^b⌋ ∈ [2^128, 2^129)

and `Mathri.Exp2.a64Out` on `N - 2^128` with `ie' = E + 514 + b`, the sign on top:
`|10^x - 1| ≈ N·2^(ie' - 2176)`, from below.
-/
module

public import Mathri.Exp2.F64.CR.LinKernel
public import Mathri.Exp2.F64.CR.LinOut
public import Mathri.Atan.F64.CR.LinDec
public import Mathri.Exp10.F64.CR.AccRed

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.IR.Lin Mathri.Exp2
open Mathri.Atan (arcE arcM arcS gDec gDec_spec)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `⌊2^126·log 10⌋`, from `Mathri.Exp10.ln10N256`. -/
def asLN : ℕ := 195882276370220766701334620675861842472

/-- `⌊2^128/(2i+3)!⌋`, `i = 0..8`. -/
def asCe : List ℕ := [56713727820156410577229101238628035242, 2835686391007820528861455061931401762,
  67516342643043345925272739569795280, 937726981153379804517676938469378,
  8524790737757998222887972167903, 54646094472807680915948539537, 260219497489560385314040664,
  956689329005736710713384, 2797337219315019621968]

/-- `⌊2^128/(2i+2)!⌋`, `i = 0..8`. -/
def asCo : List ℕ := [170141183460469231731687303715884105728, 14178431955039102644307275309657008810,
  472614398501303421476909176988566960, 8439542830380418240659092446224410,
  93772698115337980451767693846937, 710399228146499851907331013991, 3903292462343405779710609966,
  16263718593097524082127541, 53149407166985372817410]

/-- `Z ≈ 2^128·|x|·log 10`. -/
def asZ (w : ℕ) : ℕ := arcM w * asLN * 2 ^ (arcE w - 1393) / 2 ^ 192

/-- `U = ⌊Z²/2^128⌋`. -/
def asU (w : ℕ) : ℕ := asZ w * asZ w / 2 ^ 128

/-- The even part `⌊U·He/2^128⌋`. -/
def asUe (w : ℕ) : ℕ := asU w * a64Hor (asU w) asCe / 2 ^ 128

/-- The odd part `⌊Z·Ho/2^128⌋`. -/
def asZo (w : ℕ) : ℕ := asZ w * a64Hor (asU w) asCo / 2 ^ 128

/-- `F ≈ 2^128·(10^x - 1)/(x·log 10)`, from below. -/
def asF (ng : Bool) (w : ℕ) : ℕ :=
  if ng then 2 ^ 128 + asUe w - (asZo w + 3) else 2 ^ 128 + asUe w + asZo w

/-- `T = ⌊P·F/2^179⌋`. -/
def asT (ng : Bool) (w : ℕ) : ℕ := arcM w * asLN * asF ng w / 2 ^ 179

/-- `b = ⌊T/2^129⌋`. -/
def asB (ng : Bool) (w : ℕ) : ℕ := asT ng w / 2 ^ 129

/-- `N = ⌊T/2^b⌋`. -/
def asN (ng : Bool) (w : ℕ) : ℕ := if 0 < asB ng w then asT ng w / 2 else asT ng w

/-- **The output word.** -/
def asW (ng : Bool) (w : ℕ) : ℕ :=
  a64Out (asN ng w % 2 ^ 128) (arcE w + 514 + asB ng w) + (if ng then 2 ^ 63 else 0)

/-! ## The program -/

/-- The common head: the constants, `E`, `P`, `⌊U·He/2^128⌋` and `⌊Z·Ho/2^128⌋`. -/
def gASHead (xb : ℕ) : Gen ((ℕ × ℕ × ℕ) × ℕ × List ℕ × List ℕ × List ℕ) := do
  let c ⇐ gCst
  let d ⇐ Gen.noted "Decode xb, the word of x*2^512: exponent E and significand m."
      (gDec c xb)
  let L ⇐ Gen.noted "\nP = m * LN, LN = floor(2^126 * log 10)."
      (constLimbs asLN 4)
  let P ⇐ mulLimbs c.1 d.2.2.2.1 L
  let k ⇐ Gen.noted "\nZ = floor(P * 2^(E - 1393) / 2^192), about 2^128 * |x| * log 10."
      (Gen.emit (.const (ow 1393)))
  let S ⇐ gSubW c d.2.1 k
  let Pw ⇐ gPow2 c S 5
  let Z ⇐ gMulShr c P Pw 6 0 4
  let U ⇐ Gen.noted "\nU = Z^2 / 2^128. He and Ho: Horner sums of the odd and even series terms."
      (gMulShr c Z Z 4 0 4)
  let He ⇐ gHor c.1 U asCe
  let Ho ⇐ gHor c.1 U asCo
  let Ue ⇐ Gen.noted "U*He/2^128 and Z*Ho/2^128, the two halves of the series."
      (gMulShr c U He 4 0 4)
  let Zo ⇐ gMulShr c Z Ho 4 0 4
  return (c, d.2.1, P, Ue, Zo)

/-- `F` in 5 limbs. -/
def gASF (ng : Bool) (c : ℕ × ℕ × ℕ) (Ue Zo : List ℕ) : Gen (List ℕ) := do
  let one ⇐ Gen.noted "F = 2^128 + Ue +- Zo, about 2^128 * (10^x - 1)/(x * log 10), from below."
      (Gen.noted "x < 0: subtract Zo + 3, keeping the error one-sided." (constLimbs (2 ^ 128) 5))
  let B ⇐ gAdd c (Ue ++ [c.2.2]) one
  if ng then do
    let t ⇐ constLimbs 3 4
    let Zt ⇐ gAdd c Zo t
    gSubSat c (B.take 5) Zt
  else do
    let F ⇐ gAdd c (B.take 5) (Zo ++ [c.2.2])
    return F.take 5

/-- The tail: `T`, `b`, `N` and the output word. -/
def gASTail (ng : Bool) (c : ℕ × ℕ × ℕ) (E : ℕ) (P F : List ℕ) : Gen ℕ := do
  let T ⇐ Gen.noted "\nT = floor(P * F / 2^179), in [2^128, 2^130)."
      (gMulShr c P F 5 19 5)
  let bg ⇐ Gen.noted "Normalize: N = T or T/2, in [2^128, 2^129)."
      (Gen.emit (.shr (T.getD 4 0) 1))
  let T1 ⇐ gShr c T 0 1 5
  let N ⇐ selLimbs bg T1 T
  let k ⇐ Gen.noted "\nAssemble the binary64 word from N and the exponent E + 514 + bg."
      (Gen.emit (.const (ow 514)))
  let i0 ⇐ Gen.emit (.add E k)
  let ie ⇐ Gen.emit (.add i0 bg)
  let o ⇐ gOut (N.take 4 ++ [c.2.2, c.2.2]) ie
  if ng then do
    let sb ⇐ Gen.emit (.const (ow (2 ^ 63)))
    Gen.emit (.add o sb)
  else return o

/-- **The accurate path on `|x| < 1/32`**, from the word `xb` of `x·2^512`. -/
def gAS (ng : Bool) (xb : ℕ) : Gen ℕ := do
  let h ⇐ Gen.noted "Accurate path of exp10m1 for |x| < 1/32: integer arithmetic on the word xb."
      (gASHead xb)
  let F ⇐ gASF ng h.1 h.2.2.2.1 h.2.2.2.2
  gASTail ng h.1 h.2.1 h.2.2.1 F

/-! ## The program computes the model -/

/-- What the program needs of the word `w` of `x·2^512`. -/
structure ASOK (ng : Bool) (w : ℕ) : Prop where
  lt : w < 2 ^ 64
  e1 : 461 ≤ arcE w
  e2 : arcE w ≤ 1529
  t1 : 2 ^ 128 ≤ asT ng w
  t2 : asT ng w < 2 ^ 130

theorem asLN_lt : asLN < 2 ^ 128 := by unfold asLN; norm_num

theorem asCe_ok : a64HorOK asCe = true := by decide +kernel
theorem asCo_ok : a64HorOK asCo = true := by decide +kernel

theorem asP_lt (w : ℕ) : arcM w * asLN < 2 ^ 181 := by
  have := Mathri.Atan.arcM_lt w
  have := asLN_lt
  calc arcM w * asLN < 2 ^ 53 * 2 ^ 128 := Nat.mul_lt_mul'' (by omega) this
    _ = 2 ^ 181 := by norm_num

theorem asZ_lt {w : ℕ} (he : arcE w ≤ 1529) : asZ w < 2 ^ 125 := by
  unfold asZ
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc arcM w * asLN * 2 ^ (arcE w - 1393) < 2 ^ 181 * 2 ^ 136 :=
        Nat.mul_lt_mul_of_lt_of_le (asP_lt w) (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
    _ = 2 ^ 125 * 2 ^ 192 := by norm_num

theorem asU_lt {w : ℕ} (he : arcE w ≤ 1529) : asU w < 2 ^ 122 := by
  have hz := asZ_lt he
  unfold asU
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc asZ w * asZ w < 2 ^ 125 * 2 ^ 125 := Nat.mul_lt_mul'' hz hz
    _ ≤ 2 ^ 122 * 2 ^ 128 := by norm_num

/-- The head of the program. -/
theorem gASHead_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) (he : arcE w ≤ 1529) :
    Spec ρ₀ (gASHead xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Cst vs o.1 ∧ Has vs o.2.1 (ow (arcE w)) ∧ LV vs o.2.2.1 6 (arcM w * asLN) ∧
        LV vs o.2.2.2.1 4 (asUe w) ∧ LV vs o.2.2.2.2 4 (asZo w)) := by
  have hZ := asZ_lt he
  have hU := asU_lt he
  unfold gASHead
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) (xb := xb) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun d vs2 e2 ⟨_, hE, _, hM, _⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := asLN) (n := 4) (by have := asLN_lt; norm_num at this ⊢; omega))
    (fun _ _ => trivial) fun L vs3 e3 hL => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (a := d.2.2.2.1) (b := L) (na := 2) (nb := 4) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hM.mono (by ext_tac), hL.mono hv⟩) fun P vs4 e4 hP => ?_
  refine Spec.emit_step (w := ow 1393) (fun _ _ => rfl) fun k vs5 e5 hk => ?_
  have hE' : arcE w < 2 ^ 64 := by omega
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := d.2.1) (b := k) (A := arcE w) (B := 1393) hE' (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono (by ext_tac), hk.mono hv⟩) fun S vs6 e6 hS => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := S) (S := arcE w - 1393) (by omega) 5 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hS.mono hv⟩) fun Pw vs7 e7 hPw => ?_
  have hPw' : 2 ^ (arcE w - 1393) % 2 ^ (32 * 5) = 2 ^ (arcE w - 1393) :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [hPw'] at hPw
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := P) (b := Pw) (na := 2 + 4) (nb := 5)
      (va := arcM w * asLN) (vb := 2 ^ (arcE w - 1393)) (by norm_num) 6 (r := 0) (by norm_num) 4
      (by have : asZ w < 2 ^ 128 := by omega
          unfold asZ at this; simpa using this))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono (by ext_tac), hPw.mono hv⟩) fun Z vs8 e8 hZl => ?_
  have hZl' : LV vs8 Z 4 (asZ w) := hZl.eq (by unfold asZ; simp)
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := Z) (b := Z) (na := 4) (nb := 4)
      (va := asZ w) (vb := asZ w) (by norm_num) 4 (r := 0) (by norm_num) 4
      (by have : asU w < 2 ^ 128 := by omega
          unfold asU at this; simpa using this))
    (fun vs hv => ⟨hc.mono (by ext_tac), hZl'.mono hv, hZl'.mono hv⟩) fun U vs9 e9 hUl => ?_
  have hUl' : LV vs9 U 4 (asU w) := hUl.eq (by unfold asU; simp)
  refine Spec.gen_step (gHor_spec ρ₀ (mask := c.1) U hUl'.2.1 asCe asCe_ok)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), Limbs.mono hUl'.1 hv, by rw [lval_mono hUl'.1 hv, hUl'.2.2]; exact hU⟩)
    fun He vs10 e10 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono hUl'.1 e10, hUl'.2.2] at hH3
  have hHe : LV vs10 He 4 (a64Hor (asU w) asCe) := ⟨hH1, hH2, hH3⟩
  refine Spec.gen_step (gHor_spec ρ₀ (mask := c.1) U hUl'.2.1 asCo asCo_ok)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), Limbs.mono hUl'.1 (by ext_tac),
      by rw [lval_mono hUl'.1 (by ext_tac), hUl'.2.2]; exact hU⟩)
    fun Ho vs11 e11 ⟨hO1, hO2, hO3⟩ => ?_
  rw [lval_mono hUl'.1 (by ext_tac), hUl'.2.2] at hO3
  have hHo : LV vs11 Ho 4 (a64Hor (asU w) asCo) := ⟨hO1, hO2, hO3⟩
  have hHe4 := hHe.lt
  have hHo4 := hHo.lt
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := U) (b := He) (na := 4) (nb := 4)
      (va := asU w) (vb := a64Hor (asU w) asCe) (by norm_num) 4 (r := 0) (by norm_num) 4
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]
          calc asU w * a64Hor (asU w) asCe < 2 ^ 128 * 2 ^ (32 * 4) :=
                Nat.mul_lt_mul'' (by omega) hHe4
            _ = 2 ^ (32 * 4) * 2 ^ (32 * 4 + 0) := by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hUl'.mono (by ext_tac), hHe.mono (by ext_tac)⟩)
    fun Ue vs12 e12 hUe => ?_
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := Z) (b := Ho) (na := 4) (nb := 4)
      (va := asZ w) (vb := a64Hor (asU w) asCo) (by norm_num) 4 (r := 0) (by norm_num) 4
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]
          calc asZ w * a64Hor (asU w) asCo < 2 ^ 128 * 2 ^ (32 * 4) :=
                Nat.mul_lt_mul'' (by omega) hHo4
            _ = 2 ^ (32 * 4) * 2 ^ (32 * 4 + 0) := by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hZl'.mono (by ext_tac), hHo.mono (by ext_tac)⟩)
    fun Zo vs13 e13 hZo => ?_
  refine Spec.ret fun vs hv => ⟨hc.mono (by ext_tac), hE.mono (by ext_tac), hP.mono (by ext_tac),
    (hUe.mono (by ext_tac)).eq (by unfold asUe; simp), (hZo.mono hv).eq (by unfold asZo; simp)⟩


/-- `F`. -/
theorem gASF_spec (ρ₀ : Env Γ₀) (ng : Bool) {c : ℕ × ℕ × ℕ} {Ue Zo : List ℕ} {w : ℕ} :
    Spec ρ₀ (gASF ng c Ue Zo) (fun vs => Cst vs c ∧ LV vs Ue 4 (asUe w) ∧ LV vs Zo 4 (asZo w))
      (fun o vs => LV vs o 5 (asF ng w)) := by
  unfold gASF
  refine Spec.start fun vs0 ⟨hc, hUe, hZo⟩ => ?_
  have hUe4 := hUe.lt
  have hZo4 := hZo.lt
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 128) (n := 5) (by norm_num)) (fun _ _ => trivial)
    fun one vs1 e1 hone => ?_
  have hUe5 : LV vs1 (Ue ++ [c.2.2]) 5 (asUe w) := (hUe.pad hc.2.2 1).mono e1
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := Ue ++ [c.2.2]) (y := one) (n := 5))
    (fun vs hv => ⟨hc.mono (by ext_tac), hUe5.mono hv, hone.mono hv⟩) fun B vs2 e2 hB => ?_
  have hB5 : LV vs2 (B.take 5) 5 (2 ^ 128 + asUe w) :=
    (hB.take 5 (by norm_num) (by norm_num at hUe4 ⊢; omega)).eq (by omega)
  cases ng
  · simp only [Bool.false_eq_true, ite_false]
    have hZo5 : LV vs2 (Zo ++ [c.2.2]) 5 (asZo w) := (hZo.pad hc.2.2 1).mono (by ext_tac)
    refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := B.take 5) (y := Zo ++ [c.2.2]) (n := 5))
      (fun vs hv => ⟨hc.mono (by ext_tac), hB5.mono hv, hZo5.mono hv⟩) fun F vs3 e3 hF => ?_
    refine Spec.ret fun vs hv => ((hF.mono hv).take 5 (by norm_num) (by norm_num at hUe4 hZo4 ⊢; omega)).eq ?_
    unfold asF; simp
  · simp only [ite_true]
    refine Spec.gen_step (gConst_spec ρ₀ (c := 3) (n := 4) (by norm_num)) (fun _ _ => trivial)
      fun t vs3 e3 ht => ?_
    refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := Zo) (y := t) (n := 4))
      (fun vs hv => ⟨hc.mono (by ext_tac), hZo.mono (by ext_tac), ht.mono hv⟩) fun Zt vs4 e4 hZt => ?_
    refine Spec.last (gSubSat_spec ρ₀ (c := c) (x := B.take 5) (y := Zt) (n := 5))
      (fun vs hv => ⟨hc.mono (by ext_tac), hB5.mono (by ext_tac), (hZt.mono hv)⟩) fun o vs _ h => ?_
    exact h.eq (by unfold asF; simp)

/-- The tail. -/
theorem gASTail_spec (ρ₀ : Env Γ₀) (ng : Bool) {c : ℕ × ℕ × ℕ} {E : ℕ} {P F : List ℕ} {w : ℕ}
    (hok : ASOK ng w) :
    Spec ρ₀ (gASTail ng c E P F) (fun vs => Cst vs c ∧ Has vs E (ow (arcE w)) ∧
        LV vs P 6 (arcM w * asLN) ∧ LV vs F 5 (asF ng w))
      (fun o vs => Has vs o (ow (asW ng w))) := by
  have ht1 := hok.t1
  have ht2 := hok.t2
  have he1 := hok.e1
  have he2 := hok.e2
  unfold gASTail
  refine Spec.start fun vs0 ⟨hc, hE, hP, hF⟩ => ?_
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := P) (b := F) (na := 6) (nb := 5)
      (va := arcM w * asLN) (vb := asF ng w) (by norm_num) 5 (r := 19) (by norm_num) 5
      (by have : asT ng w < 2 ^ 160 := by omega
          unfold asT at this; simpa using this))
    (fun vs hv => ⟨hc.mono hv, hP.mono hv, hF.mono hv⟩) fun T vs1 e1 hT => ?_
  have hT' : LV vs1 T 5 (asT ng w) := hT.eq (by unfold asT; simp)
  have hT4 := hT'.limb (k := 4) (by norm_num)
  refine Spec.emit_step (w := ow (asB ng w)) (fun vs hv => by
      rw [sem_shr (hT4.mono hv), ow_shr (by omega)]
      congr 1; unfold asB; omega) fun bg vs2 e2 hbg => ?_
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := T) (nx := 5) (vx := asT ng w) 0 (r := 1) (by norm_num) 5
      (by norm_num; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hT'.mono (by ext_tac)⟩) fun T1 vs3 e3 hT1 => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := bg) (w := ow (asB ng w)) (x := T1) (y := T) (n := 5)
      (vx := asT ng w / 2 ^ (32 * 0 + 1)) (vy := asT ng w))
    (fun vs hv => ⟨hbg.mono (by ext_tac), hT1.mono hv, hT'.mono (by ext_tac)⟩) fun N vs4 e4 hN => ?_
  have hB2 : asB ng w < 2 ^ 64 := by unfold asB; omega
  rw [ow_toNat hB2, show asT ng w / 2 ^ (32 * 0 + 1) = asT ng w / 2 by norm_num] at hN
  have hN' : LV vs4 N 5 (asN ng w) := hN
  refine Spec.emit_step (w := ow 514) (fun _ _ => rfl) fun k vs5 e5 hk => ?_
  refine Spec.emit_step (w := ow (arcE w + 514))
    (fun vs hv => by rw [sem_add (hE.mono (by ext_tac)) (hk.mono hv), ow_add]) fun i0 vs6 e6 hi0 => ?_
  refine Spec.emit_step (w := ow (arcE w + 514 + asB ng w))
    (fun vs hv => by rw [sem_add (hi0.mono hv) (hbg.mono (by ext_tac)), ow_add]) fun ie vs7 e7 hie => ?_
  have hR4 : LV vs7 (N.take 4) 4 (asN ng w % 2 ^ 128) :=
    ⟨Limbs.take (hN'.mono (by ext_tac)).1 4, by simp [hN'.2.1],
      by rw [lval_take (hN'.mono (by ext_tac)).1, (hN'.mono (by ext_tac)).2.2]⟩
  have hR6 : LV vs7 (N.take 4 ++ [c.2.2, c.2.2]) 6 (asN ng w % 2 ^ 128) :=
    hR4.pad (hc.2.2.mono (by ext_tac)) 2
  have hBle : asB ng w ≤ 1 := by unfold asB; omega
  refine Spec.gen_step (gOut_spec ρ₀ (R := N.take 4 ++ [c.2.2, c.2.2]) (ie := ie)
      (IE := arcE w + 514 + asB ng w) hR6.2.1 (by omega) (by omega))
    (fun vs hv => ⟨Limbs.mono hR6.1 hv, by rw [lval_mono hR6.1 hv, hR6.2.2]; omega, hie.mono hv⟩)
    fun o vs8 e8 ⟨ho, _⟩ => ?_
  rw [lval_mono hR6.1 e8, hR6.2.2] at ho
  cases ng
  · simp only [Bool.false_eq_true, ite_false]
    exact Spec.ret fun vs hv => by unfold asW; simpa using ho.mono hv
  · simp only [ite_true]
    refine Spec.emit_step (w := ow (2 ^ 63)) (fun _ _ => rfl) fun sb vs9 e9 hsb => ?_
    refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
      (fun vs hv => ⟨sem_add (ho.mono (by ext_tac)) (hsb.mono hv), trivial⟩)
      fun r vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
    rw [ow_add]; unfold asW; simp

/-- **The accurate path on `|x| < 1/32` computes its model.** -/
theorem gAS_spec (ρ₀ : Env Γ₀) (ng : Bool) {xb w : ℕ} (hok : ASOK ng w) :
    Spec ρ₀ (gAS ng xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (asW ng w))) := by
  unfold gAS
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gASHead_spec ρ₀ (xb := xb) hok.lt hok.e2) (fun vs hv => hx.mono hv)
    fun h vs1 e1 ⟨hc, hE, hP, hUe, hZo⟩ => ?_
  refine Spec.gen_step (gASF_spec ρ₀ ng (c := h.1) (Ue := h.2.2.2.1) (Zo := h.2.2.2.2) (w := w))
    (fun vs hv => ⟨hc.mono hv, hUe.mono hv, hZo.mono hv⟩) fun F vs2 e2 hF => ?_
  exact Spec.last (gASTail_spec ρ₀ ng hok)
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono (by ext_tac), hP.mono (by ext_tac), hF.mono hv⟩)
    fun _ _ _ h => h

theorem a64Out_le {R : ℕ} (ie' : ℕ) (hR : R < 2 ^ 128) : a64Out R ie' ≤ 2 ^ 53 + (ie' - 1026) * 2 ^ 52 := by
  have hJ : R / 2 ^ 75 < 2 ^ 53 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega
  unfold a64Out
  simp only
  have h1 := Nat.div_le_self (2 ^ 53 + R / 2 ^ 75) (2 ^ (if 1026 ≤ ie' then 0 else 1026 - ie'))
  have h2 : (if 1026 ≤ ie' then ie' - 1026 else 0) * 2 ^ 52 ≤ (ie' - 1026) * 2 ^ 52 :=
    Nat.mul_le_mul_right _ (by split_ifs <;> omega)
  omega

/-- The output word is a word. -/
theorem asW_lt {ng : Bool} {w : ℕ} (hok : ASOK ng w) : asW ng w < 2 ^ 64 := by
  have h := a64Out_le (R := asN ng w % 2 ^ 128) (arcE w + 514 + asB ng w) (Nat.mod_lt _ (by positivity))
  have hB : asB ng w ≤ 1 := by have := hok.t2; unfold asB; omega
  have he := hok.e2
  have h3 : (arcE w + 514 + asB ng w - 1026) * 2 ^ 52 ≤ 1018 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  unfold asW
  split_ifs <;> omega

end Mathri.Exp10m1
