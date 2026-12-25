/-
The truncating tiny accurate path of the binary64 `exp2m1_in`, `0 < |x| < 2^-53`, as straight-line
word programs, proved to compute their Nat models: `cr`'s (`Mathri.Exp2m1.gT0`, `gT1`, `gT2P`,
`gT2N`) with truncations in place of the roundings:

- `gT0Z`, `|x| < 2^-1021`: `⌊⌊m·L/2^127⌋/2⌋ = ⌊m·L/2^128⌋` with the sign (`tw0Z`), `|x|·log 2`
  truncated on the grid of `2^-1074` (`±0` for `m = 1`);
- `gT1Z`, `gT2PZ`, `gT2NZ`: `atan`'s truncating output (`Mathri.Atan.gArcOutZ`), then the scaling
  (`tw1Z`, `tw2Z`).

Copies of `cr`'s programs and proofs with the output changed.
-/
module

public import Mathri.Exp2m1.F64.CR.LinTiny
public import Mathri.Atan.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.IR.Lin FloatLib.Floats
open Mathri.Atan (aF arcA arcE arcM arcS arcOutZ gDec gDec_spec arcE_lt arcM_lt gArcOutZ gArcOutZ_spec)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The models -/

/-- `|x| < 2^-1021`: the word of the truncation. -/
def tw0Z (w : ℕ) : ℕ := (if arcS w then 2 ^ 63 else 0) + w % 2 ^ 53 * wL128 / 2 ^ 127 / 2

/-- `2^-1021 ≤ |x| < 2^-128`: the word of the truncation. -/
def tw1Z (w : ℕ) : ℕ := tScale w (arcOutZ (tV0 w) (arcS w))

/-- `2^-128 ≤ |x| < 2^-53`: the word of the truncation. -/
def tw2Z (w : ℕ) : ℕ := tScale w (arcOutZ (tV2 w) (arcS w))

/-- What the scaled truncating outputs need: `V` in `atan`'s output range, the result's exponent
above `1023 - e`. -/
structure TOutZOK (w V : ℕ) : Prop where
  lt : w < 2 ^ 64
  v1 : 2 ^ 134 ≤ V
  v2 : V < 2 ^ 192
  k : (1023 - arcE w) * 2 ^ 52 ≤ arcOutZ V (arcS w)

/-- What the truncating tiny paths with `T1`, `T2` need. -/
structure T2ZOK (w : ℕ) : Prop where
  out : TOutZOK w (tV2 w)
  e : arcE w < 970

/-! ## `|x| < 2^-1021` -/

/-- `|x| < 2^-1021`, truncated, from the word `xb` of `x`. -/
def gT0Z (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "|x| < 2^-1021: the result word is |x| * log 2 on the grid of 2^-1074,"
    (Gen.noted "truncated, plus sign"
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
  let n ⇐ Gen.noted "Drop the last bit (truncate) and put the sign back"
    (Gen.emit (.shr pw 1))
  let sg ⇐ Gen.emit (.shr xb 63)
  let ss ⇐ Gen.emit (.shl sg 63)
  Gen.emit (.add n ss)

theorem tw0Z_lt (w : ℕ) : tw0Z w < 2 ^ 64 := by
  have h1 : w % 2 ^ 53 * wL128 / 2 ^ 127 < 2 ^ 54 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc w % 2 ^ 53 * wL128 < 2 ^ 53 * 2 ^ 128 :=
          Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt _ (by norm_num)) wL128_lt.le (by positivity)
      _ = 2 ^ 54 * 2 ^ 127 := by norm_num
  unfold tw0Z; split_ifs <;> omega

theorem gT0Z_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) :
    Spec ρ₀ (gT0Z xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (tw0Z w))) := by
  unfold gT0Z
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
  refine Spec.emit_step (w := ow (p / 2))
    (fun vs hv => by rw [sem_shr (hpw.mono hv), ow_shr (by omega)]; rfl) fun n vs11 e11 hn => ?_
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
  rw [ow_add, tw0Z, Nat.add_comm]

/-! ## `2^-1021 ≤ |x| < 2^-128` -/

/-- `2^-1021 ≤ |x| < 2^-128`, truncated, from the word `xb` of `x`. -/
def gT1Z (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "2^-1021 <= |x| < 2^-128: the x^2 term is negligible; V0 = M * log 2 (2^190"
    (Gen.noted "scale),"
      (gCst))
  let d ⇐ gDec c xb
  let V ⇐ gV0 c d.2.2.2.1
  let o ⇐ Gen.noted "Convert (truncating) V0 to binary64, then scale by 2^-(1023 - e), e the"
    (Gen.noted "exponent of x"
      (gArcOutZ c V d.2.2.2.2))
  gScale c o d.2.1

theorem gT1Z_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : TOutZOK w (tV0 w)) :
    Spec ρ₀ (gT1Z xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (tw1Z w))) := by
  unfold gT1Z
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hok.lt) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun d vs2 e2 ⟨_, hE, _, hm, hs⟩ => ?_
  refine Spec.gen_step (gV0_spec ρ₀ (c := c) (w := w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hm.mono hv⟩) fun V vs3 e3 hV => ?_
  refine Spec.gen_step (gArcOutZ_spec ρ₀ (c := c) (V := V) (Vv := tV0 w) (arcS w) hok.v1 hok.v2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono hv, hs.mono (by ext_tac)⟩) fun o vs4 e4 ho => ?_
  exact Spec.last (gScale_spec ρ₀ (c := c) (Mathri.Atan.arcOutZ_lt hok.v1 hok.v2 _) (arcE_lt w) hok.k)
    (fun vs hv => ⟨hc.mono (by ext_tac), ho.mono hv, hE.mono (by ext_tac)⟩) fun _ _ _ h => h

/-! ## `2^-128 ≤ |x| < 2^-53` -/

/-- `2^-128 ≤ |x| < 2^-53`, `x > 0`, truncated. -/
def gT2PZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "2^-128 <= |x| < 2^-53, x > 0: V = V0 + T1 + T2 ~ (2^x - 1) * 2^(1023 - e)"
    (Gen.noted "* 2^190"
      (gCst))
  let o ⇐ gT2Parts c xb
  let A1 ⇐ gAdd c o.1 o.2.1
  let A2 ⇐ gAdd c (A1.take 6) o.2.2.1
  let r ⇐ gArcOutZ c (A2.take 6) c.2.2
  gScale c r o.2.2.2.1

/-- `2^-128 ≤ |x| < 2^-53`, `x < 0`, truncated. -/
def gT2NZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "2^-128 <= |x| < 2^-53, x < 0: V = V0 - T1 + T2 ~ (1 - 2^x) * 2^(1023 - e)"
    (Gen.noted "* 2^190"
      (gCst))
  let o ⇐ gT2Parts c xb
  let A1 ⇐ gAdd c o.1 o.2.2.1
  let V ⇐ gSubSat c (A1.take 6) o.2.1
  let r ⇐ gArcOutZ c V c.2.1
  gScale c r o.2.2.2.1

theorem gT2PZ_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : T2ZOK w) (hs : arcS w = false) :
    Spec ρ₀ (gT2PZ xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (tw2Z w))) := by
  unfold gT2PZ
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
  refine Spec.gen_step (gArcOutZ_spec ρ₀ (c := c) (Vv := tV2 w) (arcS w) hok.out.v1 hok.out.v2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hA2'.mono hv, by rw [hs]; exact hc.2.2.mono (by ext_tac)⟩)
    fun r vs5 e5 hr => ?_
  exact Spec.last (gScale_spec ρ₀ (c := c) (Mathri.Atan.arcOutZ_lt hok.out.v1 hok.out.v2 _) (arcE_lt w)
      hok.out.k)
    (fun vs hv => ⟨hc.mono (by ext_tac), hr.mono hv, hE.mono (by ext_tac)⟩) fun _ _ _ h => h

theorem gT2NZ_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : T2ZOK w) (hs : arcS w = true) :
    Spec ρ₀ (gT2NZ xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (tw2Z w))) := by
  unfold gT2NZ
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
  refine Spec.gen_step (gArcOutZ_spec ρ₀ (c := c) (Vv := tV2 w) (arcS w) hok.out.v1 hok.out.v2)
    (fun vs hv' => ⟨hc.mono (by ext_tac), (hV.eq hv).mono hv', by rw [hs]; exact hc.2.1.mono (by ext_tac)⟩)
    fun r vs5 e5 hr => ?_
  exact Spec.last (gScale_spec ρ₀ (c := c) (Mathri.Atan.arcOutZ_lt hok.out.v1 hok.out.v2 _) (arcE_lt w)
      hok.out.k)
    (fun vs hv => ⟨hc.mono (by ext_tac), hr.mono hv, hE.mono (by ext_tac)⟩) fun _ _ _ h => h

end Mathri.Exp2m1
