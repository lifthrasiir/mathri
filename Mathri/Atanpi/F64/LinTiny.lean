/-
The tiny range of the correctly rounded binary64 `atanpi` and `asinpi` (`|x| < 2^-60`, where
`f x = x/π` up to a relative `x²/3`) as one straight-line word program on the word `w` of `x`
(`gTiny`), proved to compute the word `tpOut z w` (`gTiny_spec`), and as MathriIR (`tinyIR`).

With `E` the exponent field, `|x| = K·2^(e₀)` for the integer `K < 2^54`: `K = w mod 2^52` and
`e₀ = -1074` for `E = 0`, `K = M`, `2M` for `E = 1`, `2` (`e₀ = -1074`), `K = M` and
`e₀ = E - 1075` above (`M = 2^52 + w mod 2^52`). The product `P = K·IP` by `IP = ⌊2^192/π⌋` gives
`T0 = ⌊P/2^189⌋`, and the cell of the grid of binary64 values and midpoints (`Mathri.F64.g54`) that
`P·2^(e₀-192)` lies in:

    E < 3:    n = ⌊T0/4⌋                        (the subnormal grid, as integers)
    E ≥ 3:    n = (E + b - 3)·2^53 + ⌊T0/2^b⌋,  b = ⌊T0/2^54⌋ ∈ {0, 1}

The word of the rounding is `⌊(n + 1)/2⌋` to nearest (`z = false`) and `⌊n/2⌋` toward zero
(`z = true`), plus the sign bit of `w`.
-/
module

public import Mathri.Atan.F64.CR.LinDec
public import Mathri.Atan.F64.CR.LinAtan
public import Mathri.IR.LinLong

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.Atan FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The model on naturals -/

/-- `⌊2^192/π⌋`. -/
def tpIP : ℕ := 0x517cc1b727220a94fe13abe8fa9a6ee06db14acc9e21c820

/-- The integer `K` with `|x| = K·2^(e₀)`. -/
def tpK (w : ℕ) : ℕ :=
  if arcE w = 0 then w % 2 ^ 52 else if arcE w = 2 then 2 * arcM w else arcM w

/-- `⌊K·IP/2^189⌋`. -/
def tpT0 (w : ℕ) : ℕ := tpK w * tpIP / 2 ^ 189

/-- The cell index of `K·IP·2^(e₀-192)` (see the module documentation). -/
def tpN (w : ℕ) : ℕ :=
  if arcE w < 3 then tpT0 w / 4
  else (arcE w + tpT0 w / 2 ^ 54 - 3) * 2 ^ 53 + tpT0 w / 2 ^ (tpT0 w / 2 ^ 54)

/-- The output word: toward zero (`z`) or to nearest, with the sign of `w`. -/
def tpOut (z : Bool) (w : ℕ) : ℕ :=
  (tpN w + (if z then 0 else 1)) / 2 + (if arcS w then 2 ^ 63 else 0)

theorem tpK_lt (w : ℕ) : tpK w < 2 ^ 54 := by
  unfold tpK arcM; split_ifs <;> omega

theorem tpIP_lt : tpIP < 2 ^ 191 := by unfold tpIP; norm_num

theorem tpT0_lt (w : ℕ) : tpT0 w < 2 ^ 56 := by
  unfold tpT0
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc tpK w * tpIP < 2 ^ 54 * 2 ^ 191 :=
        Nat.mul_lt_mul_of_lt_of_le (tpK_lt w) tpIP_lt.le (by positivity)
    _ = 2 ^ 56 * 2 ^ 189 := by norm_num

theorem tpN_lt (w : ℕ) (hE : arcE w ≤ 1000) : tpN w < 2 ^ 63 := by
  have h0 := tpT0_lt w
  have h1 : tpT0 w / 2 ^ (tpT0 w / 2 ^ 54) ≤ tpT0 w := Nat.div_le_self _ _
  unfold tpN
  generalize hB : tpT0 w / 2 ^ 54 = B at *
  have hB3 : B ≤ 3 := by omega
  generalize tpT0 w / 2 ^ B = T at *
  generalize arcE w = E at *
  split_ifs <;> omega

/-! ## The program -/

/-- The tiny path on the word `xb`: to nearest (`z = false`) or toward zero (`z = true`). -/
def gTiny (z : Bool) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "\nx/pi for |x| < 2^-60, in integers: |x| = K * 2^e0, P = K * floor(2^192/pi)."
    (gCst)
  let d ⇐ gDec c xb
  let c52 ⇐
    Gen.noted "K: the significand (the fraction alone for a subnormal, 2*M for exponent field 2)."
    (Gen.emit (.const (ow (2 ^ 52))))
  let mm ⇐ Gen.emit (.sub d.2.2.1 c52)
  let K1 ⇐ Gen.emit (.sel d.2.1 d.2.2.1 mm)
  let M2 ⇐ Gen.emit (.add d.2.2.1 d.2.2.1)
  let c2 ⇐ Gen.emit (.const (ow 2))
  let d2 ⇐ Gen.emit (.xor d.2.1 c2)
  let K ⇐ Gen.emit (.sel d2 K1 M2)
  let k0 ⇐ Gen.emit (.and K c.1)
  let k1 ⇐ Gen.emit (.shr K 32)
  let IP ⇐ Gen.noted "\nT0 = floor(K * IP / 2^189), IP = floor(2^192/pi)."
    (constLimbs tpIP 6)
  let P ⇐ mulLimbs c.1 [k0, k1] IP
  let Q ⇐ gShr c P 5 29 2
  let qh ⇐ Gen.emit (.shl (Q.getD 1 0) 32)
  let T0 ⇐ Gen.emit (.add (Q.getD 0 0) qh)
  let b ⇐
    Gen.noted
      "\nn = cell of x/pi among doubles and midpoints; b = T0 >> 54 normalizes."
    (Gen.emit (.shr T0 54))
  let T ⇐ Gen.emit (.shrv T0 b)
  let nS ⇐ Gen.emit (.shr T0 2)
  let Eb ⇐ Gen.emit (.add d.2.1 b)
  let c3 ⇐ Gen.emit (.const (ow 3))
  let e3 ⇐ Gen.emit (.sub Eb c3)
  let s53 ⇐ Gen.emit (.shl e3 53)
  let nN ⇐ Gen.emit (.add s53 T)
  let lt ⇐ Gen.emit (.ltu d.2.1 c3)
  let n ⇐ Gen.emit (.sel lt nS nN)
  let cr ⇐ Gen.noted "\nRound: (n + 1)/2 to nearest, n/2 toward zero; then the sign bit of x."
    (Gen.emit (.const (ow (if z then 0 else 1))))
  let n1 ⇐ Gen.emit (.add n cr)
  let r ⇐ Gen.emit (.shr n1 1)
  let sgs ⇐ Gen.emit (.shl d.2.2.2.2 63)
  Gen.emit (.add r sgs)

private theorem bv_xor_two {E : ℕ} (hE : E < 2 ^ 11) :
    (0 < (ow E ^^^ ow 2).toNat) ↔ E ≠ 2 := by
  constructor
  · intro h e; subst e; simp at h
  · intro h
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 : ow E ^^^ ow 2 = 0 := BitVec.eq_of_toNat_eq (by simpa using h0)
    have h2 : ow E = ow 2 := by
      have := congrArg (· ^^^ ow 2) h1
      simpa [BitVec.xor_assoc] using this
    have := congrArg BitVec.toNat h2
    rw [ow_toNat (by omega), ow_toNat (by norm_num)] at this
    exact h this

/-- **The tiny path as a word program**, for an exponent field `E ≤ 1000`. -/
theorem gTiny_spec (ρ₀ : Env Γ₀) (z : Bool) {xb w : ℕ} (hw : w < 2 ^ 64) (hE : arcE w ≤ 1000) :
    Spec ρ₀ (gTiny z xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (tpOut z w))) := by
  unfold gTiny
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun d vs2 e2 ⟨_hix, hEw, hMw, _hml, hsg⟩ => ?_
  have hM := arcM_lt w
  have hE11 := arcE_lt w
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun c52 vs3 e3 hc52 => ?_
  refine Spec.emit_step (w := ow (w % 2 ^ 52))
    (fun vs hv => by
      rw [sem_sub (hMw.mono (by ext_tac)) (hc52.mono hv), ow_sub (by unfold arcM; omega) (by omega),
        show arcM w - 2 ^ 52 = w % 2 ^ 52 by unfold arcM; omega]) fun mm vs4 e4 hmm => ?_
  refine Spec.emit_step (w := ow (if arcE w = 0 then w % 2 ^ 52 else arcM w))
    (fun vs hv => by
      rewrite [sem_sel (hEw.mono (by ext_tac)) (hMw.mono (by ext_tac)) (hmm.mono hv), ow_toNat (by omega)]
      by_cases h : arcE w = 0
      · rw [ite_eq_right (by omega), ite_eq_left h]
      · rw [ite_eq_left (by omega), ite_eq_right h]) fun K1 vs5 e5 hK1 => ?_
  refine Spec.emit_step (w := ow (2 * arcM w))
    (fun vs hv => by rw [sem_add (hMw.mono (by ext_tac)) (hMw.mono (by ext_tac)), ow_add, two_mul])
    fun M2 vs6 e6 hM2 => ?_
  refine Spec.emit_step (w := ow 2) (fun _ _ => rfl) fun c2 vs7 e7 hc2 => ?_
  refine Spec.emit_step (w := ow (arcE w) ^^^ ow 2)
    (fun vs hv => by rw [sem_xor (hEw.mono (by ext_tac)) (hc2.mono hv)]) fun d2 vs8 e8 hd2 => ?_
  refine Spec.emit_step (w := ow (tpK w))
    (fun vs hv => by
      rewrite [sem_sel (hd2.mono hv) (hK1.mono (by ext_tac)) (hM2.mono (by ext_tac))]
      unfold tpK
      by_cases h2 : arcE w = 2
      · rw [ite_eq_right (by rw [bv_xor_two hE11]; exact not_not.2 h2), ite_eq_right (by omega), ite_eq_left h2]
      · rw [ite_eq_left ((bv_xor_two hE11).2 h2)]
        by_cases h0 : arcE w = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h2]) fun K vs9 e9 hK => ?_
  have hKl := tpK_lt w
  refine Spec.emit_step (w := ow (tpK w % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hK.mono hv) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun k0 vs10 e10 hk0 => ?_
  refine Spec.emit_step (w := ow (tpK w / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hK.mono (by ext_tac)), ow_shr (by omega)]) fun k1 vs11 e11 hk1 => ?_
  have hKLV : LV vs11 [k0, k1] 2 (tpK w) := by
    have h0 := LV.single (hk0.mono (by ext_tac : Ext vs10 vs11)) (Nat.mod_lt _ (by norm_num))
    have h1 := LV.single hk1 (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
    exact (h0.append h1).eq (by have := Nat.mod_add_div (tpK w) (2 ^ 32); omega)
  refine Spec.gen_step (gConst_spec ρ₀ (c := tpIP) (n := 6) (lt_of_lt_of_le tpIP_lt (by norm_num)))
    (fun _ _ => trivial) fun IP vs12 e12 hIP => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hKLV.mono (by ext_tac), hIP.mono hv⟩) fun P vs13 e13 hP => ?_
  have hT0 := tpT0_lt w
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 5 (r := 29) (by norm_num) 2
      (by show tpK w * tpIP / 2 ^ (32 * 5 + 29) < 2 ^ (32 * 2); exact lt_of_lt_of_le hT0 (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv⟩) fun Q vs14 e14 hQ => ?_
  have hQe : tpK w * tpIP / 2 ^ (32 * 5 + 29) = tpT0 w := rfl
  rw [hQe] at hQ
  have hq0 := hQ.limb (k := 0) (by norm_num)
  have hq1 := hQ.limb (k := 1) (by norm_num)
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one] at hq0 hq1
  have hq1' : tpT0 w / 2 ^ 32 % 2 ^ 32 = tpT0 w / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [hq1'] at hq1
  refine Spec.emit_step (w := ow (tpT0 w / 2 ^ 32 * 2 ^ 32))
    (fun vs hv => by rw [sem_shl (hq1.mono hv), ow_shl]) fun qh vs15 e15 hqh => ?_
  refine Spec.emit_step (w := ow (tpT0 w))
    (fun vs hv => by
      rw [sem_add (hq0.mono (by ext_tac)) (hqh.mono hv), ow_add]
      congr 1; have := Nat.mod_add_div (tpT0 w) (2 ^ 32); omega) fun T0 vs16 e16 hT0w => ?_
  refine Spec.emit_step (w := ow (tpT0 w / 2 ^ 54))
    (fun vs hv => by rw [sem_shr (hT0w.mono hv), ow_shr (by omega)]) fun b vs17 e17 hb => ?_
  have hb2 : tpT0 w / 2 ^ 54 < 4 := by omega
  refine Spec.emit_step (w := ow (tpT0 w / 2 ^ (tpT0 w / 2 ^ 54)))
    (fun vs hv => by
      rw [sem_shrv (hT0w.mono (by ext_tac)) (hb.mono hv), ow_toNat (by omega), Nat.mod_eq_of_lt (by omega),
        ow_shr (by omega)]) fun T vs18 e18 hT => ?_
  refine Spec.emit_step (w := ow (tpT0 w / 4))
    (fun vs hv => by rw [sem_shr (hT0w.mono (by ext_tac)), ow_shr (by omega)]; rfl)
    fun nS vs19 e19 hnS => ?_
  refine Spec.emit_step (w := ow (arcE w + tpT0 w / 2 ^ 54))
    (fun vs hv => by rw [sem_add (hEw.mono (by ext_tac)) (hb.mono (by ext_tac)), ow_add])
    fun Eb vs20 e20 hEb => ?_
  refine Spec.emit_step (w := ow 3) (fun _ _ => rfl) fun c3 vs21 e21 hc3 => ?_
  refine Spec.emit_step (w := ow (arcE w + tpT0 w / 2 ^ 54) - ow 3)
    (fun vs hv => by rw [sem_sub (hEb.mono (by ext_tac)) (hc3.mono hv)]) fun e3 vs22 e22 he3 => ?_
  refine Spec.emit_step (w := (ow (arcE w + tpT0 w / 2 ^ 54) - ow 3) <<< 53)
    (fun vs hv => by rw [sem_shl (he3.mono hv)]) fun s53 vs23 e23 hs53 => ?_
  refine Spec.emit_step (w := (ow (arcE w + tpT0 w / 2 ^ 54) - ow 3) <<< 53 +
      ow (tpT0 w / 2 ^ (tpT0 w / 2 ^ 54)))
    (fun vs hv => by rw [sem_add (hs53.mono hv) (hT.mono (by ext_tac))]) fun nN vs24 e24 hnN => ?_
  refine Spec.emit_step (w := if arcE w < 3 then 1 else 0)
    (fun vs hv => by
      rw [sem_ltu (hEw.mono (by ext_tac)) (hc3.mono (by ext_tac)), ow_toNat (by omega),
        ow_toNat (by norm_num)]) fun lt vs25 e25 hlt => ?_
  refine Spec.emit_step (w := ow (tpN w))
    (fun vs hv => by
      rewrite [sem_sel (hlt.mono hv) (hnS.mono (by ext_tac)) (hnN.mono (by ext_tac))]
      unfold tpN
      by_cases h3 : arcE w < 3
      · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left (by decide)]
      · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right (by decide)]
        rw [ow_sub (by omega) (by omega), ow_shl, ow_add]) fun n vs26 e26 hn => ?_
  have hN : tpN w < 2 ^ 63 := tpN_lt w hE
  refine Spec.emit_step (w := ow (if z then 0 else 1)) (fun _ _ => rfl) fun cr vs27 e27 hcr => ?_
  refine Spec.emit_step (w := ow (tpN w + (if z then 0 else 1)))
    (fun vs hv => by rw [sem_add (hn.mono (by ext_tac)) (hcr.mono hv), ow_add]) fun n1 vs28 e28 hn1 => ?_
  refine Spec.emit_step (w := ow ((tpN w + (if z then 0 else 1)) / 2))
    (fun vs hv => by rw [sem_shr (hn1.mono hv), ow_shr (by split <;> omega)]; rfl) fun r vs29 e29 hr => ?_
  refine Spec.emit_step (w := ow (if arcS w then 2 ^ 63 else 0))
    (fun vs hv => by
      rw [sem_shl (hsg.mono (by ext_tac))]
      split <;> rfl) fun sgs vs30 e30 hsgs => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨sem_add (hr.mono (by ext_tac)) (hsgs.mono hv), trivial⟩) fun o vs _ h =>
      ⟨h.1.1, h.1.2.trans (by rw [ow_add]; rfl)⟩

/-! ## MathriIR -/

/-- The tiny path on the input word `inp 0`. -/
def gTinyX (z : Bool) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gTiny z x

/-- The tiny path as MathriIR, on the word on top of the context. -/
def tinyIR (z : Bool) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gTinyX z 0).1 (gTinyX z 0).2

theorem tpOut_lt (z : Bool) (w : ℕ) (hE : arcE w ≤ 1000) : tpOut z w < 2 ^ 64 := by
  have hN := tpN_lt w hE
  unfold tpOut; split_ifs <;> omega

/-- **The tiny path in MathriIR**: on a word `w` with exponent field at most `1000`, the binary64
of word `tpOut z w`. -/
theorem tinyIR_eval (pool : ℕ → FloatLib.Floats.Binary32) (z : Bool) {Γ : List Ty} (ρ : Env Γ)
    {w : BitVec 64} (hw : ρ.word 0 = w) (hE : arcE w.toNat ≤ 1000) :
    (tinyIR z Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (tpOut z w.toNat) :=
  prog_eval pool ρ hw (tpOut_lt z _ hE) fun _ => gTiny_spec ρ z w.isLt hE

end Mathri.Atanpi
