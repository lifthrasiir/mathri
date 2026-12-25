/-
The exponential of the accurate path of the correctly rounded binary64 `pow` as a straight-line
word program (`gPExp`), proved to compute `R = Mathri.Pow.paExp D Toff` from the 9 limbs of `Toff`.

`f = Toff mod 2^256` is the low 8 limbs; `i0`, `i1` and the 8 limbs of `v = f mod 2^244` come from
its top limb. `A0[i0]` and `A1[i1]` are read from tables of 8 limbs an entry. Every truncated
product `a·b/2^256` is the full product less its 8 low limbs. Horner's scheme (`gHorE`) runs on 8
limbs and needs every partial sum below `2^256` (`paHorELinOK`); `R1` and `R` are exact in 9 limbs.
-/
module

public import Mathri.Pow.F64.CR.LinT

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Log2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Horner -/

/-- A bound on `paHor v cs` for `v < 2^244`. -/
def eB : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: c' :: cs => c + eB (c' :: cs) / 2 ^ 12

/-- Every suffix of the coefficients has its bound below `2^256`. -/
def paHorELinOK : List ℕ → Bool
  | [] => true
  | c :: cs => decide (eB (c :: cs) < 2 ^ 256) && paHorELinOK cs

private theorem paHorELinOK_cons {c : ℕ} {cs : List ℕ} :
    paHorELinOK (c :: cs) = true ↔ eB (c :: cs) < 2 ^ 256 ∧ paHorELinOK cs = true := by
  simp [paHorELinOK]

private theorem paMul_le4096 {v : ℕ} (h : ℕ) (hv : v < 2 ^ 244) : paMul v h ≤ h / 2 ^ 12 := by
  unfold paMul
  calc v * h / 2 ^ 256 ≤ 2 ^ 244 * h / 2 ^ 256 := Nat.div_le_div_right (Nat.mul_le_mul_right _ hv.le)
    _ = h / 2 ^ 12 := by
      rw [show (2 : ℕ) ^ 256 = 2 ^ 244 * 2 ^ 12 by norm_num, Nat.mul_div_mul_left _ _ (by positivity)]

private theorem paHor_le_eB {v : ℕ} (hv : v < 2 ^ 244) : ∀ cs : List ℕ, paHor v cs ≤ eB cs
  | [] => le_refl _
  | [_] => le_refl _
  | c :: c' :: cs => by
      have ih := paHor_le_eB hv (c' :: cs)
      have h2 := paMul_le4096 (paHor v (c' :: cs)) hv
      have h3 := Nat.div_le_div_right (c := 2 ^ 12) ih
      simp only [paHor, eB]
      omega

/-- `paHor v cs` in 8 limbs, from the 8 limbs of `v`. -/
def gHorE (mask : ℕ) (v : List ℕ) : List ℕ → Gen (List ℕ)
  | [] => constLimbs 0 8
  | [c] => constLimbs c 8
  | c :: c' :: cs => do
      let h ⇐ gHorE mask v (c' :: cs)
      let m ⇐ mulLimbs mask v h
      let k ⇐ constLimbs c 8
      let s ⇐ addRow mask none k (m.drop 8)
      return s.take 8

private theorem gHorE_spec (ρ₀ : Env Γ₀) {mask : ℕ} (v : List ℕ) (hv8 : v.length = 8) :
    ∀ (cs : List ℕ), paHorELinOK cs = true →
      Spec ρ₀ (gHorE mask v cs)
        (fun vs => Has vs mask 0xffffffff ∧ Limbs vs v ∧ lval vs v < 2 ^ 244)
        (fun r vs => Limbs vs r ∧ r.length = 8 ∧ lval vs r = paHor (lval vs v) cs)
  | [], _ => by
      unfold gHorE
      refine Spec.conseq (constLimbs_spec ρ₀ 0 8) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3]; rfl⟩
  | [c], hl => by
      unfold gHorE
      have hc : c < 2 ^ 256 := by simp only [paHorELinOK, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1
      refine Spec.conseq (constLimbs_spec ρ₀ c 8) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3, paHor, Nat.mod_eq_of_lt (a := c) (by norm_num; omega)]⟩
  | c :: c' :: cs, hl => by
      unfold gHorE
      obtain ⟨hb, hl'⟩ := paHorELinOK_cons.1 hl
      refine Spec.start fun vs0 ⟨hm, hzl, hzv⟩ => ?_
      refine Spec.gen_step (gHorE_spec ρ₀ v hv8 (c' :: cs) hl')
        (fun vs hv => ⟨hm.mono hv, Limbs.mono hzl hv, by rwa [lval_mono hzl hv]⟩)
        fun h vs1 e1 ⟨hh1, hh2, hh3⟩ => ?_
      refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) v h (by rw [hv8, hh2]; norm_num))
        (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hzl (by ext_tac), Limbs.mono hh1 hv⟩)
        fun m vs2 e2 ⟨hm1, hm2, hm3⟩ => ?_
      rw [lval_mono hzl (by ext_tac), lval_mono hh1 e2, hh3, lval_mono hzl e1] at hm3
      rw [hv8, hh2] at hm2
      have hpl : Limbs vs2 (m.drop 8) := Limbs.drop hm1 8
      have hpv : lval vs2 (m.drop 8) = paMul (lval vs0 v) (paHor (lval vs0 v) (c' :: cs)) := by
        rw [lval_drop hm1, hm3]; rfl
      have hpn : (m.drop 8).length = 8 := by simp [hm2]
      refine Spec.gen_step (constLimbs_spec ρ₀ c 8) (fun _ _ => trivial)
        fun k vs3 e3 ⟨hk1, hk2, hk3⟩ => ?_
      have hc : c < 2 ^ (32 * 8) := by simp only [eB] at hb; norm_num; omega
      rw [Nat.mod_eq_of_lt hc] at hk3
      refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) k (m.drop 8)
          (by rw [hk2, hpn]))
        (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hk1 hv, Limbs.mono hpl (by ext_tac)⟩)
        fun s vs4 e4 ⟨hs1, hs2, hs3⟩ => ?_
      rw [lval_mono hk1 e4, hk3, lval_mono hpl (by ext_tac), hpv,
        show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hs3
      refine Spec.ret fun vs hv => ?_
      set A := lval vs0 v with hA
      have hHb : paHor A (c' :: cs) ≤ eB (c' :: cs) := paHor_le_eB hzv _
      have hp := paMul_le4096 (paHor A (c' :: cs)) hzv
      have hlt : c + paMul A (paHor A (c' :: cs)) < 2 ^ (32 * 8) := by
        have h3 := Nat.div_le_div_right (c := 2 ^ 12) hHb
        simp only [eB] at hb; norm_num; omega
      refine ⟨Limbs.mono (Limbs.take hs1 8) hv, by simp [hs2, hk2], ?_⟩
      rw [lval_mono (Limbs.take hs1 8) hv, lval_take hs1, hs3, Nat.mod_eq_of_lt hlt,
        lval_mono hzl (show Ext vs0 vs by ext_tac)]
      rfl

/-! ## The exponential -/

/-- The fields of `Toff`: `f = Toff mod 2^256` from its limbs. -/
private theorem toff_fields (T : ℕ) :
    T % 2 ^ 224 + 2 ^ 224 * (T / 2 ^ 224 % 2 ^ 32 % 2 ^ 20) = T % 2 ^ 256 % 2 ^ 244 ∧
      T / 2 ^ 224 % 2 ^ 32 / 2 ^ 26 = T % 2 ^ 256 / 2 ^ 250 ∧
      T / 2 ^ 224 % 2 ^ 32 / 2 ^ 20 % 2 ^ 6 = T % 2 ^ 256 / 2 ^ 244 % 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- `R` from the 9 limbs of `Toff`, in 9 limbs, with `hor` a program of Horner's scheme on `D.E`
(`gHorE`, or one that calls a C function per step). -/
def gPExpG (hor : List ℕ → Gen (List ℕ)) (mask : ℕ) (D : PAccData) (Tf : List ℕ) :
    Gen (List ℕ) := do
  let i0 ⇐ Gen.noted "f = Tf mod 2^256 is the low 8 limbs. Split its top" <|
      Gen.noted "limb: f = i0 * 2^250 + i1 * 2^244 + v" <|
      Gen.emit (.shr (Tf.getD 7 0) 26)
  let s20 ⇐ Gen.emit (.shr (Tf.getD 7 0) 20)
  let c63 ⇐ Gen.emit (.const (ow (2 ^ 6 - 1)))
  let i1 ⇐ Gen.emit (.and s20 c63)
  let cV ⇐ Gen.emit (.const (ow (2 ^ 20 - 1)))
  let v7 ⇐ Gen.emit (.and (Tf.getD 7 0) cV)
  let c8 ⇐ Gen.noted "\nTable factors, 8 limbs per entry:" <|
      Gen.noted "t0 = (2^(i0/64) - 1) * 2^256, t1 = (2^(i1/4096) - 1) * 2^256" <|
      Gen.emit (.const (ow 8))
  let b0 ⇐ Gen.emit (.mul i0 c8)
  let t0 ⇐ tabLimbs "" (limbTab D.A0 8 512) b0 0 8
  let b1 ⇐ Gen.emit (.mul i1 c8)
  let t1 ⇐ tabLimbs "" (limbTab D.A1 8 512) b1 0 8
  let H ⇐ Gen.noted "\nPolynomial: pm / 2^256 ~ 2^(v / 2^256) - 1," <|
      Gen.noted "Taylor series by Horner's scheme," <|
      Gen.noted "every product truncated" <|
      hor (Tf.take 7 ++ [v7])
  let pm ⇐ mulLimbs mask (Tf.take 7 ++ [v7]) H
  let m1 ⇐ Gen.noted "\nR1 = (1 + t0)(1 + t1) - 1 = t0 + t1 + t0 t1, in 9 limbs" <|
      mulLimbs mask t0 t1
  let zr ⇐ Gen.emit (.const 0)
  let s1 ⇐ addRow mask none t0 t1
  let R1 ⇐ addRow mask none s1 (m1.drop 8 ++ [zr])
  let m2 ⇐ Gen.noted "\nR = (1 + R1)(1 + p) - 1 = R1 + p + R1 p, where p is the polynomial value" <|
      mulLimbs mask (R1.take 9) (pm.drop 8 ++ [zr])
  let s2 ⇐ addRow mask none (R1.take 9) (pm.drop 8 ++ [zr])
  let R ⇐ addRow mask none (s2.take 9) ((m2.drop 8).take 9)
  return R.take 9

private theorem paMul_lt {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : paMul a b < 2 ^ 256 := by
  unfold paMul
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc a * b < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' ha hb

private theorem paMul_lt' {a b : ℕ} (ha : a < 2 ^ 288) (hb : b < 2 ^ 256) : paMul a b < 2 ^ 288 := by
  unfold paMul
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc a * b < 2 ^ 288 * 2 ^ 256 := Nat.mul_lt_mul'' ha hb

/-- **The exponential as a word program**, for any program of Horner's scheme. -/
theorem gPExpG_spec (ρ₀ : Env Γ₀) {hor : List ℕ → Gen (List ℕ)} {mask : ℕ} {D : PAccData}
    (hhor : ∀ v : List ℕ, v.length = 8 → Spec ρ₀ (hor v)
      (fun vs => Has vs mask 0xffffffff ∧ Limbs vs v ∧ lval vs v < 2 ^ 244)
      (fun r vs => Limbs vs r ∧ r.length = 8 ∧ lval vs r = paHor (lval vs v) D.E))
    (hA0 : ∀ i < 64, D.A0.getD i 0 < 2 ^ 256) (hA1 : ∀ i < 64, D.A1.getD i 0 < 2 ^ 256)
    {Tf : List ℕ} (hTf : Tf.length = 9) :
    Spec ρ₀ (gPExpG hor mask D Tf) (fun vs => Has vs mask 0xffffffff ∧ Limbs vs Tf)
      (fun o vs => Limbs vs o ∧ o.length = 9 ∧ lval vs o = paExp D (lval vs Tf) ∧
        lval vs o < 7 * 2 ^ 256) := by
  unfold gPExpG
  refine Spec.start fun vs0 ⟨hm, hT⟩ => ?_
  set TV := lval vs0 Tf with hTV
  have hTlt : TV < 2 ^ 288 := by have := lval_lt hT; rwa [hTf] at this
  have h7 := limbs_has hT (k := 7) (by omega)
  have v7 : (vs0.getD (Tf.getD 7 0) 0).toNat = TV / 2 ^ 224 % 2 ^ 32 := lval_limb hT (by omega)
  set L7 := vs0.getD (Tf.getD 7 0) 0 with hL7
  have hL7e : L7 = ow (TV / 2 ^ 224 % 2 ^ 32) := BitVec.eq_of_toNat_eq (by rw [v7, ow_toNat (by omega)])
  rw [hL7e] at h7
  obtain ⟨fv, fi0, fi1⟩ := toff_fields TV
  set f := TV % 2 ^ 256 with hf
  refine Spec.emit_step (w := ow (f / 2 ^ 250))
    (fun vs hv => by rw [sem_shr (h7.mono hv), ow_shr (by omega), fi0]) fun i0 vs1 e1 hi0 => ?_
  refine Spec.emit_step (w := ow (TV / 2 ^ 224 % 2 ^ 32 / 2 ^ 20))
    (fun vs hv => by rw [sem_shr (h7.mono (by ext_tac)), ow_shr (by omega)]) fun s20 vs2 e2 hs20 => ?_
  refine Spec.emit_step (w := ow (2 ^ 6 - 1)) (fun _ _ => rfl) fun c63 vs3 e3 hc63 => ?_
  refine Spec.emit_step (w := ow (f / 2 ^ 244 % 64))
    (fun vs hv => by rw [sem_and (hs20.mono (by ext_tac)) (hc63.mono hv), ow_and (by omega) (by norm_num), fi1])
    fun i1 vs4 e4 hi1 => ?_
  refine Spec.emit_step (w := ow (2 ^ 20 - 1)) (fun _ _ => rfl) fun cV vs5 e5 hcV => ?_
  refine Spec.emit_step (w := ow (TV / 2 ^ 224 % 2 ^ 32 % 2 ^ 20))
    (fun vs hv => by rw [sem_and (h7.mono (by ext_tac)) (hcV.mono hv), ow_and (by omega) (by norm_num)])
    fun v7w vs6 e6 hv7 => ?_
  -- `v`
  set vl := Tf.take 7 ++ [v7w] with hvl
  have hvL : Limbs vs6 vl := Limbs.append (Limbs.mono (Limbs.take hT 7) (by ext_tac))
    (Limbs.of_has hv7 (by rw [ow_toNat (by omega)]; omega))
  have hvn : vl.length = 8 := by simp [hvl, hTf]
  have hvv : lval vs6 vl = f % 2 ^ 244 := by
    rw [hvl, lval_append, lval_mono (Limbs.take hT 7) (by ext_tac), lval_take hT, lval_single, hv7.2,
      ow_toNat (by omega)]
    simp only [List.length_take, hTf]
    rw [← fv]; rfl
  have hvlt : f % 2 ^ 244 < 2 ^ 244 := Nat.mod_lt _ (by positivity)
  -- the tables
  have hi0' : f / 2 ^ 250 < 64 := by omega
  have hi1' : f / 2 ^ 244 % 64 < 64 := Nat.mod_lt _ (by norm_num)
  refine Spec.emit_step (w := ow 8) (fun _ _ => rfl) fun c8 vs7 e7 hc8 => ?_
  refine Spec.emit_step (w := ow (f / 2 ^ 250 * 8))
    (fun vs hv => by rw [sem_mul (hi0.mono (by ext_tac)) (hc8.mono hv), ow_mul]) fun b0 vs8 e8 hb0 => ?_
  have vb0 : (ow (f / 2 ^ 250 * 8)).toNat = 8 * (f / 2 ^ 250) := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.A0 8 512) (base := b0) (b := ow (f / 2 ^ 250 * 8))
    (limbTab_lt D.A0 8 512) 0 8 (by rw [vb0, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb0.mono hv) fun t0 vs9 e9 ⟨ht01, ht02, ht03⟩ => ?_
  rw [vb0, Nat.add_zero, limbTab_val _ hi0' (by norm_num),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (hA0 _ hi0') (by norm_num))] at ht03
  refine Spec.emit_step (w := ow (f / 2 ^ 244 % 64 * 8))
    (fun vs hv => by rw [sem_mul (hi1.mono (by ext_tac)) (hc8.mono (by ext_tac)), ow_mul]) fun b1 vs10 e10 hb1 => ?_
  have vb1 : (ow (f / 2 ^ 244 % 64 * 8)).toNat = 8 * (f / 2 ^ 244 % 64) := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.A1 8 512) (base := b1) (b := ow (f / 2 ^ 244 % 64 * 8))
    (limbTab_lt D.A1 8 512) 0 8 (by rw [vb1, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb1.mono hv) fun t1 vs11 e11 ⟨ht11, ht12, ht13⟩ => ?_
  rw [vb1, Nat.add_zero, limbTab_val _ hi1' (by norm_num),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (hA1 _ hi1') (by norm_num))] at ht13
  set T0 := D.A0.getD (f / 2 ^ 250) 0 with hT0
  set T1 := D.A1.getD (f / 2 ^ 244 % 64) 0 with hT1
  have hT0lt : T0 < 2 ^ 256 := hA0 _ hi0'
  have hT1lt : T1 < 2 ^ 256 := hA1 _ hi1'
  -- the polynomial
  refine Spec.gen_step (hhor vl hvn)
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hvL (by ext_tac), by rw [lval_mono hvL (by ext_tac), hvv]; exact hvlt⟩)
    fun H vs12 e12 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono hvL (by ext_tac), hvv] at hH3
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) vl H (by rw [hvn, hH2]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hvL (by ext_tac), Limbs.mono hH1 hv⟩)
    fun pm vs13 e13 ⟨hpm1, hpm2, hpm3⟩ => ?_
  rw [lval_mono hvL (by ext_tac), hvv, lval_mono hH1 e13, hH3] at hpm3
  rw [hvn, hH2] at hpm2
  set PV := paMul (f % 2 ^ 244) (paHor (f % 2 ^ 244) D.E) with hPV
  have hPl : Limbs vs13 (pm.drop 8) := Limbs.drop hpm1 8
  have hPv : lval vs13 (pm.drop 8) = PV := by rw [lval_drop hpm1, hpm3]; rfl
  have hHlt : paHor (f % 2 ^ 244) D.E < 2 ^ 256 := by
    have := lval_lt hH1; rwa [hH2, hH3] at this
  have hPlt : PV < 2 ^ 256 := paMul_lt (lt_trans hvlt (by norm_num)) hHlt
  -- `R1`
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) t0 t1 (by rw [ht02, ht12]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono ht01 (by ext_tac), Limbs.mono ht11 (by ext_tac)⟩)
    fun m1 vs14 e14 ⟨hm11, hm12, hm13⟩ => ?_
  rw [lval_mono ht01 (by ext_tac), ht03, lval_mono ht11 (by ext_tac), ht13] at hm13
  rw [ht02, ht12] at hm12
  have hm1v : lval vs14 (m1.drop 8) = paMul T0 T1 := by rw [lval_drop hm11, hm13]; rfl
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs15 e15 hzr => ?_
  have hzl : Limbs vs15 [zr] := Limbs.of_has hzr (by decide)
  have hzv : lval vs15 [zr] = 0 := by rw [lval_single, hzr.2]; rfl
  have hM1l : Limbs vs15 (m1.drop 8 ++ [zr]) := Limbs.append (Limbs.mono (Limbs.drop hm11 8) (by ext_tac)) hzl
  have hM1v : lval vs15 (m1.drop 8 ++ [zr]) = paMul T0 T1 := by
    rw [lval_append, hzv, lval_mono (Limbs.drop hm11 8) (by ext_tac), hm1v]; ring
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) t0 t1 (by rw [ht02, ht12]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono ht01 (by ext_tac), Limbs.mono ht11 (by ext_tac)⟩)
    fun s1 vs16 e16 ⟨hs11, hs12, hs13⟩ => ?_
  rw [lval_mono ht01 (by ext_tac), ht03, lval_mono ht11 (by ext_tac), ht13,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hs13
  rw [ht02] at hs12
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) s1 (m1.drop 8 ++ [zr])
      (by rw [hs12]; simp [hm12]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hs11 hv, Limbs.mono hM1l (by ext_tac)⟩)
    fun R1 vs17 e17 ⟨hR11, hR12, hR13⟩ => ?_
  rw [lval_mono hs11 e17, hs13, lval_mono hM1l (by ext_tac), hM1v,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hR13
  rw [hs12] at hR12
  set R1V := T0 + T1 + paMul T0 T1 with hR1V
  have hR1lt : R1V < 3 * 2 ^ 256 := by have := paMul_lt hT0lt hT1lt; omega
  have hR1l : Limbs vs17 (R1.take 9) := Limbs.take hR11 9
  have hR1v : lval vs17 (R1.take 9) = R1V := by
    rw [lval_take hR11, hR13, Nat.mod_eq_of_lt (by omega)]
  have hR1n : (R1.take 9).length = 9 := by simp [hR12]
  -- `R`
  have hPzl : Limbs vs17 (pm.drop 8 ++ [zr]) :=
    Limbs.append (Limbs.mono hPl (by ext_tac)) (Limbs.mono hzl (by ext_tac))
  have hPzv : lval vs17 (pm.drop 8 ++ [zr]) = PV := by
    rw [lval_append, lval_mono hzl (by ext_tac), hzv, lval_mono hPl (by ext_tac), hPv]; ring
  have hPzn : (pm.drop 8 ++ [zr]).length = 9 := by simp [hpm2]
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) (R1.take 9) (pm.drop 8 ++ [zr])
      (by rw [hR1n, hPzn]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hR1l hv, Limbs.mono hPzl hv⟩)
    fun m2 vs18 e18 ⟨hm21, hm22, hm23⟩ => ?_
  rw [lval_mono hR1l e18, hR1v, lval_mono hPzl e18, hPzv] at hm23
  rw [hR1n, hPzn] at hm22
  have hm2v : lval vs18 (m2.drop 8) = paMul R1V PV := by rw [lval_drop hm21, hm23]; rfl
  have hm2lt : paMul R1V PV < 2 ^ 288 := paMul_lt' (by omega) hPlt
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) (R1.take 9) (pm.drop 8 ++ [zr])
      (by rw [hR1n, hPzn]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hR1l (by ext_tac), Limbs.mono hPzl (by ext_tac)⟩)
    fun s2 vs19 e19 ⟨hs21, hs22, hs23⟩ => ?_
  rw [lval_mono hR1l (by ext_tac), hR1v, lval_mono hPzl (by ext_tac), hPzv,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hs23
  rw [hR1n] at hs22
  have hs2l : Limbs vs19 (s2.take 9) := Limbs.take hs21 9
  have hs2v : lval vs19 (s2.take 9) = R1V + PV := by
    rw [lval_take hs21, hs23, Nat.mod_eq_of_lt (by omega)]
  have hm2l : Limbs vs19 ((m2.drop 8).take 9) := Limbs.mono (Limbs.take (Limbs.drop hm21 8) 9) (by ext_tac)
  have hm2v' : lval vs19 ((m2.drop 8).take 9) = paMul R1V PV := by
    rw [lval_take (Limbs.mono (Limbs.drop hm21 8) (by ext_tac)), lval_mono (Limbs.drop hm21 8) (by ext_tac),
      hm2v, Nat.mod_eq_of_lt hm2lt]
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) (s2.take 9) ((m2.drop 8).take 9)
      (by simp [hs22, hm22]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hs2l hv, Limbs.mono hm2l hv⟩)
    fun R vs20 e20 ⟨hR1, hR2, hR3⟩ => ?_
  rw [lval_mono hs2l e20, hs2v, lval_mono hm2l e20, hm2v',
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hR3
  have hRm : paMul R1V PV < 3 * 2 ^ 256 := by
    unfold paMul
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.mul_lt_mul'' hR1lt hPlt
  refine Spec.ret fun vs hv => ?_
  have hRv : lval vs (R.take 9) = R1V + PV + paMul R1V PV := by
    rw [lval_mono (Limbs.take hR1 9) hv, lval_take hR1, hR3, Nat.mod_eq_of_lt (by omega)]
  refine ⟨Limbs.mono (Limbs.take hR1 9) hv, by simp [hR2, hs22], ?_, by rw [hRv]; omega⟩
  rw [hRv, lval_mono hT (show Ext vs0 vs by ext_tac), ← hTV]
  rfl

/-- `R` from the 9 limbs of `Toff`, in 9 limbs. -/
def gPExp (mask : ℕ) (D : PAccData) (Tf : List ℕ) : Gen (List ℕ) :=
  gPExpG (fun v => gHorE mask v D.E) mask D Tf

/-- **The exponential as a word program.** -/
theorem gPExp_spec (ρ₀ : Env Γ₀) {mask : ℕ} {D : PAccData}
    (hA0 : ∀ i < 64, D.A0.getD i 0 < 2 ^ 256) (hA1 : ∀ i < 64, D.A1.getD i 0 < 2 ^ 256)
    (hE : paHorELinOK D.E = true) {Tf : List ℕ} (hTf : Tf.length = 9) :
    Spec ρ₀ (gPExp mask D Tf) (fun vs => Has vs mask 0xffffffff ∧ Limbs vs Tf)
      (fun o vs => Limbs vs o ∧ o.length = 9 ∧ lval vs o = paExp D (lval vs Tf) ∧
        lval vs o < 7 * 2 ^ 256) :=
  gPExpG_spec ρ₀ (fun v hv => gHorE_spec ρ₀ v hv D.E hE) hA0 hA1 hTf

end Mathri.Pow
