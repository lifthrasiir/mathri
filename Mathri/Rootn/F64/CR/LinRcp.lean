/-
The reciprocal `Mathri.Rootn.rcp` as a straight-line word program (`gRcp`), on the word of
`D ∈ [2^62, 2^64)` and the word `qw` of `q0`, in 9 limbs:

    V₀: q0's significand (53 bits) in 3 limbs, shifted by `25 + (e - 1023)` bits (`shrWin` of the
        limbs shifted one up, by `7 - (e - 1023)`), above 6 zero limbs
    a step (`gRcpStep`): P = D·V (11 limbs), e = 2^333 - P or P - 2^333 (`subLimbs` both ways,
        selected on the borrow), c = ⌊V·|e|/2^333⌋ (`mulLimbs`, 10 limbs dropped, `shrWin` by 13),
        V ± c (selected)
-/
module

public import Mathri.IR.LinMul
public import Mathri.IR.LinWord
public import Mathri.Rootn.F64.CR.Rcp
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `V₀ = (2^52 + qw mod 2^52)·2^(217 + (qw/2^52 - 1023))` in 9 limbs. -/
def gRcp0 (mask zr qw : ℕ) : Gen (List ℕ) := do
  let cM ⇐ Gen.noted "V0 = 1/n estimate from q0 = qw: its 53-bit significand shifted into 9 limbs"
    (Gen.emit (.const 0xfffffffffffff))
  let m0 ⇐ Gen.emit (.and qw cM)
  let c52 ⇐ Gen.emit (.const 0x10000000000000)
  let m ⇐ Gen.emit (.or m0 c52)
  let lo ⇐ Gen.emit (.and m mask)
  let hi ⇐ Gen.emit (.shr m 32)
  let e ⇐ Gen.emit (.shr qw 52)
  let c1030 ⇐ Gen.emit (.const (ow 1030))
  -- `7 - (e - 1023)`: the shift of `m·2^32` down to `m·2^(25 + e - 1023)`
  let k ⇐ Gen.emit (.sub c1030 e)
  let W ⇐ shrWin mask k [zr, lo, hi, zr]
  return List.replicate 6 zr ++ W

/-- One Newton step: `rcpStep D V` in 9 limbs, from the 2 limbs `Dl` of `D` and the 9 limbs `V`. -/
def gRcpStep (mask one zr : ℕ) (Dl V : List ℕ) : Gen (List ℕ) := do
  let P ⇐ Gen.noted "\nNewton step: e = |2^333 - D*V|, then V +- floor(V*e / 2^333)"
    (mulLimbs mask Dl V)
  let C ⇐ constLimbs (2 ^ 333) 11
  let e1 ⇐ subLimbs mask one C P
  let e2 ⇐ subLimbs mask one P C
  -- `e1`'s top limb is `1` when `2^333 ≥ D·V`
  let pos := e1.getD 11 0
  let E ⇐ selLimbs pos (e1.take 9) (e2.take 9)
  let Q ⇐ mulLimbs mask V E
  let c13 ⇐ Gen.emit (.const (ow 13))
  let c ⇐ shrWin mask c13 (Q.drop 10 ++ [zr])
  let Vp ⇐ addRow mask none V (c ++ [zr])
  let Vm ⇐ subLimbs mask one V (c ++ [zr])
  selLimbs pos (Vp.take 9) (Vm.take 9)

/-- **The reciprocal** in 9 limbs, from the word `Dw` of `D` and the word `qw` of `q0`. -/
def gRcp (mask one Dw qw : ℕ) : Gen (List ℕ) := do
  let zr ⇐ Gen.noted "Reciprocal of D (in [2^62, 2^64)) in 9 limbs: estimate V0, three Newton steps"
    (Gen.emit (.const 0))
  let d0 ⇐ Gen.emit (.and Dw mask)
  let d1 ⇐ Gen.emit (.shr Dw 32)
  let V0 ⇐ gRcp0 mask zr qw
  let V1 ⇐ gRcpStep mask one zr [d0, d1] V0
  let V2 ⇐ gRcpStep mask one zr [d0, d1] V1
  gRcpStep mask one zr [d0, d1] V2

/-- Zero limbs have value `0`. -/
private theorem lval_zeros {vs : List (BitVec 64)} {zr : ℕ} (h : Has vs zr 0) : ∀ k,
    Limbs vs (List.replicate k zr) ∧ lval vs (List.replicate k zr) = 0
  | 0 => by simp [Limbs, lval]
  | k + 1 => by
      obtain ⟨h1, h2⟩ := lval_zeros h k
      have hv : (vs.getD zr 0).toNat = 0 := by rw [h.2]; rfl
      refine ⟨Limbs.cons.2 ⟨⟨h.1, by rw [hv]; norm_num⟩, h1⟩, ?_⟩
      simp only [List.replicate_succ, lval, h2, Nat.mul_zero, Nat.add_zero]
      exact hv

/-- `gRcp0` computes `rcp0`. -/
private theorem gRcp0_spec (ρ₀ : Env Γ₀) {mask zr qw Q : ℕ} (he1 : 1023 ≤ Q / 2 ^ 52)
    (he2 : Q / 2 ^ 52 ≤ 1025) (hQ : Q < 2 ^ 64) :
    Spec ρ₀ (gRcp0 mask zr qw)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs zr 0 ∧ Has vs qw (ow Q))
      (fun o vs => Limbs vs o ∧ o.length = 9 ∧ lval vs o = rcp0 Q) := by
  unfold gRcp0
  refine Spec.start fun vs0 ⟨hm, hz, hq⟩ => ?_
  obtain ⟨m, hmd⟩ : ∃ m, m = 2 ^ 52 + Q % 2 ^ 52 := ⟨_, rfl⟩
  have hQm : Q % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hm53 : m < 2 ^ 53 := by omega
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun cM vs1 e1 hcM => ?_
  refine Spec.emit_step (w := ow (Q % 2 ^ 52))
    (fun vs hv => by
      rw [sem_and (hq.mono (by ext_tac)) (hcM.mono hv), ow_and hQ (by norm_num)])
    fun m0 vs2 e2 hm0 => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun c52 vs3 e3 hc52 => ?_
  refine Spec.emit_step (w := ow m)
    (fun vs hv => by
      rw [sem_or (hm0.mono (by ext_tac)) (hc52.mono hv)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, ow_toNat (by omega), ow_toNat (by norm_num), ow_toNat (by omega), hmd,
        Nat.or_comm]
      have h1 := Nat.two_pow_add_eq_or_of_lt hQm 1
      rw [Nat.mul_one] at h1
      exact h1.symm)
    fun mr vs4 e4 hmr => ?_
  refine Spec.emit_step (w := ow (m % 2 ^ 32))
    (fun vs hv => by
      rw [sem_and (hmr.mono hv) (hm.mono (by ext_tac)), ow_and32 (by omega)])
    fun lo vs5 e5 hlo => ?_
  refine Spec.emit_step (w := ow (m / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hmr.mono (by ext_tac)), ow_shr (by omega)])
    fun hi vs6 e6 hhi => ?_
  refine Spec.emit_step (w := ow (Q / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hq.mono (by ext_tac)), ow_shr hQ])
    fun e vs7 e7 he => ?_
  refine Spec.emit_step (w := ow 1030) (fun _ _ => rfl) fun c1030 vs8 e8 hc => ?_
  refine Spec.emit_step (w := ow (1030 - Q / 2 ^ 52))
    (fun vs hv => by
      rw [sem_sub (hc.mono hv) (he.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun k vs9 e9 hk => ?_
  have hl1 : m % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hl2 : m / 2 ^ 32 < 2 ^ 32 := by omega
  have Lz : ∀ {vs}, Ext vs9 vs → Limbs vs [zr] := fun hv =>
    Limbs.of_has (hz.mono (by ext_tac)) (by norm_num)
  have Llo : ∀ {vs}, Ext vs9 vs → Limbs vs [lo] := fun hv =>
    Limbs.of_has (hlo.mono (by ext_tac)) (by rw [ow_toNat (by omega)]; exact hl1)
  have Lhi : ∀ {vs}, Ext vs9 vs → Limbs vs [hi] := fun hv =>
    Limbs.of_has (hhi.mono (by ext_tac)) (by rw [ow_toNat (by omega)]; exact hl2)
  have Lsrc : ∀ {vs}, Ext vs9 vs → Limbs vs [zr, lo, hi, zr] := fun hv =>
    (Lz hv).append ((Llo hv).append ((Lhi hv).append (Lz hv)))
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := mask) (k := k) (r := 1030 - Q / 2 ^ 52)
      (K := ow (1030 - Q / 2 ^ 52)) (ow_toNat (by omega)) (by omega) [zr, lo, hi, zr])
    (fun vs hv => ⟨hm.mono (by ext_tac), hk.mono hv, Lsrc hv⟩)
    fun W vs10 e10 ⟨hW1, hW2, hW3⟩ => ?_
  have hsrc : lval vs10 [zr, lo, hi, zr] = m * 2 ^ 32 := by
    have h0 : (vs10.getD zr 0).toNat = 0 := by rw [(hz.mono (by ext_tac)).2]; rfl
    have h1 : (vs10.getD lo 0).toNat = m % 2 ^ 32 := by
      rw [(hlo.mono (by ext_tac)).2, ow_toNat (by omega)]
    have h2 : (vs10.getD hi 0).toNat = m / 2 ^ 32 := by
      rw [(hhi.mono (by ext_tac)).2, ow_toNat (by omega)]
    simp only [lval, h0, h1, h2]; omega
  have hW : lval vs10 W = m * 2 ^ (Q / 2 ^ 52 - 998) := by
    rw [hW3, hsrc]
    have h1 : m * 2 ^ 32 / 2 ^ (1030 - Q / 2 ^ 52) = m * 2 ^ (Q / 2 ^ 52 - 998) := by
      have h2 : 2 ^ 32 = 2 ^ (Q / 2 ^ 52 - 998) * 2 ^ (1030 - Q / 2 ^ 52) := by
        rw [← pow_add]; congr 1; omega
      rw [h2, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [h1, Nat.mod_eq_of_lt]
    have h3 : 2 ^ (Q / 2 ^ 52 - 998) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc m * 2 ^ (Q / 2 ^ 52 - 998) < 2 ^ 53 * 2 ^ 27 :=
          Nat.mul_lt_mul_of_lt_of_le hm53 h3 (by positivity)
      _ ≤ _ := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by simp)
  refine Spec.ret fun vs hv => ?_
  have hzr := lval_zeros (hz.mono (by ext_tac : Ext vs0 vs)) 6
  have hWm := lval_mono hW1 hv
  refine ⟨hzr.1.append (hW1.mono hv), by rw [List.length_append, List.length_replicate, hW2]; rfl,
    ?_⟩
  rw [lval_append, hzr.2, hWm, hW, List.length_replicate, Nat.zero_add]
  unfold rcp0
  rw [← hmd, show 32 * 6 = 192 by norm_num, Nat.mul_left_comm, ← pow_add]
  congr 2; omega

/-- `gRcpStep` computes `rcpStep`, for `D·V` within `2^287` of `2^333`. -/
private theorem gRcpStep_spec (ρ₀ : Env Γ₀) {mask one zr D Vv : ℕ} {Dl V : List ℕ}
    (hDl : Dl.length = 2) (hV : V.length = 9) (hVv : Vv < 2 ^ 272)
    (h1 : D * Vv ≤ 2 ^ 333 + 2 ^ 287) (h2 : 2 ^ 333 ≤ D * Vv + 2 ^ 287) :
    Spec ρ₀ (gRcpStep mask one zr Dl V)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs zr 0 ∧ Limbs vs Dl ∧
        lval vs Dl = D ∧ Limbs vs V ∧ lval vs V = Vv)
      (fun o vs => Limbs vs o ∧ o.length = 9 ∧ lval vs o = rcpStep D Vv) := by
  unfold gRcpStep
  refine Spec.start fun vs0 ⟨hm, ho, hz, hLD, hDv, hLV, hVv'⟩ => ?_
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) Dl V (by rw [hDl, hV]; norm_num))
    (fun vs hv => ⟨hm.mono hv, hLD.mono hv, hLV.mono hv⟩) fun P vs1 e1 ⟨hP1, hP2, hP3⟩ => ?_
  rw [lval_mono hLD e1, lval_mono hLV e1, hDv, hVv'] at hP3
  rw [hDl, hV] at hP2
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 333) 11) (fun _ _ => trivial)
    fun C vs2 e2 ⟨hC1, hC2, hC3⟩ => ?_
  have hC : lval vs2 C = 2 ^ 333 := by
    rw [hC3, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by norm_num))]
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) C P (by rw [hC2, hP2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), ho.mono (by ext_tac), hC1.mono hv,
      hP1.mono (by ext_tac)⟩) fun d1 vs3 e3 ⟨hd11, hd12, hd13⟩ => ?_
  rw [hC2] at hd12
  rw [lval_mono hC1 e3, lval_mono hP1 (by ext_tac : Ext vs1 vs3), hC, hP3, hC2] at hd13
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) P C (by rw [hC2, hP2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), ho.mono (by ext_tac), hP1.mono (by ext_tac),
      hC1.mono (by ext_tac)⟩) fun d2 vs4 e4 ⟨hd21, hd22, hd23⟩ => ?_
  rw [hP2] at hd22
  rw [lval_mono hC1 (by ext_tac : Ext vs2 vs4), lval_mono hP1 (by ext_tac : Ext vs1 vs4), hC, hP3,
    hP2] at hd23
  -- the top limb of `d1`: `1` exactly when `D·V ≤ 2^333`
  obtain ⟨pos, hpos⟩ : ∃ pos : ℕ, pos = if D * Vv ≤ 2 ^ 333 then 1 else 0 := ⟨_, rfl⟩
  have hpos2 : pos < 2 ^ 64 := by rw [hpos]; split_ifs <;> norm_num
  have e352 : 2 ^ (32 * 11) = 2 ^ 352 := by norm_num
  have h287 : (2 : ℕ) ^ 287 < 2 ^ 288 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h288 : (2 : ℕ) ^ 288 ≤ 2 ^ 352 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have htop : lval vs3 d1 / 2 ^ (32 * 11) % 2 ^ 32 = pos := by
    rw [hpos]; split_ifs with h
    · rw [show lval vs3 d1 = (2 ^ 333 - D * Vv) + 2 ^ (32 * 11) * 1 by rw [e352] at hd13 ⊢; omega,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by rw [e352]; omega)]
      norm_num
    · rw [Nat.div_eq_of_lt (by rw [e352] at hd13 ⊢; omega)]; simp
  have hposH : Has vs4 (d1.getD 11 0) (ow pos) := by
    have h := limbs_has hd11 (k := 11) (by omega)
    have hv := lval_limb hd11 (k := 11) (by omega)
    exact Has.mono ⟨h.1, BitVec.eq_of_toNat_eq (by rw [hv, htop, ow_toNat hpos2])⟩ (by ext_tac)
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := d1.getD 11 0) (w := ow pos) (d1.take 9) (d2.take 9)
      (by rw [List.length_take, List.length_take, hd12, hd22]))
    (fun vs hv => ⟨hposH.mono hv, (hd11.take 9).mono (by ext_tac), (hd21.take 9).mono hv⟩)
    fun E vs5 e5 ⟨hE1, hE2, hE3⟩ => ?_
  rw [List.length_take, hd12] at hE2
  obtain ⟨a, had⟩ : ∃ a : ℕ, a = if D * Vv ≤ 2 ^ 333 then 2 ^ 333 - D * Vv else D * Vv - 2 ^ 333 :=
    ⟨_, rfl⟩
  have ha287 : a ≤ 2 ^ 287 := by rw [had]; split_ifs <;> omega
  have ha333 : a ≤ 2 ^ 333 :=
    ha287.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hE : lval vs5 E = a := by
    have e288 : 2 ^ (32 * 9) = 2 ^ 288 := by norm_num
    have ha288 : a < 2 ^ 288 := lt_of_le_of_lt ha287 h287
    have h64 : (2 : ℕ) ^ 352 = 2 ^ 64 * 2 ^ 288 := by rw [← pow_add]
    have hmod : ∀ x : ℕ, x = a + 2 ^ 352 → x % 2 ^ 288 = a := fun x hx => by
      rw [hx, h64, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha288]
    rw [hE3, ow_toNat hpos2, lval_mono (hd11.take 9) (by ext_tac : Ext vs3 vs5),
      lval_mono (hd21.take 9) (by ext_tac : Ext vs4 vs5), lval_take hd11, lval_take hd21, e288,
      hpos, had]
    rw [had] at hmod
    by_cases h : D * Vv ≤ 2 ^ 333
    · rw [ite_eq_left h, ite_eq_left (by norm_num), ite_eq_left h]
      rw [ite_eq_left h] at hmod
      exact hmod _ (by rw [e352] at hd13; omega)
    · rw [ite_eq_right h, ite_eq_right (by norm_num), ite_eq_right h]
      rw [ite_eq_right h] at hmod
      exact hmod _ (by rw [e352] at hd23; omega)
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) V E (by rw [hV, hE2]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), hLV.mono (by ext_tac), hE1.mono hv⟩)
    fun Qp vs6 e6 ⟨hQ1, hQ2, hQ3⟩ => ?_
  rw [lval_mono hLV (by ext_tac : Ext vs0 vs6), lval_mono hE1 e6, hVv', hE] at hQ3
  rw [hV, hE2] at hQ2
  have hQ2' : Qp.length = 18 := by rw [hQ2]; norm_num
  refine Spec.emit_step (w := ow 13) (fun _ _ => rfl) fun c13 vs7 e7 h13 => ?_
  have hsrc : ∀ {vs}, Ext vs7 vs → Limbs vs (Qp.drop 10 ++ [zr]) := fun hv =>
    ((hQ1.drop 10).mono (by ext_tac)).append (Limbs.of_has (hz.mono (by ext_tac)) (by norm_num))
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := mask) (k := c13) (r := 13) (K := ow 13)
      (ow_toNat (by norm_num)) (by norm_num) (Qp.drop 10 ++ [zr]))
    (fun vs hv => ⟨hm.mono (by ext_tac), h13.mono hv, hsrc hv⟩) fun c vs8 e8 ⟨hc1, hc2, hc3⟩ => ?_
  have hlen : (Qp.drop 10 ++ [zr]).length = 9 := by
    rw [List.length_append, List.length_drop, hQ2']; rfl
  have hcv : Vv * a / 2 ^ 333 ≤ Vv := by
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm (2 ^ 333)]; exact Nat.mul_le_mul_left _ ha333
  have hc : lval vs8 c = Vv * a / 2 ^ 333 := by
    have hz8 : (vs8.getD zr 0).toNat = 0 := by rw [(hz.mono (by ext_tac)).2]; rfl
    have hsum : lval vs8 (Qp.drop 10 ++ [zr]) = Vv * a / 2 ^ 320 := by
      rw [lval_append, lval_single, hz8, Nat.mul_zero, Nat.add_zero,
        lval_drop (hQ1.mono (by ext_tac)), lval_mono hQ1 (by ext_tac : Ext vs6 vs8), hQ3]
    have hsmall : Vv * a / 2 ^ 333 < 2 ^ 256 := by
      refine Nat.div_lt_of_lt_mul ?_
      have h3 : Vv * a < 2 ^ 272 * 2 ^ 287 :=
        Nat.mul_lt_mul_of_lt_of_le hVv ha287 (Nat.two_pow_pos 287)
      refine lt_of_lt_of_le h3 ?_
      rw [← pow_add 2 272 287, ← pow_add 2 333 256]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    have e256 : 32 * ((Qp.drop 10 ++ [zr]).length - 1) = 256 := by rw [hlen]
    rw [hc3, hsum, e256, Nat.div_div_eq_div_mul, ← pow_add 2 320 13]
    exact Nat.mod_eq_of_lt hsmall
  have hc2' : c.length = 8 := by rw [hc2, hlen]
  have hcz : ∀ {vs}, Ext vs8 vs →
      Limbs vs (c ++ [zr]) ∧ lval vs (c ++ [zr]) = Vv * a / 2 ^ 333 := by
    intro vs hv
    have hzv : Limbs vs [zr] := Limbs.of_has (hz.mono (by ext_tac)) (by norm_num)
    have hz8 : (vs.getD zr 0).toNat = 0 := by rw [(hz.mono (by ext_tac)).2]; rfl
    refine ⟨(hc1.mono hv).append hzv, ?_⟩
    rw [lval_append, lval_single, hz8, Nat.mul_zero, Nat.add_zero, lval_mono hc1 hv, hc]
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) V (c ++ [zr])
      (by rw [List.length_append, hc2', hV]; rfl))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, hLV.mono (by ext_tac), (hcz hv).1⟩)
    fun Vp vs9 e9 ⟨hp1, hp2, hp3⟩ => ?_
  rw [hV] at hp2
  rw [lval_mono hLV (by ext_tac : Ext vs0 vs9), (hcz e9).2, hVv'] at hp3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) V (c ++ [zr])
      (by rw [List.length_append, hc2', hV]; rfl))
    (fun vs hv => ⟨hm.mono (by ext_tac), ho.mono (by ext_tac), hLV.mono (by ext_tac),
      (hcz (by ext_tac)).1⟩) fun Vm vs10 e10 ⟨hn1, hn2, hn3⟩ => ?_
  rw [hV] at hn2
  rw [lval_mono hLV (by ext_tac : Ext vs0 vs10), (hcz (by ext_tac : Ext vs8 vs10)).2, hVv', hV]
    at hn3
  refine Spec.last (selLimbs_spec ρ₀ (c := d1.getD 11 0) (w := ow pos) (Vp.take 9) (Vm.take 9)
      (by rw [List.length_take, List.length_take, hp2, hn2]))
    (fun vs hv => ⟨hposH.mono (by ext_tac), (hp1.take 9).mono (by ext_tac), (hn1.take 9).mono hv⟩)
    fun o vs hv ⟨ho1, ho2, ho3⟩ => ?_
  refine ⟨ho1, by rw [ho2, List.length_take, hp2]; rfl, ?_⟩
  rw [ho3, ow_toNat hpos2, lval_mono (hp1.take 9) (by ext_tac : Ext vs9 vs),
    lval_mono (hn1.take 9) hv, lval_take hp1, lval_take hn1, hpos,
    show 2 ^ (32 * 9) = 2 ^ 288 by norm_num]
  have e288 : (2 : ℕ) ^ 272 + 2 ^ 272 ≤ 2 ^ 288 := by
    rw [show (2 : ℕ) ^ 288 = 2 ^ 16 * 2 ^ 272 by rw [← pow_add]]
    omega
  unfold rcpStep
  by_cases h : D * Vv ≤ 2 ^ 333
  · have ea : a = 2 ^ 333 - D * Vv := by rw [had, ite_eq_left h]
    rw [ite_eq_left h, ite_eq_left (by norm_num), ite_eq_left h, ← ea, hp3,
      show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · have ea : a = D * Vv - 2 ^ 333 := by rw [had, ite_eq_right h]
    have e2 : lval vs10 Vm = (Vv - Vv * a / 2 ^ 333) + 2 ^ 288 := by
      rw [show 2 ^ (32 * 9) = 2 ^ 288 by norm_num] at hn3; omega
    rw [ite_eq_right h, ite_eq_right (by norm_num), ite_eq_right h, ← ea, e2, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- What `gRcpStep_spec` needs of `V`, from the bound on `1 - D·V/2^333`. -/
private theorem rcp_nat {D V : ℕ} (hD : 2 ^ 62 ≤ D)
    (h : |1 - (D : ℝ) * V / 2 ^ 333| ≤ 1 / 2 ^ 51) :
    V < 2 ^ 272 ∧ D * V ≤ 2 ^ 333 + 2 ^ 287 ∧ 2 ^ 333 ≤ D * V + 2 ^ 287 := by
  have hP : (0 : ℝ) < 2 ^ 333 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e : (2 : ℝ) ^ 333 * (1 / 2 ^ 51) = 2 ^ 282 := by norm_num
  have hDV : |(D : ℝ) * V - 2 ^ 333| ≤ 2 ^ 282 := by
    have e1 : (D : ℝ) * V - 2 ^ 333 = -(2 ^ 333 * (1 - (D : ℝ) * V / 2 ^ 333)) := by
      field_simp; ring
    rw [e1, abs_neg, abs_mul, abs_of_pos hP, ← e]
    exact mul_le_mul_of_nonneg_left h hP.le
  have h87 : (2 : ℝ) ^ 282 ≤ 2 ^ 287 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨h3, h4⟩ := abs_le.1 hDV
  have u : (D : ℝ) * V ≤ 2 ^ 333 + 2 ^ 287 := by linarith only [h4, h87]
  have l : (2 : ℝ) ^ 333 ≤ D * V + 2 ^ 287 := by linarith only [h3, h87]
  refine ⟨?_, by exact_mod_cast u, by exact_mod_cast l⟩
  by_contra hc
  have hc' : 2 ^ 272 ≤ V := Nat.not_lt.1 hc
  have h5 : 2 ^ 62 * 2 ^ 272 ≤ D * V := Nat.mul_le_mul hD hc'
  have h6 : (2 : ℕ) ^ 333 + 2 ^ 287 < 2 ^ 62 * 2 ^ 272 := by
    rw [← pow_add, show 62 + 272 = 333 + 1 from rfl, pow_succ]
    have : (2 : ℕ) ^ 287 < 2 ^ 333 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  have u' : D * V ≤ 2 ^ 333 + 2 ^ 287 := by exact_mod_cast u
  omega

/-- **The reciprocal as a word program.** -/
theorem gRcp_spec (ρ₀ : Env Γ₀) {mask one Dw qw : ℕ} {D Q : ℕ} (hD1 : 2 ^ 62 ≤ D) (hD2 : D < 2 ^ 64)
    (hq : RcpQ0 D Q) (hQ : Q < 2 ^ 64) :
    Spec ρ₀ (gRcp mask one Dw qw)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs Dw (ow D) ∧ Has vs qw (ow Q))
      (fun o vs => Limbs vs o ∧ o.length = 9 ∧ lval vs o = rcp D Q) := by
  unfold gRcp
  refine Spec.start fun vs0 ⟨hm, ho, hD, hq'⟩ => ?_
  have b0 := rcp0_bound hq
  have b1 := rcpStep_bound hD2 b0
  have b2 := rcpStep_bound hD2 b1
  obtain ⟨n01, n02, n03⟩ := rcp_nat hD1 b0
  obtain ⟨n11, n12, n13⟩ := rcp_nat hD1 b1
  obtain ⟨n21, n22, n23⟩ := rcp_nat hD1 b2
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs1 e1 hz => ?_
  refine Spec.emit_step (w := ow (D % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hD.mono (by ext_tac)) (hm.mono (by ext_tac)), ow_and32 hD2])
    fun d0 vs2 e2 hd0 => ?_
  refine Spec.emit_step (w := ow (D / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hD.mono (by ext_tac)), ow_shr hD2])
    fun d1 vs3 e3 hd1 => ?_
  have hl1 : D % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hl2 : D / 2 ^ 32 < 2 ^ 32 := by omega
  have hDl : ∀ {vs}, Ext vs3 vs → Limbs vs [d0, d1] ∧ lval vs [d0, d1] = D := by
    intro vs hv
    have h0 : (vs.getD d0 0).toNat = D % 2 ^ 32 := by
      rw [(hd0.mono (by ext_tac)).2, ow_toNat (by omega)]
    have h1 : (vs.getD d1 0).toNat = D / 2 ^ 32 := by
      rw [(hd1.mono hv).2, ow_toNat (by omega)]
    refine ⟨?_, by simp only [lval, h0, h1]; omega⟩
    exact (Limbs.of_has (hd0.mono (by ext_tac)) (by rw [ow_toNat (by omega)]; exact hl1)).append
      (Limbs.of_has (hd1.mono hv) (by rw [ow_toNat (by omega)]; exact hl2))
  refine Spec.gen_step (gRcp0_spec ρ₀ (mask := mask) (zr := zr) (qw := qw) hq.1 hq.2.1 hQ)
    (fun vs hv => ⟨hm.mono (by ext_tac), hz.mono (by ext_tac), hq'.mono (by ext_tac)⟩)
    fun V0 vs4 e4 ⟨h01, h02, h03⟩ => ?_
  refine Spec.gen_step (gRcpStep_spec ρ₀ (mask := mask) (one := one) (zr := zr) (Dl := [d0, d1])
      (V := V0) rfl h02 n01 n02 n03)
    (fun vs hv => ⟨hm.mono (by ext_tac), ho.mono (by ext_tac), hz.mono (by ext_tac),
      (hDl (by ext_tac)).1, (hDl (by ext_tac)).2, h01.mono hv, by rw [lval_mono h01 hv, h03]⟩)
    fun V1 vs5 e5 ⟨h11, h12, h13⟩ => ?_
  refine Spec.gen_step (gRcpStep_spec ρ₀ (mask := mask) (one := one) (zr := zr) (Dl := [d0, d1])
      (V := V1) rfl h12 n11 n12 n13)
    (fun vs hv => ⟨hm.mono (by ext_tac), ho.mono (by ext_tac), hz.mono (by ext_tac),
      (hDl (by ext_tac)).1, (hDl (by ext_tac)).2, h11.mono hv, by rw [lval_mono h11 hv, h13]⟩)
    fun V2 vs6 e6 ⟨h21, h22, h23⟩ => ?_
  refine Spec.last (gRcpStep_spec ρ₀ (mask := mask) (one := one) (zr := zr) (Dl := [d0, d1])
      (V := V2) rfl h22 n21 n22 n23)
    (fun vs hv => ⟨hm.mono (by ext_tac), ho.mono (by ext_tac), hz.mono (by ext_tac),
      (hDl (by ext_tac)).1, (hDl (by ext_tac)).2, h21.mono hv, by rw [lval_mono h21 hv, h23]⟩)
    fun o vs _ h => h

end Mathri.Rootn
