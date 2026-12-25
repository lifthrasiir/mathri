/-
The accurate paths of `rootn_cr` and `rootn_in` as straight-line word programs (`gRoot`,
`gRootIn`), on the words `W` (of `|x|`, `Mathri.Log2.l64AccW`), `n`, `dw` (of `RN(|n|)`) and `qw`
(of `q0`), and their MathriIR (`rtAccIR`, `rtAccInIR`), printed as the C functions
`rootn_accurate_word` and `rootn_accurate_in_word`:

    `pow`'s reduction and logarithm (`Mathri.Log2.gRed`, `Mathri.Pow.gPLog`): S1, S2 in 11 limbs
    S' = |S1 - S2|/2^64 in 9 limbs; N = |n|, sN = 1086 - e, Dn = N << sN
    V = gRcp (9 limbs); P = S'·V (18 limbs); T = ⌊P/2^(333 - sN)⌋: 8 limbs dropped, then `gShrV`
        by `77 - sN`
    Toff = 2048·2^256 ± T (9 limbs); `pow`'s `gPExp` and `gPOut` (`gPOutIn`)
-/
module

public import Mathri.IR.LinInline
public import Mathri.IR.LinShrV
public import Mathri.Pow.F64.CR.LinAcc
public import Mathri.Pow.F64.IN.LinOut
public import Mathri.Rootn.F64.CR.Acc
public import Mathri.Rootn.F64.CR.LinRcp

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.IR.Lin Mathri.Pow Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

variable {Γ₀ : List Ty}

/-- `Toff` in 9 limbs from `S1`, `S2` (11 limbs each) and the words `n`, `dw`, `qw`. -/
def gRtT (mask one : ℕ) (S1 S2 : List ℕ) (nb dwb qwb : ℕ) : Gen (List ℕ) := do
  let d1 ⇐ Gen.noted "S = |S1 - S2|, from the two logarithm words"
    (subLimbs mask one S1 S2)
  let d2 ⇐ subLimbs mask one S2 S1
  -- `d1`'s top limb is `1` when `S1 ≥ S2`
  let S ⇐ selLimbs (d1.getD 11 0) (d1.take 11) (d2.take 11)
  let zr ⇐ Gen.noted "\nN = |n|, shifted to Dn = N << sh with the top bit near 2^63"
    (Gen.emit (.const 0))
  let cH ⇐ Gen.emit (.const 0x7fffffffffffffff)
  let ng ⇐ Gen.emit (.ltu cH nb)
  let mn ⇐ Gen.emit (.sub zr nb)
  let N ⇐ Gen.emit (.sel ng mn nb)
  let e0 ⇐ Gen.emit (.shr dwb 52)
  let c2047 ⇐ Gen.emit (.const 2047)
  let e ⇐ Gen.emit (.and e0 c2047)
  let c1086 ⇐ Gen.emit (.const (ow 1086))
  let sh ⇐ Gen.emit (.sub c1086 e)
  let Dn ⇐ Gen.emit (.shlv N sh)
  let V ⇐ Gen.noted "\nV = reciprocal of Dn in 9 limbs, then T = S*V shifted: |log2|x|/n| * 2^256"
    (gRcp mask one Dn qwb)
  let P ⇐ mulLimbs mask (S.drop 2) V
  let c77 ⇐ Gen.emit (.const (ow 77))
  let s ⇐ Gen.emit (.sub c77 sh)
  let T ⇐ gShrV mask s (P.drop 8)
  -- the sign: `S1 < S2` xor `n < 0`
  let lt ⇐ Gen.noted "\nToff = 2048*2^256 - T or + T, by the sign of log2|x|/n"
    (Gen.emit (.xor (d1.getD 11 0) one))
  let tn ⇐ Gen.emit (.xor lt ng)
  let C ⇐ constLimbs (2048 * 2 ^ 256) 9
  let A ⇐ addRow mask none C (T.take 9)
  let B ⇐ subLimbs mask one C (T.take 9)
  selLimbs tn (B.take 9) (A.take 9)

/-- The accurate path of `rootn_cr`, from the words `xb` (`W`), `nb`, `dwb`, `qwb`. -/
def gRoot (D : PAccData) (xb nb dwb qwb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate path: 2^(log2|x|/n) in fixed point. Reduce x."
    (gRed xb)
  let k ⇐ Gen.noted "Logarithm of the reduced argument" (gPLog D r.1 r.2.1 r.2.2)
  let Tf ⇐ Gen.noted "Toff = (2048 + log2|x|/n)*2^256" (gRtT k.2.2.1 k.2.2.2 k.1 k.2.1 nb dwb qwb)
  let R ⇐ Gen.noted "\n2^Toff" (gPExp k.2.2.1 D Tf)
  gPOut k.2.2.1 k.2.2.2 R (Tf.getD 8 0)

/-- The accurate path of `rootn_in`. -/
def gRootIn (D : PAccData) (xb nb dwb qwb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate path: 2^(log2|x|/n) in fixed point. Reduce x."
    (gRed xb)
  let k ⇐ Gen.noted "Logarithm of the reduced argument" (gPLog D r.1 r.2.1 r.2.2)
  let Tf ⇐ Gen.noted "Toff = (2048 + log2|x|/n)*2^256" (gRtT k.2.2.1 k.2.2.2 k.1 k.2.1 nb dwb qwb)
  let R ⇐ Gen.noted "\n2^Toff" (gPExp k.2.2.1 D Tf)
  gPOutIn k.2.2.1 k.2.2.2 R (Tf.getD 8 0)

/-- `Toff` as a word program. -/
theorem gRtT_spec (ρ₀ : Env Γ₀) {mask one nb dwb qwb : ℕ} {S1 S2 : List ℕ} {S1v S2v n dw qw : ℕ}
    (hS1 : S1.length = 11) (hS2 : S2.length = 11) (hn : n < 2 ^ 64)
    (hw : RtWords (rtN n) dw qw) (hdw : dw < 2 ^ 64) (hqw : qw < 2 ^ 64)
    (hT : rtT S1v S2v (rtN n) dw qw < 2 ^ 267) :
    Spec ρ₀ (gRtT mask one S1 S2 nb dwb qwb)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs S1 ∧ lval vs S1 = S1v ∧
        Limbs vs S2 ∧ lval vs S2 = S2v ∧ Has vs nb (ow n) ∧ Has vs dwb (ow dw) ∧ Has vs qwb (ow qw))
      (fun o vs => Limbs vs o ∧ o.length = 9 ∧
        lval vs o = rtToff S1v S2v (rtN n) dw qw (decide (2 ^ 63 ≤ n))) := by
  obtain ⟨hN1, hN63, he1, he2, hDn1, hDn2, hq⟩ := hw
  have hw' : RtWords (rtN n) dw qw := ⟨hN1, hN63, he1, he2, hDn1, hDn2, hq⟩
  unfold gRtT
  refine Spec.start fun vs0 ⟨hm, hone, hs1, hv1, hs2, hv2, hnb, hdw', hqw'⟩ => ?_
  have hV1 : S1v < 2 ^ 352 := by
    rw [← hv1, show 352 = 32 * S1.length by rw [hS1]]; exact lval_lt hs1
  have hV2 : S2v < 2 ^ 352 := by
    rw [← hv2, show 352 = 32 * S2.length by rw [hS2]]; exact lval_lt hs2
  have e352 : (2 : ℕ) ^ (32 * 11) = 2 ^ 352 := by norm_num
  -- the two differences
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) S1 S2 (by rw [hS1, hS2]))
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, hs1.mono hv, hs2.mono hv⟩)
    fun d1 vs1 e1 ⟨hd11, hd12, hd13⟩ => ?_
  rw [lval_mono hs2 e1, lval_mono hs1 e1, hv1, hv2, hS1, e352] at hd13
  rw [hS1] at hd12
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) S2 S1 (by rw [hS1, hS2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hs2.mono (by ext_tac),
      hs1.mono (by ext_tac)⟩) fun d2 vs2 e2 ⟨hd21, hd22, hd23⟩ => ?_
  rw [lval_mono hs1 (by ext_tac : Ext vs0 vs2), lval_mono hs2 (by ext_tac : Ext vs0 vs2), hv1,
    hv2, hS2, e352] at hd23
  rw [hS2] at hd22
  -- the top limb of `d1`: `1` exactly when `S2 ≤ S1`
  obtain ⟨ge, hge⟩ : ∃ ge : ℕ, ge = if S2v ≤ S1v then 1 else 0 := ⟨_, rfl⟩
  have hge2 : ge < 2 ^ 64 := by rw [hge]; split_ifs <;> norm_num
  have htop : lval vs1 d1 / 2 ^ (32 * 11) % 2 ^ 32 = ge := by
    rw [hge, e352]; split_ifs with h
    · rw [show lval vs1 d1 = (S1v - S2v) + 2 ^ 352 * 1 by omega,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega)]
      norm_num
    · rw [Nat.div_eq_of_lt (by omega)]; simp
  have hgeH : Has vs2 (d1.getD 11 0) (ow ge) := by
    have h := limbs_has hd11 (k := 11) (by omega)
    have hv := lval_limb hd11 (k := 11) (by omega)
    exact Has.mono ⟨h.1, BitVec.eq_of_toNat_eq (by rw [hv, htop, ow_toNat hge2])⟩ e2
  obtain ⟨SV, hSV⟩ : ∃ SV : ℕ, SV = if S1v < S2v then S2v - S1v else S1v - S2v := ⟨_, rfl⟩
  have hSVlt : SV < 2 ^ 352 := by rw [hSV]; split_ifs <;> omega
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := d1.getD 11 0) (w := ow ge) (d1.take 11) (d2.take 11)
      (by rw [List.length_take, List.length_take, hd12, hd22]))
    (fun vs hv => ⟨hgeH.mono hv, (hd11.take 11).mono (by ext_tac), (hd21.take 11).mono hv⟩)
    fun S vs3 e3 ⟨hS'1, hS'2, hS'3⟩ => ?_
  rw [List.length_take, hd12] at hS'2
  have hSlen : S.length = 11 := by rw [hS'2]; rfl
  have hSv : lval vs3 S = SV := by
    rw [hS'3, ow_toNat hge2, lval_mono (hd11.take 11) (by ext_tac : Ext vs1 vs3),
      lval_mono (hd21.take 11) e3, lval_take hd11, lval_take hd21, e352, hge, hSV]
    by_cases h : S2v ≤ S1v
    · rw [ite_eq_left h, ite_eq_left (by norm_num : (0 : ℕ) < 1), ite_eq_right (by omega),
        show lval vs1 d1 = (S1v - S2v) + 2 ^ 352 * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by norm_num : ¬ (0 : ℕ) < 0), ite_eq_left (by omega),
        show lval vs2 d2 = (S2v - S1v) + 2 ^ 352 * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
  -- `N`
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs4 e4 hz => ?_
  refine Spec.emit_step (w := ow (2 ^ 63 - 1)) (fun _ _ => rfl) fun cH vs5 e5 hcH => ?_
  obtain ⟨ng, hng⟩ : ∃ ng : ℕ, ng = if 2 ^ 63 ≤ n then 1 else 0 := ⟨_, rfl⟩
  have hng2 : ng < 2 ^ 64 := by rw [hng]; split_ifs <;> norm_num
  refine Spec.emit_step (w := ow ng) (fun vs hv => by
      rw [sem_ltu (hcH.mono hv) (hnb.mono (by ext_tac)), ow_ltu (by norm_num) hn, hng]
      exact congrArg ow (if_congr (by omega) rfl rfl))
    fun ngr vs6 e6 hngr => ?_
  refine Spec.emit_step (w := 0 - ow n) (fun vs hv => by
      rw [sem_sub (hz.mono (by ext_tac)) (hnb.mono (by ext_tac))])
    fun mn vs7 e7 hmn => ?_
  refine Spec.emit_step (w := ow (rtN n)) (fun vs hv => by
      rw [sem_sel (hngr.mono (by ext_tac)) (hmn.mono hv) (hnb.mono (by ext_tac)), ow_toNat hng2,
        hng]
      unfold rtN
      by_cases h : 2 ^ 63 ≤ n
      · rw [ite_eq_left h, ite_eq_left (by norm_num : (0 : ℕ) < 1), ite_eq_left h]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, ow_toNat hn, ow_toNat (by omega),
          show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero,
          Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by norm_num : ¬ (0 : ℕ) < 0), ite_eq_right h])
    fun Nr vs8 e8 hNr => ?_
  -- the shift
  refine Spec.emit_step (w := ow (dw / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hdw'.mono (by ext_tac)), ow_shr hdw])
    fun e0 vs9 e9 he0 => ?_
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun c2047 vs10 e10 hc2047 => ?_
  have hEw : rtEw dw = dw / 2 ^ 52 % 2 ^ 11 := rfl
  refine Spec.emit_step (w := ow (rtEw dw))
    (fun vs hv => by
      rw [sem_and (he0.mono (by ext_tac)) (hc2047.mono hv),
        ow_and (by omega) (by norm_num), hEw])
    fun e vs11 e11 he => ?_
  refine Spec.emit_step (w := ow 1086) (fun _ _ => rfl) fun c1086 vs12 e12 hc1086 => ?_
  have hsh : rtSh dw = 1086 - rtEw dw := by unfold rtSh; omega
  refine Spec.emit_step (w := ow (rtSh dw))
    (fun vs hv => by
      rw [sem_sub (hc1086.mono hv) (he.mono (by ext_tac)), ow_sub he2 (by norm_num), hsh])
    fun sh vs13 e13 hshr => ?_
  have hsh63 : rtSh dw ≤ 63 := by rw [hsh]; omega
  refine Spec.emit_step (w := ow (rtN n * 2 ^ rtSh dw))
    (fun vs hv => by
      rw [sem_shlv (hNr.mono (by ext_tac)) (hshr.mono hv), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shl])
    fun Dn vs14 e14 hDn => ?_
  -- the reciprocal and the product
  refine Spec.gen_step (gRcp_spec ρ₀ (mask := mask) (one := one) (Dw := Dn) (qw := qwb)
      hDn1 hDn2 hq hqw)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hDn.mono hv,
      hqw'.mono (by ext_tac)⟩) fun V vs15 e15 ⟨hV'1, hV'2, hV'3⟩ => ?_
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) (S.drop 2) V
      (by rw [List.length_drop, hSlen, hV'2]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), (hS'1.drop 2).mono (by ext_tac), hV'1.mono hv⟩)
    fun P vs16 e16 ⟨hP1, hP2, hP3⟩ => ?_
  rw [lval_mono (hS'1.drop 2) (by ext_tac : Ext vs3 vs16), lval_mono hV'1 e16, hV'3,
    lval_drop hS'1, hSv] at hP3
  rw [List.length_drop, hSlen, hV'2] at hP2
  refine Spec.emit_step (w := ow 77) (fun _ _ => rfl) fun c77 vs17 e17 hc77 => ?_
  refine Spec.emit_step (w := ow (77 - rtSh dw))
    (fun vs hv => by
      rw [sem_sub (hc77.mono hv) (hshr.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun sr vs18 e18 hsr => ?_
  refine Spec.gen_step (gShrV_spec ρ₀ (mask := mask) (s := sr) (S := ow (77 - rtSh dw))
      (by rw [ow_toNat (by omega)]; omega) (P.drop 8))
    (fun vs hv => ⟨hm.mono (by ext_tac), hsr.mono hv, (hP1.drop 8).mono (by ext_tac)⟩)
    fun T vs19 e19 ⟨hT'1, hT'2, hT'3⟩ => ?_
  rw [lval_mono (hP1.drop 8) (by ext_tac : Ext vs16 vs19), lval_drop hP1, hP3,
    ow_toNat (by omega), Nat.div_div_eq_div_mul, ← pow_add,
    show 32 * 8 + (77 - rtSh dw) = 333 - rtSh dw by omega, show 32 * 2 = 64 by norm_num] at hT'3
  have hTv : lval vs19 T = rtT S1v S2v (rtN n) dw qw := by
    rw [hT'3, hSV]; rfl
  have hTlen : T.length = 10 := by rw [hT'2, List.length_drop, hP2]
  -- the sign
  obtain ⟨lt, hlt⟩ : ∃ lt : ℕ, lt = if S1v < S2v then 1 else 0 := ⟨_, rfl⟩
  refine Spec.emit_step (w := ow lt)
    (fun vs hv => by
      rw [sem_xor (hgeH.mono (by ext_tac)) (hone.mono (by ext_tac)), hge, hlt]
      by_cases h : S2v ≤ S1v
      · rw [ite_eq_left h, ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right h, ite_eq_left (by omega)]; rfl)
    fun ltr vs20 e20 hltr => ?_
  obtain ⟨tn, htn⟩ : ∃ tn : ℕ,
      tn = if decide (S1v < S2v) != decide (2 ^ 63 ≤ n) then 1 else 0 := ⟨_, rfl⟩
  have htn2 : tn < 2 ^ 64 := by rw [htn]; split_ifs <;> norm_num
  refine Spec.emit_step (w := ow tn)
    (fun vs hv => by
      rw [sem_xor (hltr.mono hv) (hngr.mono (by ext_tac)), hlt, hng, htn]
      by_cases h1 : S1v < S2v <;> by_cases h2 : 2 ^ 63 ≤ n <;>
        simp only [h1, h2, ite_true, ite_false, decide_true, decide_false] <;> rfl)
    fun tnr vs21 e21 htnr => ?_
  refine Spec.gen_step (constLimbs_spec ρ₀ (2048 * 2 ^ 256) 9) (fun _ _ => trivial)
    fun C vs22 e22 ⟨hC1, hC2, hC3⟩ => ?_
  have e267 : (2048 : ℕ) * 2 ^ 256 = 2 ^ 267 := by
    rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_add]
  have h267 : (2 : ℕ) ^ 267 < 2 ^ 288 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h268 : (2 : ℕ) ^ 267 + 2 ^ 267 < 2 ^ 288 := by
    have h1 : (2 : ℕ) ^ 268 < 2 ^ 288 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    have h2 : (2 : ℕ) ^ 268 = 2 ^ 267 + 2 ^ 267 := by
      rw [show 268 = 267 + 1 from rfl, pow_succ, Nat.mul_two]
    omega
  have hC : lval vs22 C = 2048 * 2 ^ 256 := by
    rw [hC3, Nat.mod_eq_of_lt (by rw [e267]; exact h267)]
  have e288 : (2 : ℕ) ^ (32 * 9) = 2 ^ 288 := by norm_num
  have hTk : lval vs22 (T.take 9) = rtT S1v S2v (rtN n) dw qw := by
    rw [lval_mono (hT'1.take 9) (by ext_tac : Ext vs19 vs22), lval_take hT'1, hTv, e288,
      Nat.mod_eq_of_lt (by omega)]
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) C (T.take 9)
      (by rw [hC2, List.length_take, hTlen]; rfl))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, hC1.mono hv, (hT'1.take 9).mono (by ext_tac)⟩)
    fun A vs23 e23 ⟨hA1, hA2, hA3⟩ => ?_
  rw [lval_mono hC1 e23, lval_mono ((hT'1.take 9).mono (by ext_tac : Ext vs19 vs22)) e23, hC, hTk,
    show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] at hA3
  rw [hC2] at hA2
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) C (T.take 9)
      (by rw [hC2, List.length_take, hTlen]; rfl))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hC1.mono (by ext_tac),
      (hT'1.take 9).mono (by ext_tac)⟩) fun B vs24 e24 ⟨hB1, hB2, hB3⟩ => ?_
  rw [lval_mono hC1 (by ext_tac : Ext vs22 vs24),
    lval_mono ((hT'1.take 9).mono (by ext_tac : Ext vs19 vs22)) (by ext_tac : Ext vs22 vs24), hC,
    hTk, hC2, e288] at hB3
  rw [hC2] at hB2
  refine Spec.last (selLimbs_spec ρ₀ (c := tnr) (w := ow tn) (B.take 9) (A.take 9)
      (by rw [List.length_take, List.length_take, hA2, hB2]))
    (fun vs hv => ⟨htnr.mono (by ext_tac), (hB1.take 9).mono hv, (hA1.take 9).mono (by ext_tac)⟩)
    fun o vs hv ⟨ho1, ho2, ho3⟩ => ?_
  refine ⟨ho1, by rw [ho2, List.length_take, hB2]; rfl, ?_⟩
  rw [ho3, ow_toNat htn2, lval_mono (hB1.take 9) hv,
    lval_mono (hA1.take 9) (by ext_tac : Ext vs23 vs), lval_take hA1, lval_take hB1, e288, hA3, htn]
  unfold rtToff
  have hTle : rtT S1v S2v (rtN n) dw qw ≤ 2048 * 2 ^ 256 := by rw [e267]; omega
  by_cases h : (decide (S1v < S2v) != decide (2 ^ 63 ≤ n)) = true
  · rw [ite_eq_left h, ite_eq_left (by norm_num : (0 : ℕ) < 1), ite_eq_left h]
    rw [show lval vs24 B = (2048 * 2 ^ 256 - rtT S1v S2v (rtN n) dw qw) + 2 ^ 288 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by norm_num : ¬ (0 : ℕ) < 0), ite_eq_right h,
      Nat.mod_eq_of_lt (by omega)]

/-! ## MathriIR -/

/-- The inputs `inp 0` (`W`), `inp 1` (`n`), `inp 2` (`dw`), `inp 3` (`qw`). -/
def gRootX (D : PAccData) : Gen ℕ := do
  let xb ⇐ Gen.emit (.inp 0)
  let nb ⇐ Gen.emit (.inp 1)
  let dwb ⇐ Gen.emit (.inp 2)
  let qwb ⇐ Gen.emit (.inp 3)
  gRoot D xb nb dwb qwb

/-- The interval inputs, as `gRootX`. -/
def gRootInX (D : PAccData) : Gen ℕ := do
  let xb ⇐ Gen.emit (.inp 0)
  let nb ⇐ Gen.emit (.inp 1)
  let dwb ⇐ Gen.emit (.inp 2)
  let qwb ⇐ Gen.emit (.inp 3)
  gRootIn D xb nb dwb qwb

/-- The accurate path of `rootn_cr` as MathriIR, on the four words on top of the context. -/
def rtAccIR (D : PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gRootX D 0).1 (gRootX D 0).2

/-- The accurate path of `rootn_in` as MathriIR. -/
def rtAccInIR (D : PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gRootInX D 0).1 (gRootInX D 0).2

/-- What the program needs of `W`: `pow`'s bound on `|w|` (`Mathri.Pow.PPre`'s first part). -/
def RtPre (D : PAccData) (W : ℕ) : Prop :=
  (l64W ((l64AccRed W).2.2 * D.Rn.getD (l64AccRed W).2.1 0)).1 ≤ 2 ^ 120

private theorem rtToff_lt {S1 S2 N dw qw : ℕ} {nneg : Bool} (h : rtT S1 S2 N dw qw < 2 ^ 267) :
    rtToff S1 S2 N dw qw nneg < 2 ^ 268 := by
  have e : (2048 : ℕ) * 2 ^ 256 = 2 ^ 267 := by
    rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_add]
  have e2 : (2 : ℕ) ^ 268 = 2 ^ 267 + 2 ^ 267 := by
    rw [show 268 = 267 + 1 from rfl, pow_succ, Nat.mul_two]
  have h2 : 0 < (2 : ℕ) ^ 267 := Nat.two_pow_pos _
  unfold rtToff; split_ifs <;> omega

private theorem paLinOK_parts {D : PAccData} (h : paLinOK D = true) :
    (∀ i < 128, D.Rn.getD i 0 < 2 ^ 64 ∧ D.Lam.getD i 0 < 2 ^ 340) ∧ l64HorOK D.C = true ∧
      paHorLinOK D.C = true ∧ (∀ i < 64, D.A0.getD i 0 < 2 ^ 256 ∧ D.A1.getD i 0 < 2 ^ 256) ∧
      paHorELinOK D.E = true := by
  simp only [paLinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **The accurate path of `rootn_cr` as a word program.** -/
private theorem gRoot_spec (ρ₀ : Env Γ₀) {D : PAccData} (hL : paLinOK D = true)
    {xb nb dwb qwb Wn n dw qw : ℕ} (hW : Wn < 2 ^ 64) (hn : n < 2 ^ 64) (hdw : dw < 2 ^ 64)
    (hqw : qw < 2 ^ 64) (hP : RtPre D Wn) (hw : RtWords (rtN n) dw qw)
    (hT : rtT (paLog D Wn).1 (paLog D Wn).2 (rtN n) dw qw < 2 ^ 267) :
    Spec ρ₀ (gRoot D xb nb dwb qwb)
      (fun vs => Has vs xb (ow Wn) ∧ Has vs nb (ow n) ∧ Has vs dwb (ow dw) ∧ Has vs qwb (ow qw))
      (fun o vs => Has vs o (ow (rtAcc D Wn n dw qw))) := by
  obtain ⟨hTb, hH, hHL, hA, hE⟩ := paLinOK_parts hL
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  unfold gRoot
  refine Spec.start fun vs0 ⟨hx, hnb, hdb, hqb⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gPLog_spec ρ₀ (fun i hi => (hTb i hi).1) (fun i hi => (hTb i hi).2) hH hHL
      hK hJ hZ hP)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  rw [← paLog_S] at hk3 hk6
  refine Spec.gen_step (gRtT_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) (nb := nb) (dwb := dwb)
      (qwb := qwb) (S1v := (paLog D Wn).1) (S2v := (paLog D Wn).2) hk2 hk5 hn hw hdw hqw hT)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, hk1.mono hv, by rw [lval_mono hk1 hv, hk3],
      hk4.mono hv, by rw [lval_mono hk4 hv, hk6], hnb.mono (by ext_tac), hdb.mono (by ext_tac),
      hqb.mono (by ext_tac)⟩)
    fun Tf vs3 e3 ⟨hT1, hT2, hT3⟩ => ?_
  have hTW : rtToff (paLog D Wn).1 (paLog D Wn).2 (rtN n) dw qw (decide (2 ^ 63 ≤ n)) =
      rtTW D Wn n dw qw := rfl
  rw [hTW] at hT3
  have hTOlt : rtTW D Wn n dw qw < 2 ^ 268 := rtToff_lt hT
  refine Spec.gen_step (gPExp_spec ρ₀ (mask := k.2.2.1) (fun i hi => (hA i hi).1)
      (fun i hi => (hA i hi).2) hE hT2)
    (fun vs hv => ⟨hm.mono (by ext_tac), hT1.mono hv⟩)
    fun R vs4 e4 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hT1 e4, hT3] at hR3
  have hie := limb_has hT1 (k := 8) (by omega)
  have hIE : rtTW D Wn n dw qw / 2 ^ (32 * 8) < 2 ^ 12 := by
    refine Nat.div_lt_of_lt_mul (lt_of_lt_of_le hTOlt ?_)
    rw [← pow_add]
  rw [hT3, Nat.mod_eq_of_lt (lt_of_lt_of_le hIE (by norm_num))] at hie
  refine Spec.last (gPOut_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) hR2
      (IE := rtTW D Wn n dw qw / 2 ^ 256) hIE)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hR1.mono hv,
      by rw [lval_mono hR1 hv]; exact hR4, hie.mono (by ext_tac)⟩)
    fun o vs hv ho => ?_
  rw [lval_mono hR1 hv, hR3] at ho
  exact ho

/-- **The accurate path of `rootn_in` as a word program.** -/
private theorem gRootIn_spec (ρ₀ : Env Γ₀) {D : PAccData} (hL : paLinOK D = true)
    {xb nb dwb qwb Wn n dw qw : ℕ} (hW : Wn < 2 ^ 64) (hn : n < 2 ^ 64) (hdw : dw < 2 ^ 64)
    (hqw : qw < 2 ^ 64) (hP : RtPre D Wn) (hw : RtWords (rtN n) dw qw)
    (hT : rtT (paLog D Wn).1 (paLog D Wn).2 (rtN n) dw qw < 2 ^ 267) :
    Spec ρ₀ (gRootIn D xb nb dwb qwb)
      (fun vs => Has vs xb (ow Wn) ∧ Has vs nb (ow n) ∧ Has vs dwb (ow dw) ∧ Has vs qwb (ow qw))
      (fun o vs => Has vs o (ow (rtAccIn D Wn n dw qw))) := by
  obtain ⟨hTb, hH, hHL, hA, hE⟩ := paLinOK_parts hL
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  unfold gRootIn
  refine Spec.start fun vs0 ⟨hx, hnb, hdb, hqb⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gPLog_spec ρ₀ (fun i hi => (hTb i hi).1) (fun i hi => (hTb i hi).2) hH hHL
      hK hJ hZ hP)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  rw [← paLog_S] at hk3 hk6
  refine Spec.gen_step (gRtT_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) (nb := nb) (dwb := dwb)
      (qwb := qwb) (S1v := (paLog D Wn).1) (S2v := (paLog D Wn).2) hk2 hk5 hn hw hdw hqw hT)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, hk1.mono hv, by rw [lval_mono hk1 hv, hk3],
      hk4.mono hv, by rw [lval_mono hk4 hv, hk6], hnb.mono (by ext_tac), hdb.mono (by ext_tac),
      hqb.mono (by ext_tac)⟩)
    fun Tf vs3 e3 ⟨hT1, hT2, hT3⟩ => ?_
  have hTW : rtToff (paLog D Wn).1 (paLog D Wn).2 (rtN n) dw qw (decide (2 ^ 63 ≤ n)) =
      rtTW D Wn n dw qw := rfl
  rw [hTW] at hT3
  have hTOlt : rtTW D Wn n dw qw < 2 ^ 268 := rtToff_lt hT
  refine Spec.gen_step (gPExp_spec ρ₀ (mask := k.2.2.1) (fun i hi => (hA i hi).1)
      (fun i hi => (hA i hi).2) hE hT2)
    (fun vs hv => ⟨hm.mono (by ext_tac), hT1.mono hv⟩)
    fun R vs4 e4 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hT1 e4, hT3] at hR3
  have hie := limb_has hT1 (k := 8) (by omega)
  have hIE : rtTW D Wn n dw qw / 2 ^ (32 * 8) < 2 ^ 12 := by
    refine Nat.div_lt_of_lt_mul (lt_of_lt_of_le hTOlt ?_)
    rw [← pow_add]
  rw [hT3, Nat.mod_eq_of_lt (lt_of_lt_of_le hIE (by norm_num))] at hie
  refine Spec.last (gPOutIn_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) hR2
      (IE := rtTW D Wn n dw qw / 2 ^ 256) hIE)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hR1.mono hv,
      by rw [lval_mono hR1 hv]; exact hR4, hie.mono (by ext_tac)⟩)
    fun o vs hv ho => ?_
  rw [lval_mono hR1 hv, hR3] at ho
  exact ho

/-- A program on the four input words: the word of its compiled MathriIR. -/
private theorem four_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ)
    {wx wn wd wq : BitVec 64} (h0 : ρ.word 0 = wx) (h1 : ρ.word 1 = wn) (h2 : ρ.word 2 = wd)
    (h3 : ρ.word 3 = wq) {g : ℕ → ℕ → ℕ → ℕ → Gen ℕ} {v : BitVec 64}
    (hg : ∀ xb nb dwb qwb, Spec ρ (g xb nb dwb qwb)
      (fun vs => Has vs xb (ow wx.toNat) ∧ Has vs nb (ow wn.toNat) ∧ Has vs dwb (ow wd.toNat) ∧
        Has vs qwb (ow wq.toNat)) (fun o vs => Has vs o v)) :
    (Lin.compile (fun _ e => e) Γ
      ((do
        let xb ⇐ Gen.emit (.inp 0)
        let nb ⇐ Gen.emit (.inp 1)
        let dwb ⇐ Gen.emit (.inp 2)
        let qwb ⇐ Gen.emit (.inp 3)
        g xb nb dwb qwb) 0).1
      ((do
        let xb ⇐ Gen.emit (.inp 0)
        let nb ⇐ Gen.emit (.inp 1)
        let dwb ⇐ Gen.emit (.inp 2)
        let qwb ⇐ Gen.emit (.inp 3)
        g xb nb dwb qwb) 0).2).evalP pool ρ = v := by
  have hS : Spec ρ (do
        let xb ⇐ Gen.emit (.inp 0)
        let nb ⇐ Gen.emit (.inp 1)
        let dwb ⇐ Gen.emit (.inp 2)
        let qwb ⇐ Gen.emit (.inp 3)
        g xb nb dwb qwb) (fun vs => vs = []) (fun o vs => Has vs o v) := by
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wx) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wn) (fun _ _ => by rw [← h1]; rfl) fun nb vs2 e2 hnb => ?_
    refine Spec.emit_step (w := wd) (fun _ _ => by rw [← h2]; rfl) fun dwb vs3 e3 hdb => ?_
    refine Spec.emit_step (w := wq) (fun _ _ => by rw [← h3]; rfl) fun qwb vs4 e4 hqb => ?_
    have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w =>
      BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
    exact Spec.last (hg xb nb dwb qwb)
      (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac),
        by rw [ow']; exact hnb.mono (by ext_tac), by rw [ow']; exact hdb.mono (by ext_tac),
        by rw [ow']; exact hqb.mono hv⟩) fun _ _ _ h => h
  generalize hG : (do
        let xb ⇐ Gen.emit (.inp 0)
        let nb ⇐ Gen.emit (.inp 1)
        let dwb ⇐ Gen.emit (.inp 2)
        let qwb ⇐ Gen.emit (.inp 3)
        g xb nb dwb qwb : Gen ℕ) 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = v) fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

/-- **The accurate path of `rootn_cr` in MathriIR**: `rtAcc` on the four words. -/
theorem rtAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : PAccData} (hL : paLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {wx wn wd wq : BitVec 64} (h0 : ρ.word 0 = wx) (h1 : ρ.word 1 = wn)
    (h2 : ρ.word 2 = wd) (h3 : ρ.word 3 = wq) (hP : RtPre D wx.toNat)
    (hw : RtWords (rtN wn.toNat) wd.toNat wq.toNat)
    (hT : rtT (paLog D wx.toNat).1 (paLog D wx.toNat).2 (rtN wn.toNat) wd.toNat wq.toNat <
      2 ^ 267) :
    (rtAccIR D Γ).evalP pool ρ = ow (rtAcc D wx.toNat wn.toNat wd.toNat wq.toNat) :=
  four_eval pool ρ h0 h1 h2 h3 fun _ _ _ _ =>
    gRoot_spec ρ hL wx.isLt wn.isLt wd.isLt wq.isLt hP hw hT

/-- **The accurate path of `rootn_in` in MathriIR**: `rtAccIn` on the four words. -/
theorem rtAccInIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : PAccData} (hL : paLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {wx wn wd wq : BitVec 64} (h0 : ρ.word 0 = wx) (h1 : ρ.word 1 = wn)
    (h2 : ρ.word 2 = wd) (h3 : ρ.word 3 = wq) (hP : RtPre D wx.toNat)
    (hw : RtWords (rtN wn.toNat) wd.toNat wq.toNat)
    (hT : rtT (paLog D wx.toNat).1 (paLog D wx.toNat).2 (rtN wn.toNat) wd.toNat wq.toNat <
      2 ^ 267) :
    (rtAccInIR D Γ).evalP pool ρ = ow (rtAccIn D wx.toNat wn.toNat wd.toNat wq.toNat) :=
  four_eval pool ρ h0 h1 h2 h3 fun _ _ _ _ =>
    gRootIn_spec ρ hL wx.isLt wn.isLt wd.isLt wq.isLt hP hw hT

end Mathri.Rootn
