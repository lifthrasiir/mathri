/-
The accurate path of the correctly rounded binary64 `log10p1` for `2^-53 ≤ |x| < 2^-26` as a
straight-line word program (`gLgpS`), printed as the cold C function `log10p1_accurate_small`:
`log1p_cr`'s (`Mathri.Log1p.gLpS`) up to `N ≈ |log1p x|·2^224`, then the product by `⌊2^256/ln 10⌋`
shifted by 256 bits, and `c64Bits` with the sign of `x` (`Mathri.F64.gFixOut`). It keeps the promise
of the path (`lgpSCall_spec`, axiom `Mathri.TMD.log10p1_tmd`).
-/
module

public import Mathri.Log10p1.F64.CR.Small
public import Mathri.Log1p.F64.CR.LinSmall

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (AccIR64 call_top)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- What the accurate path for `2^-53 ≤ |x| < 2^-26` promises, on the word of `x`. -/
def LgpSAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 53 ≤ |val x| → |val x| < 1 / 2 ^ 26 →
    Fin64 (acc (F64.bits64 x)) ∧ val (acc (F64.bits64 x)) = Model.roundAt fmt (l10p1 (val x))

/-- What the word program needs of the word `w`. -/
def LgpSPre (w : ℕ) : Prop :=
  969 ≤ arcE w ∧ arcE w ≤ 996 ∧ 2 ^ 162 ≤ lgpSN w ∧ lgpSN w < 2 ^ 225

theorem lgpSPre_of {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 53 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) : LgpSPre (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨h1, h2, -, -⟩ := lpS_word hx (le_trans (by norm_num) hlo) hhi
  obtain ⟨-, h3, h4⟩ := lgpSN_err hx hlo hhi
  exact ⟨h1, h2, h3, h4⟩

/-- The term `k` in 7 limbs from `u^k` and `⌊2^128/k⌋`, shifted by `32q + r = 106k - 96`. -/
def gLgpST (c : ℕ × ℕ × ℕ) (U : List ℕ) (k q r : ℕ) : Gen (List ℕ) := do
  let C ⇐ constLimbs (lpSC k) 4
  let P ⇐ mulLimbs c.1 U C
  gShr c P q r 7

/-- `A_k < 2^(224 - 26k)`. -/
private theorem lgpSA_lt {u k : ℕ} (hu : u < 2 ^ 80) (hk : 1 ≤ k) (hk8 : k ≤ 8) :
    lpSA u k < 2 ^ (224 - 26 * k) := by
  unfold lpSA
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have hC : lpSC k ≤ 2 ^ 128 := Nat.div_le_self _ _
  calc u ^ k * lpSC k < 2 ^ (80 * k) * 2 ^ 128 := by
        refine Nat.mul_lt_mul_of_lt_of_le ?_ hC (by positivity)
        rw [pow_mul]; exact Nat.pow_lt_pow_left hu (by omega)
    _ ≤ 2 ^ (224 - 26 * k) * 2 ^ (106 * k - 96) := by
        rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem gLgpST_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {U : List ℕ} {nU u k q r : ℕ}
    (hu : u < 2 ^ 80) (hk : 1 ≤ k) (hk8 : k ≤ 8) (hC : lpSC k < 2 ^ (32 * 4)) (hn : nU * 4 ≤ 2 ^ 20)
    (hr : r ≤ 32) (hqr : 32 * q + r = 106 * k - 96) :
    Spec ρ₀ (gLgpST c U k q r) (fun vs => Cst vs c ∧ LV vs U nU (u ^ k))
      (fun o vs => LV vs o 7 (lpSA u k)) := by
  unfold gLgpST
  refine Spec.start fun vs0 ⟨hc, hU⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ hC) (fun _ _ => trivial) fun C vs1 e1 hCl => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) hn)
    (fun vs hv => ⟨hc.mono (by ext_tac), hU.mono (by ext_tac), hCl.mono hv⟩) fun P vs2 e2 hP => ?_
  have he : u ^ k * lpSC k / 2 ^ (32 * q + r) = lpSA u k := by unfold lpSA; rw [hqr]
  have hlt : lpSA u k < 2 ^ (32 * 7) :=
    (lgpSA_lt hu hk hk8).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact Spec.last (gShr_spec' ρ₀ (c := c) q hr 7 (by rw [he]; exact hlt))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv⟩) fun o vs hv h => h.eq he

/-- A word below `2^32` as one limb. -/
private theorem LV_one' {vs : List (BitVec 64)} {i v : ℕ} (h : Has vs i (ow v)) (hv : v < 2 ^ 32) :
    LV vs [i] 1 v := by
  refine ⟨?_, rfl, ?_⟩
  · intro j hj
    rw [List.mem_singleton] at hj
    subst hj
    rw [h.2, ow_toNat (by omega)]
    exact ⟨h.1, hv⟩
  · rw [lval_cons, h.2, ow_toNat (by omega)]
    simp [lval]

/-- The accurate path for `2^-53 ≤ |x| < 2^-26` up to its output, from the word `xb` of `x`: `N'`
and the sign word. -/
def gLgpSN (xb : ℕ) : Gen (List ℕ × ℕ) := do
  let c ⇐ Gen.noted "log1p(x) for 2^-53 <= |x| < 2^-26 by its Taylor series in fixed point." gCst
  let dc ⇐ gDec c xb
  let c969 ⇐ Gen.noted "u = |x| * 2^106 as an integer." (Gen.emit (.const (ow 969)))
  let s ⇐ Gen.emit (.sub dc.2.1 c969)
  let p ⇐ gPow2 c s 1
  let u ⇐ mulLimbs c.1 dc.2.2.2.1 p
  let u2f ⇐ Gen.noted "\nPowers u^2 .. u^7." (mulLimbs c.1 u u)
  let u2 := u2f.take 5
  let u3 ⇐ mulLimbs c.1 u2 u
  let u4 ⇐ mulLimbs c.1 u2 u2
  let u5 ⇐ mulLimbs c.1 u4 u
  let u6f ⇐ mulLimbs c.1 u3 u3
  let u6 := u6f.take 15
  let u7 ⇐ mulLimbs c.1 u6 u
  let K1 ⇐ Gen.noted "\nTerms A_k ~ |x|^k / k * 2^224, k = 1..7." (constLimbs (2 ^ 118) 4)
  let A1 ⇐ mulLimbs c.1 u K1
  let K2 ⇐ constLimbs (2 ^ 11) 2
  let A2 ⇐ mulLimbs c.1 u2 K2
  let A3 ⇐ gLgpST c u3 3 6 30
  let A4 ⇐ gLgpST c u4 4 10 8
  let A5 ⇐ gLgpST c u5 5 13 18
  let A6 ⇐ gLgpST c u6 6 16 28
  let A7 ⇐ gLgpST c u7 7 20 6
  let S13 ⇐ Gen.noted "\nP: odd terms, Q: even terms." (gAdd c A1 A3)
  let S57 ⇐ gAdd c A5 A7
  let P ⇐ gAdd c (S13.take 7) (S57.take 7)
  let S24 ⇐ gAdd c A2 A4
  let Q ⇐ gAdd c (S24.take 7) A6
  let PQ ⇐ gAdd c P Q
  let d ⇐ Gen.noted
    "N = |log1p(x)| * 2^224: P - Q for x > 0 (computed as P + Q - 2Q), P + Q for x < 0."
    (Gen.emit (.sub c.2.1 dc.2.2.2.2))
  let d2 ⇐ Gen.emit (.add d d)
  let Q2 ⇐ mulLimbs c.1 Q [d2]
  let N ⇐ gSubSat c (PQ.take 8) (Q2.take 8)
  let C ⇐ Gen.noted "\nTimes 1/ln 10: T = floor(N * floor(2^256 / ln 10) / 2^256)."
    (constLimbs iC256 8)
  let NC ⇐ mulLimbs c.1 N C
  let T ⇐ gShr c NC 8 0 8
  pure (T, dc.2.2.2.2)

/-- The accurate path for `2^-53 ≤ |x| < 2^-26`, from the word `xb` of `x`. -/
def gLgpS (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "T / 2^224 ~ |log10(1 + x)|, then round with the sign of x." (gLgpSN xb)
  gFixOut r.1 r.2

private theorem lt_add2' {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a + b < 2 ^ (n + 1) := by
  rw [pow_succ]; omega

/-- **The accurate path for `2^-53 ≤ |x| < 2^-26` up to its output, as a word program**:
`N' = lgpSN w`. -/
theorem gLgpSN_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) (hP : LgpSPre w) :
    Spec ρ₀ (gLgpSN xb) (fun vs => Has vs xb (ow w))
      (fun o vs => LV vs o.1 8 (lgpSN w) ∧ Has vs o.2 (if arcS w then 1 else 0)) := by
  obtain ⟨hE0, hE1, hN0, hN1⟩ := hP
  set u := lpSu w with hud
  have hM := arcM_lt w
  have hu : u < 2 ^ 80 := by
    rw [hud]; unfold lpSu
    calc arcM w * 2 ^ (arcE w - 969) < 2 ^ 53 * 2 ^ 27 :=
          Nat.mul_lt_mul_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      _ = 2 ^ 80 := by norm_num
  have hpk : ∀ k, 1 ≤ k → u ^ k < 2 ^ (80 * k) := fun k h => by
    rw [pow_mul]; exact Nat.pow_lt_pow_left hu (by omega)
  unfold gLgpSN
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun dc vs2 e2 ⟨_, hEw, _, hm, hsg⟩ => ?_
  refine Spec.emit_step (w := ow 969) (fun _ _ => rfl) fun c969 vs3 e3 hc969 => ?_
  refine Spec.emit_step (w := ow (arcE w - 969)) (fun vs hv => by
      rw [sem_sub (hEw.mono (by ext_tac)) (hc969.mono hv), ow_sub hE0 (by omega)])
    fun s vs4 e4 hs => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := arcE w - 969) (by omega) 1 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun p vs5 e5 hp => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hp
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hm.mono (by ext_tac), hp.mono hv⟩) fun U vs6 e6 hU => ?_
  have hU1 : LV vs6 U 3 (u ^ 1) := hU.eq (by rw [pow_one, hud]; rfl)
  -- powers
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU1.mono hv, hU1.mono hv⟩) fun U2f vs7 e7 hU2f => ?_
  have hU2 : LV vs7 (U2f.take 5) 5 (u ^ 2) :=
    (hU2f.take 5 (by norm_num) (by rw [pow_one, ← pow_two]; exact (hpk 2 (by norm_num)).trans_le (by norm_num))).eq
      (by rw [pow_one, ← pow_two])
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU2.mono hv, hU1.mono (by ext_tac)⟩) fun U3 vs8 e8 hU3 => ?_
  have hU3' : LV vs8 U3 8 (u ^ 3) := hU3.eq (by ring)
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU2.mono (by ext_tac), hU2.mono (by ext_tac)⟩)
    fun U4 vs9 e9 hU4 => ?_
  have hU4' : LV vs9 U4 10 (u ^ 4) := hU4.eq (by ring)
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU4'.mono hv, hU1.mono (by ext_tac)⟩) fun U5 vs10 e10 hU5 => ?_
  have hU5' : LV vs10 U5 13 (u ^ 5) := hU5.eq (by ring)
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU3'.mono (by ext_tac), hU3'.mono (by ext_tac)⟩)
    fun U6f vs11 e11 hU6f => ?_
  have hU6 : LV vs11 (U6f.take 15) 15 (u ^ 6) :=
    (hU6f.take 15 (by norm_num) (by rw [← pow_add]; exact (hpk 6 (by norm_num)).trans_le (by norm_num))).eq
      (by rw [← pow_add])
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU6.mono hv, hU1.mono (by ext_tac)⟩) fun U7 vs12 e12 hU7 => ?_
  have hU7' : LV vs12 U7 18 (u ^ 7) := hU7.eq (by ring)
  -- terms
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 118) (n := 4) (by norm_num)) (fun _ _ => trivial)
    fun K1 vs13 e13 hK1 => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU1.mono (by ext_tac), hK1.mono hv⟩) fun A1 vs14 e14 hA1 => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 11) (n := 2) (by norm_num)) (fun _ _ => trivial)
    fun K2 vs15 e15 hK2 => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU2.mono (by ext_tac), hK2.mono hv⟩) fun A2 vs16 e16 hA2 => ?_
  refine Spec.gen_step (gLgpST_spec ρ₀ (c := c) hu (k := 3) (by norm_num) (by norm_num)
      (by unfold lpSC; norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU3'.mono (by ext_tac)⟩) fun A3 vs17 e17 hA3 => ?_
  refine Spec.gen_step (gLgpST_spec ρ₀ (c := c) hu (k := 4) (by norm_num) (by norm_num)
      (by unfold lpSC; norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU4'.mono (by ext_tac)⟩) fun A4 vs18 e18 hA4 => ?_
  refine Spec.gen_step (gLgpST_spec ρ₀ (c := c) hu (k := 5) (by norm_num) (by norm_num)
      (by unfold lpSC; norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU5'.mono (by ext_tac)⟩) fun A5 vs19 e19 hA5 => ?_
  refine Spec.gen_step (gLgpST_spec ρ₀ (c := c) hu (k := 6) (by norm_num) (by norm_num)
      (by unfold lpSC; norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU6.mono (by ext_tac)⟩) fun A6 vs20 e20 hA6 => ?_
  refine Spec.gen_step (gLgpST_spec ρ₀ (c := c) hu (k := 7) (by norm_num) (by norm_num)
      (by unfold lpSC; norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU7'.mono (by ext_tac)⟩) fun A7 vs21 e21 hA7 => ?_
  -- bounds of the terms
  have b1 : u ^ 1 * 2 ^ 118 < 2 ^ 198 := by
    calc u ^ 1 * 2 ^ 118 < 2 ^ 80 * 2 ^ 118 :=
          Nat.mul_lt_mul_of_pos_right (by rw [pow_one]; exact hu) (by positivity)
      _ = 2 ^ 198 := by norm_num
  have b2 : u ^ 2 * 2 ^ 11 < 2 ^ 198 := by
    calc u ^ 2 * 2 ^ 11 < 2 ^ 160 * 2 ^ 11 :=
          Nat.mul_lt_mul_of_pos_right ((hpk 2 (by norm_num)).trans_le (by norm_num)) (by positivity)
      _ ≤ 2 ^ 198 := by norm_num
  have b3 := (lgpSA_lt hu (k := 3) (by norm_num) (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by norm_num) : 2 ^ (224 - 26 * 3) ≤ 2 ^ 198)
  have b4 := (lgpSA_lt hu (k := 4) (by norm_num) (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by norm_num) : 2 ^ (224 - 26 * 4) ≤ 2 ^ 198)
  have b5 := (lgpSA_lt hu (k := 5) (by norm_num) (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by norm_num) : 2 ^ (224 - 26 * 5) ≤ 2 ^ 198)
  have b6 := (lgpSA_lt hu (k := 6) (by norm_num) (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by norm_num) : 2 ^ (224 - 26 * 6) ≤ 2 ^ 198)
  have b7 := (lgpSA_lt hu (k := 7) (by norm_num) (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by norm_num) : 2 ^ (224 - 26 * 7) ≤ 2 ^ 198)
  have hA1' : LV vs21 A1 7 (u ^ 1 * 2 ^ 118) := hA1.mono (by ext_tac)
  have hA2' : LV vs21 A2 7 (u ^ 2 * 2 ^ 11) := hA2.mono (by ext_tac)
  -- sums
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA1'.mono hv, hA3.mono (by ext_tac)⟩) fun S13 vs22 e22 hS13 => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA5.mono (by ext_tac), hA7.mono (by ext_tac)⟩)
    fun S57 vs23 e23 hS57 => ?_
  have s13 := lt_add2' b1 b3
  have s57 := lt_add2' b5 b7
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac),
      (hS13.take 7 (by norm_num) (s13.trans_le (by norm_num))).mono (by ext_tac),
      (hS57.take 7 (by norm_num) (s57.trans_le (by norm_num))).mono hv⟩) fun P vs24 e24 hPl => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA2'.mono (by ext_tac), hA4.mono (by ext_tac)⟩)
    fun S24 vs25 e25 hS24 => ?_
  have s24 := lt_add2' b2 b4
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac),
      (hS24.take 7 (by norm_num) (s24.trans_le (by norm_num))).mono hv, hA6.mono (by ext_tac)⟩)
    fun Q vs26 e26 hQl => ?_
  have hPv : u ^ 1 * 2 ^ 118 + lpSA u 3 + (lpSA u 5 + lpSA u 7) = lpSP u := by
    unfold lpSP; rw [pow_one]
  have hQv : u ^ 2 * 2 ^ 11 + lpSA u 4 + lpSA u 6 = lpSQ u := by unfold lpSQ; rfl
  have hPl' : LV vs26 P 8 (lpSP u) := (hPl.mono (by ext_tac)).eq hPv
  have hQl' : LV vs26 Q 8 (lpSQ u) := hQl.eq hQv
  have bP : lpSP u < 2 ^ 200 := by rw [← hPv]; exact lt_add2' s13 s57
  have bQ : lpSQ u < 2 ^ 200 := by rw [← hQv]; exact lt_add2' s24 (b6.trans_le (by norm_num))
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPl'.mono hv, hQl'.mono hv⟩) fun PQ vs27 e27 hPQ => ?_
  -- `2·[x > 0]`
  set dv : ℕ := if arcS w then 0 else 2 with hdv
  refine Spec.emit_step (w := 1 - (if arcS w then 1 else 0))
    (fun vs hv => by rw [sem_sub (hc.2.1.mono (by ext_tac)) (hsg.mono (by ext_tac))])
    fun d vs28 e28 hd => ?_
  refine Spec.emit_step (w := ow dv)
    (fun vs hv => by
      rw [sem_add (hd.mono hv) (hd.mono hv), hdv]
      cases arcS w <;> rfl)
    fun d2 vs29 e29 hd2 => ?_
  have hD : LV vs29 [d2] 1 dv := LV_one' hd2 (by rw [hdv]; split_ifs <;> norm_num)
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hQl'.mono (by ext_tac), hD.mono hv⟩) fun Q2 vs30 e30 hQ2 => ?_
  have bPQ : lpSP u + lpSQ u < 2 ^ (32 * 8) := (lt_add2' bP bQ).trans_le (by norm_num)
  have bQ2 : lpSQ u * dv < 2 ^ (32 * 8) := by
    have : dv ≤ 2 := by rw [hdv]; split_ifs <;> norm_num
    calc lpSQ u * dv ≤ lpSQ u * 2 := Nat.mul_le_mul_left _ this
      _ < 2 ^ 200 * 2 := Nat.mul_lt_mul_of_pos_right bQ (by norm_num)
      _ ≤ 2 ^ (32 * 8) := by norm_num
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), (hPQ.take 8 (by norm_num) bPQ).mono (by ext_tac),
      (hQ2.take 8 (by norm_num) bQ2).mono hv⟩) fun N vs31 e31 hN => ?_
  have hNv : lpSP u + lpSQ u - lpSQ u * dv = lpSN w := by
    unfold lpSN; rw [← hud, hdv]
    split_ifs <;> omega
  rw [hNv] at hN
  refine Spec.gen_step (gConst_spec ρ₀ (c := iC256) (n := 8) (by unfold iC256; norm_num))
    (fun _ _ => trivial) fun C vs32 e32 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hN.mono (by ext_tac), hC.mono hv⟩) fun NC vs33 e33 hNC => ?_
  have hNC' : lpSN w * iC256 / 2 ^ (32 * 8 + 0) = lgpSN w := rfl
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 8 (by norm_num) 8 (by rw [hNC']; exact hN1.trans (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hNC.mono hv⟩) fun T vs34 e34 hT => ?_
  rw [hNC'] at hT
  exact Spec.ret fun vs hv => ⟨hT.mono hv, hsg.mono (by ext_tac)⟩

/-- **The accurate path for `2^-53 ≤ |x| < 2^-26` as a word program.** -/
private theorem gLgpS_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) (hP : LgpSPre w) :
    Spec ρ₀ (gLgpS xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (lgpSmall w)) ∧ lgpSmall w < 2 ^ 64) := by
  have hN0 := hP.2.2.1
  have hN1 := hP.2.2.2
  unfold gLgpS
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gLgpSN_spec ρ₀ hw hP) (fun vs hv => hx.mono hv) fun r vs1 e1 ⟨hT, hsg⟩ => ?_
  exact Spec.last (gFixOut_spec ρ₀ (sb := arcS w) hT.2.1 hN0 hN1)
    (fun vs hv => ⟨Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2], hsg.mono hv⟩)
    fun o vs hv h => ⟨by unfold lgpSmall; exact h, c64Bits_lt hN0 hN1 _⟩

/-- The accurate path on the input word `inp 0`. -/
def gLgpSX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gLgpS x

/-- The accurate path for `2^-53 ≤ |x| < 2^-26` as MathriIR, on the word on top of the context. -/
def lgpSIR (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gLgpSX 0).1 (gLgpSX 0).2

private theorem lgpSIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty}
    (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W) (hP : LgpSPre W.toNat) :
    (lgpSIR Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lgpSmall W.toNat) := by
  have hS : Spec ρ gLgpSX (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lgpSmall W.toNat)) ∧ lgpSmall W.toNat < 2 ^ 64) := by
    unfold gLgpSX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gLgpS_spec ρ W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold lgpSIR
  generalize hG : gLgpSX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lgpSmall W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path for `2^-53 ≤ |x| < 2^-26` as the cold C function `log10p1_accurate_small`. -/
def lgpSCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate_small" .cold (lgpSIR [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lgpSCall` computes, as a function of the word. -/
def lgpSF (w : BitVec 64) : Binary64 :=
  (lgpSCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgpSCall_ir : AccIR64 lgpSCall lgpSF := by
  intro Γ ρ w
  rw [lgpSF, lgpSCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `2^-53 ≤ |x| < 2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log10p1_tmd`). -/
theorem lgpSCall_spec : LgpSAccSpec lgpSF := by
  intro x hx hlo hhi
  have hE : lgpSF (F64.bits64 x) = ExecFloat.Binary.ofNatBits (lgpSmall (F64.bits64 x).toNat) := by
    rw [lgpSF, lgpSCall, call_top]
    exact lgpSIR_eval _ _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact lgpSPre_of hx hlo hhi)
  rw [hE, sp64_bits]
  exact lgpSmall_spec hx hlo hhi

end Mathri.Log10p1
