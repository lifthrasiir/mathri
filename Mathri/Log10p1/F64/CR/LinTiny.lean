/-
The accurate paths of the correctly rounded binary64 `log10p1` for `0 < |x| < 2^-53` as straight-line
word programs, printed as the cold C functions `log10p1_accurate_sub` (`gLgpTS`: `|x| < 3·2^-1022`,
`lgpTSub`) and `log10p1_accurate_tiny` (`gLgpTN`: `3·2^-1022 ≤ |x| < 2^-53`, `lgpTNorm`). They keep
the promises of the paths (`lgpTSCall_spec`, `lgpTNCall_spec`, axiom `Mathri.TMD.log10p1_tmd`).
-/
module

public import Mathri.Log10p1.F64.CR.TinySub
public import Mathri.Log10p1.F64.CR.TinyNorm
public import Mathri.Atan.F64.CR.LinDec
public import Mathri.Log2.F64.CR.LinAcc
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (AccIR64 call_top)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- What the accurate path for `0 < |x| < 3·2^-1022` promises, on the word of `x`. -/
def LgpTSAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → val x ≠ 0 → (F64.bits64 x).toNat % 2 ^ 63 < 3 * 2 ^ 52 →
    Fin64 (acc (F64.bits64 x)) ∧ val (acc (F64.bits64 x)) = Model.roundAt fmt (l10p1 (val x))

/-- What the accurate path for `3·2^-1022 ≤ |x| < 2^-53` promises, on the word of `x`. -/
def LgpTNAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 3 * 2 ^ 52 ≤ (F64.bits64 x).toNat % 2 ^ 63 →
    (F64.bits64 x).toNat % 2 ^ 63 < 970 * 2 ^ 52 →
    Fin64 (acc (F64.bits64 x)) ∧ val (acc (F64.bits64 x)) = Model.roundAt fmt (l10p1 (val x))

/-- The sign bit moved to its place. -/
theorem sgn_shl {w : ℕ} (hw : w < 2 ^ 64) :
    (if arcS w then (1 : BitVec 64) else 0) <<< 63 = ow (w / 2 ^ 63 * 2 ^ 63) := by
  by_cases h : 2 ^ 63 ≤ w
  · have hs : arcS w = true := by unfold arcS; simp only [decide_eq_true_eq]; exact h
    rw [hs, show w / 2 ^ 63 = 1 by omega]; rfl
  · have hs : arcS w = false := by unfold arcS; simp only [decide_eq_false_iff_not]; exact h
    rw [hs, show w / 2 ^ 63 = 0 by omega]; rfl

/-- A word below `2^64` from its two limbs. -/
theorem two_limbs {Q : ℕ} (hQ : Q < 2 ^ 64) :
    ow (Q / 2 ^ (32 * 1) % 2 ^ 32 * 2 ^ 32) + ow (Q / 2 ^ (32 * 0) % 2 ^ 32) = ow Q := by
  rw [ow_add]; congr 1; omega

/-! ## Results below `2^-1020` -/

/-- The accurate path for `|x| < 3·2^-1022`, from the word `xb` of `x`. -/
def gLgpTS (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
    "log10(1 + x) for |x| < 3*2^-1022: x / ln 10 in units of 2^-1074, rounded to an integer."
    gCst
  let dc ⇐ gDec c xb
  let c53 ⇐ Gen.noted "\nn = |x| / 2^-1074: the bits of |x| below 2^53, else 2 * bits - 2^53."
    (Gen.emit (.const (ow (2 ^ 53))))
  let l ⇐ Gen.emit (.ltu dc.1 c53)
  let t2 ⇐ Gen.emit (.add dc.1 dc.1)
  let tt ⇐ Gen.emit (.sub t2 c53)
  let n ⇐ Gen.emit (.sel l dc.1 tt)
  let n0 ⇐ Gen.emit (.and n c.1)
  let n1 ⇐ Gen.emit (.shr n 32)
  let C ⇐ Gen.noted
    "\nq = floor((n * C + 2^127) / 2^128), C ~ 2^128 / ln 10 - 1.12; q is the bits of the result."
    (constLimbs iC128s 4)
  let NC ⇐ mulLimbs c.1 [n0, n1] C
  let H ⇐ constLimbs (2 ^ 127) 6
  let S ⇐ gAdd c NC H
  let Q ⇐ gShr c S 4 0 2
  let q1 ⇐ Gen.emit (.shl (Q.getD 1 0) 32)
  let q ⇐ Gen.emit (.add q1 (Q.getD 0 0))
  let ss ⇐ Gen.noted "Put the sign of x back." (Gen.emit (.shl dc.2.2.2.2 63))
  Gen.emit (.add q ss)

private theorem gLgpTS_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64)
    (h3 : w % 2 ^ 63 < 3 * 2 ^ 52) :
    Spec ρ₀ (gLgpTS xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (lgpTSub w))) := by
  unfold gLgpTS
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun dc vs2 e2 ⟨hix, _, _, _, hsg⟩ => ?_
  set ax := w % 2 ^ 63 with haxd
  refine Spec.emit_step (w := ow (2 ^ 53)) (fun _ _ => rfl) fun c53 vs3 e3 hc53 => ?_
  refine Spec.emit_step (w := ow (if ax < 2 ^ 53 then 1 else 0)) (fun vs hv => by
      rw [sem_ltu (hix.mono (by ext_tac)) (hc53.mono hv), ow_ltu (by omega) (by norm_num)])
    fun l vs4 e4 hl => ?_
  refine Spec.emit_step (w := ow (2 * ax)) (fun vs hv => by
      rw [sem_add (hix.mono (by ext_tac)) (hix.mono (by ext_tac)), ow_add, two_mul])
    fun t2 vs5 e5 ht2 => ?_
  refine Spec.emit_step (w := ow (2 * ax) - ow (2 ^ 53)) (fun vs hv =>
      sem_sub (ht2.mono hv) (hc53.mono (by ext_tac))) fun tt vs6 e6 htt => ?_
  refine Spec.emit_step (w := ow (lgpTn w)) (fun vs hv => by
      rw [sem_sel (hl.mono (by ext_tac)) (hix.mono (by ext_tac)) (htt.mono hv), ow_sel (by split_ifs <;> norm_num)]
      unfold lgpTn; rw [← haxd]
      by_cases h : ax < 2 ^ 53
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (by norm_num)), ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)), ite_eq_right_of_eq_false _ _ (eq_false h), ow_sub (by omega) (by omega)])
    fun n vs7 e7 hn => ?_
  have hn54 : lgpTn w < 2 ^ 54 := by unfold lgpTn; rw [← haxd]; split_ifs <;> omega
  refine Spec.emit_step (w := ow (lgpTn w % 2 ^ 32)) (fun vs hv => by
      rw [sem_and (hn.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun n0 vs8 e8 hn0 => ?_
  refine Spec.emit_step (w := ow (lgpTn w / 2 ^ 32)) (fun vs hv => by
      rw [sem_shr (hn.mono (by ext_tac)), ow_shr (by omega)]) fun n1 vs9 e9 hn1 => ?_
  have hN2 : LV vs9 [n0, n1] 2 (lgpTn w) := by
    have h0 := LV.single (hn0.mono (by ext_tac : Ext vs8 vs9)) (Nat.mod_lt _ (by norm_num))
    have h1 := LV.single hn1 (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
    exact (h0.append h1).eq (by have := Nat.mod_add_div (lgpTn w) (2 ^ 32); omega)
  refine Spec.gen_step (gConst_spec ρ₀ (c := iC128s) (n := 4) (by unfold iC128s; norm_num))
    (fun _ _ => trivial) fun C vs10 e10 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hN2.mono (by ext_tac), hC.mono hv⟩) fun NC vs11 e11 hNC => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 127) (n := 6) (by norm_num))
    (fun _ _ => trivial) fun H vs12 e12 hH => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hNC.mono (by ext_tac), hH.mono hv⟩) fun S vs13 e13 hS => ?_
  set Q := (lgpTn w * iC128s + 2 ^ 127) / 2 ^ (32 * 4 + 0) with hQd
  have hQ : Q < 2 ^ 54 := by
    rw [hQd, Nat.div_lt_iff_lt_mul (by norm_num)]
    have : iC128s < 2 ^ 127 := by unfold iC128s; norm_num
    have := Nat.mul_lt_mul_of_lt_of_le hn54 this.le (by norm_num)
    calc _ < 2 ^ 54 * 2 ^ 127 + 2 ^ 127 := by omega
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 4 (by norm_num) 2 (hQ.trans (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hS.mono hv⟩) fun Ql vs14 e14 hQl => ?_
  rw [← hQd] at hQl
  refine Spec.emit_step (w := ow (Q / 2 ^ (32 * 1) % 2 ^ 32 * 2 ^ 32)) (fun vs hv => by
      rw [sem_shl ((hQl.limb (k := 1) (by norm_num)).mono hv), ow_shl]) fun q1 vs15 e15 hq1 => ?_
  refine Spec.emit_step (w := ow Q) (fun vs hv => by
      rw [sem_add (hq1.mono hv) ((hQl.limb (k := 0) (by norm_num)).mono (by ext_tac)),
        two_limbs (hQ.trans (by norm_num))]) fun q vs16 e16 hq => ?_
  refine Spec.emit_step (w := ow (w / 2 ^ 63 * 2 ^ 63)) (fun vs hv => by
      rw [sem_shl (hsg.mono (by ext_tac)), sgn_shl hw]) fun ss vs17 e17 hss => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_add (hq.mono (by ext_tac)) (hss.mono hv), ow_add], trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans (by unfold lgpTSub; rfl)⟩

/-! ## Results from `2^-1022·1.3` to `2^-53·0.44` -/

/-- The accurate path for `3·2^-1022 ≤ |x| < 2^-53` up to its output, from the word `xb` of `x`:
`N`, the sign word and the exponent field. -/
def gLgpTNN (xb : ℕ) : Gen (List ℕ × ℕ × ℕ) := do
  let c ⇐ Gen.noted "log10(1 + x) for 3*2^-1022 <= |x| < 2^-53, up to the common scale 2^(E - 981)."
    gCst
  let dc ⇐ gDec c xb
  let C ⇐ Gen.noted "P = m * (2^130 / ln 10), m the mantissa of x: the linear term."
    (constLimbs iC130 5)
  let P ⇐ mulLimbs c.1 dc.2.2.2.1 C
  let c899 ⇐ Gen.noted "\nU ~ |x| scaled, taken as 0 for exponent fields below 899 (negligible)."
    (Gen.emit (.const (ow 899)))
  let lt ⇐ Gen.emit (.ltu dc.2.1 c899)
  let E' ⇐ Gen.emit (.sel lt c899 dc.2.1)
  let s ⇐ Gen.emit (.sub E' c899)
  let pw ⇐ gPow2 c s 3
  let f ⇐ Gen.emit (.sub c.2.1 lt)
  let Mf ⇐ mulLimbs c.1 dc.2.2.2.1 [f]
  let U ⇐ mulLimbs c.1 Mf pw
  let PU ⇐ Gen.noted "\nD1: the quadratic term x^2 / 2 (times 1/ln 10)." (mulLimbs c.1 P U)
  let D1 ⇐ gShr c PU 5 17 5
  let UU ⇐ Gen.noted "D2: the cubic term x^3 / 3." (mulLimbs c.1 U U)
  let PUU ⇐ mulLimbs c.1 P UU
  let K ⇐ constLimbs iK3 4
  let PUUK ⇐ mulLimbs c.1 PUU K
  let D2 ⇐ gShr c PUUK 15 0 3
  let A ⇐ Gen.noted "\nN = P + D2 - D1 for x > 0, P + D2 + D1 for x < 0."
    (gAdd c P (D2 ++ List.replicate 4 c.2.2))
  let D1p ⇐ selLimbs dc.2.2.2.2 D1 (List.replicate 5 c.2.2)
  let B ⇐ gAdd c A (D1p ++ List.replicate 3 c.2.2)
  let D1m ⇐ selLimbs dc.2.2.2.2 (List.replicate 5 c.2.2) D1
  let N ⇐ gSubSat c B (D1m ++ List.replicate 4 c.2.2)
  pure (N.take 8, dc.2.2.2.2, dc.2.1)

/-- The accurate path for `3·2^-1022 ≤ |x| < 2^-53`, from the word `xb` of `x`. -/
def gLgpTN (xb : ℕ) : Gen ℕ := do
  let r ⇐ gLgpTNN xb
  let o ⇐ Gen.noted "Round N / 2^224 to binary64 with the sign of x." (gFixOut r.1 r.2.1)
  let ce ⇐ Gen.noted "Move the exponent by E - 981." (Gen.emit (.shl r.2.2 52))
  let r1 ⇐ Gen.emit (.add o ce)
  let k981 ⇐ Gen.emit (.const (ow (981 * 2 ^ 52)))
  Gen.emit (.sub r1 k981)

/-- What the word program needs of the word `w`. -/
def LgpTPre (w : ℕ) : Prop :=
  3 ≤ arcE w ∧ arcE w ≤ 969 ∧ 2 ^ 180 ≤ lgpTN w ∧ lgpTN w < 2 ^ 185

theorem lgpTPre_of {x : Binary64} (hx : Fin64 x)
    (h3 : 3 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h970 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    LgpTPre (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := lgpTNorm_full hx h3 h970
  exact ⟨by unfold arcE; omega, by unfold arcE; omega, h1, h2⟩

/-- The output word before the exponent moves: from `978·2^52` to `2^63 + 1024·2^52`. -/
private theorem c64Bits_ge {N : ℕ} (hlo : 2 ^ 180 ≤ N) (s : Bool) : 978 * 2 ^ 52 ≤ c64Bits N s := by
  have : 180 ≤ N.log2 := (Nat.le_log2 (by positivity)).2 hlo
  unfold c64Bits
  have : 978 * 2 ^ 52 ≤ (N.log2 + 798) * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The accurate path for `3·2^-1022 ≤ |x| < 2^-53` up to its output, as a word program**:
`N = lgpTN w`. -/
theorem gLgpTNN_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) (hP : LgpTPre w) :
    Spec ρ₀ (gLgpTNN xb) (fun vs => Has vs xb (ow w))
      (fun o vs => LV vs o.1 8 (lgpTN w) ∧ Has vs o.2.1 (if arcS w then 1 else 0) ∧
        Has vs o.2.2 (ow (arcE w))) := by
  obtain ⟨hE3, hE969, hN0, hN1⟩ := hP
  have hM := arcM_lt w
  unfold gLgpTNN
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun dc vs2 e2 ⟨_, hEw, _, hm, hsg⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := iC130) (n := 5) (by unfold iC130; norm_num))
    (fun _ _ => trivial) fun C vs3 e3 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hm.mono (by ext_tac), hC.mono hv⟩) fun P vs4 e4 hPl => ?_
  have hPv : arcM w * iC130 = lgpTP w := rfl
  rw [hPv] at hPl
  have hPb : lgpTP w < 2 ^ 183 := by
    unfold lgpTP
    have : iC130 < 2 ^ 130 := by unfold iC130; norm_num
    calc arcM w * iC130 < 2 ^ 53 * 2 ^ 130 := Nat.mul_lt_mul_of_lt_of_le hM this.le (by norm_num)
      _ = 2 ^ 183 := by norm_num
  -- `u`
  refine Spec.emit_step (w := ow 899) (fun _ _ => rfl) fun c899 vs5 e5 hc899 => ?_
  refine Spec.emit_step (w := ow (if arcE w < 899 then 1 else 0)) (fun vs hv => by
      rw [sem_ltu (hEw.mono (by ext_tac)) (hc899.mono hv), ow_ltu (by omega) (by norm_num)])
    fun lt vs6 e6 hlt => ?_
  set E' := if arcE w < 899 then 899 else arcE w with hE'
  refine Spec.emit_step (w := ow E') (fun vs hv => by
      rw [sem_sel (hlt.mono hv) (hc899.mono (by ext_tac)) (hEw.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), hE']
      by_cases h : arcE w < 899
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (by norm_num)), ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)), ite_eq_right_of_eq_false _ _ (eq_false h)]) fun Ew vs7 e7 hEw' => ?_
  refine Spec.emit_step (w := ow (E' - 899)) (fun vs hv => by
      rw [sem_sub (hEw'.mono hv) (hc899.mono (by ext_tac)), ow_sub (by rw [hE']; split_ifs <;> omega)
        (by rw [hE']; split_ifs <;> omega)]) fun s vs8 e8 hs => ?_
  have hS70 : E' - 899 ≤ 70 := by rw [hE']; split_ifs <;> omega
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := E' - 899) (by omega) 3 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun pw vs9 e9 hpw => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hpw
  set fv := if arcE w < 899 then 0 else 1 with hfv
  refine Spec.emit_step (w := ow fv) (fun vs hv => by
      rw [sem_sub (hc.2.1.mono (by ext_tac)) (hlt.mono (by ext_tac)), hfv]
      by_cases h : arcE w < 899
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]; rfl) fun f vs10 e10 hf => ?_
  have hF : LV vs10 [f] 1 fv := LV.single hf (by rw [hfv]; split_ifs <;> norm_num)
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hm.mono (by ext_tac), hF.mono hv⟩) fun Mf vs11 e11 hMf => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hMf.mono hv, hpw.mono (by ext_tac)⟩) fun U vs12 e12 hU => ?_
  have hUv : arcM w * fv * 2 ^ (E' - 899) = lgpTu w := by
    unfold lgpTu; rw [hfv, hE']
    by_cases h : arcE w < 899
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]; ring
  rw [hUv] at hU
  have hUb : lgpTu w < 2 ^ 123 := by
    rw [← hUv]
    have : fv ≤ 1 := by rw [hfv]; split_ifs <;> norm_num
    calc arcM w * fv * 2 ^ (E' - 899) ≤ arcM w * 1 * 2 ^ 70 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ this) (Nat.pow_le_pow_right (by norm_num) hS70)
      _ < 2 ^ 53 * 1 * 2 ^ 70 := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity); omega
      _ = 2 ^ 123 := by norm_num
  -- `D1`
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPl.mono (by ext_tac), hU.mono hv⟩) fun PU vs13 e13 hPU => ?_
  have hD1b : lgpTP w * lgpTu w / 2 ^ (32 * 5 + 17) < 2 ^ (32 * 5) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc lgpTP w * lgpTu w < 2 ^ 183 * 2 ^ 123 := Nat.mul_lt_mul_of_lt_of_le hPb hUb.le (by positivity)
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 5 (by norm_num) 5 hD1b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hPU.mono hv⟩) fun D1 vs14 e14 hD1 => ?_
  have hD1v : lgpTP w * lgpTu w / 2 ^ (32 * 5 + 17) = lgpTD1 w := rfl
  rw [hD1v] at hD1 hD1b
  -- `D2`
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU.mono (by ext_tac), hU.mono (by ext_tac)⟩)
    fun UU vs15 e15 hUU => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPl.mono (by ext_tac), hUU.mono hv⟩) fun PUU vs16 e16 hPUU => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := iK3) (n := 4) (by unfold iK3; norm_num))
    (fun _ _ => trivial) fun K vs17 e17 hK => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPUU.mono (by ext_tac), hK.mono hv⟩) fun PUUK vs18 e18 hPUUK => ?_
  have hD2b : lgpTP w * (lgpTu w * lgpTu w) * iK3 / 2 ^ (32 * 15 + 0) < 2 ^ (32 * 3) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hK3 : iK3 < 2 ^ 127 := by unfold iK3; norm_num
    have := Nat.mul_lt_mul_of_lt_of_le hUb hUb.le (by positivity)
    have := Nat.mul_lt_mul_of_lt_of_le hPb this.le (by positivity)
    have := Nat.mul_lt_mul_of_lt_of_le this hK3.le (by positivity)
    exact this.trans_le (by norm_num)
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 15 (by norm_num) 3 hD2b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hPUUK.mono hv⟩) fun D2 vs19 e19 hD2 => ?_
  have hD2v : lgpTP w * (lgpTu w * lgpTu w) * iK3 / 2 ^ (32 * 15 + 0) = lgpTD2 w := rfl
  rw [hD2v] at hD2 hD2b
  -- `N`
  have hz : Has vs19 c.2.2 0 := hc.2.2.mono (by ext_tac)
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPl.mono (by ext_tac), ((hD2.pad hz 4).mono hv)⟩)
    fun A vs20 e20 hA => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := dc.2.2.2.2) (w := if arcS w then 1 else 0) (n := 5))
    (fun vs hv => ⟨hsg.mono (by ext_tac), hD1.mono (by ext_tac), (LV.zeros hz 5).mono (by ext_tac)⟩)
    fun D1p vs21 e21 hD1p => ?_
  have hsel : ∀ {α : Type} (x y : α),
      (if 0 < (if arcS w then (1 : BitVec 64) else 0).toNat then x else y) = if arcS w then x else y := by
    intro α x y; cases arcS w <;> rfl
  rw [hsel] at hD1p
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono (by ext_tac),
      (hD1p.pad (hz.mono (by ext_tac)) 3).mono hv⟩) fun B vs22 e22 hB => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := dc.2.2.2.2) (w := if arcS w then 1 else 0) (n := 5))
    (fun vs hv => ⟨hsg.mono (by ext_tac), (LV.zeros hz 5).mono (by ext_tac), hD1.mono (by ext_tac)⟩)
    fun D1m vs23 e23 hD1m => ?_
  rw [hsel] at hD1m
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hB.mono (by ext_tac),
      (hD1m.pad (hz.mono (by ext_tac)) 4).mono hv⟩) fun N vs24 e24 hN => ?_
  have hNv : lgpTP w + lgpTD2 w + (if arcS w then lgpTD1 w else 0) - (if arcS w then 0 else lgpTD1 w) =
      lgpTN w := rfl
  rw [hNv] at hN
  have hN8 := hN.take 8 (by norm_num) (hN1.trans (by norm_num))
  exact Spec.ret fun vs hv => ⟨hN8.mono hv, hsg.mono (by ext_tac), hEw.mono (by ext_tac)⟩

private theorem gLgpTN_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) (hP : LgpTPre w) :
    Spec ρ₀ (gLgpTN xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (lgpTNorm w))) := by
  have hE3 := hP.1
  have hE969 := hP.2.1
  have hN0 := hP.2.2.1
  have hN1 := hP.2.2.2
  unfold gLgpTN
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gLgpTNN_spec ρ₀ hw hP) (fun vs hv => hx.mono hv)
    fun r vs24 e24 ⟨hN8, hsg, hEw⟩ => ?_
  refine Spec.gen_step (gFixOut_spec ρ₀ (sb := arcS w) hN8.2.1 (le_trans (by norm_num) hN0) (hN1.trans (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hN8.1 hv, by rw [lval_mono hN8.1 hv, hN8.2.2], hsg.mono hv⟩)
    fun o vs25 e25 ho => ?_
  -- the exponent
  refine Spec.emit_step (w := ow (arcE w * 2 ^ 52)) (fun vs hv => by
      rw [sem_shl (hEw.mono (by ext_tac)), ow_shl]) fun ce vs26 e26 hce => ?_
  refine Spec.emit_step (w := ow (c64Bits (lgpTN w) (arcS w) + arcE w * 2 ^ 52)) (fun vs hv => by
      rw [sem_add (ho.mono (by ext_tac)) (hce.mono hv), ow_add]) fun r1 vs27 e27 hr1 => ?_
  refine Spec.emit_step (w := ow (981 * 2 ^ 52)) (fun _ _ => rfl) fun k vs28 e28 hk => ?_
  have hb1 := c64Bits_ge hN0 (arcS w)
  have hb2 := c64Bits_le (le_trans (by norm_num) hN0) (hN1.trans (by norm_num)) (arcS w)
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_sub (hr1.mono (by ext_tac)) (hk.mono hv), ow_sub (by omega) (by omega)],
      trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans (by unfold lgpTNorm; rfl)⟩

/-! ## The programs -/

/-- An accurate path on the input word `inp 0`. -/
def gInp (g : ℕ → Gen ℕ) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  g x

theorem lin_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ)
    {W : BitVec 64} (hw : ρ.word 0 = W) (g : ℕ → Gen ℕ) (V : ℕ)
    (hg : ∀ {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (xb : ℕ),
      Spec ρ₀ (g xb) (fun vs => Has vs xb (ow W.toNat)) (fun o vs => Has vs o (ow V))) :
    (Lin.compile (fun _ e => .ofBits64 e) Γ (gInp g 0).1 (gInp g 0).2).evalP pool ρ =
      ExecFloat.Binary.ofNatBits (V % 2 ^ 64) := by
  have hS : Spec ρ (gInp g) (fun vs => vs = []) (fun o vs => Has vs o (ow V)) := by
    unfold gInp
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (hg ρ xb) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  generalize hG : gInp g 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (V % 2 ^ 64))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat]

/-- The accurate path for `|x| < 3·2^-1022` as MathriIR, on the word on top of the context. -/
def lgpTSIR (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gInp gLgpTS 0).1 (gInp gLgpTS 0).2

/-- The accurate path for `3·2^-1022 ≤ |x| < 2^-53` as MathriIR, on the word on top of the context. -/
def lgpTNIR (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gInp gLgpTN 0).1 (gInp gLgpTN 0).2

set_option compiler.extract_closed false in
/-- The accurate path for `|x| < 3·2^-1022` as the cold C function `log10p1_accurate_sub`. -/
def lgpTSCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate_sub" .cold (lgpTSIR [.u64])
    (.tcons (.var .zero) .tnil)

set_option compiler.extract_closed false in
/-- The accurate path for `3·2^-1022 ≤ |x| < 2^-53` as the cold C function `log10p1_accurate_tiny`. -/
def lgpTNCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate_tiny" .cold (lgpTNIR [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lgpTSCall` computes, as a function of the word. -/
def lgpTSF (w : BitVec 64) : Binary64 :=
  (lgpTSCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

/-- What `lgpTNCall` computes, as a function of the word. -/
def lgpTNF (w : BitVec 64) : Binary64 :=
  (lgpTNCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgpTSCall_ir : AccIR64 lgpTSCall lgpTSF := by
  intro Γ ρ w
  rw [lgpTSF, lgpTSCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

theorem lgpTNCall_ir : AccIR64 lgpTNCall lgpTNF := by
  intro Γ ρ w
  rw [lgpTNF, lgpTNCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `|x| < 3·2^-1022` as a program keeps its promise.** -/
theorem lgpTSCall_spec : LgpTSAccSpec lgpTSF := by
  intro x hx h0 h3
  rw [sp64_bits] at h3
  have hw := toNatBits_lt64 x
  have hE : lgpTSF (F64.bits64 x) = ExecFloat.Binary.ofNatBits (lgpTSub (F64.bits64 x).toNat % 2 ^ 64) := by
    rw [lgpTSF, lgpTSCall, call_top]
    exact lin_eval _ _ (word_cons_zero .nil _) gLgpTS _ fun ρ₀ xb => by
      rw [sp64_bits]; exact gLgpTS_spec ρ₀ hw h3
  have hlt : lgpTSub (ExecFloat.Binary.toNatBits x) < 2 ^ 64 := by
    have hn54 : lgpTn (ExecFloat.Binary.toNatBits x) < 2 ^ 54 := by unfold lgpTn; split_ifs <;> omega
    have hC : iC128s < 2 ^ 127 := by unfold iC128s; norm_num
    have hQ : (lgpTn (ExecFloat.Binary.toNatBits x) * iC128s + 2 ^ 127) / 2 ^ 128 < 2 ^ 54 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      have := Nat.mul_lt_mul_of_lt_of_le hn54 hC.le (by norm_num)
      calc _ < 2 ^ 54 * 2 ^ 127 + 2 ^ 127 := by omega
        _ ≤ _ := by norm_num
    unfold lgpTSub; omega
  rw [hE, sp64_bits, Nat.mod_eq_of_lt hlt]
  exact lgpTSub_spec hx h3 h0

/-- **The accurate path for `3·2^-1022 ≤ |x| < 2^-53` as a program keeps its promise.** -/
theorem lgpTNCall_spec : LgpTNAccSpec lgpTNF := by
  intro x hx h3 h970
  rw [sp64_bits] at h3 h970
  have hw := toNatBits_lt64 x
  have hE : lgpTNF (F64.bits64 x) = ExecFloat.Binary.ofNatBits (lgpTNorm (F64.bits64 x).toNat % 2 ^ 64) := by
    rw [lgpTNF, lgpTNCall, call_top]
    exact lin_eval _ _ (word_cons_zero .nil _) gLgpTN _ fun ρ₀ xb => by
      rw [sp64_bits]; exact gLgpTN_spec ρ₀ hw (lgpTPre_of hx h3 h970)
  have hlt : lgpTNorm (ExecFloat.Binary.toNatBits x) < 2 ^ 64 := by
    obtain ⟨-, hE, hN0, hN1⟩ := lgpTPre_of hx h3 h970
    have := c64Bits_le (le_trans (by norm_num) hN0) (hN1.trans (by norm_num))
      (arcS (ExecFloat.Binary.toNatBits x))
    unfold lgpTNorm; omega
  rw [hE, sp64_bits, Nat.mod_eq_of_lt hlt]
  exact lgpTNorm_spec hx h3 h970

end Mathri.Log10p1
