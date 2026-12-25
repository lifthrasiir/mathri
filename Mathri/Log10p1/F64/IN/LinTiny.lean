/-
The accurate paths of the binary64 `log10p1_in` for `0 < |x| < 2^-26` as straight-line word
programs, printed as cold C functions: those of `log10p1_cr` with truncating outputs.

* `gLgpSZ` (`log10p1_accurate_small_in`, `2^-53 ≤ |x| < 2^-26`): `log10p1_cr`'s `N'`
  (`gLgpSN`), then `log2_in`'s `Mathri.Log2.gOutZ`;
* `gLgpTZ` (`log10p1_accurate_tiny_in`, `3·2^-1022 ≤ |x| < 2^-53`): `log10p1_cr`'s `N`
  (`gLgpTNN`), `gOutZ`, and the exponent moved by `E - 981`;
* `gLgpSubZ` (`log10p1_accurate_sub_in`, `0 < |x| < 3·2^-1022`): `log10p1_cr`'s product
  `n·Cs` (`gLgpTS`), shifted by 128 bits without the rounding term: the floor `q`, with the sign of
  `x`.

The first two give strict truncations of `log10p1 x` (`lgpSInCall_spec`, `lgpTInCall_spec`); the
ends `endsSF(z, bits(x))` of the third enclose it strictly (`lgpSubInCall_spec`). Axiom
`Mathri.TMD.log10p1_in_tmd`.
-/
module

public import Mathri.Log10p1.F64.CR.LinSmall
public import Mathri.Log10p1.F64.CR.LinTiny
public import Mathri.Log10p1.F64.IN.Acc
public import Mathri.Log2.F64.IN.LinOut
public import Mathri.Asinh.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan Mathri.Asinh Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (gOutZ gOutZ_spec c64BitsZ AccIR64 call_top)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- What the accurate path for `2^-53 ≤ |x| < 2^-26` of `log10p1_in` promises, on the word of
`x`. -/
def LgpSInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 53 ≤ |val x| → |val x| < 1 / 2 ^ 26 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 →
    TruncOK (acc (F64.bits64 x)) (l10p1 (val x))

/-- What the accurate path for `3·2^-1022 ≤ |x| < 2^-53` of `log10p1_in` promises. -/
def LgpTInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 3 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52 →
    TruncOK (acc (F64.bits64 x)) (l10p1 (val x))

/-- What the accurate path for `0 < |x| < 3·2^-1022` of `log10p1_in` promises: the ends from its
word and that of `x` enclose `log10p1 x` strictly. -/
def LgpSubInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → val x ≠ 0 → ExecFloat.Binary.toNatBits x % 2 ^ 63 < 3 * 2 ^ 52 →
    EnclX (endsSF (acc (F64.bits64 x)) (F64.bits64 x)).1 (endsSF (acc (F64.bits64 x)) (F64.bits64 x)).2
      (l10p1 (val x))

/-! ## `2^-53 ≤ |x| < 2^-26` -/

/-- The accurate path for `2^-53 ≤ |x| < 2^-26`, from the word `xb` of `x`. -/
def gLgpSZ (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "log10(1 + x) for 2^-53 <= |x| < 2^-26, truncated toward zero." (gLgpSN xb)
  gOutZ r.1 r.2

theorem gLgpSZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) (hP : LgpSPre w) :
    Spec ρ₀ (gLgpSZ xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (lgpSIn w))) := by
  have hN0 := hP.2.2.1
  have hN1 := hP.2.2.2
  unfold gLgpSZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gLgpSN_spec ρ₀ hw hP) (fun vs hv => hx.mono hv) fun r vs1 e1 ⟨hT, hsg⟩ => ?_
  exact Spec.last (gOutZ_spec ρ₀ (sb := arcS w) hT.2.1 hN0 hN1)
    (fun vs hv => ⟨Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2], hsg.mono hv⟩)
    fun o vs hv h => h

/-! ## `3·2^-1022 ≤ |x| < 2^-53` -/

/-- What the word program needs of the word `w`, without the axiom. -/
theorem lgpTPre_in {x : Binary64} (hx : Fin64 x)
    (h3 : 3 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h970 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    LgpTPre (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := lgpTN_near hx h3 h970
  exact ⟨h3, h4, h1, h2⟩

/-- The truncated word before the exponent moves: at least `978·2^52`. -/
private theorem c64BitsZ_ge {N : ℕ} (hlo : 2 ^ 180 ≤ N) (s : Bool) : 978 * 2 ^ 52 ≤ c64BitsZ N s := by
  have hL : 180 ≤ N.log2 := (Nat.le_log2 (by positivity)).2 hlo
  unfold c64BitsZ
  have : 978 * 2 ^ 52 ≤ (N.log2 + 798) * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- A difference of words, without a bound on the first. -/
private theorem ow_sub' {a k : ℕ} (hk : k ≤ a) : ow a - ow k = ow (a - k) := by
  have : ow a = ow (a - k) + ow k := by rw [ow_add, Nat.sub_add_cancel hk]
  rw [this, BitVec.add_sub_cancel]

/-- The accurate path for `3·2^-1022 ≤ |x| < 2^-53`, from the word `xb` of `x`. -/
def gLgpTZ (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "log10(1 + x) for 3*2^-1022 <= |x| < 2^-53, truncated toward zero." (gLgpTNN xb)
  let o ⇐ gOutZ r.1 r.2.1
  let ce ⇐ Gen.noted "Move the exponent by E - 981." (Gen.emit (.shl r.2.2 52))
  let r1 ⇐ Gen.emit (.add o ce)
  let k981 ⇐ Gen.emit (.const (ow (981 * 2 ^ 52)))
  Gen.emit (.sub r1 k981)

theorem gLgpTZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) (hP : LgpTPre w) :
    Spec ρ₀ (gLgpTZ xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (lgpTIn w))) := by
  have hE3 := hP.1
  have hN0 := hP.2.2.1
  have hN1 := hP.2.2.2
  unfold gLgpTZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gLgpTNN_spec ρ₀ hw hP) (fun vs hv => hx.mono hv)
    fun r vs24 e24 ⟨hN8, hsg, hEw⟩ => ?_
  refine Spec.gen_step (gOutZ_spec ρ₀ (sb := arcS w) hN8.2.1 (le_trans (by norm_num) hN0)
      (hN1.trans (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hN8.1 hv, by rw [lval_mono hN8.1 hv, hN8.2.2], hsg.mono hv⟩)
    fun o vs25 e25 ho => ?_
  refine Spec.emit_step (w := ow (arcE w * 2 ^ 52)) (fun vs hv => by
      rw [sem_shl (hEw.mono (by ext_tac)), ow_shl]) fun ce vs26 e26 hce => ?_
  refine Spec.emit_step (w := ow (c64BitsZ (lgpTN w) (arcS w) + arcE w * 2 ^ 52)) (fun vs hv => by
      rw [sem_add (ho.mono (by ext_tac)) (hce.mono hv), ow_add]) fun r1 vs27 e27 hr1 => ?_
  refine Spec.emit_step (w := ow (981 * 2 ^ 52)) (fun _ _ => rfl) fun k vs28 e28 hk => ?_
  have hb1 := c64BitsZ_ge hN0 (arcS w)
  have hle : 981 * 2 ^ 52 ≤ c64BitsZ (lgpTN w) (arcS w) + arcE w * 2 ^ 52 :=
    le_trans (by norm_num) (Nat.add_le_add hb1 (Nat.mul_le_mul_right (2 ^ 52) hE3))
  have hsub := ow_sub' hle
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_sub (hr1.mono (by ext_tac)) (hk.mono hv), hsub], trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans (by unfold lgpTIn; rfl)⟩

/-! ## `0 < |x| < 3·2^-1022` -/

/-- The accurate path for `|x| < 3·2^-1022`, from the word `xb` of `x`. -/
def gLgpSubZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
    "Subnormal range, |x| < 3*2^-1022: q = floor(|x| / ln 10 / 2^-1074), with the sign of x."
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
  let C ⇐ Gen.noted "\nq = floor(n * C / 2^128), C ~ 2^128 / ln 10 - 1.12, without a rounding term."
    (constLimbs iC128s 4)
  let NC ⇐ mulLimbs c.1 [n0, n1] C
  let Q ⇐ gShr c NC 4 0 2
  let q1 ⇐ Gen.emit (.shl (Q.getD 1 0) 32)
  let q ⇐ Gen.emit (.add q1 (Q.getD 0 0))
  let ss ⇐ Gen.emit (.shl dc.2.2.2.2 63)
  Gen.emit (.add q ss)

theorem gLgpSubZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64)
    (h3 : w % 2 ^ 63 < 3 * 2 ^ 52) :
    Spec ρ₀ (gLgpSubZ xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (lgpSubIn w))) := by
  unfold gLgpSubZ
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
      rw [sem_sel (hl.mono (by ext_tac)) (hix.mono (by ext_tac)) (htt.mono hv),
        ow_sel (by split_ifs <;> norm_num)]
      unfold lgpTn; rw [← haxd]
      by_cases h : ax < 2 ^ 53
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (by norm_num)),
          ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
          ite_eq_right_of_eq_false _ _ (eq_false h), ow_sub (by omega) (by omega)])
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
  set Q := lgpTn w * iC128s / 2 ^ (32 * 4 + 0) with hQd
  have hQ : Q < 2 ^ 53 := by
    rw [hQd, Nat.div_lt_iff_lt_mul (by norm_num)]
    have : iC128s < 2 ^ 127 := by unfold iC128s; norm_num
    have := Nat.mul_lt_mul_of_lt_of_le hn54 this.le (by norm_num)
    calc _ < 2 ^ 54 * 2 ^ 127 := this
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 4 (by norm_num) 2 (hQ.trans (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hNC.mono hv⟩) fun Ql vs14 e14 hQl => ?_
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
    fun o vs _ h => ⟨h.1.1, h.1.2.trans (by unfold lgpSubIn; rfl)⟩

/-! ## As MathriIR -/

set_option compiler.extract_closed false in
/-- The accurate path for `2^-53 ≤ |x| < 2^-26` as the cold C function
`log10p1_accurate_small_in`. -/
def lgpSInCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate_small_in" .cold (zIR gLgpSZ [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lgpSInCall` computes, as a function of the word. -/
def lgpSInF (w : BitVec 64) : Binary64 :=
  (lgpSInCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgpSInCall_ir : AccIR64 lgpSInCall lgpSInF := by
  intro Γ ρ w
  rw [lgpSInF, lgpSInCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `2^-53 ≤ |x| < 2^-26` as a program keeps its promise** (axiom
`Mathri.TMD.log10p1_in_tmd`). -/
theorem lgpSInCall_spec : LgpSInAccSpec lgpSInF := by
  intro x hx hlo hhi hw
  obtain ⟨hlt, htr⟩ := lgpSIn_spec hx hlo hhi hw
  have hE : lgpSInF (F64.bits64 x) = ExecFloat.Binary.ofNatBits (lgpSIn (F64.bits64 x).toNat) := by
    rw [lgpSInF, lgpSInCall, call_top]
    exact zIR_eval _ _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact hlt)
      fun xb => gLgpSZ_spec _ (BitVec.isLt _) (by rw [sp64_bits]; exact lgpSPre_of hx hlo hhi)
  rw [hE, sp64_bits]
  exact htr

set_option compiler.extract_closed false in
/-- The accurate path for `3·2^-1022 ≤ |x| < 2^-53` as the cold C function
`log10p1_accurate_tiny_in`. -/
def lgpTInCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate_tiny_in" .cold (zIR gLgpTZ [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lgpTInCall` computes, as a function of the word. -/
def lgpTInF (w : BitVec 64) : Binary64 :=
  (lgpTInCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgpTInCall_ir : AccIR64 lgpTInCall lgpTInF := by
  intro Γ ρ w
  rw [lgpTInF, lgpTInCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `3·2^-1022 ≤ |x| < 2^-53` as a program keeps its promise** (axiom
`Mathri.TMD.log10p1_in_tmd`). -/
theorem lgpTInCall_spec : LgpTInAccSpec lgpTInF := by
  intro x hx h3 h970
  obtain ⟨hlt, htr⟩ := lgpTIn_spec hx h3 h970
  have hE : lgpTInF (F64.bits64 x) = ExecFloat.Binary.ofNatBits (lgpTIn (F64.bits64 x).toNat) := by
    rw [lgpTInF, lgpTInCall, call_top]
    exact zIR_eval _ _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact hlt)
      fun xb => gLgpTZ_spec _ (BitVec.isLt _) (by rw [sp64_bits]; exact lgpTPre_in hx h3 h970)
  rw [hE, sp64_bits]
  exact htr

set_option compiler.extract_closed false in
/-- The accurate path for `0 < |x| < 3·2^-1022` as the cold C function `log10p1_accurate_sub_in`. -/
def lgpSubInCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["x"]) "log10p1_accurate_sub_in" .cold (zIR gLgpSubZ [.u64])
    (.tcons (.var .zero) .tnil)

/-- What `lgpSubInCall` computes, as a function of the word. -/
def lgpSubInF (w : BitVec 64) : Binary64 :=
  (lgpSubInCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lgpSubInCall_ir : AccIR64 lgpSubInCall lgpSubInF := by
  intro Γ ρ w
  rw [lgpSubInF, lgpSubInCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

/-- **The accurate path for `0 < |x| < 3·2^-1022` as a program keeps its promise** (axiom
`Mathri.TMD.log10p1_in_tmd`). -/
theorem lgpSubInCall_spec : LgpSubInAccSpec lgpSubInF := by
  intro x hx h0 h3
  obtain ⟨hlt, henc⟩ := lgpSubIn_encl hx h3 h0
  have hw := toNatBits_lt64 x
  have hE : lgpSubInF (F64.bits64 x) = ExecFloat.Binary.ofNatBits (lgpSubIn (F64.bits64 x).toNat) := by
    rw [lgpSubInF, lgpSubInCall, call_top]
    exact zIR_eval _ _ (word_cons_zero .nil _) (by rw [sp64_bits]; exact hlt)
      fun xb => gLgpSubZ_spec _ (BitVec.isLt _) (by rw [sp64_bits]; exact h3)
  rw [hE, sp64_bits]
  exact henc

end Mathri.Log10p1
