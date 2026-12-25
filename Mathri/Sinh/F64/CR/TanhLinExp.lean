/-
The exponential of the binary64 `tanh` accurate path as a word program (`gThExp`): from the word
`xb` of `w` (the word of `m = -2a`), `exp`'s reduction `Y` (`Mathri.Exp.gRedEY`), `exp2`'s split and
kernel (`Mathri.Exp2.gSplit`, `gKer`), `N = 2^128 + R`, `P = N·2^(ie' - 1979)` (`gPow2`, `gMulShr`),
and the 7 limbs of `X1 = 2^197 + P` and `Y1 = 2^197 - P`, i.e. `thExpXY E Y`.
-/
module

public import Mathri.Sinh.F64.CR.TanhAcc
public import Mathri.Exp.F64.CR.LinRed
public import Mathri.Exp2.F64.CR.LinAcc
public import Mathri.Atan.F64.CR.LinBase

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Exp

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The exponential, from the word `xb` of `w`: the 7 limbs of `X1` and of `Y1`. -/
def gThExp (I : ℕ) (E : A64Data) (c : ℕ × ℕ × ℕ) (xb : ℕ) : Gen (List ℕ × List ℕ) := do
  let Y ⇐ Gen.noted "Exp of m = -2a: reduction Y = 2^ie 2^f, then the kernel R of 2^f"
    (gRedEY I xb)
  let o ⇐ gSplit Y
  let R ⇐ gKer E o.1 o.2.1
  let t ⇐ Gen.noted "\nP = (2^128 + R) 2^(ie - 1979) = e^-2a (197 frac. bits)"
    (constLimbs (2 ^ 128) 6)
  let N ⇐ gAdd c R t
  let k ⇐ Gen.emit (.const (ow 1979))
  let s ⇐ gSubW c o.2.2 k
  let P2 ⇐ gPow2 c s 6
  let P ⇐ gMulShr c N P2 0 0 7
  let T ⇐ Gen.noted "X1 = 1 + e^-2a and Y1 = 1 - e^-2a, scaled by 2^197" (constLimbs (2 ^ 197) 7)
  let X1 ⇐ gAdd c T P
  let Y1 ⇐ gSubSat c T P
  return (X1.take 7, Y1)

/-- **The exponential as a word program**, given the facts of the analysis
(`Mathri.Sinh.thExpAcc_spec`). -/
theorem gThExp_spec (ρ₀ : Env Γ₀) {I : ℕ} {E : A64Data} (hI : AE64Inst I) (hD : A64LinOK E = true)
    {c : ℕ × ℕ × ℕ} {xb w : ℕ} (hw : w < 2 ^ 64) (hE1 : 967 ≤ w / 2 ^ 52 % 2048)
    (hE2 : w / 2 ^ 52 % 2048 ≤ 1032) (hY : ae64Red I w < 2 ^ 140)
    (hie1 : 1979 ≤ ae64Red I w / 2 ^ 128) (hie2 : ae64Red I w / 2 ^ 128 ≤ 2047)
    (_hR : (a64KerY E (ae64Red I w)).1 < 2 ^ 128) (hP : thExpP E (ae64Red I w) < 2 ^ 197) :
    Spec ρ₀ (gThExp I E c xb) (fun vs => Cst vs c ∧ Has vs xb (ow w))
      (fun o vs => LV vs o.1 7 (thExpXY E (ae64Red I w)).1 ∧
        LV vs o.2 7 (thExpXY E (ae64Red I w)).2) := by
  set Y := ae64Red I w with hYd
  unfold gThExp
  refine Spec.start fun vs0 ⟨hc, hx⟩ => ?_
  refine Spec.gen_step (gRedEY_spec ρ₀ (xb := xb) (W := ow w) hI (by rw [ow_toNat hw]; exact hE1)
      (by rw [ow_toNat hw]; exact hE2))
    (fun vs hv => hx.mono hv) fun Y' vs1 e1 ⟨hY1, hY2, hY3⟩ => ?_
  rw [ow_toNat hw] at hY3
  refine Spec.gen_step (gSplit_spec ρ₀ Y' (YV := Y) hY.le)
    (fun vs hv => ⟨Limbs.mono hY1 hv, hY2, by rw [lval_mono hY1 hv]; exact hY3⟩)
    fun op vs2 e2 ⟨hU1, hU2, hU3, hi0, hie0⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hU2 (I := Y / 2 ^ 122 % 64) (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hU1 hv, by rw [lval_mono hU1 hv, hU3]; exact Nat.mod_lt _ (by positivity),
      hi0.mono hv⟩)
    fun Rl vs3 e3 ⟨hR1, hR2, hR3, _⟩ => ?_
  rw [lval_mono hU1 e3, hU3] at hR3
  set vR := (a64KerY E Y).1 with hvR
  have hvR' : a64R E (Y / 2 ^ 122 % 64) (Y % 2 ^ 122) = vR := rfl
  rw [hvR'] at hR3
  have lR : LV vs3 Rl 6 vR := ⟨hR1, hR2, hR3⟩
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 128) (n := 6) (by norm_num)) (fun _ _ => trivial)
    fun t vs4 e4 ht => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := Rl) (y := t) (n := 6) (vx := vR) (vy := 2 ^ 128))
    (fun vs hv => ⟨hc.mono (by ext_tac), lR.mono (by ext_tac), ht.mono hv⟩) fun N vs5 e5 hN => ?_
  refine Spec.emit_step (w := ow 1979) (fun _ _ => rfl) fun k vs6 e6 hk => ?_
  have hie64 : Y / 2 ^ 128 < 2 ^ 64 := by omega
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := op.2.2) (b := k) (A := Y / 2 ^ 128) (B := 1979)
      hie64 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hie0.mono (by ext_tac), hk.mono hv⟩) fun s vs7 e7 hs => ?_
  set S := Y / 2 ^ 128 - 1979 with hSd
  have hS : S ≤ 68 := by omega
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := s) (S := S) (by omega) 6 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun P2 vs8 e8 hP2 => ?_
  have hP' : 2 ^ S % 2 ^ (32 * 6) = 2 ^ S :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [hP'] at hP2
  have hPv : (vR + 2 ^ 128) * 2 ^ S / 2 ^ (32 * 0 + 0) = thExpP E Y := by
    rw [show 32 * 0 + 0 = 0 by norm_num, pow_zero, Nat.div_one, thExpP, ← hvR, Nat.add_comm vR]
  have hb : (vR + 2 ^ 128) * 2 ^ S / 2 ^ (32 * 0 + 0) < 2 ^ (32 * 7) := by
    rw [hPv]; exact lt_of_lt_of_le hP (by norm_num)
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := N) (b := P2) (na := 7) (nb := 6)
      (va := vR + 2 ^ 128) (vb := 2 ^ S) (by norm_num) 0 (r := 0) (by norm_num) 7 hb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hN.mono (by ext_tac), hP2.mono hv⟩) fun P vs9 e9 hPl => ?_
  rw [hPv] at hPl
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 197) (n := 7) (by norm_num)) (fun _ _ => trivial)
    fun T vs10 e10 hT => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := T) (y := P) (n := 7))
    (fun vs hv => ⟨hc.mono (by ext_tac), hT.mono hv, hPl.mono (by ext_tac)⟩) fun X1 vs11 e11 hX1 => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := T) (y := P) (n := 7))
    (fun vs hv => ⟨hc.mono (by ext_tac), hT.mono (by ext_tac), hPl.mono (by ext_tac)⟩)
    fun Y1 vs12 e12 hY1' => ?_
  refine Spec.ret fun vs hv => ⟨((hX1.mono (by ext_tac)).take 7 (by norm_num) (by omega)), hY1'.mono hv⟩

end Mathri.Sinh
