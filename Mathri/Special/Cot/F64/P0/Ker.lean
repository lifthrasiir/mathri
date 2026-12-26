/-
The kernel of the faithful binary64 `cot`, `csc` and `sec` (`Mathri.Special.Cot.Kind`), without FMA: the
numerator and the denominator as double-doubles, `(1, 0)` or the pair kernel of `mathri_sin_cr`
(`Mathri.NoFma.nfCRKP`) at the table entry `i` (`sin x`) or `i + 64` (`cos x`), divided as
double-doubles by the quotient of `mathri_tan_p0` (`Mathri.Tan.nfTanQ`) and rounded once
(`ndKer_ok`).
-/
module

public import Mathri.Special.Cot.Kind
public import Mathri.Tan.F64.NoFma
import Mathri.Sin.F64.CR.FastTable
import Mathri.Cos.F64.Fn

@[expose] public section

namespace Mathri.Special.Cot

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.Cos Mathri.Tan Mathri.NoFma Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- `1` in binary64. -/
def w1 : Nat := 0x3ff0000000000000

/-- The quotient of the kind `k` as a double-double. -/
def ndPair (k : Kind) (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 × Binary64 :=
  match k with
  | .cot => nfTanQ (kp (i + 64#32) rh rl).1 (kp (i + 64#32) rh rl).2 (kp i rh rl).1 (kp i rh rl).2
  | .csc => nfTanQ (ExecFloat.Binary.ofNatBits w1) (ExecFloat.Binary.ofNatBits 0)
      (kp i rh rl).1 (kp i rh rl).2
  | .sec => nfTanQ (ExecFloat.Binary.ofNatBits w1) (ExecFloat.Binary.ofNatBits 0)
      (kp (i + 64#32) rh rl).1 (kp (i + 64#32) rh rl).2

/-- The faithful kernel: `RN(q + ql)`. -/
def ndKer (k : Kind) (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  (ndPair k kp i rh rl).1 + (ndPair k kp i rh rl).2

/-- **The kernel's promise**, as `Mathri.Tan.TanNfKerOK`: on the reduction of `nfPH_spec` and
`nfCW_oks`, and where `|sin x|` and `|cos x|` are at least `2^-61`, within one ulp. -/
def NdKerOK (F : ℝ → ℝ) (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ 1 / 2 ^ 69 * |x - K * Real.pi / 128| + 1 / 2 ^ 126 →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    Fin64 (ker i rh rl) ∧ |val (ker i rh rl) - F x| ≤ ulp (F x)

set_option maxRecDepth 10000 in
/-- **The faithful kernel is within one ulp.** -/
theorem ndKer_ok (k : Kind) {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : NfKerPOK kp) : NdKerOK k.F (ndKer k kp) := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨fs1, fs2, es, ls⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh hl hrh0
    (by congr 1; ring) hr hred hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc1, fc2, ec, lc⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128)
    (idx_add64 hi) frh frl hh hl hrh0 (by congr 1; push_cast; ring) hr hred hS'
  rw [Real.sin_add_pi_div_two] at ec lc
  have hs1 := Real.abs_sin_le_one x
  have hc1 := Real.abs_cos_le_one x
  obtain ⟨f1, v1⟩ := of_decodes (w := w1) (q := 1) (by decide +kernel)
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v1 v0
  have e1 : |val (ExecFloat.Binary.ofNatBits w1 : Binary64) +
      val (ExecFloat.Binary.ofNatBits 0 : Binary64) - 1| ≤ 41 / 2 ^ 64 * |(1 : ℝ)| := by
    rw [v1, v0, add_zero, sub_self, abs_zero]; positivity
  have l1 : |val (ExecFloat.Binary.ofNatBits 0 : Binary64)| ≤ 1 / 2 ^ 10 * |(1 : ℝ)| := by
    rw [v0, abs_zero]; positivity
  have h1 : (1 : ℝ) / 2 ^ 61 ≤ |(1 : ℝ)| := by rw [abs_one]; norm_num
  have hq : Fin64 (ndPair k kp i rh rl).1 ∧ Fin64 (ndPair k kp i rh rl).2 ∧
      |val (ndPair k kp i rh rl).1 + val (ndPair k kp i rh rl).2 - k.F x| ≤
        1 / 2 ^ 56 * |k.F x| := by
    cases k
    · exact tqn_spec fc1 fc2 fs1 fs2 hC hc1 hS hs1 ec lc es ls
    · exact tqn_spec f1 f0 fs1 fs2 h1 abs_one.le hS hs1 e1 l1 es ls
    · exact tqn_spec f1 f0 fc1 fc2 h1 abs_one.le hC hc1 e1 l1 ec lc
  obtain ⟨g1, g2, e⟩ := hq
  set q := (ndPair k kp i rh rl).1
  set ql := (ndPair k kp i rh rl).2
  have hT : |k.F x| ≤ 2 ^ 61 := by
    have hN : |k.N x| ≤ 1 := by
      cases k
      · exact hc1
      · exact abs_one.le
      · exact abs_one.le
    have hD : 1 / 2 ^ 61 ≤ |k.D x| := by
      cases k
      · exact hS
      · exact hS
      · exact hC
    unfold Kind.F
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hD)]
    linarith only [hN, mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 ^ 61),
      show (2 : ℝ) ^ 61 * (1 / 2 ^ 61) = 1 by norm_num]
  have hz : |val q + val ql| ≤ 2 ^ 62 := by
    have := abs_sub_abs_le_abs_sub (val q + val ql) (k.F x)
    linarith only [this, e, hT, show (2 : ℝ) ^ 61 + 1 / 2 ^ 56 * 2 ^ 61 ≤ 2 ^ 62 by norm_num]
  have fs : Fin64 (q + ql) := add_fin g1 g2 (hz.trans (by norm_num))
  unfold ndKer
  refine ⟨fs, ?_⟩
  rw [add_val fs]
  refine faithful (e.trans ?_)
  have h2 := ulp_ge (k.F x)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h2
  linarith only [h2, abs_nonneg (k.F x)]

/-! ## The program -/

/-- `RN(q + ql)` of `Mathri.Tan.nfTanQ`, in the context `[dl, dh, nl, nh, …]`. -/
def quotIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "q" (.div64 (v# 3) (v# 1))
  (.let_ "dh_hi" (.ofBits64 (.shl (.shr (.bits64 (v# 2)) 27) 27))
  (.let_ "q_hi" (.ofBits64 (.shl (.shr (.bits64 (v# 1)) 26) 26))
  (.let_ "p" (.mul64 (v# 1) (v# 0))
  (.let_ "pe" (.add64 (.mul64 (v# 2) (.sub64 (v# 3) (v# 1))) (.mul64 (.sub64 (v# 5) (v# 2)) (v# 3)))
  (.let_ "t" (.sub64 (.sub64 (v# 8) (v# 1)) (v# 0))
  (.let_ "t2" (.sub64 (.add64 (v# 0) (v# 8)) (.mul64 (v# 5) (v# 6)))
    (.add64 (v# 6) (.div64 (v# 0) (.add64 (v# 8) (v# 7))))))))))

/-- The kernel as a program, in the context `[rl, rh, i, …]`. The pair kernel is the C function
`sin_nf_pair` of `mathri_tan_p0`. -/
def ndKerIR (k : Kind) (ws : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  match k with
  | .cot =>
    .unpack (names := ["ch", "cl"]) (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_nf_pair" .hot
        (nfCRKPIR ws (Γ := []))
      (.tcons (.iadd (v# 2) (.word 64#32)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.unpack (names := ["sh", "sl"]) (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
      (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_nf_pair" .hot
        (nfCRKPIR ws (Γ := []))
        (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) .tnil)))) quotIR)
  | .csc =>
    .let_ "" (.f64 w1) (.let_ "" (.f64 0)
    (.unpack (names := ["sh", "sl"]) (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
      (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_nf_pair" .hot
        (nfCRKPIR ws (Γ := []))
        (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) .tnil)))) quotIR))
  | .sec =>
    .let_ "" (.f64 w1) (.let_ "" (.f64 0)
    (.unpack (names := ["ch", "cl"]) (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
      (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_nf_pair" .hot
        (nfCRKPIR ws (Γ := []))
        (.tcons (.iadd (v# 4) (.word 64#32)) (.tcons (v# 3) (.tcons (v# 2) .tnil)))) quotIR))

set_option maxRecDepth 100000 in
theorem ndKerIR_eval (k : Kind) (ws : List (BitVec 64)) :
    D1KerIR (ndKerIR k ws) (ndKer k (nfCRKP ws)) := by
  intro Γ i rh rl ρ
  cases k <;>
    (simp only [ndKerIR, quotIR, Exp.evalP, Env.get, Env.pushT, ndKer, ndPair, nfTanQ, hi, hiWord]
     rfl)

end Mathri.Special.Cot
