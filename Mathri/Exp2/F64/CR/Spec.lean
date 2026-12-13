/-
The correctly rounded binary64 `exp2` of `Mathri.Exp2.F64.Fn` against its promise, from the
promises of its kernel (`E64KerSpec`) and of its accurate path (`E64AccSpec`).

From `-1022` up the fast path returns `RN(2^x)` when Ziv's test passes (`e64FastF_spec`), and the
accurate path runs otherwise; below `-1022` the accurate path always runs. The shell returns `1`
for `|x| < 2^-56`, which is `RN(2^x)` there, and `+0` from `-1075` down, where `2^x` is at most
half the smallest subnormal.
-/
module

public import Mathri.Exp2.F64.CR.Fast
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the accurate path promises. -/
def E64AccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 < val x → val x < 1024 → 1 / 2 ^ 56 ≤ |val x| →
    Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧
      val (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) = Model.roundAt fmt ((2 : ℝ) ^ val x)

/-- `RN(2^x) = 0` from `-1075` down. -/
theorem roundAt_two_rpow_m1075 {X : ℝ} (h : X ≤ -1075) : Model.roundAt fmt ((2 : ℝ) ^ X) = 0 := by
  apply Model.AlgebraicRounding.roundAt_eq_zero_of_le_halfMinSubnormal _ _
    (Mathri.Real.two_rpow_pos X).le
  rw [Formats.Flocq.bpow_binaryRadix]
  have e : Model.AlgebraicRounding.lowerExponent fmt = -1075 := by decide
  rw [e]
  exact two_rpow_le_m1075 h

/-- `RN(2^x) = 1` for `|x| < 2^-56`. -/
theorem roundAt_two_rpow_tiny64 {X : ℝ} (h : |X| < 1 / 2 ^ 56) : Model.roundAt fmt ((2 : ℝ) ^ X) = 1 := by
  have ht := abs_le.1 (two_rpow_tiny h)
  have d := round_nearest (onGrid_int 1 (by norm_num)) ((2 : ℝ) ^ X)
  push_cast at d
  have d1 := abs_le.1 (d.trans (show |1 - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 55 by
    rw [abs_sub_comm, abs_le]; exact ht))
  have := grid_eq_pow (j := 0) (onGrid_roundAt ((2 : ℝ) ^ X))
    (by rw [zpow_zero]; linarith only [d1.1, ht.1])
    (by rw [zpow_zero]; linarith only [d1.2, ht.2])
  rwa [zpow_zero] at this

/-- **`cr`'s main path is correctly rounded** on `2^X`, for a kernel that keeps `E64KerOK`, a word
`sub` that tests `X ≥ -1022` and an accurate path right on `x`. -/
theorem e64CRMainG_spec {sub : BitVec 64} {ker : Ker64} {acc : BitVec 64 → Binary64} {x : Binary64}
    {X : ℝ} (hK : E64KerOK X (ker x)) (hhi : X ≤ 1024 - 1 / 2 ^ 45)
    (hsub : ExecFloat.Binary.toNatBits x < sub.toNat ↔ -1022 ≤ X)
    (hA : Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧
      val (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) = Model.roundAt fmt ((2 : ℝ) ^ X)) :
    Fin64 (e64CRMainG sub ker acc x) ∧
      val (e64CRMainG sub ker acc x) = Model.roundAt fmt ((2 : ℝ) ^ X) := by
  unfold e64CRMainG
  simp only [word64_toNat]
  split_ifs with h1 h2
  · exact e64FastG_spec hK (hsub.1 h1) hhi h2
  · exact hA
  · exact hA

/-- **`cr`'s main path is correctly rounded**, around any kernel that meets `E64KerOK`. -/
private theorem e64CRMainF_spec {ker : Ker64} {acc : BitVec 64 → Binary64} (hK : E64KerGood ker)
    (hA : E64AccSpec acc) {x : Binary64} (hx : Fin64 x) (hlo : -1075 < val x) (hhi : val x < 1024)
    (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    Fin64 (e64CRMainG wSub64 ker acc x) ∧
      val (e64CRMainG wSub64 ker acc x) = Model.roundAt fmt ((2 : ℝ) ^ val x) :=
  e64CRMainG_spec (hK x hx hlo hhi htiny) (f64_lt_1024 hx hhi)
    (by rw [c_sub]; exact word_sub_iff hx htiny) (hA x hx hlo hhi htiny)

/-- **`cr` is correctly rounded**, around any kernel that meets `E64KerOK`. -/
theorem e64CRFG_spec {ker : Ker64} {acc : BitVec 64 → Binary64} (hK : E64KerGood ker)
    (hA : E64AccSpec acc) : Exp2Spec64CR (e64Shell (e64CRMainG wSub64 ker acc)) := by
  refine ⟨fun x hx hhi => ?_, e64Shell_ends _⟩
  rcases e64Shell_fin (e64CRMainG wSub64 ker acc) hx hhi with ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, ht, he⟩
  · rw [he, roundAt_two_rpow_m1075 hl]; exact zero64_spec
  · rw [he, roundAt_two_rpow_tiny64 ht]; exact wOne64_spec
  · rw [he]; exact e64CRMainF_spec hK hA hx hl hhi ht

/-- **`cr` is correctly rounded.** -/
private theorem e64CRF_spec {W : E64Words} {acc : BitVec 64 → Binary64} (hK : E64KerSpec W)
    (hA : E64AccSpec acc) : Exp2Spec64CR (e64CRF W acc) :=
  e64CRFG_spec (e64Ker_good hK) hA

/-- **`cr` as a program is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem e64CRFn_spec {W : E64Words} {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hK : E64KerSpec W) (hacc : AccIR acc accF) (hA : E64AccSpec accF)
    (name : String) : Exp2Spec64CR (e64CRFn W acc name).run := by
  rw [show (e64CRFn W acc name).run = e64CRF W accF from funext (e64CRFn_run W hacc name)]
  exact e64CRF_spec hK hA

end Mathri.Exp2
