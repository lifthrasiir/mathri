/-
`a²` as an exact pair of binary64 values, by Dekker's product without FMA (`Mathri.F64.dkP`), its
half, and the words of the exponentials `expx2`, `expmx2` and `npdf` (`Mathri.Special.Ndtr.shellF`).
-/
module

public import Mathri.Special.Ndtr.F64.ExpDD
public import Mathri.F64.TwoProd
import Mathri.F64.TwoSum
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1/2` as a binary64 word. -/
def wHalf64 : Nat := 0x3fe0000000000000

theorem half64_spec : Fin64 (f64w wHalf64) ∧ val (f64w wHalf64) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by unfold wHalf64; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

/-- `a² = p + e`: the pair. -/
def sqDD (a : Binary64) : Binary64 × Binary64 := (a * a, dkP a a (a * a))

/-- `sqDD` as a program, `a` on top of the context. -/
def sqDDIR : PairIR := fun {_} =>
  .let_ "" (.mul64 (v# 0) (v# 0))
    (.tcons (v# 0) (.tcons (dkPCall (v# 1) (v# 1) (v# 0)) .tnil))

theorem sqDDIR_Eval : PairIR.Eval sqDDIR sqDD := by
  intro pool Γ a ρ
  simp only [sqDDIR, Exp.evalP, dkPCall_eval, Env.get]
  rfl

/-- `2^-28`, the word below which the result is that at `0`. -/
def wTinySq : BitVec 64 := 0x3e30000000000000#64

/-- **`a² = p + e` exactly**, for `2^-28 ≤ a ≤ 64`, with `|e| ≤ 2^-53·a² + 2^-1000`. -/
theorem sqDD_spec {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 28 ≤ val a) (h2 : val a ≤ 64) :
    Fin64 (sqDD a).1 ∧ Fin64 (sqDD a).2 ∧ val (sqDD a).1 + val (sqDD a).2 = val a ^ 2 ∧
      |val (sqDD a).2| ≤ 1 / 2 ^ 53 * val a ^ 2 + 1 / 2 ^ 1000 := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  have hlo : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a| := by
    rw [abs_of_pos ha0]; exact le_trans (by norm_num) h1
  have hhi : |val a| ≤ 2 ^ (500 : ℤ) := by
    rw [abs_of_pos ha0]; exact h2.trans (by norm_num)
  have hs : val a * val a ≤ 4096 := by
    have := mul_le_mul h2 h2 ha0.le (by norm_num); linarith only [this]
  have hs0 : 0 ≤ val a * val a := mul_self_nonneg _
  obtain ⟨f1, f2, v⟩ := dkP_spec fa fa hlo hhi hlo hhi
    (by rw [abs_of_nonneg hs0]; exact hs.trans (by norm_num))
  obtain ⟨-, -, e⟩ := op_mul fa fa (by rw [abs_of_nonneg hs0]; exact hs.trans (by norm_num))
  rw [abs_of_nonneg hs0, abs_sub_comm] at e
  refine ⟨f1, f2, ?_, ?_⟩
  · show val (a * a) + val (dkP a a (a * a)) = _
    rw [v]; ring
  · show |val (dkP a a (a * a))| ≤ _
    rw [v, pow_two]; exact e

/-- `a` against a word: strictly below, and from it up. -/
theorem mag_lt {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) {c : ℕ} (hc : 2 ^ 52 ≤ c) {v : ℝ}
    (hv : wordAbs c = v) (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 < c) : val a < v := by
  have := (word_cmp fa hc).1 h
  rwa [hv, abs_of_nonneg h0] at this

theorem mag_le {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) {c : ℕ} (hc : 2 ^ 52 ≤ c) {v : ℝ}
    (hv : wordAbs c = v) (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 ≤ c) : val a ≤ v := by
  rcases h.lt_or_eq with h | h
  · exact (mag_lt fa h0 hc hv h).le
  · have := (word_cmp fa hc).2.1 h
    rw [hv, abs_of_nonneg h0] at this; exact this.le

theorem le_mag {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) {c : ℕ} (hc : 2 ^ 52 ≤ c) {v : ℝ}
    (hv : wordAbs c = v) (h : c ≤ ExecFloat.Binary.toNatBits a % 2 ^ 63) : v ≤ val a := by
  rcases h.lt_or_eq with h | h
  · have := (word_cmp fa hc).2.2 h
    rw [hv, abs_of_nonneg h0] at this; exact this.le
  · have := (word_cmp fa hc).2.1 h.symm
    rw [hv, abs_of_nonneg h0] at this; exact this.ge

theorem wa_tinySq : wordAbs 0x3e30000000000000 = 1 / 2 ^ 28 := by unfold wordAbs; norm_num

/-- `log 2` between rationals `2^-127` apart, as reals. -/
theorem ln2_num : (235865763225513294137944142764154484399 / 2 ^ 128 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (235865763225513294137944142764154484401 / 2 ^ 128 : ℝ) := by
  have h := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo Mathri.Real.ln2Hi at h
  push_cast at h
  exact h

/-- **The main path**, from the exponent: `e^Z` faithfully rounded. -/
theorem main_exp {Y : Binary64 → Binary64 × Binary64} {sub : BitVec 64} {a : Binary64} {Z : ℝ}
    (fh : Fin64 (Y a).1) (fl : Fin64 (Y a).2) (hl : |val (Y a).2| ≤ 3 / 2 ^ 44)
    (hZ : |val (Y a).1 + val (Y a).2 - Z| ≤ 1 / 2 ^ 60)
    (hlo : -1075 * Real.log 2 + 1 / 2 ^ 10 ≤ Z) (hhi : Z ≤ (1024 - 1 / 2 ^ 45) * Real.log 2)
    (hh : val (Y a).1 < 1024 * Real.log 2)
    (hsub : ExecFloat.Binary.toNatBits a < sub.toNat ↔ -1022 * Real.log 2 ≤ Z) :
    Fin64 (Exp2.e64MainG sub (ddKer En Y) a) ∧
      |val (Exp2.e64MainG sub (ddKer En Y) a) - Real.exp Z| ≤ ulp (Real.exp Z) := by
  have hL := Mathri.Real.log2_pos
  have h1 : -1075 * Real.log 2 < val (Y a).1 := by
    have a1 := (abs_le.1 hZ).1
    have a2 := (abs_le.1 hl).2
    linarith only [a1, a2, hlo]
  have hK := ddKer_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN (Z := Z) fh fl h1 hh hl hZ
  have h := main_spec (sub := sub) (X := Z / Real.log 2) (by norm_num) (by norm_num) hK
    (by rw [lt_div_iff₀ hL]; linarith only [hlo]) (by rw [div_le_iff₀ hL]; exact hhi)
    (hsub.trans (by rw [le_div_iff₀ hL]))
  rwa [← Mathri.Real.exp_eq_two_rpow] at h

end Mathri.Special.Ndtr
