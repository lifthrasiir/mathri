/-
`mathri_sec_p0` outside round-to-nearest (`Mathri.AltMode64`): `Mathri.Special.Sec.F64.AnyMode.scFn`,
in the caller's mode on every input, within one ulp, without FMA and without an axiom.
-/
module

public import Mathri.Special.Sec.F64.AnyMode.NoFmaFn
public import Mathri.Special.Sec.Promise
public import Mathri.Special.Sec.F64.P0.Gen
public import Mathri.Sin.F64.TableData
import Mathri.Special.F64.QuotMaskM.Spec
public import Mathri.Promise.Alt64
import Mathri.Sin.F64.CR.FastTable
import Mathri.Cos.F64.AnyMode.NoFma.Spec
import Mathri.Cos.F64.Lower
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Sec.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Sin Mathri.Sin.F64.TableData FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

private theorem lo_cond {x : Binary64} (hx : Fin64 x) :
    let c := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLo.toNat
    (c → |val x| < 1 / 2 ^ 27) ∧ (¬ c → 1 / 2 ^ 27 ≤ |val x|) := by
  intro c
  have e : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
  have h : c ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 := by
    simp only [c, word64_abs_toNat]; rfl
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · exact e ▸ (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 (h.1 hc)
  · exact e ▸ word_ge hx (c := 0x3e40000000000000) (by norm_num) (mt h.2 hc)

private theorem tiny_sec {v : ℝ} (hv : |v| < 1 / 2 ^ 27) : |1 - 1 / Real.cos v| ≤ ulp (1 / Real.cos v) := by
  have h2 : v ^ 2 ≤ 1 / 2 ^ 54 := by
    have := mul_le_mul hv.le hv.le (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 27)
    rw [abs_mul_abs_self] at this
    rw [sq]; exact this.trans (by norm_num)
  have c1 := Real.cos_le_one v
  have c0 := Real.one_sub_sq_div_two_le_cos (x := v)
  have c2 : (1 : ℝ) / 2 ≤ Real.cos v := by
    have : (1 : ℝ) / 2 ^ 54 ≤ 1 := by norm_num
    linarith only [c0, h2, this]
  have cp : 0 < Real.cos v := lt_of_lt_of_le (by norm_num) c2
  have s1 : 1 ≤ 1 / Real.cos v := by rw [le_div_iff₀ cp]; linarith only [c1]
  have s2 : 1 / Real.cos v ≤ 1 + 1 / 2 ^ 54 := by
    rw [div_le_iff₀ cp]
    have h3 : (1 : ℝ) ≤ (1 + 1 / 2 ^ 54) * (1 - 1 / 2 ^ 54 / 2) := by norm_num
    have h4 : 1 - 1 / 2 ^ 54 / 2 ≤ Real.cos v := by linarith only [c0, h2]
    exact h3.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
  have u := ulp_ge (1 / Real.cos v)
  rw [abs_of_nonneg (le_trans zero_le_one s1), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  rw [abs_sub_comm, abs_of_nonneg (by linarith only [s1])]
  have h5 := mul_le_mul_of_nonneg_left s1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h6 : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 ^ 53 := by norm_num
  linarith only [s2, u, h5, h6]

private theorem every (x : Binary64) : alt64Cond wEvery64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
  omega

/-- The test against the word of `∞`, on a finite input and off them. -/
private theorem inf_cond (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wInf.toNat ↔
      Fin64 x := by
  rw [word64_abs_toNat, show wInf.toNat = 2047 * 2 ^ 52 from rfl]
  have hw := toNatBits_lt64 x
  exact ⟨fun h => (fin_iff_word64 x).2 (by omega), fun h => by have := (fin_iff_word64 x).1 h; omega⟩

/-- **`sec` in the directed modes**, within one ulp. -/
theorem scG_spec {M : Binary64 → Binary64}
    (hM : ∀ x, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → Fin64 (M x) ∧ |val (M x) - Sec.secR (val x)| ≤ ulp (Sec.secR (val x)))
    {x : Binary64} (hx : Fin64 x) : Fin64 (scG M x) ∧
      |val (scG M x) - Sec.secR (val x)| ≤ ulp (Sec.secR (val x)) := by
  unfold scG
  obtain ⟨l1, l2⟩ := lo_cond hx
  obtain ⟨fo, vo⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  push_cast at vo
  rw [ite_eq_left ((inf_cond x).2 hx)]
  split_ifs with h
  · exact ⟨fo, by rw [vo]; exact tiny_sec (l1 h)⟩
  exact hM x hx (l2 h)

/-- **The middle arm without FMA.** -/
theorem scM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 (scM T.ws m x) ∧ |val (scM T.ws m x) - Sec.secR (val x)| ≤ ulp (Sec.secR (val x)) := by
  unfold scM Sec.secR
  obtain ⟨fo, vo⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vo vz
  have H := Mathri.Cos.anNfCos_near T_ok d1TabCR_ok m hx hlo
  have cl := Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have c1 := Real.abs_cos_le_one (val x)
  obtain ⟨fN, fe, n0, n1, ne, nv⟩ := tq_spec m H le_rfl cl c1
  have hs : Real.cos (val x) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) cl)
  have big : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (390 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine qm_faithful hm (N := ExecFloat.Binary.ofNatBits wOne) (e1 := ExecFloat.Binary.ofNatBits 0)
    ⟨fo, fz, fN, fe, ?_, ?_, ?_, ?_, ?_, ne⟩ ?_ ?_
  · rw [vo, abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  · rw [vo, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num)
  · refine le_trans ?_ n0
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact n1.trans ((zpow_one (2 : ℝ)).symm.le.trans big)
  · rw [vz, abs_zero]; positivity
  · have h1 : 1 ≤ |1 / Real.cos (val x)| := by
      rw [abs_div, abs_one, le_div_iff₀ (abs_pos.2 hs)]; linarith only [c1]
    exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans h1
  · rw [vo, vz, add_zero]
    refine (qm_quo (A := 1) hs ?_ nv).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num))
    rw [sub_self, abs_zero]; positivity

set_option compiler.extract_closed false in
/-- The program of `mathri_sec_p0` outside round-to-nearest. -/
def anyFn : Fn1D := scGFn (scMIR T.ws) "mathri_sec_p0_any"

/-- The entry behind the program `c`, which runs `anyFn`, with the middle arm `M`, of `mathri_sec_p0`. -/
def p0Of (c : Mathri.Special.Sec.CertifiedSec)
    (hc : c.p = 0) (anyFn : Fn1D)
    (h : ∃ M : Mode → Binary64 → Binary64, (∀ m x, anyFn.runM m x = scG (M m) x) ∧
      ∀ m, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ x, Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
        Fin64 (M m x) ∧ |val (M m x) - Sec.secR (val x)| ≤ ulp (Sec.secR (val x))) (thm : String) : AltMode64 where
  F := Sec.sec
  onRun g := fun | .cr => False | .p n => Sec.SecSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Sec.ofSec c
  alt := anyFn
  bound := wEvery64
  anyMode m hm := by
    obtain ⟨M, hr, hM⟩ := h
    have hf : Sec.SecSpec64 c.fn.run 0 := hc ▸ c.sound
    change Sec.SecSpec64 (c.fn.runAlt64 anyFn wEvery64 m) c.p
    rw [hc]
    by_cases hn : m = .nearest
    · have e : c.fn.runAlt64 anyFn wEvery64 m = c.fn.run :=
        funext fun x => by unfold Fn1D.runAlt64; exact ite_eq_right (fun h => h.1 hn)
      rw [e]; exact hf
    have hd := hm.resolve_left hn
    have e : c.fn.runAlt64 anyFn wEvery64 m = scG (M m) := funext fun x => by
      unfold Fn1D.runAlt64
      rw [ite_eq_left ⟨hn, every x⟩]
      exact hr m x
    rw [e]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [zpow_zero, one_mul]; exact scG_spec (hM m hd) hx
    · have c := mt (inf_cond x).1 hx
      unfold scG
      rw [ite_eq_right (fun h => c (lt_trans h (by decide))), ite_eq_right c]
      decide
  theorem_ := thm

/-- The entry for `Mathri.Registry.altModes64NoFma`: behind the program without FMA. -/
def p0NoFma : AltMode64 :=
  p0Of Sec.F64.P0.Gen.noFma rfl anyFn
    ⟨scM T.ws, fun m x => scGFn_runM m x (scMIR_evalM T.ws m x) _, fun _ hd => scM_spec hd⟩
    "Mathri.Special.Sec.F64.AnyMode.p0NoFma"

end Mathri.Special.Sec.F64.AnyMode
