/-
What the binary64 `sinpi` and `cospi` of `p0` and `cr` with FMA run outside `2^-60 ≤ |x| < 2^43`. Of the binary64 there
nearly all are below `2^-60` or even integers, from `2^53` on, and which of the two is not predictable: both are one
path without a branch (`rowTinyIR`, and `sinCrEndsIR` with its rounding test), light enough to run on all lanes at once.
The few others, `2^43 ≤ |x| < 2^53`, and NaN and infinities, go to a whole program `slow`, cold.
-/
module

public import Mathri.Pi.F64.AnyMode.RowProm
public import Mathri.Pi.F64.AnyMode.RowCr
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.Cos.F64.CR.Acc

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `slow` on `x`, cold. -/
def farCall {Γ : List Ty} (sname : String) (slow : Exp [.f64] .f64) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) sname .cold slow (.tcons x .tnil)

/-- `ends` below `2^-60` and on the finite `x` from `2^53` on, else `slow`. -/
def rowFarFn (ends : Exp [.f64] .f64) (slow : Fn1D) (sname name : String) : Fn1D := ⟨name,
  .note (.rem "Tiny arguments and even integers from 2^53 on, without a branch between the two; the rare rest") <|
  .note (.rem "is a cold call.") <|
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wAnPiTiny))
      (.word (wPiNfAll - wAnPiTiny))) false) (farCall sname slow.body (v# 0))
    (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wAnInf)) true) ends
      (farCall sname slow.body (v# 0)))⟩

/-- `sinCrEndsIR` where it decides and `|x| ≥ 2^-1022`, else `slow`. -/
def sinCrFarIR (slow : Fn1D) (sname : String) : Exp [.f64] .f64 :=
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wPiNfLo)) false)
    (farCall sname slow.body (v# 0))
    (.let_ "y" sinCrEndsIR
      (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wAnInf)) true) (v# 0)
        (farCall sname slow.body (v# 1))))

/-! ## What they compute -/

theorem rowFarFn_run (ends : Exp [.f64] .f64) (slow : Fn1D) (sname name : String) (x : Binary64) :
    (rowFarFn ends slow sname name).run x =
      if ¬alt64Cond wAnPiTiny x ∧ alt64Cond wPiNfAll x then slow.run x
      else if alt64Cond wAnInf x then ends.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
      else slow.run x := by
  have window (u : BitVec 64) : (u - wAnPiTiny).toNat < (wPiNfAll - wAnPiTiny).toNat ↔
      ¬u.toNat < wAnPiTiny.toNat ∧ u.toNat < wPiNfAll.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, show wAnPiTiny.toNat = 0x3c30000000000000 from rfl,
      show wPiNfAll.toNat = 0x4340000000000000 from rfl]
    have := u.isLt
    omega
  rw [← Fn1D.runM_nearest, ← Fn1D.runM_nearest slow]
  unfold Fn1D.runM rowFarFn farCall
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq, window]
  rfl

theorem sinCrFarIR_evalM (slow : Fn1D) (sname : String) (x : Binary64) :
    (sinCrFarIR slow sname).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if alt64Cond wPiNfLo x then slow.run x
      else if alt64Cond wAnInf (sinCrEnds .nearest x) then sinCrEnds .nearest x else slow.run x := by
  rw [← Fn1D.runM_nearest slow]
  unfold Fn1D.runM sinCrFarIR farCall
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq, sinCrEndsIR_evalM]
  rfl

/-! ## Correctness -/

private theorem not_inf {x : Binary64} (hx : Fin64 x) : alt64Cond wAnInf x := by
  have h := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  unfold alt64Cond
  rw [word64_abs_toNat, show wAnInf.toNat = 2047 * 2 ^ 52 from rfl]
  omega

private theorem far_cases {ends : Exp [.f64] .f64} {slow : Fn1D} {sname name : String} (x : Binary64) :
    (rowFarFn ends slow sname name).run x = slow.run x ∨
      (Fin64 x ∧ (alt64Cond wAnPiTiny x ∨ ¬alt64Cond wPiNfAll x) ∧ (rowFarFn ends slow sname name).run x =
        ends.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) := by
  rw [rowFarFn_run]
  by_cases h : ¬alt64Cond wAnPiTiny x ∧ alt64Cond wPiNfAll x
  · left; exact ite_eq_left h
  rw [ite_eq_right h]
  by_cases hi : alt64Cond wAnInf x
  · right
    refine ⟨anInf_cond hi, ?_, ite_eq_left hi⟩
    by_cases ht : alt64Cond wAnPiTiny x
    · exact .inl ht
    · exact .inr fun h' => h ⟨ht, h'⟩
  · left; exact ite_eq_right hi

private theorem exactA {p : Option ℤ} {y : Binary64} {v : ℝ} (fy : Fin64 y) (h : val y = v) : Acc64 p y v := by
  refine ⟨fy, ?_⟩
  cases p with
  | none => exact h.trans (by rw [← h, roundAt_of_onGrid (onGrid_val fy)])
  | some p =>
    change |val y - v| ≤ 2 ^ p * ulp v
    rw [h, sub_self, abs_zero]
    exact mul_nonneg (two_zpow_pos p).le ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge v))

/-- `cospi`, with `1` at the ends: of any accuracy. -/
theorem cosFar_spec {slow : Fn1D} {p : Option ℤ} (hp : p = none ∨ p = some 0) (hs : CosPiSpec64 slow.run p)
    (sname name : String) : CosPiSpec64 (rowFarFn (.f64 wAnOne) slow sname name).run p := by
  obtain ⟨h1, h2, h3⟩ := hs
  have key := far_cases (ends := .f64 wAnOne) (slow := slow) (sname := sname) (name := name)
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, he, h⟩
    · rw [h]; exact h1 x hx hn
    rw [h]
    change Acc64 p (ExecFloat.Binary.ofNatBits wAnOne) _
    by_cases ht : alt64Cond wAnPiTiny x
    · have hs := (piTiny_cond hx).1 ht
      rcases hp with rfl | rfl
      · refine ⟨pi_one.1, ?_⟩
        change val _ = Model.roundAt fmt _
        rw [pi_one.2]
        refine (Mathri.Cos.roundAt_cos_tiny64 ?_).symm
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have := mul_le_mul Real.pi_lt_four.le hs.le (abs_nonneg _) (by norm_num)
        exact this.trans_lt (by norm_num)
      · refine ⟨pi_one.1, ?_⟩
        change |val _ - _| ≤ 2 ^ (0 : ℤ) * ulp _
        rw [pi_one.2, zpow_zero, one_mul]; exact tiny_cos hs
    · obtain ⟨j, hj⟩ := pnf_even hx (he.resolve_left ht)
      refine exactA pi_one.1 ?_
      rw [pi_one.2, hj, show Real.pi * (2 * (j : ℝ)) = 0 + j * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi,
        Real.cos_zero]
  · rcases key x with h | ⟨-, he, -⟩
    · rw [h]; exact h2 x hx n hn
    exfalso
    by_cases ht : alt64Cond wAnPiTiny x
    · have hs := (piTiny_cond hx).1 ht
      have h1 : |((2 * n + 1 : ℤ) : ℝ)| < 1 := by
        have e : ((2 * n + 1 : ℤ) : ℝ) = 2 * val x := by rw [hn]; push_cast; ring
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hs]
      have : |2 * n + 1| < 1 := by exact_mod_cast h1
      have := Int.abs_lt_one_iff.1 this
      omega
    · obtain ⟨j, hj⟩ := pnf_even hx (he.resolve_left ht)
      exact pnf_not_half hj n hn
  · rcases key x with h | ⟨f, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd f hx

/-- `sinpi`, for ends that keep the promise. -/
private theorem sinFar_of {ends : Exp [.f64] .f64} {slow : Fn1D} {p : Option ℤ} (hs : SinPiSpec64 slow.run p)
    {En : Binary64 → Binary64}
    (hE : ∀ x, ends.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = En x)
    (ha : ∀ {x : Binary64}, Fin64 x → (alt64Cond wAnPiTiny x ∨ ¬alt64Cond wPiNfAll x) → (∀ n : ℤ, val x ≠ n) →
      Acc64 p (En x) (Real.sin (Real.pi * val x)))
    (hz : ∀ {x : Binary64}, Fin64 x → (alt64Cond wAnPiTiny x ∨ ¬alt64Cond wPiNfAll x) → ∀ n : ℤ, val x = n →
      ExecFloat.Binary.toNatBits (En x) = zeroOf64 x)
    (sname name : String) : SinPiSpec64 (rowFarFn ends slow sname name).run p := by
  obtain ⟨h1, h2, h3⟩ := hs
  have key := far_cases (ends := ends) (slow := slow) (sname := sname) (name := name)
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, he, h⟩
    · rw [h]; exact h1 x hx hn
    · rw [h, hE]; exact ha hx he hn
  · rcases key x with h | ⟨-, he, h⟩
    · rw [h]; exact h2 x hx n hn
    · rw [h, hE]; exact hz hx he n hn
  · rcases key x with h | ⟨f, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd f hx

/-- **The faithful `sinpi`**, far. -/
theorem sinFar_spec {slow : Fn1D} (hs : SinPiSpec64 slow.run (some 0)) (sname name : String) :
    SinPiSpec64 (rowFarFn rowTinyIR slow sname name).run (some 0) := by
  refine sinFar_of hs (En := rowTinyF .nearest) (rowTinyIR_evalM .nearest _) (fun {x} hx he hn => ?_)
    (fun {x} hx he n hn => ?_) sname name
  · by_cases ht : alt64Cond wAnPiTiny x
    · rw [rowTinyF_tiny .nearest ht]
      have hs := (piTiny_cond hx).1 ht
      obtain ⟨f, e⟩ := tiny_mulpi hx hs (rel110_100 (tiny_sin hs))
      refine ⟨f, ?_⟩
      change _ ≤ 2 ^ (0 : ℤ) * ulp _
      rw [zpow_zero, one_mul]; exact e
    · obtain ⟨j, hj⟩ := pnf_even hx (he.resolve_left ht)
      exact absurd (by rw [hj]; push_cast; ring) (hn (2 * j))
  · refine rowTinyF_zero .nearest hx ?_
    by_cases ht : alt64Cond wAnPiTiny x
    · exact .inl (pi_int_zero ((piTiny_cond hx).1 ht) hn).2
    · exact .inr ht

/-- **The correctly rounded `sinpi`**, far. -/
theorem sinCrFar_spec {slow : Fn1D} (hs : SinPiSpec64 slow.run none) (sname fname name : String) :
    SinPiSpec64 (rowFarFn (sinCrFarIR slow sname) slow fname name).run none := by
  refine sinFar_of hs (sinCrFarIR_evalM slow sname) (fun {x} hx he hn => ?_) (fun {x} hx he n hn => ?_) fname name
  · split_ifs with hl hf
    · exact hs.1 x hx hn
    · rcases sinCrEnds_spec .nearest hx hl he with h | h | h
      · rw [h] at hf; exact absurd hf (by decide +kernel)
      · have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
        have b := abs_le.1 (Real.abs_sin_le_one (Real.pi * val x))
        have vb := abs_le.2 (roundAtM_between .nearest (onGrid_neg g1) g1 b.1 b.2)
        unfold IsRound at h
        rw [ite_eq_left (vb.trans pnf_one_le_maxR)] at h
        exact ⟨h.1, h.2.1⟩
      · obtain ⟨-, n, hn'⟩ := h; exact absurd hn' (hn n)
    · exact hs.1 x hx hn
  · split_ifs with hl hf
    · exact hs.2.1 x hx n hn
    · have ht : ¬alt64Cond wAnPiTiny x := fun ht => by
        refine hl ?_
        have h0 := an_word_of_val_zero hx (pi_int_zero ((piTiny_cond hx).1 ht) hn).2
        unfold alt64Cond
        rw [word64_abs_toNat, h0]; decide
      exact sinCrEnds_zero .nearest hx ht (he.resolve_left ht) hf
    · exact hs.2.1 x hx n hn

end Mathri.Pi
