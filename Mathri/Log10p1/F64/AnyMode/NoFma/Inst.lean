/-
The binary64 `log10p1` without FMA outside round-to-nearest, in the caller's mode: `mathri_log10p1_pN`
runs `Mathri.Log1p.AnyMode.NoFma.slopeFn` (`Mathri.AltMode64`), `mathri_log10p1_in` the interval version
`inAny` (`Mathri.Registry.altInsNoFma`), and `mathri_log10p1_cr` first tries `crFn` (`altDir`,
`Mathri.AltDir64`).
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.InBody
public import Mathri.Log1p.F64.AnyMode.NoFma.Slope
import Mathri.Exp10.Real
public import Mathri.Log10p1.F64.IN.Inst
import Mathri.F64.EndsSIR
import Mathri.F64.EndsZ
import Mathri.F64.InShellM
import Mathri.IR.LinMode
import Mathri.F64.Class
import Mathri.F64.EndsX
public import Mathri.Log10p1.F64.AnyMode.Inst
public import Mathri.Log10.F64.CR.FastData
public import Mathri.Log10.F64.CR.NoFma.Data
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.Log10p1.F64.P0.NoFma
public import Mathri.Log10p1.F64.P5.NoFma
public import Mathri.Log10p1.F64.P12.NoFma
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Log10p1.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.F64 Mathri.Log10p1 Mathri.Log1p.AnyMode Mathri.Log1p.AnyMode.NoFma Mathri.Log
  Mathri.Log.LFN Mathri.Log2.F64.Data FloatLib.Floats
open Mathri.Log2.F64.AnyMode.Inst (wAll alt64_all)
open Mathri.Log10p1.F64.AnyMode.Inst (on64)

set_option exponentiation.threshold 2000

/-- The arguments of the programs: the tables and the polynomial of `log2`'s `cr`. -/
def A : LPN :=
  ⟨false, false, Mathri.Log10.F64.CR.FastData.P, Mathri.Log10.F64.CR.NoFma.Data.N, 0x0030000000000000#64,
    4005659580146785381#64⟩

theorem hA : LPNOK A (Real.log 10) where
  all := Mathri.Log10.F64.CR.NoFma.Data.all
  base := fun h => absurd h (by decide)
  poly := ⟨_, _, 7 / 4, _, _, _, _, _, _, Mathri.Log10.F64.CR.FastData.poly, by decide +kernel,
    by norm_num⟩

theorem hB : LPInt A (Real.log 10) (Mathri.Log10p1.F64.AnyMode.Inst.args false) where
  ok := Mathri.Log10p1.F64.AnyMode.Inst.ok false
  e := rfl
  wT := fun _ => ⟨rfl, rfl⟩
  pos := fun _ => by decide
  sub := fun _ x hx h1 a => by
    have l := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 33 ≤ 10 ^ 10 by norm_num)
    have r := Real.log_le_log (by norm_num) (show (10 : ℝ) ≤ 2 ^ 4 by norm_num)
    rw [Real.log_pow, Real.log_pow] at l
    rw [Real.log_pow] at r
    push_cast at l r
    have l2 := Real.log_two_gt_d9
    have u2 := Real.log_two_lt_d9
    have L0 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have low : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x| := by
      have := le_abs_of_ax hx (T := 3) (by norm_num) (by norm_num) (show 3 * 2 ^ 52 ≤
        ExecFloat.Binary.toNatBits x % 2 ^ 63 by
        unfold AxLt at a
        rw [ax_toNat] at a
        exact not_lt.1 a)
      rwa [show (((3 : ℕ) : ℤ) - 1023) = -1020 by norm_num] at this
    have v := (tiny_value (x := val x) (L := Real.log 10) (by linarith only [l, l2]) h1).2
    refine le_trans ?_ v
    rw [le_div_iff₀ L0, show (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1020 : ℤ) / 4 by
      rw [show (-1020 : ℤ) = -1022 + 2 by norm_num, zpow_add₀ (by norm_num),
        show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
      ring]
    have p := two_zpow_pos (-1020)
    generalize (2 : ℝ) ^ (-1020 : ℤ) = P at low p ⊢
    have q := mul_le_mul_of_nonneg_left (show Real.log 10 ≤ 28 / 10 by linarith only [r, u2]) p.le
    linarith only [q, low, p]

/-- The accurate path of `log10p1_in`, on the word of a nonzero `x`. -/
def slow : SlowIR := fun _ =>
  .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x0030000000000000#64))
    (.let_ "z" (lgpSubInCall _) (.let_ "e" (v# 1) endsSIR))
    (truncEndsIR (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x3ca0000000000000#64))
      (lgpTInCall _)
      (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x3e50000000000000#64))
        (lgpSInCall _)
        (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) (lgpAccInCall D _)
          (lgpNAccInCall Mathri.Atan.F64.CR.AccData.D D _)))))

/-- What `slow` computes. -/
def slowF (x : Binary64) : Binary64 × Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x0030000000000000 then
    endsSF (lgpSubInF (bits64 x)) (bits64 x)
  else truncEnds
    (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x3ca0000000000000 then lgpTInF (bits64 x)
    else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x3e50000000000000 then lgpSInF (bits64 x)
    else if (bits64 x).toNat < 0x8000000000000000 then lgpAccInF D (bits64 x)
    else lgpNAccInF Mathri.Atan.F64.CR.AccData.D D (bits64 x))

private theorem zIR_noRnd (g : ℕ → Lin.Gen ℕ) (Γ : List Ty) : (Mathri.Asinh.zIR g Γ).noRnd = true :=
  Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

theorem slow_noRnd (Γ : List Ty) : (slow Γ).noRnd = true := by
  simp only [slow, truncEndsIR, endsSIR, lgpSubInCall, lgpTInCall, lgpSInCall, lgpAccInCall,
    lgpNAccInCall, Exp.noRnd]
  simp only [Bool.and_eq_true, and_true, true_and]
  exact ⟨zIR_noRnd _ _, zIR_noRnd _ _, zIR_noRnd _ _, zIR_noRnd _ _, zIR_noRnd _ _⟩

/-- The inputs `x = 10^k - 1` with their own results. -/
def Exact (x : Binary64) : Prop := ExecFloat.Binary.toNatBits x ∈ Mathri.TMD.log10p1Exact

theorem slow_ok (m : Mode) : SlowOK A (Real.log 10) Exact m slow slowF where
  p2 := fun h => absurd h Bool.false_ne_true
  eval := fun Γ x ρ => by
    rw [Exp.evalM_of_noRnd m _ _ (slow_noRnd _)]
    have eb : bits64 x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) := rfl
    unfold slow slowF
    rw [eb]
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    by_cases s : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x0030000000000000#64).toNat
    · rw [ite_eq_left s, ite_eq_left (show _ < 0x0030000000000000 from s)]
      simp only [lgpSubInCall_ir _ _, endsSIR_eval]
    rw [ite_eq_right s, ite_eq_right (show ¬ _ < 0x0030000000000000 from s)]
    refine truncEndsIR_eval _ _ ?_
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    by_cases t : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3ca0000000000000#64).toNat
    · rw [ite_eq_left t, ite_eq_left (show _ < 0x3ca0000000000000 from t), lgpTInCall_ir]
    rw [ite_eq_right t, ite_eq_right (show ¬ _ < 0x3ca0000000000000 from t)]
    by_cases b : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3e50000000000000#64).toNat
    · rw [ite_eq_left b, ite_eq_left (show _ < 0x3e50000000000000 from b), lgpSInCall_ir]
    rw [ite_eq_right b, ite_eq_right (show ¬ _ < 0x3e50000000000000 from b)]
    by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat
    · rw [ite_eq_left c, ite_eq_left (show _ < 0x8000000000000000 from c), lgpAccInCall_ir]
    rw [ite_eq_right c, ite_eq_right (show ¬ _ < 0x8000000000000000 from c), lgpNAccInCall_ir]
  encl := fun x hx h1 h0 _ hex => by
    have hw : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      ax_toNat x
    change EnclX (slowF x).1 (slowF x).2 (Mathri.Log10p1.l10p1 (val x))
    unfold slowF
    rw [hw]
    split_ifs with s t b c
    · exact lgpSubInCall_spec x hx h0 (by omega)
    all_goals refine enclX_trunc ?_
    · exact lgpTInCall_spec x hx (by omega) (by omega)
    · have l : 1 / 2 ^ 53 ≤ |val x| := by
        have := le_abs_of_ax hx (T := 970) (by norm_num) (by norm_num) (show 970 * 2 ^ 52 ≤
          ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega)
        rwa [show (((970 : ℕ) : ℤ) - 1023) = -53 by norm_num,
          show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
      have u : |val x| < 1 / 2 ^ 26 := by
        have := abs_lt_of_ax hx (T := 997) (by norm_num)
          (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 by omega)
        rwa [show (((997 : ℕ) : ℤ) - 1023) = -26 by norm_num,
          show (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 by norm_num] at this
      exact lgpSInCall_spec x hx l u b
    all_goals
      have h26 : 1 / 2 ^ 26 ≤ |val x| := by
        have := le_abs_of_ax hx (T := 997) (by norm_num) (by norm_num) (show 997 * 2 ^ 52 ≤
          ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega)
        rwa [show (((997 : ℕ) : ℤ) - 1023) = -26 by norm_num,
          show (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 by norm_num] at this
    · rw [sp64_bits] at c
      have pos : 0 < val x := lt_of_le_of_ne ((val_word_sign x hx).1 c) (Ne.symm h0)
      exact lgpAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
        Mathri.Log2.F64.Inst.linOK x hx h26 pos hex
    · rw [sp64_bits] at c
      have neg : val x < 0 := lt_of_le_of_ne ((val_word_sign x hx).2.1 (by omega)) h0
      exact lgpNAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
        Mathri.Log2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin
        x hx h26 neg h1

/-- The exact results `10^k - 1`, `[k, k]`, else `body`. -/
def wrap (body : Exp [.f64] (.tup [.f64, .f64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Exact cases x = 10^k - 1 (k <= 15): [k, k], from a table indexed by the top 12 bits.") <|
    .ite (.eq (.table "" l1pPowT (.trunc (.shr (.bits64 (v# 0)) 52))) (.bits64 (v# 0)))
      (.let_ "k" (.ofBits64 (.table "" l1pPowK (.trunc (.shr (.bits64 (v# 0)) 52))))
        (.tcons (v# 0) (.tcons (v# 0) .tnil)))
      body

/-- The slot of `x` in the tables holds `x`. -/
def Hit (x : Binary64) : Prop := l1pPowT.getD (l1pPowI (bits64 x)) 0 = bits64 x

instance (x : Binary64) : Decidable (Hit x) := by unfold Hit; infer_instance

/-- The entry of the table of results at `x`. -/
def powK (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (l1pPowK.getD (l1pPowI (bits64 x)) 0).toNat

private theorem entry_lt : ∀ i < 64, (l1pPowT.getD i 0).toNat < 0x7ff0000000000000 := by
  decide +kernel

private theorem entry_zero : l1pPowT.getD 0 0 = 0 ∧ l1pPowK.getD 0 0 = 0 := by decide +kernel

theorem wrap_evalM (m : Mode) (body : Exp [.f64] (.tup [.f64, .f64])) (x : Binary64) :
    (wrap body).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if Hit x then (powK x, powK x, ())
      else body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  have hT : l1pPowT.length = 64 := rfl
  have hK : l1pPowK.length = 64 := rfl
  unfold wrap Hit powK
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hT, hK, l1pPowI, bits64]
  rfl

/-- A hit is a finite `x > -1`, and its entry is `log10(1 + x)`. -/
theorem hit_in {x : Binary64} (h : Hit x) : IsIn (Real.log 10) (fun _ => False) x (powK x, powK x) := by
  have i64 : l1pPowI (bits64 x) < 64 := Nat.mod_lt _ (by norm_num)
  have lt : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by
    have := entry_lt _ i64
    rw [show l1pPowT.getD (l1pPowI (bits64 x)) 0 = bits64 x from h, sp64_bits] at this
    exact this
  have hx : Fin64 x := fin_of_magword (by omega)
  have x0 : 0 ≤ val x := (val_word_sign x hx).1 (by omega)
  have zero : val x = 0 → powK x = x := fun h0 => by
    have w := word_zero hx h0
    have w0 : ExecFloat.Binary.toNatBits x = 0 := by omega
    have eb : bits64 x = 0 := by rw [bits64, w0]; rfl
    have e0 : l1pPowI (bits64 x) = 0 := by rw [eb]; rfl
    rw [powK, e0, entry_zero.2, ← ExecFloat.Binary.ofNatBits_toNatBits x, w0]; rfl
  refine isIn_fin hx (by linarith only [x0]) (fun _ => ?_) (fun h0 => by rw [zero h0])
  change EnclX (powK x) (powK x) (Mathri.Log10p1.l10p1 (val x))
  by_cases h0 : val x = 0
  · have e : Mathri.Log10p1.l10p1 (val x) = val x := by rw [h0]; simp [Mathri.Log10p1.l10p1]
    rw [zero h0, e]
    exact enclX_self hx
  obtain ⟨fk, vk⟩ := l1pPow_hit_exact h0 h
  rw [← vk]
  exact enclX_self fk

/-- `mathri_log10p1_in` without FMA. -/
def inFn : Fn1DI := inFnP A slow wrap "mathri_log10p1_in"

theorem in_spec (m : Mode) (x : Binary64) : IsIn (Real.log 10) (fun _ => False) x (inFn.runM m x) := by
  obtain ⟨r, e, h⟩ := inBody_spec hA (slow_ok m) (fun he => hB.sub he) x
  have ev : inFn.runM m x = if Hit x then (powK x, powK x) else r := by
    unfold Fn1DI.runM inFn inFnP
    simp only [Exp.evalM, wrap_evalM, e]
    split_ifs <;> rfl
  rw [ev]
  by_cases k : Hit x
  · rw [ite_eq_left k]; exact hit_in k
  rw [ite_eq_right k]
  have ex : ¬ Exact x := fun hm => k (exact_hit_all _ hm |> fun h => by
    simpa only [Hit, bits64] using h)
  exact ⟨fun hx h1 _ => h.1 hx h1 ex, h.2⟩

theorem inFn_spec (m : Mode) : Log10p1Spec64In (inFn.runM m) := by
  refine ⟨fun x hx h1 => ?_, (in_spec m _).2.1 rfl, (in_spec m _).2.2.1 rfl,
    fun x h hi => (in_spec m x).2.2.2.1 h hi, fun x hx h0 => (in_spec m x).2.2.2.2 hx h0⟩
  have k := (in_spec m x).1 hx h1 id
  unfold l10p1 Real.logb
  exact k

/-- `mathri_log10p1_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := Mathri.Log10p1.log10p1In
  onRun f := Log10p1Spec64In f
  promise_iff f := by
    show Log10p1Spec64In f.run ↔ Log10p1Spec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Log10p1.F64.AnyMode.NoFma.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Log10p1.F64.AnyMode.NoFma.Inst.inFn_spec"

/-- The fast path of `mathri_log10p1_cr` without FMA in the directed modes, `2^-1020 ≤ |x|`. -/
def altDir : AltDir64 where
  func := "log10p1"
  F := .mk (Mathri.Log10p1.l10p1)
  alt := Mathri.Log1p.AnyMode.NoFma.crFn A "mathri_log10p1_cr_any"
  lo := 0x0030000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x hx hlo _ => by
    rw [Erased.out_mk]
    have h := crFn_spec hA m "mathri_log10p1_cr_any" hx (fun t => by
      have h1 := tiny_le hx t
      exact tinyCr_b hA rfl m hx h1 (hB.sub rfl x hx h1 hlo) _)
    change _ ∨ IsRound m (Real.logb 10 (1 + val x)) _
    unfold Real.logb
    exact h
  theorem_ := "Mathri.Log10p1.F64.AnyMode.NoFma.Inst.altDir"

/-- Nearest binary64 to the reciprocal of log 10. -/
def wSlope : Nat := 0x3fdbcb7b1526e50e

theorem slope : Slope (d64 wSlope) (Real.log 10) := by
  obtain ⟨fc, vc⟩ := of_decodes (w := wSlope) (q := 3911776933737095 / 9007199254740992) (by decide +kernel)
  obtain ⟨lo, hi⟩ := Mathri.Exp10.ln10_mem
  unfold Mathri.Exp10.ln10Lo at lo
  unfold Mathri.Exp10.ln10Hi at hi
  push_cast at lo hi vc
  refine ⟨?_, fc, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  · rw [vc]; norm_num
  · linarith only [lo]
  · rw [vc]; linarith only [lo]
  · rw [vc]; linarith only [hi]

/-- The directed program for the budget p. -/
def any (name : String) (p : ℤ := 0) : Fn1D := slopeFn A wSlope p name

theorem any_spec (name : String) {p : ℤ} (hp : 0 ≤ p) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log10p1Spec64 ((any name p).runM m) p := by
  obtain ⟨hf, hinf, hm1, hnan, hz⟩ := slopeFn_spec hA hB slope hp m hm name
  refine ⟨fun x hx hl => ?_, hm1, hnan, hinf, hz⟩
  unfold l10p1 Real.logb
  exact hf x hx hl

/-- The program of `pN` without FMA within `2^p` ulp, `p ≥ 0`, run as `any` outside
round-to-nearest (`Mathri.AltMode64`). -/
def alt (c : CertifiedLog10p1) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨log10p1, on64, fun _ a => by cases a <;> exact Iff.rfl, ofLog10p1 c, any name c.p, wAll,
    fun m hm => alt64_all (P := (Log10p1Spec64 · c.p)) c.sound
      (fun _ hm => any_spec name hp hm) m hm,
    thm⟩

def p0 : AltMode64 :=
  alt Mathri.Log10p1.F64.P0.NoFma.p0 (by decide) "mathri_log10p1_p0_any"
    "Mathri.Log10p1.F64.AnyMode.NoFma.Inst.p0"

def p5 : AltMode64 :=
  alt Mathri.Log10p1.F64.P5.NoFma.p5 (by decide) "mathri_log10p1_p5_any"
    "Mathri.Log10p1.F64.AnyMode.NoFma.Inst.p5"

def p12 : AltMode64 :=
  alt Mathri.Log10p1.F64.P12.NoFma.p12 (by decide) "mathri_log10p1_p12_any"
    "Mathri.Log10p1.F64.AnyMode.NoFma.Inst.p12"

def p28 : AltMode64 :=
  alt Mathri.Log10p1.F64.P28.Gen.p28NoFma (by decide) "mathri_log10p1_p28_any"
    "Mathri.Log10p1.F64.AnyMode.NoFma.Inst.p28"

end Mathri.Log10p1.F64.AnyMode.NoFma.Inst
