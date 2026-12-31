/-
The binary64 `log2p1` without FMA outside round-to-nearest, in the caller's mode: `mathri_log2p1_pN`
runs `Mathri.Log1p.AnyMode.NoFma.slopeFn` (`Mathri.AltMode64`), `mathri_log2p1_in` the interval version
`inAny` (`Mathri.Registry.altInsNoFma`), and `mathri_log2p1_cr` first tries `crFn` (`altDir`,
`Mathri.AltDir64`).
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.InBody
public import Mathri.Log1p.F64.AnyMode.NoFma.Slope
import Mathri.Real.Exp2
public import Mathri.Log2p1.F64.AnyMode.NoFma.Acc
public import Mathri.Log2p1.F64.AnyMode.Inst
public import Mathri.Log2.F64.CR.NoFma.Data
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.Log2p1.F64.P0.NoFma
public import Mathri.Log2p1.F64.P5.NoFma
public import Mathri.Log2p1.F64.P12.NoFma
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn
import Mathri.Log.F64.AnyMode.NoFma.Fns

@[expose] public section

namespace Mathri.Log2p1.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.F64 Mathri.Log2p1 Mathri.Log2p1.AnyMode.NoFma Mathri.Log1p.AnyMode
  Mathri.Log1p.AnyMode.NoFma Mathri.Log Mathri.Log.LFN FloatLib.Floats
open Mathri.Log2.F64.AnyMode.Inst (wAll alt64_all)
open Mathri.Log2p1.F64.AnyMode.Inst (on64)

set_option exponentiation.threshold 2000

/-- The arguments of the programs: the tables and the polynomial of `log2`'s `cr`. -/
def A : LPN :=
  ⟨false, true, Mathri.Log2.F64.CR.FastData.P, Mathri.Log2.F64.CR.NoFma.Data.N, 0x0010000000000000#64,
    13306513097844322492#64⟩

theorem hA : LPNOK A (Real.log 2) where
  all := Mathri.Log2.F64.CR.NoFma.Data.all
  base := fun h => absurd h (by decide)
  poly := ⟨_, _, 47 / 8, _, _, _, _, _, _, Mathri.Log2.F64.CR.FastData.poly, by decide +kernel,
    by norm_num⟩

theorem hB : LPInt A (Real.log 2) (Mathri.Log2p1.F64.AnyMode.Inst.args false) where
  ok := Mathri.Log2p1.F64.AnyMode.Inst.ok false
  e := rfl
  wT := fun _ => ⟨rfl, rfl⟩
  pos := fun _ => by decide
  sub := fun _ x hx h1 a => by
    have l1 := Real.log_two_lt_d9
    have l2 := Real.log_two_gt_d9
    have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x| := by
      have := le_abs_of_ax hx (T := 1) (by norm_num) (by norm_num) (show 1 * 2 ^ 52 ≤
        ExecFloat.Binary.toNatBits x % 2 ^ 63 by
        unfold AxLt at a
        rw [ax_toNat] at a
        exact not_lt.1 a)
      rwa [show (((1 : ℕ) : ℤ) - 1023) = -1022 by norm_num] at this
    have v := (tiny_value (x := val x) (L := Real.log 2) (by linarith only [l2]) h1).2
    have p := two_zpow_pos (-1022)
    refine le_trans ?_ v
    rw [le_div_iff₀ (by linarith only [l2])]
    have q := mul_le_mul_of_nonneg_left l1.le p.le
    generalize (2 : ℝ) ^ (-1022 : ℤ) = P at low p q ⊢
    linarith only [q, low, p]

/-- `mathri_log2p1_in` without FMA. -/
def inFn : Fn1DI := inFnP A slow id "mathri_log2p1_in"

theorem in_spec (m : Mode) (x : Binary64) : IsIn (Real.log 2) (fun _ => False) x (inFn.runM m x) := by
  obtain ⟨r, e, h⟩ := inBody_spec hA (slow_ok (A := A) rfl m) (fun he => hB.sub he) x
  have : inFn.runM m x = r := by
    unfold Fn1DI.runM inFn inFnP
    simp only [id_eq, Exp.evalM]
    rw [e]
  rwa [this]

/-- A finite `x` of value `-1` is the word of `-1`. -/
theorem eq_neg_one {x : Binary64} (h : val x = -1) :
    x = ExecFloat.Binary.ofNatBits 0xbff0000000000000 := by
  obtain ⟨-, v⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  push_cast at v
  exact lna_eq_of_val (by rw [h, v]) (by rw [v]; norm_num)

private theorem not_dom {x : Binary64} (h : ¬ Fin64 x ∨ val x < -1) : ¬ (Fin64 x ∧ -1 ≤ val x) :=
  fun k => h.elim (fun n => n k.1) (fun l => absurd k.2 (not_le.2 l))

private theorem of_nan {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) :
    ¬ Fin64 x ∧ x ≠ inf64 := by
  refine ⟨fun f => ?_, fun e => ?_⟩
  · have n : ExecFloat.Binary.isNaN x = false :=
      Formats.BinaryInterchange.Model.isNaN_eq_false_of_isFinite_eq_true _ f
    rw [n] at h; exact Bool.false_ne_true h
  · have n : ExecFloat.Binary.isNaN inf64 = false := by decide +kernel
    rw [e, n] at h; exact Bool.false_ne_true h

private theorem ninf_ne : (ninf64 : Binary64) ≠ inf64 := by
  intro h
  have := congrArg ExecFloat.Binary.toNatBits h
  revert this
  decide +kernel

theorem inFn_spec (m : Mode) : Log2p1Spec64In (inFn.runM m) := by
  refine ⟨fun x hx h1 h0 => (in_spec m x).1 hx h1 id |> fun k => ?_,
    fun x hx h0 => (in_spec m x).2.2.2.2 hx h0, fun x _ h => (in_spec m x).2.2.1 (eq_neg_one h),
    fun x hx h => ?_, fun x h => ?_, (in_spec m _).2.1 rfl, ?_⟩
  · unfold log2p1R Real.logb; exact k
  · exact (in_spec m x).2.2.2.1 (not_dom (.inr h)) (fun e => by rw [e] at hx; exact absurd hx pinf_not_fin)
  · exact (in_spec m x).2.2.2.1 (not_dom (.inl (of_nan h).1)) (of_nan h).2
  · exact (in_spec m _).2.2.2.1 (not_dom (.inl ninf_not_fin)) ninf_ne

/-- `mathri_log2p1_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := Mathri.Log2p1.log2p1In
  onRun f := Log2p1Spec64In f
  promise_iff f := by
    show Log2p1Spec64In f.run ↔ Log2p1Spec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Log2p1.F64.AnyMode.NoFma.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Log2p1.F64.AnyMode.NoFma.Inst.inFn_spec"

/-- The fast path of `mathri_log2p1_cr` without FMA in the directed modes, `2^-1022 ≤ |x|`. -/
def altDir : AltDir64 where
  func := "log2p1"
  F := .mk (Log2p1.log2p1R)
  alt := crFn A "mathri_log2p1_cr_any"
  lo := 0x0010000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x hx hlo _ => by
    rw [Erased.out_mk]
    have h := crFn_spec hA m "mathri_log2p1_cr_any" hx (fun t => by
      have h1 := tiny_le hx t
      exact tinyCr_b hA rfl m hx h1 (hB.sub rfl x hx h1 hlo) _)
    change _ ∨ IsRound m (Real.logb 2 (1 + val x)) _
    unfold Real.logb
    exact h
  theorem_ := "Mathri.Log2p1.F64.AnyMode.NoFma.Inst.altDir"

/-- Nearest binary64 to the reciprocal of log 2. -/
def wSlope : Nat := 0x3ff71547652b82fe

theorem slope : Slope (d64 wSlope) (Real.log 2) := by
  obtain ⟨fc, vc⟩ := of_decodes (w := wSlope) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  obtain ⟨lo, hi⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at lo
  unfold Mathri.Real.ln2Hi at hi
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
    Log2p1Spec64 ((any name p).runM m) p := by
  obtain ⟨hf, hinf, hm1, hnan, hz⟩ := slopeFn_spec hA hB slope hp m hm name
  refine ⟨fun x hx hl _ => ?_, hz, fun x _ h => ?_, fun x hx h => ?_, fun x h => ?_, hinf, ?_⟩
  · unfold log2p1R Real.logb
    exact hf x hx hl
  · rw [eq_neg_one h]; exact hm1
  · exact hnan x (not_dom (.inr h)) (fun e => by rw [e] at hx; exact absurd hx pinf_not_fin)
  · exact hnan x (not_dom (.inl (of_nan h).1)) (of_nan h).2
  · exact hnan _ (not_dom (.inl ninf_not_fin)) ninf_ne

/-- The program of `pN` without FMA within `2^p` ulp, `p ≥ 0`, run as `any` outside
round-to-nearest (`Mathri.AltMode64`). -/
def alt (c : CertifiedLog2p1) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨log2p1, on64, fun _ a => by cases a <;> exact Iff.rfl, ofLog2p1 c, any name c.p, wAll,
    fun m hm => alt64_all (P := (Log2p1Spec64 · c.p)) c.sound
      (fun _ hm => any_spec name hp hm) m hm,
    thm⟩

def p0 : AltMode64 :=
  alt Mathri.Log2p1.F64.P0.NoFma.p0 (by decide) "mathri_log2p1_p0_any"
    "Mathri.Log2p1.F64.AnyMode.NoFma.Inst.p0"

def p5 : AltMode64 :=
  alt Mathri.Log2p1.F64.P5.NoFma.p5 (by decide) "mathri_log2p1_p5_any"
    "Mathri.Log2p1.F64.AnyMode.NoFma.Inst.p5"

def p12 : AltMode64 :=
  alt Mathri.Log2p1.F64.P12.NoFma.p12 (by decide) "mathri_log2p1_p12_any"
    "Mathri.Log2p1.F64.AnyMode.NoFma.Inst.p12"

def p28 : AltMode64 :=
  alt Mathri.Log2p1.F64.P28.Gen.p28NoFma (by decide) "mathri_log2p1_p28_any"
    "Mathri.Log2p1.F64.AnyMode.NoFma.Inst.p28"

end Mathri.Log2p1.F64.AnyMode.NoFma.Inst
