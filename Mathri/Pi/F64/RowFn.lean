/-
The binary64 `sinpi` and `cospi` on the row kernel (`Mathri.Pi.F64.RowKernel`), whose value `h + l`
is within `168·2^-69` of the function, relatively:

* `p0` returns `h + l`;
* `cr` returns it where the ends `h + (l ∓ 1.5·2^-62·h)` agree, else a correctly rounded program;
* `in` returns the ends `h + (l ∓ w)`, `w` a little less than half a unit, where they are
  neighbours (`Mathri.F64.NbrS`), else a program of enclosures.
-/
module

public import Mathri.Pi.F64.RowKernel
public import Mathri.Pi.F64.RowShell
public import Mathri.Sin.F64.CR.QuickFn
public import Mathri.F64.NbrIR
public import Mathri.IR.Cold
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- `(l, h)` on top of `[i, t, kf, ax, ux, x]`. -/
def rowRestIR {τ : Ty} (W : List (BitVec 64)) (cos : Bool)
    (k : Exp [.f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] τ) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] τ :=
  unpack2 (rowCall W (if cos then .iadd (v# 0) (.word 64#32) else v# 0) (v# 1)) k

/-- `(h, l)` at the reduced `(i, t)`. -/
def rowHL (W : List (BitVec 64)) (cos : Bool) (i : BitVec 32) (t : Binary64) : Binary64 × Binary64 :=
  rowKer W (if cos then i + 64#32 else i) t

theorem rowRestIR_eval {τ : Ty} (W : List (BitVec 64)) (cos : Bool)
    (k : Exp [.f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] τ) (i : BitVec 32) (t kf : Binary64)
    (ax ux : BitVec 64) (x : Binary64) :
    (rowRestIR W cos k).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
    k.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (rowHL W cos i t).2 (.cons (rowHL W cos i t).1
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))))) := by
  cases cos <;> simp only [rowRestIR, unpack2_eval, rowCall_eval, Exp.evalP, Env.get, rowHL,
    Bool.false_eq_true, ↓reduceIte]

variable {T : D1Tab} {W : List (BitVec 64)} {Q : List (ℚ × ℚ)}

/-! ## `p0` -/

/-- The faithful program. -/
def rowP0Fn (W : List (BitVec 64)) (cos : Bool) (slow : Fn1D) (sname name : String) : Fn1D :=
  rowShellFn cos (rowRestIR W cos (.add64 (v# 1) (v# 0))) slow sname name

theorem rowP0Fn_spec (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hW : rowsOK W T.ws T.qs Q = true)
    (cos : Bool) {slow : Fn1D} (hs : PiSpec64 (ppFnOf cos) slow.run (some 0)) (sname name : String) :
    PiSpec64 (ppFnOf cos) (rowP0Fn W cos slow sname name).run (some 0) := by
  refine rowFn_spec (R := fun _ i t => (rowHL W cos i t).1 + (rowHL W cos i t).2)
    (fun i t kf ax ux x => by rw [rowRestIR_eval]; rfl) ?_ hs sname name
  intro x t i K v hx _ hvd hi ft ht hz hv hlow
  obtain ⟨f1, f2, e1, e2⟩ := rowKer_rel hok hcr hW hi ft ht hz hv hlow
  change Fin64 (rowHL W cos i t).1 at f1
  change Fin64 (rowHL W cos i t).2 at f2
  change |val (rowHL W cos i t).1 + val (rowHL W cos i t).2 - v| ≤ _ at e1
  have hv1 : |v| ≤ 1 := by rw [hv]; exact Real.abs_sin_le_one _
  have ff : Fin64 ((rowHL W cos i t).1 + (rowHL W cos i t).2) := add_fin f1 f2 (fin_le (by
    have := abs_le_of_sub e1; linarith only [this, hv1]))
  refine ⟨ff, ?_⟩
  change |val _ - v| ≤ (2 : ℝ) ^ (0 : ℤ) * ulp v
  rw [add_val ff, zpow_zero, one_mul]
  refine faithful (e1.trans ?_)
  have := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this, abs_nonneg v]

/-! ## `cr` -/

/-- The result where the test passes, else the second stage's, in the context of `rowRestIR`. -/
def rowSelIR (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .let_ (.add64 (v# 1) (v# 0))
  (.let_ (.add64 (v# 2) (.fma64 (v# 2) (.neg64 (.f64 wqE)) (v# 1)))
  (.let_ (.add64 (v# 3) (.fma64 (v# 3) (.f64 wqE) (v# 2)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      (v# 2) (qkSlow sname slow (v# 10)))))

/-- The correctly rounded program. -/
def rowCRFn (W : List (BitVec 64)) (cos : Bool) (slow : Fn1D) (sname name : String) : Fn1D :=
  rowShellFn cos (rowRestIR W cos (rowSelIR sname slow.body)) slow sname name

/-- Its value. -/
def rowSel (h l s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wqE) h l)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wqE) h l)) then h + l
  else s

theorem rowCRFn_spec (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hW : rowsOK W T.ws T.qs Q = true)
    (cos : Bool) {slow : Fn1D} (hs : PiSpec64 (ppFnOf cos) slow.run none) (sname name : String) :
    PiSpec64 (ppFnOf cos) (rowCRFn W cos slow sname name).run none := by
  refine rowFn_spec (R := fun x i t => rowSel (rowHL W cos i t).1 (rowHL W cos i t).2 (slow.run x))
    (fun i t kf ax ux x => by
      rw [rowRestIR_eval]
      simp only [rowSelIR, Exp.evalP, Env.get, qkSlow_eval, decide_eq_true_eq]; rfl) ?_ hs sname name
  intro x t i K v hx hsp hvd hi ft ht hz hv hlow
  obtain ⟨f1, f2, e1, e2⟩ := rowKer_rel hok hcr hW hi ft ht hz hv hlow
  dsimp only
  change Fin64 (rowHL W cos i t).1 at f1
  change Fin64 (rowHL W cos i t).2 at f2
  change |val (rowHL W cos i t).1 + val (rowHL W cos i t).2 - v| ≤ _ at e1
  change |val (rowHL W cos i t).2| ≤ _ at e2
  have hv1 : |v| ≤ 1 := by rw [hv]; exact Real.abs_sin_le_one _
  unfold rowSel
  split_ifs with h
  · obtain ⟨fE, vE⟩ := wqE_val
    exact qk_test f1 f2 fE vE (by norm_num) (by norm_num) (by norm_num) e1 e2
      (le_trans (by norm_num) hlow) (hv1.trans (by norm_num)) (by rw [qk_eq_of_bits h])
  · cases cos
    · rw [hvd]; exact hs.1 x hx (by simpa using hsp)
    · rw [hvd]; exact hs.1 x hx (by simpa using hsp)

/-! ## `in` -/

/-- `53·2^52 + δ·2^53` for `δ = 3/512`. -/
def wNbrPi : BitVec 64 := 0x0350300000000000#64

/-- The program of strict enclosures. -/
def rowInFn (W : List (BitVec 64)) (cos : Bool) (slow : Fn1DI) (sname name : String) : Fn1DI :=
  rowFnI cos (rowRestIR W cos (nbrABIR wNbrPi (.succ .zero) (.succ .zero) .zero
    (slow.cold sname (v# 10)))) slow sname name

theorem rowInFn_spec (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hW : rowsOK W T.ws T.qs Q = true)
    (cos : Bool) {slow : Fn1DI} (hs : PiSpec64In (ppFnOf cos) slow.run) (sname name : String) :
    PiSpec64In (ppFnOf cos) (rowInFn W cos slow sname name).run := by
  refine rowFnI_spec (R := fun x i t =>
      nbrSelS (nbrAB wNbrPi (rowHL W cos i t).1 (rowHL W cos i t).1 (rowHL W cos i t).2) (slow.run x))
    (fun i t kf ax ux x => by
      rw [rowRestIR_eval, nbrABIR_eval (z := slow.run x) wNbrPi _ _ _ _ (fun a b c => rfl)]; rfl)
    ?_ hs sname name
  intro x t i K v hx hsp hvd hi ft ht hz hv hlow
  obtain ⟨f1, f2, e1, e2⟩ := rowKer_rel hok hcr hW hi ft ht hz hv hlow
  dsimp only
  change Fin64 (rowHL W cos i t).1 at f1
  change Fin64 (rowHL W cos i t).2 at f2
  change |val (rowHL W cos i t).1 + val (rowHL W cos i t).2 - v| ≤ _ at e1
  change |val (rowHL W cos i t).2| ≤ _ at e2
  have hv1 : |v| ≤ 1 := by rw [hv]; exact Real.abs_sin_le_one _
  generalize (rowHL W cos i t).1 = h at *
  generalize (rowHL W cos i t).2 = l at *
  have hv0 := abs_nonneg v
  have hlo : 9997 / 10000 * |v| ≤ |val h| := by
    have a := abs_sub_abs_le_abs_sub v (val h + val l)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val h) (val l)
    linarith only [a, b, e1, e2, hv0]
  have hhi : |val h| ≤ 2 := by
    have a := abs_le_of_sub e1
    have b : |val h| ≤ |val h + val l| + |val l| := by
      have := abs_sub (val h + val l) (val l); rwa [add_sub_cancel_right] at this
    linarith only [a, b, e2, hv1]
  refine nbrSelS_enclX (fun h' => ?_) ?_
  · refine nbr_ab (D := 3 * 2 ^ 44) (ε := 16806 / 100 / 2 ^ 69) (κ := 1 / 3998) (by decide) (by norm_num)
      (by norm_num) f1 f1 f2 ?_ (by linarith only [abs_nonneg (val h)]) (hhi.trans ?_) (by norm_num) ?_ ?_ ?_ h'
    · have h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-62 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      refine h1.trans ?_
      rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]
      linarith only [hlo, hlow]
    · rw [show (2 : ℝ) = 2 ^ (1 : ℤ) by norm_num]
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1001)
    · linarith only [e2, hlo, hv0]
    · linarith only [e1, hlo, hv0]
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      norm_num
  · cases cos
    · rw [hvd]; exact hs.1 x hx (by simpa using hsp)
    · rw [hvd]; exact hs.1 x hx (by simpa using hsp)

end Mathri.Pi
