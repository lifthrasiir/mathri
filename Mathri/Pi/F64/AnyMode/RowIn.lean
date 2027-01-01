/-
The binary64 `sinpi_in` and `cospi_in` with FMA in the caller's rounding mode: the shell of those without FMA
(`Mathri.Pi.piInShFn`) on the row kernel (`Mathri.Pi.rowKerM`). In round-to-nearest the programs of
`Mathri.Pi.F64.RowInst` are faster; these spare the directed modes the change of mode.
-/
module

public import Mathri.Pi.F64.AnyMode.RowFn
public import Mathri.Pi.F64.AnyMode.NoFma.In
public import Mathri.Pi.F64.RowsData
public import Mathri.Promise.AnyModeIn
public import Mathri.Pi.Promise
import Mathri.Pi.F64.AnyMode.RowSpec
import Mathri.Pi.F64.IN.Inst
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.TableData
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.F64 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The double-double, on `[ax, ux, x]`. -/
def rowInHLIR (W : List (BitVec 64)) (cos : Bool) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .let_ "y" (piArgIR (v# 2)) <|
  .note (.rem "y = K/128 + t with |t| <= 1/256, exactly, in every rounding mode; i = K mod 2^32.") <|
  .let_ "K" (rneIR (.mul64 (v# 0) (.f64 wAn128))) <|
  .let_ "t" (.fma64 (v# 0) (.f64 wAnN128th) (v# 1)) <|
  .let_ "i" (.trunc (.bits64 (.add64 (v# 1) (.f64 wCd)))) <|
  .call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_row" .hot (rowKerIR W)
    (.tcons (if cos then .iadd (v# 0) (.word 64#32) else v# 0) (.tcons (v# 1) .tnil))

/-- Its value. -/
noncomputable def rowInHL (W : List (BitVec 64)) (m : Mode) (cos : Bool) (x : Binary64) : Binary64 × Binary64 :=
  rowKerM W m (rowOff cos (rowIM m (piArg m x))) (rowTM m (piArg m x))

theorem rowInHLIR_evalM (W : List (BitVec 64)) (m : Mode) (cos : Bool) (x : Binary64) :
    (rowInHLIR W cos).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((rowInHL W m cos x).1, (rowInHL W m cos x).2, ()) := by
  have hy : (piArgIR (v# 2) : Exp [.u64, .u64, .f64] .f64).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      piArg m x := piArgIR_evalM _ _ _ _
  unfold rowInHLIR
  simp only [Exp.evalM, hy, rneIR_evalM, Env.get]
  cases cos <;> exact rowKerIR_evalM W m _ _ _

private theorem near_of {W : List (BitVec 64)} {m : Mode} {cos : Bool} {x : Binary64} {v : ℝ}
    (H : RowNear (rowInHL W m cos x).1 (rowInHL W m cos x).2 v) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) (rowInHL W m cos x).1 (rowInHL W m cos x).2 v
      (384 / 2 ^ 69) (336 / 2 ^ 69) := by
  have a := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
  push_cast at a
  exact ⟨H.fh, H.fl, a.1, a.2, by norm_num, by norm_num, by norm_num, H.err, H.hl, pnf_pow70.trans H.lo,
    H.hi.trans (one_le_zpow₀ (by norm_num) (by norm_num))⟩

/-- The pair of `sinpi`. -/
private theorem near_sin (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hne : ¬ pifExactPt .sin |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) (rowInHL F64.RowsData.W m false x).1 (rowInHL F64.RowsData.W m false x).2
      (pifR .sin (val x)) (384 / 2 ^ 69) (336 / 2 ^ 69) := by
  obtain ⟨fy, ⟨j, hj⟩, hy, hl, nq⟩ := pnf_arg m .sin hx hlo hne
  have es : pifR .sin (val x) = Real.sin (Real.pi * val (piArg m x)) := by
    change Real.sin (Real.pi * val x) = _
    rw [hj, show Real.pi * (val (piArg m x) + 2 * j) =
      Real.pi * val (piArg m x) + j * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  rw [es]
  have H := rowKerM_near Mathri.Sin.F64.TableData.T_ok d1TabCR_ok F64.RowsData.rows_ok m false fy hl hy
    fun n hn => nq n (by simp only [piNfQ]; linarith only [hn])
  exact near_of H

/-- The pair of `cospi`. -/
private theorem near_cos (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hne : ¬ pifExactPt .cos |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) (rowInHL F64.RowsData.W m true x).1 (rowInHL F64.RowsData.W m true x).2
      (pifR .cos (val x)) (384 / 2 ^ 69) (336 / 2 ^ 69) := by
  obtain ⟨fy, ⟨j, hj⟩, hy, hl, nq⟩ := pnf_arg m .cos hx hlo hne
  have es : pifR .cos (val x) = Real.cos (Real.pi * val (piArg m x)) := by
    change Real.cos (Real.pi * val x) = _
    rw [hj, show Real.pi * (val (piArg m x) + 2 * j) =
      Real.pi * val (piArg m x) + j * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  rw [es]
  have H := rowKerM_near Mathri.Sin.F64.TableData.T_ok d1TabCR_ok F64.RowsData.rows_ok m true fy hl hy
    fun n hn => nq n (by simp only [piNfQ]; linarith only [hn])
  exact near_of H

namespace F64.AnyMode.RowIn

open Mathri.Pi.F64.IN.Inst

private theorem spec_of {fn : PiFn} (hf : fn = .sin ∨ fn = .cos) {f g : Binary64 → Binary64 × Binary64}
    (key : ∀ x, f x = g x ∨ (Fin64 x ∧ ¬ pifSpecial fn (val x) ∧ EnclX (f x).1 (f x).2 (pifR fn (val x))))
    (S : PiSpec64In fn g) : PiSpec64In fn f := by
  rcases hf with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := S
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · rcases key x with h | ⟨-, -, h⟩
      · rw [h]; exact h1 x hx hn
      · exact h
    · rcases key x with h | ⟨-, s, -⟩
      · rw [h]; exact h2 x hx n hn
      · exact absurd ⟨n, hn⟩ s
    · rcases key x with h | ⟨f, -, -⟩
      · rw [h]; exact h3 x hx
      · exact absurd f hx
  · obtain ⟨h1, h2, h3⟩ := S
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
    · rcases key x with h | ⟨-, -, h⟩
      · rw [h]; exact h1 x hx hn
      · exact h
    · rcases key x with h | ⟨-, s, -⟩
      · rw [h]; exact h2 x hx n hn
      · exact absurd ⟨n, hn⟩ s
    · rcases key x with h | ⟨f, -, -⟩
      · rw [h]; exact h3 x hx
      · exact absurd f hx

set_option compiler.extract_closed false in
/-- The program of `mathri_sinpi_in` with FMA in the directed modes. -/
def sinpiInFn : Fn1DI := piInShFn (rowInHLIR RowsData.W false) .sin wAnE
  "sinpi_in: the two neighboring doubles around sin(pi x), the lower one first. The float \
      operations may round in any mode." "mathri_sinpi_in"

set_option compiler.extract_closed false in
/-- The program of `mathri_cospi_in` with FMA in the directed modes. -/
def cospiInFn : Fn1DI := piInShFn (rowInHLIR RowsData.W true) .cos wAnE
  "cospi_in: the two neighboring doubles around cos(pi x), the lower one first. The float \
      operations may round in any mode." "mathri_cospi_in"

theorem sinpiInFn_spec (m : Mode) : PiSpec64In .sin (sinpiInFn.runM m) := by
  have S := inFn_spec kerZ_ok false "mathri_sinpi_in"
  have e : (inFn Mathri.Sin.F64.TableData.T.ws false "mathri_sinpi_in").run =
      inFG .sin (inMainG .sin (inRest Mathri.Sin.F64.TableData.T.ws false)) (inTiny .sin) :=
    funext (inIRG_run .sin (inRestIR_ok Mathri.Sin.F64.TableData.T.ws false) _)
  rw [e] at S
  refine spec_of (.inl rfl) (fun x => ?_) S
  exact piInShM_cases .sin wAnE _ "mathri_sinpi_in" m (inRest Mathri.Sin.F64.TableData.T.ws false)
    (fun x => rowInHLIR_evalM _ m false x) (fun hx hlo hne => near_sin m hx hlo hne) x

/-- `mathri_sinpi_in` with FMA in the caller's mode. -/
def sinpiIn : AnyModeIn where
  F := pi64In .sin
  onRun f := PiSpec64In .sin f
  promise_iff f := by
    show PiSpec64In .sin f.run ↔ PiSpec64In .sin (f.runM .nearest)
    rw [f.runM_nearest]
  fn := sinpiInFn
  implThm := "Mathri.Pi.F64.AnyMode.RowIn.sinpiInFn_spec"
  anyMode := sinpiInFn_spec
  theorem_ := "Mathri.Pi.F64.AnyMode.RowIn.sinpiInFn_spec"

theorem cospiInFn_spec (m : Mode) : PiSpec64In .cos (cospiInFn.runM m) := by
  have S := inFn_spec kerZ_ok true "mathri_cospi_in"
  have e : (inFn Mathri.Sin.F64.TableData.T.ws true "mathri_cospi_in").run =
      inFG .cos (inMainG .cos (inRest Mathri.Sin.F64.TableData.T.ws true)) (inTiny .cos) :=
    funext (inIRG_run .cos (inRestIR_ok Mathri.Sin.F64.TableData.T.ws true) _)
  rw [e] at S
  refine spec_of (.inr rfl) (fun x => ?_) S
  exact piInShM_cases .cos wAnE _ "mathri_cospi_in" m (inRest Mathri.Sin.F64.TableData.T.ws true)
    (fun x => rowInHLIR_evalM _ m true x) (fun hx hlo hne => near_cos m hx hlo hne) x

/-- `mathri_cospi_in` with FMA in the caller's mode. -/
def cospiIn : AnyModeIn where
  F := pi64In .cos
  onRun f := PiSpec64In .cos f
  promise_iff f := by
    show PiSpec64In .cos f.run ↔ PiSpec64In .cos (f.runM .nearest)
    rw [f.runM_nearest]
  fn := cospiInFn
  implThm := "Mathri.Pi.F64.AnyMode.RowIn.cospiInFn_spec"
  anyMode := cospiInFn_spec
  theorem_ := "Mathri.Pi.F64.AnyMode.RowIn.cospiInFn_spec"

end F64.AnyMode.RowIn
end Mathri.Pi
