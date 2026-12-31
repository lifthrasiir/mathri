/-
`powf_in` and `powrf_in` without a change of the rounding mode where the cell of `x^y` is certain
(`Mathri.Pow.F32.AnyMode.In`); NaN leaves the rest to the program of round-to-nearest.
-/
module

public import Mathri.Promise.TryIn
public import Mathri.Pow.Promise
public import Mathri.Pow.F32.AnyMode.InScalar
import Mathri.Pow.Patch
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- Where the ends are taken, `x` and `y` are none of Annex F's special cases. -/
private def Ordinary (x y : Binary32) : Prop :=
  F32.Fin32 x ∧ F32.Fin32 y ∧ F32.val x ≠ 0 ∧ |F32.val x| ≠ 1 ∧ F32.val y ≠ 0

private theorem nan_fin : ∀ z : Binary32, ExecFloat.Binary.isNaN z = true →
    ExecFloat.Binary.isFinite z = false := fun z hz => by
  cases h : ExecFloat.Binary.isFinite z
  · rfl
  · exact absurd hz (Bool.false_ne_true ∘ (Mathri.F32.not_nan_of_fin h).symm.trans)

/-- The special values of `pow` stay with a program that agrees on the special inputs. -/
private theorem powEnds_keep {f f' : Binary32 → Binary32 → Binary32} (h : PowEnds32 f)
    (H : ∀ x y, f' x y = f x y ∨ Ordinary x y ∧ (0 < F32.val x ∨ IsInt (F32.val y))) :
    PowEnds32 f' := by
  have one : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw32.one : Binary32) =
      pw32.one := by decide +kernel
  have v1 : F32.val (ExecFloat.Binary.ofNatBits pw32.one : Binary32) = 1 := by
    obtain ⟨-, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    exact v.trans (by norm_num)
  have off : ∀ x y, (Ordinary x y → (0 < F32.val x ∨ IsInt (F32.val y)) → False) →
      f' x y = f x y := fun x y g => (H x y).resolve_right fun ⟨a, b⟩ => g a b
  unfold PowEnds32 at h ⊢
  dsimp only [PowEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  have nf : ∀ {x : Binary32}, ExecFloat.Binary.isNaN x = true → F32.Fin32 x → False :=
    fun a b => by
      have c := nan_fin _ a
      rw [b] at c
      cases c
  have ff : ∀ {x : Binary32}, ExecFloat.Binary.isFinite x = false → F32.Fin32 x → False :=
    fun a b => by
      rw [b] at a
      cases a
  refine ⟨fun x y hy => ?_, fun y => ?_, fun x y hn hy hx => ?_, fun x y hx hny hy => ?_,
    fun x y hy hfx hx0 => ?_, fun x y hx hny hy => ?_, fun x y hfx hx hfy hy => ?_⟩
  · rw [off _ _ fun o _ => o.2.2.2.2 hy.2]; exact g1 x y hy
  · rw [off _ _ fun o _ => o.2.2.2.1 (by rw [v1, abs_one])]; exact g2 y
  · rw [off _ _ fun o _ => hn.elim (nf · o.1) (nf · o.2.1)]; exact g3 x y hn hy hx
  · rw [off _ _ fun o _ => o.2.2.1 hx.2]; exact g4 x y hx hny hy
  · rw [off _ _ fun o _ => ff hy.1 o.2.1]; exact g5 x y hy hfx hx0
  · rw [off _ _ fun o _ => ff hx.1 o.1]; exact g6 x y hx hny hy
  · rw [off _ _ fun _ d => d.elim (lt_asymm hx) hy]; exact g7 x y hfx hx hfy hy

/-- The program of `powf_in` (`pr`: of `powrf_in`). -/
def inFn (pr : Bool) (name : String) : Fn2I := powInFn true pr name

theorem inFn_runM (pr : Bool) (name : String) (m : Mode) (x y : Binary32) :
    (inFn pr name).runM m x y =
      ((powInM true pr m tab x y).1, (powInM true pr m tab x y).2.1) := by
  have h := powInIR_evalM true pr m tab x y
  exact congrArg (fun r : Binary32 × Binary32 × Unit => (r.1, r.2.1)) h

private theorem spec (pr : Bool) (name : String) (m : Mode) (x y : Binary32) :
    ExecFloat.Binary.isNaN ((inFn pr name).runM m x y).1 = true ∨
      (Ordinary x y ∧ (0 < F32.val x ∨ (pr = false ∧ IsInt (F32.val y)))) ∧
      F32.EnclX ((inFn pr name).runM m x y).1 ((inFn pr name).runM m x y).2
        (powR (F32.val x) (F32.val y)) := by
  rw [inFn_runM]
  exact (powIn_spec tabOK true pr m x y).imp_right
    fun ⟨⟨a, b, c, d, e, f⟩, h⟩ => ⟨⟨⟨a, b, c, d, e⟩, f⟩, h⟩

def powfTryIn : TryIn where
  F := powfIn
  onRun := PowSpec32In
  promise_iff f := by
    change PowSpec32In f.run ↔ PowSpec32In (f.runM .nearest)
    rw [Fn2I.runM_nearest]
  fn := inFn false "mathri_powf_in"
  scalar := some ⟨InScalar.scalarFn false "mathri_powf_in", InScalar.same false "mathri_powf_in"⟩
  anyMode m f hf := by
    have s := spec false "mathri_powf_in" m
    generalize inFn false "mathri_powf_in" = g at s ⊢
    change PowSpec32In fun x y =>
      if ExecFloat.Binary.isNaN (g.runM m x y).1 then f x y else g.runM m x y
    obtain ⟨h1, h2, h3⟩ := hf
    refine ⟨fun x y d => ?_, powEnds_keep h2 fun x y => ?_, powEnds_keep h3 fun x y => ?_⟩
    · dsimp only
      split_ifs with n
      · exact h1 x y d
      · exact ((s x y).resolve_left n).2
    all_goals
      dsimp only
      split_ifs with n
      · exact .inl rfl
      · obtain ⟨⟨o, p⟩, -⟩ := (s x y).resolve_left n
        exact .inr ⟨o, p.imp_right And.right⟩
  theorem_ := "Mathri.Pow.F32.Any.powfTryIn"

def powrfTryIn : TryIn where
  F := powrfIn
  onRun := PowrSpec32In
  promise_iff f := by
    change PowrSpec32In f.run ↔ PowrSpec32In (f.runM .nearest)
    rw [Fn2I.runM_nearest]
  fn := inFn true "mathri_powrf_in"
  scalar := some ⟨InScalar.scalarFn true "mathri_powrf_in", InScalar.same true "mathri_powrf_in"⟩
  anyMode m f hf := by
    have s := spec true "mathri_powrf_in" m
    generalize inFn true "mathri_powrf_in" = g at s ⊢
    change PowrSpec32In fun x y =>
      if ExecFloat.Binary.isNaN (g.runM m x y).1 then f x y else g.runM m x y
    obtain ⟨h1, h2, h3⟩ := hf
    have keep : ∀ x y : Binary32, ExecFloat.Binary.isNaN (g.runM m x y).1 = false →
        F32.Fin32 x ∧ 0 < F32.val x ∧ ExecFloat.Binary.toNatBits x ≠ pw32.one ∧ F32.Fin32 y ∧
          F32.val y ≠ 0 := by
      intro x y n
      obtain ⟨⟨o, p⟩, -⟩ := (s x y).resolve_left (by rw [n]; decide)
      have px : 0 < F32.val x := p.resolve_right fun q => Bool.noConfusion q.1
      refine ⟨o.1, px, fun c => o.2.2.2.1 ?_, o.2.1, o.2.2.2.2⟩
      have e : x = ExecFloat.Binary.ofNatBits pw32.one := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, c]
      obtain ⟨-, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [e]
      exact (congrArg abs (v.trans (by norm_num : ((1 : ℚ) : ℝ) = 1))).trans abs_one
    have one : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw32.one : Binary32) =
        pw32.one := by decide +kernel
    refine ⟨fun x y d => ?_, PowrEnds.patch h2 nan_fin one fun x y => ?_,
      PowrEnds.patch h3 nan_fin one fun x y => ?_⟩
    · dsimp only
      split_ifs with n
      · exact h1 x y d
      · exact ((s x y).resolve_left n).2
    all_goals
      dsimp only
      split_ifs with n
      · exact .inl rfl
      · exact .inr (keep x y (by simpa using n))
  theorem_ := "Mathri.Pow.F32.Any.powrfTryIn"

end Mathri.Pow.F32.Any
