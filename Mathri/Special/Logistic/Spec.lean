/-
The promises of `logistic` (`1/(1 + e^(-x))`), `logit` (`log (x/(1 - x))`) and `log1pexp`
(`log (1 + e^x)`, softplus), the real functions of `Mathri.Special.Logistic.Real`. ISO C has none of the
three; the special inputs follow the limits, as in Annex F:

* `logistic`: `+∞` gives `1`, `-∞` gives `+0`; every finite input has a result between `+0` and `1`
  (`±0` give `1/2`);
* `log1pexp`: `+∞` gives `+∞`, `-∞` gives `+0`; every finite input has a finite result `≥ +0`;
* `logit`: on `0 < x < 1` (`+0` at `1/2`); `±0` give `-∞`, `1` gives `+∞`, every other input
  (`x < 0`, `x > 1`, `±∞`) NaN;
* NaN gives NaN.

A promise is stated for a real function `F` on a domain `D` (all finite inputs, or `0 < x < 1`) and
the special inputs `E` (`Spec32`, `Spec32CR`, `Spec32In`, `Spec64`).
-/
module

public import Mathri.Special.Logistic.Real
public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.EFT
public import Mathri.F64.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.F32 FloatLib.Floats

/-- The domain of `logistic` and `log1pexp`. -/
def DomAll (_ : ℝ) : Prop := True

/-- The domain of `logit`. -/
def DomUnit (x : ℝ) : Prop := 0 < x ∧ x < 1

/-! ## binary32 -/

/-- Within `2^p` binary32 ulp of `F x` on the finite inputs of `D`, and the special inputs. -/
def Spec32 (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary32 → Binary32) → Prop) (f : Binary32 → Binary32)
    (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → D (val x) →
    Fin32 (f x) ∧ |val (f x) - F (val x)| ≤ 2 ^ p * ulp (F (val x))) ∧ E f

/-- Correct rounding: `RN(F x)` on the finite inputs of `D`, and the special inputs. -/
def Spec32CR (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary32 → Binary32) → Prop)
    (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → D (val x) →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (F (val x))) ∧ E f

/-- The interval version: on the finite inputs of `D` a strict enclosure of `F x`
(`Mathri.F32.EnclX`: the ends differ only when `F x` is no binary32, so that they are its directed
roundings), and the special inputs, whose result is both ends. -/
def Spec32In (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary32 → Binary32) → Prop)
    (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → D (val x) → EnclX (f x).1 (f x).2 (F (val x))) ∧
  E (fun x => (f x).1) ∧ E (fun x => (f x).2)

/-- `logistic` on NaN, `±∞` and `±0`. -/
def LogisticEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = ExecFloat.Binary.ofNatBits 0x3f800000 ∧ f ninf32 = ExecFloat.Binary.ofNatBits 0 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = ExecFloat.Binary.ofNatBits 0x3f000000)

/-- `log1pexp` on NaN and `±∞`. -/
def Log1pexpEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = ExecFloat.Binary.ofNatBits 0

/-- `logit` at `±0`, `1/2` and `1`, and off `[0, 1]`. -/
def LogitEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ¬ (Fin32 x ∧ 0 ≤ val x ∧ val x ≤ 1) → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = ninf32) ∧
  f (ExecFloat.Binary.ofNatBits 0x3f800000) = inf32 ∧
  f (ExecFloat.Binary.ofNatBits 0x3f000000) = ExecFloat.Binary.ofNatBits 0

/-- A binary32 program with its promise `Spec32CR`. -/
structure Certified32CR (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary32 → Binary32) → Prop) where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Spec32CR D F E fn.run

/-- A binary32 interval program with its promise `Spec32In`. -/
structure Certified32In (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary32 → Binary32) → Prop) where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Spec32In D F E fn.run

/-! ## binary64 -/

/-- Within `2^p` binary64 ulp of `F x` on the finite inputs of `D`, and the special inputs. -/
def Spec64 (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary64 → Binary64) → Prop) (f : Binary64 → Binary64)
    (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → D (F64.val x) →
    F64.Fin64 (f x) ∧ |F64.val (f x) - F (F64.val x)| ≤ 2 ^ p * F64.ulp (F (F64.val x))) ∧ E f

/-- `logistic` on NaN and `±∞`. -/
def LogisticEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧ f F64.ninf64 = F64.zero64

/-- `log1pexp` on NaN and `±∞`. -/
def Log1pexpEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = F64.inf64 ∧ f F64.ninf64 = F64.zero64

/-- `logit` at `±0`, `1/2` and `1`, and off `[0, 1]`. -/
def LogitEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ 0 ≤ F64.val x ∧ F64.val x ≤ 1) →
    ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = F64.ninf64) ∧
  f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = F64.inf64 ∧
  f (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) = F64.zero64

/-- A binary64 program with its promise `Spec64`. -/
structure Certified64 (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary64 → Binary64) → Prop) where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 D F E fn.run p

end Mathri.Special.Logistic
