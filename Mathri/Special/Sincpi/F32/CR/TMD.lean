/-
The axioms of the correctly rounded binary32 `sin(πx)/(πx)` and of its interval version: the table-maker's
dilemma, decided for each of the 310,378,496 binary32 `x` from `2^-14` (`0x38800000`) up to the last one below `2^23`
(`0x4affffff`) by `tools/tmd/tmd_sinhcf.c` with MPFR.

Below `2^-14` the result is 1, which needs no axiom; from `2^23` on `x` is an integer, where the function is
0; and the function is even. The margin `2^-49·|F|` (`sincpiM`) bounds the error of the binary64 quotient of the row
kernel of `sinpif` by `πx` (`Mathri.Special.Sincpi.F32.CR.quot_close`), and so that of the FMA-free programs, within
`2^-52·|F|`, which use the axioms in the weaker forms `sincpif_wide` and `sincpif_in_wide`. At an integer `F = 0`:
the first axiom holds with a margin of 0, the second leaves it out (`Mathri.Special.Sincpi.F32.IN.inDom`).

Audit: the lists between the markers are the tool's output, byte for byte,

    cc -O2 -o tmd_sinhcf tools/tmd/tmd_sinhcf.c -lmpfr -lgmp -lpthread
    ./tmd_sinhcf sincpi | diff - <(sed -n "/^-- BEGIN/,/^-- END/p" Mathri/Special/Sincpi/F32/CR/TMD.lean)
-/
module

public import Mathri.Special.Sincpi.Spec
public import Mathri.Special.F32.WideTMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats

/-- The inputs whose `sin(πx)/(πx)` lies too close to a rounding boundary, with the word of its `RN`. -/
def sincpifHard : List (ℕ × ℕ) := [
-- BEGIN sincpifHard
  (0x390d23e4, 0x3f800000),
  (0x39bab600, 0x3f7ffffc),
  (0x39ea0df7, 0x3f7ffffa),
  (0x3ad2f95b, 0x3f7fffb9),
  (0x3d40b28a, 0x3f7f11aa),
  (0x3de82c09, 0x3f7a9f52),
  (0x40419d08, 0xbc08631b),
  (0x405923aa, 0xbdb5592a),
  (0x42005acf, 0x3b32c80c),
  (0x43db298f, 0x3a2236dc),
  (0x4573cd01, 0x383dee3d),
  (0x4940a608, 0x34d89169),
  (0x49bae42b, 0xb44e3f13)
-- END sincpifHard
]

/-- The inputs with a binary32 too close to `sin(πx)/(πx)`, with the words of the ends. -/
def sincpifInHard : List (ℕ × ℕ × ℕ) := [
-- BEGIN sincpifInHard
  (0x39f47646, 0x3f7ffffa, 0x3f7ffffb),
  (0x3a7e71b5, 0x3f7fffe6, 0x3f7fffe7),
  (0x3abc5ee7, 0x3f7fffc7, 0x3f7fffc8),
  (0x3b2ea703, 0x3f7fff3c, 0x3f7fff3d),
  (0x3bff5d1f, 0x3f7ff973, 0x3f7ff974),
  (0x3da62a0e, 0x3f7d3ca7, 0x3f7d3ca8),
  (0x3dade604, 0x3f7cf982, 0x3f7cf983),
  (0x4034ba21, 0x3d72a639, 0x3d72a63a),
  (0x40effe68, 0xbd2dd819, 0xbd2dd818),
  (0x41a42e74, 0x3c7d7930, 0x3c7d7931),
  (0x42402c85, 0x3a6c7c5a, 0x3a6c7c5b),
  (0x4286efe6, 0xbb99d79e, 0xbb99d79d),
  (0x4343fb0d, 0xb8cec01a, 0xb8cec019),
  (0x43cd21bb, 0x3a15cb59, 0x3a15cb5a),
  (0x489f5bb5, 0xb566e53d, 0xb566e53c),
  (0x49e0c1b4, 0x3439a135, 0x3439a136),
  (0x49f7819c, 0xb4289148, 0xb4289147),
  (0x4aa89147, 0xb377819d, 0xb377819c),
  (0x4ab9a135, 0x3360c1b4, 0x3360c1b5)
-- END sincpifInHard
]

/-- The margin of the axioms, relative: `2^-49`. -/
noncomputable def sincpiM : ℝ := 1 / 2 ^ 49

/-- `Mathri.TMD.WideTMD` with the margin `sincpiM`. -/
def SincpiTMD (g : ℝ → ℝ) (dom : ℕ → Prop) (hard : List (ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, Fin32 x → dom (ExecFloat.Binary.toNatBits x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Formats.BinaryInterchange.Model.roundAt fmt (g (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Formats.BinaryInterchange.Model.roundAt fmt (g (val x) - sincpiM * |g (val x)|) =
        Formats.BinaryInterchange.Model.roundAt fmt (g (val x) + sincpiM * |g (val x)|)

/-- The half-width of the interval free of binary32 values around `F`, as `wideInB`. -/
noncomputable def sincpiInB (F : ℝ) : ℝ := sincpiM * |F| + 1 / 2 ^ 150

/-- `Mathri.TMD.WideInTMD` with the margin `sincpiM`. -/
def SincpiInTMD (g : ℝ → ℝ) (dom : ℕ → Prop) (hard : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, Fin32 x → dom (ExecFloat.Binary.toNatBits x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (g (val x)) ∧
        (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ g (val x))
    | none => ∀ y : Binary32, Fin32 y → sincpiInB (g (val x)) < |val y - g (val x)|

/-- **The axiom of `sincpif`**, decided by `tools/tmd/tmd_sinhcf.c sincpi`. -/
axiom sincpif_tmd :
  SincpiTMD Mathri.Special.Sincpi.sincpiR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x4affffff) sincpifHard

/-- **The axiom of `sincpif_in`**, decided by the same run, which leaves the integers out. -/
axiom sincpif_in_tmd :
  SincpiInTMD Mathri.Special.Sincpi.sincpiR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x4affffff ∧
    ∀ n : ℤ, val (ExecFloat.Binary.ofNatBits w : Binary32) ≠ n) sincpifInHard

/-- The margin of a binary64 value within an ulp is inside that of the axioms. -/
theorem sincpiM_wide (F : ℝ) : 2 / 2 ^ 53 * |F| ≤ sincpiM * |F| :=
  mul_le_mul_of_nonneg_right (by norm_num [sincpiM]) (abs_nonneg F)

/-- `sincpif_tmd` with the margin of `WideTMD`. -/
theorem sincpif_wide : WideTMD Mathri.Special.Sincpi.sincpiR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x4affffff)
    sincpifHard := by
  intro x hx hd
  have h := sincpif_tmd x hx hd
  split at h
  · rename_i y e; rw [e]; exact h
  · rename_i e
    rw [e]
    dsimp only
    have m := sincpiM_wide (Mathri.Special.Sincpi.sincpiR (val x))
    have p : (0 : ℝ) ≤ 2 / 2 ^ 53 * |Mathri.Special.Sincpi.sincpiR (val x)| := by positivity
    refine le_antisymm (Formats.BinaryInterchange.Model.roundAt_mono fmt (by linarith only [p])) ?_
    refine (Formats.BinaryInterchange.Model.roundAt_mono fmt (by linarith only [m])).trans
      (h.ge.trans (Formats.BinaryInterchange.Model.roundAt_mono fmt (by linarith only [m])))

/-- `sincpif_in_tmd` with the margin of `WideInTMD`. -/
theorem sincpif_in_wide : WideInTMD Mathri.Special.Sincpi.sincpiR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x4affffff ∧
    ∀ n : ℤ, val (ExecFloat.Binary.ofNatBits w : Binary32) ≠ n) sincpifInHard := by
  intro x hx hd
  have h := sincpif_in_tmd x hx hd
  split at h
  · rename_i l u e; rw [e]; exact h
  · rename_i e
    rw [e]
    intro y hy
    refine lt_of_le_of_lt ?_ (h y hy)
    have m := sincpiM_wide (Mathri.Special.Sincpi.sincpiR (val x))
    unfold wideInB sincpiInB
    linarith only [m]

end Mathri.TMD
