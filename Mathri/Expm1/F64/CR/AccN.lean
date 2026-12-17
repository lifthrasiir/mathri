/-
The accurate path of the correctly rounded binary64 `expm1` on `(-0x1.2b708872320e2p+5, -1/16]`, as a
model on natural numbers, and its rounding (`emAccN_spec`).

On `Y ≈ (X + 2048)·2^128` the kernel of `exp2` gives `N = 2^128 + R ≈ 2^(X - ie)·2^128` from below,
`ie = ⌊Y/2^128⌋ - 2048 ∈ [-55, -1]`, so `N·2^(ie + 62) ≈ 2^X·2^190` exactly in natural numbers, and

    V = 2^190 - N·2^(⌊Y/2^128⌋ - 1986) ≈ (1 - 2^X)·2^190

within `2^-118·(1 - 2^X)·2^190` once `2^X ≤ 16/17` (`emNV_real`). The output is `atan`'s,
`-RN(V/2^190)` (`emAccNW`).
-/
module

public import Mathri.Exp2.F64.CR.AccSpec
public import Mathri.Atan.F64.CR.Acc
import Mathri.Sinh.F64.CR.AccKer
import Mathri.Atan.F64.CR.AccOut
import Mathri.Real.Exp2
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `V`, from `Y`. -/
def emNV (D : A64Data) (Y : ℕ) : ℕ :=
  2 ^ 190 - (2 ^ 128 + (a64KerY D Y).1) * 2 ^ (Y / 2 ^ 128 - 1986)

/-- **The accurate path on `(-0x1.2b708872320e2p+5, -1/16]`**: the word of `RN(e^x - 1)`. -/
def emAccNW (D : A64Data) (Y : ℕ) : ℕ := Mathri.Atan.arcOut (emNV D Y) true

/-- **`V`** against `(1 - 2^X)·2^190`. -/
theorem emNV_real {D : A64Data} (hD : A64DataOK D = true) {Y : ℕ} {X : ℝ}
    (hp1 : (Y : ℝ) ≤ (X + 2048) * 2 ^ 128) (hp2 : (X + 2048) * 2 ^ 128 ≤ (Y : ℝ) + 2)
    (hX0 : -54.5 ≤ X) (hX1 : X ≤ -(1 / 16)) (hX2 : (2 : ℝ) ^ X ≤ 16 / 17) :
    1993 ≤ Y / 2 ^ 128 ∧ Y / 2 ^ 128 ≤ 2047 ∧ Y < 2 ^ 140 ∧
      2 ^ 134 ≤ emNV D Y ∧ emNV D Y < 2 ^ 192 ∧
      |(emNV D Y : ℝ) / 2 ^ 190 - (1 - (2 : ℝ) ^ X)| ≤ (1 - (2 : ℝ) ^ X) / 2 ^ 118 := by
  obtain ⟨p1, p2, pR, p4, p5⟩ := Mathri.Sinh.chKer_bounds hD hp1 hp2
  set ip := Y / 2 ^ 128 with hipd
  set R := (a64KerY D Y).1
  have hip1 : 1993 ≤ ip := by
    have : (1992 : ℝ) < ip := by linarith only [p5, hX0]
    have : 1992 < ip := by exact_mod_cast this
    omega
  have hip2 : ip ≤ 2047 := by
    have : (ip : ℝ) < 2048 := by linarith only [p4, hX1]
    have : ip < 2048 := by exact_mod_cast this
    omega
  have hY : Y < 2 ^ 140 := by
    have : Y / 2 ^ 128 < 2048 := by omega
    rw [Nat.div_lt_iff_lt_mul (by positivity)] at this
    omega
  set cp : ℝ := (2 : ℝ) ^ ((ip : ℤ) - 2048 - 128) with hcp
  have hP : ((2 : ℝ) ^ (ip - 1986 : ℕ)) = cp * 2 ^ 190 := by
    rw [hcp, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast [show 1986 ≤ ip by omega]; ring
  set E := (2 : ℝ) ^ X
  have hE0 : 0 < E := Mathri.Real.two_rpow_pos X
  set M := (2 ^ 128 + R) * 2 ^ (ip - 1986) with hMd
  have hMr : (M : ℝ) = (2 ^ 128 + (R : ℝ)) * cp * 2 ^ 190 := by
    rw [hMd]; push_cast; rw [hP]; ring
  have hM : M ≤ 2 ^ 190 := by
    have : (M : ℝ) ≤ 2 ^ 190 := by rw [hMr]; nlinarith only [p2, hX2]
    exact_mod_cast this
  have hVr : (emNV D Y : ℝ) = 2 ^ 190 - M := by
    unfold emNV; rw [← hMd, Nat.cast_sub hM]; push_cast; ring
  have hV : (emNV D Y : ℝ) / 2 ^ 190 = 1 - (2 ^ 128 + (R : ℝ)) * cp := by
    rw [hVr, hMr]; field_simp
  have lo : 1 - E ≤ (emNV D Y : ℝ) / 2 ^ 190 := by rw [hV]; linarith only [p2]
  have hi : (emNV D Y : ℝ) / 2 ^ 190 ≤ 1 - E + E / 2 ^ 124 := by rw [hV]; linarith only [p1]
  have hy : E / 16 ≤ 1 - E := by linarith only [hX2]
  refine ⟨hip1, hip2, hY, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ 134 < (emNV D Y : ℝ) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 190)).1 lo
      have h17 : (2 : ℝ) ^ 134 < (1 - E) * 2 ^ 190 := by nlinarith only [hX2]
      linarith only [this, h17]
    exact_mod_cast this.le
  · have : (emNV D Y : ℝ) < 2 ^ 192 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 190)).1 hi
      nlinarith only [this, hE0, hX2]
    exact_mod_cast this
  · rw [abs_le]; constructor
    · linarith only [lo, hE0, hy]
    · linarith only [hi, hy, hE0]

/-- **The accurate path on `(-0x1.2b708872320e2p+5, -1/16]` rounds right.** -/
theorem emAccN_spec {D : A64Data} (hD : A64DataOK D = true) {Y : ℕ} {X : ℝ}
    (hp1 : (Y : ℝ) ≤ (X + 2048) * 2 ^ 128) (hp2 : (X + 2048) * 2 ^ 128 ≤ (Y : ℝ) + 2)
    (hX0 : -54.5 ≤ X) (hX1 : X ≤ -(1 / 16)) (hX2 : (2 : ℝ) ^ X ≤ 16 / 17)
    (htmd : Model.roundAt fmt ((2 : ℝ) ^ X - 1 - (1 - (2 : ℝ) ^ X) / 2 ^ 118) =
      Model.roundAt fmt ((2 : ℝ) ^ X - 1 + (1 - (2 : ℝ) ^ X) / 2 ^ 118)) :
    1993 ≤ Y / 2 ^ 128 ∧ Y / 2 ^ 128 ≤ 2047 ∧ Y < 2 ^ 140 ∧
      2 ^ 134 ≤ emNV D Y ∧ emNV D Y < 2 ^ 192 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (emAccNW D Y) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (emAccNW D Y) : Binary64) =
        Model.roundAt fmt ((2 : ℝ) ^ X - 1) := by
  obtain ⟨h1, h2, h3, hV1, hV2, herr⟩ := emNV_real hD hp1 hp2 hX0 hX1 hX2
  refine ⟨h1, h2, h3, hV1, hV2, ?_⟩
  obtain ⟨f, v⟩ := Mathri.Atan.arcOut_spec hV1 hV2 true
  simp only [↓reduceIte, neg_one_mul] at v
  refine ⟨f, ?_⟩
  unfold emAccNW
  rw [v, ← Model.roundAt_neg_nearest]
  refine round_eq_of_tmd64 (by
    have : (2 : ℝ) ^ X ≤ 1 := by linarith only [hX2]
    have : 0 ≤ 1 - (2 : ℝ) ^ X := by linarith only [this]
    positivity) htmd ?_
  rw [show -((emNV D Y : ℝ) / 2 ^ 190) - ((2 : ℝ) ^ X - 1) =
    -((emNV D Y : ℝ) / 2 ^ 190 - (1 - (2 : ℝ) ^ X)) by ring, abs_neg]
  exact herr

end Mathri.Expm1
