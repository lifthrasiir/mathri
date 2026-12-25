/-
The accurate paths of the binary64 `asinh_in`, `acosh_in` and `atanh_in` as the cold C functions
`asinh_in_accurate`, `acosh_in_accurate` and `atanh_in_accurate`, on the word of `x`: the exceptions
of the axioms first (`Mathri.TMD.asinh_in_tmd` and the like; each the word toward zero of `f |x|`,
its sign flipped for a negative `x`), else the truncating word program (`Mathri.Asinh.gAsAccZ` and
the like). Each result is a strict truncation of `f x` (`asInAccCall_eval`, `acInAccCall_eval`,
`atInAccCall_eval`).

The word `l64OutTZ T' s` is a strict truncation (`Mathri.Asinh.outTZ_truncOK`) since `T'` is within
`(2^-120 + 2^-180)·f |x|` of `f |x|·2^256` (`asTo_core`, …) and, off the exceptions, no binary64 lies
within `2^-118·f |x|` of `f |x|` (the axioms, on `|x|`).
-/
module

public import Mathri.Asinh.F64.IN.LinAcc
public import Mathri.Asinh.F64.IN.TMD
public import Mathri.F64.ExcIR
public import Mathri.F64.EndsZ
public import Mathri.Log2.F64.Fn
import Mathri.Asinh.F64.IN.AccOut
import Mathri.Asinh.F64.CR.AtanhAccSpec
import Mathri.Asinh.F64.CR.AccSpec
import Mathri.Asinh.F64.CR.AcoshAccSpec
import Mathri.Asinh.F64.CR.AtanhTiny
import Mathri.Asinh.F64.AcoshCore
import Mathri.Asinh.F64.Core
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.Sign
import Mathri.F64.SignBit
import Mathri.F64.Abs
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan FloatLib.Floats Formats.BinaryInterchange
open Mathri.Log2 (L64AccData L64LinOK L64Words L64Inst L64AccOK L64AccOK_spec l64OutTZ call_top)

set_option exponentiation.threshold 2000

/-! ## The words of the accurate paths -/

/-- Off the exceptions, no binary64 lies within `2^-118·|f |x||` of `f |x|`: the axiom on `|x|`. -/
private theorem arIn_far {f : ℝ → ℝ} {P : ℝ → Prop} {hard : List (ℕ × ℕ × ℕ)}
    (hT : Mathri.TMD.ArInTMD f P hard) {x : Binary64} (hx : Fin64 x) (hP : P |val x|)
    (hne : ∀ h ∈ hard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    ∀ y : Binary64, Fin64 y → abs (f |val x|) / 2 ^ 118 < abs (val y - f |val x|) := by
  intro y fy
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [abs_eq_word]
    exact toNatBits_ofNatBits_lt _ (by have := toNatBits_lt64 x; omega)
  have := hT.1 (ExecFloat.Binary.abs x) (abs_fin hx) (by rw [val_abs hx]; exact hP)
    (fun h hh => by rw [hb]; exact hne h hh) y fy
  rw [val_abs hx] at this
  exact this

/-- The output word from `T'` within `(2^-120 + 2^-180)·Y0·2^256` of `Y0·2^256`, for
`Y = ±Y0`. -/
private theorem accZ_ok {T : ℕ} {s : Bool} {Y0 Y : ℝ} (hY0 : 1 / 2 ^ 27 ≤ Y0) (hY1 : Y0 ≤ 1100)
    (hT : |(T : ℝ) - Y0 * 2 ^ 256| ≤ Y0 * 2 ^ 256 / 2 ^ 120 + Y0 * 2 ^ 256 / 2 ^ 180)
    (hfar : ∀ w : Binary64, Fin64 w → |Y0| / 2 ^ 118 < abs (val w - Y0))
    (hY : Y = (if s then -1 else 1) * Y0) :
    l64OutTZ T s < 2 ^ 64 ∧ TruncOK (ExecFloat.Binary.ofNatBits (l64OutTZ T s) : Binary64) Y := by
  have hpos : 0 ≤ Y0 := le_trans (by positivity) hY0
  have hσ : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hYa : |Y| = Y0 := by rw [hY, abs_mul, hσ, one_mul, abs_of_nonneg hpos]
  rw [abs_of_nonneg hpos] at hfar
  refine outTZ_truncOK (by rw [hYa]; exact hY1) (by rw [hYa]; exact le_trans (by norm_num) hY0) ?_
    (by rw [hYa]; exact hfar)
  rw [hYa, hY, show (if s then (-1 : ℝ) else 1) * T - (if s then (-1 : ℝ) else 1) * Y0 * 2 ^ 256 =
    (if s then (-1 : ℝ) else 1) * (T - Y0 * 2 ^ 256) by ring, abs_mul, hσ, one_mul]
  exact hT

/-- **`asinh_in`'s accurate word** is a strict truncation of `asinh x` (axiom
`Mathri.TMD.asinh_in_tmd`), off the exceptions. -/
theorem asAccIn_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.asinhInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    asAccIn DA D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (asAccIn DA D (ExecFloat.Binary.toNatBits x)) : Binary64)
        (Real.arsinh (val x)) := by
  obtain ⟨-, hT, hY1⟩ := asTo_core hI hD hDA hx hlo
  obtain ⟨-, -, -, -, -, hsgn⟩ := arc_word hx ((by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 26).trans hlo)
  have hfar := arIn_far Mathri.TMD.asinh_in_tmd hx hlo hne
  exact accZ_ok (arsinh_ge hlo) hY1 hT hfar (by
    conv_lhs => rw [hsgn]
    split_ifs <;> simp [Real.arsinh_neg])

/-- **`acosh_in`'s accurate word** is a strict truncation of `acosh x` (axiom
`Mathri.TMD.acosh_in_tmd`), off the exceptions. -/
theorem acAccIn_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 + 1 / 2 ^ 52 ≤ val x)
    (hne : ∀ h ∈ Mathri.TMD.acoshInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    acAccIn DA D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (acAccIn DA D (ExecFloat.Binary.toNatBits x)) : Binary64)
        (Real.arcosh (val x)) := by
  obtain ⟨-, hT, hY1⟩ := acCRTo_core hI hD hDA hx h1
  have hp : 0 < val x := lt_of_lt_of_le (by norm_num) h1
  have hxa : |val x| = val x := abs_of_pos hp
  obtain ⟨-, -, -, -, -, hsgn⟩ := arc_word hx (by rw [hxa]; exact le_trans (by norm_num) h1)
  have hfar := arIn_far Mathri.TMD.acosh_in_tmd hx (by rw [hxa]; linarith only [h1]) hne
  rw [hxa] at hfar
  refine accZ_ok (le_trans (by norm_num) (arcosh_ge h1)) hY1 hT hfar ?_
  rcases Bool.eq_false_or_eq_true (arcS (ExecFloat.Binary.toNatBits x)) with h | h
  · simp only [h, ↓reduceIte] at hsgn
    rw [hxa] at hsgn
    linarith only [hsgn, hp]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, one_mul]

/-- **`atanh_in`'s accurate word** is a strict truncation of `atanh x` (axiom
`Mathri.TMD.atanh_in_tmd`), off the exceptions. -/
theorem atAccIn_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 1)
    (hne : ∀ h ∈ Mathri.TMD.atanhInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    atAccIn DA D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (atAccIn DA D (ExecFloat.Binary.toNatBits x)) : Binary64)
        (Real.artanh (val x)) := by
  obtain ⟨-, hT, hY1⟩ := atCRTo_core hI hD hDA hx hlo hhi
  obtain ⟨-, -, -, -, -, hsgn⟩ := arc_word hx ((by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 27).trans hlo)
  have hfar := arIn_far Mathri.TMD.atanh_in_tmd hx ⟨hlo, hhi⟩ hne
  exact accZ_ok (atCR_artanh_ge hlo hhi) hY1 hT hfar (by
    conv_lhs => rw [hsgn]
    split_ifs <;> simp [artanh_odd])

/-! ## The exceptions -/

/-- The exceptions of `asinh_in`: the word of `x > 0` and the word of `RZ(asinh x)`. -/
def asInHardZ : List (ℕ × ℕ) := Mathri.TMD.asinhInHard.map fun h => (h.1, zW h.2.1 h.2.2)

/-- The exceptions of `acosh_in`. -/
def acInHardZ : List (ℕ × ℕ) := Mathri.TMD.acoshInHard.map fun h => (h.1, zW h.2.1 h.2.2)

/-- The exceptions of `atanh_in`. -/
def atInHardZ : List (ℕ × ℕ) := Mathri.TMD.atanhInHard.map fun h => (h.1, zW h.2.1 h.2.2)

/-- The exceptions of an axiom are strict truncations, given adjacent words. -/
private theorem hardZ_ok {f : ℝ → ℝ} {P : ℝ → Prop} {hard : List (ℕ × ℕ × ℕ)}
    (hT : Mathri.TMD.ArInTMD f P hard)
    (hadj : ∀ h ∈ hard, adjW h.2.1 h.2.2 = true ∧ h.1 < 2 ^ 63 ∧ zW h.2.1 h.2.2 < 2 ^ 64) :
    ∀ p ∈ hard.map (fun h => (h.1, zW h.2.1 h.2.2)), p.1 < 2 ^ 63 ∧ p.2 < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits p.2 : Binary64)
        (f (val (ExecFloat.Binary.ofNatBits p.1 : Binary64))) := by
  intro p hp
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
  obtain ⟨ha, hb1, hb2⟩ := hadj h hh
  obtain ⟨a1, a2⟩ := hT.2 h hh
  exact ⟨hb1, hb2, truncOK_of_adjW ha a1 a2⟩

private theorem asInHardZ_ok : ∀ p ∈ asInHardZ, p.1 < 2 ^ 63 ∧ p.2 < 2 ^ 64 ∧
    TruncOK (ExecFloat.Binary.ofNatBits p.2 : Binary64)
      (Real.arsinh (val (ExecFloat.Binary.ofNatBits p.1 : Binary64))) :=
  hardZ_ok Mathri.TMD.asinh_in_tmd (by decide +kernel)

private theorem acInHardZ_ok : ∀ p ∈ acInHardZ, p.1 < 2 ^ 63 ∧ p.2 < 2 ^ 64 ∧
    TruncOK (ExecFloat.Binary.ofNatBits p.2 : Binary64)
      (Real.arcosh (val (ExecFloat.Binary.ofNatBits p.1 : Binary64))) :=
  hardZ_ok Mathri.TMD.acosh_in_tmd (by decide +kernel)

private theorem atInHardZ_ok : ∀ p ∈ atInHardZ, p.1 < 2 ^ 63 ∧ p.2 < 2 ^ 64 ∧
    TruncOK (ExecFloat.Binary.ofNatBits p.2 : Binary64)
      (Real.artanh (val (ExecFloat.Binary.ofNatBits p.1 : Binary64))) :=
  hardZ_ok Mathri.TMD.atanh_in_tmd (by decide +kernel)

/-- Off the listed exceptions, off the axiom's. -/
private theorem hardZ_ne {hard : List (ℕ × ℕ × ℕ)} {n : ℕ}
    (hne : ∀ p ∈ hard.map (fun h => (h.1, zW h.2.1 h.2.2)), n ≠ p.1) : ∀ h ∈ hard, n ≠ h.1 :=
  fun h hh => hne _ (List.mem_map.2 ⟨h, hh, rfl⟩)

/-! ## The cold function -/

/-- The body of the cold function on `[ux]`, for exceptions `Z` and an accurate path `acc` on
`[ux, ax, ux]`. -/
def accInG (Z : List (ℕ × ℕ)) (acc : Exp [.u64, .u64, .u64] .f64) : Exp [.u64] .f64 :=
  .note (.rem "Accurate path on the word ux of x. First the listed hard cases, matched on \
      |x|\n(result word with the sign of x), else the truncating integer computation") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (excIR (.and (v# 1) (.word 0x8000000000000000#64)) Z (.let_ "ux" (v# 1) acc))

set_option maxRecDepth 10000 in
/-- **The cold function is a strict truncation of `f x`**, for exceptions that are strict
truncations of `f` on their (positive) inputs and an accurate path that is one off them. -/
theorem accInG_eval (pool : ℕ → FloatLib.Floats.Binary32) {f : ℝ → ℝ} {Z : List (ℕ × ℕ)}
    (hZ : ∀ p ∈ Z, p.1 < 2 ^ 63 ∧ p.2 < 2 ^ 64 ∧ TruncOK (ExecFloat.Binary.ofNatBits p.2 : Binary64)
      (f (val (ExecFloat.Binary.ofNatBits p.1 : Binary64))))
    {acc : Exp [.u64, .u64, .u64] .f64} {x : Binary64} (hx : Fin64 x)
    (hodd : val x ≤ 0 → f (val x) = -f (-val x))
    (hacc : ∀ ρ : Env [.u64, .u64, .u64],
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) →
      (∀ p ∈ Z, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ p.1) →
      TruncOK (acc.evalP pool ρ) (f (val x))) :
    TruncOK ((accInG Z acc).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil))
      (f (val x)) := by
  set ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hax : (ux &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : ux.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have va : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      |val x| := by rw [← abs_eq_word, val_abs hx]
  have hsx := val_word_sign x hx
  unfold accInG
  simp only [Exp.evalP, Env.get]
  refine excIR_eval pool (fun r => TruncOK r (f (val x))) _ ux .nil _ _ Z
    (fun p hp _ he => ?_) (fun hne => ?_) (fun p hp => (hZ p hp).1.trans (by norm_num))
  · -- an exception
    simp only [Exp.evalP, Env.get]
    obtain ⟨-, hp2, htr⟩ := hZ p hp
    rw [hax] at he
    rw [← he, va] at htr
    have fz := htr.1
    have hz : (BitVec.ofNat 64 p.2).toNat = p.2 := by rw [BitVec.toNat_ofNat]; omega
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have hsg : ux &&& 0x8000000000000000#64 = 0 :=
        and_sign_lt ux (by rw [BitVec.lt_def, hux]; exact hs)
      rw [hsg, show BitVec.ofNat 64 p.2 ^^^ 0 = BitVec.ofNat 64 p.2 from BitVec.xor_zero, hz,
        ← abs_of_nonneg (hsx.1 hs)]
      exact htr
    · have hsg : ux &&& 0x8000000000000000#64 = 0x8000000000000000#64 :=
        and_sign_ge ux (by rw [BitVec.lt_def, hux]; exact hs)
      rw [hsg]
      obtain ⟨f', v'⟩ := val_xor_sign (BitVec.ofNat 64 p.2) (by rw [hz]; exact fz)
      have hn0 := hsx.2.1 (by omega)
      have hn := truncOK_neg htr
      rw [abs_of_nonpos hn0, ← hodd hn0] at hn
      exact truncOK_congr hn f' (by rw [v', hz, val_neg fz])
  · -- the accurate path
    exact hacc _ rfl fun p hp he => hne p hp (by rw [hax]; exact he)

/-! ## The three cold functions -/

set_option compiler.extract_closed false in
/-- `asinh_in`'s accurate path as the cold C function `asinh_in_accurate`, on the word on top of the
context. -/
def asInAccCall (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "asinh_in_accurate" .cold (accInG asInHardZ (zIR (gAsAccZ DA D) _))
    (.tcons (v# 0) .tnil)

set_option compiler.extract_closed false in
/-- `acosh_in`'s accurate path as the cold C function `acosh_in_accurate`. -/
def acInAccCall (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "acosh_in_accurate" .cold (accInG acInHardZ (zIR (gAcAccZ DA D) _))
    (.tcons (v# 0) .tnil)

set_option compiler.extract_closed false in
/-- `atanh_in`'s accurate path as the cold C function `atanh_in_accurate`. -/
def atInAccCall (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "atanh_in_accurate" .cold (accInG atInHardZ (zIR (gAtAccZ DA D) _))
    (.tcons (v# 0) .tnil)

private theorem word_bits {ρ : Env [.u64, .u64, .u64]} {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    (ρ.word 0).toNat = ExecFloat.Binary.toNatBits x := by
  rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

set_option maxRecDepth 10000 in
/-- **`asinh_in`'s accurate path is a strict truncation of `asinh x`** (axiom
`Mathri.TMD.asinh_in_tmd`), on the word of a finite `x` with `|x| ≥ 2^-26`, for checked data. -/
theorem asInAccCall_eval {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) {DA : ArcAccData} (hDA : ArcAccInst DA)
    (hDL : ArcLinOK DA = true) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty}
    (ρ : Env (.u64 :: Γ)) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    TruncOK ((asInAccCall DA D Γ).evalP pool ρ) (Real.arsinh (val x)) := by
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  cases ρ with
  | cons w ρ =>
  rw [word_cons_zero] at hw
  subst hw
  rw [asInAccCall, call_top]
  refine accInG_eval pool asInHardZ_ok hx (fun _ => by rw [Real.arsinh_neg, neg_neg]) fun ρ hw hne => ?_
  obtain ⟨hlt, htr⟩ := asAccIn_ok hI hD hDA hx hlo (hardZ_ne hne)
  have hb := word_bits hw
  rw [zIR_eval pool ρ rfl (by rw [hb]; exact hlt)
    (fun xb => gAsAccZ_spec ρ hDL hL hH (ρ.word 0).isLt (by rw [hb]; exact asPre_of hI hD hDA hx hlo)),
    hb]
  exact htr

set_option maxRecDepth 10000 in
/-- **`acosh_in`'s accurate path is a strict truncation of `acosh x`** (axiom
`Mathri.TMD.acosh_in_tmd`), on the word of a finite `x ≥ 1 + 2^-52`, for checked data. -/
theorem acInAccCall_eval {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) {DA : ArcAccData} (hDA : ArcAccInst DA)
    (hDL : ArcLinOK DA = true) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty}
    (ρ : Env (.u64 :: Γ)) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (h1 : 1 + 1 / 2 ^ 52 ≤ val x) :
    TruncOK ((acInAccCall DA D Γ).evalP pool ρ) (Real.arcosh (val x)) := by
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  cases ρ with
  | cons w ρ =>
  rw [word_cons_zero] at hw
  subst hw
  rw [acInAccCall, call_top]
  refine accInG_eval pool acInHardZ_ok hx
    (fun h => absurd h (not_le.2 (lt_of_lt_of_le (by norm_num) h1))) fun ρ hw hne => ?_
  obtain ⟨hlt, htr⟩ := acAccIn_ok hI hD hDA hx h1 (hardZ_ne hne)
  have hb := word_bits hw
  rw [zIR_eval pool ρ rfl (by rw [hb]; exact hlt)
    (fun xb => gAcAccZ_spec ρ hDL hL hH (ρ.word 0).isLt (by rw [hb]; exact acCRPre_of hI hD hDA hx h1)),
    hb]
  exact htr

set_option maxRecDepth 10000 in
/-- **`atanh_in`'s accurate path is a strict truncation of `atanh x`** (axiom
`Mathri.TMD.atanh_in_tmd`), on the word of a finite `x` with `2^-27 ≤ |x| < 1`, for checked data. -/
theorem atInAccCall_eval {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) {DA : ArcAccData} (hDA : ArcAccInst DA)
    (hDL : ArcLinOK DA = true) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty}
    (ρ : Env (.u64 :: Γ)) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 1) :
    TruncOK ((atInAccCall DA D Γ).evalP pool ρ) (Real.artanh (val x)) := by
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  cases ρ with
  | cons w ρ =>
  rw [word_cons_zero] at hw
  subst hw
  rw [atInAccCall, call_top]
  refine accInG_eval pool atInHardZ_ok hx (fun _ => by rw [artanh_odd, neg_neg]) fun ρ hw hne => ?_
  obtain ⟨hlt, htr⟩ := atAccIn_ok hI hD hDA hx hlo hhi (hardZ_ne hne)
  have hb := word_bits hw
  rw [zIR_eval pool ρ rfl (by rw [hb]; exact hlt)
    (fun xb => gAtAccZ_spec ρ hDL hL hH (ρ.word 0).isLt (by rw [hb]; exact atPre_of hI hD hDA hx hlo hhi)),
    hb]
  exact htr

open Mathri.Log2 (AccIR64)

/-- What `asInAccCall` computes, as a function of the word. -/
def asInAccF (DA : ArcAccData) (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (asInAccCall DA D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

/-- What `acInAccCall` computes. -/
def acInAccF (DA : ArcAccData) (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (acInAccCall DA D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

/-- What `atInAccCall` computes. -/
def atInAccF (DA : ArcAccData) (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (atInAccCall DA D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem asInAccCall_ir (DA : ArcAccData) (D : L64AccData) : AccIR64 (asInAccCall DA D) (asInAccF DA D) := by
  intro Γ ρ w
  rw [asInAccF, asInAccCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

theorem acInAccCall_ir (DA : ArcAccData) (D : L64AccData) : AccIR64 (acInAccCall DA D) (acInAccF DA D) := by
  intro Γ ρ w
  rw [acInAccF, acInAccCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

theorem atInAccCall_ir (DA : ArcAccData) (D : L64AccData) : AccIR64 (atInAccCall DA D) (atInAccF DA D) := by
  intro Γ ρ w
  rw [atInAccF, atInAccCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

end Mathri.Asinh
