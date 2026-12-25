/-
The accurate path of the binary64 `erfc_cr` as MathriIR (`eacBody`, the cold C function
`erfc_accurate`), and what it computes (`eacBody_evalM`). On `x`, `ux` its word:

    7/16 ≤ x < 27.25:   the cell of `erfc x` on the 54-bit grid from the word program `gEcu`
                        (`Mathri.Erfc.ecuW`), `2^64 - 1` when it cannot decide
    else (x < 7/16 or -95/16 < x < 0):
                        the cell `n` of `erf |x|` from erf_cr's word programs (`Mathri.Erf.eaN`),
                        `2^64 - 1` when they cannot decide (`n = 0`), else the cell of
                        `1 ∓ erf |x|` (`Mathri.Erfc.ecLow`, in words `ecLowW`)

then `fail` on `2^64 - 1`, else the word of the cell rounded in the caller's mode
(`Mathri.Erf.eaOutW` with the sign word `n & 2^63`, `0` on a cell), raising underflow when the cell lies below `2^-1022`.
-/
module

public import Mathri.Erfc.F64.CR.AccUp
public import Mathri.Erfc.F64.CR.AccLow
public import Mathri.Erf.F64.CR.Fn
import Mathri.IR.LinLimb
import Mathri.IR.LinNoFail
import Mathri.IR.LinMode
import Mathri.IR.LinWord
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
open Mathri.Erf (eaSmallIR eaCellIR eaOutIR eaN eaIsSmall eaSmall eaCell eaOutW wSmall64 wBig64
  eaSmallIR_evalM eaCellIR_evalM eaOutIR_evalM)

/-! ## The program -/

/-- The path above `7/16` on the input word `inp 0`. -/
def gEcuX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gEcuD x

/-- The path above `7/16` as MathriIR, on the word on top of the context. -/
def ecuIR (Γ : List Ty) : Exp Γ .u64 := Lin.compile (fun _ e => e) Γ (gEcuX 0).1 (gEcuX 0).2

/-- `ecLow` in words, in the context `[n, ux, …]`. -/
def ecLowIR {Γ : List Ty} : Exp (.u64 :: .u64 :: Γ) .u64 :=
  -- K: [K, n, ux, …]
  .note (.rem "Cell of 1 - erf|x| (x > 0) or 1 + erf|x| (x < 0) from the cell n of erf|x|:\nK = exponent field of n, b = its 54-bit significand, shifted to the scale of the result.") <|
  .let_ "K" (.shr (v# 0) 53) <|
  -- b: [b, K, n, ux, …]
  .let_ "b" (.iadd (.and (v# 1) (.word 0x1fffffffffffff#64)) (.word 0x20000000000000#64)) <|
  -- pos: [pos, b, K, n, ux, …]
  .let_ "pos" (.isub (.word 0x7fdfffffffffffff#64) (.shrv (v# 0) (.isub (.word 1022#64) (v# 1)))) <|
  -- neg: [neg, pos, b, K, n, ux, …]
  .let_ "neg" (.iadd (.word 0x7fe0000000000000#64) (.shrv (v# 1) (.isub (.word 1023#64) (v# 2)))) <|
  .ite (.ult (v# 5) (.word 0x8000000000000000#64)) (v# 1) (v# 0)

/-- The cell word, in the context `[ux, x]`: `2^64 - 1` when undecided. -/
def eacNIR : Exp [.u64, .f64] .u64 :=
  .ite (.ult (.isub (v# 0) (.word 0x3fdc000000000000#64)) (.word 0x5f400000000000#64))
    (ecuIR _)
    -- [n, ux, x]
    (.let_ "n" (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word
      (BitVec.ofNat 64 wSmall64)))
        (eaSmallIR _) (eaCellIR _))
      (.ite (.eq (v# 0) (.word 0#64)) (.word 0xffffffffffffffff#64) ecLowIR))

/-- The body of `erfc_accurate`, on `x`. -/
def eacBody : Exp [.f64] .f64 :=
  -- [ux, x], then [n, ux, x]
  .let_ "ux" (.bits64 (v# 0)) <|
  .note (.rem "Accurate path. n = number of the cell of erfc(x) on the 54-bit grid, 2^64 - 1 if\nundecided: from the fixed-point program for 7/16 <= x < 27.25, else from erf|x|.") <|
  .let_ "n" eacNIR <|
  .ite (.eq (v# 0) (.word 0xffffffffffffffff#64)) (.fail (.tcons (v# 2) .tnil))
    (.note (.rem "Else round a point of the cell in the caller's rounding mode (with underflow below\n2^-1022).") <|
    (.flag .underflow (.ofBits64 (.ite (.ult (v# 0) (.word 0x20000000000000#64)) (.word 1#64)
        (.word 0x3ff0000000000000#64)))
      -- [n, n, ux, x]: `eaOutIR`'s sign word is `n & 2^63`, `0` on every cell (`n < 2^63`) but not
      -- a constant, which the C compiler would fold into the probes in round-to-nearest
      (.let_ "n" (v# 0) eaOutIR)))

set_option compiler.extract_closed false in
/-- The accurate path, of body `B`, as the cold C function `erfc_accurate`. -/
def eacCallG {Γ : List Ty} (B : Exp [.f64] .f64) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) "erfc_accurate" .cold B (.tcons x .tnil)

/-! ## The models -/

/-- `ecLowIR` as a function of the words `n` and `ux`. -/
def ecLowW (n ux : BitVec 64) : BitVec 64 :=
  if ux.toNat < 0x8000000000000000 then
    0x7fdfffffffffffff#64 - ((n &&& 0x1fffffffffffff#64) + 0x20000000000000#64) >>>
      ((1022#64 - (n >>> 53)).toNat % 64)
  else 0x7fe0000000000000#64 + ((n &&& 0x1fffffffffffff#64) + 0x20000000000000#64) >>>
      ((1023#64 - (n >>> 53)).toNat % 64)

/-- Whether the word `w` goes to the path above `7/16`. -/
def eacUp (w : ℕ) : Prop := 0x3fdc000000000000 ≤ w ∧ w < 0x403b400000000000

instance (w : ℕ) : Decidable (eacUp w) := by unfold eacUp; infer_instance

/-- The cell word of the accurate path on the word `w` of `x`. -/
def eacW (w : ℕ) : BitVec 64 :=
  if eacUp w then ow (ecuW w)
  else if ow (eaN Mathri.Erf.F64.CR.AccData.D w) = 0#64 then 0xffffffffffffffff#64
  else ecLowW (ow (eaN Mathri.Erf.F64.CR.AccData.D w)) (ow w)

/-- The accurate path in the mode `m`: the default value of `fail` when the cell is undecided. -/
noncomputable def eacAccM (m : Mode) (x : Binary64) : Binary64 :=
  if eacW (bits64 x).toNat = 0xffffffffffffffff#64 then Ty.dflt (t := .f64)
  else ExecFloat.Binary.ofNatBits
    (eaOutW m (eacW (bits64 x).toNat &&& 0x8000000000000000#64) (eacW (bits64 x).toNat)).toNat

/-- What the accurate path computes. -/
noncomputable def eacAccR (m : Mode) (x : Binary64) : Binary64 :=
  eacBody.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-! ## The programs compute the models -/

section
variable (m : Mode) (pool : Nat → Binary32)

/-- The word program above `7/16` computes `ecuW`. -/
theorem ecuIR_evalM {Γ : List Ty} (ρ : Env Γ) {x : Binary64} (fx : Fin64 x)
    (hw : ρ.word 0 = bits64 x) (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403b400000000000) :
    (ecuIR Γ).evalM m pool ρ = ow (ecuW (ExecFloat.Binary.toNatBits x)) := by
  have hS : Spec ρ gEcuX (fun vs => vs = [])
      (fun o vs => Has vs o (ow (ecuW (ExecFloat.Binary.toNatBits x)))) := by
    unfold gEcuX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := bits64 x) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 _ hxb => ?_
    have hxb' : Has vs1 xb (ow (ExecFloat.Binary.toNatBits x)) := ⟨hxb.1, hxb.2.trans
      (BitVec.eq_of_toNat_eq (by simp only [ow_toNat (toNatBits_lt64 x)]))⟩
    exact Spec.last (gEcu_out ρ fx h1 h2 xb) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold ecuIR
  rw [Exp.evalM_of_noRnd _ _ _ (compile_noRnd _ (fun _ _ h => h) _ _ _)]
  generalize hG : gEcuX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = ow (ecuW (ExecFloat.Binary.toNatBits x)))
    fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

theorem ecLowIR_evalM {Γ : List Ty} (n ux : BitVec 64) (ρ : Env Γ) :
    (ecLowIR (Γ := Γ)).evalM m pool (.cons n (.cons ux ρ)) = ecLowW n ux := by
  simp only [ecLowIR, ecLowW, Exp.evalM, Env.get, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]

/-- The cell word of erf's programs, below `95/16`. -/
private theorem n_evalM (x : Binary64) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall64 then
        (eaSmallIR [.u64, .f64]).evalM m pool (.cons (bits64 x) (.cons x .nil))
      else (eaCellIR [.u64, .f64]).evalM m pool (.cons (bits64 x) (.cons x .nil))) =
      ow (eaN Mathri.Erf.F64.CR.AccData.D (bits64 x).toNat) := by
  have hW : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  unfold eaN
  rw [hax]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wSmall64
  · rw [ite_eq_left hs, eaSmallIR_evalM m pool _ (word_cons_zero _ _) (by rw [hW]; exact hs),
      ite_eq_left (show eaIsSmall (bits64 x).toNat by rw [hW]; exact hs)]
    rfl
  · rw [ite_eq_right hs, eaCellIR_evalM m pool _ (word_cons_zero _ _)
      (by rw [hW]; unfold wSmall64 at hs; omega) (by rw [hW]; exact h),
      ite_eq_right (show ¬ eaIsSmall (bits64 x).toNat by rw [hW]; exact hs)]

private theorem up_iff (ux : BitVec 64) :
    (ux - 0x3fdc000000000000#64).toNat < (0x5f400000000000#64 : BitVec 64).toNat ↔ eacUp ux.toNat := by
  unfold eacUp
  rw [BitVec.toNat_sub]
  have := ux.isLt
  simp only [BitVec.toNat_ofNat]
  omega

/-- The domain of the accurate path: `x < 27.25`, and `x > -95/16`. -/
def EacDom (w : ℕ) : Prop := w < 0x403b400000000000 ∨ (2 ^ 63 ≤ w ∧ w % 2 ^ 63 < wBig64)

theorem dom_big {w : ℕ} (hd : EacDom w) (hu : ¬ eacUp w) : w % 2 ^ 63 < wBig64 := by
  unfold EacDom at hd; unfold eacUp at hu; unfold wBig64 at *; omega

private theorem nIR_shape (U S C : Exp [.u64, .f64] .u64) (x : Binary64) :
    (Exp.ite (.ult (.isub (v# 0) (.word 0x3fdc000000000000#64)) (.word 0x5f400000000000#64)) U
      (.let_ "n" (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word
        (BitVec.ofNat 64 wSmall64)))
          S C)
        (.ite (.eq (v# 0) (.word 0#64)) (.word 0xffffffffffffffff#64) ecLowIR))).evalM m pool
        (.cons (bits64 x) (.cons x .nil)) =
    if eacUp (bits64 x).toNat then U.evalM m pool (.cons (bits64 x) (.cons x .nil))
    else
      (let n := if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall64 then
          S.evalM m pool (.cons (bits64 x) (.cons x .nil))
        else C.evalM m pool (.cons (bits64 x) (.cons x .nil))
       if n = 0#64 then 0xffffffffffffffff#64 else ecLowW n (bits64 x)) := by
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, up_iff, ecLowIR_evalM,
    show (BitVec.ofNat 64 wSmall64).toNat = wSmall64 from rfl]

theorem eacNIR_evalM {x : Binary64} (fx : Fin64 x) (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    eacNIR.evalM m pool (.cons (bits64 x) (.cons x .nil)) = eacW (bits64 x).toNat := by
  have hW : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  unfold eacNIR
  rw [nIR_shape]
  unfold eacW
  by_cases hu : eacUp (bits64 x).toNat
  · rw [ite_eq_left hu, ite_eq_left hu, hW]
    rw [hW] at hu
    exact ecuIR_evalM m pool _ fx (word_cons_zero _ _) hu.1 hu.2
  · rw [ite_eq_right hu, ite_eq_right hu]
    rw [n_evalM m pool x (dom_big hd (by rwa [hW] at hu)),
      show (ow (bits64 x).toNat) = bits64 x from BitVec.eq_of_toNat_eq (by rw [ow_toNat (bits64 x).isLt])]

private theorem body_shape (N : Exp [.u64, .f64] .u64) (x : Binary64) :
    (Exp.let_ "ux" (.bits64 (v# 0)) <| .note (.rem "Accurate path. n = number of the cell of erfc(x) on the 54-bit grid, 2^64 - 1 if\nundecided: from the fixed-point program for 7/16 <= x < 27.25, else from erf|x|.") <|
      .let_ "n" N <|
      .ite (.eq (v# 0) (.word 0xffffffffffffffff#64)) (.fail (.tcons (v# 2) .tnil))
        (.note (.rem "Else round a point of the cell in the caller's rounding mode (with underflow below\n2^-1022).") <|
        (.flag .underflow (.ofBits64 (.ite (.ult (v# 0) (.word 0x20000000000000#64)) (.word 1#64)
            (.word 0x3ff0000000000000#64)))
          (.let_ "n" (v# 0) (eaOutIR (Γ := [.u64, .f64])))))).evalM m pool
        (.cons x .nil) =
    (let n := N.evalM m pool (.cons (bits64 x) (.cons x .nil))
     if n = 0xffffffffffffffff#64 then Ty.dflt (t := .f64)
     else ExecFloat.Binary.ofNatBits (eaOutW m (n &&& 0x8000000000000000#64) n).toNat) := by
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, eaOutIR_evalM]

/-- **The accurate path computes `eacAccM`** on its domain. -/
theorem eacBody_evalM {x : Binary64} (fx : Fin64 x) (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    eacBody.evalM m pool (.cons x .nil) = eacAccM m x := by
  unfold eacBody
  rw [body_shape, eacNIR_evalM m pool fx hd]
  rfl

private theorem shape_nr (U S C : Exp [.u64, .f64] .u64) (hU : U.noRnd = true) (hS : S.noRnd = true)
    (hC : C.noRnd = true) :
    (Exp.ite (.ult (.isub (v# 0) (.word 0x3fdc000000000000#64)) (.word 0x5f400000000000#64)) U
      (.let_ "n" (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word
        (BitVec.ofNat 64 wSmall64)))
          S C)
        (.ite (.eq (v# 0) (.word 0#64)) (.word 0xffffffffffffffff#64) ecLowIR))).noRnd = true := by
  simp only [Exp.noRnd, ecLowIR, hU, hS, hC, Bool.and_self]

private theorem shape_nf (U S C : Exp [.u64, .f64] .u64) (hU : U.hasFail = false) (hS : S.hasFail = false)
    (hC : C.hasFail = false) :
    (Exp.ite (.ult (.isub (v# 0) (.word 0x3fdc000000000000#64)) (.word 0x5f400000000000#64)) U
      (.let_ "n" (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word
        (BitVec.ofNat 64 wSmall64)))
          S C)
        (.ite (.eq (v# 0) (.word 0#64)) (.word 0xffffffffffffffff#64) ecLowIR))).hasFail = false := by
  simp only [Exp.hasFail, ecLowIR, hU, hS, hC, Bool.or_self]

private theorem nIR_nr : eacNIR.noRnd = true :=
  shape_nr _ _ _ (compile_noRnd _ (fun _ _ h => h) _ _ _) (compile_noRnd _ (fun _ _ h => h) _ _ _)
    (compile_noRnd _ (fun _ _ h => h) _ _ _)

private theorem nIR_nf : eacNIR.hasFail = false :=
  shape_nf _ _ _ (compile_nf _ (fun _ _ h => h) _ _ _) (compile_nf _ (fun _ _ h => h) _ _ _)
    (compile_nf _ (fun _ _ h => h) _ _ _)

private theorem fails_shape (N : Exp [.u64, .f64] .u64) (hN : N.hasFail = false) (x : Binary64) :
    (Exp.let_ "ux" (.bits64 (v# 0)) <| .note (.rem "Accurate path. n = number of the cell of erfc(x) on the 54-bit grid, 2^64 - 1 if\nundecided: from the fixed-point program for 7/16 <= x < 27.25, else from erf|x|.") <|
      .let_ "n" N <|
      .ite (.eq (v# 0) (.word 0xffffffffffffffff#64)) (.fail (.tcons (v# 2) .tnil))
        (.note (.rem "Else round a point of the cell in the caller's rounding mode (with underflow below\n2^-1022).") <|
        (.flag .underflow (.ofBits64 (.ite (.ult (v# 0) (.word 0x20000000000000#64)) (.word 1#64)
            (.word 0x3ff0000000000000#64)))
          (.let_ "n" (v# 0) (eaOutIR (Γ := [.u64, .f64])))))).failsP pool
        (.cons x .nil) =
    decide (N.evalP pool (.cons (bits64 x) (.cons x .nil)) = 0xffffffffffffffff#64) := by
  simp only [Exp.failsP, Exp.evalP, Env.get, Exp.failsP_of_hasFail pool _ hN, Bool.false_or,
    Bool.or_false]
  split_ifs <;> simp_all [Exp.failsP, eaOutIR]

/-- **The accurate path fails exactly when the cell word is `2^64 - 1`**, on its domain. -/
theorem eacBody_fails {x : Binary64} (fx : Fin64 x) (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    eacBody.failsP pool (.cons x .nil) = decide (eacW (bits64 x).toNat = 0xffffffffffffffff#64) := by
  unfold eacBody
  rw [fails_shape pool _ nIR_nf, ← Exp.evalM_of_noRnd .nearest _ _ nIR_nr, eacNIR_evalM .nearest pool fx hd]

end

end Mathri.Erfc
