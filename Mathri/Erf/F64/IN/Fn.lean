/-
The binary64 `erf_in` as a MathriIR program (`erf64InG`) and what it computes in round-to-nearest
(`erfInMG`), on `a = |x|`:

    x = ±0:              [x, x]
    0 < a < 2^-30:       the accurate path: the cell `n` of the 54-bit grid holding `|erf x|`
                         (`Mathri.Erf.eaN`), then the ends of the cell (`Mathri.F64.cellInW`)
    2^-30 ≤ a < 95/16:   the kernel of `erf_p0` gives `(s, l)`; `y = s + l`, `d = (s - y) + l`;
                         when the magnitude of `d` exceeds the bound `e` of `erf_cr`'s Ziv test,
                         the ends `endsSF y d` (`y` and its neighbor toward `erf x`), else the
                         accurate path
    95/16 ≤ a:           the ends of the cell `(1 - 2^-54, 1)`: `[1 - 2^-53, 1]` with the sign
    ±∞ → [±1, ±1], NaN → [NaN, NaN]

The accurate path is the cold C function `erf_accurate_in`, which returns the cell `n` (never `0`,
by the axiom: `erf_cr`'s `fail` node is left out).
-/
module

public import Mathri.Erf.F64.CR.Fn
public import Mathri.F64.CellIn
public import Mathri.F64.EndsSIR
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
open Mathri.Erf.F64.CR (FastData.zE FastData.Ks AccData.C AccData.D)

/-- The cell `(1 - 2^-54, 1)` (`Mathri.Erf.nOne`). -/
def nOneW : Nat := 0x7fdfffffffffffff

/-! ## The accurate path -/

/-- The cell word `n` on `x`: `0` when the accurate path cannot decide (it can not). -/
def eaNBody : Exp [.f64] .u64 :=
  -- [ux, x]
  .note (.rem "Accurate path: the number n of the cell of the 54-bit grid holding |erf(x)|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word (BitVec.ofNat 64 wSmall64)))
    (eaSmallIR _) (eaCellIR _)

set_option compiler.extract_closed false in
/-- The accurate path of body `B`, as the cold C function `erf_accurate_in`. -/
def accNCall {Γ : List Ty} (B : Exp [.f64] .u64) (x : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.f64]) (params := ["x"]) "erf_accurate_in" .cold B (.tcons x .tnil)

/-! ## The program -/

/-- The ends of `±(1 - 2^-54, 1)`: the cell `0x7fdfffffffffffff` (`Mathri.Erf.nOne`), from the
sign word `v# 0`. -/
def bigEndsIR {Γ : List Ty} : Exp (.u64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "n" (.word (BitVec.ofNat 64 nOneW)) (.let_ "sg" (v# 1) cellInIR)

/-- The program, on the kernel `K` (in the context `[ax, ux, x]`), the accurate path `B` and the
bounds `zE`, `Ks` of Ziv's test. -/
def erf64InG (K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (B : Exp [.f64] .u64)
    (zE : List (BitVec 64)) (Ks : ℕ) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "Bounds lo, hi with erf(x) between them. ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wBig64)))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
        (.note (.rem "0 < |x| < 2^-30: the ends of the cell found by the accurate path; x = 0: [x, x]") <|
        (.ite (.eq (v# 0) (.word 0#64)) (.tcons (v# 2) (.tcons (v# 2) .tnil))
          -- n: [n, ax, ux, x]; sg: [sg, n, ax, ux, x]
          (.let_ "n" (accNCall B (v# 2)) (.let_ "sg" (.and (v# 2)
            (.word 0x8000000000000000#64)) cellInIR))))
        -- Ziv's bound: [l, s, ax, ux, x]; ek: [ek, l, s, …]; ec: [ec, ek, l, s, …];
        -- e: [e, ec, ek, l, s, ax, ux, x]
        (.note (.rem "2^-30 <= |x| < 95/16: erf(x) = s + l from the kernel of erf_p0.") <|
        (.unpack (names := ["s", "l"]) K <|
          .note (.rem "e = error bound of s + l (as in Ziv's test of erf_cr): |x|*Ks below 1/16, else from\nthe table of the cell.") <|
          .let_ "ek" (.mul64 (.ofBits64 (v# 2)) (.f64 Ks)) <|
          .let_ "ec" (.let_ "ax" (v# 3) (.ofBits64 (.table "" zE e64IdxIR))) <|
          .let_ "e" (.ite (.ult (v# 4) (.word (BitVec.ofNat 64 wSmall64))) (v# 1) (v# 0)) <|
          -- y: [y, e, ec, ek, l, s, ax, ux, x]; d: [d, y, e, ec, ek, l, s, ax, ux, x]
          .note (.rem "y = s + l, and d = (s - y) + l is its error.") <|
          .let_ "y" (.add64 (v# 4) (v# 3)) <|
          .let_ "d" (.add64 (.sub64 (v# 5) (v# 0)) (v# 4)) <|
          .note (.rem "If |d| > e, the sign of d is certain: the ends are y and its neighbour toward erf(x).\nElse take the accurate path.") <|
          .ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
              (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
            -- the ends: [yc, d, y, …], then [bd, yc, d, …]
            (.let_ "yc" (v# 1) (.let_ "bd" (.bits64 (v# 1)) endsSIR))
            (.let_ "n" (accNCall B (v# 9))
              (.let_ "sg" (.and (v# 9) (.word 0x8000000000000000#64)) cellInIR)))))
      -- ±(1 - 2^-54, 1): [sg, ax, ux, x]
      (.note (.rem "95/16 <= |x|: [1 - 2^-53, 1] with the sign of x")
        (.let_ "sg" (.and (v# 1) (.word 0x8000000000000000#64)) bigEndsIR)))
    (.note (.rem "+-inf gives [+-1, +-1], NaN gives [NaN, NaN]")
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.tcons (.f64 eOne64) (.tcons (.f64 eOne64) .tnil))
        (.tcons (.f64 eMOne64) (.tcons (.f64 eMOne64) .tnil)))
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (.tcons (v# 0) (.tcons
        (v# 0) .tnil)))))

/-! ## The model -/

/-- The ends of the cell `n` from the sign word `sg`. -/
def cellEndsF (sg n : BitVec 64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.ofNatBits (cellInW sg n).1.toNat,
    ExecFloat.Binary.ofNatBits (cellInW sg n).2.toNat)

/-- The cell word the accurate path returns. -/
noncomputable def eaNR (x : Binary64) : BitVec 64 :=
  eaNBody.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- A pair as the tuple the program returns. -/
def trip (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

/-- The program in round-to-nearest, on the kernel `kp` and the cell word `nacc`, as a tuple. -/
noncomputable def erfInMT (kp : Binary64 → Binary64 × Binary64) (nacc : Binary64 → BitVec 64)
    (zE : List (BitVec 64)) (Ks : ℕ) (x : Binary64) : Binary64 × Binary64 × Unit :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  let sg := ux &&& 0x8000000000000000#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax.toNat < wBig64 then
      if ax.toNat < wTiny64 then (if ax = 0#64 then (x, x, ()) else trip (cellEndsF sg (nacc x)))
      else
        let y := add64M .nearest (kp x).1 (kp x).2
        let d := add64M .nearest (sub64M .nearest (kp x).1 y) (kp x).2
        if (bits64 (ecrE zE Ks .nearest x) &&& 0x7fffffffffffffff#64).toNat <
            (bits64 d &&& 0x7fffffffffffffff#64).toNat then trip (endsSF y (bits64 d))
        else trip (cellEndsF sg (nacc x))
    else trip (cellEndsF sg (BitVec.ofNat 64 nOneW))
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then (f64w eOne64, f64w eOne64, ())
      else (f64w eMOne64, f64w eMOne64, ()))
  else (f64w eNaN64, f64w eNaN64, ())

/-- The program in round-to-nearest, on the kernel `kp` and the cell word `nacc`. -/
noncomputable def erfInMG (kp : Binary64 → Binary64 × Binary64) (nacc : Binary64 → BitVec 64)
    (zE : List (BitVec 64)) (Ks : ℕ) (x : Binary64) : Binary64 × Binary64 :=
  ((erfInMT kp nacc zE Ks x).1, (erfInMT kp nacc zE Ks x).2.1)

/-! ## The program computes the model -/

theorem endsSIR_evalM {Γ : List Ty} (pool : Nat → Binary32) (c : Binary64) (e : BitVec 64)
    (ρ : Env Γ) :
    endsSIR.evalM .nearest pool (.cons e (.cons c ρ)) =
      ((endsSF c e).1, (endsSF c e).2, ()) := by
  simp only [endsSIR, endsSF, Exp.evalM, Env.get]

theorem erfInG_evalM (K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (B : Exp [.f64] .u64)
    (zE : List (BitVec 64)) (Ks : ℕ) (kp : Binary64 → Binary64 × Binary64)
    (nacc : Binary64 → BitVec 64)
    (hK : ∀ x, K.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((kp x).1, (kp x).2, ()))
    (hB : ∀ x, B.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = nacc x)
    (x : Binary64) :
    (erf64InG K B zE Ks).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil) =
      erfInMT kp nacc zE Ks x := by
  unfold erf64InG erfInMT trip accNCall ecrE e64IdxIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, hK, hB,
    cellInIR_evalM, endsSIR_evalM,
    BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (BitVec.ofNat 64 wBig64).toNat = wBig64 from rfl,
    show (BitVec.ofNat 64 wSmall64).toNat = wSmall64 from rfl,
    show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl, eNaN64]
  unfold bits64 f64w eOne64 eMOne64
  rfl

private theorem nBody_shape (m : Mode) (pool : Nat → Binary32) (S Cc : Exp [.u64, .f64] .u64)
    (x : Binary64) :
    (.note (.rem "Accurate path: the number n of the cell of the 54-bit grid holding |erf(x)|.") <|
    Exp.let_ "ux" (.bits64 (v# 0)) <|
      .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word (BitVec.ofNat 64 wSmall64)))
        S Cc : Exp [.f64] .u64).evalM m pool (.cons x .nil) =
    if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall64 then
      S.evalM m pool (.cons (bits64 x) (.cons x .nil))
    else Cc.evalM m pool (.cons (bits64 x) (.cons x .nil)) := by
  simp only [Exp.evalM, Env.get, decide_eq_true_eq,
    show (BitVec.ofNat 64 wSmall64).toNat = wSmall64 from rfl]

/-- The accurate path's body computes the cell word, below `95/16`. -/
theorem eaNBody_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    eaNBody.evalM m pool (.cons x .nil) = ow (eaN AccData.D (bits64 x).toNat) := by
  unfold eaNBody
  rw [nBody_shape]
  exact n_evalM m pool x h

/-- The cell word the accurate path returns, below `95/16`. -/
theorem eaNR_eq (x : Binary64) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    eaNR x = ow (eaN AccData.D (bits64 x).toNat) :=
  eaNBody_evalM .nearest _ x h

/-- `mathri_erf_in` on the kernel `K` and the bounds `zE`, `Ks`. -/
def erf64InFn (K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (zE : List (BitVec 64)) (Ks : ℕ)
    (name : String) : Fn1DI :=
  ⟨name, erf64InG K eaNBody zE Ks⟩

/-- The program on the kernel `K` computes `erfInMG` on the kernel `kp`. -/
theorem erfInFn_run {K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {kp : Binary64 → Binary64 × Binary64}
    (hK : ∀ x, K.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((kp x).1, (kp x).2, ()))
    (zE : List (BitVec 64)) (Ks : ℕ) (name : String) (x : Binary64) :
    (erf64InFn K zE Ks name).run x = erfInMG kp eaNR zE Ks x := by
  rw [← Fn1DI.runM_nearest]
  unfold Fn1DI.runM erf64InFn
  simp only
  rw [erfInG_evalM K eaNBody zE Ks kp eaNR hK (fun x => rfl) x]
  rfl

end Mathri.Erf
