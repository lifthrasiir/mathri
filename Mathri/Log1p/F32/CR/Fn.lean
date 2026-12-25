/-
The binary32 `log1p` with one polynomial that is correctly rounded in every rounding mode
(CellPoly), as a MathriIR program and its Lean model in the mode `m` (`log1pfCRM`). On the word
`ux` of `x` and `ax`, that of `|x|`, in binary64, every operation rounding in `m`:

    (ax - 2^-25 < 2^128 - 2^-25) ∧ (ux < -1):   (single unified fast-path guard)
      z  = 1 + (double)x
      uz = bits(z),  ur = uz + 2^44
      r  = (m - tj)·IT[j],   kd = cvt(ur >> 52) - 1023
      s  = r + r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·c6)   (degree-6 minimax Estrin on [-1/256, 1/256])
      y  = (kd·L2H + LH[j]) + ((kd·L2L + LL[j]) + s)        (signed y ≈ log(1 + x))
      the exceptions around rnd(y)                          (Mathri.Asinh.cpExcS, key ux)
    ax < 2^-25                       rnd(x·(1 ∓ 2^-26))     exact; the sign of x picks ∓
    x = +∞                           +∞
    x = -1                           x / +0 = -∞            divide-by-zero
    otherwise                        NaN                    invalid for a signaling NaN or x < -1

The tables `IT`, `LH`, `LL` and `L2H`, `L2L` are those of `mathri_atanhf_cr` (`atanhfW`). No
division and no `|x| < 2^-13` branch appear on the fast path.
-/
module

public import Mathri.Log1p.F32.FastRed
public import Mathri.Log1p.F32.P0.Fn

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats

/-- `1 - 2^-26`, the factor of the tiny path for `x > 0`. -/
def wTp : Nat := 0x3feffffff8000000

/-- Degree-6 minimax polynomial for `log(1 + r) - r` on `[-1/256, 1/256]`. -/
def wLpC2 : Nat := 0xbfe0000000000000
def wLpC3 : Nat := 0x3fd55555555279e7
def wLpC4 : Nat := 0xbfcffffffff70000
def wLpC5 : Nat := 0x3fc999b0750750a8
def wLpC6 : Nat := 0xbfc5556d5555558a

/-! ## The Lean model -/

section
variable (m : Mode)

/-- `q = r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·c6)`, Estrin's scheme (FMA-free). -/
noncomputable def lpPoly6M (r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  let r4 := mul64M m r2 r2
  mul64M m r2 (add64M m
    (add64M m (add64M m (f64w wLpC2) (mul64M m r (f64w wLpC3)))
      (mul64M m r2 (add64M m (f64w wLpC4) (mul64M m r (f64w wLpC5)))))
    (mul64M m r4 (f64w wLpC6)))

/-- The signed binary64 kernel `y ≈ log(1 + x)` from the word `ux`. -/
noncomputable def lpKerM (W : CPWords) (ux : BitVec 32) : Binary64 :=
  let x : Binary32 := ExecFloat.Binary.ofNatBits ux.toNat
  let uz := lpUz m x
  let ur := lpUr uz
  let r := lpRed m W uz ur
  let kd := lpKd m ur
  let A := add64M m (mul64M m kd (f64w W.wL2H)) (cpTab W.LH ur)
  let a2 := add64M m (mul64M m kd (f64w W.wL2L)) (cpTab W.LL ur)
  let s := add64M m r (lpPoly6M m r)
  add64M m A (add64M m a2 s)

/-- The model of `log1pf`. -/
noncomputable def log1pfCRM (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  let fast :=
    (if (ax - 0x33000000#32).toNat < (0x4c800000#32).toNat then 1#32 else 0#32) &&&
    (if ux.toNat < (0xbf800000#32).toNat then 1#32 else 0#32)
  if fast = 1#32 then
    cpExcS m E (0#32 - (ux >>> 31)) ux (rndM m (lpKerM m W ux))
  else if ax.toNat < (0x33000000#32).toNat then
    rndM m (mul64M m (extM m x)
      (if ux.toNat < (0x80000000#32).toNat then f64w wTp else f64w wTinyAt))
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits 0x7f800000
  else if ux = 0xbf800000#32 then ExecFloat.Binary.div x (ExecFloat.Binary.ofNatBits 0) m
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The MathriIR -/

/-- `lpPoly6M` on `r` in `v# 0`. -/
def lpPoly6IR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Polynomial part of log(1 + r) - r, degree 6, for |r| <= 1/256.") <|
  -- [r2, r, …]
  .let_ "r2" (.mul64 (v# 0) (v# 0))
  -- [r4, r2, r, …]
  (.let_ "r4" (.mul64 (v# 0) (v# 0))
  (.mul64 (v# 1) (.add64
    (.add64 (.add64 (.f64 wLpC2) (.mul64 (v# 2) (.f64 wLpC3)))
      (.mul64 (v# 1) (.add64 (.f64 wLpC4) (.mul64 (v# 2) (.f64 wLpC5)))))
    (.mul64 (v# 0) (.f64 wLpC6)))))

/-- `lpKerM` on `ux` in `v# 0`. -/
def lpKerIR {Γ : List Ty} (W : CPWords) : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "\ny ~ log(1 + x) = kd*log(2) + log(tj) + log(1 + r), in binary64.") <|
  .let_ "x" (.ofBits (v# 0))
    (lpRedPrefixIR W
      -- [kd, r, ur, uz, x, ux, …]
      (.add64
        (.add64 (.mul64 (v# 0) (.f64 W.wL2H))
          (.ofBits64 (.table "" W.LH (.and (.trunc (.shr (v# 2) 45)) (.word 127#32)))))
        (.add64
          (.add64 (.mul64 (v# 0) (.f64 W.wL2L))
            (.ofBits64 (.table "" W.LL (.and (.trunc (.shr (v# 2) 45)) (.word 127#32)))))
          (.add64 (v# 1) (.let_ "r" (v# 1) lpPoly6IR)))))

/-- The MathriIR of `log1pf`. -/
def log1pfCRIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "log(1 + x), correctly rounded in every mode. ux: bits of x, ax: of |x|.") <|
  -- [ux, x]
  .let_ "ux" (.bits (v# 0))
  -- [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  -- [fast, ax, ux, x]
  (.note (.rem "One test for the fast path: 2^-25 <= |x| < inf and x > -1.") <|
   .let_ "fast" (.and
      (.ite (.ult (.isub (v# 0) (.word 0x33000000#32)) (.word 0x4c800000#32)) (.word 1#32) (.word 0#32))
      (.ite (.ult (v# 1) (.word 0xbf800000#32)) (.word 1#32) (.word 0#32)))
  (.ite (.eq (v# 0) (.word 1#32))
    -- [sw, fast, ax, ux, x], then [ux, sw, fast, ax, ux, x]
    (.note (.rem "sw: all ones for negative x, else zero. Round y, with the listed exceptions.") <|
     .let_ "sw" (.isub (.word 0#32) (.shr (v# 2) 31))
      (.let_ "ux" (v# 3) (cpExcSIR H E (.rnd (lpKerIR W)))))
    (.note (.rem "\n|x| < 2^-25: x*(1 - 2^-26) for x > 0, x*(1 + 2^-26) else, rounds correctly.") <|
     .ite (.ult (v# 1) (.word 0x33000000#32))
      (.rnd (.mul64 (.ext (v# 3))
        (.ite (.ult (v# 2) (.word 0x80000000#32)) (.f64 wTp) (.f64 wTinyAt))))
      (.note (.rem "\n+inf, then x = -1 (-inf, divide-by-zero), then NaN: x < -1 or x is a NaN.") <|
       .ite (.eq (v# 2) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 2) (.word 0xbf800000#32))
          (.div (v# 3) (.f32 0))
          (.flag .invalid (v# 3) (.ofBits (.word 0x7fc00000#32)))))))))

/-- The program. -/
def log1pfCRFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, log1pfCRIR W E H⟩

/-! ## The program runs as its model -/

private theorem lpPoly6IR_evalM (m : Mode) {Γ : List Ty} (r : Binary64) (ρ : Env Γ) :
    lpPoly6IR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = lpPoly6M m r := by
  simp only [lpPoly6IR, lpPoly6M, Exp.evalM, Env.get]

theorem lpKerIR_evalM (m : Mode) (W : CPWords) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (lpKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) = lpKerM m W ux := by
  unfold lpKerIR lpKerM
  simp only [Exp.evalM, Env.get, lpRedPrefixIR_evalM, lpPoly6IR_evalM, cpTab]

theorem log1pfCRFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (log1pfCRFn W E H name).runM m x = log1pfCRM m W E x := by
  show (log1pfCRIR W E H).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = _
  unfold log1pfCRIR log1pfCRM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok, lpKerIR_evalM]
  rfl

end Mathri.Log1p
