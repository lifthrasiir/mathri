/-
The binary64 `tanpi` with FMA on the kernel of `Mathri.Pi.F64.AnyMode.TauKernel`, in the caller's rounding mode and for
every finite `x`, as MathriIR programs and their Lean models:

* `tanpiTauFn` ends with `Mathri.F64.fixDD`, faithful: the directed modes of `_p0` and `_p2` (`Mathri.AltMode64`);
* `tanpiTauLowFn` is the rough quotient, within `2^12` ulp: those of `_p19`;
* `tanpiTauCRFn` rounds in the mode: those of `_cr` (`Mathri.AltDir64`). Where its rounding test does not decide, it takes
  the accurate path of `_in` (`Mathri.Pi.accSCallTP`), which truncates in integer arithmetic, and rounds that value times
  `1 + 2^-200` in the mode. NaN is left for the poles and a few tiny arguments.

`|x| ≥ 2^27` is first reduced exactly mod 2 (`Mathri.Pi.piArg`). Below `2^-60` and from `2^53` on, the faithful programs
return a product or a zero (`Mathri.Pi.piNfOddEnds`). There the rounded one takes `π·x` with the low part of `π` a little
too small and a little too large (`tauEnd`): where both round alike, that is the result. Below `2^-901` it rounds
`π·(x·2^560)` and scales it back (`tauTinyR`).
-/
module

public import Mathri.Pi.F64.AnyMode.TauKernel
public import Mathri.Pi.F64.AnyMode.NoFma.In
import all Mathri.Pi.F64.AnyMode.NoFma.Fn
import all Mathri.Pi.F64.AnyMode.NoFma.In
import Mathri.IR.LinMode
import all Mathri.Pi.F64.AnyMode.Fn

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

/-! ## The pieces -/

/-- `tauArg`, on `[x]`. -/
def tauArgIR : Exp [.f64] (.tup [.u32, .f64, .f64, .f64]) :=
  .note (.rem "Reduction, in any rounding mode: x = k/128 + r. s = x*128 + 1.5*2^36 keeps 16 bits \
      below the integer part; k rounds it to nearest on its word b.") <|
    .let_ "s" (.fma64 (v# 0) (.f64 wAn128) (.f64 wSh36))
  (.let_ "b" (.iadd (.bits64 (v# 0)) (.word (0x8000#64)))
  (.let_ "kf" (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64)))) (.f64 wSh36))
  (.note (.rem "r = r0 + rlo, and pi*r = rh + rl.") <|
    .let_ "r0" (.fma64 (v# 0) (.f64 wAnN128th) (v# 3))
  (.let_ "t" (.fma64 (v# 1) (.f64 wAn128th) (v# 0))
  (.let_ "rlo" (.sub64 (v# 5) (v# 0))
  (.let_ "rh" (.mul64 (v# 2) (.f64 wAnPIh))
  (.let_ "e" (.fma64 (v# 3) (.f64 wAnPIh) (.neg64 (v# 0)))
  (.let_ "g" (.fma64 (v# 4) (.f64 wAnPIl) (v# 0))
  (.let_ "rl" (.fma64 (v# 3) (.f64 wAnPIh) (v# 0))
    (.tcons (.trunc (.shr (v# 8) 16)) (.tcons (v# 6) (.tcons (v# 3) (.tcons (v# 0) .tnil)))))))))))))

theorem tauArgIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    tauArgIR.evalM m pool (.cons x .nil) =
      ((tauArg m x).1, (tauArg m x).2.1, (tauArg m x).2.2.1, (tauArg m x).2.2.2, ()) := by
  simp only [tauArgIR, Exp.evalM, Env.get, tauArg, piS, piR0, piRlo, piRh, piRl, near36K, near36B, maM, peM,
    ite_true]

/-- `tauKerM`, on `[rl, rh, r0, i]`. -/
def tauKerMIR (ws : List (BitVec 64)) : Exp [.f64, .f64, .f64, .u32] (.tup [.f64, .f64]) :=
  .note (.rem "The rows of i: s0 + s1 = sin(i*pi/128) and c0 + c1 = cos(i*pi/128).") <|
  .let_ "j" (.shl (v# 3) 2) <|
  .let_ "s0" (.ofBits64 (.table "" ws (v# 0))) <|
  .let_ "s1" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word 1#32)))) <|
  .let_ "c0" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word 2#32)))) <|
  .let_ "c1" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word 3#32)))) <|
  .note (.rem "\nra is near tan(r), for the reduced argument r = rh + rl = pi*r0.") <|
  .let_ "s" (.mul64 (v# 7) (v# 7)) <|
  .let_ "w" (.mul64 (v# 7) (v# 0)) <|
  .let_ "ra" (.fma64 (v# 0) (.fma64 (v# 1) (.f64 wtE1) (.f64 wtE0)) (v# 8)) <|
  .note (.rem "\ntan = (s + c*tan(r))/(c - s*tan(r)): the quotient q of the leading parts, by the") <|
  .note (.rem "reciprocal inv of the denominator cA.") <|
  .note (.rem "The barrier keeps the compiler from negating the product ns0*rh after its rounding.") <|
  .let_ "ns0" (.opq64 (.neg64 (v# 6))) <|
  .let_ "cA" (.fma64 (v# 0) (v# 1) (v# 5)) <|
  .let_ "inv" (.div64 (.f64 wtOne) (v# 0)) <|
  .let_ "q" (.mul64 (.fma64 (v# 7) (v# 3) (v# 9)) (v# 0)) <|
  .note (.rem "\nThe correction: the numerator less q times the denominator, both as double-doubles,") <|
  .note (.rem "times inv; rh + tl is tan(r).") <|
  .let_ "tl" (.fma64 (v# 5) (.fma64 (v# 6) (.fma64 (v# 6) (.fma64 (v# 6) (.f64 wtE3) (.f64 wtE2)) (.f64 wtE1))
    (.f64 wtE0)) (v# 12)) <|
  .let_ "ns1" (.neg64 (v# 10)) <|
  .note (.rem "\ns + c*tan(r) as h + l: u + up is the leading product, exactly, and h + hp the leading") <|
  .note (.rem "sum (hp is rounded outside round-to-nearest); the rest goes to l.") <|
  .let_ "u" (.mul64 (v# 10) (v# 15)) <|
  .let_ "up" (.fma64 (v# 11) (v# 16) (.neg64 (v# 0))) <|
  .let_ "h" (.add64 (v# 14) (v# 1)) <|
  .let_ "hp" (.add64 (.sub64 (v# 15) (v# 0)) (v# 2)) <|
  .let_ "l" (.fma64 (v# 14) (v# 5) (.add64 (.add64 (v# 0) (v# 15)) (.fma64 (v# 13) (v# 19) (v# 2)))) <|
  .note (.rem "\nc - s*tan(r) in the same way.") <|
  .let_ "u" (.mul64 (v# 10) (v# 20)) <|
  .let_ "up" (.fma64 (v# 11) (v# 21) (.neg64 (v# 0))) <|
  .let_ "h" (.add64 (v# 17) (v# 1)) <|
  .let_ "hp" (.add64 (.sub64 (v# 18) (v# 0)) (v# 2)) <|
  .let_ "l" (.fma64 (v# 14) (v# 10) (.add64 (.add64 (v# 0) (v# 18)) (.fma64 (v# 9) (v# 24) (v# 2)))) <|
  .let_ "nq" (.neg64 (v# 12)) <|
  .tcons (v# 13) (.tcons (.mul64 (.add64 (.fma64 (v# 0) (v# 3) (v# 8)) (.fma64 (v# 0) (v# 1) (v# 6))) (v# 14)) .tnil)

theorem tauKerMIR_evalM (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (i : BitVec 32)
    (r0 rh rl : Binary64) : (tauKerMIR ws).evalM m pool (.cons rl (.cons rh (.cons r0 (.cons i .nil)))) =
      ((tauKerM ws m i r0 rh rl).1, (tauKerM ws m i r0 rh rl).2, ()) := by
  simp only [tauKerMIR, Exp.evalM, Env.get, tauKerM, tauQM, tauSCM, tauRaM, tauSideM, tauPolyM, tauLowM, rowW,
    BitVec.add_zero]

/-- `tauKerLowM`, on `[rh, r0, i]`. -/
def tauLowMIR (ws : List (BitVec 64)) : Exp [.f64, .f64, .u32] .f64 :=
  .note (.rem "The row of i: s0 near sin(i*pi/128) and c0 near cos(i*pi/128).") <|
  .let_ "j" (.shl (v# 2) 2) <|
  .let_ "s0" (.ofBits64 (.table "" ws (v# 0))) <|
  .let_ "c0" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word 2#32)))) <|
  .note (.rem "\nra is near tan(r), for the reduced argument r near rh; then tan = (s + c*tan(r))/(c - s*tan(r)).") <|
  .let_ "s" (.mul64 (v# 4) (v# 4)) <|
  .let_ "w" (.mul64 (v# 4) (v# 0)) <|
  .let_ "ra" (.fma64 (v# 0) (.fma64 (v# 1) (.f64 wtE1) (.f64 wtE0)) (v# 5)) <|
  .div64 (.fma64 (v# 3) (v# 0) (v# 4)) (.fma64 (.neg64 (v# 4)) (v# 0) (v# 3))

theorem tauLowMIR_evalM (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (i : BitVec 32)
    (r0 rh : Binary64) : (tauLowMIR ws).evalM m pool (.cons rh (.cons r0 (.cons i .nil))) =
      tauKerLowM ws m i r0 rh := by
  simp only [tauLowMIR, Exp.evalM, Env.get, tauKerLowM, tauSCM, tauRaM, tauLowM, rowW, BitVec.add_zero]

/-- `tauArg` of `x` by a call, then `body` on `[rl, rh, r0, k, …]`. -/
def tauArgCall {Γ : List Ty} {t : Ty} (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: .u32 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.u32, .f64, .f64, .f64]) (names := ["k", "r0", "rh", "rl"])
    (.call (ps := [.f64]) (params := ["x"]) "pi64_any_arg" .hot tauArgIR (.tcons x .tnil)) body

theorem tauArgCall_evalM {Γ : List Ty} {t : Ty} (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: .u32 :: Γ) t) (m : Mode) (pool : Nat → Binary32)
    (ρ : Env Γ) : (tauArgCall x body).evalM m pool ρ =
      body.evalM m pool (.cons (tauArg m (x.evalM m pool ρ)).2.2.2
        (.cons (tauArg m (x.evalM m pool ρ)).2.2.1 (.cons (tauArg m (x.evalM m pool ρ)).2.1
          (.cons (tauArg m (x.evalM m pool ρ)).1 ρ)))) :=
  congrArg (fun p : BitVec 32 × Binary64 × Binary64 × Binary64 × Unit =>
      body.evalM m pool (.cons p.2.2.2.1 (.cons p.2.2.1 (.cons p.2.1 (.cons p.1 ρ)))))
    (tauArgIR_evalM m pool (x.evalM m pool ρ))

/-- `tauKerM` by a call, then `body` on `[p, q, …]`. -/
def tauKerCall {Γ : List Ty} {t : Ty} (ws : List (BitVec 64)) (i : Exp Γ .u32) (r0 rh rl : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["q", "p"])
    (.call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "r0", "rh", "rl"]) "pi64_any_tan" .hot
      (tauKerMIR ws) (.tcons i (.tcons r0 (.tcons rh (.tcons rl .tnil))))) body

theorem tauKerCall_evalM {Γ : List Ty} {t : Ty} (ws : List (BitVec 64)) (i : Exp Γ .u32)
    (r0 rh rl : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) (m : Mode) (pool : Nat → Binary32)
    (ρ : Env Γ) : (tauKerCall ws i r0 rh rl body).evalM m pool ρ =
      body.evalM m pool (.cons (tauKerM ws m (i.evalM m pool ρ) (r0.evalM m pool ρ)
          (rh.evalM m pool ρ) (rl.evalM m pool ρ)).2
        (.cons (tauKerM ws m (i.evalM m pool ρ) (r0.evalM m pool ρ) (rh.evalM m pool ρ)
          (rl.evalM m pool ρ)).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (tauKerMIR_evalM ws m pool (i.evalM m pool ρ) (r0.evalM m pool ρ) (rh.evalM m pool ρ)
      (rl.evalM m pool ρ))

/-- `tauKerLowM` by a call. -/
def tauLowCall {Γ : List Ty} (ws : List (BitVec 64)) (i : Exp Γ .u32) (r0 rh : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.u32, .f64, .f64]) (params := ["i", "r0", "rh"]) "pi64_any_tan_low" .hot
    (tauLowMIR ws) (.tcons i (.tcons r0 (.tcons rh .tnil)))

theorem tauLowCall_evalM {Γ : List Ty} (ws : List (BitVec 64)) (i : Exp Γ .u32) (r0 rh : Exp Γ .f64)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) : (tauLowCall ws i r0 rh).evalM m pool ρ =
      tauKerLowM ws m (i.evalM m pool ρ) (r0.evalM m pool ρ) (rh.evalM m pool ρ) :=
  tauLowMIR_evalM ws m pool (i.evalM m pool ρ) (r0.evalM m pool ρ) (rh.evalM m pool ρ)

/-! ## The models -/

/-- A kernel in the shell of the faithful programs. -/
noncomputable def tauShell (G : Mode → BitVec 32 → Binary64 → Binary64 → Binary64 → Binary64) (m : Mode)
    (x : Binary64) : Binary64 :=
  if ¬alt64Cond wPiNfAll x then
    ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat
  else if alt64Cond wAnPiTiny x then piNfSmall m x
  else if piExW (tauArg m (piArg m x)).2.1 (tauArg m (piArg m x)).1 63#32 0#32 = 0#64 then
    ExecFloat.Binary.ofNatBits (piTanW x (tauArg m (piArg m x)).1).toNat
  else G m (tauArg m (piArg m x)).1 (tauArg m (piArg m x)).2.1 (tauArg m (piArg m x)).2.2.1
    (tauArg m (piArg m x)).2.2.2

/-- The faithful `tan(πx)`. -/
noncomputable def tanpiTauF (ws : List (BitVec 64)) : Mode → Binary64 → Binary64 :=
  tauShell fun m i r0 rh rl => fixDD m (tauKerM ws m i r0 rh rl).1 (tauKerM ws m i r0 rh rl).2

/-- The rough `tan(πx)`. -/
noncomputable def tanpiTauLowF (ws : List (BitVec 64)) : Mode → Binary64 → Binary64 :=
  tauShell fun m i r0 rh _ => tauKerLowM ws m i r0 rh

/-- The error bound of the rounding test: `144·2^-69`. -/
def wTauE : Nat := 0x3c12000000000000

/-- The low part of `π·X`. -/
noncomputable def tauTinyL (m : Mode) (X : Binary64) : Binary64 :=
  ExecFloat.Binary.fma X (ExecFloat.Binary.ofNatBits wAnPIl)
    (ExecFloat.Binary.fma X (ExecFloat.Binary.ofNatBits wAnPIh) (-piTinyH m X) m) m

/-- `tan(πx)` rounded in the mode or NaN, for a tiny `x`. -/
noncomputable def tauTinyR (m : Mode) (w : Nat) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (zivDDN m (ExecFloat.Binary.ofNatBits w) (piTinyH m (piUp m x))
    (tauTinyL m (piUp m x))) (ExecFloat.Binary.ofNatBits wPiNfDown) m

/-- `2^-200`. -/
def wTauNudge : Nat := 0x3370000000000000

/-- `h + l` rounded in the mode, by the accurate path where the test does not decide. -/
noncomputable def tauOut (m : Mode) (x h l : Binary64) : Binary64 :=
  if zivEq m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wTauE) m) h l then
    lbDD m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wTauE) m) h l
  else ExecFloat.Binary.fma (piNfSlowV .tan x (ubDD m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wTauE) m) h l))
    (ExecFloat.Binary.ofNatBits wTauNudge)
    (piNfSlowV .tan x (ubDD m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wTauE) m) h l)) m

/-- The low part of `π` less `2^-97`. -/
def wTauLo : Nat := 0x3ca1a62633145b07

/-- The low part of `π` plus `2^-97`. -/
def wTauHi : Nat := 0x3ca1a62633145d07

/-- `2^-901`: the scaled product below. -/
def wTauScaled : BitVec 64 := 0x07a0000000000000#64

/-- `a·(π_h + l)` rounded in the mode. -/
noncomputable def tauProd (m : Mode) (w : Nat) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.fma a (ExecFloat.Binary.ofNatBits wAnPIh) (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits w) m) m

/-- `πa` rounded in the mode, or NaN. -/
noncomputable def tauEnd (m : Mode) (a : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd m wTauLo a)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd m wTauHi a)) then tauProd m wTauLo a
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `x` where it is tiny, else a zero with its sign. -/
def tauEndArg (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if alt64Cond wAnPiTiny x then BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
    else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat

/-- `tan(πx)` rounded in the mode, or NaN. -/
noncomputable def tanpiTauCR (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if ¬alt64Cond wAnPiTiny x ∧ alt64Cond wPiNfAll x then
    if piExW (tauArg m (piArg m x)).2.1 (tauArg m (piArg m x)).1 31#32 0#32 = 0#64 then
      ExecFloat.Binary.ofNatBits (piNfTanCW x (tauArg m (piArg m x)).1).toNat
    else tauOut m x
      (tauKerM ws m (tauArg m (piArg m x)).1 (tauArg m (piArg m x)).2.1 (tauArg m (piArg m x)).2.2.1
        (tauArg m (piArg m x)).2.2.2).1
      (tauKerM ws m (tauArg m (piArg m x)).1 (tauArg m (piArg m x)).2.1 (tauArg m (piArg m x)).2.2.1
        (tauArg m (piArg m x)).2.2.2).2
  else if alt64Cond wTauScaled x then tauTinyR m wTauE x
  else tauEnd m (tauEndArg x)

/-! ## The programs -/

/-- The main range: `ex` at the multiples of `1/2` (`mask` 63) or `1/4` (31), else `g`, on `[rl, rh, r0, k, y, x]`. -/
def tauMid (mask : BitVec 32) (ex g : Exp [.f64, .f64, .f64, .u32, .f64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "y" (piArgIR (v# 0)) <|
  tauArgCall (v# 0) (.ite (piExIR (v# 2) (v# 3) mask 0#32) ex g)

/-- The faithful `tanpi`. -/
def tanpiTauFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piNfRange wAnPiTiny
    (tauMid 63#32 (piTanIR (v# 5) (v# 3)) (tauKerCall ws (v# 3) (v# 2) (v# 1) (v# 0) fixDDIR)) piNfOddEnds⟩

/-- The rough `tanpi`. -/
def tanpiTauLowFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piNfRange wAnPiTiny
    (tauMid 63#32 (piTanIR (v# 5) (v# 3)) (tauLowCall ws (v# 3) (v# 2) (v# 1))) piNfOddEnds⟩

/-- The ends of the rounded `tanpi`: a product, or a zero with the sign of `x`. -/
def tauCREnds (w : Nat) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (v# 0) (.word wTauScaled)) false)
    (.note (.rem "Below 2^-901 take pi*X for X = x*2^560, and scale the rounded value back.") <|
    .let_ "X" (.mul64 (v# 2) (.f64 wPiNfUp)) <|
    .let_ "th" (.mul64 (v# 0) (.f64 wAnPIh)) <|
    .let_ "tl" (.fma64 (v# 1) (.f64 wAnPIl) (.fma64 (v# 1) (.f64 wAnPIh) (.neg64 (v# 0)))) <|
    .let_ "z" (zivDDNIR w) <|
    .mul64 (v# 0) (.f64 wPiNfDown))
    (.note (.rem "Below 2^-60, tan(pi*x) rounds as pi*x: lb and ub are the products by a little less and a little \
        more than pi, each rounded once. From 2^53 on x is an even integer: a zero with its sign.") <|
    .let_ "a" (.ofBits64 (.ite (.ult (v# 0) (.word wAnPiTiny)) (v# 1)
      (.and (v# 1) (.word 0x8000000000000000#64)))) <|
    .let_ "lb" (.fma64 (v# 0) (.f64 wAnPIh) (.mul64 (v# 0) (.f64 wTauLo))) <|
    .let_ "ub" (.fma64 (v# 1) (.f64 wAnPIh) (.mul64 (v# 1) (.f64 wTauHi))) <|
    .ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- `tauOut`, on `[p, q, rl, rh, r0, k, y, x]`. -/
def tauOutIR : Exp [.f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64] .f64 :=
  .note (.rem "Rounding test: lb and ub are q + p moved down and up by more than its error. If they \
      agree, that is the result.") <|
  .let_ "w" (.mul64 (v# 1) (.f64 wTauE)) <|
  .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0))) <|
  .let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1))) <|
  .ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
    (.note (.rem "Otherwise truncate in integers, from a double near the value: z. The value is strictly between z \
        and the next double away from zero, and so is z + z*2^-200, which rounds like it in a directed mode.") <|
    .let_ "ux" (.bits64 (v# 10)) <|
    .let_ "hb" (.bits64 (v# 1)) <|
    .let_ "z" (accSCallTP _) <|
    .fma64 (v# 0) (.f64 wTauNudge) (v# 0))

/-- The rounded `tanpi`. -/
def tanpiTauCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piNfRange wAnPiTiny
    (tauMid 31#32 (piNfTanCIR (v# 5) (v# 3)) (tauKerCall ws (v# 3) (v# 2) (v# 1) (v# 0) tauOutIR))
    (tauCREnds wTauE)⟩

/-! ## The programs compute the models -/

private theorem tauMid_evalM (mask : BitVec 32) (ex g : Exp [.f64, .f64, .f64, .u32, .f64, .f64] .f64) (m : Mode)
    (pool : Nat → Binary32) (x : Binary64) : (tauMid mask ex g).evalM m pool (.cons x .nil) =
      (let a := tauArg m (piArg m x)
       let ρ : Env [.f64, .f64, .f64, .u32, .f64, .f64] :=
        .cons a.2.2.2 (.cons a.2.2.1 (.cons a.2.1 (.cons a.1 (.cons (piArg m x) (.cons x .nil)))))
       if piExW a.2.1 a.1 mask 0#32 = 0#64 then ex.evalM m pool ρ else g.evalM m pool ρ) := by
  simp only [tauMid, Exp.evalM, Env.get, tauArgCall_evalM, piArgIR_evalM, piNfExIR_evalM, pnf_dite]

private theorem tauSmall_lt {x : Binary64} (h : alt64Cond wAnPiTiny x) : alt64Cond wPiNfAll x :=
  lt_trans h (show wAnPiTiny.toNat < wPiNfAll.toNat by decide +kernel)

/-- The shell of the faithful programs. -/
private theorem tauShell_evalM {g : Exp [.f64, .f64, .f64, .u32, .f64, .f64] .f64}
    {G : Mode → BitVec 32 → Binary64 → Binary64 → Binary64 → Binary64} (m : Mode) (pool : Nat → Binary32)
    (hg : ∀ (rl rh r0 y x : Binary64) (k : BitVec 32),
      g.evalM m pool (.cons rl (.cons rh (.cons r0 (.cons k (.cons y (.cons x .nil)))))) = G m k r0 rh rl)
    (x : Binary64) :
    (piNfRange wAnPiTiny (tauMid 63#32 (piTanIR (v# 5) (v# 3)) g) piNfOddEnds).evalM m pool (.cons x .nil) =
      tauShell G m x := by
  unfold tauShell
  rw [piNfRange_evalM _ (by decide +kernel), piNfOddEnds_evalM, tauMid_evalM]
  by_cases h : alt64Cond wAnPiTiny x
  · simp only [h, tauSmall_lt h, not_true_eq_false, false_and, ite_false, ite_true]
  by_cases big : alt64Cond wPiNfAll x
  · simp only [h, big, not_true_eq_false, not_false_eq_true, and_self, ite_true, ite_false, hg, piNfTanIR0, Env.get,
      Exp.evalM]
  · simp only [h, big, not_false_eq_true, and_false, ite_false, ite_true]

theorem tanpiTauFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanpiTauFn ws name).runM m x = tanpiTauF ws m x :=
  tauShell_evalM m _ (fun rl rh r0 y x k => by rw [tauKerCall_evalM, fixDDIR_evalM]; rfl) x

theorem tanpiTauLowFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanpiTauLowFn ws name).runM m x = tanpiTauLowF ws m x :=
  tauShell_evalM m _ (fun rl rh r0 y x k => by rw [tauLowCall_evalM]; rfl) x

private theorem tauCREnds_evalM (w : Nat) (m : Mode) (x : Binary64) :
    (tauCREnds w).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if alt64Cond wTauScaled x then tauTinyR m w x else tauEnd m (tauEndArg x) := by
  have e : ∀ b : BitVec 64, decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat < b.toNat) = decide (alt64Cond b x) := fun b => rfl
  simp only [tauCREnds, Exp.evalM, Env.get, zivDDNIR_evalM, e, decide_eq_true_eq, tauTinyR, tauTinyL, piTinyH, piUp,
    tauEnd, tauEndArg, tauProd]
  rfl

private theorem tauAcc_evalM {Γ : List Ty} (m : Mode) (x u : Binary64) (ρ : Env Γ) :
    (accSCallTP Γ).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u))
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) ρ)) = piNfSlowV .tan x u := by
  have h : (accSCallTP Γ).noRnd = true := by
    have tn : (accSIRTP [.u64, .u64]).noRnd = true :=
      Lin.compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _
    simp only [accSCallTP, Exp.noRnd, Bool.and_true]
    exact tn
  rw [Exp.evalM_of_noRnd m _ _ h]
  exact accSCallTP_top _ _ _ _

private theorem tauOutIR_evalM (m : Mode) (p q rl rh r0 y x : Binary64) (k : BitVec 32) :
    tauOutIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons p (.cons q (.cons rl (.cons rh (.cons r0 (.cons k (.cons y (.cons x .nil)))))))) = tauOut m x q p := by
  simp only [tauOutIR, Exp.evalM, Env.get, tauAcc_evalM, decide_eq_true_eq]
  rfl

theorem tanpiTauCRFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanpiTauCRFn ws name).runM m x = tanpiTauCR ws m x := by
  unfold tanpiTauCRFn Fn1D.runM tanpiTauCR
  rw [piNfRange_evalM _ (by decide +kernel), tauCREnds_evalM, tauMid_evalM]
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  simp only [piNfTanCIR_evalM, tauKerCall_evalM, Env.get, Exp.evalM]
  split_ifs
  · rfl
  · exact tauOutIR_evalM ..

end Mathri.Pi
