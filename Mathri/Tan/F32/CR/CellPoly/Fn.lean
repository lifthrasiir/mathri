/-
The binary32 tangent with one polynomial that is correctly rounded in every rounding mode
(CellPoly after RLIBM; docs/cellpoly.md, docs/tanf.md), as a MathriIR program and its Lean model in
the mode `m`. With `a = |x|`, `2a/π = N + W`, `|W| ≤ 65/128 + 2^-56`, and `b = πW/2`:

    tan x = sign(x)·sin b/cos b   (N even),   -sign(x)·cos b/sin b   (N odd)

    ux = bits(x), ax = ux & 0x7fffffff
    ax not finite        → NaN
    ax < 2^-12, x = ±0   → x
    ax < 2^-12           → rnd(x·(1 + 2^-28))
    ax listed in E       → rnd(±z), an exception (`tcpExc`, the sign of x)
    otherwise            → rnd(±y): u from the fast reduction (`tcpRedM`, ax < 2^20) or the
                           Payne–Hanek one (`tcpPHU`), S = u·u, sn = u·Ps(S), c = Pc(S) (Estrin's
                           schemes, `Ps` the polynomial of tools/cellpoly, `Pc` fixed), and
                           y = sn/c (N even) or c/sn (N odd), negated when N + sign(x) is odd

Every operation rounds in the caller's mode, the final conversion included.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Fn
public import Mathri.Tan.F32.CR.CellPoly.Red

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.CellPoly FloatLib.Floats

/-- The words of an instance: the coefficients of `Ps` (`c0 + c1·S + …`, `S = u²`) and the
Payne–Hanek tables of `mathri_sinf_cr`. -/
abbrev TcpWords := ScpWords

/-- The coefficients of `Pc(S) ≈ cos(π√S/2)` (fixed; tools/cellpoly/src/funcs/trig.rs `PC`). -/
def tcpPC : List Nat :=
  [0x3ff0000000000000, 0xbff3bd3cc9be45de, 0x3fd03c1f081b5aa7, 0xbf955d3c7e3c891c,
    0x3f4e1f5068293681, 0xbefa6d1ebdfdf00f, 0x3e9f9cbca48404dd, 0xbe3b240bd1c9e9f0]

/-- `1 + 2^-28`: tanf below `2^-12` returns `rnd(x·(1 + 2^-28))`, exact before the rounding. -/
def wtcpTiny : Nat := 0x3ff0000001000000

/-! ## The model -/

/-- The tail in the mode `m`, from `u`, the word `n` whose bit 0 is the parity of `N`, and the
sign word `s` of `x`. -/
def tcpTailM (m : Mode) (cs : List Nat) (u : Binary64) (n s : BitVec 32) : Binary64 :=
  let S := ExecFloat.Binary.mul u u m
  let sn := ExecFloat.Binary.mul u (scpEstM m S (cs.map fun w => ExecFloat.Binary.ofNatBits w)) m
  let c := scpEstM m S (tcpPC.map fun w => ExecFloat.Binary.ofNatBits w)
  let y := ExecFloat.Binary.div (if n &&& 1#32 = 1#32 then c else sn)
    (if n &&& 1#32 = 1#32 then sn else c) m
  if (n ^^^ s) &&& 1#32 = 1#32 then -y else y

/-- The kernel in the mode `m`, for `2^-12 ≤ |x|` finite. -/
noncomputable def tcpKerM (m : Mode) (W : TcpWords) (x : Binary32) : Binary64 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpBig).toNat then
    tcpTailM m W.cs (tcpRedM m x).1 ((tcpRedM m x).2.setWidth 32) (ux >>> 31)
  else
    tcpTailM m W.cs (tcpPHU m (crPHFM m W.T0 W.T1 W.T2 W.T3 ux)).1
      (tcpPHU m (crPHFM m W.T0 W.T1 W.T2 W.T3 ux)).2 (ux >>> 31)

/-- The exceptions in the mode `m`, by the magnitude's word `ax`: `rnd(±z)` with the sign of `x`
(bit 31 of `ux`) for the `z` listed with `ax`, else `k`. -/
def tcpExc (m : Mode) (E : List (Nat × Nat)) (ax ux : BitVec 32) (k : Binary32) : Binary32 :=
  match cpLook E ax with
  | some z => rndM m (if ux >>> 31 = 1#32 then -f64w (z % 2 ^ 64) else f64w (z % 2 ^ 64))
  | none => k

/-- The whole function in the mode `m`. -/
noncomputable def tcpF (m : Mode) (W : TcpWords) (E : List (Nat × Nat)) (x : Binary32) :
    Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpTiny).toNat then
      if ux &&& 0x7fffffff#32 = 0#32 then x
      else rndM m (ExecFloat.Binary.mul (extM m x) (f64w wtcpTiny) m)
    else tcpExc m E (ux &&& 0x7fffffff#32) ux (rndM m (tcpKerM m W x))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The tail, in the context `[s, n, u, …]`. -/
def tcpTailIR {Γ : List Ty} (cs : List Nat) : Exp (.u32 :: .u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nb = pi*u/2: sn = u*Ps(S) ~ sin(b) and c = Pc(S) ~ cos(b), S = u*u. tan(x) is") <|
  .note (.rem "sn/c when N is even and -c/sn when N is odd, with the sign of x.") <|
  .let_ "S" (.mul64 (v# 2) (v# 2))
  -- [S, s, n, u]
  (.let_ "S2" (.mul64 (v# 0) (v# 0))
  (.let_ "S4" (.mul64 (v# 0) (v# 0))
  -- [S4, S2, S, s, n, u]
  (.let_ "sn" (.mul64 (v# 5) (scpEstIR (.succ (.succ .zero)) (.succ .zero) .zero cs))
  -- [sn, S4, S2, S, s, n, u]
  (.let_ "c" (scpEstIR (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) tcpPC)
  -- [c, sn, S4, S2, S, s, n, u]
  (.note (.rem "Bit 0 of nb is the parity of N: it selects the quotient.") <|
   .let_ "y" (.div64 (.ite (.eq (.and (v# 6) (.word 1#32)) (.word 1#32)) (v# 0) (v# 1))
      (.ite (.eq (.and (v# 6) (.word 1#32)) (.word 1#32)) (v# 1) (v# 0)))
  -- [y, c, sn, S4, S2, S, s, n, u]
  -- both signs, then a select
  (.note (.rem "Negate when exactly one of N odd and x < 0 holds.") <|
   .let_ "ny" (.neg64 (v# 0))
    (.ite (.eq (.and (.xor (v# 8) (v# 7)) (.word 1#32)) (.word 1#32)) (v# 0) (v# 1))))))))

/-- The fast reduction, in the context `[ax, ux, x]`, then the tail. -/
def tcpRedIR (cs : List Nat) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "Fast reduction (|x| < 2^20): 2|x|/pi = N + u, N an integer, |u| <= 65/128. It") <|
  .note (.rem "reduces a2 = 2|x| by 1/pi.") <|
  .let_ "a" (.ext (.abs (v# 2)))
  (.let_ "a2" (.add64 (v# 0) (v# 0))
  -- [a2, a, ax, ux, x]
  (.note (.rem "kf = a2/pi + 1.5*2^30 has 22 fraction bits; n = N + 2^29 rounds them to nearest") <|
   .note (.rem "by integer arithmetic, the same in every rounding mode.") <|
   .let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wcpMK)) (.f64 wC30))
  (.let_ "n" (.shr (.iadd (.and (.bits64 (v# 0)) (.word 0xfffffffffffff#64))
      (.word 0x200000#64)) 22)
  -- [n, kf, a2, a, ax, ux, x]
  (.let_ "k" (.cvt64 (.isub (v# 0) (.word 0x20000000#64)))
  -- [h, n, kf, a2, a, ax, ux, x]
  (.note (.rem "u = a2/pi - N, with 1/pi in three parts.") <|
   .let_ "u" (.add64 (.add64 (.sub64 (.mul64 (v# 3) (.f64 wcpM1)) (v# 0)) (.mul64 (v# 3)
       (.f64 wcpM2)))
    (.mul64 (v# 3) (.f64 wcpM3)))
  -- [u, h, n, kf, a2, a, ax, ux, x]
  (.let_ "nb" (.trunc (v# 2))
  (.let_ "sgn" (.shr (v# 8) 31)
    (tcpTailIR cs))))))))

/-- The Payne–Hanek reduction of `mathri_sinf_cr`, in the context `[ax, ux, x]`, then the tail. -/
def tcpPHIR (W : TcpWords) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "Payne-Hanek reduction of |x| = m*2^(b-150) (|x| >= 2^20): m is the 24-bit") <|
  .note (.rem "significand, b the biased exponent; row b of the tables holds 128 bits of") <|
  .note (.rem "2^(b-23)/pi.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem "F = m * row mod 2^128, limb by limb; F*2^-120 is |x|*128/pi modulo 256.") <|
   .let_ "p3" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "p2" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1))) (.shr (v# 0) 32))
  (.let_ "p1" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2))) (.shr (v# 0) 32))
  (.let_ "p0" (.iadd (.imul (v# 4) (.table "" W.T0 (v# 3))) (.shr (v# 0) 32))
  (.let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32) (.and (v# 4)
      (.word 0xffffffff#64)))
  (.note (.rem "idx = K mod 256 is the top byte of fhi rounded, and t = |x|*128/pi - K, summed") <|
   .note (.rem "from two exact terms with one rounding.") <|
   .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.let_ "t" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19))) (.f64 w2m101)))
  (.let_ "idx" (.trunc (.shr (v# 3) 56))
  -- [idx, t, lb, rem, r, flo, fhi, p0, p1, p2, p3, b, m, ax, ux, x]
  (.note (.rem "\nRescale to the kernel's argument: w = (K + 32) mod 256, u = (w mod 64 - 32 +") <|
   .note (.rem "t)/64, and N has the parity of w >> 6.") <|
   .let_ "w" (.and (.iadd (v# 0) (.word 32#32)) (.word 255#32))
  -- [w, idx, t, …]
  (.let_ "u" (.mul64 (.add64 (.cvt64 (.isub (.zext (.and (v# 0) (.word 63#32))) (.word 32#64)))
      (v# 2))
    (.f64 wcp2m6))
  -- [u, w, idx, t, …, ux, x]
  (.let_ "nb" (.shr (v# 1) 6)
  (.let_ "sgn" (.shr (v# 17) 31)
    (tcpTailIR W.cs)))))))))))))))))

/-- The kernel, in the context `[ax, ux, x]`. -/
def tcpKerIR (W : TcpWords) : Exp [.u32, .u32, .f32] .f64 :=
  .ite (.ult (v# 0) (.word (BitVec.ofNat 32 wcpBig))) (tcpRedIR W.cs) (tcpPHIR W)

/-- The exceptions by a perfect hash on `ax` (`v# 0`), with the sign of `ux` (`v# 1`). -/
def tcpExcIR (H : ExHash) (E : List (Nat × Nat)) (k : Exp [.u32, .u32, .f32] .f32) :
    Exp [.u32, .u32, .f32] .f32 :=
  match E with
  | [] => k
  | _ :: _ =>
    .note (.rem "Exceptions, by a perfect hash on ax: round the listed binary64 value z, with") <|
    .note (.rem "the sign of x.") <|
    .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.let_ "z" (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H)))
        (.let_ "nz" (.neg64 (v# 0))
          (.rnd (.ite (.eq (.shr (v# 3) 31) (.word 1#32)) (v# 0) (v# 1))))) k

/-- The whole program. -/
def tcpIR (W : TcpWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Binary32 tan, correctly rounded in every rounding mode: one polynomial kernel in") <|
  .note (.rem "binary64, then one rounding to binary32.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wcpTiny)))
      (.note (.rem "Below 2^-12: x itself at zero, else rnd(x*(1 + 2^-28)), which is exact") <|
       .note (.rem "before the rounding.") <|
       .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
        (v# 1)
        (.rnd (.mul64 (.ext (v# 1)) (.f64 wtcpTiny))))
      (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
        (tcpExcIR H E (.rnd (tcpKerIR W)))))
    (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))

/-- The program under the name `name`. -/
def tcpFn (W : TcpWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, tcpIR W E H⟩

/-! ## The program is the model -/

theorem tcpTailIR_evalM (m : Mode) {Γ : List Ty} (cs : List Nat) (s n : BitVec 32) (u : Binary64)
    (ρ : Env Γ) :
    (tcpTailIR cs).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons s (.cons n (.cons u ρ))) =
      tcpTailM m cs u n s := by
  simp only [tcpTailIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rw [scpEstIR_evalM m _ _ _ _ rfl rfl, scpEstIR_evalM m _ _ _ _ rfl rfl]
  rfl

private theorem tcpRedIR_evalM (m : Mode) (cs : List Nat) (ax ux : BitVec 32) (x : Binary32) :
    (tcpRedIR cs).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      tcpTailM m cs (tcpRedM m x).1 ((tcpRedM m x).2.setWidth 32) (ux >>> 31) := by
  simp only [tcpRedIR, Exp.evalM, Env.get, tcpTailIR_evalM]
  rfl

private theorem tcpPHIR_evalM (m : Mode) (W : TcpWords) (ax : BitVec 32) (x : Binary32) :
    (tcpPHIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      tcpTailM m W.cs (tcpPHU m (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
        (tcpPHU m (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31) := by
  simp only [tcpPHIR, Exp.evalM, Env.get, tcpTailIR_evalM]
  rfl

private theorem tcpKerIR_evalM (m : Mode) (W : TcpWords) (x : Binary32) :
    (tcpKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
          (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      tcpKerM m W x := by
  simp only [tcpKerIR, Exp.evalM, Env.get, decide_eq_true_eq, tcpRedIR_evalM, tcpPHIR_evalM]
  rfl

private theorem tcpExcIR_evalM (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp [.u32, .u32, .f32] .f32) (ax ux : BitVec 32)
    (x : Binary32) :
    (tcpExcIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      tcpExc m E ax ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil)))) := by
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ax
  unfold tcpExc
  cases E with
  | nil => rfl
  | cons p l =>
    have hlt := H.slot_lt hb ax
    have hs : (ax * H.mul) >>> (32 - H.bits) = H.slot ax := rfl
    simp only [tcpExcIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ax).toNat 0 = ax
    · rw [ite_eq_left hk] at hL
      cases hz : cpLook (p :: l) ax with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        simp only [hk, ↓reduceIte, hL, BitVec.toNat_ofNat]
        by_cases hs1 : ux >>> 31 = 1#32
        · simp only [hs1, ↓reduceIte]; rfl
        · simp only [hs1, ↓reduceIte]; rfl
    · rw [ite_eq_right hk] at hL
      cases hz : cpLook (p :: l) ax with
      | none => exact ite_eq_right hk
      | some z => rw [hz] at hL; simp at hL

/-- **The program in the mode `m` is the model.** -/
theorem tcpFn_runM (m : Mode) (W : TcpWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (tcpFn W E H name).runM m x = tcpF m W E x := by
  unfold tcpFn Fn1.runM tcpIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, tcpExcIR_evalM m hok, tcpKerIR_evalM]
  rfl

end Mathri.Tan
