/-
The programs of the `pN` tiers of the binary64 `exp2`, and what `exp` and `exp10`
(`Mathri.Exp.F64.PnFn`) share with them, on the table of the first stage of `mathri_exp2_cr`:

    if |x| < H                                 one comparison of the word; excludes NaN, ±∞
      s = x + SH;  z = x - (s - SH)            SH = 1.5·2^43: z = x - n/512 exactly
      t = ofBits(T[2·j] + (bits(s) <<< 43))    2^(n/512), within half a unit
      l = fma(z, C1, T[2·j + 1]) or z·C1       the linear term, with the table's tail or without
      q = fma(z·z, p(z), l)                    `Mathri.Exp2.F64.PnPoly`
      y = fma(t, q, t)
    else slow(x)

The switches: `f` with FMA, or else products and sums; `tl` with the table's tail (`p0`) or without;
`d4` a polynomial of degree 4 (`p0`, `p1`) or 3 (`p4`). `slow` is a whole faithful function, in
place: the special inputs, the ends of the range and the results near and in the subnormal range.
-/
module

public import Mathri.Exp2.F64.PnPoly
public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Exp2.F64.Rest

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)

/-! ## The Lean models -/

/-- `q` from `z` and the linear term. -/
def pnQF (f d4 : Bool) (W : QuickWords) (z l : Binary64) : Binary64 :=
  match f, d4 with
  | true, true => pn4Q W z l
  | true, false => pn3Q W z l
  | false, true => pn4nQ W z l
  | false, false => pn3nQ W z l

/-- `y ≈ t + t·q`. -/
def pnYF (f : Bool) (t q : Binary64) : Binary64 :=
  match f with
  | true => ExecFloat.Binary.fma t q t
  | false => t + t * q

/-- `z·C1`, with the table's tail or without. -/
def pnLinF (f tl : Bool) (W : QuickWords) (z tr : Binary64) : Binary64 :=
  match f, tl with
  | true, true => ExecFloat.Binary.fma z (d64 W.wC1) tr
  | false, true => z * d64 W.wC1 + tr
  | _, false => z * d64 W.wC1

/-- `fast x` where the word of `|x|` is below `hi`, `slow x` elsewhere. -/
def pnShellF (hi : BitVec 64) (fast slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < hi.toNat
  then fast x else slow x

/-- The word of `2^-54`, below which `p0` of `exp` and `exp10` leaves `x` to the slow path. -/
def wPnLo : BitVec 64 := 0x3c90000000000000#64

/-- The shell of a fast path that also leaves the tiny `x` to `slow`: the square of the reduced argument
underflows there, at over a hundred cycles each on an x86 core. One comparison. -/
def pnShellWF (hi : BitVec 64) (fast slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wPnLo).toNat < (hi - wPnLo).toNat
  then fast x else slow x

/-- It is `pnShellF` of a fast path that is `slow` on the tiny `x`. -/
theorem pnShellWF_eq {hi : BitVec 64} (h : wPnLo.toNat ≤ hi.toNat) (fast slow : Binary64 → Binary64) :
    pnShellWF hi fast slow = pnShellF hi (fun x =>
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wPnLo.toNat
      then slow x else fast x) slow := by
  funext x
  unfold pnShellWF pnShellF
  beta_reduce
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = a
  generalize wPnLo = lo at h ⊢
  have ha := a.isLt
  have hh := hi.isLt
  have hl := lo.isLt
  simp only [BitVec.toNat_sub, Nat.reducePow] at *
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The kernel of `exp2`: `t` and `q`. -/
def pn2TQ (f tl d4 : Bool) (W : QuickWords) (T : List (BitVec 64)) (x : Binary64) :
    Binary64 × Binary64 :=
  let s := x + d64 wSH43
  let z := x - (s - d64 wSH43)
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  (quickTF T v, pnQF f d4 W z (pnLinF f tl W z (quickTrF T v)))

/-- `exp2` on its fast path. -/
def pn2F (f tl d4 : Bool) (W : QuickWords) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  pnYF f (pn2TQ f tl d4 W T x).1 (pn2TQ f tl d4 W T x).2

/-! ## The programs -/

/-- `y` from `q` (variable 0) and `t` (variable 4). -/
def pnYIR (f : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  match f with
  | true => .fma64 (v# 4) (v# 0) (v# 4)
  | false => .add64 (v# 4) (.mul64 (v# 4) (v# 0))

/-- `q` from `z`, `l` (variable 0) and `t` (variable 1), then `k` on `[q, p, w, l, t, …]`. -/
def pnEndIR (f d4 : Bool) (W : QuickWords) {Γ : List Ty} {τ : Ty} (z : Var (.f64 :: .f64 :: Γ) .f64)
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) : Exp (.f64 :: .f64 :: Γ) τ :=
  -- w: [w, l, t, …]
  .let_ "w" (.mul64 (.var z) (.var z))
  -- p: [p, w, l, t, …]
  (.let_ "p" (match f, d4 with
    | true, true => .fma64 (.var z.succ) (.fma64 (.var z.succ) (.f64 W.wC4) (.f64 W.wC3)) (.f64 W.wC2)
    | true, false => .fma64 (.var z.succ) (.f64 W.wC3) (.f64 W.wC2)
    | false, true => .add64 (.f64 W.wC2) (.mul64 (.var z.succ)
        (.add64 (.f64 W.wC3) (.mul64 (.var z.succ) (.f64 W.wC4))))
    | false, false => .add64 (.f64 W.wC2) (.mul64 (.var z.succ) (.f64 W.wC3)))
  -- q: [q, p, w, l, t, …]
  (.let_ "q" (match f with
    | true => .fma64 (v# 1) (v# 0) (v# 2)
    | false => .add64 (v# 2) (.mul64 (v# 1) (v# 0))) k))

/-- The index `2·(v mod 512)`: the lookup takes `2·v` modulo the table's length itself. -/
theorem pn_idx {T : List (BitVec 64)} (hT : T.length = 1024) (v : BitVec 64) :
    ((v <<< 1).setWidth 32).toNat % T.length = (((v &&& 511#64) <<< 1).setWidth 32).toNat % T.length := by
  rw [hT, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    BitVec.toNat_and, show (511#64).toNat = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftLeft_eq]
  omega

theorem pn_idx1 {T : List (BitVec 64)} (hT : T.length = 1024) (v : BitVec 64) :
    ((v <<< 1 + 1#64).setWidth 32).toNat % T.length =
      (((v &&& 511#64) <<< 1 + 1#64).setWidth 32).toNat % T.length := by
  rw [hT, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_and,
    show (511#64).toNat = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- The table's tail, on `[t, i, …]`. -/
def pnTrIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64))))

/-- `z·C1` with the tail or without, on `[t, i, …]`. -/
def pnLinIR (f tl : Bool) (W : QuickWords) (T : List (BitVec 64)) {Γ : List Ty}
    (z : Var (.f64 :: .u64 :: Γ) .f64) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  match f, tl with
  | true, true => .fma64 (.var z) (.f64 W.wC1) (pnTrIR T)
  | false, true => .add64 (.mul64 (.var z) (.f64 W.wC1)) (pnTrIR T)
  | _, false => .mul64 (.var z) (.f64 W.wC1)

/-- The rest from the word `v` (variable 0): `t`, the linear term `l`, the polynomial, then `k` on
`[q, p, w, l, t, i, v, …]`. -/
def pnTailIR (f d4 : Bool) (W : QuickWords) (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty}
    (z : Var Γ .f64) (l : Exp (.f64 :: .u64 :: .u64 :: Γ) .f64)
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ) τ) : Exp (.u64 :: Γ) τ :=
  -- i: [i, v, …]
  .note (.rem "t = 2^(k/512) from a table, k into the exponent;") <|
  .note (.rem "q = b^z - 1 by a polynomial with the linear term l.") <|
  .let_ "i" (.shl (v# 0) 1)
  -- t: [t, i, v, …]
  (.let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (v# 1) 43)))
  -- l: [l, t, i, v, …]
  (.let_ "l" l (pnEndIR f d4 W z.succ.succ.succ.succ k)))

/-- `fast` where the word of `|x|` is below `hi`, `slow` elsewhere. -/
def pnShellIR (hi : BitVec 64) (fast slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word hi)) fast slow

/-- The program of `pnShellWF`. -/
def pnShellWIR (hi : BitVec 64) (fast slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wPnLo)) (.word (hi - wPnLo)))
    fast slow

/-- The context after `exp2`'s kernel: `[q, p, w, l, t, i, v, z, s, x]`. -/
abbrev Pn2Ctx : List Ty := [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64]

/-- The kernel of `exp2`, then `k` on `q` (variable 0) and `t` (variable 4); `x` is variable 9. -/
def pn2IR (f tl d4 : Bool) (W : QuickWords) (T : List (BitVec 64)) {τ : Ty} (k : Exp Pn2Ctx τ) :
    Exp [.f64] τ :=
  -- s: [s, x]
  .note (.rem "s = x + 1.5*2^43 rounds x to k/512; z = x - k/512; v = bits(s).") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH43))
  -- z: [z, s, x]
  (.let_ "z" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43)))
  -- v: [v, z, s, x]
  (.let_ "v" (.bits64 (v# 1)) (pnTailIR f d4 W T .zero (pnLinIR f tl W T (.succ (.succ (.succ .zero)))) k)))

/-- The program of `exp2`. -/
def pn2Fn (f tl d4 : Bool) (W : QuickWords) (T : List (BitVec 64)) (slow : Fn1D)
    (name : String) : Fn1D :=
  ⟨name, pnShellIR wPnHi (pn2IR f tl d4 W T (pnYIR f)) slow.body⟩

theorem pn2Fn_run (f tl d4 : Bool) (W : QuickWords) {T : List (BitVec 64)} (hT : T.length = 1024) (slow : Fn1D)
    (name : String) (x : Binary64) :
    (pn2Fn f tl d4 W T slow name).run x = pnShellF wPnHi (pn2F f tl d4 W T) slow.run x := by
  cases f <;> cases tl <;> cases d4 <;>
  · unfold pn2Fn pnShellIR pn2IR pnTailIR pnLinIR pnTrIR pnEndIR pnYIR pnShellF Fn1D.run Exp.eval
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    rw [pn_idx hT]
    try rw [pn_idx1 hT]
    rfl

end Mathri.Exp2
