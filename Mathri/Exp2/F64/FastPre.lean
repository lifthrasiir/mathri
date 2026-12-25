/-
Pre-scaled fast paths for binary64 `exp2_cr` and `exp2_in` (with FMA).

On `2^-56 ≤ |x| < 952` (checked with a single unsigned subtraction `ax - wTiny64 < wFast952 - wTiny64`):
- `t0h = ofBits(T0r[2·i0] + (ie <<< 52)) = 2^ie · T0h[i0]` (exact, normal, no subnormals),
- `th = t0h * t1h`, `tl = fma(t0h, t1h, -th) + t0h * fma(t0r, t1h, t1l)`,
- `P = fma(z², fma(z, C4, C3), fma(z, C2, C1))` (Estrin FMA),
- `fl = fma(th * z, P, tl)`.

For `cr`, `lb = th + (fl - e)` and `ub = th + (fl + e)` (`e = th * 2^-63`) are already scaled, so
`if lb < ub then slow(x) else lb` needs zero final `fmov`s and zero spills on the fast path.
For `in`, `y = th + fl`, `d = (th - y) + fl`, and when `th * 2^-62 < |d|`, `endsFast(y, d)` returns
`[y - dn, y + (1 - dn)]` with `dn = bits(d) >>> 63` directly.
-/
module

public import Mathri.Exp2.F64.P0.Table
public import Mathri.Exp2.F64.Kernel
public import Mathri.Exp2.F64.IN.Fn
import Mathri.Exp2.F64.Red
import Mathri.Exp2.F64.Err
import Mathri.Exp2.F64.CR.Spec
import Mathri.Exp2.F64.IN.Fast
import Mathri.Exp2.F64.IN.Spec
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Word
import Mathri.F64.Ends
import Mathri.F64.EndsX
import Mathri.F64.Sign
import Mathri.Sin.F64.Kernel

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `952`: `2^-56 ≤ |x| < 952` keeps every intermediate (including `th·2^-63`) normal. -/
def wFast952 : BitVec 64 := 0x408dc00000000000#64
/-- `wFast952 - wTiny64`: single unsigned range width for `2^-56 ≤ |x| < 952`. -/
def wFastSpan : BitVec 64 := wFast952 - wTiny64

/-- Interleave two 64-bit word lists `[a0, b0, a1, b1, …]`. -/
def interleave64 (A B : List (BitVec 64)) : List (BitVec 64) :=
  (A.zip B).flatMap fun p => [p.1, p.2]

private theorem interleave64_length (A B : List (BitVec 64)) (h : A.length = B.length) :
    (interleave64 A B).length = 2 * A.length := by
  induction A generalizing B with
  | nil => cases B <;> simp [interleave64] at h ⊢
  | cons a as ih =>
    cases B with
    | nil => simp at h
    | cons b bs =>
      simp only [interleave64, List.zip_cons_cons, List.flatMap_cons, List.length_append,
        List.length_cons, List.length_nil] at h ⊢
      have := ih bs (by omega)
      unfold interleave64 at this
      omega

private theorem interleave64_getD_even (A B : List (BitVec 64)) (h : A.length = B.length)
    (j : ℕ) (hj : j < A.length) :
    (interleave64 A B).getD (2 * j) 0 = A.getD j 0 := by
  induction A generalizing B j with
  | nil => simp at hj
  | cons a as ih =>
    cases B with
    | nil => simp at h
    | cons b bs =>
      cases j with
      | zero => simp [interleave64]
      | succ j' =>
        simp only [List.length_cons] at h hj
        have hstep : (interleave64 (a :: as) (b :: bs)).getD (2 * (j' + 1)) 0 =
            (interleave64 as bs).getD (2 * j') 0 := by
          simp only [interleave64, List.zip_cons_cons, List.flatMap_cons, List.cons_append,
            List.nil_append, show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, List.getD_cons_succ]
        rw [hstep, ih bs (by omega) j' (by omega)]
        simp

private theorem interleave64_getD_odd (A B : List (BitVec 64)) (h : A.length = B.length)
    (j : ℕ) (hj : j < A.length) :
    (interleave64 A B).getD (2 * j + 1) 0 = B.getD j 0 := by
  induction A generalizing B j with
  | nil => simp at hj
  | cons a as ih =>
    cases B with
    | nil => simp at h
    | cons b bs =>
      cases j with
      | zero => simp [interleave64]
      | succ j' =>
        simp only [List.length_cons] at h hj
        have hstep : (interleave64 (a :: as) (b :: bs)).getD (2 * (j' + 1) + 1) 0 =
            (interleave64 as bs).getD (2 * j' + 1) 0 := by
          simp only [interleave64, List.zip_cons_cons, List.flatMap_cons, List.cons_append,
            List.nil_append, show 2 * (j' + 1) + 1 = ((2 * j' + 1) + 1) + 1 by omega,
            List.getD_cons_succ]
        rw [hstep, ih bs (by omega) j' (by omega)]
        simp

/-! ## The Lean models -/

/-- Pre-scaled `2^ie · T0h[i0]` from interleaved `T0r`. -/
def preT0hF (T0r : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  let i0 := ((sb >>> 6) &&& 63#64) <<< 1
  ExecFloat.Binary.ofNatBits
    (T0r.getD ((i0.setWidth 32).toNat % T0r.length) 0 + ((sb >>> 12) <<< 52)).toNat

/-- `T0r[i0]` from interleaved `T0r`. -/
def preT0rF (T0r : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  let i0 := (((sb >>> 6) &&& 63#64) <<< 1) + 1#64
  ExecFloat.Binary.ofNatBits (T0r.getD ((i0.setWidth 32).toNat % T0r.length) 0).toNat

/-- `T1h[i1]` from interleaved `T1i`. -/
def preT1hF (T1i : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  let i1 := (sb &&& 63#64) <<< 1
  ExecFloat.Binary.ofNatBits (T1i.getD ((i1.setWidth 32).toNat % T1i.length) 0).toNat

/-- `T1l[i1]` from interleaved `T1i`. -/
def preT1lF (T1i : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  let i1 := ((sb &&& 63#64) <<< 1) + 1#64
  ExecFloat.Binary.ofNatBits (T1i.getD ((i1.setWidth 32).toNat % T1i.length) 0).toNat

/-- Pre-scaled 64×64 FMA kernel: returns `(th, fl)` with `th + fl ≈ 2^x`. -/
def e64PreKer (W : E64Words) (T0r T1i : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let s := x + d64 wSH64
  let z := x - (s - d64 wSH64)
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t0h := preT0hF T0r sb
  let t0r := preT0rF T0r sb
  let t1h := preT1hF T1i sb
  let t1l := preT1lF T1i sb
  let th := t0h * t1h
  let tl := ExecFloat.Binary.fma t0h t1h (-th) + t0h * ExecFloat.Binary.fma t0r t1h t1l
  let z2 := z * z
  let P := ExecFloat.Binary.fma z2 (ExecFloat.Binary.fma z (d64 W.wC4) (d64 W.wC3))
    (ExecFloat.Binary.fma z (d64 W.wC2) (d64 W.wC1))
  (th, ExecFloat.Binary.fma (th * z) P tl)

/-- Fast `exp2_cr` model around `e64PreKer` and fallback `slow`. -/
def e64PreCRF (W : E64Words) (T0r T1i : List (BitVec 64)) (slow : Binary64 → Binary64)
    (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if (ax - wTiny64).toNat < wFastSpan.toNat then
    let r := e64PreKer W T0r T1i x
    let e := r.1 * d64 wE63
    let lb := r.1 + (r.2 - e)
    let ub := r.1 + (r.2 + e)
    if lb < ub then slow x else lb
  else slow x

/-- Fast positive-finite enclosure ends `[y - dn, y + (1 - dn)]`, `dn = bits(d) >>> 63`. -/
def endsFastF (y d : Binary64) : Binary64 × Binary64 :=
  let wc := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)
  let dn := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) >>> 63
  (ExecFloat.Binary.ofNatBits (wc - dn).toNat,
   ExecFloat.Binary.ofNatBits (wc + (1#64 - dn)).toNat)

/-- Fast `exp2_in` model around `e64PreKer` and fallback `slow`. -/
def e64PreInF (W : E64Words) (T0r T1i : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64)
    (x : Binary64) : Binary64 × Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if (ax - wTiny64).toNat < wFastSpan.toNat then
    let r := e64PreKer W T0r T1i x
    let y := r.1 + r.2
    let d := (r.1 - y) + r.2
    if r.1 * d64 wE62 < absF d then endsFastF y d else slow x
  else slow x

/-! ## The IR programs -/

/-- Pre-scaled 64×64 FMA kernel IR on `x` (variable 0): returns `(th, fl)`. -/
def e64PreKerIR (W : E64Words) (T0r T1i : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- s: [s, x]
  .note (.rem "Kernel of 2^x as th + fl, already scaled by 2^floor(k/4096): s = x +") <|
  .note (.rem "big constant has k = about 4096*x in its low bits; z = x - k/4096.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH64))
  -- z: [z, s, x]
  (.let_ "z" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH64)))
  -- sb: [sb, z, s, x]
  (.let_ "sb" (.bits64 (v# 1))
  -- i0: [i0, sb, z, s, x]
  (.note (.rem "Indices of the two tables (pairs): i0 for the high") <|
    .note (.rem "6 bits of j = k mod 4096, i1 for the low 6 bits.") <|
    .let_ "i0" (.shl (.and (.shr (v# 0) 6) (.word 63#64)) 1)
  -- i1: [i1, i0, sb, z, s, x]
  (.let_ "i1" (.shl (.and (v# 1) (.word 63#64)) 1)
  -- t0h: [t0h, i1, i0, sb, z, s, x]
  (.note (.rem "t0h gets the exponent floor(k/4096) added, so th + tl below is already scaled.") <|
    .let_ "t0h" (.ofBits64 (.iadd (.table "" T0r (.trunc (v# 1))) (.shl (.shr (v# 2) 12) 52)))
  -- t0r: [t0r, t0h, i1, i0, sb, z, s, x]
  (.let_ "t0r" (.ofBits64 (.table "" T0r (.trunc (.iadd (v# 2) (.word 1#64)))))
  -- t1h: [t1h, t0r, t0h, i1, i0, sb, z, s, x]
  (.let_ "t1h" (.ofBits64 (.table "" T1i (.trunc (v# 2))))
  -- t1l: [t1l, t1h, t0r, t0h, i1, i0, sb, z, s, x]
  (.let_ "t1l" (.ofBits64 (.table "" T1i (.trunc (.iadd (v# 3) (.word 1#64)))))
  -- th: [th, t1l, t1h, t0r, t0h, i1, i0, sb, z, s, x]
  (.let_ "th" (.mul64 (v# 3) (v# 1))
  -- tl: [tl, th, t1l, t1h, t0r, t0h, i1, i0, sb, z, s, x]
  (.let_ "tl" (.add64 (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))
      (.mul64 (v# 4) (.fma64 (v# 3) (v# 2) (v# 1))))
  -- z2: [z2, tl, th, t1l, t1h, t0r, t0h, i1, i0, sb, z, s, x]
  (.note (.rem "P = (2^z - 1)/z by Estrin with FMA; fl = th*z*P + tl.") <|
    .let_ "z2" (.mul64 (v# 9) (v# 9))
  -- P: [P, z2, tl, th, t1l, t1h, t0r, t0h, i1, i0, sb, z, s, x]
  (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 10) (.f64 W.wC4) (.f64 W.wC3))
      (.fma64 (v# 10) (.f64 W.wC2) (.f64 W.wC1)))
    (.tcons (v# 3) (.tcons (.fma64 (.mul64 (v# 3) (v# 11)) (v# 0) (v# 2)) .tnil))))))))))))))

private theorem e64PreKerIR_eval (W : E64Words) (T0r T1i : List (BitVec 64))
    (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (e64PreKerIR W T0r T1i).evalP pool (.cons x ρ) =
      ((e64PreKer W T0r T1i x).1, (e64PreKer W T0r T1i x).2, ()) := by
  simp only [e64PreKerIR, e64PreKer, preT0hF, preT0rF, preT1hF, preT1lF, Exp.evalP, Env.get]

/-- Fast `exp2_cr` program around `e64PreKerIR` and cold fallback `slow`. -/
def e64PreCRFn (W : E64Words) (T0r T1i : List (BitVec 64)) (slow : Fn1D)
    (slowName name : String) : Fn1D :=
  let slowCall {Γ : List Ty} (vx : Exp Γ .f64) : Exp Γ .f64 :=
    .call (ps := [.f64]) (params := ["x"]) slowName .cold slow.body (.tcons vx .tnil)
  ⟨name,
    .note (.rem "One unsigned compare selects 2^-56 <= |x| < 952;") <|
    .note (.rem "the kernel needs no scaling at the end there.") <|
    .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wTiny64))
        (.word wFastSpan))
      (.unpack (names := ["th", "fl"]) (e64PreKerIR W T0r T1i)
        -- [fl, th, x]
        (.note (.rem "Test: lb = th + (fl - e), ub = th + (fl + e), e = th*2^-63.") <|
          .note (.rem "Return lb, or call the accurate function when lb < ub.") <|
          .let_ "e" (.mul64 (v# 1) (.f64 wE63))
        -- [e, fl, th, x]
        (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
        -- [lb, e, fl, th, x]
        (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
        -- [ub, lb, e, fl, th, x]
          (.ite (.lt64 (v# 1) (v# 0)) (slowCall (v# 5)) (v# 1))))))
      (slowCall (v# 0))⟩

theorem e64PreCRFn_run (W : E64Words) (T0r T1i : List (BitVec 64)) (slow : Fn1D)
    (slowName name : String) (x : Binary64) :
    (e64PreCRFn W T0r T1i slow slowName name).run x = e64PreCRF W T0r T1i slow.run x := by
  unfold e64PreCRFn e64PreCRF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, e64PreKerIR_eval, decide_eq_true_eq]

/-- Fast `exp2_in` program around `e64PreKerIR` and cold fallback `slow`. -/
def e64PreInFn (W : E64Words) (T0r T1i : List (BitVec 64)) (slow : Fn1DI)
    (slowName name : String) : Fn1DI :=
  let slowCall {Γ : List Ty} (vx : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
    .call (ps := [.f64]) (params := ["x"]) slowName .cold slow.body (.tcons vx .tnil)
  ⟨name,
    .note (.rem "Same range test for the interval version.") <|
    .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wTiny64))
        (.word wFastSpan))
      (.unpack (names := ["th", "fl"]) (e64PreKerIR W T0r T1i)
        -- [fl, th, x]
        (.note (.rem "y = th + fl and its error d. If |d| > th*2^-62 the side of") <|
          .note (.rem "2^x is known and the ends follow from y and the sign of d.") <|
          .let_ "y" (.add64 (v# 1) (v# 0))
        -- [y, fl, th, x]
        (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
        -- [d, y, fl, th, x]
          (.ite (.lt64 (.mul64 (v# 3) (.f64 wE62))
              (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
            (.let_ "wc" (.bits64 (v# 1))
            (.let_ "dn" (.shr (.bits64 (v# 1)) 63)
              (.tcons (.ofBits64 (.isub (v# 1) (v# 0)))
                (.tcons (.ofBits64 (.iadd (v# 1) (.isub (.word 1#64) (v# 0)))) .tnil))))
            (slowCall (v# 4))))))
      (slowCall (v# 0))⟩

theorem e64PreInFn_run (W : E64Words) (T0r T1i : List (BitVec 64)) (slow : Fn1DI)
    (slowName name : String) (x : Binary64) :
    (e64PreInFn W T0r T1i slow slowName name).run x = e64PreInF W T0r T1i slow.run x := by
  unfold e64PreInFn e64PreInF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, e64PreKerIR_eval, decide_eq_true_eq]
  by_cases h1 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wTiny64).toNat <
      wFastSpan.toNat
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (e64PreKer W T0r T1i x).1 * d64 wE62 <
        absF ((e64PreKer W T0r T1i x).1 - ((e64PreKer W T0r T1i x).1 + (e64PreKer W T0r T1i x).2) +
          (e64PreKer W T0r T1i x).2)
    · have h2' := h2; simp only [absF] at h2'
      simp only [h2, h2', ↓reduceIte, endsFastF]
    · have h2' := h2; simp only [absF] at h2'
      simp only [h2, h2', ↓reduceIte]
  · simp only [h1, ↓reduceIte]

/-! ## Range condition `ax - wTiny64 < wFastSpan` -/

private theorem wordAbs_952 : wordAbs 0x408dc00000000000 = 952 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
theorem fast952_cond {x : Binary64}
    (h : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wTiny64).toNat <
      wFastSpan.toNat) :
    Fin64 x ∧ 1 / 2 ^ 56 ≤ |val x| ∧ |val x| < 952 := by
  have hspan : wFastSpan.toNat = 0x408dc00000000000 - 0x3c70000000000000 := by decide
  have hti : wTiny64.toNat = 0x3c70000000000000 := rfl
  rw [BitVec.toNat_sub, word64_abs_toNat, hspan, hti] at h
  have hw := toNatBits_lt64 x
  have hax : 0x3c70000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408dc00000000000 := by
    have ha : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
    omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hlo := word_ge hf (c := 967 * 2 ^ 52) (by norm_num) (by omega)
  rw [wordAbs_tiny] at hlo
  have hhi := (word_cmp hf (c := 0x408dc00000000000) (by norm_num)).1 hax.2
  rw [wordAbs_952] at hhi
  exact ⟨hf, hlo, hhi⟩

/-! ## Kernel error proof (`e64PreKer_spec`) -/

private theorem pre_i0_nat (w : ℕ) :
    ((((BitVec.ofNat 64 w >>> 6) &&& 63#64) <<< 1).setWidth 32).toNat % 128 = 2 * ((w / 64) % 64) := by
  have h0 : (BitVec.ofNat 64 w >>> 6).toNat = (w % 2 ^ 64) / 64 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; simp [Nat.shiftRight_eq_div_pow]
  have h1 : ((BitVec.ofNat 64 w >>> 6) &&& 63#64).toNat = (w / 64) % 64 := by
    rw [BitVec.toNat_and, h0]
    have : (63#64).toNat = 2 ^ 6 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : (((BitVec.ofNat 64 w >>> 6) &&& 63#64) <<< 1).toNat = 2 * ((w / 64) % 64) := by
    rw [BitVec.toNat_shiftLeft, h1]; simp only [Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_setWidth, h2]; omega

private theorem pre_i0_1_nat (w : ℕ) :
    (((((BitVec.ofNat 64 w >>> 6) &&& 63#64) <<< 1) + 1#64).setWidth 32).toNat % 128 =
      2 * ((w / 64) % 64) + 1 := by
  have h0 : (BitVec.ofNat 64 w >>> 6).toNat = (w % 2 ^ 64) / 64 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; simp [Nat.shiftRight_eq_div_pow]
  have h1 : ((BitVec.ofNat 64 w >>> 6) &&& 63#64).toNat = (w / 64) % 64 := by
    rw [BitVec.toNat_and, h0]
    have : (63#64).toNat = 2 ^ 6 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : ((((BitVec.ofNat 64 w >>> 6) &&& 63#64) <<< 1) + 1#64).toNat = 2 * ((w / 64) % 64) + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_setWidth, h2]; omega

private theorem pre_i1_nat (w : ℕ) :
    (((BitVec.ofNat 64 w &&& 63#64) <<< 1).setWidth 32).toNat % 128 = 2 * (w % 64) := by
  have h1 : (BitVec.ofNat 64 w &&& 63#64).toNat = w % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (63#64).toNat = 2 ^ 6 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h2 : ((BitVec.ofNat 64 w &&& 63#64) <<< 1).toNat = 2 * (w % 64) := by
    rw [BitVec.toNat_shiftLeft, h1]; simp only [Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_setWidth, h2]; omega

private theorem pre_i1_1_nat (w : ℕ) :
    ((((BitVec.ofNat 64 w &&& 63#64) <<< 1) + 1#64).setWidth 32).toNat % 128 = 2 * (w % 64) + 1 := by
  have h1 : (BitVec.ofNat 64 w &&& 63#64).toNat = w % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (63#64).toNat = 2 ^ 6 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h2 : (((BitVec.ofNat 64 w &&& 63#64) <<< 1) + 1#64).toNat = 2 * (w % 64) + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_setWidth, h2]; omega

/-- Estrin FMA polynomial `P` on `|z| ≤ 2^-13` against exact polynomial and `2^z - 1`. -/
private theorem prePoly_real {z c1 c2 c3 c4 z2 a b p : ℝ} (hz : |z| ≤ 1 / 8192)
    (h1 : |c1| ≤ 6931472 / 10000000) (h2 : |c2| ≤ 1 / 4) (h3 : |c3| ≤ 1 / 16) (h4 : |c4| ≤ 1 / 64)
    (ez2 : |z2 - z * z| ≤ 1 / 9007199254740992 * |z * z| + 1 / 2 ^ 200)
    (ea : |a - (z * c4 + c3)| ≤ 1 / 9007199254740992 * |z * c4 + c3| + 1 / 2 ^ 200)
    (eb : |b - (z * c2 + c1)| ≤ 1 / 9007199254740992 * |z * c2 + c1| + 1 / 2 ^ 200)
    (ep : |p - (z2 * a + b)| ≤ 1 / 9007199254740992 * |z2 * a + b| + 1 / 2 ^ 200) :
    |p - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 15 / 10 / 2 ^ 53 := by
  have hzz : |z * z| ≤ 1 / 8192 * (1 / 8192) := pm hz hz
  have ez2' : |z2 - z * z| ≤ 1 / 2 ^ 78 := by
    have := mul_le_mul_of_nonneg_left hzz (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ez2, this]
  have hz2 : |z2| ≤ 1 / 67000000 := by have := abs_le_of_sub ez2'; linarith only [this, hzz]
  have hA : |z * c4 + c3| ≤ 1 / 8192 * (1 / 64) + 1 / 16 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h4) h3)
  have ea' : |a - (z * c4 + c3)| ≤ 1 / 2 ^ 56 := by
    have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ea, this]
  have ha : |a| ≤ 1 / 15 := by have := abs_le_of_sub ea'; linarith only [this, hA]
  have hB : |z * c2 + c1| ≤ 1 / 8192 * (1 / 4) + 6931472 / 10000000 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h2) h1)
  have eb' : |b - (z * c2 + c1)| ≤ 7 / 10 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eb, this]
  have hb : |b| ≤ 7 / 10 := by have := abs_le_of_sub eb'; linarith only [this, hB]
  have hP : |z2 * a + b| ≤ 1 / 67000000 * (1 / 15) + 7 / 10 :=
    (abs_add_le _ _).trans (add_le_add (pm hz2 ha) hb)
  have ep' : |p - (z2 * a + b)| ≤ 71 / 100 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ep, this]
  have eza : |z2 * a - (z * z) * (z * c4 + c3)| ≤ 1 / 2 ^ 78 * (1 / 15) + 1 / 8192 * (1 / 8192) * (1 / 2 ^ 56) := by
    have eq1 : z2 * a - (z * z) * (z * c4 + c3) =
        (z2 - z * z) * a + (z * z) * (a - (z * c4 + c3)) := by ring
    rw [eq1]
    exact (abs_add_le _ _).trans (add_le_add (pm ez2' ha) (pm hzz ea'))
  have eq2 : p - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) =
      (p - (z2 * a + b)) + (z2 * a - (z * z) * (z * c4 + c3)) + (b - (z * c2 + c1)) := by ring
  rw [eq2]
  have htri : |(p - (z2 * a + b)) + (z2 * a - (z * z) * (z * c4 + c3)) + (b - (z * c2 + c1))| ≤
      |p - (z2 * a + b)| + |z2 * a - (z * z) * (z * c4 + c3)| + |b - (z * c2 + c1)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [htri, ep', eza, eb']

/-- Polynomial rounding for `e64PreKer`. -/
private theorem prePoly_round {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4)
    {z : Binary64} (hzf : Fin64 z) (hz : |val z| ≤ 1 / 8192) :
    let z2 := z * z
    let P := ExecFloat.Binary.fma z2 (ExecFloat.Binary.fma z (d64 W.wC4) (d64 W.wC3))
      (ExecFloat.Binary.fma z (d64 W.wC2) (d64 W.wC1))
    Fin64 P ∧
      |val P - ((c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)| ≤ 15 / 10 / 2 ^ 53 ∧
      |(c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3| ≤ 69318 / 100000 ∧
      |val z * ((c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3) - ((2 : ℝ) ^ val z - 1)| ≤
        1 / 2 ^ 68 := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  have r1 : |(c1 : ℝ)| ≤ 6931472 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b1 : |val (d64 W.wC1)| ≤ 6931472 / 10000000 := by rw [v1]; exact r1
  have b2 : |val (d64 W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (d64 W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  obtain ⟨gz2, ez2, az2⟩ := rn_mul hzf hzf hz hz (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_fma hzf f4 f3 hz b4 b3 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_fma hzf f2 f1 hz b2 b1 (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_fma gz2 ga gb az2 aa ab (by norm_num)
  rw [v4, v3] at ea; rw [v2, v1] at eb
  have hP := prePoly_real hz r1 r2 r3 r4 (weaken_η ez2) (weaken_η ea) (weaken_η eb) (weaken_η ep)
  refine ⟨gp, hP, ?_, e64Approx hI.poly hz⟩
  have hz2' : |val z ^ 2| ≤ (1 / 8192) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hz3' : |val z ^ 3| ≤ (1 / 8192) ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have htri : |(c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3| ≤
      |(c1 : ℝ)| + |c2 * val z| + |c3 * val z ^ 2| + |c4 * val z ^ 3| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hm2 := pm r2 hz
  have hm3 := pm r3 hz2'
  have hm4 := pm r4 hz3'
  linarith only [htri, r1, hm2, hm3, hm4]

private theorem eta_le_scaled {ie : ℤ} (hie : -953 ≤ ie) :
    η ≤ (1 / 2 ^ 121) * (2 : ℝ) ^ ie := by
  have h1 : (2 : ℝ) ^ (-953 : ℤ) ≤ (2 : ℝ) ^ ie := zpow_le_zpow_right₀ (by norm_num) hie
  have h2 : (1 / 2 ^ 121 : ℝ) * (2 : ℝ) ^ (-953 : ℤ) = (2 : ℝ) ^ (-1074 : ℤ) := by
    rw [show (1 / 2 ^ 121 : ℝ) = (2 : ℝ) ^ (-121 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    norm_num
  have h3 : η ≤ (2 : ℝ) ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  calc η ≤ (2 : ℝ) ^ (-1074 : ℤ) := h3
    _ = (1 / 2 ^ 121 : ℝ) * (2 : ℝ) ^ (-953 : ℤ) := h2.symm
    _ ≤ (1 / 2 ^ 121 : ℝ) * (2 : ℝ) ^ ie := mul_le_mul_of_nonneg_left h1 (by norm_num)

private theorem two_zpow_952_le {ie : ℤ} (hie : ie ≤ 952) :
    (2 : ℝ) ^ ie ≤ (2 : ℝ) ^ (952 : ℤ) :=
  zpow_le_zpow_right₀ (by norm_num) hie

private theorem pre_fin_bound' {K : ℝ} (hK0 : 0 < K) (hK : K ≤ (2 : ℝ) ^ (952 : ℤ)) {v c : ℝ}
    (hc : c ≤ 100) (hv : |v| ≤ c * K) : |v| ≤ (2 : ℝ) ^ (1023 : ℤ) := by
  have h952 : (0 : ℝ) < (2 : ℝ) ^ (952 : ℤ) := two_zpow_pos 952
  have h1023 : (2 : ℝ) ^ (952 : ℤ) * (2 : ℝ) ^ (71 : ℤ) = (2 : ℝ) ^ (1023 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have h71 : (100 : ℝ) < (2 : ℝ) ^ (71 : ℤ) := by norm_num
  nlinarith only [hv, hK, hc, h952, h1023, h71, hK0]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
/-- **Pre-scaled kernel specification** on `|x| < 952`: `th + fl` is within `44·2^-69·2^x` of
`2^x`, `|fl| ≤ 2^x / 2^12`, and `th` is positive finite in `[2^x / 2, 2 · 2^x]`. -/
theorem e64PreKer_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4)
    {T0r : List (BitVec 64)} (hT0r : crTab0OK T0r = true)
    {x : Binary64} (hx : Fin64 x) (h952 : |val x| < 952) :
    let r := e64PreKer W T0r (interleave64 W.T1h W.T1l) x
    Fin64 r.1 ∧ Fin64 r.2 ∧
      |val r.1 + val r.2 - (2 : ℝ) ^ val x| ≤ 44 / 2 ^ 69 * (2 : ℝ) ^ val x ∧
      |val r.2| ≤ (2 : ℝ) ^ val x / 2 ^ 12 ∧
      (1 - 1 / 2 ^ 10) * (2 : ℝ) ^ val x ≤ val r.1 ∧
      val r.1 ≤ (1 + 1 / 2 ^ 10) * (2 : ℝ) ^ val x := by
  have hlo : -1075 < val x := by linarith only [(abs_lt.1 h952).1]
  have hhi : val x < 1024 + 1 / 8192 := by linarith only [(abs_lt.1 h952).2]
  obtain ⟨k, hk1, hk2, hzf, hzv, hza, hmod⟩ := e64_red hx hlo hhi
  set s := x + d64 wSH64
  set z := x - (s - d64 wSH64)
  set w := ExecFloat.Binary.toNatBits s
  have hw := toNatBits_lt64 s
  obtain ⟨ie, i0, i1, hi0, hi1, hk, -, -, hsh⟩ := e64_bits w hw k hk1 hk2 hmod
  have hie_lo : -953 ≤ ie := by
    have hx1 := (abs_lt.1 h952).1
    have hzk := (abs_le.1 hza).2
    have : (-953 : ℝ) * 4096 < k := by linarith only [hx1, hzk]
    have : (-953 : ℤ) * 4096 < k := by exact_mod_cast this
    omega
  have hie_hi : ie ≤ 952 := by
    have hx2 := (abs_lt.1 h952).2
    have hzk := (abs_le.1 hza).1
    have : (k : ℝ) < 953 * 4096 := by linarith only [hx2, hzk]
    have : k < (953 : ℤ) * 4096 := by exact_mod_cast this
    omega
  -- Table specs
  obtain ⟨hT0len, hT0⟩ := crTab0_spec hT0r
  obtain ⟨hT1len, hT1llen, hT1⟩ := e64Tab_spec (by norm_num) hI.tab1
  have hT1i_len : (interleave64 W.T1h W.T1l).length = 128 := by
    rw [interleave64_length W.T1h W.T1l (by omega)]; omega
  have hT1h_eq : preT1hF (interleave64 W.T1h W.T1l) (BitVec.ofNat 64 w) = tabW W.T1h i1 := by
    dsimp only [preT1hF, tabW]
    have hi1_w : w % 64 = i1 := by
      have := congrArg (· % 64) hmod
      omega
    rw [hT1i_len, pre_i1_nat, hi1_w, interleave64_getD_even W.T1h W.T1l (by omega) i1 (by omega)]
  have hT1l_eq : preT1lF (interleave64 W.T1h W.T1l) (BitVec.ofNat 64 w) = tabW W.T1l i1 := by
    dsimp only [preT1lF, tabW]
    have hi1_w : w % 64 = i1 := by
      have := congrArg (· % 64) hmod
      omega
    rw [hT1i_len, pre_i1_1_nat, hi1_w, interleave64_getD_odd W.T1h W.T1l (by omega) i1 (by omega)]
  have hi0_w : (w / 64) % 64 = i0 := by
    have : (w : ℤ) / 64 % 64 = (i0 : ℤ) := by omega
    omega
  have hT0r_eq : preT0rF T0r (BitVec.ofNat 64 w) = tabW T0r (2 * i0 + 1) := by
    dsimp only [preT0rF, tabW]
    rw [hT0len, pre_i0_1_nat, hi0_w]
  -- Pre-scaled t0h
  obtain ⟨fa0, fr0, ha1, ha2, hr0, -, hA⟩ := hT0 i0 hi0
  obtain ⟨fb, fbl, hb1, hb2, hbl, hB⟩ := hT1 i1 hi1
  push_cast at ha2 hb2 hA hB
  set t0h0 := tabW T0r (2 * i0)
  set t0r := tabW T0r (2 * i0 + 1)
  set t1h := tabW W.T1h i1
  set t1l := tabW W.T1l i1
  set K : ℝ := (2 : ℝ) ^ ie
  have hK0 : 0 < K := two_zpow_pos ie
  have hK_lo : (2 : ℝ) ^ (-953 : ℤ) ≤ K := zpow_le_zpow_right₀ (by norm_num) hie_lo
  have hK_hi : K ≤ (2 : ℝ) ^ (952 : ℤ) := two_zpow_952_le hie_hi
  have hηK : η ≤ (1 / 2 ^ 121) * K := eta_le_scaled hie_lo
  have hm1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-953 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1024 : (2 : ℝ) ^ (952 : ℤ) * 2 < (2 : ℝ) ^ (1024 : ℤ) := by
    rw [show (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (952 : ℤ) * (2 : ℝ) ^ (72 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; norm_num]
    have : (2 : ℝ) < (2 : ℝ) ^ (72 : ℤ) := by norm_num
    nlinarith only [this, two_zpow_pos 952]
  have hscale := scale_word fa0 ie
    (by have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
          rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        linarith only [ha1, this])
    (by nlinarith only [ha1, hK_lo, hm1022, two_zpow_pos (-953)])
    (by nlinarith only [ha2, hK_hi, h1024, hK0])
  have ht0h_eq : preT0hF T0r (BitVec.ofNat 64 w) =
      ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t0h0) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    dsimp only [preT0hF]
    rw [hT0len, pre_i0_nat, hi0_w, hsh]
    have hbw : (T0r.getD (2 * i0) 0).toNat < 2 ^ 64 := BitVec.isLt _
    have htb : ExecFloat.Binary.toNatBits t0h0 = (T0r.getD (2 * i0) 0).toNat := by
      unfold t0h0 tabW
      exact toNatBits_ofNatBits64 _ hbw
    have hbv : T0r.getD (2 * i0) 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t0h0) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, htb, Nat.mod_eq_of_lt hbw])
    rw [hbv]
  set t0h := preT0hF T0r (BitVec.ofNat 64 w)
  have ft0h : Fin64 t0h := by rw [ht0h_eq]; exact hscale.1
  have vt0h : val t0h = val t0h0 * K := by rw [ht0h_eq]; exact hscale.2
  -- Expose `e64PreKer`
  dsimp only [e64PreKer]
  rw [hT0r_eq, hT1h_eq, hT1l_eq]
  change Fin64 (t0h * t1h) ∧ _
  set a := val t0h0
  set r := val t0r
  set b := val t1h
  set bl := val t1l
  set T0 := (2 : ℝ) ^ ((i0 : ℝ) / 64)
  set T1 := (2 : ℝ) ^ ((i1 : ℝ) / 4096)
  set T := T0 * T1
  -- Bounds on a, r, b, bl, T
  have ha0 : 0 < a := by linarith only [ha1]
  have hb0 : 0 < b := by linarith only [hb1]
  have hab1 : 1 ≤ a * b := by nlinarith only [ha1, hb1]
  have hab2 : a * b ≤ 2 := by nlinarith only [ha2, hb2, hb1]
  have hT01 : 1 ≤ T0 := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have hT11 : 1 ≤ T1 := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have hT1_lo : 1 ≤ T := by nlinarith only [hT01, hT11]
  have hT_ab : |a * (1 + r) * (b + bl) - T| ≤ 10 / 2 ^ 100 := by
    have ha' : a * (1 + r) ≤ 2 := by
      have := (abs_le.1 hr0).2; nlinarith only [ha2, this, ha1]
    have ha0' : 0 ≤ a * (1 + r) := by
      have := (abs_le.1 hr0).1; nlinarith only [ha1, this]
    have hb' : b + bl ≤ 2 := by
      have := (abs_le.1 hbl).2; linarith only [hb2, this]
    have hb0' : 0 ≤ b + bl := by
      have := (abs_le.1 hbl).1; linarith only [hb1, this]
    exact e64TT ha0' ha' hb0' hb' hA hB
  have hT_le2 : T ≤ 2001 / 1000 := by
    have h1 := (abs_le.1 hT_ab).1
    have hr' := (abs_le.1 hr0).2
    have hbl' := (abs_le.1 hbl).2
    have ha_r : a * (1 + r) ≤ 1979 / 1000 := by nlinarith only [ha2, hr', ha1]
    have hb_l : b + bl ≤ 1011 / 1000 := by linarith only [hb2, hbl']
    have ha_r0 : 0 ≤ a * (1 + r) := by have := (abs_le.1 hr0).1; nlinarith only [ha1, this]
    nlinarith only [h1, ha_r, hb_l, ha_r0, hb1]
  -- Step 1: th = t0h * t1h
  have fth : Fin64 (t0h * t1h) := mul_fin ft0h fb (pre_fin_bound' hK0 hK_hi (c := 2) (by norm_num) (by
    rw [vt0h, mul_right_comm a K b, abs_of_pos (mul_pos (mul_pos ha0 hb0) hK0)]
    exact mul_le_mul_of_nonneg_right hab2 hK0.le))
  set th := t0h * t1h
  set TH' := val th / K
  have vth_K : val th = TH' * K := by rw [div_mul_cancel₀ _ (ne_of_gt hK0)]
  have eth : |TH' - a * b| ≤ (1 / 2 ^ 53) * (a * b) + 1 / 2 ^ 121 := by
    have e := roundAt_err (val t0h * val t1h)
    rw [← mul_val fth, u_val, vt0h, mul_right_comm a K b,
      abs_of_pos (a := a * b * K) (mul_pos (mul_pos ha0 hb0) hK0)] at e
    have hK_mul : |TH' - a * b| * K ≤ ((1 / 2 ^ 53) * (a * b) + 1 / 2 ^ 121) * K := by
      rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, sub_mul, div_mul_cancel₀ _ (ne_of_gt hK0)]
      linarith only [e, hηK]
    exact le_of_mul_le_mul_right hK_mul hK0
  have hTH'_lo : 1 - 1 / 2 ^ 51 ≤ TH' := by
    have := (abs_le.1 eth).1; linarith only [this, hab1, hab2]
  have hTH'_hi : TH' ≤ 2 + 1 / 2 ^ 51 := by
    have := (abs_le.1 eth).2; linarith only [this, hab2]
  have hTH'_pos : 0 < TH' := by linarith only [hTH'_lo]
  -- Step 2: tl = fma(t0h, t1h, -th) + t0h * fma(t0r, t1h, t1l)
  have fnth : Fin64 (-th) := neg_fin fth
  have fe1 : Fin64 (ExecFloat.Binary.fma t0h t1h (-th)) := fma_fin ft0h fb fnth (pre_fin_bound' hK0 hK_hi
    (c := 1) (by norm_num) (by
      rw [vt0h, val_neg fth, vth_K,
        show a * K * b + -(TH' * K) = -(TH' - a * b) * K by ring, abs_mul, abs_neg, abs_of_pos hK0]
      nlinarith only [eth, hab2, hK0]))
  set e1 := ExecFloat.Binary.fma t0h t1h (-th)
  set E1' := val e1 / K
  have ee1 : |E1' - (a * b - TH')| ≤ 4 / 2 ^ 106 := by
    have e := roundAt_err (val t0h * val t1h + val (-th))
    rw [← fma_val fe1, u_val, vt0h, val_neg fth, vth_K] at e
    have eq1 : a * K * b + -(TH' * K) = (a * b - TH') * K := by ring
    rw [eq1, abs_mul (a * b - TH') K, abs_of_pos hK0] at e
    have hK_mul : |E1' - (a * b - TH')| * K ≤ (4 / 2 ^ 106) * K := by
      rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, sub_mul, div_mul_cancel₀ _ (ne_of_gt hK0)]
      have h1 : |a * b - TH'| ≤ 3 / 2 ^ 53 := by rw [abs_sub_comm]; linarith only [eth, hab2]
      have h2 := mul_le_mul_of_nonneg_right h1 hK0.le
      linarith only [e, hηK, h2]
    exact le_of_mul_le_mul_right hK_mul hK0
  -- c1 = fma(t0r, t1h, t1l)
  have hc1_ex : |r * b + bl| ≤ 3 / 2 ^ 53 := by
    have hb_a : |b| ≤ 102 / 100 := by rw [abs_of_pos hb0]; linarith only [hb2]
    have h1 := pm hr0 hb_a
    have h2 : |bl| ≤ 102 / 100 / 2 ^ 53 := by linarith only [hbl, hb2]
    have h3 := abs_add_le (r * b) bl
    linarith only [h1, h2, h3]
  have fc1 : Fin64 (ExecFloat.Binary.fma t0r t1h t1l) := fma_fin fr0 fb fbl (by
    exact hc1_ex.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
  set c1f := ExecFloat.Binary.fma t0r t1h t1l
  have ec1 : |val c1f - (r * b + bl)| ≤ 4 / 2 ^ 106 := by
    have e := roundAt_err (r * b + bl)
    rw [← fma_val fc1, u_val] at e
    have hη := η_le
    linarith only [e, hc1_ex, hη]
  have hc1a : |val c1f| ≤ 31 / 10 / 2 ^ 53 := by
    have := abs_le_of_sub ec1; linarith only [this, hc1_ex]
  -- c2 = t0h * c1f
  have fc2 : Fin64 (t0h * c1f) := mul_fin ft0h fc1 (pre_fin_bound' hK0 hK_hi (c := 1) (by norm_num) (by
    rw [vt0h, abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos hK0]
    have h1 : a * |val c1f| ≤ 1 := by nlinarith only [ha0, ha2, hc1a, abs_nonneg (val c1f)]
    have h2 := mul_le_mul_of_nonneg_right h1 hK0.le
    linarith only [h2]))
  set c2f := t0h * c1f
  set C2' := val c2f / K
  have ec2 : |C2' - a * (r * b + bl)| ≤ 15 / 2 ^ 106 := by
    have e := roundAt_err (val t0h * val c1f)
    rw [← mul_val fc2, u_val, vt0h, mul_right_comm a K (val c1f),
      abs_mul (a * val c1f) K, abs_mul a (val c1f), abs_of_pos ha0, abs_of_pos hK0] at e
    have hK_mul : |C2' - a * val c1f| * K ≤ (7 / 2 ^ 106) * K := by
      rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, sub_mul, div_mul_cancel₀ _ (ne_of_gt hK0)]
      have h1 : a * |val c1f| ≤ 62 / 10 / 2 ^ 53 := by nlinarith only [ha0, ha2, hc1a, abs_nonneg (val c1f)]
      have h2 := mul_le_mul_of_nonneg_right h1 hK0.le
      linarith only [e, hηK, h2]
    have h1 := le_of_mul_le_mul_right hK_mul hK0
    have h2 : |a * val c1f - a * (r * b + bl)| ≤ 8 / 2 ^ 106 := by
      rw [← mul_sub, abs_mul, abs_of_pos ha0]; nlinarith only [ha0, ha2, ec1, abs_nonneg (val c1f - (r * b + bl))]
    have h3 : C2' - a * (r * b + bl) = (C2' - a * val c1f) + (a * val c1f - a * (r * b + bl)) := by ring
    rw [h3]; linarith only [abs_add_le (C2' - a * val c1f) (a * val c1f - a * (r * b + bl)), h1, h2]
  -- tl = e1 + c2f
  have hE1a : |E1'| ≤ 21 / 10 / 2 ^ 53 := by
    have h1 := abs_le_of_sub ee1
    have h2 : |a * b - TH'| ≤ 201 / 100 / 2 ^ 53 := by rw [abs_sub_comm]; linarith only [eth, hab2]
    linarith only [h1, h2]
  have hC2a : |C2'| ≤ 61 / 10 / 2 ^ 53 := by
    have h1 := abs_le_of_sub ec2
    have h2 : |a * (r * b + bl)| ≤ 6 / 2 ^ 53 := by
      rw [abs_mul, abs_of_pos ha0]; nlinarith only [ha0, ha2, hc1_ex, abs_nonneg (r * b + bl)]
    linarith only [h1, h2]
  have ftl : Fin64 (e1 + c2f) := add_fin fe1 fc2 (pre_fin_bound' hK0 hK_hi (c := 1) (by norm_num) (by
    have eq1 : val e1 + val c2f = (E1' + C2') * K := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hK0), div_mul_cancel₀ _ (ne_of_gt hK0)]
    rw [eq1, abs_mul, abs_of_pos hK0]
    have := abs_add_le E1' C2'
    nlinarith only [this, hE1a, hC2a, hK0]))
  set tl := e1 + c2f
  set TL' := val tl / K
  have etl : |TL' - (a * b - TH' + a * (r * b + bl))| ≤ 28 / 2 ^ 106 := by
    have e := roundAt_err (val e1 + val c2f)
    rw [← add_val ftl, u_val] at e
    have eq1 : val e1 + val c2f = (E1' + C2') * K := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hK0), div_mul_cancel₀ _ (ne_of_gt hK0)]
    rw [eq1, abs_mul (E1' + C2') K, abs_of_pos hK0] at e
    have hK_mul : |TL' - (E1' + C2')| * K ≤ (9 / 2 ^ 106) * K := by
      rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, sub_mul, div_mul_cancel₀ _ (ne_of_gt hK0)]
      have h1 : |E1' + C2'| ≤ 82 / 10 / 2 ^ 53 := (abs_add_le E1' C2').trans (by linarith only [hE1a, hC2a])
      have h2 := mul_le_mul_of_nonneg_right h1 hK0.le
      linarith only [e, hηK, h2]
    have h1 := le_of_mul_le_mul_right hK_mul hK0
    have eq2 : TL' - (a * b - TH' + a * (r * b + bl)) =
        (TL' - (E1' + C2')) + (E1' - (a * b - TH')) + (C2' - a * (r * b + bl)) := by ring
    rw [eq2]
    have htri : |(TL' - (E1' + C2')) + (E1' - (a * b - TH')) + (C2' - a * (r * b + bl))| ≤
        |TL' - (E1' + C2')| + |E1' - (a * b - TH')| + |C2' - a * (r * b + bl)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith only [htri, h1, ee1, ec2]
  have hTLa : |TL'| ≤ 9 / 2 ^ 53 := by
    have h1 := abs_le_of_sub etl
    have h2 : |a * b - TH'| ≤ 201 / 100 / 2 ^ 53 := by rw [abs_sub_comm]; linarith only [eth, hab2]
    have h3 : |a * (r * b + bl)| ≤ 6 / 2 ^ 53 := by
      rw [abs_mul, abs_of_pos ha0]; nlinarith only [ha0, ha2, hc1_ex, abs_nonneg (r * b + bl)]
    have h4 := abs_add_le (a * b - TH') (a * (r * b + bl))
    linarith only [h1, h2, h3, h4]
  have hTH_TL_T : |TH' + TL' - T| ≤ 1 / 2 ^ 96 := by
    have harbl : |a * r * bl| ≤ 3 / 2 ^ 106 := by
      rw [abs_mul, abs_mul, abs_of_pos ha0]
      have hbl2 : |bl| ≤ 102 / 100 / 2 ^ 53 := by linarith only [hbl, hb2]
      have h1 := pm hr0 hbl2
      rw [abs_mul] at h1
      nlinarith only [ha0, ha2, h1, abs_nonneg r, abs_nonneg bl]
    have eq1 : TH' + TL' - T =
        (TL' - (a * b - TH' + a * (r * b + bl))) - a * r * bl + (a * (1 + r) * (b + bl) - T) := by ring
    rw [eq1]
    have htri : |(TL' - (a * b - TH' + a * (r * b + bl))) - a * r * bl + (a * (1 + r) * (b + bl) - T)| ≤
        |TL' - (a * b - TH' + a * (r * b + bl))| + |a * r * bl| + |a * (1 + r) * (b + bl) - T| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith only [htri, etl, harbl, hT_ab]
  -- Tighter relative bound on |TH' - T|
  have hTH'_T : |TH' - T| ≤ 303 / 100 / 2 ^ 53 * T := by
    have h1 : |a * (r * b + bl)| ≤ 201 / 100 / 2 ^ 53 * (a * b) := by
      rw [abs_mul, abs_of_pos ha0]
      have hrb : |r * b| ≤ (1 / 2 ^ 53) * b := by
        rw [abs_mul, abs_of_pos hb0]; exact mul_le_mul_of_nonneg_right hr0 hb0.le
      have htri := abs_add_le (r * b) bl
      have : |r * b + bl| ≤ (2 / 2 ^ 53) * b := by linarith only [htri, hrb, hbl]
      nlinarith only [this, ha0, hb0]
    have hab_T : |a * b - T| ≤ 202 / 100 / 2 ^ 53 * T := by
      have harbl : |a * r * bl| ≤ 3 / 2 ^ 106 := by
        rw [abs_mul, abs_mul, abs_of_pos ha0]
        have hbl2 : |bl| ≤ 102 / 100 / 2 ^ 53 := by linarith only [hbl, hb2]
        have h1' := pm hr0 hbl2; rw [abs_mul] at h1'; nlinarith only [ha0, ha2, h1', abs_nonneg r, abs_nonneg bl]
      have eq1 : a * b - T = (a * (1 + r) * (b + bl) - T) - a * (r * b + bl) - a * r * bl := by ring
      rw [eq1]
      have htri : |(a * (1 + r) * (b + bl) - T) - a * (r * b + bl) - a * r * bl| ≤
          |a * (1 + r) * (b + bl) - T| + |a * (r * b + bl)| + |a * r * bl| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have hab_le_T : a * b ≤ T * (1 + 1 / 2 ^ 49) := by
        have hA1 := (abs_le.1 hTH_TL_T).2
        have hA2 := (abs_le.1 eth).1
        have hA3 := (abs_le.1 hTLa).1
        linarith only [hA1, hA2, hA3, hab2, hT1_lo]
      have h1' : |a * (r * b + bl)| ≤ 201 / 100 / 2 ^ 53 * (T * (1 + 1 / 2 ^ 49)) :=
        h1.trans (mul_le_mul_of_nonneg_left hab_le_T (by norm_num))
      linarith only [htri, hT_ab, h1', harbl, hT1_lo]
    have hab_le_T : a * b ≤ T * (1 + 1 / 2 ^ 50) := by
      have := (abs_le.1 hab_T).2; linarith only [this, hT1_lo]
    have eq1 : TH' - T = (TH' - a * b) + (a * b - T) := by ring
    rw [eq1]
    have htri := abs_add_le (TH' - a * b) (a * b - T)
    have eth' : |TH' - a * b| ≤ (1 / 2 ^ 53) * (T * (1 + 1 / 2 ^ 50)) + 1 / 2 ^ 121 :=
      eth.trans (add_le_add (mul_le_mul_of_nonneg_left hab_le_T (by norm_num)) le_rfl)
    linarith only [htri, eth', hab_T, hT1_lo]
  have hTH'_le_T : TH' ≤ (1 + 1 / 2 ^ 50) * T := by
    have := (abs_le.1 hTH'_T).2; linarith only [this, hT1_lo]
  -- Step 3: Polynomial P
  have hza' : |val z| ≤ 1 / 8192 := by rw [hzv]; exact hza
  obtain ⟨fP, hPP, hPa, hEz⟩ := prePoly_round hI hzf hza'
  set P := ExecFloat.Binary.fma (z * z) (ExecFloat.Binary.fma z (d64 W.wC4) (d64 W.wC3))
    (ExecFloat.Binary.fma z (d64 W.wC2) (d64 W.wC1))
  set Pex : ℝ := (c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3
  set Ez : ℝ := (2 : ℝ) ^ val z - 1
  have hPa_f : |val P| ≤ 7 / 10 := by
    have := abs_le_of_sub hPP; linarith only [this, hPa]
  have hEz_a : |Ez| ≤ 7 / 10 / 8192 := by
    have h1 := abs_le_of_sub (show |Ez - val z * Pex| ≤ 1 / 2 ^ 68 by rw [abs_sub_comm]; exact hEz)
    have h2 := pm hza' hPa
    linarith only [h1, h2]
  -- Step 4: tz = th * z
  have ftz : Fin64 (th * z) := mul_fin fth hzf (pre_fin_bound' hK0 hK_hi (c := 1) (by norm_num) (by
    rw [vth_K, abs_mul, abs_mul, abs_of_pos hTH'_pos, abs_of_pos hK0]
    have h1 : TH' * |val z| ≤ 1 := by nlinarith only [hTH'_pos, hTH'_hi, hza', abs_nonneg (val z)]
    have h2 := mul_le_mul_of_nonneg_right h1 hK0.le
    linarith only [h2]))
  set tz := th * z
  set TZ' := val tz / K
  have etz : |TZ' - TH' * val z| ≤ (1 / 2 ^ 53) * (TH' * (1 / 8192)) + 1 / 2 ^ 121 := by
    have e := roundAt_err (val th * val z)
    rw [← mul_val ftz, u_val, vth_K, mul_right_comm TH' K (val z),
      abs_mul (TH' * val z) K, abs_mul TH' (val z), abs_of_pos hTH'_pos, abs_of_pos hK0] at e
    have hK_mul : |TZ' - TH' * val z| * K ≤ ((1 / 2 ^ 53) * (TH' * (1 / 8192)) + 1 / 2 ^ 121) * K := by
      rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, sub_mul, div_mul_cancel₀ _ (ne_of_gt hK0)]
      have h1 : TH' * |val z| ≤ TH' * (1 / 8192) := mul_le_mul_of_nonneg_left hza' hTH'_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hK0.le
      linarith only [e, hηK, h2]
    exact le_of_mul_le_mul_right hK_mul hK0
  have hTZa : |TZ'| ≤ TH' * (1 / 8192) * (1 + 1 / 2 ^ 52) := by
    have h1 := abs_le_of_sub etz
    have h2 : |TH' * val z| ≤ TH' * (1 / 8192) := by
      rw [abs_mul, abs_of_pos hTH'_pos]; exact mul_le_mul_of_nonneg_left hza' hTH'_pos.le
    linarith only [h1, h2, hTH'_lo]
  -- Step 5: fl = fma(tz, P, tl)
  have htzP_tl : |TZ' * val P + TL'| ≤ 71 / 100 * (1 / 8192) * T := by
    have h1 := pm hTZa hPa_f
    have htri := abs_add_le (TZ' * val P) TL'
    nlinarith only [htri, h1, hTLa, hTH'_le_T, hT1_lo]
  have ffl : Fin64 (ExecFloat.Binary.fma tz P tl) := fma_fin ftz fP ftl (pre_fin_bound' hK0 hK_hi
    (c := 1) (by norm_num) (by
      have eq1 : val tz * val P + val tl = (TZ' * val P + TL') * K := by
        rw [add_mul, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hK0), div_mul_cancel₀ _ (ne_of_gt hK0)]
      rw [eq1, abs_mul, abs_of_pos hK0]
      nlinarith only [htzP_tl, hT_le2, hK0]))
  set fl := ExecFloat.Binary.fma tz P tl
  set FL' := val fl / K
  have efl : |FL' - (TZ' * val P + TL')| ≤ (1 / 2 ^ 53) * (71 / 100 * (1 / 8192) * T) + 1 / 2 ^ 121 := by
    have e := roundAt_err (val tz * val P + val tl)
    rw [← fma_val ffl, u_val] at e
    have eq1 : val tz * val P + val tl = (TZ' * val P + TL') * K := by
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hK0), div_mul_cancel₀ _ (ne_of_gt hK0)]
    rw [eq1, abs_mul (TZ' * val P + TL') K, abs_of_pos hK0] at e
    have hK_mul : |FL' - (TZ' * val P + TL')| * K ≤
        ((1 / 2 ^ 53) * (71 / 100 * (1 / 8192) * T) + 1 / 2 ^ 121) * K := by
      rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, sub_mul, div_mul_cancel₀ _ (ne_of_gt hK0)]
      have h1 := mul_le_mul_of_nonneg_right htzP_tl hK0.le
      linarith only [e, hηK, h1]
    exact le_of_mul_le_mul_right hK_mul hK0
  -- Connect K * T * (1 + Ez) = 2 ^ val x
  have h2x : (2 : ℝ) ^ val x = T * (1 + Ez) * K := by
    have h1 : val x = (ie : ℝ) + (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + val z := by
      rw [hzv, hk]; push_cast; ring
    rw [h1, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_intCast]
    change K * T0 * T1 * (2 : ℝ) ^ val z = T0 * T1 * (1 + ((2 : ℝ) ^ val z - 1)) * K
    ring
  -- Final error assembly
  have herr_scaled : |TH' + FL' - T * (1 + Ez)| ≤ 43 / 2 ^ 69 * T := by
    have eq1 : TH' + FL' - T * (1 + Ez) =
        (TH' + TL' - T) + (FL' - (TZ' * val P + TL')) +
        (TZ' - TH' * val z) * val P + TH' * val z * (val P - Pex) +
        TH' * (val z * Pex - Ez) + (TH' - T) * Ez := by ring
    rw [eq1]
    have htri : |(TH' + TL' - T) + (FL' - (TZ' * val P + TL')) +
        (TZ' - TH' * val z) * val P + TH' * val z * (val P - Pex) +
        TH' * (val z * Pex - Ez) + (TH' - T) * Ez| ≤
        |TH' + TL' - T| + |FL' - (TZ' * val P + TL')| +
        |(TZ' - TH' * val z) * val P| + |TH' * val z * (val P - Pex)| +
        |TH' * (val z * Pex - Ez)| + |(TH' - T) * Ez| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have t3 : |(TZ' - TH' * val z) * val P| ≤ 57 / 10 / 2 ^ 69 * T := by
      have := pm etz hPa_f; nlinarith only [this, hTH'_le_T, hT1_lo]
    have t4 : |TH' * val z * (val P - Pex)| ≤ 121 / 10 / 2 ^ 69 * T := by
      have h1 : |TH' * val z| ≤ TH' * (1 / 8192) := by
        rw [abs_mul, abs_of_pos hTH'_pos]; exact mul_le_mul_of_nonneg_left hza' hTH'_pos.le
      have := pm h1 hPP; nlinarith only [this, hTH'_le_T, hT1_lo]
    have t5 : |TH' * (val z * Pex - Ez)| ≤ 21 / 10 / 2 ^ 69 * T := by
      rw [abs_mul, abs_of_pos hTH'_pos]
      have := mul_le_mul_of_nonneg_left hEz hTH'_pos.le
      nlinarith only [this, hTH'_le_T, hT1_lo]
    have t6 : |(TH' - T) * Ez| ≤ 17 / 2 ^ 69 * T := by
      have := pm hTH'_T hEz_a; nlinarith only [this, hT1_lo]
    linarith only [htri, hTH_TL_T, efl, t3, t4, t5, t6, hT1_lo]
  have h1Ez_lo : 1 - 1 / 8192 ≤ 1 + Ez := by have := (abs_le.1 hEz_a).1; linarith only [this]
  have h1Ez_hi : 1 + Ez ≤ 1 + 1 / 8192 := by have := (abs_le.1 hEz_a).2; linarith only [this]
  refine ⟨fth, ffl, ?_, ?_, ?_, ?_⟩
  · rw [h2x]
    have eq1 : val th + val fl - T * (1 + Ez) * K = (TH' + FL' - T * (1 + Ez)) * K := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hK0), div_mul_cancel₀ _ (ne_of_gt hK0)]
    rw [eq1, abs_mul, abs_of_pos hK0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hK0.le
    nlinarith only [herr_scaled, h1Ez_lo, hT1_lo]
  · rw [h2x]
    have hFL_a : |FL'| ≤ 72 / 100 * (1 / 8192) * T := by
      have := abs_le_of_sub efl; linarith only [this, htzP_tl, hT1_lo]
    have eq1 : val fl = FL' * K := by rw [div_mul_cancel₀ _ (ne_of_gt hK0)]
    rw [eq1, abs_mul, abs_of_pos hK0, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hK0.le
    nlinarith only [hFL_a, h1Ez_lo, hT1_lo]
  · rw [h2x, vth_K, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hK0.le
    have h1 := (abs_le.1 hTH'_T).1
    nlinarith only [h1, h1Ez_hi, hT1_lo]
  · rw [h2x, vth_K, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hK0.le
    have h1 := (abs_le.1 hTH'_T).2
    nlinarith only [h1, h1Ez_lo, hT1_lo]

/-! ## `exp2_cr` fast path specification -/

private theorem wE63_spec' : Fin64 (d64 wE63) ∧ val (d64 wE63) = 1 / 2 ^ 63 := by
  have := of_decodes (w := wE63) (q := 1 / 2 ^ 63) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxHeartbeats 1000000 in
/-- **Fast `exp2_cr` is correctly rounded**, given a correctly rounded fallback `slow`. -/
theorem e64PreCRFn_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4)
    {T0r : List (BitVec 64)} (hT0r : crTab0OK T0r = true)
    {slow : Fn1D} (hslow : Exp2Spec64CR slow.run) (slowName name : String) :
    Exp2Spec64CR (e64PreCRFn W T0r (interleave64 W.T1h W.T1l) slow slowName name).run := by
  rw [show (e64PreCRFn W T0r (interleave64 W.T1h W.T1l) slow slowName name).run =
      e64PreCRF W T0r (interleave64 W.T1h W.T1l) slow.run from
    funext (e64PreCRFn_run W T0r (interleave64 W.T1h W.T1l) slow slowName name)]
  refine ⟨fun x hx hhi => ?_, ?_⟩
  · dsimp only [e64PreCRF]
    split_ifs with hcond hlt
    · exact hslow.1 x hx hhi
    · obtain ⟨-, -, h952⟩ := fast952_cond hcond
      obtain ⟨fth, ffl, herr, hfl, hth_lo, hth_hi⟩ := e64PreKer_spec hI hT0r hx h952
      set r := e64PreKer W T0r (interleave64 W.T1h W.T1l) x
      set Y : ℝ := (2 : ℝ) ^ val x
      have hY_lo : (2 : ℝ) ^ (-952 : ℤ) ≤ Y := by
        rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [(abs_lt.1 h952).1])
      have hY_hi : Y ≤ (2 : ℝ) ^ (952 : ℤ) := by
        rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [(abs_lt.1 h952).2])
      have hY0 : 0 < Y := Mathri.Real.two_rpow_pos _
      have hηY : η ≤ (1 / 2 ^ 122) * Y := by
        have h1 : (1 / 2 ^ 122 : ℝ) * (2 : ℝ) ^ (-952 : ℤ) = (2 : ℝ) ^ (-1074 : ℤ) := by
          rw [show (1 / 2 ^ 122 : ℝ) = (2 : ℝ) ^ (-122 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
        have h2 : η ≤ (2 : ℝ) ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        calc η ≤ (2 : ℝ) ^ (-1074 : ℤ) := h2
          _ = (1 / 2 ^ 122 : ℝ) * (2 : ℝ) ^ (-952 : ℤ) := h1.symm
          _ ≤ (1 / 2 ^ 122 : ℝ) * Y := mul_le_mul_of_nonneg_left hY_lo (by norm_num)
      obtain ⟨fE, vE⟩ := wE63_spec'
      have hth0 : 0 < val r.1 := by nlinarith only [hth_lo, hY0]
      have fe : Fin64 (r.1 * d64 wE63) := mul_fin fth fE (pre_fin_bound' hY0 hY_hi (c := 1) (by norm_num) (by
        rw [vE, abs_mul, abs_of_pos hth0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 63)]
        nlinarith only [hth_hi, hY0]))
      set e := r.1 * d64 wE63
      have he_lo : 63 / 2 ^ 69 * Y ≤ val e := by
        have err := roundAt_err (val r.1 * val (d64 wE63))
        rw [← mul_val fe, u_val, vE, abs_of_pos (a := val r.1 * (1 / 2 ^ 63)) (by positivity)] at err
        have := (abs_le.1 err).1
        nlinarith only [this, hth_lo, hηY, hY0]
      have he_hi : val e ≤ 65 / 2 ^ 69 * Y := by
        have err := roundAt_err (val r.1 * val (d64 wE63))
        rw [← mul_val fe, u_val, vE, abs_of_pos (a := val r.1 * (1 / 2 ^ 63)) (by positivity)] at err
        have := (abs_le.1 err).2
        nlinarith only [this, hth_hi, hηY, hY0]
      have he0 : 0 < val e := by nlinarith only [he_lo, hY0]
      have hfa_sub : |val r.2 - val e| ≤ (1 / 2 ^ 12 + 65 / 2 ^ 69) * Y := by
        have := abs_sub (val r.2) (val e)
        rw [abs_of_pos (a := val e) he0] at this
        linarith only [this, hfl, he_hi]
      have hfa_add : |val r.2 + val e| ≤ (1 / 2 ^ 12 + 65 / 2 ^ 69) * Y := by
        have := abs_add_le (val r.2) (val e)
        rw [abs_of_pos (a := val e) he0] at this
        linarith only [this, hfl, he_hi]
      -- fl - e and fl + e
      have ffme : Fin64 (r.2 - e) := sub_fin ffl fe (pre_fin_bound' hY0 hY_hi (c := 1) (by norm_num) (by
        nlinarith only [hfa_sub, hY0]))
      have ffpe : Fin64 (r.2 + e) := add_fin ffl fe (pre_fin_bound' hY0 hY_hi (c := 1) (by norm_num) (by
        nlinarith only [hfa_add, hY0]))
      have hlb_le : val r.1 + val (r.2 - e) ≤ Y := by
        have err := roundAt_err (val r.2 - val e)
        rw [← sub_val ffme, u_val] at err
        have := (abs_le.1 err).2
        have := (abs_le.1 herr).2
        nlinarith only [‹val (r.2 - e) - (val r.2 - val e) ≤ 1 / 2 ^ 53 * |val r.2 - val e| + η›,
          ‹val r.1 + val r.2 - Y ≤ 44 / 2 ^ 69 * Y›, hfa_sub, he_lo, hηY, hY0]
      have hub_ge : Y ≤ val r.1 + val (r.2 + e) := by
        have err := roundAt_err (val r.2 + val e)
        rw [← add_val ffpe, u_val] at err
        have := (abs_le.1 err).1
        have := (abs_le.1 herr).1
        nlinarith only [‹-(1 / 2 ^ 53 * |val r.2 + val e| + η) ≤ val (r.2 + e) - (val r.2 + val e)›,
          ‹-(44 / 2 ^ 69 * Y) ≤ val r.1 + val r.2 - Y›, hfa_add, he_lo, hηY, hY0]
      have flb : Fin64 (r.1 + (r.2 - e)) := add_fin fth ffme (pre_fin_bound' hY0 hY_hi (c := 2) (by norm_num) (by
        have err := roundAt_err (val r.2 - val e)
        rw [← sub_val ffme, u_val] at err
        have h2 := abs_le_of_sub err
        have htri := abs_add_le (val r.1) (val (r.2 - e))
        rw [abs_of_pos (a := val r.1) hth0] at htri
        nlinarith only [htri, hth_hi, h2, hfa_sub, hηY, hY0]))
      have fub : Fin64 (r.1 + (r.2 + e)) := add_fin fth ffpe (pre_fin_bound' hY0 hY_hi (c := 2) (by norm_num) (by
        have err := roundAt_err (val r.2 + val e)
        rw [← add_val ffpe, u_val] at err
        have h2 := abs_le_of_sub err
        have htri := abs_add_le (val r.1) (val (r.2 + e))
        rw [abs_of_pos (a := val r.1) hth0] at htri
        nlinarith only [htri, hth_hi, h2, hfa_add, hηY, hY0]))
      rw [lt_iff flb fub] at hlt
      have hm1 := Model.roundAt_mono fmt hlb_le
      have hm2 := Model.roundAt_mono fmt hub_ge
      rw [← add_val flb] at hm1
      rw [← add_val fub] at hm2
      exact ⟨flb, by linarith only [hm1, hm2, hlt]⟩
    · exact hslow.1 x hx hhi
  · refine ⟨fun x hx hge => ?_, fun x hx hle => ?_, fun x hnan => ?_, ?_, ?_⟩
    · dsimp only [e64PreCRF]
      have hnf : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
          wTiny64).toNat < wFastSpan.toNat := by
        intro hc
        have h952 := (fast952_cond hc).2.2
        have := (abs_lt.1 h952).2
        linarith only [this, hge]
      simp only [hnf, ↓reduceIte]
      exact hslow.2.1 x hx hge
    · dsimp only [e64PreCRF]
      have hnf : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
          wTiny64).toNat < wFastSpan.toNat := by
        intro hc
        have h952 := (fast952_cond hc).2.2
        have := (abs_lt.1 h952).1
        linarith only [this, hle]
      simp only [hnf, ↓reduceIte]
      exact hslow.2.2.1 x hx hle
    · dsimp only [e64PreCRF]
      have hnf : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
          wTiny64).toNat < wFastSpan.toNat := by
        intro hc
        have hf := (fast952_cond hc).1
        have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hnan
        exact Bool.false_ne_true (this.symm.trans hf)
      simp only [hnf, ↓reduceIte]
      exact hslow.2.2.2.1 x hnan
    · dsimp only [e64PreCRF]
      have hnf : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits inf64) &&& 0x7fffffffffffffff#64) -
          wTiny64).toNat < wFastSpan.toNat := by decide
      simp only [hnf, ↓reduceIte]
      exact hslow.2.2.2.2.1
    · dsimp only [e64PreCRF]
      have hnf : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ninf64) &&& 0x7fffffffffffffff#64) -
          wTiny64).toNat < wFastSpan.toNat := by decide
      simp only [hnf, ↓reduceIte]
      exact hslow.2.2.2.2.2

/-! ## `exp2_in` fast path specification -/

private theorem endsFastF_eq_endsF {y d : Binary64} (fy : Fin64 y) (hy : 0 < val y)
    (fd : Fin64 d) (hd : val d ≠ 0) :
    endsFastF y d = endsF y (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d)) := by
  obtain ⟨w0, w1⟩ := word_pos fy hy
  have hwy : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat = ExecFloat.Binary.toNatBits y := by
    rw [BitVec.toNat_ofNat]; omega
  set e := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d)
  have hwd := toNatBits_lt64 d
  have he_nat : e.toNat = ExecFloat.Binary.toNatBits d := by rw [BitVec.toNat_ofNat]; omega
  have hmask : (e &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits d % 2 ^ 63 := by
    rw [and_mask, he_nat]
  have hnz : e &&& 0x7fffffffffffffff#64 ≠ 0 := by
    intro h0
    have hm0 : ExecFloat.Binary.toNatBits d % 2 ^ 63 = 0 := by rw [← hmask, h0]; rfl
    have hs := val_word_sign d fd
    exact hd (hs.2.2.2 hm0)
  obtain ⟨-, sp, sn⟩ := steps e _ (and_mask e)
  dsimp only [endsFastF, endsF]
  rw [ite_eq_left (by rw [hwy]; exact w1)]
  by_cases hp : e < 0x8000000000000000#64
  · obtain ⟨d0, d1⟩ := sp hnz hp
    have hlt : e.toNat < 2 ^ 63 := hp
    have hdn : e >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      change e.toNat / 2 ^ 63 = 0; omega
    rw [d1, d0, hdn]; simp
  · obtain ⟨d0, d1⟩ := sn hnz hp
    have hge : 2 ^ 63 ≤ e.toNat := by
      have : ¬ e.toNat < 2 ^ 63 := hp
      omega
    have hdn : e >>> 63 = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      change e.toNat / 2 ^ 63 = 1; omega
    rw [d1, d0, hdn]; simp

set_option maxHeartbeats 1000000 in
/-- **Fast `exp2_in` encloses `2^x` strictly**, given a strictly enclosing fallback `slow`. -/
theorem e64PreInFn_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4)
    {T0r : List (BitVec 64)} (hT0r : crTab0OK T0r = true)
    {slow : Fn1DI} (hslow : Exp2Spec64In slow.run) (slowName name : String) :
    Exp2Spec64In (e64PreInFn W T0r (interleave64 W.T1h W.T1l) slow slowName name).run := by
  rw [show (e64PreInFn W T0r (interleave64 W.T1h W.T1l) slow slowName name).run =
      e64PreInF W T0r (interleave64 W.T1h W.T1l) slow.run from
    funext (e64PreInFn_run W T0r (interleave64 W.T1h W.T1l) slow slowName name)]
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · dsimp only [e64PreInF]
    split_ifs with hcond htest
    · obtain ⟨-, -, h952⟩ := fast952_cond hcond
      obtain ⟨fth, ffl, herr, hfl, hth_lo, hth_hi⟩ := e64PreKer_spec hI hT0r hx h952
      set r := e64PreKer W T0r (interleave64 W.T1h W.T1l) x
      set Y : ℝ := (2 : ℝ) ^ val x
      have hY_lo : (2 : ℝ) ^ (-952 : ℤ) ≤ Y := by
        rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [(abs_lt.1 h952).1])
      have hY_hi : Y ≤ (2 : ℝ) ^ (952 : ℤ) := by
        rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [(abs_lt.1 h952).2])
      have hY0 : 0 < Y := Mathri.Real.two_rpow_pos _
      have hηY : η ≤ (1 / 2 ^ 122) * Y := by
        have h1 : (1 / 2 ^ 122 : ℝ) * (2 : ℝ) ^ (-952 : ℤ) = (2 : ℝ) ^ (-1074 : ℤ) := by
          rw [show (1 / 2 ^ 122 : ℝ) = (2 : ℝ) ^ (-122 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
        have h2 : η ≤ (2 : ℝ) ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        calc η ≤ (2 : ℝ) ^ (-1074 : ℤ) := h2
          _ = (1 / 2 ^ 122 : ℝ) * (2 : ℝ) ^ (-952 : ℤ) := h1.symm
          _ ≤ (1 / 2 ^ 122 : ℝ) * Y := mul_le_mul_of_nonneg_left hY_lo (by norm_num)
      have hth0 : 0 < val r.1 := by nlinarith only [hth_lo, hY0]
      -- y = th + fl
      have fy : Fin64 (r.1 + r.2) := add_fin fth ffl (pre_fin_bound' hY0 hY_hi (c := 2) (by norm_num) (by
        have htri := abs_add_le (val r.1) (val r.2)
        rw [abs_of_pos (a := val r.1) hth0] at htri
        nlinarith only [htri, hth_hi, hfl, hY0]))
      set y := r.1 + r.2
      have vy : val y = Model.roundAt fmt (val r.1 + val r.2) := add_val fy
      have hv_lo : (1 - 1 / 2 ^ 50) * Y ≤ val r.1 + val r.2 := by
        have := (abs_le.1 herr).1; linarith only [this, hY0]
      have hv_hi : val r.1 + val r.2 ≤ (1 + 1 / 2 ^ 50) * Y := by
        have := (abs_le.1 herr).2; linarith only [this, hY0]
      have ey := roundAt_err (val r.1 + val r.2)
      rw [← vy, u_val, abs_of_pos (a := val r.1 + val r.2) (by nlinarith only [hv_lo, hY0])] at ey
      have hy_lo : (1 - 1 / 2 ^ 49) * Y ≤ val y := by
        have := (abs_le.1 ey).1; nlinarith only [this, hv_lo, hv_hi, hηY, hY0]
      have hy_hi : val y ≤ (1 + 1 / 2 ^ 49) * Y := by
        have := (abs_le.1 ey).2; nlinarith only [this, hv_hi, hηY, hY0]
      have hy0 : 0 < val y := by nlinarith only [hy_lo, hY0]
      -- th - y is exact (Sterbenz)
      have fd1 : Fin64 (r.1 - y) := sub_fin fth fy (pre_fin_bound' hY0 hY_hi (c := 1) (by norm_num) (by
        rw [abs_le]; constructor <;> nlinarith only [hth_lo, hth_hi, hy_lo, hy_hi, hY0]))
      have vd1 : val (r.1 - y) = val r.1 - val y := by
        rw [sub_val fd1]
        exact sterbenz (onGrid_val fth) (onGrid_val fy)
          (by nlinarith only [hth_lo, hth_hi, hy_lo, hy_hi, hY0])
          (by nlinarith only [hth_lo, hth_hi, hy_lo, hy_hi, hY0])
      -- d = (th - y) + fl = RN(D)
      set D : ℝ := val r.1 + val r.2 - val y
      have fd : Fin64 (r.1 - y + r.2) := add_fin fd1 ffl (pre_fin_bound' hY0 hY_hi (c := 1) (by norm_num) (by
        rw [vd1]
        have htri := abs_add_le (val r.1 - val y) (val r.2)
        have h1 : |val r.1 - val y| ≤ 1 / 2 ^ 9 * Y := by
          rw [abs_le]; constructor <;> nlinarith only [hth_lo, hth_hi, hy_lo, hy_hi, hY0]
        nlinarith only [htri, h1, hfl, hY0]))
      set d := r.1 - y + r.2
      have vd : val d = Model.roundAt fmt D := by
        rw [add_val fd, vd1]; congr 1; simp only [D]; ring
      -- Test: th * wE62 < |val d|
      obtain ⟨fE, vE⟩ := wE62_spec
      have fthE : Fin64 (r.1 * d64 wE62) := mul_fin fth fE (pre_fin_bound' hY0 hY_hi (c := 1) (by norm_num) (by
        rw [vE, abs_mul, abs_of_pos hth0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 62)]
        nlinarith only [hth_hi, hY0]))
      have ethE := roundAt_err (val r.1 * val (d64 wE62))
      rw [← mul_val fthE, u_val, vE, abs_of_pos (by positivity : (0 : ℝ) < val r.1 * (1 / 2 ^ 62))] at ethE
      have hthE_lo : 126 / 2 ^ 69 * Y ≤ val (r.1 * d64 wE62) := by
        have := (abs_le.1 ethE).1; nlinarith only [this, hth_lo, hηY, hY0]
      obtain ⟨fa, va⟩ := absF_spec fd
      rw [lt_iff fthE fa, va, vd] at htest
      have ed := roundAt_err D
      rw [u_val] at ed
      have hD : 44 / 2 ^ 69 * Y < |D| := by
        have h3 := abs_sub_abs_le_abs_sub (Model.roundAt fmt D) D
        have h4 : |Model.roundAt fmt D| ≤ (1 + 1 / 2 ^ 53) * |D| + η := by linarith only [h3, ed]
        by_contra hc; rw [not_lt] at hc
        nlinarith only [htest, hthE_lo, h4, hc, hηY, hY0]
      have hd0 : val d ≠ 0 := by
        intro h0; rw [vd] at h0; rw [h0, abs_zero] at htest
        nlinarith only [htest, hthE_lo, hY0]
      have sgn_p : 0 < val d → 0 < D := by
        intro hp; by_contra hc; rw [not_lt] at hc
        have := Model.roundAt_mono fmt hc
        rw [roundAt_of_onGrid onGrid_zero, ← vd] at this; linarith only [this, hp]
      have sgn_n : val d < 0 → D < 0 := by
        intro hn; by_contra hc; rw [not_lt] at hc
        have := Model.roundAt_mono fmt hc
        rw [roundAt_of_onGrid onGrid_zero, ← vd] at this; linarith only [this, hn]
      rw [endsFastF_eq_endsF fy hy0 fd hd0]
      have hh : (2 : ℝ) ^ (-1074 : ℤ) ≤ |Y| := by
        rw [abs_of_pos hY0]
        exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hY_lo
      refine enclX_near (v := val r.1 + val r.2) fy hy0 (nearest_of_rn vy) ?_ ?_ hh
      · rw [abs_sub_comm]; exact lt_of_le_of_lt herr hD
      · exact signW_bits fd (fun h => absurd h hd0) sgn_p sgn_n
    · exact hslow.1 x hx
    · exact hslow.1 x hx
  · intro x hnan
    dsimp only [e64PreInF]
    have hnf : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
        wTiny64).toNat < wFastSpan.toNat := by
      intro hc
      have hf := (fast952_cond hc).1
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hnan
      exact Bool.false_ne_true (this.symm.trans hf)
    simp only [hnf, ↓reduceIte]
    exact hslow.2.1 x hnan
  · dsimp only [e64PreInF]
    have hnf : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits inf64) &&& 0x7fffffffffffffff#64) -
        wTiny64).toNat < wFastSpan.toNat := by decide
    simp only [hnf, ↓reduceIte]
    exact hslow.2.2.1
  · dsimp only [e64PreInF]
    have hnf : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ninf64) &&& 0x7fffffffffffffff#64) -
        wTiny64).toNat < wFastSpan.toNat := by decide
    simp only [hnf, ↓reduceIte]
    exact hslow.2.2.2

end Mathri.Exp2
