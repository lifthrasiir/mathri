/-
The faithful binary32 powers with FMA: the shells of `Mathri.Pow.F32.Fn` around a cheaper core
(`pqMag`) than `pwMag`, with a fast path for the common inputs.

The core, on the word `ax` of `|x|` (finite, nonzero) and the exponent as a binary64 `yd`:

    L = log2|x|           the kernel of `log2f` (`Mathri.Log2.l2KerG`, its tables) with the tail
                          p = fma(w, fma(w·w, fma(w, Q4, Q3), fma(w, Q2, Q1)), Ll)
    t = RN(yd·L)
    t < -151              → +0, raising underflow
    t ≥ 128               → +∞, raising overflow
    otherwise             s = t + SH, r = t - (s - SH)      (`exp2f`'s reduction)
                          te = T[k mod 64]·2^⌊k/64⌋         (`exp2f`'s table)
                          E = fma(te·r, fma(r, fma(r, E3, E2), E1), te)
                          → RN32(E)

The polynomials have degree 4 (`log2 (1 + w)`, `|w| ≤ 1/256`) and 3 (`2^r`, `|r| ≤ 1/128`), in
place of 7 and 5: `E` is within `2^-27` of `|x|^y` relatively, where the faithful rounding needs
`2^-25`.

The fast path: for `x` positive, finite and not `1`, and `y` finite and nonzero (`n ≠ 0` for
`pownf`), every shell returns the core's word itself (`powfQG_eq`, `pownfQG_eq`, `powrfQG_eq`), so
the programs test that first, on the words, and run the whole shell only otherwise.
-/
module

public import Mathri.Pow.F32.Fn
public import Mathri.Log2.F32.Inst
public import Mathri.Exp2.F32.Inst

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)
open Mathri.Log2 (L2Ctx l2KerG l2KerIRG)
open Mathri.Exp2 (wSH wBias e2TabF e2ScaleF)

/-! ## The coefficients -/

/-- `Q1 … Q4`: a fit of `log2 (1 + w)/w` on `|w| ≤ 1/256`. -/
def pqL1 : Nat := 0x3ff71547652aef42
def pqL2 : Nat := 0xbfe71547652a8cc5
def pqL3 : Nat := 0x3fdec71c53b1df98
def pqL4 : Nat := 0xbfd71556c8ba8a71

/-- `E1 … E3`: a fit of `(2^r - 1)/r` on `|r| ≤ 1/128`. -/
def pqE1 : Nat := 0x3fe62e42fefa39ef
def pqE2 : Nat := 0x3fcebfc1b10317ef
def pqE3 : Nat := 0x3fac6b0ae350b073

/-! ## The logarithm -/

/-- The tail of the logarithm: `fma(w, fma(w·w, fma(w, Q4, Q3), fma(w, Q2, Q1)), Ll)`. -/
def pqTail (w ll : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w (ExecFloat.Binary.fma (w * w)
    (ExecFloat.Binary.fma w (f64w pqL4) (f64w pqL3))
    (ExecFloat.Binary.fma w (f64w pqL2) (f64w pqL1))) ll

/-- The tail, with `w` on top of the context. -/
def pqTailIR (ll : Exp L2Ctx .f64) : Exp L2Ctx .f64 :=
  .note (.rem "log2|x| = ll + w*p(w), p a fitted cubic in w, evaluated with FMA.") <|
  .fma64 (v# 0) (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 pqL4) (.f64 pqL3))
    (.fma64 (v# 0) (.f64 pqL2) (.f64 pqL1))) ll

/-- The logarithm. -/
abbrev pqLog : Binary32 → Binary64 := l2KerG Log2.F32.Inst.W pqTail

/-- The logarithm, in the context `[ux, x]`. -/
abbrev pqLogIR : Exp [.u32, .f32] .f64 := l2KerIRG Log2.F32.Inst.W pqTailIR

theorem pqLogIR_ok : PwLogOK pqLogIR pqLog := fun ux x =>
  Mathri.Log2.l2KerIRG_eval _ (tlF := pqTail) (fun e ρ => by
    cases ρ
    simp only [pqTailIR, Exp.evalP, Env.get]
    rfl) ux x

/-! ## The exponential -/

/-- The core of the exponential, from the word `sb` of `s = SH + k/64` and `r`:
`te = T[k mod 64]·2^⌊k/64⌋`, then `fma(te·r, fma(r, fma(r, E3, E2), E1), te)`. -/
def pqCoreF (sb : BitVec 64) (r : Binary64) : Binary64 :=
  let te := e2TabF Exp2.F32.Inst.W sb * e2ScaleF sb
  ExecFloat.Binary.fma (te * r)
    (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (f64w pqE3) (f64w pqE2)) (f64w pqE1)) te

/-- The core of the exponential, in a context `[sb, r, …]`. -/
def pqCoreIR {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .f64 :=
  -- te: [sb, r, …]
  .note (.rem "2^t = te*(1 + r*p(r)); te = 2^k * 2^(j/64) (table), k and j from the word sb.") <|
  .let_ "te" (.mul64 (.ofBits64 (.table "" Exp2.F32.Inst.W.T (.trunc (v# 0))))
      (.ofBits64 (.iadd (.shl (.shr (v# 0) 6) 52) (.word wBias))))
  -- [te, sb, r, …]
  (.fma64 (.mul64 (v# 0) (v# 2)) (.fma64 (v# 2) (.fma64 (v# 2) (.f64 pqE3) (.f64 pqE2)) (.f64 pqE1))
    (v# 0))

theorem pqCoreIR_eval (pool : Nat → Binary32) {Γ : List Ty} (sb : BitVec 64) (r : Binary64)
    (ρ : Env Γ) : (pqCoreIR (Γ := Γ)).evalP pool (.cons sb (.cons r ρ)) = pqCoreF sb r := by
  simp only [pqCoreIR, Exp.evalP, Env.get]
  rfl

/-- `E ≈ 2^t`. -/
def pqE (t : Binary64) : Binary64 :=
  let s := t + f64w wSH
  pqCoreF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) (t - (s - f64w wSH))

/-! ## The core -/

/-- The magnitude word of `|x|^y`, faithful. -/
def pqMag (ax : BitVec 32) (yd : Binary64) : BitVec 32 :=
  let t := yd * pqLog (ofW32 ax)
  if decide (t < f64w wM151) then 0#32
  else if decide (t < f64w w128) then wordOf (rndF (pqE t))
  else 0x7f800000#32

/-- The core, as the body of a function of `(ax, yd)` (context `[yd, ax]`). -/
def pqMagIR : Exp [.f64, .u32] .u32 :=
  -- L: [yd, ax]
  .note (.rem "Faithful |x|^y as binary32 bits: 2^(yd*log2|x|) with its special ranges.") <|
  .let_ "L" (.call (ps := [.f32, .u32]) (params := ["x", "ux"]) "powf_q_log2" .hot pqLogIR
    (.tcons (.ofBits (v# 1)) (.tcons (v# 1) .tnil)))
  -- t: [L, yd, ax]
  (.note (.rem "t = yd*log2|x|, the binary exponent of the result.") <|
  .let_ "t" (.mul64 (v# 1) (v# 0))
  -- [t, L, yd, ax]
  (.note (.rem "t < -151 rounds to zero; t >= 128 overflows.") <|
  .ite (.lt64 (v# 0) (.f64 wM151)) (.flag .underflow (.f32 1) (.word 0#32))
    (.ite (.lt64 (v# 0) (.f64 w128))
      -- s: [t, …]; r: [s, t, …]; sb: [r, s, t, …]
      (.note (.rem "s = t + SH rounds t for the exp2 core; r = t - (s - SH) is what remains.") <|
      .let_ "s" (.add64 (v# 0) (.f64 wSH))
      (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
      (.let_ "sb" (.bits64 (v# 1))
      -- [sb, r, s, t, L, yd, ax]
      (.bits (.rnd pqCoreIR)))))
      (.flag .overflow (.f32 0x7f000000) (.word 0x7f800000#32)))))

/-- The call of the core on `(ax, yd)`. -/
def magQ {Γ : List Ty} (ax : Exp Γ .u32) (yd : Exp Γ .f64) : Exp Γ .u32 :=
  .call (ps := [.u32, .f64]) (params := ["ax", "yd"]) "powf_q_core" .hot pqMagIR
    (.tcons ax (.tcons yd .tnil))

private theorem pqMagIR_eval (yd : Binary64) (ax : BitVec 32) :
    pqMagIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons yd (.cons ax .nil)) =
      pqMag ax yd := by
  have hlg := pqLogIR_ok
  unfold PwLogOK at hlg
  simp only [pqMagIR, Exp.evalP, Env.get, Env.pushT, pqCoreIR_eval]
  erw [hlg]
  rfl

theorem magQ_ok : PwMagOK magQ pqMag := by
  intro Γ' ax yd ρ
  show pqMagIR.evalP _ (.cons _ (.cons _ .nil)) = _
  exact pqMagIR_eval _ _

/-! ## The fast path -/

/-- The larger of two words, as the IR computes it with a select. -/
def pqMax (a b : BitVec 32) : BitVec 32 := if decide (a.toNat < b.toNat) then b else a

/-- The fast test on the words `ux` of `x` and `ay` of `|y|`: `x` positive, finite and not `1`,
`y` finite and nonzero (when the `or` of the larger of `ux - 1` and `ay - 1` and the mask is below
`0x7f7fffff`, so is each). The larger, not the `or` of the two words: their `or` reaches the bound
for ordinary inputs, e.g. `x ∈ [1, 2)` and `|y| ∈ [2, 4)`, whose exponent fields `or` to `0xff`. -/
def pqFastW (ux ay : BitVec 32) : Bool :=
  decide ((pqMax (ux - 1#32) (ay - 1#32) |||
    (if decide (ux = 0x3f800000#32) then 0xffffffff#32 else 0#32)).toNat < (0x7f7fffff#32).toNat)

/-- The fast test of `pownf` on the word `ux` of `x`: `x` positive and finite. `n = 0` stays on the
fast path, where a select gives `1`: SPMD lanes with `n = 0` do not take the slow path. -/
def pqFastNW (ux : BitVec 32) : Bool :=
  decide ((ux - 1#32).toNat < (0x7f7fffff#32).toNat)

def pqFastIR {Γ : List Ty} (ux ay : Exp Γ .u32) : Exp Γ .bool :=
  .ult (.or (.ite (.ult (.isub ux (.word 1#32)) (.isub ay (.word 1#32))) (.isub ay (.word 1#32))
      (.isub ux (.word 1#32)))
    (.ite (.eq ux (.word 0x3f800000#32)) (.word 0xffffffff#32) (.word 0#32))) (.word 0x7f7fffff#32)

def pqFastNIR {Γ : List Ty} (ux : Exp Γ .u32) : Exp Γ .bool :=
  .ult (.isub ux (.word 1#32)) (.word 0x7f7fffff#32)

/-- `powf` with the fast path. -/
def powfQG (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Binary32 :=
  if pqFastW (wordOf x) (wordOf y &&& 0x7fffffff#32) then ofW32 (mag (wordOf x) (extF y))
  else powfG mag x y

/-- `pownf` with the fast path. -/
def pownfQG (mag : BitVec 32 → Binary64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Binary32 :=
  if pqFastNW (wordOf x) then
    ofW32 (if decide (n = 0#64) then 0x3f800000#32 else mag (wordOf x) (cvt64F n))
  else pownfG mag x n

/-- `powrf` with the fast path. -/
def powrfQG (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Binary32 :=
  if pqFastW (wordOf x) (wordOf y &&& 0x7fffffff#32) then ofW32 (mag (wordOf x) (extF y))
  else powrfG mag x y

def powfQIRG (slow : String) (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.f32, .f32] .f32 :=
  .ite (pqFastIR (.bits (v# 1)) (.and (.bits (v# 0)) (.word 0x7fffffff#32)))
    (.note (.rem "Fast path: x positive, finite, not 1; y finite, nonzero; no sign or specials.") <|
      .ofBits (mag (.bits (v# 1)) (.ext (v# 0))))
    (.call (ps := [.f32, .f32]) (params := ["x", "y"]) slow .cold (powfIR mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

def pownfQIRG (slow : String) (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.u64, .f32] .f32 :=
  .ite (pqFastNIR (.bits (v# 1)))
    (.note (.rem "Fast path: x positive and finite; n = 0 gives 1 by a select.") <|
      .ofBits (.ite (.eq (v# 0) (.word 0#64)) (.word 0x3f800000#32) (mag (.bits (v# 1)) (.cvt64 (v# 0)))))
    (.call (ps := [.f32, .u64]) (params := ["x", "n"]) slow .cold (pownfIR mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

def powrfQIRG (slow : String) (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.f32, .f32] .f32 :=
  .ite (pqFastIR (.bits (v# 1)) (.and (.bits (v# 0)) (.word 0x7fffffff#32)))
    (.note (.rem "Fast path: x positive, finite, not 1; y finite, nonzero.") <|
      .ofBits (mag (.bits (v# 1)) (.ext (v# 0))))
    (.call (ps := [.f32, .f32]) (params := ["x", "y"]) slow .cold (powrfIR mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

def powfQIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.f32, .f32] .f32 := powfQIRG "powf_q_slow" mag

def pownfQIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.u64, .f32] .f32 := pownfQIRG "pownf_q_slow" mag

def powrfQIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.f32, .f32] .f32 := powrfQIRG "powrf_q_slow" mag

theorem powfQIRG_eval (slow : String) {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powfQIRG slow mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powfQG magF x y := by
  have h := powfIR_eval hm x y
  have hc : (Exp.call (ps := [.f32, .f32]) (params := ["x", "y"]) slow .cold (powfIR mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powfIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := rfl
  unfold powfQIRG
  rw [Exp.evalP, hc, h]
  simp only [pqFastIR, Exp.evalP, Env.get, hm]
  rfl

theorem pownfQIRG_eval (slow : String) {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (pownfQIRG slow mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownfQG magF x n := by
  have h := pownfIR_eval hm x n
  have hc : (Exp.call (ps := [.f32, .u64]) (params := ["x", "n"]) slow .cold (pownfIR mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownfIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := rfl
  unfold pownfQIRG
  rw [Exp.evalP, hc, h]
  simp only [pqFastNIR, Exp.evalP, Env.get, hm]
  rfl

theorem powrfQIRG_eval (slow : String) {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powrfQIRG slow mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrfQG magF x y := by
  have h := powrfIR_eval hm x y
  have hc : (Exp.call (ps := [.f32, .f32]) (params := ["x", "y"]) slow .cold (powrfIR mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrfIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := rfl
  unfold powrfQIRG
  rw [Exp.evalP, hc, h]
  simp only [pqFastIR, Exp.evalP, Env.get, hm]
  rfl

theorem powfQIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powfQIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powfQG magF x y := powfQIRG_eval _ hm x y

theorem pownfQIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (pownfQIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownfQG magF x n := pownfQIRG_eval _ hm x n

theorem powrfQIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powrfQIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrfQG magF x y := powrfQIRG_eval _ hm x y

/-! ## The fast path agrees with the shells -/

private theorem max_lt {a b : BitVec 32} {K : Nat} (h : (pqMax a b).toNat < K) :
    a.toNat < K ∧ b.toNat < K := by
  unfold pqMax at h
  by_cases hc : a.toNat < b.toNat
  · rw [ite_eq_left (decide_eq_true hc)] at h; exact ⟨by omega, h⟩
  · rw [ite_eq_right (by simpa using hc)] at h; exact ⟨h, by omega⟩

private theorem sub_one_lt {a : BitVec 32} (h : (a - 1#32).toNat < (0x7f7fffff#32).toNat) :
    1 ≤ a.toNat ∧ a.toNat < 2139095040 := by
  rw [BitVec.toNat_sub] at h
  have := a.isLt
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem mask_lt {p : Prop} [Decidable p]
    (h : (if p then 0xffffffff#32 else 0#32).toNat < (0x7f7fffff#32).toNat) : ¬p := by
  intro hp; rw [ite_eq_left hp] at h; exact absurd h (by decide)

private theorem and_low {a : BitVec 32} (h : a.toNat < 2139095040) : a &&& 0x7fffffff#32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem and_sign {a : BitVec 32} (h : a.toNat < 2139095040) : a &&& 0x80000000#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
    Nat.testBit_lt_two_pow (by omega)]
  rfl

theorem pqFastW_bits {ux ay : BitVec 32} (h : pqFastW ux ay = true) :
    1 ≤ ux.toNat ∧ ux.toNat < 2139095040 ∧ 1 ≤ ay.toNat ∧ ay.toNat < 2139095040 ∧
      ux ≠ 0x3f800000#32 := by
  simp only [pqFastW, decide_eq_true_eq, BitVec.toNat_or] at h
  obtain ⟨h1, h2⟩ := max_lt (lt_of_le_of_lt Nat.left_le_or h)
  have h3 := lt_of_le_of_lt Nat.right_le_or h
  obtain ⟨a1, a2⟩ := sub_one_lt h1
  obtain ⟨b1, b2⟩ := sub_one_lt h2
  have := mask_lt h3
  exact ⟨a1, a2, b1, b2, this⟩

theorem pqFastNW_bits {ux : BitVec 32} (h : pqFastNW ux = true) :
    1 ≤ ux.toNat ∧ ux.toNat < 2139095040 := by
  simp only [pqFastNW, decide_eq_true_eq] at h
  exact sub_one_lt h

theorem powfQG_eq (mag : BitVec 32 → Binary64 → BitVec 32) : powfQG mag = powfG mag := by
  funext x y
  unfold powfQG
  split
  · rename_i h
    obtain ⟨h1, h2, h3, h4, h5⟩ := pqFastW_bits h
    have hA := and_low h2
    have hs : ¬ (0x7fffffff#32).toNat < (wordOf x).toNat := by show ¬ 2147483647 < _; omega
    unfold powfG
    have e1 : ¬ (wordOf y &&& 0x7fffffff#32).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e2 : ¬ (0x7f800000#32).toNat < (wordOf x).toNat := by show ¬ 2139095040 < _; omega
    have e3 : ¬ (0x7f800000#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat := by show ¬ 2139095040 < _; omega
    have e4 : ¬ (wordOf x).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e5 : wordOf x ≠ 0x7f800000#32 := fun e => by rw [e] at h2; simp at h2
    have e6 : (wordOf y &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by show _ < 2139095040; omega
    simp only [hA, e1, e2, e3, e4, e5, e6, hs, h5, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true, BitVec.or_zero]
  · rfl

theorem pownfQG_eq (mag : BitVec 32 → Binary64 → BitVec 32) : pownfQG mag = pownfG mag := by
  funext x n
  unfold pownfQG
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := pqFastNW_bits h
    by_cases h3 : n = 0#64
    · unfold pownfG; simp [h3]
    have hA := and_low h2
    have e2 : ¬ (0x7f800000#32).toNat < (wordOf x).toNat := by show ¬ 2139095040 < _; omega
    have e4 : ¬ (wordOf x).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e5 : wordOf x ≠ 0x7f800000#32 := fun e => by rw [e] at h2; simp at h2
    have e6 : wordOf x &&& 0x80000000#32 = 0#32 := and_sign h2
    unfold pownfG
    simp only [hA, e2, e4, e5, e6, h3, decide_false, Bool.false_eq_true, ite_false, ite_self,
      BitVec.or_zero]
  · rfl

theorem powrfQG_eq (mag : BitVec 32 → Binary64 → BitVec 32) : powrfQG mag = powrfG mag := by
  funext x y
  unfold powrfQG
  split
  · rename_i h
    obtain ⟨h1, h2, h3, h4, h5⟩ := pqFastW_bits h
    have hA := and_low h2
    have e1 : ¬ (wordOf y &&& 0x7fffffff#32).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e2 : ¬ (0x7f800000#32).toNat < (wordOf x).toNat := by show ¬ 2139095040 < _; omega
    have e3 : ¬ (0x7f800000#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat := by show ¬ 2139095040 < _; omega
    have e4 : ¬ (wordOf x).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e5 : wordOf x ≠ 0x7f800000#32 := fun e => by rw [e] at h2; simp at h2
    have e6 : (wordOf y &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by show _ < 2139095040; omega
    have e7 : ¬ (0x80000000#32).toNat < (wordOf x).toNat := by show ¬ 2147483648 < _; omega
    unfold powrfG
    simp only [hA, e1, e2, e3, e4, e5, e6, e7, h5, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true]
  · rfl

end Mathri.Pow
