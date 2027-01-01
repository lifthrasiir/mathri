/-
`atanhf` on the kernel `LK` of the binary32 logarithms (docs/asinhf.md), in any rounding mode:

* `2^-5 ≤ |x| < 1`: `artanh x = log(v)/2` at `v = (1 + x)/(1 - x)` in binary64, the `1/2` in the words of
  the kernel (`Mathri.Log.LK.lkShell`); the three roundings of `v` move the result by at most `2^-49`;
* `2^-12 ≤ |x| < 2^-5`: Taylor's polynomial (`oddArm`), within `2^-44·|r|`;
* `|x| < 2^-12`: `x + x·2^-26` by one FMA (`Mathri.F32.tinyF`), which rounds as `artanh x` does.

The program `atFn` runs the slow program `f` elsewhere and where a bracket test fails. `atdFn` is the same
with `log(1 + x)/2 - log(1 - x)/2` for the first (`Mathri.Asinh.Tab.dfLo`): it saves the division, at the
cost of a second row of the table.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Asinh
public import Mathri.Asinh.F32.CR.Tab.Diff
public import Mathri.F32.TinyFma
public import Mathri.Log.F32.CR.LK.Spec
import Mathri.Asinh.F32.CR.CellPoly.Tiny
import Mathri.Asinh.HalfReal
import Mathri.Asinh.Spec
import Mathri.Log.F32.CR.LK.OnePlus
import Mathri.F64.ModeDiv
import Mathri.F64.Err
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Dual
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (Words OK wBr sigF tabAt lkTM lkPM lkFn lkShell lkFn_runM lkShell_isRound lkShell_rest slowIR slowIR_evalM
  log_near)

/-- `±2^-44`. -/
def wT44 : Nat := 0x3d30000000000000
def wTm44 : Nat := 0xbd30000000000000

section
variable (m : Mode)

/-- `2^-5 ≤ |x| < 1`. -/
def atTest (x : Binary32) : Bool :=
  decide (((F32.wordOf x &&& 0x7fffffff#32) - 0x3d000000#32).toNat < (0x02800000#32).toNat)

/-- `(1 + x)/(1 - x)` in binary64. -/
def atArg (x : Binary32) : Binary64 :=
  div64M m (add64M m (f64w wOne64) (extM m x)) (sub64M m (f64w wOne64) (extM m x))

/-- `2^-26`. -/
def wTc : Nat := 0x32800000

/-- The other inputs: Taylor's polynomial for `2^-12 ≤ |x| < 2^-5`, one FMA below, else `f`. -/
def atRest (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x03800000#32).toNat then
    oddArm m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c
      wTm44 wT44 f x
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then
    F32.tinyF m (ExecFloat.Binary.ofNatBits wTc) x
  else f x

/-- The model of `atdFn`. -/
def atdShell (W : Words) (f rest : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if atTest x = true then
    let v := add64M m (f64w wOne64) (extM m x)
    let w := sub64M m (f64w wOne64) (extM m x)
    if rndM m (dfLo m W v w) < rndM m (dfHi m W v w) then f x else rndM m (dfLo m W v w)
  else rest x

end

/-! ## The program -/

/-- The other inputs, in the context `[ux, x]`. -/
def atRestIR (slow : String) (f : Fn1) : Exp [.u32, .f32] .f32 :=
  .note (.rem "\n2^-12 <= |x| < 2^-5: Taylor's polynomial, taken where r*(1 -+ 2^-44) round") <|
  .note (.rem "to the same float") <|
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32))
      (.word 0x03800000#32))
    (oddArmIR 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c
      wTm44 wT44 (v# 1) (slowIR slow f (v# 3)))
    (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) true)
      (.note (.rem "|x| < 2^-12: x + x*2^-26, rounded once, rounds as artanh x does") <|
        .fma (v# 1) (.f32 wTc) (v# 1))
      (.note (.rem "|x| >= 1 and NaN") (slowIR slow f (v# 1))))

theorem atRestIR_evalM (m : Mode) (slow : String) (f : Fn1) (x : Binary32) :
    (atRestIR slow f).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (F32.wordOf x) (.cons x .nil)) = atRest m (f.runM m) x := by
  let ρ : Env [.u32, .f32] := .cons (F32.wordOf x) (.cons x .nil)
  have h2 := oddArmIR_evalM m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492
    0x3fbc71c71c71c71c wTm44 wT44 (f := f.runM m) (Γ := [.u32, .f32]) (xe := v# 1)
    (sl := slowIR slow f (v# 3)) (ρ := ρ) (x := x) rfl (fun _ _ => slowIR_evalM m slow f _ _)
  simp only [atRestIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold atRest
  rw [← h2]
  rfl

/-- The test of `atTest`. -/
def atTestIR : Exp [.u32, .f32] .bool :=
  .ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3d000000#32)) (.word 0x02800000#32)

/-- `atanhf` with the words `W` of the kernel and the slow program `f`. -/
def atFn (W : Words) (f : Fn1) (slow name : String) : Fn1 :=
  lkFn W atTestIR
    (.note (.rem "atanhf, correctly rounded. 2^-5 <= |x| < 1: artanh x = log(v)/2 at v = (1 +") <|
      .note (.rem "x)/(1 - x) in binary64, by the logarithm kernel with the 1/2 in its") <|
      .note (.rem "constants") <|
      .let_ "xd" (.ext (v# 1))
        (.div64 (.add64 (.f64 wOne64) (v# 0)) (.sub64 (.f64 wOne64) (v# 0)))) f slow
    (atRestIR slow f) name

/-- **The program in the mode `m` is the model.** -/
theorem atFn_runM (m : Mode) (W : Words) (f : Fn1) (slow name : String) :
    (atFn W f slow name).runM m = lkShell m W atTest (atArg m) (f.runM m) (atRest m (f.runM m)) :=
  lkFn_runM m W f slow name (fun _ => rfl) (fun _ => rfl) (fun x => atRestIR_evalM m slow f x)

/-- The polynomial `w + w²·(q0 + w·q1)` at `w`. -/
def polyIR (W : Words) {Γ : List Ty} (w : Exp Γ .f64) : Exp Γ .f64 :=
  .fma64 (.mul64 w w) (.fma64 w (.f64 W.q1) (.f64 W.q0)) w

/-- `T`, the exponent and the table, of the word `iv` with the row `ix`. -/
def tabIR (W : Words) {Γ : List Ty} (iv : Exp Γ .u64) (ix : Exp Γ .u32) : Exp Γ .f64 :=
  .fma64 (.cvt64 (.shr iv 52)) (.f64 W.k) (.ofBits64 (.table "" W.tab (.or ix (.word 1#32))))

/-- `w = z·P[j] - λ`. -/
def argIR (W : Words) {Γ : List Ty} (iv : Exp Γ .u64) (ix : Exp Γ .u32) : Exp Γ .f64 :=
  .fma64 (.ofBits64 (.or (.and iv (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64)))
    (.ofBits64 (.table "" W.tab ix)) (.f64 W.nlam)

/-- The context after the kernel: `q, T, t, s, iy, ix, iw, iv, xd`, then `ux, x`. -/
abbrev DfCtx : List Ty := [.f64, .f64, .f64, .f64, .u32, .u32, .u64, .u64, .f64, .u32, .f32]

/-- The kernel of `log(1 + x)/2 - log(1 - x)/2`, `T + q`, in front of `body`. -/
def dfKerIR (W : Words) (body : Exp DfCtx .f32) : Exp [.u32, .f32] .f32 :=
  .note (.rem "artanh x = log(1 + x)/2 - log(1 - x)/2, both arguments exact in binary64, by") <|
  .note (.rem "the kernel of the logarithms with the 1/2 in its constants. v = 2^e * z, z in") <|
  .note (.rem "[1, 2); 2j picks the table row of z's top 8 fraction bits") <|
  .let_ "xd" (.ext (v# 1))
  (.let_ "iv" (.bits64 (.add64 (.f64 wOne64) (v# 0)))
  (.let_ "iw" (.bits64 (.sub64 (.f64 wOne64) (v# 1)))
  (.let_ "ix" (.and (.trunc (.shr (v# 1) 43)) (.word 510#32))
  (.let_ "iy" (.and (.trunc (.shr (v# 1) 43)) (.word 510#32))
  (.note (.rem "s, t = z * P[j] - 1/2, small arguments near 0") <|
   -- [s, iy, ix, iw, iv, xd, ux, x]
   .let_ "s" (argIR W (v# 3) (v# 1))
  (.let_ "t" (argIR W (v# 3) (v# 1))
  (.note (.rem "the exponents and the logarithms of the table; the two polynomials") <|
   .let_ "T" (.sub64 (tabIR W (v# 5) (v# 3)) (tabIR W (v# 4) (v# 2)))
  (.let_ "q" (.sub64 (polyIR W (v# 2)) (polyIR W (v# 1))) body))))))))

/-- `atanhf` by the difference of two logarithms. -/
def atdFn (W : Words) (f : Fn1) (slow name : String) : Fn1 where
  name := name
  body := .let_ "ux" (.bits (v# 0))
    (.ite (.expect atTestIR true)
      (dfKerIR W
       (.note (.rem "a <= artanh x <= b: if both round to the same float, that is the answer") <|
        .let_ "y" (.rnd (.add64 (.sub64 (v# 1) (.f64 wBr)) (v# 0)))
        (.ite (.expect (.lt (v# 0) (.rnd (.add64 (.add64 (v# 2) (.f64 wBr)) (v# 1)))) false)
          (slowIR slow f (v# 11)) (v# 0))))
      (atRestIR slow f))

section
variable (m : Mode) (W : Words) {Γ : List Ty} (ρ : Env Γ)

theorem argIR_evalM (iv : Exp Γ .u64) (ix : Exp Γ .u32) :
    (argIR W iv ix).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      fma64M m (sigF (iv.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ))
        (tabAt W.tab (ix.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)) (f64w W.nlam) := rfl

theorem tabIR_evalM (iv : Exp Γ .u64) (ix : Exp Γ .u32) :
    (tabIR W iv ix).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      fma64M m (cvt64M m (iv.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ >>> 52)) (f64w W.k)
        (tabAt W.tab (ix.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ ||| 1#32)) := rfl

theorem polyIR_evalM (w : Exp Γ .f64) :
    (polyIR W w).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lkPM m W (w.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

end

/-- **The program in the mode `m` is the model.** -/
theorem atdFn_runM (m : Mode) (W : Words) (f : Fn1) (slow name : String) :
    (atdFn W f slow name).runM m = atdShell m W (f.runM m) (atRest m (f.runM m)) := by
  funext x
  have h1 := atRestIR_evalM m slow f x
  unfold F32.wordOf at h1
  unfold atdFn Fn1.runM
  simp only [dfKerIR, Exp.evalM, Env.get, h1, argIR_evalM, tabIR_evalM, polyIR_evalM, slowIR_evalM]
  rfl

/-! ## The inputs -/

/-- The words of a range of `|x|`. -/
theorem range_word {x : Binary32} {a b : ℕ} (ha : 2 ^ 23 ≤ a) (hb : a + b < 2 ^ 31)
    (h : ((F32.wordOf x &&& 0x7fffffff#32) - BitVec.ofNat 32 a).toNat < b) :
    a ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < a + b := by
  have e : a % 2 ^ 32 = a := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, F32.ax_toNat, BitVec.toNat_ofNat, e] at h
  have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  omega

theorem abs_ge_of {x : Binary32} (hx : F32.Fin32 x) {a : ℕ} (ha : 2 ^ 23 ≤ a)
    (h : a ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : F32.wordAbs32 a ≤ |F32.val x| := by
  rw [F32.abs_val_word hx (by omega)]
  rcases Nat.lt_or_ge a (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (F32.wordAbs32_lt h').le
  · rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 = a by omega]

theorem abs_le_of_word {x : Binary32} (hx : F32.Fin32 x) {a : ℕ}
    (h0 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ a) : |F32.val x| ≤ F32.wordAbs32 a := by
  rw [F32.abs_val_word hx h0]
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) a with h' | h'
  · exact (F32.wordAbs32_lt h').le
  · rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 = a by omega]

/-- Where the test holds: `|x| ≤ 1 - 2^-24`, and `x ≠ 0`. -/
theorem atTest_spec {x : Binary32} (h : atTest x = true) :
    F32.Fin32 x ∧ |F32.val x| ≤ 1 - 1 / 2 ^ 24 ∧ F32.val x ≠ 0 := by
  unfold atTest at h
  rw [decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := range_word (a := 0x3d000000) (b := 0x02800000) (by norm_num) (by norm_num) h
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  refine ⟨hx, ?_, (F32.val_word_sign x hx).2.2.1 (by omega)⟩
  refine (abs_le_of_word hx (a := 0x3f7fffff) (by omega) (by omega)).trans (le_of_eq ?_)
  unfold F32.wordAbs32; norm_num

/-- There `|x| ≥ 2^-5`. -/
theorem atTest_big {x : Binary32} (h : atTest x = true) : 1 / 2 ^ 5 ≤ |F32.val x| := by
  obtain ⟨hx, -, -⟩ := atTest_spec h
  unfold atTest at h
  rw [decide_eq_true_eq] at h
  obtain ⟨h2, -⟩ := range_word (a := 0x3d000000) (b := 0x02800000) (by norm_num) (by norm_num) h
  refine (le_of_eq ?_).trans (abs_ge_of hx (by norm_num) h2)
  unfold F32.wordAbs32; norm_num

/-- There `|artanh x| ≥ |x| ≥ 2^-5`. -/
theorem atTest_ge {x : Binary32} (h : atTest x = true) : 1 / 2 ^ 5 ≤ |Real.artanh (F32.val x)| := by
  obtain ⟨hx, h1, -⟩ := atTest_spec h
  have h5 := atTest_big h
  have h3 := le_artanh (abs_nonneg (F32.val x)) (by linarith only [h1])
  refine h5.trans (h3.trans ?_)
  rcases abs_cases (F32.val x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · exact le_abs_self _
  · rw [artanh_odd]; exact neg_le_abs _

/-- The sum or difference `y = 1 ± x ≥ 2^-24`, rounded. -/
private theorem near_one {r y : ℝ} (hy : 1 / 2 ^ 24 ≤ y) (h : |r - y| ≤ 2 * u * |y| + 2 * η) :
    |r - y| ≤ 1 / 2 ^ 51 * y := by
  refine h.trans ?_
  rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hy), u_val]
  linarith only [η_le, hy, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 52 * (1 / 2 ^ 24) by norm_num]

/-- **The argument**: `log v` within `2^-48` of `2·artanh x`. -/
theorem atArg_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h : |F32.val x| ≤ 1 - 1 / 2 ^ 24) :
    Fin64 (atArg m x) ∧ 1 / 2 ^ 27 ≤ val (atArg m x) ∧ val (atArg m x) ≤ 2 ^ 27 ∧
      |Real.log (val (atArg m x)) - 2 * Real.artanh (F32.val x)| ≤ 1 / 2 ^ 48 := by
  obtain ⟨x1, x2⟩ := abs_le.1 h
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  have v1' : val (f64w wOne64) = 1 := by rw [v1]; norm_num
  have aX : |val (extM m x)| ≤ 1 := by
    rw [vX]; linarith only [h, show (0 : ℝ) < 1 / 2 ^ 24 by norm_num]
  have a1 : |val (f64w wOne64)| ≤ 1 := by rw [v1', abs_one]
  have b1023 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  obtain ⟨fp, ep, -⟩ := rm_add m f1 fX a1 aX (by norm_num)
  obtain ⟨fq, eq⟩ := subM_err m f1 fX (by
    have := abs_sub (val (f64w wOne64)) (val (extM m x))
    refine this.trans (le_trans ?_ b1023); linarith only [a1, aX])
  rw [v1', vX] at ep eq
  have p1 : (1 : ℝ) / 2 ^ 24 ≤ 1 + F32.val x := by linarith only [x1]
  have q1 : (1 : ℝ) / 2 ^ 24 ≤ 1 - F32.val x := by linarith only [x2]
  have ep' := near_one p1 ep
  have eq' := near_one q1 eq
  set p := val (add64M m (f64w wOne64) (extM m x))
  set q := val (sub64M m (f64w wOne64) (extM m x))
  obtain ⟨p2, p3⟩ := abs_le.1 ep'
  obtain ⟨q2, q3⟩ := abs_le.1 eq'
  have k : (0 : ℝ) < 1 / 2 ^ 51 := by norm_num
  have p4 : 1 / 2 ^ 25 ≤ p := by linarith only [p2, p1]
  have q4 : 1 / 2 ^ 25 ≤ q := by linarith only [q2, q1]
  have p5 : p ≤ 2 := by linarith only [p3, x2]
  have q5 : q ≤ 2 := by linarith only [q3, x1]
  have pp : 0 < p := lt_of_lt_of_le (by norm_num) p4
  have qp : 0 < q := lt_of_lt_of_le (by norm_num) q4
  have d1 : p / q ≤ 2 ^ 26 := by
    rw [div_le_iff₀ qp]; linarith only [p5, q4]
  have d2 : 1 / 2 ^ 26 ≤ p / q := by
    rw [le_div_iff₀ qp]; linarith only [q5, p4]
  have dp : 0 < p / q := div_pos pp qp
  obtain ⟨fv, ev⟩ := divM_err m fp fq qp.ne' (by
    rw [abs_of_pos dp]
    refine d1.trans ?_
    have : (2 : ℝ) ^ (26 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this)
  have ev' : |val (atArg m x) - p / q| ≤ 1 / 2 ^ 51 * (p / q) := by
    refine ev.trans ?_
    rw [abs_of_pos dp, u_val]
    linarith only [η_le, d2, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 52 * (1 / 2 ^ 26) by norm_num]
  obtain ⟨w1, w2⟩ := abs_le.1 ev'
  refine ⟨fv, by linarith only [w1, d2], by linarith only [w2, d1], ?_⟩
  have l1 := log_near dp (by norm_num) ev'
  have l2 := log_near (lt_of_lt_of_le (by norm_num) p1) (by norm_num) ep'
  have l3 := log_near (lt_of_lt_of_le (by norm_num) q1) (by norm_num) eq'
  rw [Real.log_div pp.ne' qp.ne'] at l1
  rw [artanh_eq_logs (by linarith only [x1]) (by linarith only [x2])]
  rw [abs_le] at l1 l2 l3 ⊢
  constructor <;> linarith only [l1.1, l1.2, l2.1, l2.2, l3.1, l3.2,
    show 3 * (2 * ((1 : ℝ) / 2 ^ 51)) ≤ 1 / 2 ^ 48 by norm_num]

/-! ## The program's results -/

/-- What the arm of the small arguments of `atanhf` needs: `2^-12 ≤ |x| ≤ 1/16`, and Taylor's polynomial. -/
theorem at_small {x : Binary32} (hx : F32.Fin32 x)
    (h2 : ((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x03800000#32).toNat) :
    1 / 2 ^ 12 ≤ |F32.val x| ∧ |F32.val x| ≤ 1 / 16 ∧
      |F32.val x + F32.val x ^ 3 * (((1 / 3 : ℚ) : ℝ) + ((1 / 5 : ℚ) : ℝ) * F32.val x ^ 2 +
        ((1 / 7 : ℚ) : ℝ) * F32.val x ^ 4 + ((1 / 9 : ℚ) : ℝ) * F32.val x ^ 6) -
          Real.artanh (F32.val x)| ≤ |F32.val x| * (((1 / 2 ^ 44 : ℚ) : ℝ) * (3 / 4)) ∧
      |((1 / 3 : ℚ) : ℝ) + ((1 / 5 : ℚ) : ℝ) * F32.val x ^ 2 + ((1 / 7 : ℚ) : ℝ) * F32.val x ^ 4 +
        ((1 / 9 : ℚ) : ℝ) * F32.val x ^ 6| ≤ 1 := by
  obtain ⟨k1, k2⟩ := range_word (a := 0x39800000) (b := 0x03800000) (by norm_num) (by norm_num) h2
  have lx : 1 / 2 ^ 12 ≤ |F32.val x| := by
    have := abs_ge_of hx (by norm_num) k1
    refine le_trans (le_of_eq ?_) this
    unfold F32.wordAbs32; norm_num
  have ux : |F32.val x| ≤ 1 / 2 ^ 5 := by
    have := abs_le_of_word hx (a := 0x3d000000) (by omega) (by omega)
    refine this.trans (le_of_eq ?_)
    unfold F32.wordAbs32; norm_num
  have ux' : |F32.val x| ≤ 1 / 16 := ux.trans (by norm_num)
  have x2 : F32.val x ^ 2 ≤ 1 / 2 ^ 10 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) ux 2).trans (by norm_num)
  have x20 : 0 ≤ F32.val x ^ 2 := sq_nonneg _
  have x4 : F32.val x ^ 4 ≤ 1 := by
    rw [show F32.val x ^ 4 = (F32.val x ^ 2) ^ 2 by ring]
    exact pow_le_one₀ x20 (by linarith only [x2])
  have x6 : F32.val x ^ 6 ≤ 1 := by
    rw [show F32.val x ^ 6 = (F32.val x ^ 2) ^ 3 by ring]
    exact pow_le_one₀ x20 (by linarith only [x2])
  have x40 : 0 ≤ F32.val x ^ 4 := by positivity
  have x60 : 0 ≤ F32.val x ^ 6 := by positivity
  have x10 : F32.val x ^ 10 ≤ 1 / 2 ^ 50 := by
    rw [show F32.val x ^ 10 = (F32.val x ^ 2) ^ 5 by ring]
    exact (pow_le_pow_left₀ x20 x2 5).trans (by norm_num)
  refine ⟨lx, ux', ?_, ?_⟩
  · have t := artanh_taylor ux'
    push_cast
    refine t.trans ?_
    rw [← mul_assoc, mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith only [x10, show 2 * ((1 : ℝ) / 2 ^ 50) ≤ 1 / 2 ^ 44 * (3 / 4) by norm_num]
  · push_cast
    rw [abs_le]; constructor <;> linarith only [x2, x20, x4, x6, x40, x60]

/-- **The inputs outside the kernel's range.** -/
theorem atRest_isRound (m : Mode) {f : Binary32 → Binary32} {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) (hf : F32.IsRound m (Real.artanh (F32.val x)) (f x)) :
    F32.IsRound m (Real.artanh (F32.val x)) (atRest m f x) := by
  unfold atRest
  split_ifs with h2 h3
  · obtain ⟨lx, ux, hF, hP⟩ := at_small hx h2
    exact oddArm_isRound m (q1 := 1 / 3) (q2 := 1 / 5) (q3 := 1 / 7) (q4 := 1 / 9)
      (e := 1 / 2 ^ 44) (F := Real.artanh) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) hx lx ux hF hP hf
  · rw [F32.ax_toNat, show (0x39800000#32).toNat = 0x39800000 from rfl] at h3
    have hv := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 h3
    rw [show F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 by unfold F32.wordAbs32; norm_num] at hv
    obtain ⟨cf, cv⟩ : F32.Fin32 (ExecFloat.Binary.ofNatBits wTc : Binary32) ∧
        F32.val (ExecFloat.Binary.ofNatBits wTc : Binary32) = 1 / 2 ^ 26 := by
      have := F32.of_decodes (w := wTc) (q := 1 / 2 ^ 26) (by decide +kernel); simpa using this
    obtain ⟨wf, wv⟩ := cpWTinyAt
    have ha := abs_pos.2 h0
    obtain ⟨yf, yv⟩ := F32.mul_short_exact m hx wf (C := 2 ^ 26 + 1) (e := -26)
      (by rw [wv]; norm_num) (by norm_num) (by norm_num) (by rw [wv]; norm_num [abs_le])
      (hv.trans (by norm_num))
    have hy : |val (mul64M m (extM m x) (f64w wTinyAt))| = |F32.val x| * (1 + 1 / 2 ^ 26) := by
      rw [yv, wv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 26)]
    refine F32.isRound_fma m hx cf yf (by rw [yv, wv, cv]; ring) ?_ ?_ (cpTiny_atanh m hx h0 hv)
    · rw [hy]; exact (F32.min_le_abs_val hx h0).trans (by linarith only [ha])
    · rw [hy]; linarith only [hv]
  · exact hf

/-- From 1 up, at the infinities and NaN the other inputs are `f`'s. -/
theorem atRest_else (m : Mode) (f : Binary32 → Binary32) {x : Binary32}
    (h : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : atRest m f x = f x := by
  unfold atRest
  have h3 : ¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := by
    rw [F32.ax_toNat, show (0x39800000#32).toNat = 0x39800000 from rfl]; omega
  rw [ite_eq_right fun h2 => ?_, ite_eq_right h3]
  obtain ⟨k1, k2⟩ := range_word (a := 0x39800000) (b := 0x03800000) (by norm_num) (by norm_num) h2
  omega

/-- `±0`. -/
theorem atRest_zero (m : Mode) (f : Binary32 → Binary32) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x = 0) : atRest m f x = x := by
  have hz := F32.word_zero hx h0
  have hw := F32.bits32_lt x
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  have e : atRest m f x = F32.tinyF m (ExecFloat.Binary.ofNatBits wTc) x := by
    unfold atRest
    have h3 : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := by
      rw [F32.ax_toNat, hz]; decide
    rw [ite_eq_right fun h2 => ?_, ite_eq_left h3]
    obtain ⟨k1, k2⟩ := range_word (a := 0x39800000) (b := 0x03800000) (by norm_num) (by norm_num) h2
    omega
  rw [e]
  rcases hx' with rfl | rfl <;> cases m <;> float_decide [F32.tinyF, wTc]

/-- Where the test fails from 1 up, at the infinities, NaN and `±0`. -/
private theorem atTest_not {x : Binary32} (h : ¬ (F32.Fin32 x ∧ |F32.val x| < 1 ∧ F32.val x ≠ 0)) :
    atTest x = false := by
  rw [Bool.eq_false_iff]
  intro ht
  obtain ⟨a, b, c⟩ := atTest_spec ht
  exact h ⟨a, b.trans_lt (by norm_num), c⟩

/-- `|x| ≥ 1`, infinities and NaN by the word. -/
private theorem one_word {x : Binary32} (h : ¬ (F32.Fin32 x ∧ |F32.val x| < 1)) :
    0x3f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  by_contra hc
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  refine h ⟨hx, ?_⟩
  have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 (not_le.1 hc)
  rwa [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at this

/-- **The rounding of `artanh x`**, where `f x` is. -/
theorem atShell_isRound (m : Mode) {W : Words} (h : OK (1 / 2) W) {f : Binary32 → Binary32}
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hf : F32.IsRound m (Real.artanh (F32.val x)) (f x)) :
    F32.IsRound m (Real.artanh (F32.val x)) (lkShell m W atTest (atArg m) f (atRest m f) x) := by
  cases ht : atTest x with
  | true =>
    obtain ⟨-, h1, -⟩ := atTest_spec ht
    obtain ⟨fv, v1, v2, hv⟩ := atArg_spec m hx h1
    have a1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 ^ 27 := by
      rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
    have a2 : (2 : ℝ) ^ 27 < 2 ^ (129 : ℤ) := by norm_num
    refine lkShell_isRound m h ht fv (a1.trans v1) (v2.trans_lt a2) ?_ hf
    rw [abs_le] at hv ⊢
    constructor <;> linarith only [hv.1, hv.2, show (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 ^ 43 by norm_num]
  | false => rw [lkShell_rest m W _ f _ ht]; exact atRest_isRound m hx h0 hf

/-- For `|x| ≥ 1`, infinities and NaN the program is `f`. -/
theorem atShell_else (m : Mode) (W : Words) (f : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ |F32.val x| < 1)) : lkShell m W atTest (atArg m) f (atRest m f) x = f x := by
  rw [lkShell_rest m W _ f _ (atTest_not fun h' => h ⟨h'.1, h'.2.1⟩)]
  exact atRest_else m f (one_word h)

/-- The zeros. -/
theorem atShell_zero (m : Mode) (W : Words) (f : Binary32 → Binary32) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x = 0) : lkShell m W atTest (atArg m) f (atRest m f) x = x := by
  rw [lkShell_rest m W _ f _ (atTest_not fun h' => h'.2.2 h0)]
  exact atRest_zero m f hx h0

/-! ## The difference of two logarithms -/

/-- `1 ± x` is exact: a multiple of `2^-35` up to 2, for `2^-12 ≤ |x| ≤ 1`. -/
theorem one_pm_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h5 : 1 / 2 ^ 12 ≤ |F32.val x|)
    (h1' : |F32.val x| ≤ 1) :
    (Fin64 (add64M m (f64w wOne64) (extM m x)) ∧
      val (add64M m (f64w wOne64) (extM m x)) = 1 + F32.val x) ∧
    (Fin64 (sub64M m (f64w wOne64) (extM m x)) ∧
      val (sub64M m (f64w wOne64) (extM m x)) = 1 - F32.val x) := by
  obtain ⟨M, e, hMe, hM, -⟩ := F32.onGrid_val hx
  -- the exponent of `x` is at least -35
  have he : -35 ≤ e := by
    by_contra hc
    have a : |(M : ℝ)| ≤ 2 ^ 24 := by
      have : |M| ≤ 2 ^ 24 := by omega
      exact_mod_cast this
    have b : (2 : ℝ) ^ e ≤ 2 ^ (-36 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have c : |F32.val x| < 1 / 2 ^ 12 := by
      rw [hMe, abs_mul, abs_of_pos (two_zpow_pos e)]
      have hM' : |(M : ℝ)| < 2 ^ 24 := by
        have : |M| < 2 ^ 24 := by omega
        exact_mod_cast this
      calc |(M : ℝ)| * 2 ^ e < 2 ^ 24 * 2 ^ e := mul_lt_mul_of_pos_right hM' (two_zpow_pos e)
        _ ≤ 2 ^ 24 * 2 ^ (-36 : ℤ) := mul_le_mul_of_nonneg_left b (by norm_num)
        _ = 1 / 2 ^ 12 := by norm_num
    linarith only [c, h5]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e + 35 by omega)
  have hN : F32.val x = ((M * 2 ^ n : ℤ) : ℝ) * 2 ^ (-35 : ℤ) := by
    rw [hMe, show e = (n : ℤ) + -35 by omega, zpow_add₀ (by norm_num)]
    push_cast; rw [zpow_natCast]; ring
  have hb : |M * 2 ^ n| ≤ 2 ^ 35 := by
    rw [hN, abs_mul, abs_of_pos (two_zpow_pos _)] at h1'
    have : |((M * 2 ^ n : ℤ) : ℝ)| ≤ 2 ^ 35 := by
      have h2 := mul_le_mul_of_nonneg_right h1' (show (0 : ℝ) ≤ 2 ^ 35 by norm_num)
      rw [mul_assoc, show (2 : ℝ) ^ (-35 : ℤ) * 2 ^ 35 = 1 by norm_num, mul_one, one_mul] at h2
      exact h2
    exact_mod_cast this
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  have v1' : val (f64w wOne64) = 1 := by rw [v1]; norm_num
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rwa [zpow_one] at this
  obtain ⟨x1, x2⟩ := abs_le.1 h1'
  obtain ⟨n1, n2⟩ := abs_le.1 hb
  constructor
  · have := addM_exact m f1 fX (by
      rw [v1', vX]; exact (abs_le.2 ⟨by linarith only [x1], by linarith only [x2]⟩).trans big)
      (by
        rw [v1', vX, hN]
        refine ⟨2 ^ 35 + M * 2 ^ n, -35, ?_, ?_, by norm_num⟩
        · push_cast; norm_num; ring
        · rw [abs_lt]; constructor <;> linarith only [n1, n2])
    rwa [v1', vX] at this
  · have := subM_exact m f1 fX (by
      rw [v1', vX]; exact (abs_le.2 ⟨by linarith only [x2], by linarith only [x1]⟩).trans big)
      (by
        rw [v1', vX, hN]
        refine ⟨2 ^ 35 - M * 2 ^ n, -35, ?_, ?_, by norm_num⟩
        · push_cast; norm_num; ring
        · rw [abs_lt]; constructor <;> linarith only [n1, n2])
    rwa [v1', vX] at this

/-- **The rounding of `artanh x`**, where `f x` is. -/
theorem atdShell_isRound (m : Mode) {W : Words} (h : OK (1 / 2) W) {f : Binary32 → Binary32}
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hf : F32.IsRound m (Real.artanh (F32.val x)) (f x)) :
    F32.IsRound m (Real.artanh (F32.val x)) (atdShell m W f (atRest m f) x) := by
  unfold atdShell
  split_ifs with ht
  · obtain ⟨-, h1, -⟩ := atTest_spec ht
    have hb := atTest_big ht
    obtain ⟨⟨fv, vv⟩, fw, vw⟩ := one_pm_exact m hx (hb.trans' (by norm_num))
      (h1.trans (by norm_num))
    obtain ⟨x1, x2⟩ := abs_le.1 h1
    have a1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 ^ 24 := by
      rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
    have a2 : (2 : ℝ) < 2 ^ (129 : ℤ) := by norm_num
    dsimp only
    split_ifs with h3
    · exact hf
    · refine df_isRound m h fv ?_ ?_ fw ?_ ?_ ?_ h3
      · rw [vv]; exact a1.trans (by linarith only [x1])
      · rw [vv]; exact lt_of_le_of_lt (by linarith only [x2]) a2
      · rw [vw]; exact a1.trans (by linarith only [x2])
      · rw [vw]; exact lt_of_le_of_lt (by linarith only [x1]) a2
      · rw [vv, vw, artanh_eq_logs (by linarith only [x1]) (by linarith only [x2])]; ring
  · exact atRest_isRound m hx h0 hf

theorem atdShell_else (m : Mode) (W : Words) (f : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ |F32.val x| < 1)) : atdShell m W f (atRest m f) x = f x := by
  unfold atdShell
  rw [atTest_not fun h' => h ⟨h'.1, h'.2.1⟩, ite_eq_right Bool.false_ne_true]
  exact atRest_else m f (one_word h)

theorem atdShell_zero (m : Mode) (W : Words) (f : Binary32 → Binary32) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : atdShell m W f (atRest m f) x = x := by
  unfold atdShell
  rw [atTest_not fun h' => h'.2.2 h0, ite_eq_right Bool.false_ne_true]
  exact atRest_zero m f hx h0

end Mathri.Asinh.Tab
