/-
The two ends of `mathri_sinhf_cr`, `mathri_coshf_cr` and `mathri_tanhf_cr` with FMA (docs/sinhf.md), by one
binary32 FMA `a + a·c` with no branch between them (`endIR`):

|         | `0 < |x| < 2^-12`      | from the threshold up, finite |
|---------|------------------------|-------------------------------|
| `sinhf` | `x + x·2^-28`          | `±(2^100 + 2^227)`, overflow  |
| `coshf` | `1 + 2^-28`            | `2^100 + 2^227`, overflow     |
| `tanhf` | `x - x·2^-28`          | `±(1 - 2^-28)`                |

Each rounds as the function does in every mode. Inputs of every magnitude are mostly of these two kinds,
and a branch between them is a misprediction on every other input. `±0`, `±∞`, NaN and the inputs between the
fast paths and the threshold are left to the program `slow`, a cold call. With `inf` the overflow gives `±∞`
in every mode, as `_pN` promises.
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.Exp2.F32.CR.RedM
public import Mathri.F32.TinyFma
public import Mathri.Sinh.F32.CR.CellPoly.Spec
import Mathri.Sinh.F32.CR.CellPoly.Tiny
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Dual
import Mathri.F32.InMin
import Mathri.F32.Decode
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Sinh.Ends

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The words: the gap `lo ≤ |x| < lo + len` of `slow`; `c` and `a` of the large inputs. -/
structure W where
  kind : HKind
  lo : ℕ
  len : ℕ
  c : ℕ
  a : ℕ

def sinhW : W := ⟨.sinh, 0x42b00000, 0x2d4fd, 0x7f000000, 0x71800000⟩
def coshW : W := ⟨.cosh, 0x42b00000, 0x2d4fd, 0x7f000000, 0x71800000⟩
def tanhW : W := ⟨.tanh, 0x41000000, 0x200000, 0xb1800000, 0x3f800000⟩

/-- `c` of the tiny inputs, `±2^-28`. -/
def W.cT (w : W) : ℕ := match w.kind with
  | .tanh => 0xb1800000
  | _ => 0x31800000

/-- The sign of `x` on the word `a`. -/
def sgnW (ux : BitVec 32) (a : ℕ) : Binary32 :=
  ExecFloat.Binary.ofNatBits ((ux &&& 0x80000000#32) ||| BitVec.ofNat 32 a).toNat

/-- The large inputs' `a`. -/
def W.big (w : W) (a : ℕ) (ux : BitVec 32) : Binary32 := match w.kind with
  | .cosh => f32w a
  | _ => sgnW ux a

/-- The tiny inputs' `a`. -/
def W.small (w : W) (x : Binary32) : Binary32 := match w.kind with
  | .cosh => f32w 0x3f800000
  | _ => x

/-- The model. -/
def endF (w : W) (inf : Bool) (m : Mode) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if (ax - BitVec.ofNat 32 w.lo).toNat < (BitVec.ofNat 32 w.len).toNat then slow x
  else if (ax - 1#32).toNat < (0x7f7fffff#32).toNat then
    let t := ax.toNat < (0x39800000#32).toNat
    let y := F32.tinyF m (if t then f32w w.cT else f32w w.c) (if t then w.small x else w.big w.a ux)
    if inf then (if t then y else w.big 0x7f800000 ux) else y
  else slow x

/-- `slow` as a cold function, on `e`. -/
def coldCall {Γ : List Ty} (slow : Fn1) (e : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32]) (params := ["x"]) ((slow.name.drop 7).toString ++ "_slow") .cold slow.body
    (.tcons e .tnil)

/-- `W.big`; `ux` in variable `i`. -/
def W.bigIR (w : W) (a : ℕ) {Γ : List Ty} (ux : Exp Γ .u32) : Exp Γ .f32 := match w.kind with
  | .cosh => .f32 a
  | _ => .ofBits (.or (.and ux (.word 0x80000000#32)) (.word (BitVec.ofNat 32 a)))

/-- `±∞`. -/
def W.infIR (w : W) {Γ : List Ty} (ux : Exp Γ .u32) : Exp Γ .f32 := match w.kind with
  | .cosh => .ofBits (.word 0x7f800000#32)
  | _ => .ofBits (.or (.and ux (.word 0x80000000#32)) (.word 0x7f800000#32))

def W.smallIR (w : W) {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .f32 := match w.kind with
  | .cosh => .f32 0x3f800000
  | _ => x

/-- The program, in the context `[ux, x]`. -/
def endIR (w : W) (inf : Bool) (slow : Fn1) : Exp [.u32, .f32] .f32 :=
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.note (.rem "Between the fast path and the threshold of the large inputs: the slow program.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 32 w.lo))) (.word (BitVec.ofNat 32 w.len))) false)
    (coldCall slow (v# 2))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.note (.rem "Tiny and large inputs, by one a + a*c with no branch between them: the cell of") <|
    .note (.rem "the result, rounded once in the caller's mode.") <|
    -- big: [big, ax, ux, x]
    .let_ "big" (w.bigIR w.a (v# 1))
    (.let_ "a" (.ite (.ult (v# 1) (.word 0x39800000#32)) (w.smallIR (v# 3)) (v# 0))
    -- c: [c, a, big, ax, ux, x]
    (.let_ "c" (.ite (.ult (v# 2) (.word 0x39800000#32)) (.f32 w.cT) (.f32 w.c))
    (if inf then
      .let_ "y" (.fma (v# 1) (v# 0) (v# 1))
      (.let_ "inf" (w.infIR (v# 5))
      (.ite (.ult (v# 5) (.word 0x39800000#32)) (v# 1) (v# 0)))
    else .fma (v# 1) (v# 0) (v# 1)))))
    (.note (.rem "0, infinity and NaN.") (coldCall slow (v# 2)))))

theorem endIR_evalM (w : W) (inf : Bool) (slow : Fn1) (m : Mode) (x : Binary32) :
    (endIR w inf slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      endF w inf m (slow.runM m) x := by
  obtain ⟨kind, lo, len, c, a⟩ := w
  unfold endIR endF F32.tinyF
  cases kind <;> cases inf <;>
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, W.bigIR, W.infIR, W.smallIR, W.big, W.small, sgnW,
      Bool.false_eq_true, ite_true, ite_false] <;>
    rfl

/-! ## The roundings -/

private theorem cUp : F32.Fin32 (f32w 0x31800000) ∧ F32.val (f32w 0x31800000) = 1 / 2 ^ 28 := by
  have := F32.of_decodes (w := 0x31800000) (q := 1 / 2 ^ 28) (by decide +kernel); simpa using this

private theorem cDn : F32.Fin32 (f32w 0xb1800000) ∧ F32.val (f32w 0xb1800000) = -(1 / 2 ^ 28) := by
  have := F32.of_decodes (w := 0xb1800000) (q := -(1 / 2 ^ 28)) (by decide +kernel); simpa using this

private theorem abs_ge_two {x : Binary32} (hx : F32.Fin32 x)
    (h : 2 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : 2 ^ (-148 : ℤ) ≤ |F32.val x| := by
  have := F32.abs_ge_word hx (k := 2) (by norm_num) h
  refine le_trans (le_of_eq ?_) this
  rw [show (-148 : ℤ) = 1 + -149 by norm_num, zpow_add₀ (by norm_num)]; norm_num

/-- **The tiny inputs** of `sinh` and `tanh`. -/
private theorem tiny_odd (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.sinh (F32.val x)) (F32.tinyF m (f32w 0x31800000) x) ∧
      F32.IsRound m (Real.tanh (F32.val x)) (F32.tinyF m (f32w 0xb1800000) x) := by
  have hl := F32.min_le_abs_val hx h0
  have hlt : |F32.val x| < 1 := h1.trans (by norm_num)
  have ha := abs_pos.2 h0
  constructor
  · obtain ⟨cf, cv⟩ := hcpWUp
    obtain ⟨yf, yv⟩ := F32.mul_short_exact m hx cf (C := 2 ^ 28 + 1) (e := -28) (by rw [cv]; norm_num)
      (by norm_num) (by norm_num) (by rw [cv]; norm_num [abs_le]) hlt
    have hy : |val (mul64M m (extM m x) (f64w wHUp))| = |F32.val x| * (1 + 1 / 2 ^ 28) := by
      rw [yv, cv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 28)]
    refine F32.isRound_fma m hx cUp.1 yf (by rw [yv, cv, cUp.2]; ring) ?_ ?_ (hcpTiny_sinh m hx h0 h1) ?_
    · rw [hy]; exact hl.trans (by linarith only [ha])
    · rw [hy]; linarith only [h1]
    · rw [Real.abs_sinh]
      linarith only [(hcp_sinh_tiny ha h1).2, h1]
  · obtain ⟨cf, cv⟩ := hcpWDn
    obtain ⟨yf, yv⟩ := F32.mul_short_exact m hx cf (C := 2 ^ 28 - 1) (e := -28) (by rw [cv]; norm_num)
      (by norm_num) (by norm_num) (by rw [cv]; norm_num [abs_le]) hlt
    have hy : |val (mul64M m (extM m x) (f64w wHDn))| = |F32.val x| * (1 - 1 / 2 ^ 28) := by
      rw [yv, cv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 28)]
    have hT := hcpTiny_tanh m hx h0 h1
    by_cases h2 : 2 ^ (-148 : ℤ) ≤ |F32.val x|
    · refine F32.isRound_fma m hx cDn.1 yf (by rw [yv, cv, cDn.2]; ring) ?_ ?_ hT ?_
      · rw [hy, show (-149 : ℤ) = -148 - 1 by norm_num, zpow_sub₀ (by norm_num), zpow_one]
        generalize (2 : ℝ) ^ (-148 : ℤ) = q at h2 ⊢
        linarith only [h2, ha]
      · rw [hy]; linarith only [h1, ha]
      · exact (Real.abs_tanh_lt_one _).le
    -- the least subnormals, whose result can be 0
    · have hw := F32.bits32_lt x
      have h149 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 := by
        by_contra hc
        exact h2 (abs_ge_two hx (not_lt.1 hc))
      have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 :=
        fun h => h0 ((F32.val_word_sign x hx).2.2.2 h)
      have hx' : x = f32w 1 ∨ x = f32w 0x80000001 := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
        · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
        · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
      have e : F32.tinyF m (f32w 0xb1800000) x = rndM m (mul64M m (extM m x) (f64w wHDn)) := by
        rcases hx' with rfl | rfl <;> cases m <;>
          float_decide [F32.tinyF, f32w, rndM, mul64M, extM, f64w, wHDn]
      rw [e]; exact hT

/-- **The tiny inputs** of `cosh`. -/
private theorem tiny_even (m : Mode) {x : Binary32} (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.cosh (F32.val x)) (F32.tinyF m (f32w 0x31800000) (f32w 0x3f800000)) := by
  have e : F32.tinyF m (f32w 0x31800000) (f32w 0x3f800000) = rndM m (f64w wHUp) := by
    cases m <;> float_decide [F32.tinyF, f32w, rndM, f64w, wHUp]
  rw [e]; exact hcpTiny_cosh m h0 h1

/-- **The overflow.** -/
private theorem big_up (m : Mode) :
    F32.tinyF m (f32w 0x7f000000) (f32w 0x71800000) = rndM m (f64w wHBig) ∧
      F32.tinyF m (f32w 0x7f000000) (f32w 0xf1800000) = rndM m (f64w wHNBig) := by
  constructor <;> cases m <;> float_decide [F32.tinyF, f32w, rndM, f64w, wHBig, wHNBig]

/-- **The saturation.** -/
private theorem big_one (m : Mode) :
    F32.tinyF m (f32w 0xb1800000) (f32w 0x3f800000) = rndM m (f64w wHSat) ∧
      F32.tinyF m (f32w 0xb1800000) (f32w 0xbf800000) = rndM m (f64w wHNSat) := by
  constructor <;> cases m <;> float_decide [F32.tinyF, f32w, rndM, f64w, wHSat, wHNSat]

/-- `sgnW` of a word below `2^31`. -/
theorem sgnW_eq {w : ℕ} (hw : w < 2 ^ 32) {a : ℕ} (ha : a < 2 ^ 31) :
    sgnW (BitVec.ofNat 32 w) a = f32w (if w < 2 ^ 31 then a else 2 ^ 31 + a) := by
  unfold sgnW f32w
  congr 1
  rw [F32.sign_mask32 w hw, BitVec.toNat_or]
  have e : a % 2 ^ 32 = a := Nat.mod_eq_of_lt (by omega)
  split_ifs
  · rw [show (0#32).toNat = 0 from rfl, Nat.zero_or, BitVec.toNat_ofNat, e]
  · rw [show (0x80000000#32).toNat = 2 ^ 31 * 1 from rfl, BitVec.toNat_ofNat, e,
      ← Nat.two_pow_add_eq_or_of_lt ha 1, Nat.mul_one]


/-- The model on the magnitude `n` of the word. -/
theorem endF_eq (w : W) (hl : w.lo + w.len < 2 ^ 31) (inf : Bool) (m : Mode)
    (slow : Binary32 → Binary32) (x : Binary32) :
    endF w inf m slow x =
      let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
      let n := ExecFloat.Binary.toNatBits x % 2 ^ 31
      if w.lo ≤ n ∧ n < w.lo + w.len then slow x
      else if 1 ≤ n ∧ n < 0x7f800000 then
        if n < 0x39800000 then F32.tinyF m (f32w w.cT) (w.small x)
        else if inf then w.big 0x7f800000 ux else F32.tinyF m (f32w w.c) (w.big w.a ux)
      else slow x := by
  have hw := F32.bits32_lt x
  have hn : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have i1 : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) -
      BitVec.ofNat 32 w.lo).toNat < (BitVec.ofNat 32 w.len).toNat ↔
      w.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < w.lo + w.len := by
    rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw]
    simp only [BitVec.toNat_ofNat]
    omega
  have i2 : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
      (0x7f7fffff#32).toNat ↔
      1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
    rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw]
    simp only [BitVec.toNat_ofNat]
    omega
  have i3 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x39800000#32).toNat ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 := by
    rw [F32.word_abs_toNat _ hw]; rfl
  unfold endF
  simp only [i1, i2, i3]
  split_ifs <;> rfl

private theorem endF_tinyE (w : W) (hl : w.lo + w.len < 2 ^ 31) (hl' : 0x39800000 ≤ w.lo) (inf : Bool)
    (m : Mode) (slow : Binary32 → Binary32) {x : Binary32} (h : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    endF w inf m slow x = F32.tinyF m (f32w w.cT) (w.small x) := by
  rw [endF_eq w hl]
  dsimp only
  have a1 : ¬ (w.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < w.lo + w.len) := by omega
  have a2 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by omega
  simp only [a1, a2, h', ite_true, ite_false, and_self]

private theorem endF_bigE (w : W) (hl : w.lo + w.len < 2 ^ 31) (hl' : 0x39800000 ≤ w.lo) (inf : Bool)
    (m : Mode) (slow : Binary32 → Binary32) {x : Binary32}
    (h : w.lo + w.len ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    endF w inf m slow x =
      if inf then w.big 0x7f800000 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      else F32.tinyF m (f32w w.c) (w.big w.a (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) := by
  rw [endF_eq w hl]
  dsimp only
  have a1 : ¬ (w.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < w.lo + w.len) := by omega
  have a2 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by omega
  have a3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 := by omega
  simp only [a1, a2, a3, ite_true, ite_false, and_self]

private theorem neg_word {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 31 → 0 < F32.val x) ∧
      (¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 → F32.val x < 0) := by
  obtain ⟨a, b, -, -⟩ := F32.val_word_sign x hx
  exact ⟨fun h => lt_of_le_of_ne (a h) h0.symm, fun h => lt_of_le_of_ne (b (by omega)) h0⟩

private theorem tiny_word {x : Binary32} (hx : F32.Fin32 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) : |F32.val x| < 1 / 2 ^ 12 := by
  have := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 h
  rwa [show F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 by unfold F32.wordAbs32; norm_num] at this

private theorem ten_word {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x41200000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : 10 ≤ |F32.val x| := by
  have hc := F32.word_cmp32 hx (c := 0x41200000) (by norm_num)
  rw [show F32.wordAbs32 0x41200000 = 10 by unfold F32.wordAbs32; norm_num] at hc
  rcases h.eq_or_lt with h | h
  · exact (hc.2.1 h.symm).ge
  · exact (hc.2.2 h).le

/-- **The tiny inputs.** -/
theorem sinh_tiny (inf : Bool) (m : Mode) (slow : Binary32 → Binary32) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (Real.sinh (F32.val x)) (endF sinhW inf m slow x) := by
  have hz := mt (F32.val_word_sign x hx).2.2.2 h0
  rw [endF_tinyE sinhW (by decide) (by decide) inf m slow (by omega) h]
  exact (tiny_odd m hx h0 (tiny_word hx h)).1

theorem cosh_tiny (inf : Bool) (m : Mode) (slow : Binary32 → Binary32) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (Real.cosh (F32.val x)) (endF coshW inf m slow x) := by
  have hz := mt (F32.val_word_sign x hx).2.2.2 h0
  rw [endF_tinyE coshW (by decide) (by decide) inf m slow (by omega) h]
  exact tiny_even m h0 (tiny_word hx h)

theorem tanh_tiny (inf : Bool) (m : Mode) (slow : Binary32 → Binary32) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (Real.tanh (F32.val x)) (endF tanhW inf m slow x) := by
  have hz := mt (F32.val_word_sign x hx).2.2.2 h0
  rw [endF_tinyE tanhW (by decide) (by decide) inf m slow (by omega) h]
  exact (tiny_odd m hx h0 (tiny_word hx h)).2

/-- **The large inputs** overflow as the function does, in the mode `m`. -/
theorem sinh_big (m : Mode) (slow : Binary32 → Binary32) {x : Binary32}
    (h : 0x42b2d4fd ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    F32.IsRound m (Real.sinh (F32.val x)) (endF sinhW false m slow x) := by
  have hx : F32.Fin32 x := F32.fin_of_magword h'
  obtain ⟨s1, s2⟩ := neg_word hx ((F32.val_word_sign x hx).2.2.1 (by omega))
  have hb := hcp_big_word hx (by omega)
  rw [endF_bigE sinhW (by decide) (by decide) _ m slow h h']
  dsimp only [sinhW, W.big]
  rw [sgnW_eq (F32.bits32_lt x) (by norm_num), sgnW_eq (F32.bits32_lt x) (by norm_num)]
  simp only [Bool.false_eq_true, ite_false]
  split_ifs with hn
  · rw [(big_up m).1]
    rw [abs_of_pos (s1 hn)] at hb
    exact hcpBig_pos m (hcp_ovf hb).1
  · rw [show 2 ^ 31 + 0x71800000 = 0xf1800000 by norm_num, (big_up m).2]
    rw [abs_of_neg (s2 hn)] at hb
    refine hcpBig_neg m ?_
    have := (hcp_ovf hb).1
    rw [Real.sinh_neg] at this
    linarith only [this]

theorem cosh_big (m : Mode) (slow : Binary32 → Binary32) {x : Binary32}
    (h : 0x42b2d4fd ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    F32.IsRound m (Real.cosh (F32.val x)) (endF coshW false m slow x) := by
  have hx : F32.Fin32 x := F32.fin_of_magword h'
  have hb := (hcp_ovf (hcp_big_word hx (by omega))).2
  rw [Real.cosh_abs] at hb
  rw [endF_bigE coshW (by decide) (by decide) _ m slow h h']
  dsimp only [coshW, W.big]
  simp only [Bool.false_eq_true, ite_false]
  rw [(big_up m).1]
  exact hcpBig_pos m hb

/-- **The saturation** of `tanh` from 10 up. -/
theorem tanh_big (m : Mode) (slow : Binary32 → Binary32) {x : Binary32}
    (h : 0x41200000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    F32.IsRound m (Real.tanh (F32.val x)) (endF tanhW false m slow x) := by
  have hx : F32.Fin32 x := F32.fin_of_magword h'
  obtain ⟨s1, s2⟩ := neg_word hx ((F32.val_word_sign x hx).2.2.1 (by omega))
  have hb := ten_word hx h
  rw [endF_bigE tanhW (by decide) (by decide) _ m slow h h']
  dsimp only [tanhW, W.big]
  rw [sgnW_eq (F32.bits32_lt x) (by norm_num), sgnW_eq (F32.bits32_lt x) (by norm_num)]
  simp only [Bool.false_eq_true, ite_false]
  split_ifs with hn
  · rw [(big_one m).1]
    exact hcpBig_tanh m hb false (by simpa using (s1 hn).le)
  · rw [show 2 ^ 31 + 0x3f800000 = 0xbf800000 by norm_num, (big_one m).2]
    exact hcpBig_tanh m hb true (by simpa using s2 hn)

/-- With `inf` the large inputs give `±∞`, where the functions are `2^128` and more. -/
theorem sinh_bigI (m : Mode) (slow : Binary32 → Binary32) {x : Binary32}
    (h : 0x42b2d4fd ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    (2 ^ 128 ≤ Real.sinh (F32.val x) ∧ endF sinhW true m slow x = F32.inf32) ∨
      (Real.sinh (F32.val x) ≤ -2 ^ 128 ∧ endF sinhW true m slow x = F32.ninf32) := by
  have hx : F32.Fin32 x := F32.fin_of_magword h'
  obtain ⟨s1, s2⟩ := neg_word hx ((F32.val_word_sign x hx).2.2.1 (by omega))
  have hb := hcp_big_word hx (by omega)
  rw [endF_bigE sinhW (by decide) (by decide) _ m slow h h']
  dsimp only [sinhW, W.big]
  rw [sgnW_eq (F32.bits32_lt x) (by norm_num), sgnW_eq (F32.bits32_lt x) (by norm_num)]
  simp only [ite_true]
  split_ifs with hn
  · rw [abs_of_pos (s1 hn)] at hb
    exact .inl ⟨(hcp_ovf hb).1, rfl⟩
  · rw [abs_of_neg (s2 hn)] at hb
    refine .inr ⟨?_, rfl⟩
    have := (hcp_ovf hb).1
    rw [Real.sinh_neg] at this
    linarith only [this]

theorem cosh_bigI (m : Mode) (slow : Binary32 → Binary32) {x : Binary32}
    (h : 0x42b2d4fd ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    2 ^ 128 ≤ Real.cosh (F32.val x) ∧ endF coshW true m slow x = F32.inf32 := by
  have hx : F32.Fin32 x := F32.fin_of_magword h'
  have hb := (hcp_ovf (hcp_big_word hx (by omega))).2
  rw [Real.cosh_abs] at hb
  refine ⟨hb, ?_⟩
  rw [endF_bigE coshW (by decide) (by decide) _ m slow h h']
  dsimp only [coshW, W.big]
  simp only [ite_true]
  rfl

/-- In the gap the end program is `slow`. -/
theorem endF_gap (w : W) (hl : w.lo + w.len < 2 ^ 31) (inf : Bool) (m : Mode)
    (slow : Binary32 → Binary32) {x : Binary32} (h : w.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < w.lo + w.len) : endF w inf m slow x = slow x := by
  rw [endF_eq _ hl]
  exact ite_eq_left ⟨h, h'⟩

/-- Where the end program is `slow`: 0, infinity and NaN. -/
theorem endF_slow (w : W) (hl : w.lo + w.len < 2 ^ 31) (inf : Bool) (m : Mode)
    (slow : Binary32 → Binary32) {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 ∨
      0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : endF w inf m slow x = slow x := by
  rw [endF_eq _ hl]
  dsimp only
  split_ifs <;> first | rfl | omega

end Mathri.Sinh.Ends
