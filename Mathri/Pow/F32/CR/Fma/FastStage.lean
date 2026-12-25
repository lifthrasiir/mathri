/-
**The fast path in front of a correctly rounded binary32 power.** `fastIR` runs the kernel of
`Mathri.Pow.F32.Fast` on a positive normal `x ≠ 1` and a finite `y ≠ 0`, and calls a correctly rounded
program `slowBody`, cold, everywhere else and where the flag is not `0`. `fastNIR` does the same for
`pownf`, with `y = n` as a binary64, on `|n| ≤ 2^53`; there `n = 0` gives `1` like any other `n`.

`fkPow`, `fkPowr`, `fkPown`: the certified functions around one for `slowBody`. The special values are
those of `slowBody`, but for `pownf(x, 0) = 1`.
-/
module

public import Mathri.Pow.F32.CR.Fma.FastFn
public import Mathri.Log2.F64.Table
public import Mathri.Exp2.F64.P0.Table
public import Mathri.Pow.Spec
public import Mathri.Pow.F64.CR.FnN
import Mathri.Pow.F32.CR.Fma.FastSpec
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.Shell
import Mathri.Pow.F64.CR.SpecN
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)

/-! ## The tests -/

/-- `x` positive, normal and not `1`, `y` finite and nonzero, on the words of `x` and `|y|`. -/
def fkDomW (ux ay : BitVec 32) : Bool :=
  decide ((((if decide ((ux - 0x00800000#32).toNat < (0x7f000000#32).toNat) then 0#32 else 1#32) |||
    (if decide ((ay - 1#32).toNat < (0x7f7fffff#32).toNat) then 0#32 else 1#32)) |||
    (if decide (ux = 0x3f800000#32) then 1#32 else 0#32)) = 0#32)

def fkDomIR {Γ : List Ty} (ux ay : Exp Γ .u32) : Exp Γ .bool :=
  .eq (.or (.or (.ite (.ult (.isub ux (.word 0x00800000#32)) (.word 0x7f000000#32)) (.word 0#32) (.word 1#32))
    (.ite (.ult (.isub ay (.word 1#32)) (.word 0x7f7fffff#32)) (.word 0#32) (.word 1#32)))
    (.ite (.eq ux (.word 0x3f800000#32)) (.word 1#32) (.word 0#32))) (.word 0#32)

/-- `x` positive, normal and not `1`, `|n| ≤ 2^53`. -/
def fkDomNW (ux : BitVec 32) (n : BitVec 64) : Bool :=
  decide ((((if decide ((ux - 0x00800000#32).toNat < (0x7f000000#32).toNat) then 0#32 else 1#32) |||
    (if decide ((n + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat) then 0#32 else 1#32)) |||
    (if decide (ux = 0x3f800000#32) then 1#32 else 0#32)) = 0#32)

def fkDomNIR {Γ : List Ty} (ux : Exp Γ .u32) (n : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or (.or (.ite (.ult (.isub ux (.word 0x00800000#32)) (.word 0x7f000000#32)) (.word 0#32) (.word 1#32))
    (.ite (.ult (.iadd n (.word 0x20000000000000#64)) (.word 0x40000000000001#64)) (.word 0#32) (.word 1#32)))
    (.ite (.eq ux (.word 0x3f800000#32)) (.word 1#32) (.word 0#32))) (.word 0#32)

private theorem or3 {a b c : Prop} [Decidable a] [Decidable b] [Decidable c]
    (h : decide ((((if a then 0#32 else 1#32) ||| (if b then 0#32 else 1#32)) |||
      (if c then 1#32 else 0#32)) = 0#32) = true) : a ∧ b ∧ ¬ c := by
  have h := of_decide_eq_true h
  split_ifs at h with h1 h2 h3
  all_goals first | exact ⟨h1, h2, h3⟩ | exact absurd h (by decide)

private theorem sub_lt {a c d : ℕ} (ha : a < 2 ^ 32) (hc : c + d ≤ 2 ^ 32)
    (h : (BitVec.ofNat 32 a - BitVec.ofNat 32 c).toNat < d) : c ≤ a ∧ a < c + d := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  omega

/-- What the test gives of `x`. -/
private theorem dom_x {x : Binary32}
    (h : (wordOf x - 0x00800000#32).toNat < (0x7f000000#32).toNat) (h1 : ¬ wordOf x = 0x3f800000#32) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 ∧
      ExecFloat.Binary.toNatBits x ≠ 0x3f800000 ∧ F32.val x ≠ 1 := by
  obtain ⟨a, b⟩ := sub_lt (c := 0x00800000) (d := 0x7f000000) (F32.bits32_lt x) (by norm_num) h
  have hne : ExecFloat.Binary.toNatBits x ≠ 0x3f800000 := fun e => h1 (by unfold wordOf; rw [e])
  refine ⟨by omega, by omega, hne, fun hv => ?_⟩
  obtain ⟨f, -, -⟩ := word_pos (x := x) (by omega) (by omega)
  obtain ⟨c1, -, c3⟩ := abs_one_word f
  rw [hv, abs_one, Nat.mod_eq_of_lt (by omega)] at c1 c3
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) (127 * 2 ^ 23) with g | g | g
  · exact lt_irrefl _ (c1 g)
  · exact hne (by omega)
  · exact lt_irrefl _ (c3 g)

private theorem dom_spec {x y : Binary32} (h : fkDomW (wordOf x) (wordOf y &&& 0x7fffffff#32) = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 ∧
      ExecFloat.Binary.toNatBits x ≠ 0x3f800000 ∧ F32.val x ≠ 1 ∧ F32.Fin32 y ∧ F32.val y ≠ 0 := by
  obtain ⟨a, b, c⟩ := or3 h
  obtain ⟨x1, x2, x3, x4⟩ := dom_x (of_decide_eq_true a) (fun e => c (decide_eq_true e))
  have b := of_decide_eq_true b
  have hay : (wordOf y &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
    rw [F32.ax_toNat]
  rw [show wordOf y &&& 0x7fffffff#32 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y % 2 ^ 31) by
    rw [← hay, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at b
  obtain ⟨b1, b2⟩ := sub_lt (c := 1) (d := 0x7f7fffff) (by omega) (by norm_num) b
  have fy : F32.Fin32 y := F32.fin_of_magword (by omega)
  exact ⟨x1, x2, x3, x4, fy, fun h0 => by have := F32.word_zero fy h0; omega⟩

/-! ## The programs -/

section
variable (T E : List (BitVec 64)) (slowName : String)

/-- The fast path in front of `slowBody`. -/
def fastIR (slowBody : Exp [.f32, .f32] .f32) : Exp [.f32, .f32] .f32 :=
  .note (.rem "Fast path: x positive, normal and not 1, y finite and nonzero. It computes x^y") <|
  .note (.rem "in binary64 and returns it when the rounding to binary32 is certain; every other") <|
  .note (.rem "case goes to the slow correctly rounded function.") <|
  .ite (fkDomIR (.bits (v# 1)) (.and (.bits (v# 0)) (.word 0x7fffffff#32)))
    -- [y, x]; [yd, y, x]; [x, yd, y, x]
    (.let_ "yd" (.ext (v# 0))
    (.let_ "" (v# 2)
    (.unpack (names := ["res", "flag"]) (fkIR T E)
    -- [flag, value, x, yd, y, x]
    (.note (.rem "flag is 0 when res is the correctly rounded result.") <|
    .ite (.eq (v# 0) (.word 0#64)) (v# 1)
      (.call (ps := [.f32, .f32]) (params := ["x", "y"]) slowName .cold slowBody
        (.tcons (v# 2) (.tcons (v# 4) .tnil)))))))
    (.note (.rem "Special arguments.") <|
      .call (ps := [.f32, .f32]) (params := ["x", "y"]) slowName .cold slowBody
        (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- `fastIR` for `pownf`, on `[n, x]`. -/
def fastNIR (slowBody : Exp [.u64, .f32] .f32) : Exp [.u64, .f32] .f32 :=
  .note (.rem "Fast path: x positive, normal and not 1, |n| <= 2^53 (so that n is exact in") <|
  .note (.rem "binary64). It computes x^n in binary64 and returns it when the rounding to") <|
  .note (.rem "binary32 is certain; every other case goes to the slow correctly rounded") <|
  .note (.rem "function.") <|
  .ite (fkDomNIR (.bits (v# 1)) (v# 0))
    (.let_ "nd" (.cvt64 (v# 0))
    (.let_ "" (v# 2)
    (.unpack (names := ["res", "flag"]) (fkIR T E)
    (.note (.rem "flag is 0 when res is the correctly rounded result.") <|
    .ite (.eq (v# 0) (.word 0#64)) (v# 1)
      (.call (ps := [.f32, .u64]) (params := ["x", "n"]) slowName .cold slowBody
        (.tcons (v# 2) (.tcons (v# 4) .tnil)))))))
    (.note (.rem "Special arguments.") <|
      .call (ps := [.f32, .u64]) (params := ["x", "n"]) slowName .cold slowBody
        (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- What `fastIR` computes around `slow`. -/
def fastRun (slow : Binary32 → Binary32 → Binary32) (x y : Binary32) : Binary32 :=
  if fkDomW (wordOf x) (wordOf y &&& 0x7fffffff#32) then
    if decide ((fkRun T E x (extF y)).2 = 0#64) then (fkRun T E x (extF y)).1 else slow x y
  else slow x y

def fastNRun (slow : Binary32 → BitVec 64 → Binary32) (x : Binary32) (n : BitVec 64) : Binary32 :=
  if fkDomNW (wordOf x) n then
    if decide ((fkRun T E x (cvt64F n)).2 = 0#64) then (fkRun T E x (cvt64F n)).1 else slow x n
  else slow x n

set_option maxRecDepth 100000 in
theorem fastIR_run (name : String) (slowBody : Exp [.f32, .f32] .f32) :
    Fn2.run ⟨name, fastIR T E slowName slowBody⟩ = fastRun T E (Fn2.run ⟨name, slowBody⟩) := by
  funext x y
  unfold Fn2.run Exp.eval fastRun
  simp only [fastIR, fkDomIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, fkIR_eval]
  rfl

set_option maxRecDepth 100000 in
theorem fastNIR_run (name : String) (slowBody : Exp [.u64, .f32] .f32) :
    Fn2N.run ⟨name, fastNIR T E slowName slowBody⟩ = fastNRun T E (Fn2N.run ⟨name, slowBody⟩) := by
  funext x n
  unfold Fn2N.run Exp.eval fastNRun
  simp only [fastNIR, fkDomNIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, fkIR_eval]
  rfl
end

/-! ## `powf` and `powrf` -/

section
variable {R Lh Ll T : List (BitVec 64)}

theorem exact (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK T = true)
    {slow : Binary32 → Binary32 → Binary32} {x y : Binary32}
    (hs : RN32 (slow x y) (powR (F32.val x) (F32.val y))) :
    RN32 (fastRun (fkTab R Lh Ll) (fkExp T) slow x y) (powR (F32.val x) (F32.val y)) := by
  unfold fastRun
  split_ifs with h1 h2
  · obtain ⟨x1, x2, -, x4, fy, -⟩ := dom_spec h1
    obtain ⟨fe, ve⟩ := ext_spec fy
    have := fkRun_spec hL hT x1 x2 x4 fe (by rw [ve]; exact abs_le_128 fy) (of_decide_eq_true h2)
    rw [ve] at this
    exact ⟨fun _ => this.2, fun h => absurd h (not_le.2 this.1)⟩
  all_goals exact hs

/-- Off the fast path, the program is `slow`. -/
theorem off {T E : List (BitVec 64)} {slow : Binary32 → Binary32 → Binary32} {x y : Binary32}
    (h : F32.Fin32 x → 0 < F32.val x → ExecFloat.Binary.toNatBits x ≠ 0x3f800000 → F32.Fin32 y →
      F32.val y ≠ 0 → False) : fastRun T E slow x y = slow x y := by
  unfold fastRun
  cases hf : fkDomW (wordOf x) (wordOf y &&& 0x7fffffff#32)
  · rfl
  · obtain ⟨x1, x2, x3, -, fy, y0⟩ := dom_spec hf
    obtain ⟨fx, px, -⟩ := word_pos x1 x2
    exact (h fx px x3 fy y0).elim

private theorem one_bits : ExecFloat.Binary.toNatBits
    (ExecFloat.Binary.ofNatBits pw32.one : Binary32) = 0x3f800000 :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)

private theorem fin_ne {x : Binary32} (h : ExecFloat.Binary.isFinite x = false) : ¬ F32.Fin32 x :=
  fun hf => Bool.false_ne_true (h.symm.trans hf)

private theorem nan_fin {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) (f : F32.Fin32 x) :
    False := Mathri.F32.nan_not_fin h f

theorem ends {T E : List (BitVec 64)} {slow : Binary32 → Binary32 → Binary32} (h : PowEnds32 slow) :
    PowEnds32 (fastRun T E slow) := by
  dsimp only [PowEnds32, PowEnds, PZero, PInf] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun x y hy => ?_, fun y => ?_, fun x y hn hy hx => ?_, fun x y hx hny hy => ?_,
    fun x y hy hfx hx0 => ?_, fun x y hx hny hy => ?_, fun x y hfx hx hfy hy => ?_⟩
  · rw [off fun _ _ _ _ h0 => h0 hy.2]; exact h1 x y hy
  · rw [off fun _ _ h _ _ => h one_bits]; exact h2 y
  · rw [off fun fx _ _ fy _ => hn.elim (fun h => nan_fin h fx) (fun h => nan_fin h fy)]
    exact h3 x y hn hy hx
  · rw [off fun _ hp _ _ _ => hp.ne' hx.2]; exact h4 x y hx hny hy
  · rw [off fun _ _ _ fy _ => fin_ne hy.1 fy]; exact h5 x y hy hfx hx0
  · rw [off fun fx _ _ _ _ => fin_ne hx.1 fx]; exact h6 x y hx hny hy
  · rw [off fun _ hp _ _ _ => (lt_asymm hp hx)]; exact h7 x y hfx hx hfy hy

theorem endsR {T E : List (BitVec 64)} {slow : Binary32 → Binary32 → Binary32} (h : PowrEnds32 slow) :
    PowrEnds32 (fastRun T E slow) := by
  dsimp only [PowrEnds32, PowrEnds, PZero, PInf] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun x y hn => ?_, fun x y hny hx => ?_, fun x y hx hy => ?_, fun x y hfx hx hy => ?_,
    fun x y hx hny hy => ?_, fun x y hx hs hny hy => ?_, fun y hy => ?_, fun y hfy => ?_,
    fun x y hy hfx hx hx1 => ?_⟩
  · rw [off fun fx _ _ fy _ => hn.elim (fun h => nan_fin h fx) (fun h => nan_fin h fy)]
    exact h1 x y hn
  · rw [off fun fx hp _ _ _ => hx.elim (fun h => lt_asymm hp h.2) (fun h => fin_ne h.1.1 fx)]
    exact h2 x y hny hx
  · rw [off fun _ _ _ _ h0 => h0 hy.2]; exact h3 x y hx hy
  · rw [off fun _ _ _ _ h0 => h0 hy.2]; exact h4 x y hfx hx hy
  · rw [off fun _ hp _ _ _ => hp.ne' hx.2]; exact h5 x y hx hny hy
  · rw [off fun fx _ _ _ _ => fin_ne hx.1 fx]; exact h6 x y hx hs hny hy
  · rw [off fun _ _ h _ _ => h one_bits]; exact h7 y hy
  · rw [off fun _ _ h _ _ => h one_bits]; exact h8 y hfy
  · rw [off fun _ _ _ fy _ => fin_ne hy.1 fy]; exact h9 x y hy hfx hx hx1

/-- **`powf_cr` with the fast path** in front of a correctly rounded `powf` `C`, the C function
`slowName`. -/
def fkPow (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK T = true) (slowName thm : String)
    (C : CertifiedPowfCR) : CertifiedPowfCR where
  fn := ⟨"mathri_powf_cr", fastIR (fkTab R Lh Ll) (fkExp T) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    rw [fastIR_run]
    exact ⟨fun x y hd => exact hL hT (C.sound.1 x y hd), ends C.sound.2⟩

/-- **`powrf_cr` with the fast path.** -/
def fkPowr (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK T = true) (slowName thm : String)
    (C : CertifiedPowrfCR) : CertifiedPowrfCR where
  fn := ⟨"mathri_powrf_cr", fastIR (fkTab R Lh Ll) (fkExp T) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    rw [fastIR_run]
    exact ⟨fun x y hd => exact hL hT (C.sound.1 x y hd), endsR C.sound.2⟩

/-! ## `pownf` -/

private theorem domN_spec {x : Binary32} {n : BitVec 64} (h : fkDomNW (wordOf x) n = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 ∧
      F32.val x ≠ 1 ∧ |n.toInt| ≤ 2 ^ 53 := by
  obtain ⟨a, b, c⟩ := or3 h
  obtain ⟨x1, x2, -, x4⟩ := dom_x (of_decide_eq_true a) (fun e => c (decide_eq_true e))
  exact ⟨x1, x2, x4, (pncSmall_iff n).1 b⟩

theorem exactN (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK T = true)
    {slow : Binary32 → BitVec 64 → Binary32} {x : Binary32} {n : BitVec 64}
    (hs : RN32 (slow x n) (F32.val x ^ n.toInt)) :
    RN32 (fastNRun (fkTab R Lh Ll) (fkExp T) slow x n) (F32.val x ^ n.toInt) := by
  unfold fastNRun
  split_ifs with h1 h2
  · obtain ⟨x1, x2, x4, hn⟩ := domN_spec h1
    obtain ⟨fy, vy⟩ := cvt64_small hn
    have hb : |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) := by
      rw [vy, ← Int.cast_abs]
      refine le_trans (by exact_mod_cast hn : _ ≤ (2 : ℝ) ^ 53) ?_
      norm_num
    have := fkRun_spec hL hT x1 x2 x4 fy hb (of_decide_eq_true h2)
    have hp : powR (F32.val x) (val (cvt64F n)) = F32.val x ^ n.toInt := by
      unfold powR; rw [vy, Real.rpow_intCast]
    rw [hp] at this
    exact ⟨fun _ => this.2, fun h => absurd h (not_le.2 this.1)⟩
  all_goals exact hs

/-- The binary32 of value `1` is the word `0x3f800000`. -/
private theorem eq_one {z : Binary32} (f : F32.Fin32 z) (h : F32.val z = 1) :
    z = ExecFloat.Binary.ofNatBits pw32.one := by
  have p := pos_word f (by rw [h]; norm_num)
  obtain ⟨c1, -, c3⟩ := abs_one_word f
  rw [h, abs_one, Nat.mod_eq_of_lt p] at c1 c3
  have e : ExecFloat.Binary.toNatBits z = pw32.one := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits z) (127 * 2 ^ 23) with g | g | g
    · exact absurd (c1 g) (lt_irrefl _)
    · exact g
    · exact absurd (c3 g) (lt_irrefl _)
  rw [← e]; exact (ExecFloat.Binary.ofNatBits_toNatBits z).symm

theorem endsN (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK T = true)
    {slow : Binary32 → BitVec 64 → Binary32} (h : PownEnds32 slow) :
    PownEnds32 (fastNRun (fkTab R Lh Ll) (fkExp T) slow) := by
  have off : ∀ {x : Binary32} {n : BitVec 64}, (F32.Fin32 x → 0 < F32.val x → False) →
      fastNRun (fkTab R Lh Ll) (fkExp T) slow x n = slow x n := fun {x n} h => by
    unfold fastNRun
    cases hf : fkDomNW (wordOf x) n
    · rfl
    · obtain ⟨x1, x2, -, -⟩ := domN_spec hf
      obtain ⟨fx, px, -⟩ := word_pos x1 x2
      exact (h fx px).elim
  dsimp only [PownEnds32, PownEnds, PZero, PInf] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x => ?_, fun x n hn hn0 => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 => ?_⟩
  · unfold fastNRun
    split_ifs with g1 g2
    · obtain ⟨x1, x2, x4, hn⟩ := domN_spec g1
      obtain ⟨fy, vy⟩ := cvt64_small hn
      have v0 : val (cvt64F 0) = 0 := by rw [vy]; simp
      have := fkRun_spec hL hT x1 x2 x4 fy (by rw [v0, abs_zero]; positivity) (of_decide_eq_true g2)
      refine eq_one this.2.1 ?_
      rw [this.2.2, v0]
      unfold powR; rw [Real.rpow_zero]
      have := F32.onGrid_of_int 1 0 (by norm_num) (by norm_num)
      rw [zpow_zero, mul_one, Int.cast_one] at this
      exact F32.roundAt_of_onGrid this
    all_goals exact h1 x
  · rw [off fun fx _ => nan_fin hn fx]; exact h2 x n hn hn0
  · rw [off fun _ hp => hp.ne' hx.2]; exact h3 x n hx hn0
  · rw [off fun fx _ => Bool.false_ne_true (hx.1.symm.trans fx)]; exact h4 x n hx hn0

/-- **`pownf_cr` with the fast path.** -/
def fkPown (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK T = true) (slowName thm : String)
    (C : CertifiedPownfCR) : CertifiedPownfCR where
  fn := ⟨"mathri_pownf_cr", fastNIR (fkTab R Lh Ll) (fkExp T) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    rw [fastNIR_run]
    exact ⟨fun x n fx hx => exactN hL hT (C.sound.1 x n fx hx), endsN hL hT C.sound.2⟩

end

end Mathri.Pow.F32.Fast
