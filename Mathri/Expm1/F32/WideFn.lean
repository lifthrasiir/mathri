/-
The programs around the kernel of `Mathri.Expm1.F32.Wide` in the binary32 `expm1`, `exp2m1` and `exp10m1`,
in round-to-nearest; the program of every input is in place outside the kernel's range and in the other
modes.

* `wideInFn`: the neighbour test of `Mathri.F32.Nbr` on `y`, in front of an interval program, which
  also runs in the other rounding modes: the interval versions (`wideInFn_or`, `wideInFn_runM`);
* `wideCRFn`: the rounding test, in front of a correctly rounded program: `cr` without FMA
  (`wideCRFn_or`, `wideCRFn_runM`).
-/
module

public import Mathri.Expm1.F32.Wide
public import Mathri.F32.NbrIR
public import Mathri.IR.ModeIn
import Mathri.F32.Class
import Mathri.F32.Dual
import Mathri.F32.EFT
import Mathri.F32.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The interval programs -/

/-- `24·2^52 + 2^44`: half a binary32 unit of `y`'s binade, less `2^-9` of itself. -/
def wNbrW : BitVec 64 := 0x0180100000000000#64

/-- The words of `|x|` from `R.lo` on that a kernel takes: to `R.hi`, to `hn` for a negative `x`, and none
in a mode other than round-to-nearest. -/
def wideSpanIR (R : Range) (hn : Nat) : Exp [.f32] .u32 :=
  .ite .isRn (.ite (.ult (.word 0x7fffffff#32) (.bits (v# 0))) (.word (BitVec.ofNat 32 (hn - R.lo)))
    (.word (BitVec.ofNat 32 (R.hi - R.lo)))) (.word 0#32)

/-- `fast` where the word of `|x|` is less than `span` words past `R.lo`, `slow` elsewhere: in place, since a cold call runs lane by lane in SPMD code
and the inputs of a vector often lie on both sides, and with no `expect`, which would have the compiler
treat it as cold. -/
def wideShellIR {τ : Ty} (R : Range) (span : Exp [.f32] .u32) (fast slow : Exp [.f32] τ) : Exp [.f32] τ :=
  .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo))) span)
    fast slow

/-- The neighbour test on the kernel `ker` (on `[ux, x]`) in round-to-nearest, `slow` elsewhere. For a
negative `x` past `hn` the result is next to `-1` and the test fails. -/
def wideInFn (R : Range) (hn : Nat) (ker : Exp [.u32, .f32] .f64) (slow : Fn1I) (slowName name : String) : Fn1I :=
  ⟨name, wideShellIR R (wideSpanIR R hn)
    -- ux: [ux, x]
    (.let_ "ux" (.bits (v# 0))
      -- y: [y, ux, x]
      (.let_ "y" ker (Mathri.F32.nbrF32IR wNbrW .zero (slow.cold slowName (v# 5)))))
    slow.body⟩

/-- `wideShellIR` in round-to-nearest. -/
theorem wideShell_run {τ : Ty} {R : Range} {hn : ℕ} (hN : R.lo ≤ hn ∧ hn ≤ R.hi) (hR : R.ok)
    (fast slow : Exp [.f32] τ) (x : Binary32) :
    R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ∧
        (wideShellIR R (wideSpanIR R hn) fast slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
          fast.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) ∨
      (wideShellIR R (wideSpanIR R hn) fast slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  obtain ⟨r1, r2, r3⟩ := hR
  unfold wideShellIR wideSpanIR Range.mag
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true]
  split_ifs with h1 h2 h2
  · refine .inl ⟨lt_of_lt_of_le h2 ?_, rfl⟩
    simp only [BitVec.toNat_ofNat]
    omega
  · exact .inr rfl
  · exact .inl ⟨h2, rfl⟩
  · exact .inr rfl

/-- In the other modes the program is `slow`. -/
theorem wideInFn_runM {m : Mode} (hm : m ≠ .nearest) (R : Range) (hn : Nat) (ker : Exp [.u32, .f32] .f64)
    (slow : Fn1I) (slowName name : String) (x : Binary32) :
    (wideInFn R hn ker slow slowName name).runM m x = slow.runM m x := by
  simp only [Fn1I.runM, wideInFn, wideShellIR, wideSpanIR, Exp.evalM, hm, decide_false]
  simp

/-- The inputs of `R`, from its test. -/
theorem range_mag {R : Range} (hR : R.ok) {x : Binary32}
    (h : R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    F32.Fin32 x ∧ F32.wordAbs32 R.lo ≤ |F32.val x| ∧ |F32.val x| < F32.wordAbs32 R.hi := by
  have hw := F32.bits32_lt x
  obtain ⟨r1, r2, r3⟩ := hR
  unfold Range.mag at h
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw] at h
  simp only [BitVec.toNat_ofNat] at h
  have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
  refine ⟨hx, ?_, (F32.word_cmp32 hx (r1.trans r2.le)).1 (by omega)⟩
  obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx r1
  rcases eq_or_lt_of_le (show R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega) with h' | h'
  · exact (c2 h'.symm).ge
  · exact (c3 h').le

/-- **In round-to-nearest** it gives the ends of the kernel's value, when they pass the neighbour
test, on the inputs of `R`, or `slow`. -/
theorem wideInFn_or {R : Range} {hn : ℕ} (hN : R.lo ≤ hn ∧ hn ≤ R.hi) (hR : R.ok) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1I) (slowName name : String) (x : Binary32) :
    F32.Fin32 x ∧ F32.wordAbs32 R.lo ≤ |F32.val x| ∧ |F32.val x| < F32.wordAbs32 R.hi ∧
      (wideInFn R hn ker slow slowName name).run x = F32.nbrSel32 (F32.nbrF32 wNbrW (K x)) (slow.run x) ∨
    (wideInFn R hn ker slow slowName name).run x = slow.run x := by
  unfold wideInFn Fn1I.run Exp.eval
  rcases wideShell_run hN hR (.let_ "ux" (.bits (v# 0))
    (.let_ "y" ker (F32.nbrF32IR wNbrW .zero (slow.cold slowName (v# 5))))) slow.body x with ⟨h, e⟩ | e
  · left
    obtain ⟨h1, h2, h3⟩ := range_mag hR h
    refine ⟨h1, h2, h3, ?_⟩
    dsimp only
    rw [e]
    simp only [Exp.evalP]
    rw [F32.nbrF32IR_eval (z := slow.run x) wNbrW _ _ (fun a b c => rfl)]
    simp only [Env.get, hK]
    rfl
  · right
    dsimp only
    rw [e]

/-- **The ends of the kernel's value** enclose strictly when they pass the test. -/
theorem wide_encl {y : Binary64} {Y : ℝ} {z : Binary32 × Binary32} (fy : Fin64 y)
    (h : |val y - Y| ≤ 1 / 2 ^ 36 * |Y|) (hY1 : 1 / 2 ^ 124 ≤ |Y|) (hY2 : |Y| ≤ 5 / 2 * 2 ^ (126 : ℤ))
    (hz : F32.EnclX z.1 z.2 Y) :
    F32.EnclX (F32.nbrSel32 (F32.nbrF32 wNbrW y) z).1 (F32.nbrSel32 (F32.nbrF32 wNbrW y) z).2 Y := by
  have h1 := abs_le_of_sub h
  have h2 : |Y| ≤ |val y| + 1 / 2 ^ 36 * |Y| := abs_le_of_sub (by rw [abs_sub_comm]; exact h)
  have hp := two_zpow_pos 126
  refine F32.nbrSel32_enclX (fun hn => F32.nbr_enclX32 (D := 2 ^ 44) (ε := 1 / 2 ^ 35) (by decide)
    (by norm_num) (by norm_num) fy ?_ ?_ (h.trans ?_) (by norm_num) hn) hz
  · refine le_trans (by norm_num : (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 2 ^ 125) ?_
    norm_num at h2 hY1 ⊢; linarith only [h2, hY1]
  · linarith only [h1, hY2, hp]
  · linarith only [h2, abs_nonneg Y]

/-! ## The correctly rounded program -/

/-- `2^-35`. -/
def wTest35 : Nat := 0x3dc0000000000000

/-- **The rounding test**: when `y ∓ y·2^-35` round alike, they round as `Y`. -/
theorem wide_test {y : Binary64} {Y : ℝ} (fy : Fin64 y) (h : |val y - Y| ≤ 1 / 2 ^ 36 * |Y|)
    (hY1 : 1 / 2 ^ 124 ≤ |Y|) (hY : |Y| ≤ 5 / 2 * 2 ^ (126 : ℤ))
    (ht : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (y - y * d64 wTest35))) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (y + y * d64 wTest35)))) :
    F32.IsRound .nearest Y (rndF (y - y * d64 wTest35)) := by
  obtain ⟨fD, vD⟩ : Fin64 (d64 wTest35) ∧ val (d64 wTest35) = 1 / 2 ^ 35 := by
    have := of_decodes (w := wTest35) (q := 1 / 2 ^ 35) (by decide +kernel)
    push_cast at this; exact this
  have hη := η_le
  have hY0 := abs_nonneg Y
  have hy := abs_le_of_sub h
  have h127 : (5 / 2 * 2 ^ (126 : ℤ) : ℝ) * 2 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (1000 : ℤ) = 126 + 874 by norm_num, zpow_add₀ (by norm_num)]
    have := two_zpow_pos 126
    have h3 : (5 : ℝ) ≤ 2 ^ (874 : ℤ) := le_trans (by norm_num : (5 : ℝ) ≤ 2 ^ (3 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have := mul_le_mul_of_nonneg_left h3 this.le
    linarith only [this]
  have h1000 : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hyb : |val y| ≤ 11 / 10 * |Y| := by linarith only [hy, hY0]
  have fw : Fin64 (y * d64 wTest35) := mul_fin fy fD (by
    rw [vD, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 35)]
    linarith only [hyb, hY, h127, h1000, hY0])
  have ew := roundAt_err (val y * (1 / 2 ^ 35))
  rw [← vD, ← mul_val fw, vD, u_val, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 35)] at ew
  set w := y * d64 wTest35
  have hw : |val w| ≤ 1 / 2 ^ 34 * |Y| := by
    have := abs_le_of_sub ew
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 35)] at this
    linarith only [this, hyb, hη, hY1, hY0]
  have b1 := (abs_sub (val y) (val w)).trans (add_le_add hyb hw)
  have b2 := (abs_add_le (val y) (val w)).trans (add_le_add hyb hw)
  have fa : Fin64 (y - w) := sub_fin fy fw (by linarith only [b1, hY, h127, h1000, hY0])
  have fb : Fin64 (y + w) := add_fin fy fw (by linarith only [b2, hY, h127, h1000, hY0])
  have ea := roundAt_err (val y - val w)
  have eb := roundAt_err (val y + val w)
  rw [← sub_val fa, u_val] at ea
  rw [← add_val fb, u_val] at eb
  have hmax : (11 / 10 * (5 / 2 * 2 ^ (126 : ℤ)) + 1 / 2 ^ 34 * (5 / 2 * 2 ^ (126 : ℤ))) * (1 + 1 / 2 ^ 50) ≤
      (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]; norm_num
  obtain ⟨ga, va⟩ := rnd_spec_max fa (by
    have := abs_le_of_sub ea; linarith only [this, b1, hY, hmax, hη, two_zpow_pos 126, hY0])
  obtain ⟨gb, vb⟩ := rnd_spec_max fb (by
    have := abs_le_of_sub eb; linarith only [this, b2, hY, hmax, hη, two_zpow_pos 126, hY0])
  have hab : F32.val (rndF (y - w)) = F32.val (rndF (y + w)) := by
    have h0 := congrArg BitVec.toNat ht
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt _),
      Nat.mod_eq_of_lt (F32.bits32_lt _)] at h0
    rw [show rndF (y - w) = rndF (y + w) by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF (y - w)), h0, ExecFloat.Binary.ofNatBits_toNatBits]]
  rw [va, vb] at hab
  refine F32.isRound_nearest_of_rn ga ?_ (lt_of_lt_of_le ?_ hY1)
  · rw [va]
    obtain ⟨h1, h2⟩ := abs_le.1 h
    obtain ⟨w1, w2⟩ := abs_le.1 ew
    obtain ⟨a1, a2⟩ := abs_le.1 ea
    obtain ⟨c1, c2⟩ := abs_le.1 eb
    rcases le_abs.1 (le_refl |Y|) with hs | hs
    · have hY2 : |Y| = Y := le_antisymm hs (le_abs_self Y)
      rw [hY2] at h1 h2 hY0 hY1 b1 b2
      have hy0 : 0 ≤ val y := by linarith only [h1, hY0]
      rw [abs_of_nonneg hy0] at w1 w2
      have l1 : val (y - w) ≤ Y := by linarith only [h1, h2, w1, a2, b1, hη, hY1, hY0]
      have l2 : Y ≤ val (y + w) := by linarith only [h1, h2, w1, c1, b2, hη, hY1, hY0]
      have m1 := Model.roundAt_mono F32.fmt l1 .nearest
      have m2 := Model.roundAt_mono F32.fmt l2 .nearest
      exact le_antisymm m1 (m2.trans hab.ge)
    · have hY2 : |Y| = -Y := le_antisymm hs (neg_le_abs Y)
      rw [hY2] at h1 h2 hY0 hY1 b1 b2
      have hy0 : val y ≤ 0 := by linarith only [h2, hY0]
      rw [abs_of_nonpos hy0] at w1 w2
      have l1 : Y ≤ val (y - w) := by linarith only [h1, h2, w2, a1, b1, hη, hY1, hY0]
      have l2 : val (y + w) ≤ Y := by linarith only [h1, h2, w2, c2, b2, hη, hY1, hY0]
      have m1 := Model.roundAt_mono F32.fmt l1 .nearest
      have m2 := Model.roundAt_mono F32.fmt l2 .nearest
      exact le_antisymm (hab.le.trans m2) m1
  · rw [show (1 : ℝ) / 2 ^ 124 = 2 ^ (-124 : ℤ) by norm_num]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

/-- The rounding test on the kernel `ker` (on `[ux, x]`) in round-to-nearest, `slow` elsewhere. A negative `x` has no limit of its own: the
test passes next to `-1`. -/
def wideCRFn (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1) (slowName name : String) : Fn1 :=
  ⟨name, wideShellIR R (.ite .isRn (.word (BitVec.ofNat 32 (R.hi - R.lo))) (.word 0#32))
    -- ux: [ux, x]
    (.let_ "ux" (.bits (v# 0))
      -- y: [y, ux, x]
      (.let_ "y" ker
      -- w: [w, y, ux, x]
      (.note (.rem "\nRounding test: y - 2^-35*y and y + 2^-35*y round to the same float,") <|
        .note (.rem "or the slower program (cold).") <|
        .let_ "w" (.mul64 (v# 0) (.f64 wTest35))
      -- a: [a, w, y, ux, x]
      (.let_ "a" (.rnd (.sub64 (v# 1) (v# 0)))
        (.ite (.expect (.eq (.bits (v# 0)) (.bits (.rnd (.add64 (v# 2) (v# 1))))) true) (v# 0)
          (slow.cold slowName (v# 4)))))))
    slow.body⟩

/-- In the other modes the program is `slow`. -/
theorem wideCRFn_runM {m : Mode} (hm : m ≠ .nearest) (R : Range) (ker : Exp [.u32, .f32] .f64)
    (slow : Fn1) (slowName name : String) (x : Binary32) :
    (wideCRFn R ker slow slowName name).runM m x = slow.runM m x := by
  simp only [Fn1.runM, wideCRFn, wideShellIR, Exp.evalM, hm, decide_false]
  simp

/-- **In round-to-nearest** it gives a value that passed the rounding test, or `slow`. -/
theorem wideCRFn_or {R : Range} (hR : R.ok) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1) (slowName name : String) (x : Binary32) :
    F32.Fin32 x ∧ F32.wordAbs32 R.lo ≤ |F32.val x| ∧ |F32.val x| < F32.wordAbs32 R.hi ∧
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (K x - K x * d64 wTest35))) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (K x + K x * d64 wTest35))) ∧
      (wideCRFn R ker slow slowName name).run x = rndF (K x - K x * d64 wTest35) ∨
    (wideCRFn R ker slow slowName name).run x = slow.run x := by
  have e : (wideCRFn R ker slow slowName name).run x =
      if R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      then (if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (K x - K x * d64 wTest35))) =
          BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (K x + K x * d64 wTest35)))
        then rndF (K x - K x * d64 wTest35) else slow.run x) else slow.run x := by
    unfold wideCRFn wideShellIR Fn1.run Exp.eval Range.mag
    simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true, hK]
    rfl
  rw [e]
  split_ifs with h ht
  · left
    obtain ⟨h1, h2, h3⟩ := range_mag hR h
    exact ⟨h1, h2, h3, ht, rfl⟩
  · exact .inr rfl
  · exact .inr rfl

end Mathri.Expm1
