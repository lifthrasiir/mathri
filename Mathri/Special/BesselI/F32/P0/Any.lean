/-
`mathri_i0f_p0_any` and `mathri_i1f_p0_any` (`anyFn`): `I₀` and `I₁` within an ulp in every rounding
mode, with no axiom, which `mathri_i0f_p0` and `mathri_i1f_p0` run outside round-to-nearest: the series
of the `p0` programs in binary64 in the caller's mode, each rounding counted twice, times the factor of the mode that
makes the conversion to binary32 faithful (`Mathri.Special.F32.close_sgn`).
-/
module

public import Mathri.Special.BesselI.Promise
public import Mathri.Special.BesselI.F32.P0.Inst
public import Mathri.Special.F32.DirRnd
public import Mathri.Registry.Base
public import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.RoundUlp

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BesselI.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselI
open Mathri.Special.F32 (dirIR dirIR_evalM dirM dirSIR dirSIR_evalM dirSM dirSM_zero dl dl_abs dir_pos Rl.dir close_dir close_sgn)
open Mathri.Special.BesselI.F32 (Rl)
open Mathri.F32 (wordAbs32 wordOf inf32 ninf32)

/-! ## The program -/

/-- The sign bit of `x` in a word of 64 bits, from the words of `x` and `|x|`. -/
def sgIR {Γ : List Ty} (ux ax : Exp Γ .u32) : Exp Γ .u64 := .shl (.zext (.isub ux ax)) 32

/-- `spIR` with the last rounding in the caller's mode. An odd function is that of `|x|`, with the sign in the factor. -/
def anyIR (fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    Exp [.f32] .f32 :=
  .note (.rem "The series in binary64 in the current mode, times 1 + 2^-25 or 1 - 2^-25 against the last rounding.") <|
  .let_ "ux" (.bits (v# 0)) (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 0) (.word loW)) (.word (T - loW)))
    (.let_ "h" (.mul64 (.ext (if odd then .ofBits (v# 0) else v# 2)) (.f64 0x3fe0000000000000))
      (.let_ "t" (.mul64 (v# 0) (v# 0))
        (if odd then .rnd (.mul64 (.mul64 (v# 1) (segIR fm w ws S)) (dirSIR (sgIR (v# 3) (v# 2))))
          else .rnd (.mul64 (segIR fm w ws S) dirIR))))
    (.note (.rem (if odd then "|x| < 2^-13: x/2; large: +-inf, or NaN" else "|x| < 2^-13: 1; large: +inf, or NaN")) <|
     .let_ "r" (if odd then .mul (v# 2) (.f32 0x3f000000)
        else .f32 0x3f800000) <|
     .let_ "e" (.ofBits (coldWIR odd (v# 2) (v# 1))) <|
     .ite (.ult (v# 2) (.word loW)) (v# 1) (v# 0))))

/-! ## The model in a mode -/

section
variable (m : Mode)

/-- `x/2` in the mode `m`. -/
def halfM (x : Binary32) : Binary64 := mul64M m (extM m x) (f64w 0x3fe0000000000000)

/-- `sgIR` of the words. -/
def sgW (ux ax : BitVec 32) : BitVec 64 := (ux - ax).setWidth 64 <<< 32

/-- `|x|`, from its word. -/
def absW (x : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat

/-- The polynomial of the series in `t = h²`, for the row of the word `ax`. -/
def serM (fm : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) (ax : BitVec 32) (h : Binary64) : Binary64 :=
  segF m fm ax (mul64M m h h) w ws S

/-- The program in the mode `m`. -/
def anyF (fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (x : Binary32) : Binary32 :=
  let ax := wordOf x &&& 0x7fffffff#32
  if (ax - loW).toNat < (T - loW).toNat then
    (if odd then rndM m (mul64M m (mul64M m (halfM m (absW x)) (serM m fm w ws S ax (halfM m (absW x)))) (dirSM m (sgW (wordOf x) ax)))
      else rndM m (mul64M m (serM m fm w ws S ax (halfM m x)) (dirM m)))
  else if ax.toNat < loW.toNat then
    (if odd then half32 m x else ExecFloat.Binary.ofNatBits 0x3f800000)
  else ExecFloat.Binary.ofNatBits (coldW odd (wordOf x) ax).toNat

end

/-! ### The program is the model -/

/-- The constants of the pool. -/
private abbrev pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

theorem anyIR_runM (m : Mode) (name : String) (fm odd : Bool) (T : BitVec 32) (w : Nat)
    (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    (Fn1.mk name (anyIR fm odd T w ws S)).runM m = anyF m fm odd T w ws S := by
  funext x
  have h := fun t X ax ux => segIR_evalM m pool fm t X ax ux x w ws S
  unfold pool at h
  unfold Fn1.runM anyIR anyF serM halfM absW sgW
  cases odd <;>
  · simp only [Exp.evalM, Env.get, h, sgIR, dirIR_evalM, dirSIR_evalM, coldWIR_evalM, decide_eq_true_eq, ite_true, ite_false,
      Bool.false_eq_true]
    split_ifs <;> rfl

/-! ## The error -/

/-- `x/2` and its square are exact in every mode. -/
theorem exactM (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    (Fin64 (halfM m x) ∧ val (halfM m x) = F32.val x / 2) ∧
      Fin64 (mul64M m (halfM m x) (halfM m x)) ∧
      val (mul64M m (halfM m x) (halfM m x)) = (F32.val x / 2) ^ 2 :=
  ⟨half_exact m hx, sq_exact m hx⟩

theorem absW_spec {x : Binary32} (hx : F32.Fin32 x) : F32.Fin32 (absW x) ∧ F32.val (absW x) = |F32.val x| ∧
    wordOf (absW x) &&& 0x7fffffff#32 = wordOf x &&& 0x7fffffff#32 := by
  have e : absW x = ExecFloat.Binary.abs x := by
    unfold absW
    rw [show (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) from
      (F32.toNatBits_abs x).symm, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]
  refine ⟨F32.abs_fin hx, F32.val_abs hx, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [F32.ax_toNat, F32.toNatBits_abs, F32.ax_toNat, Nat.mod_mod]

theorem sgW_eq (x : Binary32) : sgW (wordOf x) (wordOf x &&& 0x7fffffff#32) =
    if decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) = true then 0x8000000000000000#64 else 0#64 := by
  have hb := F32.bits32_lt x
  apply BitVec.eq_of_toNat_eq
  unfold sgW
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_sub, F32.ax_toNat, F32.wordOf_toNat, Nat.shiftLeft_eq]
  by_cases h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left (by simpa using h), show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]; omega
  · rw [ite_eq_right (by simpa using h), show (0#64).toNat = 0 from rfl]; omega

/-- `I₁` from `|x|` and the sign. -/
theorem i1_sgn {x : Binary32} (hx : F32.Fin32 x) :
    (if decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) = true then -besG 1 |F32.val x| else besG 1 |F32.val x|) =
      i1R (F32.val x) := by
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  rw [i1R_besG, besG, besG, pow_one, pow_one]
  by_cases h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left (by simpa using h), abs_of_nonpos (s2 h)]
    rw [show (-F32.val x / 2) ^ 2 = (F32.val x / 2) ^ 2 by ring]; ring
  · rw [ite_eq_right (by simpa using h), abs_of_nonneg (s1 (not_le.1 h))]

private theorem close_fin {y : Binary32} {v : ℝ} (h : Pow.Close32 y v 0) (v0 : v ≠ 0) (hv : |v| ≤ 2 ^ 128 * (1 - 3 / 2 ^ 24)) :
    F32.Fin32 y ∧ |F32.val y - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v := by
  rcases h with h | ⟨-, h⟩
  · exact h
  · exfalso
    rw [zpow_zero, one_mul, Pow.max32] at h
    have u := F32.ulp_le_pow (E := 127) v0 (hv.trans_lt (by norm_num)) (by norm_num)
    norm_num at h hv u; linarith only [h, hv, u]

theorem small32 : 2 ^ 128 * (1 - 3 / 2 ^ 24) ≤ (2 : ℝ) ^ 128 * (1 - 29 / 2 ^ 28) := by norm_num

/-- **`i0f` within an ulp** in every mode. -/
theorem i0_specM (m : Mode) (name : String) (fm : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {e : ℕ} {c : ℕ × ℕ}
    (ok : BesOK e 0 T w ws S C c) (hl : loW.toNat < T.toNat) :
    I0Spec32 ((IR.Fn1.mk name (anyIR fm false T w ws S)).runM m) 0 := by
  have hf := i0_spec name false fm ok
  rw [besIR_run] at hf
  rw [anyIR_runM]
  have hp : ∀ v, |besG 0 v| = besG 0 v := fun v => abs_of_pos (by
    rw [besG, pow_zero, one_mul]; exact serF_pos 0 (sq_nonneg _))
  refine patch0 hf ok.hT.2.le (fun x hx h => ?_) (fun x hx h => ?_) fun x h => ?_
  · rw [i0R_besG]; exact ((le_abs_self _).trans (small_lt ok hx h).2).trans_lt (by norm_num)
  · by_cases h1 : (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat
    · have e : anyF m fm false T w ws S x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
        unfold anyF
        dsimp only
        rw [ite_eq_right fun c => absurd ((sub_lt hl).1 c).1 (not_le.2 h1), ite_eq_left h1, ite_eq_right (by decide)]
      rw [e]; exact one_close (lo_val hx h1)
    · obtain ⟨hle, hs⟩ := small_lt ok hx h
      have e : anyF m fm false T w ws S x = rndM m (mul64M m (besY m false fm false w ws S x) (dirM m)) := by
        unfold anyF besY serM
        dsimp only
        rw [ite_eq_left ((sub_lt hl).2 ⟨not_lt.1 h1, h⟩), ite_eq_right (by decide), ite_eq_right (by decide)]
        rfl
      obtain ⟨fy, ey, hE⟩ := besY_spec m false fm false ok hx hle (by simp)
      replace ey := ey.trans (mul_le_mul_of_nonneg_right
        (hE.trans (show (1 : ℝ) / 2 ^ 29 ≤ 1 / 2 ^ 27 by norm_num)) (abs_nonneg _))
      rw [Bool.toNat_false, hp] at ey
      rw [hp] at hs
      have g1 : 1 ≤ besG 0 (F32.val x) := by
        rw [besG, pow_zero, one_mul]
        refine le_trans (le_of_eq ?_) ((bC_le_serS 0 (sq_nonneg _) 0 0).trans (serS_le 0 (sq_nonneg _) 0 0))
        unfold bC bD; norm_num
      have k := (close_sgn m (show Rl _ _ (1 / 2 ^ 27) from ⟨fy, ey⟩) (by positivity) (by norm_num)
        (le_trans (by norm_num) g1) (hs.trans small32) false)
      simp only [Bool.false_eq_true, ite_false, dirSM_zero] at k
      rw [e, i0R_besG]
      exact close_fin k (by linarith only [g1]) (by rw [hp]; exact hs)
  · have e : anyF m fm false T w ws S x = ExecFloat.Binary.ofNatBits (coldW false (wordOf x) (wordOf x &&& 0x7fffffff#32)).toNat := by
      unfold anyF
      dsimp only
      rw [ite_eq_right fun c => h ((sub_lt hl).1 c).2, ite_eq_right (by omega)]
    rw [e]; exact coldW_far false fm w ws S h

/-- **`i1f` within an ulp** in every mode. -/
theorem i1_specM (m : Mode) (name : String) (fm : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {e : ℕ} {c : ℕ × ℕ}
    (ok : BesOK e 1 T w ws S C c) (hl : loW.toNat < T.toNat) :
    I1Spec32 ((IR.Fn1.mk name (anyIR fm true T w ws S)).runM m) 0 := by
  have hf := i1_spec name false fm ok
  rw [besIR_run] at hf
  rw [anyIR_runM]
  have lo : ∀ x, (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat → anyF m fm true T w ws S x = half32 m x := fun x h1 => by
    unfold anyF
    dsimp only
    rw [ite_eq_right fun c => absurd ((sub_lt hl).1 c).1 (not_le.2 h1), ite_eq_left h1, ite_eq_left rfl]
  have z : ∀ x, F32.Fin32 x → F32.val x = 0 → anyF m fm true T w ws S x = x := fun x hx h0 => by
    have h := F32.word_zero hx h0
    have hb := F32.bits32_lt x
    rw [lo x (by rw [F32.ax_toNat, h]; decide)]
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e
    · rw [show x = ExecFloat.Binary.ofNatBits 0 by rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]]
      cases m <;> decide +kernel
    · rw [show x = ExecFloat.Binary.ofNatBits 0x80000000 by rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]]
      cases m <;> decide +kernel
  refine patch1 hf ok.hT.2.le (fun x hx h => ?_) (fun x hx h => ?_) (fun x h => ?_) z
  · rw [i1R_besG]; exact (small_lt ok hx h).2.trans_lt (by norm_num)
  · by_cases h0 : F32.val x = 0
    · have g : i1R (F32.val x) = 0 := by rw [i1R_besG, h0, besG]; norm_num
      rw [z x hx h0, g, h0, sub_zero, abs_zero, zpow_zero, one_mul]
      refine ⟨hx, ?_⟩
      have := F32.ulp_ge 0
      rwa [abs_zero, mul_zero] at this
    by_cases h1 : (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat
    · rw [lo x h1]; exact half_close m hx (lo_val hx h1)
    obtain ⟨fa, va, wa⟩ := absW_spec hx
    obtain ⟨hle, hs⟩ := small_lt ok hx h
    have a0 : 0 < F32.val (absW x) := by rw [va]; exact abs_pos.2 h0
    have a1 : 1 / 2 ^ 149 ≤ F32.val (absW x) := by
      rw [va]; have := abs_val_ge hx h0
      rwa [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at this
    have q1 : 1 ≤ serF 1 ((F32.val (absW x) / 2) ^ 2) := by
      refine le_trans (le_of_eq ?_) ((bC_le_serS 1 (sq_nonneg _) 0 0).trans (serS_le 1 (sq_nonneg _) 0 0))
      unfold bC bD; norm_num
    have g1 : 1 / 2 ^ 150 ≤ besG 1 (F32.val (absW x)) := by
      rw [besG, pow_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left q1 (by linarith only [a0]))
      norm_num at a1 ⊢; linarith only [a1]
    have gp : 0 < besG 1 (F32.val (absW x)) := lt_of_lt_of_le (by positivity) g1
    rw [abs_besG, ← va] at hs
    have e : anyF m fm true T w ws S x =
        rndM m (mul64M m (besY m false fm true w ws S (absW x))
          (dirSM m (sgW (wordOf x) (wordOf x &&& 0x7fffffff#32)))) := by
      unfold anyF besY serM
      dsimp only
      rw [ite_eq_left ((sub_lt hl).2 ⟨not_lt.1 h1, h⟩), ite_eq_left rfl, ite_eq_left rfl, wa]
      rfl
    obtain ⟨fy, ey, hE⟩ := besY_spec m false fm true ok fa (by rw [va, abs_abs]; exact hle) (fun _ => a0.ne')
    replace ey := ey.trans (mul_le_mul_of_nonneg_right
      (hE.trans (show (1 : ℝ) / 2 ^ 29 ≤ 1 / 2 ^ 27 by norm_num)) (abs_nonneg _))
    rw [Bool.toNat_true, abs_of_pos gp] at ey
    have k := close_sgn m (show Rl _ _ (1 / 2 ^ 27) from ⟨fy, ey⟩) (by positivity) (by norm_num)
      (le_trans (by norm_num) g1) (hs.trans small32) (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
    rw [← sgW_eq, va, i1_sgn hx] at k
    have n0 : i1R (F32.val x) ≠ 0 := abs_pos.1 (by rw [i1R_besG, abs_besG, ← va]; exact gp)
    rw [e]
    refine close_fin k n0 ?_
    rw [i1R_besG, abs_besG, ← va]; exact hs
  · have e : anyF m fm true T w ws S x = ExecFloat.Binary.ofNatBits (coldW true (wordOf x) (wordOf x &&& 0x7fffffff#32)).toNat := by
      unfold anyF
      dsimp only
      rw [ite_eq_right fun c => h ((sub_lt hl).1 c).2, ite_eq_right (by omega)]
    rw [e]; exact coldW_far false fm w ws S h

/-! ## The registrations -/

open Mathri.Registry Mathri.Special.BesselI.F32.Data Mathri.Special.BesselI.F32.P0.Inst

/-- `mathri_i0f_p0_any`, with FMA or without. -/
def i0Fn (fm : Bool) : Fn1 :=
  ⟨"mathri_i0f_p0_any",
    anyIR fm false 0x42b7cd32#32 (i0W.headD 0) (i0W.tail.take 80) i0S⟩

/-- `mathri_i1f_p0_any`, with FMA or without. -/
def i1Fn (fm : Bool) : Fn1 :=
  ⟨"mathri_i1f_p0_any",
    anyIR fm true 0x42b7d002#32 (i1W.headD 0) (i1W.tail.take 79) i1S⟩

theorem i0Fn_spec (fm : Bool) (m : Mode) : I0Spec32 ((i0Fn fm).runM m) 0 :=
  i0_specM m _ fm i0_ok (by decide)

theorem i1Fn_spec (fm : Bool) (m : Mode) : I1Spec32 ((i1Fn fm).runM m) 0 :=
  i1_specM m _ fm i1_ok (by decide)

def i0Cert (fm : Bool) : CertifiedI0f where
  fn := i0Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0Cert"
  sound := (funext (i0Fn fm).runM_nearest : (i0Fn fm).runM .nearest = (i0Fn fm).run) ▸
    i0Fn_spec fm .nearest

def i1Cert (fm : Bool) : CertifiedI1f where
  fn := i1Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1Cert"
  sound := (funext (i1Fn fm).runM_nearest : (i1Fn fm).runM .nearest = (i1Fn fm).run) ▸
    i1Fn_spec fm .nearest

def i0Alt (fm : Bool) : AnyMode32 where
  F := i0f
  onRun f a := match a with
    | .cr => I0Spec32CR f
    | .p n => I0Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI0f (i0Cert fm)
  anyMode := i0Fn_spec fm
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0Fn_spec"

def i1Alt (fm : Bool) : AnyMode32 where
  F := i1f
  onRun f a := match a with
    | .cr => I1Spec32CR f
    | .p n => I1Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI1f (i1Cert fm)
  anyMode := i1Fn_spec fm
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1Fn_spec"

theorem i0f_alt_any (p : CertifiedI0f) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I0Spec32 (p.fn.runAlt (i0Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i0Fn_spec fm m

theorem i1f_alt_any (p : CertifiedI1f) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I1Spec32 (p.fn.runAlt (i1Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i1Fn_spec fm m

def i0AltFma : AltMode32 where
  F := i0f
  onRun := (i0Alt true).onRun
  promise_iff := (i0Alt true).promise_iff
  impl := ofI0f i0f_p0
  alt := i0Alt true
  anyMode := i0f_alt_any i0f_p0 true rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0f_alt_any"

def i0AltNoFma : AltMode32 where
  F := i0f
  onRun := (i0Alt false).onRun
  promise_iff := (i0Alt false).promise_iff
  impl := ofI0f i0f_p0NoFma
  alt := i0Alt false
  anyMode := i0f_alt_any i0f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0f_alt_any"

def i1AltFma : AltMode32 where
  F := i1f
  onRun := (i1Alt true).onRun
  promise_iff := (i1Alt true).promise_iff
  impl := ofI1f i1f_p0
  alt := i1Alt true
  anyMode := i1f_alt_any i1f_p0 true rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1f_alt_any"

def i1AltNoFma : AltMode32 where
  F := i1f
  onRun := (i1Alt false).onRun
  promise_iff := (i1Alt false).promise_iff
  impl := ofI1f i1f_p0NoFma
  alt := i1Alt false
  anyMode := i1f_alt_any i1f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1f_alt_any"

/-- As `i0AltFma`, for the program of the SPMD versions. -/
def i0AltSpmd : AltMode32 where
  F := i0f
  onRun := (i0Alt true).onRun
  promise_iff := (i0Alt true).promise_iff
  impl := ofI0f i0f_p0Spmd
  alt := i0Alt true
  anyMode := i0f_alt_any i0f_p0Spmd true rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0f_alt_any"

/-- As `i0AltNoFma`, for the program of the SPMD versions. -/
def i0AltSpmdNoFma : AltMode32 where
  F := i0f
  onRun := (i0Alt false).onRun
  promise_iff := (i0Alt false).promise_iff
  impl := ofI0f i0f_p0SpmdNoFma
  alt := i0Alt false
  anyMode := i0f_alt_any i0f_p0SpmdNoFma false rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0f_alt_any"

/-- As `i1AltFma`, for the program of the SPMD versions. -/
def i1AltSpmd : AltMode32 where
  F := i1f
  onRun := (i1Alt true).onRun
  promise_iff := (i1Alt true).promise_iff
  impl := ofI1f i1f_p0Spmd
  alt := i1Alt true
  anyMode := i1f_alt_any i1f_p0Spmd true rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1f_alt_any"

/-- As `i1AltNoFma`, for the program of the SPMD versions. -/
def i1AltSpmdNoFma : AltMode32 where
  F := i1f
  onRun := (i1Alt false).onRun
  promise_iff := (i1Alt false).promise_iff
  impl := ofI1f i1f_p0SpmdNoFma
  alt := i1Alt false
  anyMode := i1f_alt_any i1f_p0SpmdNoFma false rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1f_alt_any"

end Mathri.Special.BesselI.F32.P0.Any
