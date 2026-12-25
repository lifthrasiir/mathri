/-
`sinhcf` correctly rounded (`shcrFn`), without FMA, from a binary64 `sinhc` within an ulp whose body the
program calls. With `X = x` in binary64:

    |x| < 2^-14                          rnd(1 + X²) = 1
    |x| = the word 0x3d97540a            rnd(sinhc X - 2^-52)
    |x| < the word 0x42bbeaee            rnd(sinhc X)
    finite                               rnd(X²·2^200) = +∞
    ±∞: +∞;  NaN: NaN

The binary64 value is within `2^-52` relatively, and `Mathri.TMD.sinhcf_tmd` says that it rounds as
`sinhc x` does, but for the listed inputs, on which the program is run (`HardOK`): on `0x3d97540a` the binary64 value is
a tie, just above `sinhc x`, and the program takes the one below. The two outer arms raise
the flags of their results.
-/
module

public import Mathri.Special.Sinhc.Spec
public import Mathri.Special.F32.WideTMD
public import Mathri.Special.F64.CallD
public import Mathri.Special.F32.WideShell
import Mathri.Special.Sinhc.F32.Fn
import Mathri.Special.Sinhc.Real
import Mathri.Special.F32.WideCR
import Mathri.F32.Class
import Mathri.F32.Step
import Mathri.F32.CellPoly
import Mathri.F32.RndW
import Mathri.F64.EFT
import Mathri.F32.Decode
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinhc.F32.CR

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The program, `s` the C function `cn`. -/
def shcrIR (cn : String) (s : Fn1D) : Exp [.f32] .f32 :=
  -- [w, x]
  .let_ "w" (.and (.bits (v# 0)) (.word (0x7fffffff#32)))
  -- [X, w, x]
  (.let_ "X" (.ext (v# 1))
  (.ite (.ult (v# 1) (.word (0x38800000#32)))
    (.rnd (.add64 (.f64 0x3ff0000000000000) (.mul64 (v# 0) (v# 0))))
  (.ite (.ult (v# 1) (.word (0x42bbeaee#32))) 
    -- [y', y, X, w, x]
    (.let_ "yp" (callD cn s (v# 0)) (.let_ "" (.sub64 (v# 0) (.f64 0x3cb0000000000000))
      (.rnd (.ite (.eq (v# 3) (.word (0x3d97540a#32))) (v# 0) (v# 1)))))
  (.ite (.ult (v# 1) (.word (0x7f800000#32)))
    (.rnd (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 0x4c70000000000000)))
  (.ite (.eq (v# 1) (.word (0x7f800000#32))) (.ofBits (.word (0x7f800000#32)))
    (.ofBits (.word (0x7fc00000#32))))))))

/-- The binary64 value that is rounded, `w` the word of `|x|`. -/
def shcrY (s : Binary64 → Binary64) (w : BitVec 32) (x : Binary32) : Binary64 :=
  if w = 0x3d97540a#32 then s (extF x) - d64 0x3cb0000000000000 else s (extF x)

/-- The model of `shcrIR`. -/
def shcrF (s : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x38800000#32).toNat then
    rndF (d64 0x3ff0000000000000 + extF x * extF x)
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x42bbeaee#32).toNat then
    rndF (shcrY s (F32.wordOf x &&& 0x7fffffff#32) x)
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    rndF (extF x * extF x * d64 0x4c70000000000000)
  else if F32.wordOf x &&& 0x7fffffff#32 = 0x7f800000#32 then F32.inf32
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The program. -/
def shcrFn (name cn : String) (s : Fn1D) : Fn1 := ⟨name, shcrIR cn s⟩

theorem shcrFn_run (name cn : String) (s : Fn1D) : (shcrFn name cn s).run = shcrF s.run := by
  funext x
  unfold Fn1.run shcrFn shcrIR shcrF
  unfold shcrY
  simp only [Exp.evalP, Env.get, callD, decide_eq_true_eq]
  split_ifs <;> rfl

/-- The listed inputs, of both signs: the program gives the listed word. -/
def HardOK (s : Binary64 → Binary64) (hard : List (ℕ × ℕ)) : Prop :=
  (hard.lookup 0x3d97540a).isSome = true ∧ ∀ p ∈ hard,
    ExecFloat.Binary.toNatBits (rndF (shcrY s (BitVec.ofNat 32 p.1) (ExecFloat.Binary.ofNatBits p.1))) =
      p.2 ∧
    ExecFloat.Binary.toNatBits
      (rndF (shcrY s (BitVec.ofNat 32 p.1) (ExecFloat.Binary.ofNatBits (p.1 + 2 ^ 31)))) = p.2 ∧
    F32.Fin32 (ExecFloat.Binary.ofNatBits p.2 : Binary32)

/-- An error of an ulp, relatively, for a value of 1 or more. -/
theorem rel1 {y v : ℝ} (h : |y - v| ≤ 2 ^ (0 : ℤ) * ulp v) (hv : 1 ≤ v) :
    |y - v| ≤ 2 / 2 ^ 53 * |v| := by
  rw [zpow_zero, one_mul] at h
  have v0 : 0 < v := by linarith only [hv]
  obtain ⟨E, h1, h2⟩ := exists_binade v0.ne'
  have hE : -1 ≤ E := by
    by_contra hc
    have k : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [abs_of_pos v0] at h2
    rw [zpow_zero] at k
    linarith only [k, hv, h2]
  have h3 := ulp_le_of_lt (E := E + 1) v0.ne' (by omega) h2
  have h4 : (2 : ℝ) ^ (E + 1 - 53) = 2 / 2 ^ 53 * 2 ^ E := by
    rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
  rw [h4] at h3
  linarith only [h, h3, h1]

/-- The binary64 value below the overflow word. -/
theorem ker_close {s : Binary64 → Binary64} (hs : SinhcSpec64 s 0) {x : Binary32} (hx : F32.Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42bbeaee) :
    Fin64 (s (extF x)) ∧ |val (s (extF x)) - sinhcR (F32.val x)| ≤ 2 / 2 ^ 53 * |sinhcR (F32.val x)| ∧
      sinhcR (F32.val x) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 19) := by
  have h2 := F32.word_lt_le32 hx (by norm_num) hw
  rw [ovf'] at h2
  have hv : sinhcR (F32.val x) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 19) := by
    by_cases h0 : F32.val x = 0
    · rw [h0, sinhcR, ite_eq_left rfl]; norm_num
    have ha : 0 < |F32.val x| := abs_pos.2 h0
    have h3 := ovf_lo32 ha h2
    rwa [← sinhcR_of_ne ha.ne', sinhcR_abs] at h3
  obtain ⟨fX, vX⟩ := ext_spec hx
  have hs1 := hs.1 _ fX (by
    rw [vX]
    refine lt_of_le_of_lt hv ?_
    calc (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 19) < 2 ^ 128 := by norm_num
      _ ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [vX] at hs1
  exact ⟨hs1.1, rel1 hs1.2 (one_le_sinhcR _), hv⟩

/-- `2^200`. -/
theorem w200 : Fin64 (d64 0x4c70000000000000) ∧ val (d64 0x4c70000000000000) = 2 ^ 200 := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x4c70000000000000) (q := 2 ^ 200) (by decide +kernel)
  exact ⟨f, by rw [e]; norm_num⟩

/-- The overflow arm. -/
theorem big_arm {x : Binary32} (hx : F32.Fin32 x) (h : 64 ≤ |F32.val x|) :
    rndF (extF x * extF x * d64 0x4c70000000000000) = F32.inf32 := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨fw, ew⟩ := w200
  have hM := F32.abs_val_lt x hx
  have b0 := mul_self_le_mul_self (by norm_num) h
  have b1 := mul_self_le_mul_self (abs_nonneg _) hM.le
  rw [abs_mul_abs_self] at b0 b1
  have p0 : 0 ≤ F32.val x * F32.val x := mul_self_nonneg _
  have big : (2 : ℝ) ^ 500 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have f1 : Fin64 (extF x * extF x) := mul_fin fX fX (by
    rw [vX, abs_of_nonneg p0]
    refine b1.trans (le_trans ?_ big); norm_num)
  have r1 := abs_le.1 (rn64 (val (extF x) * val (extF x)))
  rw [← mul_val f1, vX, abs_of_nonneg p0] at r1
  have c0 : 1 ≤ val (extF x * extF x) := by norm_num at b0 r1; linarith only [b0, r1.1, t1]
  have c1 : val (extF x * extF x) ≤ 2 ^ 258 := by norm_num at b1 r1 ⊢; linarith only [b1, r1.2, t1]
  have p1 : 0 ≤ val (extF x * extF x) * 2 ^ 200 := by positivity
  have f2 : Fin64 (extF x * extF x * d64 0x4c70000000000000) := mul_fin f1 fw (by
    rw [ew, abs_of_nonneg p1]
    calc val (extF x * extF x) * 2 ^ 200 ≤ 2 ^ 258 * 2 ^ 200 := by gcongr
      _ ≤ 2 ^ 500 := by norm_num
      _ ≤ _ := big)
  have r2 := (abs_le.1 (rn64 (val (extF x * extF x) * val (d64 0x4c70000000000000)))).1
  rw [← mul_val f2, ew, abs_of_nonneg p1] at r2
  refine rnd_inf f2 ?_
  norm_num at r2 ⊢
  linarith only [r2, c0, t1]

/-- The arm of the small inputs. -/
theorem small_arm {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 1 / 2 ^ 14) :
    rndF (d64 0x3ff0000000000000 + extF x * extF x) = one32 := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨f1, e1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at e1
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have p0 : 0 ≤ F32.val x * F32.val x := mul_self_nonneg _
  have b1 := mul_self_le_mul_self (abs_nonneg _) h.le
  rw [abs_mul_abs_self] at b1
  have big : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) two64_le
  have f2 : Fin64 (extF x * extF x) := mul_fin fX fX (by
    rw [vX, abs_of_nonneg p0]; norm_num at b1; linarith only [b1, big])
  have r1 := abs_le.1 (rn64 (val (extF x) * val (extF x)))
  rw [← mul_val f2, vX, abs_of_nonneg p0] at r1
  have c1 : val (extF x * extF x) ≤ 1 / 2 ^ 27 := by
    norm_num at b1 r1 t1 ⊢; linarith only [b1, r1.2, t1, p0]
  have c0 : 0 ≤ val (extF x * extF x) := by
    have := Model.roundAt_mono fmt p0
    rwa [roundAt_of_onGrid onGrid_zero, ← vX, ← mul_val f2] at this
  have f3 : Fin64 (d64 0x3ff0000000000000 + extF x * extF x) := add_fin f1 f2 (by
    rw [e1, abs_of_nonneg (by linarith only [c0])]; linarith only [c1, big])
  have r3 := abs_le.1 (rn64 (val (d64 0x3ff0000000000000) + val (extF x * extF x)))
  rw [← add_val f3, e1, abs_of_nonneg (by linarith only [c0])] at r3
  have d0 : 1 ≤ val (d64 0x3ff0000000000000 + extF x * extF x) := by
    have h0 := onGrid_val f1
    rw [e1] at h0
    have := Model.roundAt_mono fmt (show (1 : ℝ) ≤ 1 + val (extF x * extF x) by linarith only [c0])
    rwa [roundAt_of_onGrid h0, ← e1, ← add_val f3, e1] at this
  have d1 : val (d64 0x3ff0000000000000 + extF x * extF x) ≤ 1 + 1 / 2 ^ 26 := by
    norm_num at r3 c1 t1 ⊢; linarith only [r3.2, c1, t1, c0]
  obtain ⟨g, e⟩ := rnd_spec_ovf f3 (by linarith only [d0]) (by norm_num at d1 ⊢; linarith only [d1])
  rw [F32.round_one d0 d1] at e
  obtain ⟨o1, o2⟩ := F32.one_spec
  have k := F32.bits_eq_of_val (e.trans o2.symm) (by rw [o2]; norm_num)
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF _), k, ExecFloat.Binary.ofNatBits_toNatBits, one32]

theorem one_arm {v : ℝ} (h : |v| < 1 / 2 ^ 14) : Model.roundAt F32.fmt (sinhcR v) = 1 := by
  have h1 := sinhc_small (h.le.trans (by norm_num))
  have h2 := mul_self_le_mul_self (abs_nonneg _) h.le
  rw [← sq_abs] at h1
  refine F32.round_one (one_le_sinhcR v) ?_
  have := (abs_le.1 h1).1
  norm_num at this h2 ⊢
  linarith only [this, h2]

/-- **`sinhcf` correctly rounded**, under its axiom. -/
theorem shcrF_spec {s : Binary64 → Binary64} (hs : SinhcSpec64 s 0) {hard : List (ℕ × ℕ)}
    (htmd : Mathri.TMD.WideTMD sinhcR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x42bbeaed) hard)
    (hH : HardOK s hard) : SinhcSpec32CR (shcrF s) := by
  have e1 : (0x38800000#32).toNat = 0x38800000 := rfl
  have e2 : (0x42bbeaee#32).toNat = 0x42bbeaee := rfl
  have e3 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  have small : ∀ {x : Binary32}, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x38800000 →
      |F32.val x| < 1 / 2 ^ 14 := fun hx h => by
    have := (F32.word_cmp32 hx (c := 0x38800000) (by norm_num)).1 h
    rwa [show F32.wordAbs32 0x38800000 = 1 / 2 ^ 14 from thr] at this
  refine ⟨fun x hx hl => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx hl => ?_, fun x hx => ?_⟩
  · unfold shcrF
    rw [F32.ax_toNat, e1, e2]
    split_ifs with h1 h2
    · have h := small hx h1
      rw [small_arm hx h, one_arm h]
      exact F32.one_spec
    · obtain ⟨fy, hy, hv⟩ := ker_close hs hx h2
      have hv1 := one_le_sinhcR (F32.val x)
      have ha := htmd _ (F32.abs_fin hx) (by rw [F32.toNatBits_abs32]; omega)
      rw [F32.val_abs hx, sinhcR_abs] at ha
      cases hc : hard.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) with
      | none =>
        rw [hc] at ha
        have hw : F32.wordOf x &&& 0x7fffffff#32 ≠ 0x3d97540a#32 := fun e => by
          have e' := congrArg BitVec.toNat e
          rw [F32.ax_toNat, ← F32.toNatBits_abs32, show (0x3d97540a#32).toNat = 0x3d97540a from rfl] at e'
          rw [e'] at hc
          have := hH.1
          rw [hc] at this
          exact absurd this (by decide)
        rw [shcrY, ite_eq_right hw]
        exact F32.rnd_cr fy (by linarith only [hv1]) hv hy ha
      | some y =>
        rw [hc] at ha
        obtain ⟨k1, k2, k3⟩ := hH.2 _ (Mathri.CellPoly.mem_of_lookup hc)
        have hb := F32.bits32_lt x
        dsimp only at ha k1 k2 k3
        rw [F32.toNatBits_abs32] at k1 k2
        have ew : F32.wordOf x &&& 0x7fffffff#32 =
            BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
          apply BitVec.eq_of_toNat_eq
          rw [F32.ax_toNat, BitVec.toNat_ofNat]; omega
        rw [ew]
        have : ExecFloat.Binary.toNatBits (rndF (shcrY s
            (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)) x)) = y := by
          rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
          · rw [Nat.mod_eq_of_lt h, ExecFloat.Binary.ofNatBits_toNatBits] at k1
            rwa [Nat.mod_eq_of_lt h]
          · rwa [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by
              omega, ExecFloat.Binary.ofNatBits_toNatBits] at k2
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF _), this, ha]
        exact ⟨k3, rfl⟩
    · exact absurd hl (not_lt.2 (big_ge hx h2))
    · exact absurd hl (not_lt.2 (big_ge hx h2))
    · exact absurd hl (not_lt.2 (big_ge hx h2))
  · unfold shcrF
    have h : |F32.val x| < 1 / 2 ^ 14 := by rw [h0, abs_zero]; positivity
    have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra hc
      exact (F32.val_word_sign x hx).2.2.1 hc h0
    rw [F32.ax_toNat, hw, ite_eq_left (by decide)]
    exact small_arm hx h
  · unfold shcrF
    rw [show F32.wordOf F32.inf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide]
    simp +decide only [ite_true, ite_false]
  · unfold shcrF
    rw [show F32.wordOf F32.ninf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide]
    simp +decide only [ite_true, ite_false]
  · have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42bbeaee := by
      intro hw
      have := (ker_close hs hx hw).2.2
      norm_num at this hl
      linarith only [this, hl]
    have hf := F32.fin_ax hx
    unfold shcrF
    rw [F32.ax_toNat] at hf ⊢
    rw [e1, e2, ite_eq_right (by omega), ite_eq_right hw, ite_eq_left hf]
    refine big_arm hx ?_
    obtain ⟨-, h2, h3⟩ := F32.word_cmp32 hx (c := 0x42bbeaee) (by norm_num)
    rw [ovf] at h2 h3
    rcases Nat.lt_or_eq_of_le (not_lt.1 hw) with h' | h'
    · exact le_trans (by norm_num) (h3 h').le
    · exact le_trans (by norm_num) (h2 h'.symm).ge
  · have h := F32.nan_ax hx
    unfold shcrF
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    rw [e1, e2, e3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun e => by rw [e] at h; exact h (by decide))]
    exact F32.nan32_isNaN

end Mathri.Special.Sinhc.F32.CR
