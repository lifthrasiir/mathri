/-
The binary32 `exp2` of `Mathri.Exp2.F32.Fn` against its promises: `+∞` from `128` up, `+0` from
`-150` down, and between them `rnd(y)` with `y` the binary64 kernel (`e2Ker_spec`).

Without exceptions it is faithful with no axiom (`e2Fn_faithful`): `y` is within `3·2^-53·2^x`
of `2^x`. With the hard cases of `Mathri.TMD.exp2f_tmd` as its exceptions it is correctly rounded
(`e2Fn_cr`).
-/
import Mathri.Exp2.F32.Kernel
import Mathri.Exp2.Spec
import Mathri.Exp2.F32.CR.TMD
import Mathri.F64.Cvt
import Mathri.Sin.F32.CR.Spec
import Mathri.Sin.F32.P0.Faithful

namespace Mathri.Exp2

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The ends of the range -/

theorem wHi_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wHi32 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wHi32 : Binary32) = 128 := by
  have := Mathri.Sin.of_decodes (w := wHi32) (q := 128) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem wLo_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wLo32 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wLo32 : Binary32) = -9830399 / 65536 := by
  have := Mathri.Sin.of_decodes (w := wLo32) (q := -9830399 / 65536) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- A binary32 below `128` is at most `128 - 2^-17`. -/
theorem f32_lt_128 {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x < 128) :
    F32.val x ≤ 128 - 1 / 2 ^ 17 := by
  by_cases h64 : (2 : ℝ) ^ (6 : ℤ) ≤ |F32.val x|
  · obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 6 h64
    rw [hn] at h ⊢
    have e : (2 : ℝ) ^ ((6 : ℤ) - 23) = 1 / 2 ^ 17 := by norm_num
    rw [e] at h ⊢
    have : (n : ℝ) < 2 ^ 24 := by
      have := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 1 / 2 ^ 17)).1
        (h.trans_eq (by norm_num : (128 : ℝ) = 2 ^ 24 * (1 / 2 ^ 17)))
      exact this
    have : (n : ℝ) ≤ 2 ^ 24 - 1 := by
      have : n < 2 ^ 24 := by exact_mod_cast this
      have : n ≤ 2 ^ 24 - 1 := by omega
      exact_mod_cast this
    nlinarith
  · push Not at h64
    have := (abs_lt.1 h64).2
    norm_num at this ⊢; linarith

/-- A binary32 below `-150 + 2^-16` is at most `-150`. -/
theorem f32_le_m150 {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x < -9830399 / 65536) :
    F32.val x ≤ -150 := by
  have h7 : (2 : ℝ) ^ (7 : ℤ) ≤ |F32.val x| := by
    rw [abs_of_neg (by linarith)]; norm_num; linarith
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 7 h7
  rw [hn] at h ⊢
  have e : (2 : ℝ) ^ ((7 : ℤ) - 23) = 1 / 65536 := by norm_num
  rw [e] at h ⊢
  have : (n : ℝ) < -9830399 := by linarith
  have : (n : ℝ) ≤ -9830400 := by
    have : n < -9830399 := by exact_mod_cast this
    have : n ≤ -9830400 := by omega
    exact_mod_cast this
  linarith

/-- `RN(2^x) = 0` from `x ≤ -150` down. -/
theorem roundAt_two_rpow_tiny {X : ℝ} (h : X ≤ -150) : Model.roundAt F32.fmt ((2 : ℝ) ^ X) = 0 := by
  apply Model.AlgebraicRounding.roundAt_eq_zero_of_le_halfMinSubnormal _ _
    (Mathri.Real.two_rpow_pos X).le
  rw [Formats.Flocq.bpow_binaryRadix]
  have e : Model.AlgebraicRounding.lowerExponent F32.fmt = -150 := by decide
  rw [e]
  have := Mathri.Real.two_rpow_le h
  rw [show (-150 : ℝ) = ((-150 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int] at this
  exact this

/-- `2^(-2^-17) ≤ 1 - 2^-20`. -/
theorem two_rpow_m17 : (2 : ℝ) ^ (-(1 / 2 ^ 17 : ℝ)) ≤ 1 - 1 / 2 ^ 20 := by
  by_contra hc
  push Not at hc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ 17 := ⟨_, rfl⟩
  have hnr : (n : ℝ) = 2 ^ 17 := by rw [hn]; norm_num
  have hp : ((2 : ℝ) ^ (-(1 / 2 ^ 17 : ℝ))) ^ n = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hnr]
    norm_num
  have h1 : (1 + -(1 / 2 ^ 20) : ℝ) ^ n < ((2 : ℝ) ^ (-(1 / 2 ^ 17 : ℝ))) ^ n :=
    pow_lt_pow_left₀ (by rw [← sub_eq_add_neg]; exact hc) (by norm_num) (by rw [hn]; norm_num)
  have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2 ^ 20) by norm_num) n
  rw [hp] at h1
  rw [hnr] at h2
  generalize (1 + -(1 / 2 ^ 20 : ℝ)) ^ n = P at h1 h2
  norm_num at h2
  linarith

/-- A value within `2^-50` of `2^X` is in binary32's finite range. -/
theorem e2_range {X y : ℝ} (hX : X ≤ 128 - 1 / 2 ^ 17)
    (hy : |y - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 50 * (2 : ℝ) ^ X) :
    |y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
  rw [F32.posMax_eq]
  have h1 : (2 : ℝ) ^ X ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 20) := by
    calc (2 : ℝ) ^ X ≤ 2 ^ ((128 : ℝ) + -(1 / 2 ^ 17)) := Mathri.Real.two_rpow_le (by linarith)
      _ = 2 ^ (128 : ℝ) * 2 ^ (-(1 / 2 ^ 17 : ℝ)) := Mathri.Real.two_rpow_add _ _
      _ ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 20) :=
          mul_le_mul_of_nonneg_left two_rpow_m17 (by positivity)
  have e : (2 : ℝ) ^ (128 : ℝ) = 2 ^ (128 : ℕ) := by
    rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e] at h1
  have h0 := Mathri.Real.two_rpow_pos X
  have hy1 := (abs_le.1 hy).1
  have hy2 := (abs_le.1 hy).2
  have hy0 : 0 ≤ y := by
    have : 1 / 2 ^ 50 * (2 : ℝ) ^ X ≤ 2 ^ X := by
      have : (1 : ℝ) / 2 ^ 50 ≤ 1 := by norm_num
      nlinarith
    linarith
  rw [abs_of_nonneg hy0]
  norm_num at h1 hy2 ⊢
  linarith

/-! ## The main path -/

/-- The kernel's value, rounded to binary32, against `2^x`. -/
theorem e2Main {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 < F32.val x) (hhi : F32.val x < 128) :
    F32.Fin32 (rndF (e2KerF W x)) ∧
      F32.val (rndF (e2KerF W x)) = Model.roundAt F32.fmt (val (e2KerF W x)) ∧
      |val (e2KerF W x) - (2 : ℝ) ^ F32.val x| ≤ Mathri.TMD.exp2fB (F32.val x) := by
  obtain ⟨hf, hb⟩ := e2Ker_spec hI hx hlo hhi
  obtain ⟨f', v'⟩ := rnd_spec_max hf (e2_range (f32_lt_128 hx hhi) (hb.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Mathri.Real.two_rpow_pos _).le)))
  exact ⟨f', v', hb⟩

theorem e2_faithful_of {X y : ℝ} (hy : |y - (2 : ℝ) ^ X| ≤ Mathri.TMD.exp2fB X) :
    |Model.roundAt F32.fmt y - (2 : ℝ) ^ X| ≤ F32.ulp ((2 : ℝ) ^ X) := by
  refine F32.faithful (hy.trans ?_)
  have h := half_ulp_rel ((2 : ℝ) ^ X)
  have h0 := Mathri.Real.two_rpow_pos X
  rw [abs_of_pos h0] at h
  unfold Mathri.TMD.exp2fB
  have : (3 : ℝ) / 2 ^ 53 ≤ 2 ^ (-25 : ℤ) := by norm_num
  nlinarith

/-! ## The whole function -/

theorem e2ExF_skip (l : List (BitVec 32 × BitVec 32)) (ux : BitVec 32) (d : Binary32)
    (h : ∀ p ∈ l, p.1 ≠ ux) : e2ExF l ux d = d := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    have : ¬ (ux ^^^ w).toNat < (1#32).toNat := by
      intro hlt
      have h0 : ux ^^^ w = 0#32 := BitVec.eq_of_toNat_eq (by simp at hlt ⊢; omega)
      have : ux = w := by
        have := congrArg (· ^^^ w) h0
        simpa [BitVec.xor_assoc] using this
      exact h (w, y) (by simp) this.symm
    simp only [e2ExF, this, ite_false]
    exact ih (fun p hp => h p (by simp [hp]))

theorem word32_toNat (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]

/-- A finite `x` passes the program's finiteness test. -/
theorem e2_finlt {x : Binary32} (hx : F32.Fin32 x) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hfw := (F32.fin_iff_word x).1 hx
  rw [word_abs_toNat _ hw, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]; omega

/-- The shell from `hi` up. -/
theorem e2FG_hi {hi lo : ℕ} (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32)) {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) ≤ F32.val x) :
    e2FG hi lo ker ex x = inf32 := by
  have : ¬ x < (ExecFloat.Binary.ofNatBits hi : Binary32) := by
    rw [F32.lt_iff hx hHf]; linarith
  unfold e2FG; simp only [e2_finlt hx, this, ite_true, ite_false]; rfl

/-- The shell below `lo`. -/
theorem e2FG_lo {hi lo : ℕ} (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32))
    (hLf : F32.Fin32 (ExecFloat.Binary.ofNatBits lo : Binary32)) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32))
    (h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits lo : Binary32)) :
    e2FG hi lo ker ex x = zero32 := by
  unfold e2FG
  simp only [e2_finlt hx, (F32.lt_iff hx hHf).2 h1, (F32.lt_iff hx hLf).2 h2, ite_true]; rfl

/-- The shell between `lo` and `hi`: the kernel, rounded, after the exceptions. -/
theorem e2FG_main {hi lo : ℕ} (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32))
    (hLf : F32.Fin32 (ExecFloat.Binary.ofNatBits lo : Binary32)) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32))
    (h2 : F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) ≤ F32.val x) :
    e2FG hi lo ker ex x = e2ExF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndF (ker x)) := by
  have : ¬ x < (ExecFloat.Binary.ofNatBits lo : Binary32) := by
    rw [F32.lt_iff hx hLf]; linarith
  unfold e2FG
  simp only [e2_finlt hx, (F32.lt_iff hx hHf).2 h1, this, ite_true, ite_false]

/-- The shell on the non-finite inputs. -/
theorem e2FG_special (hi lo : ℕ) (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e2FG hi lo ker ex x) = true) ∧
    e2FG hi lo ker ex inf32 = inf32 ∧ e2FG hi lo ker ex ninf32 = zero32 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hnf : ¬ F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hlt : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x7f800000#32).toNat := by
      have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
        by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
      rw [word_abs_toNat _ (hw x), hinf]; have := hw x; omega
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ c).toNat < (1#32).toNat := by
      intro c hc hlt'
      have h0 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ c = 0#32 :=
        BitVec.eq_of_toNat_eq (by simp at hlt' ⊢; omega)
      have hxc : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
        have := congrArg (· ^^^ c) h0
        simpa [BitVec.xor_assoc] using this
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e2FG
    simp only [hlt, hne 0x7f800000#32 (by decide), hne 0xff800000#32 (by decide), ite_false]
    decide
  · unfold e2FG inf32; simp +decide only [ite_true, ite_false]
  · unfold e2FG ninf32 zero32; simp +decide only [ite_true, ite_false]

/-- The ends and the non-finite inputs, for any exceptions. -/
theorem e2F_ends (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) : Exp2SpecEnds32 (e2F W ex) := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  obtain ⟨hn, hi, hni⟩ := e2FG_special wHi32 wLo32 (e2KerF W) ex
  refine ⟨fun x hx h => e2FG_hi _ ex hHf hx (by rw [hHv]; exact h),
    fun x hx h => e2FG_lo _ ex hHf hLf hx (by rw [hHv]; linarith) (by rw [hLv]; linarith), hn, hi, hni⟩

/-- **Faithful** without exceptions, with no axiom. -/
theorem e2Fn_faithful {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (name : String) : Exp2Spec32 (e2Fn W [] name).run 0 := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  have hrun : (e2Fn W [] name).run = e2F W [] := funext (e2Fn_run W [] name)
  rw [hrun]
  refine ⟨?_, e2F_ends W []⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHi32 : Binary32) := by rw [hHv]; exact hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLo32 : Binary32)
  · rw [e2F, e2FG_lo _ [] hHf hLf hx h1 h2]
    have hl : F32.val x ≤ -150 := f32_le_m150 hx (by rw [hLv] at h2; exact h2)
    obtain ⟨hzf, hzv⟩ := Mathri.Sin.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have := F32.faithful (z := (2 : ℝ) ^ F32.val x) (s := (2 : ℝ) ^ F32.val x)
      (by rw [sub_self, abs_zero]; linarith [le_trans (by positivity) (F32.ulp_ge ((2 : ℝ) ^ F32.val x))])
    rw [roundAt_two_rpow_tiny hl] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2F, e2FG_main _ [] hHf hLf hx h1 h2, e2ExF]
    have hlo : -150 < F32.val x := by
      rw [hLv] at h2; linarith
    obtain ⟨f', v', hb⟩ := e2Main hI hx hlo hhi
    exact ⟨f', v' ▸ e2_faithful_of hb⟩

/-- The program on the hard cases. -/
def e2HardOK (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32) &&
    ExecFloat.Binary.toNatBits (e2F W ex (ExecFloat.Binary.ofNatBits p.1)) == p.2

/-- **Correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem e2Fn_cr {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {hard : List (ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.Exp2fTMD hard) (hhard : e2HardOK W ex hard = true) :
    Exp2Spec32CR (e2Fn W ex name).run := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  have hrun : (e2Fn W ex name).run = e2F W ex := funext (e2Fn_run W ex name)
  rw [hrun]
  refine ⟨?_, e2F_ends W ex⟩
  intro x hx hhi
  have h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHi32 : Binary32) := by rw [hHv]; exact hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLo32 : Binary32)
  · rw [e2F, e2FG_lo _ ex hHf hLf hx h1 h2]
    have hl : F32.val x ≤ -150 := f32_le_m150 hx (by rw [hLv] at h2; exact h2)
    obtain ⟨hzf, hzv⟩ := Mathri.Sin.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    rw [zero32, hzv, roundAt_two_rpow_tiny hl]; push_cast; rfl
  push Not at h2
  have hlo : -150 < F32.val x := by rw [hLv] at h2; linarith
  have h := htmd x hx hlo hhi
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at h
    rw [e2F, e2FG_main _ ex hHf hLf hx h1 h2, e2ExF_skip]
    · obtain ⟨f', v', hb⟩ := e2Main hI hx hlo hhi
      have hB0 : 0 ≤ Mathri.TMD.exp2fB (F32.val x) := by
        unfold Mathri.TMD.exp2fB; have := Mathri.Real.two_rpow_pos (F32.val x); positivity
      exact ⟨f', v'.trans (round_eq_of_tmd hB0 h hb)⟩
    · intro p hp he
      have := List.all_eq_true.1 hex p hp
      rw [he, word32_toNat, hl] at this
      simp at this
  | some y =>
    rw [hl] at h
    have hm := List.all_eq_true.1 hhard _ (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hyf, hval⟩ := hm
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at hval
    have e : e2F W ex x = ExecFloat.Binary.ofNatBits y := by
      rw [← hval, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [e]
    exact ⟨hyf, h.symm⟩

end Mathri.Exp2
