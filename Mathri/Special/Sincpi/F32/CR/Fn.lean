/-
`sincpif` correctly rounded (`spcrFn`), without FMA, from a binary64 `sincpi` within an ulp whose body the
program calls. With `X = x` in binary64:

    |x| < 2^-14     rnd(1 - X²) = 1
    |x| = the word 0x40419d08       rnd(sincpi X - 2^-59)
    finite          rnd(sincpi X)
    ±∞: +0;  NaN: NaN

The binary64 value is within `2^-52` relatively (`ker_close`), and `Mathri.TMD.sincpif_tmd` says that it
rounds as `sincpi x` does, but for the listed inputs, on which the program is run (`HardOK`): on `0x40419d08` the
binary64 value is a tie, just above `sincpi x < 0`, and the program takes the one below; at a nonzero integer, and so from `2^23` on, it is a zero. The first arm raises the inexact flag of its result.
-/
module

public import Mathri.Special.Sincpi.Spec
public import Mathri.Special.F32.WideTMD
public import Mathri.Special.F64.CallD
public import Mathri.Special.F32.WideShell
import Mathri.Special.Sinc.Real
import Mathri.Pi.F64.Red
import Mathri.Special.F32.WideCR
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Step
import Mathri.F32.CellPoly
import Mathri.F32.RndW
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F32.CR

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The program, `s` the C function `cn`. -/
def spcrIR (cn : String) (s : Fn1D) : Exp [.f32] .f32 :=
  -- [w, x]
  .let_ "w" (.and (.bits (v# 0)) (.word (0x7fffffff#32)))
  -- [X, w, x]
  (.let_ "X" (.ext (v# 1))
  (.ite (.ult (v# 1) (.word (0x38800000#32)))
    (.rnd (.sub64 (.f64 0x3ff0000000000000) (.mul64 (v# 0) (v# 0))))
  (.ite (.ult (v# 1) (.word (0x7f800000#32))) 
    -- [y', y, X, w, x]
    (.let_ "yp" (callD cn s (v# 0)) (.let_ "" (.sub64 (v# 0) (.f64 0x3c40000000000000))
      (.rnd (.ite (.eq (v# 3) (.word (0x40419d08#32))) (v# 0) (v# 1)))))
  (.ite (.eq (v# 1) (.word (0x7f800000#32))) (.ofBits (.word (0#32)))
    (.ofBits (.word (0x7fc00000#32)))))))

/-- The binary64 value that is rounded, `w` the word of `|x|`. -/
def spcrY (s : Binary64 → Binary64) (w : BitVec 32) (x : Binary32) : Binary64 :=
  if w = 0x40419d08#32 then s (extF x) - d64 0x3c40000000000000 else s (extF x)

/-- The model of `spcrIR`. -/
def spcrF (s : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x38800000#32).toNat then
    rndF (d64 0x3ff0000000000000 - extF x * extF x)
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    rndF (spcrY s (F32.wordOf x &&& 0x7fffffff#32) x)
  else if F32.wordOf x &&& 0x7fffffff#32 = 0x7f800000#32 then F32.zero32
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The program. -/
def spcrFn (name cn : String) (s : Fn1D) : Fn1 := ⟨name, spcrIR cn s⟩

theorem spcrFn_run (name cn : String) (s : Fn1D) : (spcrFn name cn s).run = spcrF s.run := by
  funext x
  unfold Fn1.run spcrFn spcrIR spcrF
  unfold spcrY
  simp only [Exp.evalP, Env.get, callD, decide_eq_true_eq]
  split_ifs <;> rfl

/-- The listed inputs, of both signs: the program gives the listed word. -/
def HardOK (s : Binary64 → Binary64) (hard : List (ℕ × ℕ)) : Prop :=
  (hard.lookup 0x40419d08).isSome = true ∧ ∀ p ∈ hard,
    ExecFloat.Binary.toNatBits (rndF (spcrY s (BitVec.ofNat 32 p.1) (ExecFloat.Binary.ofNatBits p.1))) =
      p.2 ∧
    ExecFloat.Binary.toNatBits
      (rndF (spcrY s (BitVec.ofNat 32 p.1) (ExecFloat.Binary.ofNatBits (p.1 + 2 ^ 31)))) = p.2 ∧
    F32.Fin32 (ExecFloat.Binary.ofNatBits p.2 : Binary32)

theorem sincpiR_neg (v : ℝ) : sincpiR (-v) = sincpiR v := by
  unfold sincpiR; rw [mul_neg, Real.sinc_neg]

theorem sincpiR_abs (v : ℝ) : sincpiR |v| = sincpiR v := by
  rcases abs_choice v with h | h <;> rw [h]
  exact sincpiR_neg v

theorem sincpiR_int {v : ℝ} {n : ℤ} (hn : n ≠ 0) (h : v = n) : sincpiR v = 0 := by
  unfold sincpiR
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.sinc_of_ne_zero (by rw [h]; exact mul_ne_zero Real.pi_ne_zero this), h, mul_comm,
    Real.sin_int_mul_pi, zero_div]

/-- Away from the integers `|sincpi x| ≥ 2^-200` for a binary32 `|x| ≥ 2^-14`. -/
theorem lower {x : Binary32} (hx : F32.Fin32 x) (h : 1 / 2 ^ 14 ≤ |F32.val x|)
    (hn : ∀ n : ℤ, F32.val x ≠ n) : 1 / 2 ^ 200 ≤ |sincpiR (F32.val x)| := by
  obtain ⟨fX, vX⟩ := ext_spec (F32.abs_fin hx)
  rw [F32.val_abs hx] at vX
  have hg := onGrid_val fX
  rw [vX] at hg
  have h1 := Mathri.Pi.sin_pi_lower64 hg (le_trans (by norm_num) h) (fun n e => by
    rcases abs_choice (F32.val x) with h' | h' <;> rw [h'] at e
    · exact hn n e
    · exact hn (-n) (by push_cast; linarith only [e]))
  have hM := F32.abs_val_lt x hx
  have ha : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) h
  have hp : 0 < Real.pi * |F32.val x| := mul_pos Real.pi_pos ha
  rw [← sincpiR_abs]
  unfold sincpiR
  rw [Real.sinc_of_ne_zero hp.ne', abs_div, abs_of_pos hp, le_div_iff₀ hp]
  refine le_trans ?_ h1
  have hM' : |F32.val x| ≤ 2 ^ 128 := by exact_mod_cast hM.le
  have : Real.pi * |F32.val x| ≤ 4 * 2 ^ 128 := by
    have := Real.pi_le_four; gcongr
  calc 1 / 2 ^ 200 * (Real.pi * |F32.val x|) ≤ 1 / 2 ^ 200 * (4 * 2 ^ 128) := by gcongr
    _ ≤ 1 / 2 ^ 61 := by norm_num

/-- An error of an ulp, relatively, for a magnitude of `2^-200` or more. -/
theorem rel1 {y v : ℝ} (h : |y - v| ≤ 2 ^ (0 : ℤ) * ulp v) (hv : 1 / 2 ^ 200 ≤ |v|) :
    |y - v| ≤ 2 / 2 ^ 53 * |v| := by
  rw [zpow_zero, one_mul] at h
  have v0 : v ≠ 0 := by intro e; rw [e, abs_zero] at hv; norm_num at hv
  obtain ⟨E, h1, h2⟩ := exists_binade v0
  have hE : -201 ≤ E := by
    by_contra hc
    have k : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-201 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have k2 : (2 : ℝ) ^ (-201 : ℤ) < 1 / 2 ^ 200 := by norm_num
    exact absurd (h2.trans_le (k.trans k2.le)) (not_lt.2 hv)
  have h3 := ulp_le_of_lt (E := E + 1) v0 (by omega) h2
  have h4 : (2 : ℝ) ^ (E + 1 - 53) = 2 / 2 ^ 53 * 2 ^ E := by
    rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
  rw [h4] at h3
  linarith only [h, h3, h1]

/-- The binary64 value: a zero at the integers, within `2^-52` relatively elsewhere. -/
theorem ker_close {s : Binary64 → Binary64} (hs : SincpiSpec64 s 0) {x : Binary32} (hx : F32.Fin32 x)
    (h : 1 / 2 ^ 14 ≤ |F32.val x|) :
    Fin64 (s (extF x)) ∧ ((∃ n : ℤ, F32.val x = n) → val (s (extF x)) = 0 ∧ sincpiR (F32.val x) = 0) ∧
      ((∀ n : ℤ, F32.val x ≠ n) → sincpiR (F32.val x) ≠ 0 ∧
        |val (s (extF x)) - sincpiR (F32.val x)| ≤ 2 / 2 ^ 53 * |sincpiR (F32.val x)|) := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨f, e⟩ := hs.1 _ fX
  rw [vX] at e
  refine ⟨f, fun ⟨n, hn⟩ => ?_, fun hn => ?_⟩
  · have n0 : n ≠ 0 := by
      rintro rfl
      rw [hn, Int.cast_zero, abs_zero] at h
      norm_num at h
    exact ⟨hs.2.2.2.2.1 _ fX n n0 (by rw [vX, hn]), sincpiR_int n0 hn⟩
  · have hl := lower hx h hn
    exact ⟨fun e => by rw [e, abs_zero] at hl; norm_num at hl, rel1 e hl⟩

/-- Near 0. -/
theorem near_one {v : ℝ} (h : |v| < 1 / 2 ^ 14) : 1 - 1 / 2 ^ 26 ≤ sincpiR v := by
  have h5 : |Real.pi * v| ≤ 13 / 4 * (1 / 2 ^ 14) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := Real.pi_lt_d2
    gcongr; linarith only [this]
  have h6 := (abs_le.1 (Sinc.sinc_small (h5.trans (by norm_num)))).2
  have h7 := mul_self_le_mul_self (abs_nonneg _) h5
  rw [← sq_abs] at h6
  unfold sincpiR
  norm_num at h6 h7 ⊢
  linarith only [h6, h7]

theorem le_one (v : ℝ) : |sincpiR v| ≤ 1 := Real.abs_sinc_le_one _

/-- The arm of the small inputs. -/
theorem small_arm {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 1 / 2 ^ 14) :
    rndF (d64 0x3ff0000000000000 - extF x * extF x) = one32 := by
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
  have a0 : (0 : ℝ) ≤ 1 - val (extF x * extF x) := by norm_num at c1; linarith only [c1]
  have f3 : Fin64 (d64 0x3ff0000000000000 - extF x * extF x) := sub_fin f1 f2 (by
    rw [e1, abs_of_nonneg a0]; linarith only [c0, big])
  have r3 := abs_le.1 (rn64 (val (d64 0x3ff0000000000000) - val (extF x * extF x)))
  rw [← sub_val f3, e1, abs_of_nonneg a0] at r3
  have d1 : val (d64 0x3ff0000000000000 - extF x * extF x) ≤ 1 := by
    have h0 := onGrid_val f1
    rw [e1] at h0
    have := Model.roundAt_mono fmt (show 1 - val (extF x * extF x) ≤ (1 : ℝ) by linarith only [c0])
    rwa [roundAt_of_onGrid h0, ← e1, ← sub_val f3, e1] at this
  have d0 : 1 - 1 / 2 ^ 26 ≤ val (d64 0x3ff0000000000000 - extF x * extF x) := by
    norm_num at r3 c1 t1 ⊢; linarith only [r3.1, c1, t1, c0]
  obtain ⟨g, e⟩ := rnd_spec_ovf f3 (by norm_num at d0; linarith only [d0])
    (by norm_num; linarith only [d1])
  rw [F32.round_one_lo d0 d1] at e
  obtain ⟨o1, o2⟩ := F32.one_spec
  have k := F32.bits_eq_of_val (e.trans o2.symm) (by rw [o2]; norm_num)
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF _), k, ExecFloat.Binary.ofNatBits_toNatBits, one32]

theorem thr : F32.wordAbs32 0x38800000 = 1 / 2 ^ 14 := by
  rw [F32.wordAbs32]; norm_num

/-- The two sides of the first test. -/
theorem side {x : Binary32} (hx : F32.Fin32 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x38800000 → |F32.val x| < 1 / 2 ^ 14) ∧
    (¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x38800000 → 1 / 2 ^ 14 ≤ |F32.val x|) := by
  obtain ⟨h1, h2, h3⟩ := F32.word_cmp32 hx (c := 0x38800000) (by norm_num)
  rw [thr] at h1 h2 h3
  refine ⟨h1, fun h => ?_⟩
  rcases Nat.lt_or_eq_of_le (not_lt.1 h) with h' | h'
  · exact (h3 h').le
  · exact (h2 h'.symm).ge

/-- From `2^23` on a binary32 is an integer. -/
theorem int_of_big {x : Binary32} (hx : F32.Fin32 x) (h : 2 ^ 23 ≤ |F32.val x|) :
    ∃ n : ℤ, F32.val x = n := by
  obtain ⟨m, e, hv, hm, -⟩ := F32.onGrid_val hx
  have he : 0 ≤ e := by
    by_contra hc
    have h1 : |(m : ℝ)| ≤ 2 ^ 24 - 1 := by
      have : |m| ≤ 2 ^ 24 - 1 := by omega
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [hv, abs_mul, abs_of_pos (two_zpow_pos e)] at h
    have := mul_le_mul h1 h2 (two_zpow_pos e).le (by norm_num)
    norm_num at this h
    linarith only [this, h]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le he
  exact ⟨m * 2 ^ k, by rw [hv]; push_cast; rfl⟩

/-- Below `2^23`, by the word. -/
theorem word_small {x : Binary32} (hx : F32.Fin32 x) (hn : ∀ n : ℤ, F32.val x ≠ n) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x4affffff := by
  by_contra hc
  have h1 : (0x4b000000 : ℕ) ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  obtain ⟨-, h2, h3⟩ := F32.word_cmp32 hx (c := 0x4b000000) (by norm_num)
  have e : F32.wordAbs32 0x4b000000 = 2 ^ 23 := by rw [F32.wordAbs32]; norm_num
  rw [e] at h2 h3
  obtain ⟨n, h⟩ := int_of_big hx (by
    rcases Nat.lt_or_eq_of_le h1 with h' | h'
    · exact (h3 h').le
    · exact (h2 h'.symm).ge)
  exact hn n h

/-- The one word that is set apart. -/
theorem val_fix {x : Binary32} (h : F32.wordOf x &&& 0x7fffffff#32 = 0x40419d08#32)
    (hx : F32.Fin32 x) (hi : ∃ n : ℤ, F32.val x = n) : False := by
  have e := congrArg BitVec.toNat h
  rw [F32.ax_toNat, show (0x40419d08#32).toNat = 0x40419d08 from rfl] at e
  have h1 := (F32.word_cmp32 hx (c := 0x40419d08) (by norm_num)).2.1 e
  have h2 : F32.wordAbs32 0x40419d08 = 1586081 / 524288 := by rw [F32.wordAbs32]; norm_num
  obtain ⟨n, hn⟩ := hi
  rw [h2, hn] at h1
  have h3 : |n| * 524288 = 1586081 := by
    have : (|(n : ℝ)|) * 524288 = 1586081 := by rw [h1]; norm_num
    exact_mod_cast this
  omega

/-- **`sincpif` correctly rounded**, under its axiom. -/
theorem spcrF_spec {s : Binary64 → Binary64} (hs : SincpiSpec64 s 0) {hard : List (ℕ × ℕ)}
    (htmd : Mathri.TMD.WideTMD sincpiR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x4affffff) hard)
    (hH : HardOK s hard) : SincpiSpec32CR (spcrF s) := by
  have e1 : (0x38800000#32).toNat = 0x38800000 := rfl
  have e3 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  have zero : ∀ {x : Binary32}, F32.Fin32 x → 1 / 2 ^ 14 ≤ |F32.val x| → (∃ n : ℤ, F32.val x = n) →
      F32.Fin32 (rndF (s (extF x))) ∧ F32.val (rndF (s (extF x))) = 0 := fun hx h hn => by
    obtain ⟨f, h1, -⟩ := ker_close hs hx h
    exact rnd_zero f (h1 hn).1
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx n hn hv => ?_, fun x hx => ?_⟩
  · have hf := F32.fin_ax hx
    unfold spcrF
    rw [F32.ax_toNat, e1]
    rw [F32.ax_toNat] at hf
    split_ifs with h1
    · have h := (side hx).1 h1
      rw [small_arm hx h, F32.round_one_lo (near_one h) ((le_abs_self _).trans (le_one _))]
      exact F32.one_spec
    · have h := (side hx).2 h1
      by_cases hn : ∃ n : ℤ, F32.val x = n
      · obtain ⟨g, e⟩ := zero hx h hn
        obtain ⟨-, k, -⟩ := ker_close hs hx h
        rw [spcrY, ite_eq_right fun e => val_fix e hx hn]
        exact ⟨g, by rw [e, (k hn).2, F32.roundAt_of_onGrid F32.onGrid_zero]⟩
      have hn' : ∀ n : ℤ, F32.val x ≠ n := fun n e => hn ⟨n, e⟩
      obtain ⟨fy, -, k⟩ := ker_close hs hx h
      have hy := (k hn').2
      have hws := word_small hx hn'
      have ha := htmd _ (F32.abs_fin hx) (by rw [F32.toNatBits_abs32]; omega)
      rw [F32.val_abs hx, sincpiR_abs] at ha
      cases hc : hard.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) with
      | none =>
        rw [hc] at ha
        have hw : F32.wordOf x &&& 0x7fffffff#32 ≠ 0x40419d08#32 := fun e => by
          have e' := congrArg BitVec.toNat e
          rw [F32.ax_toNat, ← F32.toNatBits_abs32, show (0x40419d08#32).toNat = 0x40419d08 from rfl] at e'
          rw [e'] at hc
          have := hH.1
          rw [hc] at this
          exact absurd this (by decide)
        rw [spcrY, ite_eq_right hw]
        exact F32.rnd_cr1 fy (le_one _) hy ha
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
        have : ExecFloat.Binary.toNatBits (rndF (spcrY s
            (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)) x)) = y := by
          rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
          · rw [Nat.mod_eq_of_lt h, ExecFloat.Binary.ofNatBits_toNatBits] at k1
            rwa [Nat.mod_eq_of_lt h]
          · rwa [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by
              omega, ExecFloat.Binary.ofNatBits_toNatBits] at k2
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF _), this, ha]
        exact ⟨k3, rfl⟩
  · unfold spcrF
    have h : |F32.val x| < 1 / 2 ^ 14 := by rw [h0, abs_zero]; positivity
    have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra hc
      exact (F32.val_word_sign x hx).2.2.1 hc h0
    rw [F32.ax_toNat, hw, ite_eq_left (by decide)]
    exact small_arm hx h
  · unfold spcrF
    rw [show F32.wordOf F32.inf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide]
    simp +decide only [ite_true, ite_false]
  · unfold spcrF
    rw [show F32.wordOf F32.ninf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide]
    simp +decide only [ite_true, ite_false]
  · have h : 1 / 2 ^ 14 ≤ |F32.val x| := by
      rw [hv]
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      exact le_trans (by norm_num) this
    have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x38800000 := fun hw =>
      absurd ((side hx).1 hw) (not_lt.2 h)
    have hf := F32.fin_ax hx
    unfold spcrF
    rw [F32.ax_toNat] at hf ⊢
    rw [e1, ite_eq_right hw, ite_eq_left hf, spcrY, ite_eq_right fun e => val_fix e hx ⟨n, hv⟩]
    exact (zero hx h ⟨n, hv⟩).2
  · have h := F32.nan_ax hx
    unfold spcrF
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    rw [e1, e3, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun e => by rw [e] at h; exact h (by decide))]
    exact F32.nan32_isNaN

end Mathri.Special.Sincpi.F32.CR
