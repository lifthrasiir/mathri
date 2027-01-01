/-
The binary32 `k1`, `k2` and `k1e` in round-to-nearest (`kSFn`): the program `kFn` in the middle of the domain, and the
one pass of `outM` at its two ends. On inputs of every magnitude almost all are at the ends, and the test for the middle
is well predicted, unlike one of the sign of the exponent.
-/
module

public import Mathri.Special.BesselK.F32.Outer
public import Mathri.Special.BesselK.F32.Spec
import Mathri.Special.F32.RndClose26
import Mathri.F32.Word
import Mathri.F32.Interval
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Special.BesselK.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Special.F32 (close_dir dir_pos dl dl_abs mdM mdR)

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

/-- The model. -/
noncomputable def kSF (fma sc : Bool) (n : ℕ) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then
    if (ux - loW).toNat < (spanW sc).toNat then rndF (valF fma sc n (extF x) ux)
    else if sc then rndF (outM .nearest false fma sc n (extF x) ux)
    else if n = 1 then endF n (extF x) ux else endM .nearest false n (extF x) ux
  else ExecFloat.Binary.ofNatBits (coldK ux).toNat

/-- The program. -/
def kSFn (fma sc : Bool) (n : ℕ) (name : String) : Fn1 := ⟨name,
  -- [ux, x]
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.let_ "ux" (v# 0) (.let_ "a" (.ext (v# 2)) (.ite (midIR sc (v# 1)) (.rnd (valIR fma sc n))
      (if sc then .rnd (outIR false fma sc n) else if n = 1 then endNIR n else endIR false n))))
    (.note (.rem "+-0, x < 0, +-inf and NaN") <|
     .ofBits (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.word 0x7f800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0#32) (.word 0x7fc00000#32))))⟩

theorem kSFn_run (fma sc : Bool) (n : ℕ) (name : String) (x : Binary32) :
    (kSFn fma sc n name).run x = kSF fma sc n x := by
  rw [← Fn1.runM_nearest]
  unfold kSFn midIR Fn1.runM kSF coldK
  cases sc <;> by_cases h : n = 1 <;> simp only [h, Exp.evalM, Env.get, valIR_eval, outIR_evalM, endNIR_eval, endIR_evalM,
    decide_eq_true_eq, Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> rfl

/-- What the word of `x` says at the ends. -/
theorem out_word {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) (sc : Bool)
    (h : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - loW).toNat < (spanW sc).toNat) :
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < loW.toNat → F32.val x < 1 / 2 ^ 28) ∧
      (¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < loW.toNat → (if sc then 32 else 128) ≤ F32.val x) := by
  obtain ⟨-, hw⟩ := pos_word hx hp
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have := (hw loW.toNat (by decide +kernel)).1 c
    rwa [wlo] at this
  · have h2 := mid_not h c
    cases sc
    · have := (hw (0x43000000#32).toNat (by decide +kernel)).2 h2
      rwa [w128] at this
    · have := (hw (0x42000000#32).toNat (by decide +kernel)).2 h2
      rwa [w32] at this

private theorem zero_close {v : ℝ} (v0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 152) :
    Pow.Close32 (ExecFloat.Binary.ofNatBits (0#32).toNat) v 0 := by
  obtain ⟨g, e⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at e
  left
  refine ⟨g, ?_⟩
  rw [show (0#32).toNat = 0 from rfl, e, zpow_zero, one_mul, zero_sub, abs_neg, abs_of_nonneg v0]
  obtain ⟨c, c1, c2, -⟩ := F32.ulp_spec v
  rw [c2]
  exact hv.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) c1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c))

/-- The words of a binary32 `x > 0` and of a constant, and their values. -/
private theorem word_val {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) {w : ℕ} {q : ℚ} (h : F32.decodes w q = true)
    (hw : w < 2 ^ 31) : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat ≤ w → F32.val x ≤ q) ∧
      (w ≤ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat → (q : ℝ) ≤ F32.val x) := by
  obtain ⟨f, v⟩ := F32.of_decodes h
  have b : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w := F32.bits_lt32 w (by omega)
  obtain ⟨-, x1⟩ := F32.word_pos hx hp
  rw [F32.word32_toNat]
  constructor <;> intro c <;> by_contra hc <;> rw [not_le, ← v] at hc
  · have := F32.word_lt_of_val f hx (by rw [b]; exact hw) (by omega) hc
    omega
  · have := F32.word_lt_of_val hx f (by omega) (by rw [b]; exact hw) hc
    omega

/-- Where `K_n` leaves the finite binary32. -/
private theorem big_or {n : ℕ} (hn : n = 1 ∨ n = 2) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hl : F32.val x < 1 / 2 ^ 28) :
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (tW n).toNat → 16777215 * 2 ^ 104 ≤ kR n (F32.val x)) ∧
      (¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (tW n).toNat →
        kR n (F32.val x) ≤ 2 ^ 128 * (1 - 29 / 2 ^ 28)) := by
  have h149 : 1 / 2 ^ 149 ≤ F32.val x := least hx hp
  rcases hn with rfl | rfl
  · obtain ⟨b0, b1⟩ := near_one hp
    rw [show tW 1 = 0x00200001#32 from rfl, show (0x00200001#32).toNat = 0x00200001 from rfl]
    have c1 := (word_val hx hp (w := 0x00200000) (q := 1 / 2 ^ 128) (by decide +kernel) (by norm_num)).1
    have c2 := (word_val hx hp (w := 0x00200001) (q := 2097153 / 2 ^ 149) (by decide +kernel) (by norm_num)).2
    push_cast at c1 c2
    constructor <;> intro c <;> by_contra hc <;> rw [not_le] at hc
    · have h1 := c1 (by omega)
      have h2 := mul_le_mul_of_nonneg_left hc.le hp.le
      norm_num at h1 h2 hl b0; linarith only [h1, h2, hl, b0]
    · have h1 := c2 (by omega)
      have h2 := mul_lt_mul_of_pos_left hc hp
      norm_num at h1 h2 b1; linarith only [h1, h2, b1]
  · obtain ⟨b0, b1⟩ := near_two hp
    rw [show tW 2 = 0x1fb504f4#32 from rfl, show (0x1fb504f4#32).toNat = 0x1fb504f4 from rfl]
    have c1 := (word_val hx hp (w := 0x1fb504f3) (q := 11863283 / 2 ^ 87) (by decide +kernel) (by norm_num)).1
    have c2 := (word_val hx hp (w := 0x1fb504f4) (q := 11863284 / 2 ^ 87) (by decide +kernel) (by norm_num)).2
    push_cast at c1 c2
    constructor <;> intro c <;> by_contra hc <;> rw [not_le] at hc
    · have h1 := c1 (by omega)
      have h3 := mul_le_mul h1 h1 hp.le (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hc.le (mul_nonneg hp.le hp.le)
      norm_num at h1 h2 h3 b0; linarith only [h1, h2, h3, b0]
    · have h1 := c2 (by omega)
      have h3 := mul_le_mul h1 h1 (by norm_num) hp.le
      have h2 := mul_lt_mul_of_pos_left hc (mul_pos hp hp)
      norm_num at h1 h2 h3 b1 hl; linarith only [h1, h2, h3, b1, hl]

/-- **The plain functions at the ends**, in any mode. -/
theorem end_close (m : Mode) {n : ℕ} (hn : n = 1 ∨ n = 2) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    {a : Binary64} (fa : Fin64 a) (va : val a = F32.val x)
    (h : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - loW).toNat < (spanW false).toNat) :
    (∀ md, md = true ∨ m = .nearest → Pow.Close32 (endM m md n a (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) (kR n (F32.val x)) 0) ∧
      Pow.Close32 (endF n a (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) (kR n (F32.val x)) 0 := by
  have hn2 : n ≤ 2 := by rcases hn with rfl | rfl <;> norm_num
  obtain ⟨o1, o2⟩ := out_word hx hp false h
  have h149 := least hx hp
  have tl : (tW n).toNat < loW.toNat := by rcases hn with rfl | rfl <;> decide
  generalize hu : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = ux at *
  unfold endM endF
  by_cases c : ux.toNat < loW.toNat
  · have hl := o1 c
    have hb := big_or hn hx hp hl
    rw [hu] at hb
    simp only [ite_eq_left c]
    obtain ⟨k0, k⟩ := q_spec m true hn fa (by rw [va]; exact h149) (by rw [va]; exact hl)
    obtain ⟨-, r⟩ := q_spec .nearest false hn fa (by rw [va]; exact h149) (by rw [va]; exact hl)
    simp only [mdR, ite_true, Bool.false_eq_true, ite_false, mul_one] at k r
    rw [va] at k0 k r
    refine ⟨fun md hm => ?_, r.rnd k0 le_rfl⟩
    by_cases t : ux.toNat < (tW n).toNat
    · have hg := hb.1 t
      have ht : ¬ (ux - tW n).toNat < (loW - tW n).toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub]
        have := ux.isLt
        have := loW.isLt
        omega
      rw [ite_eq_right ht]
      right
      have u1 := F32.ulp_ge (kR n (F32.val x))
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u1
      have vp : 0 < kR n (F32.val x) := lt_of_lt_of_le (by norm_num) hg
      refine ⟨?_, ?_⟩
      · rw [Pow.infOf32, ite_eq_right (not_lt.2 k0)]; rfl
      · rw [Pow.max32, abs_of_pos vp, zpow_zero, one_mul]
        rw [abs_of_pos vp] at u1
        norm_num at hg u1 ⊢
        linarith only [hg, u1, vp]
    · have hg := hb.2 t
      have ht : (ux - tW n).toNat < (loW - tW n).toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub]
        have := loW.isLt
        omega
      rw [ite_eq_left ht]
      cases md with
      | false =>
        obtain rfl : m = .nearest := by simpa using hm
        exact r.rnd k0 le_rfl
      | true =>
      refine close_dir (k.mono (mul_nonneg k0 (by linarith only [(dir_pos m).1])) (by norm_num)) k0 ?_
      obtain ⟨b1, b2⟩ := abs_le.1 k.2
      have a1 := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m)).1 k0
      have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m)).2 k0
      rw [abs_le]
      norm_num at a1 a2 b1 b2 hg ⊢
      constructor <;> linarith only [a1, a2, b1, b2, hg, k0]
  · have hx2 := o2 c
    simp only [Bool.false_eq_true, ite_false] at hx2
    obtain ⟨k0, kl⟩ := kR_far hn2 hx2
    have ht : ¬ (ux - tW n).toNat < (loW - tW n).toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_sub]
      have := ux.isLt
      omega
    simp only [ite_eq_right c, ite_eq_right ht]
    exact ⟨fun _ _ => zero_close k0 kl, zero_close k0 kl⟩

theorem kSF_near (fma sc : Bool) {n : ℕ} (hn : n = 1 ∨ n = 2) (hs : sc = true → n = 1) {x : Binary32} (hx : F32.Fin32 x)
    (hp : 0 < F32.val x) : Pow.Close32 (kSF fma sc n x) ((if sc then keR n else kR n) (F32.val x)) 0 := by
  by_cases h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - loW).toNat < (spanW sc).toNat
  · have hn2 : n ≤ 2 := by rcases hn with rfl | rfl <;> norm_num
    have := kF_near fma sc hn2 hx hp
    unfold kF at this
    unfold kSF
    dsimp only at this ⊢
    rwa [ite_eq_left h]
  obtain ⟨hc, -⟩ := pos_word hx hp
  obtain ⟨fa, va⟩ := ext_spec hx
  obtain ⟨o1, o2⟩ := out_word hx hp sc h
  have h128 : F32.val x ≤ 2 ^ 128 := by
    have := F32.abs_val_lt x hx
    rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) from rfl, zpow_natCast] at this
    exact (le_abs_self _).trans this.le
  unfold kSF
  dsimp only
  rw [ite_eq_left hc, ite_eq_right h]
  cases sc with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have k := end_close .nearest hn hx hp fa va h
    split_ifs
    · exact k.2
    · exact k.1 false (.inr rfl)
  | true =>
  rw [ite_eq_left rfl]
  have k := out_spec .nearest false fma true hn hs fa (by rw [va]; exact least hx hp) (by rw [va]; exact h128)
    (by rw [va]; exact o1) (by rw [va]; exact o2)
  simp only [mdR, Bool.false_eq_true, ite_false, mul_one, ite_true] at k ⊢
  rw [va] at k
  obtain ⟨h0, k | ⟨⟨f, z⟩, ht⟩⟩ := k
  · exact k.rnd h0 le_rfl
  · refine rnd_close26 f ?_
    rw [z, zero_sub, abs_neg, abs_of_nonneg h0]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 26) h0
    linarith only [this, ht]

theorem kSF_ends (fma sc : Bool) (n : ℕ) : Ends32 (kSF fma sc n) :=
  cold_ends fun x h => by unfold kSF; dsimp only; rw [ite_eq_right h]

/-- **The plain functions.** -/
theorem kS_spec (fma : Bool) {n : ℕ} (hn : n = 1 ∨ n = 2) (name : String) : Spec32 (kR n) (kSFn fma false n name).run 0 := by
  rw [show (kSFn fma false n name).run = kSF fma false n from funext (kSFn_run fma false n name)]
  exact ⟨fun x hx hp => by simpa only [Bool.false_eq_true, ite_false] using kSF_near fma false hn (by simp) hx hp,
    kSF_ends fma false n⟩

/-- **`e^x·K₁(x)`.** -/
theorem kSe_spec (fma : Bool) (name : String) : Spec32 (keR 1) (kSFn fma true 1 name).run 0 := by
  rw [show (kSFn fma true 1 name).run = kSF fma true 1 from funext (kSFn_run fma true 1 name)]
  exact ⟨fun x hx hp => by simpa only [ite_true] using kSF_near fma true (.inl rfl) (fun _ => rfl) hx hp, kSF_ends fma true 1⟩

end Mathri.Special.BesselK.F32
