/-
The binary32 `sinh`, `cosh` and `tanh` of `Mathri.Sinh.F32.Fn` against their promises, from the
kernels (`sinhKer_spec`, `coshKer_spec`, `tanhKer_spec`: within `28`, `5` and `36·2^-53` of the
function, relatively).

Without exceptions the shells are faithful around any kernel within `2^-26` of the function
(`sinhfG_faithful`, `coshfG_faithful`, `tanhfG_faithful`), with no axiom, so these programs are
faithful: their bounds are below half an ulp. With the hard cases of `Mathri.TMD.sinhf_tmd` (and
`coshf_tmd`, `tanhf_tmd`) as exceptions they are correctly rounded (`sinhfFn_cr`, …). Past the threshold `0x42b2d4fd`, `sinh`
and `cosh` are at least `2^128` and the programs return `±∞`; below it they are below
`2^128·(1 - 2^-21)`. From `10` up, `RN(tanh x) = 1`.
-/
module

public import Mathri.Sinh.Spec
public import Mathri.Sinh.F32.Kernel
public import Mathri.Sinh.F32.CR.TMD
public import Mathri.Atan.F32.Spec
import Mathri.F32.Hard
import Mathri.Real.Sinh
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (round_eq_of_tmd32)
open Mathri.F32 (ax_toNat bits32_lt fin_ax nan32_isNaN nan_ax sgnOr sgnOr_eq sign_mask32
  toNatBits_abs wordOf inf32 ninf32)
open Mathri.Atan (atExF exOf HardOK atExF_exOf hard_fin odd_sign ZeroOK zeros_of_ok)

/-! ## Rounding a kernel -/

/-- The rounded kernel, against `F ≥ 0`, within `F/2^26` and below `2^128·(1 - 2^-21)`. -/
private theorem rnd_ker2 {K : Binary64} {F B : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F) (hb : |val K - F| ≤ B)
    (hB : B ≤ F / 2 ^ 26) (hhi : val K ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) :
    F32.Fin32 (rndF K) ∧ F32.val (rndF K) = Model.roundAt F32.fmt (val K) := by
  apply rnd_spec_ovf hK
  · have := (abs_le.1 hb).1; linarith only [this, hB, hF0]
  · linarith only [hhi]

theorem rnd_faithful2 {K : Binary64} {F B : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F)
    (hb : |val K - F| ≤ B) (hB : B ≤ F / 2 ^ 26) (hhi : val K ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) :
    F32.Fin32 (rndF K) ∧ |F32.val (rndF K) - F| ≤ F32.ulp F := by
  obtain ⟨f, v⟩ := rnd_ker2 hK hF0 hb hB hhi
  refine ⟨f, v ▸ F32.faithful (hb.trans ?_)⟩
  have h := F32.half_ulp_rel F
  rw [abs_of_nonneg hF0] at h
  have e : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
  rw [e] at h
  linarith only [h, hB, hF0]

theorem rnd_cr2 {K : Binary64} {F c : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F) (hc : 0 ≤ c)
    (hb : |val K - F| ≤ c / 2 ^ 53 * F) (hB : c / 2 ^ 53 * F ≤ F / 2 ^ 26)
    (hhi : val K ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) {hard : List (ℕ × ℕ)} (hok : HardOK hard = true)
    {w : BitVec 32}
    (htmd : match hard.lookup w.toNat with
      | some y => Model.roundAt F32.fmt F = F32.val (ExecFloat.Binary.ofNatBits y : Binary32)
      | none => Model.roundAt F32.fmt (F - c / 2 ^ 53 * |F|) =
          Model.roundAt F32.fmt (F + c / 2 ^ 53 * |F|)) :
    F32.Fin32 (atExF (exOf hard) w (rndF K)) ∧
      F32.val (atExF (exOf hard) w (rndF K)) = Model.roundAt F32.fmt F := by
  rw [atExF_exOf hard hok]
  cases hl : hard.lookup w.toNat with
  | none =>
    rw [hl, abs_of_nonneg hF0] at htmd
    obtain ⟨f, v⟩ := rnd_ker2 hK hF0 hb hB hhi
    exact ⟨f, v.trans (round_eq_of_tmd32 (by positivity) htmd hb)⟩
  | some y =>
    rw [hl] at htmd
    exact ⟨hard_fin hok hl, htmd.symm⟩

/-! ## The odd shells -/

theorem odd_faithful2 {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32} (hx : F32.Fin32 x)
    {K : Binary64} {B : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ g (|F32.val x|))
    (hb : |val K - g (|F32.val x|)| ≤ B) (hB : B ≤ g (|F32.val x|) / 2 ^ 26)
    (hhi : val K ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) :
    F32.Fin32 (sgnOr (rndF K) (wordOf x)) ∧
      |F32.val (sgnOr (rndF K) (wordOf x)) - g (F32.val x)| ≤
        2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  obtain ⟨f, e⟩ := rnd_faithful2 hK hF0 hb hB hhi
  obtain ⟨f', e'⟩ := odd_sign hodd hx f
  refine ⟨f', ?_⟩
  rw [e', abs_mul, zpow_zero, one_mul]
  have hu : F32.ulp (g (F32.val x)) = F32.ulp (g (|F32.val x|)) := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (hs0 h)]
    · rw [abs_of_nonpos (hs1 (by omega)), hodd, Mathri.Sin.ulp_neg]
  rw [hu]
  have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> simp
  rw [this, one_mul]; exact e

/-- `RN` of an odd function at `x`, from `RN` at `|x|`. -/
theorem odd_rn {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x r : Binary32} (hx : F32.Fin32 x)
    (hr : F32.Fin32 r) (e : F32.val r = Model.roundAt F32.fmt (g (|F32.val x|))) :
    F32.Fin32 (sgnOr r (wordOf x)) ∧
      F32.val (sgnOr r (wordOf x)) = Model.roundAt F32.fmt (g (F32.val x)) := by
  obtain ⟨f', e'⟩ := odd_sign hodd hx hr
  refine ⟨f', ?_⟩
  have := congrArg (· + g (F32.val x)) e'
  simp only [sub_add_cancel] at this
  rw [this, e]
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  split_ifs with hs
  · rw [abs_of_nonneg (hs0 hs)]; ring
  · rw [abs_of_nonpos (hs1 (by omega)), hodd, Model.roundAt_neg_nearest]; ring

theorem odd_cr2 {g : ℝ → ℝ} {c : ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32}
    (hx : F32.Fin32 x) {K : Binary64} (hK : Fin64 K) (hF0 : 0 ≤ g (|F32.val x|)) (hc : 0 ≤ c)
    (hb : |val K - g (|F32.val x|)| ≤ c / 2 ^ 53 * g (|F32.val x|))
    (hB : c / 2 ^ 53 * g (|F32.val x|) ≤ g (|F32.val x|) / 2 ^ 26)
    (hhi : val K ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) {hard : List (ℕ × ℕ)} (hok : HardOK hard = true)
    {dom : ℕ → Prop} (htmd : Mathri.TMD.HypTMD c g dom hard)
    (hdom : dom (wordOf x &&& 0x7fffffff#32).toNat) :
    F32.Fin32 (sgnOr (atExF (exOf hard) (wordOf x &&& 0x7fffffff#32) (rndF K)) (wordOf x)) ∧
      F32.val (sgnOr (atExF (exOf hard) (wordOf x &&& 0x7fffffff#32) (rndF K)) (wordOf x)) =
        Model.roundAt F32.fmt (g (F32.val x)) := by
  have h := htmd (ExecFloat.Binary.abs x) (F32.abs_fin hx) (by rw [toNatBits_abs]; exact hdom)
  rw [toNatBits_abs, F32.val_abs hx] at h
  obtain ⟨f, e⟩ := rnd_cr2 hK hF0 hc hb hB hhi hok h
  exact odd_rn hodd hx f e

/-! ## Words and thresholds -/

theorem sgnInf_eq (x : Binary32) :
    sgnInf x = if ExecFloat.Binary.toNatBits x < 2 ^ 31 then inf32 else ninf32 := by
  unfold sgnInf wordOf
  rw [sign_mask32 _ (bits32_lt x)]
  split_ifs <;> rfl

private theorem sgnOne_eq (x : Binary32) :
    sgnOne x = if ExecFloat.Binary.toNatBits x < 2 ^ 31 then one32 else none32 := by
  unfold sgnOne wordOf
  rw [sign_mask32 _ (bits32_lt x)]
  split_ifs <;> rfl

/-- At or past the threshold `0x42b2d4fd`, `|x| ≥ 0x1.65a9fap6`. -/
theorem thr_ge {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat) :
    11719933 / 131072 ≤ |F32.val x| := by
  have hw : F32.wordAbs32 0x42b2d4fd = 11719933 / 131072 := by
    unfold F32.wordAbs32; norm_num
  have hc := F32.word_cmp32 hx (c := 0x42b2d4fd) (by norm_num)
  rw [hw, ← ax_toNat] at hc
  have h' : 0x42b2d4fd ≤ (wordOf x &&& 0x7fffffff#32).toNat := by
    have : ¬ (wordOf x &&& 0x7fffffff#32).toNat < 0x42b2d4fd := h
    omega
  rcases Nat.lt_or_ge 0x42b2d4fd (wordOf x &&& 0x7fffffff#32).toNat with h1 | h1
  · exact (hc.2.2 h1).le
  · exact (hc.2.1 (by omega)).ge

/-- Past the threshold, `sinh |x| ≥ 2^128` and `cosh x ≥ 2^128`. -/
theorem big_of_ge {a : ℝ} (h : 11719933 / 131072 ≤ a) :
    2 ^ 128 ≤ Real.sinh a ∧ 2 ^ 128 ≤ Real.cosh a := by
  have h1 := Mathri.Real.exp_ovf_hi h
  have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
  have h3 := Real.exp_pos (-a)
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith only [h1, h2, h3]

/-- Below, `cosh x < 2^128`, so `|sinh x| < 2^128` too. -/
theorem small_of_le {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 11719932 / 131072) :
    Real.cosh a < 2 ^ 128 ∧ Real.sinh a < 2 ^ 128 := by
  have h1 := Mathri.Real.exp_ovf_lo h
  have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
  have h3 := Real.exp_pos (-a)
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith only [h1, h2, h3]

theorem below_thr {x : Binary32} (hx : F32.Fin32 x) (h : Real.cosh (F32.val x) < 2 ^ 128) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat := by
  by_contra hc
  have := (big_of_ge (thr_ge hx hc)).2
  rw [Real.cosh_abs] at this
  linarith only [this, h]

theorem below_thr_sinh {x : Binary32} (hx : F32.Fin32 x) (h : |Real.sinh (F32.val x)| < 2 ^ 128) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat := by
  by_contra hc
  have := (big_of_ge (thr_ge hx hc)).1
  rw [← Real.abs_sinh] at this
  linarith only [this, h]

theorem fin_lt_inf {x : Binary32} (hx : F32.Fin32 x) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat :=
  lt_of_lt_of_le (fin_ax hx) (by decide)

theorem nan_ge {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) {c : BitVec 32}
    (hc : c.toNat ≤ (0x7f800001#32).toNat) : ¬ (wordOf x &&& 0x7fffffff#32).toNat < c.toNat :=
  fun h => nan_ax hx (lt_of_lt_of_le h hc)

/-! ## sinhf -/

theorem not_below {x : Binary32} (hx : F32.Fin32 x) (h : 2 ^ 128 ≤ |Real.sinh (F32.val x)|) :
    ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat := by
  intro hc
  have := (small_of_le (abs_nonneg _) (abs_le_thr hx hc)).2
  rw [← Real.abs_sinh] at this
  linarith only [this, h]

private theorem sinhfG_ends (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (sinhfG ker ex x) = true) ∧
    sinhfG ker ex inf32 = inf32 ∧ sinhfG ker ex ninf32 = ninf32 ∧
    (∀ x : Binary32, F32.Fin32 x → 2 ^ 128 ≤ Real.sinh (F32.val x) → sinhfG ker ex x = inf32) ∧
    (∀ x : Binary32, F32.Fin32 x → Real.sinh (F32.val x) ≤ -2 ^ 128 →
      sinhfG ker ex x = ninf32) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h => ?_, fun x hx h => ?_⟩
  · unfold sinhfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))), ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · unfold sinhfG; simp +decide only [ite_true, ite_false]
  · unfold sinhfG; simp +decide only [ite_true, ite_false]
  · have hs : 2 ^ 128 ≤ |Real.sinh (F32.val x)| := h.trans (le_abs_self _)
    have hp : 0 < F32.val x := Real.sinh_pos_iff.1 (by linarith only [h])
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra hc; have := (F32.val_word_sign x hx).2.1 (by omega); linarith only [this, hp]
    unfold sinhfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_below hx hs)), ite_eq_left_of_eq_true _ _ (eq_true (fin_lt_inf hx)), sgnInf_eq, ite_eq_left_of_eq_true _ _ (eq_true hw)]
  · have hs : 2 ^ 128 ≤ |Real.sinh (F32.val x)| := by
      rw [abs_of_neg (by linarith only [h])]; linarith only [h]
    have hn : F32.val x < 0 := Real.sinh_neg_iff.1 (by linarith only [h])
    have hw : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      intro hc; have := (F32.val_word_sign x hx).1 hc; linarith only [this, hn]
    unfold sinhfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_below hx hs)), ite_eq_left_of_eq_true _ _ (eq_true (fin_lt_inf hx)), sgnInf_eq, ite_eq_right_of_eq_false _ _ (eq_false hw)]

theorem ulp_nonneg (v : ℝ) : 0 ≤ F32.ulp v :=
  le_trans (by positivity) (F32.ulp_ge v)

theorem rn_zero : Model.roundAt F32.fmt 0 = 0 := F32.roundAt_of_onGrid F32.onGrid_zero

private theorem sinhfG_fin (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat) :
    sinhfG ker ex x = sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32)
      (rndF (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
  unfold sinhfG; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- **The `sinhf` shell is faithful** without exceptions, around a kernel within `2^-26` of
`sinh |x|`, with no axiom. -/
theorem sinhfG_faithful {ker : BitVec 32 → Binary64}
    (hK : ∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 11719932 / 131072 → F32.val x ≠ 0 →
      Fin64 (ker (wordOf x &&& 0x7fffffff#32)) ∧
      |val (ker (wordOf x &&& 0x7fffffff#32)) - Real.sinh (|F32.val x|)| ≤
        Real.sinh (|F32.val x|) / 2 ^ 26 ∧
      val (ker (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21))
    (hz : ZeroOK (sinhfG ker []) = true) : SinhSpec32 (sinhfG ker []) 0 := by
  obtain ⟨hn, hi, hni, ho, hno⟩ := sinhfG_ends ker []
  refine ⟨fun x hx hs => ?_, ho, hno, hi, hni, hn, zeros_of_ok hz⟩
  by_cases h0 : F32.val x = 0
  · rw [zeros_of_ok hz x hx h0, h0, Real.sinh_zero, sub_zero, abs_zero]
    exact ⟨hx, mul_nonneg (by positivity) (ulp_nonneg 0)⟩
  have hb := below_thr_sinh hx hs
  rw [sinhfG_fin _ _ hb]
  obtain ⟨fK, eK, hK⟩ := hK x hx (abs_le_thr hx hb) h0
  have hF0 : 0 ≤ Real.sinh (|F32.val x|) := Real.sinh_nonneg_iff.2 (abs_nonneg _)
  exact odd_faithful2 Real.sinh_neg hx fK hF0 eK le_rfl hK

/-- **`sinhf`, correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem sinhfFn_cr {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9) (name : String)
    {H : Mathri.IR.ExHash} {hard : List (ℕ × ℕ)}
    (hok : HardOK hard = true) (htmd : Mathri.TMD.HypTMD 28 Real.sinh (· < 0x42b2d4fd) hard)
    (hz : ZeroOK (sinhfF S (exOf hard)) = true) :
    SinhSpec32CR (sinhfFn S (exOf hard) name H).run := by
  have hrun : (sinhfFn S (exOf hard) name H).run = sinhfF S (exOf hard) :=
    funext (sinhfFn_run S (exOf hard) name H)
  rw [hrun]
  obtain ⟨hn, hi, hni, ho, hno⟩ := sinhfG_ends (sinhKerF S) (exOf hard)
  refine ⟨fun x hx hs => ?_, ho, hno, hi, hni, hn, zeros_of_ok hz⟩
  by_cases h0 : F32.val x = 0
  · rw [zeros_of_ok hz x hx h0, h0, Real.sinh_zero, rn_zero]; exact ⟨hx, rfl⟩
  have hb := below_thr_sinh hx hs
  rw [sinhfF, sinhfG_fin _ _ hb]
  obtain ⟨fK, eK, hK⟩ := sinhKer_spec hI hx (abs_le_thr hx hb) h0
  have hF0 : 0 ≤ Real.sinh (|F32.val x|) := Real.sinh_nonneg_iff.2 (abs_nonneg _)
  exact odd_cr2 Real.sinh_neg hx fK hF0 (by norm_num) eK (by linarith only [hF0]) hK hok htmd hb

/-! ## coshf -/

private theorem coshfG_ends (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) :
    (∀ x : Binary32, F32.Fin32 x → 2 ^ 128 ≤ Real.cosh (F32.val x) → coshfG ker ex x = inf32) ∧
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (coshfG ker ex x) = true) ∧
    coshfG ker ex inf32 = inf32 ∧ coshfG ker ex ninf32 = inf32 := by
  refine ⟨fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · have hnb : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat := by
      intro hc
      have := (small_of_le (abs_nonneg _) (abs_le_thr hx hc)).1
      rw [Real.cosh_abs] at this
      linarith only [this, h]
    unfold coshfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnb),
      ite_eq_left_of_eq_true _ _ (eq_true (fin_lt_inf hx))]
    rfl
  · unfold coshfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · unfold coshfG; simp +decide only [ite_true, ite_false]
  · unfold coshfG; simp +decide only [ite_true, ite_false]

private theorem coshfG_fin (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat) :
    coshfG ker ex x = atExF ex (wordOf x &&& 0x7fffffff#32)
      (rndF (ker (wordOf x &&& 0x7fffffff#32))) := by
  unfold coshfG; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- **The `coshf` shell is faithful** without exceptions, around a kernel within `2^-26` of
`cosh x`, with no axiom. -/
theorem coshfG_faithful {ker : BitVec 32 → Binary64}
    (hK : ∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 11719932 / 131072 →
      Fin64 (ker (wordOf x &&& 0x7fffffff#32)) ∧
      |val (ker (wordOf x &&& 0x7fffffff#32)) - Real.cosh (F32.val x)| ≤
        Real.cosh (F32.val x) / 2 ^ 26 ∧
      val (ker (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) :
    CoshSpec32 (coshfG ker []) 0 := by
  refine ⟨fun x hx hs => ?_, coshfG_ends ker []⟩
  have hb := below_thr hx hs
  rw [coshfG_fin _ _ hb]
  obtain ⟨fK, eK, hK⟩ := hK x hx (abs_le_thr hx hb)
  have hF0 : 0 ≤ Real.cosh (F32.val x) := (Real.cosh_pos _).le
  obtain ⟨f, e⟩ := rnd_faithful2 fK hF0 eK le_rfl hK
  exact ⟨f, by rw [zpow_zero, one_mul]; exact e⟩

/-- **`coshf`, correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem coshfFn_cr {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : Mathri.Exp.EfInst S.E c1 c2 c3 c4 c5 n il) (name : String)
    {H : Mathri.IR.ExHash} {hard : List (ℕ × ℕ)}
    (hok : HardOK hard = true) (htmd : Mathri.TMD.HypTMD 6 Real.cosh (· < 0x42b2d4fd) hard) :
    CoshSpec32CR (coshfFn S (exOf hard) name H).run := by
  have hrun : (coshfFn S (exOf hard) name H).run = coshfF S (exOf hard) :=
    funext (coshfFn_run S (exOf hard) name H)
  rw [hrun]
  refine ⟨fun x hx hs => ?_, coshfG_ends (coshKerF S) (exOf hard)⟩
  have hb := below_thr hx hs
  rw [coshfF, coshfG_fin _ _ hb]
  obtain ⟨fK, eK, hK⟩ := coshKer_spec hI hx (abs_le_thr hx hb)
  have hF0 : 0 ≤ Real.cosh (F32.val x) := (Real.cosh_pos _).le
  have h := htmd (ExecFloat.Binary.abs x) (F32.abs_fin hx) (by rw [toNatBits_abs]; exact hb)
  rw [toNatBits_abs, F32.val_abs hx, Real.cosh_abs] at h
  exact rnd_cr2 fK hF0 (by norm_num) (eK.trans (by linarith only [hF0]))
    (by linarith only [hF0]) hK hok h

/-! ## tanhf -/

theorem one32_val : F32.Fin32 one32 ∧ F32.val one32 = 1 := by
  have hf : F32.Fin32 one32 := by decide
  refine ⟨hf, ?_⟩
  have hw : ExecFloat.Binary.toNatBits one32 = 0x3f800000 := by decide
  rw [F32.val_of_word one32 hf (by rw [hw]; norm_num), hw]
  norm_num

private theorem none32_eq : none32 = -one32 := by decide

theorem sgnOne_sgnOr (x : Binary32) : sgnOne x = sgnOr one32 (wordOf x) := by
  rw [sgnOne_eq, sgnOr_eq, none32_eq]

/-- `RN(v) = 1` within `2^-26` of `1`. -/
theorem rn_near_one {v : ℝ} (h : |v - 1| ≤ 1 / 2 ^ 26) : Model.roundAt F32.fmt v = 1 := by
  have g1 : F32.OnGrid 1 := ⟨1, 0, by simp, by norm_num, by norm_num⟩
  have hn := F32.round_nearest g1 v
  have hv := abs_le.1 h
  have hr : |Model.roundAt F32.fmt v - 1| ≤ 1 / 2 ^ 25 := by
    have := abs_le.1 hn
    have h1 : |1 - v| ≤ 1 / 2 ^ 26 := by rw [abs_sub_comm]; exact h
    have := abs_le.1 h1
    rw [abs_le]; constructor <;> linarith
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have hge : (2 : ℝ) ^ (-1 : ℤ) ≤ |Model.roundAt F32.fmt v| := by
    rw [abs_of_pos (by linarith only [r1])]; norm_num; linarith only [r1]
  obtain ⟨m, hm⟩ := F32.exists_int_of_le (F32.onGrid_roundAt v) (-1) hge
  have e : (2 : ℝ) ^ ((-1 : ℤ) - 23) = 1 / 2 ^ 24 := by norm_num
  rw [e] at hm
  rw [hm] at r1 r2
  have m1 : (16777215 : ℝ) < m := by
    by_contra hc; push Not at hc
    have : (m : ℝ) * (1 / 2 ^ 24) ≤ 16777215 * (1 / 2 ^ 24) :=
      mul_le_mul_of_nonneg_right hc (by norm_num)
    linarith
  have m2 : (m : ℝ) < 16777217 := by
    by_contra hc; push Not at hc
    have : 16777217 * (1 / 2 ^ 24) ≤ (m : ℝ) * (1 / 2 ^ 24) :=
      mul_le_mul_of_nonneg_right hc (by norm_num)
    linarith
  have hm' : m = 16777216 := by
    have a1 : (16777215 : ℤ) < m := by exact_mod_cast m1
    have a2 : m < (16777217 : ℤ) := by exact_mod_cast m2
    omega
  rw [hm, hm']; norm_num

/-- From `10` up, `RN(tanh a) = 1`. -/
theorem tanh_rn_one {a : ℝ} (h : 10 ≤ a) : Model.roundAt F32.fmt (Real.tanh a) = 1 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.tanh_ge_ten h
  apply rn_near_one
  rw [abs_le]; constructor <;> linarith only [h1, h2]

theorem tanh_nonneg' {a : ℝ} (h : 0 ≤ a) : 0 ≤ Real.tanh a := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 h) (Real.cosh_pos a).le

private theorem tanhfG_ends (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (tanhfG ker ex x) = true) ∧
    tanhfG ker ex inf32 = one32 ∧ tanhfG ker ex ninf32 = none32 := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · unfold tanhfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · unfold tanhfG; simp +decide only [ite_true, ite_false]
  · unfold tanhfG; simp +decide only [ite_true, ite_false]

/-- On a finite nonzero `x`, either side of `10`: the value, from what the kernel gives. -/
private theorem tanhfG_val {ker : BitVec 32 → Binary64} {ex : List (BitVec 32 × BitVec 32)}
    {x : Binary32}
    (hx : F32.Fin32 x) (hbig : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat) :
    F32.Fin32 (tanhfG ker ex x) ∧
      F32.val (tanhfG ker ex x) = Model.roundAt F32.fmt (Real.tanh (F32.val x)) := by
  have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
  have hc := F32.word_cmp32 hx (c := 0x41200000) (by norm_num)
  rw [hw, ← ax_toNat] at hc
  have h10 : 10 ≤ |F32.val x| := by
    have : ¬ (wordOf x &&& 0x7fffffff#32).toNat < 0x41200000 := hbig
    rcases Nat.lt_or_ge 0x41200000 (wordOf x &&& 0x7fffffff#32).toNat with h1 | h1
    · exact (hc.2.2 h1).le
    · exact (hc.2.1 (by omega)).ge
  unfold tanhfG
  rw [ite_eq_right_of_eq_false _ _ (eq_false hbig),
    ite_eq_left_of_eq_true _ _ (eq_true (fin_lt_inf hx)), sgnOne_sgnOr]
  obtain ⟨f1, v1⟩ := one32_val
  exact odd_rn Real.tanh_neg hx f1 (by rw [v1, tanh_rn_one h10])

/-- **The `tanhf` shell is faithful** without exceptions, around a kernel within `2^-26` of
`tanh |x|` below `10`, with no axiom. -/
theorem tanhfG_faithful {ker : BitVec 32 → Binary64}
    (hK : ∀ x : Binary32, F32.Fin32 x →
      (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat → F32.val x ≠ 0 →
      Fin64 (ker (wordOf x &&& 0x7fffffff#32)) ∧
      |val (ker (wordOf x &&& 0x7fffffff#32)) - Real.tanh (|F32.val x|)| ≤
        Real.tanh (|F32.val x|) / 2 ^ 26)
    (hz : ZeroOK (tanhfG ker []) = true) : TanhSpec32 (tanhfG ker []) 0 := by
  obtain ⟨hn, hi, hni⟩ := tanhfG_ends ker []
  refine ⟨fun x hx => ?_, hi, hni, hn, zeros_of_ok hz⟩
  by_cases h0 : F32.val x = 0
  · rw [zeros_of_ok hz x hx h0, h0, Real.tanh_zero, sub_zero, abs_zero]
    exact ⟨hx, mul_nonneg (by positivity) (ulp_nonneg 0)⟩
  by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat
  · have e : tanhfG ker [] x = sgnOr (atExF [] (wordOf x &&& 0x7fffffff#32)
        (rndF (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
      unfold tanhfG; rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    rw [e]
    obtain ⟨fK, eK⟩ := hK x hx hb h0
    have hF0 := tanh_nonneg' (abs_nonneg (F32.val x))
    have hK : val (ker (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
      have := (abs_le.1 eK).2
      have h1 := Real.tanh_lt_one (|F32.val x|)
      linarith only [this, h1, hF0]
    exact odd_faithful2 Real.tanh_neg hx fK hF0 eK le_rfl hK
  · obtain ⟨f, v⟩ := tanhfG_val (ker := ker) (ex := []) hx hb
    refine ⟨f, ?_⟩
    rw [v, zpow_zero, one_mul]
    exact F32.faithful (by rw [sub_self, abs_zero]; exact div_nonneg (ulp_nonneg _) (by norm_num))

/-- **`tanhf`, correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem tanhfFn_cr {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9) (name : String)
    {H : Mathri.IR.ExHash} {hard : List (ℕ × ℕ)}
    (hok : HardOK hard = true) (htmd : Mathri.TMD.HypTMD 36 Real.tanh (· < 0x41200000) hard)
    (hz : ZeroOK (tanhfF S (exOf hard)) = true) :
    TanhSpec32CR (tanhfFn S (exOf hard) name H).run := by
  have hrun : (tanhfFn S (exOf hard) name H).run = tanhfF S (exOf hard) :=
    funext (tanhfFn_run S (exOf hard) name H)
  rw [hrun]
  obtain ⟨hn, hi, hni⟩ := tanhfG_ends (tanhKerF S) (exOf hard)
  refine ⟨fun x hx => ?_, hi, hni, hn, zeros_of_ok hz⟩
  by_cases h0 : F32.val x = 0
  · rw [zeros_of_ok hz x hx h0, h0, Real.tanh_zero, rn_zero]; exact ⟨hx, rfl⟩
  by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat
  · have e : tanhfF S (exOf hard) x = sgnOr (atExF (exOf hard) (wordOf x &&& 0x7fffffff#32)
        (rndF (tanhKerF S (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
      unfold tanhfF tanhfG; rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    rw [e]
    obtain ⟨fK, eK⟩ := tanhKer_spec hI hx hb h0
    have hF0 := tanh_nonneg' (abs_nonneg (F32.val x))
    have hK : val (tanhKerF S (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
      have := (abs_le.1 eK).2
      have h1 := Real.tanh_lt_one (|F32.val x|)
      linarith only [this, h1, hF0]
    exact odd_cr2 Real.tanh_neg hx fK hF0 (by norm_num) eK (by linarith only [hF0]) hK hok htmd hb
  · exact tanhfG_val hx hb

end Mathri.Sinh
