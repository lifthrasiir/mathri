/-
The promises of the binary32 `sind`, `cosd` and `tand` programs (`Mathri.Special.Deg.dgFn`): faithful with
no axiom, correctly rounded under `Mathri.TMD.DifTMD` with its hard cases as exceptions, and the
values of `Mathri.Special.Deg.Spec` at the zeros and poles in both cases (`dgFn_spec`).
-/
module

public import Mathri.Special.Deg.F32.Fn
public import Mathri.Special.Deg.F32.Err
public import Mathri.Pi.F32.Spec
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.Deg

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open Mathri.F32 (lookup_mem round_eq_of_tmd32 word_abs_toNat)
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The function in half-turns -/

/-- The period: 360 degrees. -/
theorem pifR_period (fn : PiFn) (X : ℝ) (q : ℤ) :
    pifR fn ((X + 360 * q) / 180) = pifR fn (X / 180) := by
  have e : Real.pi * ((X + 360 * q) / 180) = Real.pi * (X / 180) + q * (2 * Real.pi) := by ring
  cases fn with
  | sin => show Real.sin _ = Real.sin _; rw [e, Real.sin_add_int_mul_two_pi]
  | cos => show Real.cos _ = Real.cos _; rw [e, Real.cos_add_int_mul_two_pi]
  | tan =>
    show Real.tan _ = Real.tan _
    rw [e, show (q : ℝ) * (2 * Real.pi) = ((2 * q : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.tan_add_int_mul_pi]

/-- A zero or pole of `f(π·)` in degrees. -/
theorem difSpecial_iff (fn : PiFn) (X : ℝ) : pifSpecial fn (X / 180) ↔ difSpecial fn X := by
  cases fn with
  | sin => exact ⟨fun ⟨n, h⟩ => ⟨n, by linarith only [h]⟩, fun ⟨n, h⟩ => ⟨n, by linarith only [h]⟩⟩
  | cos => exact ⟨fun ⟨n, h⟩ => ⟨n, by linarith only [h]⟩, fun ⟨n, h⟩ => ⟨n, by linarith only [h]⟩⟩
  | tan => exact ⟨fun ⟨n, h⟩ => ⟨n, by linarith only [h]⟩, fun ⟨n, h⟩ => ⟨n, by linarith only [h]⟩⟩

theorem difSpecial_period {fn : PiFn} {X : ℝ} (q : ℤ) (h : difSpecial fn X) :
    difSpecial fn (X + 360 * q) := by
  cases fn with
  | sin => obtain ⟨n, h⟩ := h; exact ⟨n + 2 * q, by rw [h]; push_cast; ring⟩
  | cos => obtain ⟨n, h⟩ := h; exact ⟨n + 2 * q, by rw [h]; push_cast; ring⟩
  | tan => obtain ⟨n, h⟩ := h; exact ⟨n + 4 * q, by rw [h]; push_cast; ring⟩

theorem difSpecial_abs {fn : PiFn} {X : ℝ} (h : ¬ difSpecial fn X) : ¬ difSpecial fn |X| := by
  rw [← difSpecial_iff] at h ⊢
  have := pifSpecial_abs h
  rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180)] at this

theorem difSpecial_neg {fn : PiFn} {X : ℝ} (h : difSpecial fn X) : difSpecial fn (-X) := by
  cases fn with
  | sin => obtain ⟨n, h⟩ := h; exact ⟨-n, by rw [h]; push_cast; ring⟩
  | cos => obtain ⟨n, h⟩ := h; exact ⟨-n - 1, by rw [h]; push_cast; ring⟩
  | tan => obtain ⟨n, h⟩ := h; exact ⟨-n, by rw [h]; push_cast; ring⟩

/-! ## The kernel's bound -/

private theorem bnd_sc {R : ℝ} (hR : R ≠ 0) (h1 : |R| ≤ 1) :
    0 ≤ 25 / 2 ^ 54 * |R| + 1 / 2 ^ 189 ∧ 25 / 2 ^ 54 * |R| + 1 / 2 ^ 189 ≤ F32.ulp R / 2 ∧
      |R| ≤ 2 ^ 25 ∧ 25 / 2 ^ 54 * |R| + 1 / 2 ^ 189 ≤ 1 := by
  have u1 := ulp_ge_min hR
  have u2 := F32.ulp_ge R
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at u1
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u2
  have h0 := abs_nonneg R
  exact ⟨by positivity, by linarith only [u1, u2, h0], by linarith only [h1], by linarith only [h1]⟩

/-- The interval of `tand` relative to `tan`, where `|S·C| ≥ 2^-156` and `|C| ≥ 2^-25`. -/
theorem bnd_tand_rel {S C T : ℝ} (hT : T = S / C) (hSC : 1 / 2 ^ 156 ≤ |S| * |C|)
    (hC : 1 / 2 ^ 25 ≤ |C|) (hC1 : |C| ≤ 1) :
    1 / 2 ^ 48 * |T| + 2 * (1 / 2 ^ 189 * (1 + |T|) / |C|) ≤ 1 / 2 ^ 25 * |T| ∧
      1 / 2 ^ 156 ≤ |T| := by
  have hc0 : 0 < |C| := lt_of_lt_of_le (by norm_num) hC
  have eT : |T| * |C| = |S| := by rw [hT, abs_div]; field_simp
  have hT0 : 0 ≤ |T| := abs_nonneg _
  have hCC : |T| * (|C| * |C|) ≤ |T| :=
    mul_le_of_le_one_right hT0 ((mul_le_mul hC1 hC1 hc0.le (by norm_num)).trans (by norm_num))
  have hTSC : |S| * |C| = |T| * (|C| * |C|) := by rw [← eT]; ring
  have hlow : 1 / 2 ^ 156 ≤ |T| := by linarith only [hCC, hTSC, hSC]
  have e : 2 * (1 / 2 ^ 189 * (1 + |T|) / |C|) = 2 / 2 ^ 189 * (1 / |C|) + 2 / 2 ^ 189 * (|T| / |C|) := by
    field_simp
  have h1 : 1 / |C| ≤ 2 ^ 156 * |T| := by
    rw [div_le_iff₀ hc0, mul_assoc, eT]
    have := mul_le_mul_of_nonneg_left hC1 (abs_nonneg S)
    linarith only [this, hSC]
  have h2 : |T| / |C| ≤ 2 ^ 25 * |T| := by
    rw [div_le_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left hC hT0
    linarith only [this]
  refine ⟨?_, hlow⟩
  rw [e]; linarith only [h1, h2, hT0]

private theorem bnd_tan {S C T : ℝ} (hT : T = S / C) (hSC : 1 / 2 ^ 156 ≤ |S| * |C|)
    (hC : 1 / 2 ^ 25 ≤ |C|) (hS1 : |S| ≤ 1) (hC1 : |C| ≤ 1) :
    0 ≤ 1 / 2 ^ 48 * |T| + 2 * (1 / 2 ^ 189 * (1 + |T|) / |C|) ∧
      1 / 2 ^ 48 * |T| + 2 * (1 / 2 ^ 189 * (1 + |T|) / |C|) ≤ F32.ulp T / 2 ∧
      |T| ≤ 2 ^ 25 ∧ 1 / 2 ^ 48 * |T| + 2 * (1 / 2 ^ 189 * (1 + |T|) / |C|) ≤ 1 := by
  obtain ⟨hrel, -⟩ := bnd_tand_rel hT hSC hC hC1
  have hc0 : 0 < |C| := lt_of_lt_of_le (by norm_num) hC
  have eT : |T| * |C| = |S| := by rw [hT, abs_div]; field_simp
  have hTb : |T| ≤ 2 ^ 25 := by
    have := mul_le_mul_of_nonneg_left hC (abs_nonneg T)
    linarith only [this, eT, hS1]
  have u := F32.half_ulp_rel T
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at u
  exact ⟨by positivity, hrel.trans u, hTb, by linarith only [hrel, hTb]⟩

/-- `a` that is no multiple of 90: what `tand` needs. -/
theorem deg_lower {X : ℝ} (hg : F32.OnGrid X) (h0 : 0 ≤ X) (hX : ∀ n : ℤ, X ≠ 90 * n) :
    1 / 2 ^ 156 ≤ |Real.sin (Real.pi * (X / 180))| * |Real.cos (Real.pi * (X / 180))| ∧
      1 / 2 ^ 25 ≤ |Real.cos (Real.pi * (X / 180))| :=
  ⟨sincos_deg_lower hg hX, cos_deg_lower hg h0 hX⟩

set_option maxHeartbeats 1000000 in
/-- **The kernel's value** at `0 ≤ a < 2^39` off the zeros and poles: finite, within `difB` of the
function, below half an ulp of it, and its `RN` a finite binary32. -/
theorem dgKer_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn) {a : Binary32}
    (ha : F32.Fin32 a) (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a)
    (h39 : F32.val a < 2 ^ 39) (hns : ¬ difSpecial fn (F32.val a)) :
    Fin64 (pfVal W fn (dgRed a).1 (pfIdx (dgRed a).2)) ∧
      |val (pfVal W fn (dgRed a).1 (pfIdx (dgRed a).2)) - pifR fn (F32.val a / 180)| ≤
        difB fn (F32.val a / 180) ∧
      0 ≤ difB fn (F32.val a / 180) ∧
      difB fn (F32.val a / 180) ≤ F32.ulp (pifR fn (F32.val a / 180)) / 2 ∧
      |val (pfVal W fn (dgRed a).1 (pfIdx (dgRed a).2))| ≤ 2 ^ (127 : ℤ) := by
  obtain ⟨K, hidx, hft, htv, hT, -, -⟩ := dgRed_spec ha hw h0 h39
  have hg := F32.onGrid_val ha
  set X := F32.val a with hX
  have hlow : fn = .tan → _ := fun hf => deg_lower hg h0 (fun n h => hns (by subst hf; exact ⟨n, h⟩))
  obtain ⟨hvf, hvb⟩ := dgVal_spec hI fn hidx hft htv hT
    (fun hf => le_trans (by norm_num) (hlow hf).2)
  set v := pfVal W fn (dgRed a).1 (pfIdx (dgRed a).2)
  have hns' : ¬ pifSpecial fn (X / 180) := fun h => hns ((difSpecial_iff fn X).1 h)
  have hB : 0 ≤ difB fn (X / 180) ∧ difB fn (X / 180) ≤ F32.ulp (pifR fn (X / 180)) / 2 ∧
      |pifR fn (X / 180)| ≤ 2 ^ 25 ∧ difB fn (X / 180) ≤ 1 := by
    cases fn with
    | sin => exact bnd_sc (sin_pi_ne_zero (fun n h => hns' ⟨n, h⟩)) (Real.abs_sin_le_one _)
    | cos => exact bnd_sc (cos_pi_ne_zero (fun n h => hns' ⟨n, h⟩)) (Real.abs_cos_le_one _)
    | tan =>
      obtain ⟨hSC, hC25⟩ := hlow rfl
      exact bnd_tan (Real.tan_eq_sin_div_cos _) hSC hC25 (Real.abs_sin_le_one _)
        (Real.abs_cos_le_one _)
  obtain ⟨hB0, hBu, hR, hB1⟩ := hB
  refine ⟨hvf, hvb, hB0, hBu, ?_⟩
  have h1 := abs_sub_abs_le_abs_sub (val v) (pifR fn (X / 180))
  have : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by
    rw [show (2 : ℝ) ^ 26 = 2 ^ (26 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  linarith only [h1, hvb, hR, hB1, this]

/-! ## The exceptions -/

/-- The checks on a list of hard cases: positive words, finite results, and no input an integer
(so none a zero or pole). -/
def dgHardOK (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 31 ∧ p.2 < 2 ^ 32 ∧ p.2 % 2 ^ 31 < 0x7f800000 ∧
    1 ≤ p.1 / 2 ^ 23 ∧ p.1 / 2 ^ 23 < 150 ∧ (2 ^ 23 + p.1 % 2 ^ 23) % 2 ^ (150 - p.1 / 2 ^ 23) ≠ 0)

private theorem dgEx_lookup {hard : List (ℕ × ℕ)} (hok : dgHardOK hard = true) {w : ℕ} (hw : w < 2 ^ 32)
    (d : Binary32) :
    crCosExF (pfEx hard) (BitVec.ofNat 32 w) d =
      match hard.lookup w with
      | some y => ExecFloat.Binary.ofNatBits y
      | none => d := by
  induction hard with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w', y'⟩ := p
    simp only [dgHardOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hw', hy', -⟩, hl⟩ := hok
    change (if BitVec.ofNat 32 w = BitVec.ofNat 32 w' then
        ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 y').toNat else crCosExF (pfEx l) (BitVec.ofNat 32 w) d) =
      match ((w', y') :: l).lookup w with
      | some y => ExecFloat.Binary.ofNatBits y
      | none => d
    rw [List.lookup_cons]
    by_cases he : w = w'
    · subst he
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      simp only [beq_self_eq_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy']
    · have hne : BitVec.ofNat 32 w ≠ BitVec.ofNat 32 w' := by
        intro h2
        have := congrArg BitVec.toNat h2
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega : w' < 2 ^ 32)]
          at this
        exact he this
      have hb : (w == w') = false := by simpa using he
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      simp only [hb]
      exact ih hl

/-- An integer is no hard case. -/
private theorem dgHard_int {hard : List (ℕ × ℕ)} (hok : dgHardOK hard = true) {a : Binary32}
    (ha : F32.Fin32 a) {n : ℤ} (hn : F32.val a = n) :
    hard.lookup (ExecFloat.Binary.toNatBits a) = none := by
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits a) with
  | none => rfl
  | some y =>
    exfalso
    have hm := List.all_eq_true.1 hok _ (lookup_mem hl)
    simp only [decide_eq_true_eq] at hm
    obtain ⟨h31, -, -, hE1, hE2, hd⟩ := hm
    have hv := F32.val_of_word a ha (by omega)
    set w := ExecFloat.Binary.toNatBits a
    rw [ite_eq_right (by omega), one_mul, hn, show w / 2 ^ 23 % 256 = w / 2 ^ 23 by omega] at hv
    obtain ⟨k, hk⟩ : ∃ k, 150 = w / 2 ^ 23 + k := ⟨150 - w / 2 ^ 23, by omega⟩
    rw [show 150 - w / 2 ^ 23 = k by omega] at hd
    rw [show ((w / 2 ^ 23 : ℕ) : ℤ) - 150 = -(k : ℤ) by omega, zpow_neg, zpow_natCast] at hv
    have h2 : (n : ℝ) * 2 ^ k = ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) := by rw [hv]; field_simp
    have h3 : n * 2 ^ k = ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℤ) :=
      Int.cast_injective (α := ℝ) (by push_cast at h2 ⊢; exact h2)
    have h4 : (2 ^ k : ℕ) ∣ (2 ^ 23 + w % 2 ^ 23) := by
      have : ((2 ^ k : ℕ) : ℤ) ∣ ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℤ) := ⟨n, by rw [← h3]; push_cast; ring⟩
      exact_mod_cast this
    exact hd (Nat.mod_eq_zero_of_dvd h4)

/-- What the mode promises: faithful with no exceptions, or correctly rounded under the axiom. -/
def DgMode (fn : PiFn) (hard : List (ℕ × ℕ)) : Option ℤ → Prop
  | none => DifTMD fn hard
  | some p => p = 0 ∧ hard = []

/-- The hypotheses the promise rests on. -/
structure DgOK (P : CRTab) (W : CRWords) (fn : PiFn) (hard : List (ℕ × ℕ)) (p : Option ℤ) :
    Prop where
  inst : CRInst P W
  sn : W.SN.length = 256
  cs : W.CS.length = 256
  zero : pfZeroOK W = true
  hok : dgHardOK hard = true
  mode : DgMode fn hard p

/-! ## The positive path -/

/-- **The positive path** at `0 < a < 2^39` off the zeros and poles. -/
private theorem dgPos_acc {P : CRTab} {W : CRWords} {fn : PiFn} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : DgOK P W fn hard p) {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 < F32.val a) (h39 : F32.val a < 2 ^ 39)
    (hns : ¬ difSpecial fn (F32.val a)) :
    Acc32 p (dgPos W fn (pfEx hard) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a)
      (pifR fn (F32.val a / 180)) := by
  obtain ⟨hvf, hvb, hB0, hBu, hv2⟩ := dgKer_spec h.inst fn ha hw h0.le h39 hns
  obtain ⟨hdf, hdv⟩ := rnd_spec hvf hv2
  unfold dgPos
  rw [dgEx_lookup h.hok (by omega)]
  have hm := h.mode
  cases p with
  | some q =>
    obtain ⟨rfl, rfl⟩ := hm
    simp only [List.lookup_nil]
    refine ⟨hdf, ?_⟩
    show _ ≤ (2 : ℝ) ^ (0 : ℤ) * _
    rw [zpow_zero, one_mul, hdv]; exact F32.faithful (hvb.trans hBu)
  | none =>
    have ht := hm a ha h0 h39 hns
    cases hl : hard.lookup (ExecFloat.Binary.toNatBits a) with
    | none =>
      rw [hl] at ht
      exact ⟨hdf, by rw [hdv]; exact round_eq_of_tmd32 hB0 ht hvb⟩
    | some y =>
      rw [hl] at ht
      have hm := List.all_eq_true.1 h.hok _ (lookup_mem hl)
      simp only [decide_eq_true_eq] at hm
      refine ⟨F32.fin_of_magword ?_, ht.symm⟩
      rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by exact hm.2.1)]; exact hm.2.2.1

/-- The value depends on the index modulo 256 only. -/
theorem pfVal_mod {W : CRWords} (hSN : W.SN.length = 256) (hCS : W.CS.length = 256) (fn : PiFn)
    (t : Binary64) (i : BitVec 32) :
    pfVal W fn t i = pfVal W fn t (BitVec.ofNat 32 (i.toNat % 256)) := by
  have h1 : (BitVec.ofNat 32 (i.toNat % 256)).toNat = i.toNat % 256 := by
    rw [BitVec.toNat_ofNat]; have := i.isLt; omega
  have h2 : (BitVec.ofNat 32 (i.toNat % 256) + 64#32).toNat % 256 = (i + 64#32).toNat % 256 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h1]; have := i.isLt
    simp only [show (64#32).toNat = 64 from rfl]; omega
  cases fn <;> simp only [pfVal, tfQ, crKerF, hSN, hCS, h1, h2, Nat.mod_mod]

/-- **At a multiple `a = 45m`** the positive path gives the word that `pfExact` lists for the table
entry `32m mod 256`. -/
theorem dgPos_grid {P : CRTab} {W : CRWords} {fn : PiFn} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : DgOK P W fn hard p) {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39)
    {m : ℤ} (hm : F32.val a = 45 * m) {w : ℕ} (hmem : (fn, (32 * m % 256).toNat, w) ∈ pfExact) :
    ExecFloat.Binary.toNatBits
      (dgPos W fn (pfEx hard) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) = w := by
  obtain ⟨K, hidx, hft, -, hT, ht0, -⟩ := dgRed_spec ha hw h0 h39
  have e : 128 * (F32.val a / 180) = ((32 * m : ℤ) : ℝ) := by rw [hm]; push_cast; ring
  have hK : K = 32 * m := by
    rw [e, show ((32 * m : ℤ) : ℝ) - K = ((32 * m - K : ℤ) : ℝ) by push_cast; ring] at hT
    have h1 : ((|32 * m - K| : ℤ) : ℝ) < 1 := by
      rw [Int.cast_abs]; exact lt_of_le_of_lt hT (by norm_num)
    have h2 : |32 * m - K| < 1 := by exact_mod_cast h1
    have := abs_lt.1 h2
    omega
  subst hK
  have hv0 := ht0 e
  unfold dgPos
  rw [dgEx_lookup h.hok (by omega), dgHard_int h.hok ha (n := 45 * m) (by rw [hm]; push_cast; ring)]
  change ExecFloat.Binary.toNatBits (rndF (pfVal W fn (dgRed a).1 (pfIdx (dgRed a).2))) = w
  rw [pfVal_mod h.sn h.cs, hidx]
  have key : ∀ z ∈ [0, 2 ^ 63], ExecFloat.Binary.toNatBits
      (rndF (pfVal W fn (ExecFloat.Binary.ofNatBits z) (BitVec.ofNat 32 (32 * m % 256).toNat))) = w := by
    intro z hz
    exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 h.zero z hz) (fn, _, w) hmem)
  rcases eq_zero_word hft hv0 with e | e <;> rw [e]
  · exact key 0 (by simp)
  · exact key (2 ^ 63) (by simp)

/-! ## The whole function -/

theorem dgF_nan (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : ¬ F32.Fin32 x) : ExecFloat.Binary.isNaN (dgF W fn ex x) = true := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  unfold dgF
  rw [word_abs_toNat _ hw, hinf]; simp only [hlt, ite_false]
  decide

/-- What the program works on: `b`, the wrapped `|x|`. -/
structure Wrapped (x b : Binary32) : Prop where
  fin : F32.Fin32 b
  word : ExecFloat.Binary.toNatBits b < 2 ^ 31
  nonneg : 0 ≤ F32.val b
  lt : F32.val b < 2 ^ 39
  per : ∃ q : ℤ, |F32.val x| = F32.val b + 360 * q
  small : |F32.val x| < 2 ^ 39 → b = ExecFloat.Binary.abs x
  big : 2 ^ 39 ≤ |F32.val x| → 1 ≤ F32.val b
  big' : 2 ^ 39 ≤ |F32.val x| → 0x4d000000 ≤ ExecFloat.Binary.toNatBits b
  key : dgW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) =
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits b)

/-- The wrapped `|x|`. -/
def dgB (x : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits
  (dgW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)).toNat

theorem dgB_spec {x : Binary32} (hx : F32.Fin32 x) : Wrapped x (dgB x) := by
  have hav := F32.val_abs hx
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 2 ^ 31 := by
    rw [F32.toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := dgW_spec (F32.abs_fin hx) hw (by rw [hav]; exact abs_nonneg _)
    (b := dgB x) (by rw [← ax_eq]; rfl)
  rw [hav] at h6 h7 h8
  exact ⟨h1, h2, h4, h5, h6, h7, fun h => (h8 h).1, fun h => (h8 h).2, by rw [ax_eq]; exact h3⟩

theorem dgF_fin (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) :
    dgF W fn ex x = pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (dgPos W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (dgB x))) (dgB x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  rw [← (dgB_spec hx).key]
  unfold dgF
  rw [word_abs_toNat _ hw, hinf]
  simp only [hfinlt, ite_true]
  rfl

/-- The value of the function at `x` from that at the wrapped `|x|`. -/
theorem pifR_wrap {fn : PiFn} {x b : Binary32} (h : Wrapped x b) :
    pifR fn (|F32.val x| / 180) = pifR fn (F32.val b / 180) := by
  obtain ⟨q, hq⟩ := h.per
  rw [hq, pifR_period]

theorem special_wrap {fn : PiFn} {x b : Binary32} (h : Wrapped x b)
    (hns : ¬ difSpecial fn (F32.val x)) : ¬ difSpecial fn (F32.val b) := by
  obtain ⟨q, hq⟩ := h.per
  intro hs
  exact difSpecial_abs hns (by rw [hq]; exact difSpecial_period q hs)

/-- `f(x)` from `f(|x|)`. -/
theorem pifR_sign {fn : PiFn} (X : ℝ) :
    pifR fn (X / 180) = if fn ≠ .cos ∧ X < 0 then -pifR fn (|X| / 180) else pifR fn (|X| / 180) := by
  by_cases hX : X < 0
  · rw [abs_of_neg hX, neg_div]
    by_cases hc : fn = .cos
    · subst hc
      simp only [ne_eq, not_true_eq_false, false_and, ite_false]
      show Real.cos _ = Real.cos _; rw [mul_neg, Real.cos_neg]
    · rw [ite_eq_left ⟨hc, hX⟩, pifR_neg hc, neg_neg]
  · rw [abs_of_nonneg (not_lt.1 hX), ite_eq_right (fun h => hX h.2)]

/-- **The accuracy off the special points.** -/
theorem dgF_acc {P : CRTab} {W : CRWords} {fn : PiFn} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : DgOK P W fn hard p) {x : Binary32} (hx : F32.Fin32 x) (hns : ¬ difSpecial fn (F32.val x)) :
    Acc32 p (dgF W fn (pfEx hard) x) (pifR fn (F32.val x / 180)) := by
  have hb := dgB_spec hx
  rw [dgF_fin W fn _ hx]
  set b := dgB x
  have hnsb := special_wrap hb hns
  -- the positive path
  have hacc : Acc32 p (dgPos W fn (pfEx hard) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits b)) b)
      (pifR fn (|F32.val x| / 180)) := by
    rw [pifR_wrap hb]
    rcases hb.nonneg.lt_or_eq with hpos | hz
    · exact dgPos_acc h hb.fin hb.word hpos hb.lt hnsb
    · cases fn with
      | sin => exact absurd ⟨0, by rw [← hz]; simp⟩ hnsb
      | tan => exact absurd ⟨0, by rw [← hz]; simp⟩ hnsb
      | cos =>
        have hw := dgPos_grid h hb.fin hb.word hb.nonneg hb.lt (m := 0) (by rw [← hz]; simp)
          (w := 0x3f800000) (by simp [pfExact])
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (dgPos W .cos (pfEx hard) _ b), hw]
        exact acc_one p (by change Real.cos _ = 1; rw [← hz, zero_div, mul_zero, Real.cos_zero])
  rw [pifR_sign]
  by_cases hc : fn = .cos
  · subst hc
    simp only [ne_eq, not_true_eq_false, false_and, ite_false]
    exact hacc
  · rw [pfSign_eq hc]
    rcases sign_facts hx with ⟨hb', -, -, hs⟩ | ⟨hb', -, -, hs⟩
    · rw [ite_eq_left hb', ite_eq_right (fun h => not_lt.2 hs h.2)]; exact hacc
    · have hne : F32.val x ≠ 0 := by
        intro h0
        cases fn with
        | cos => exact hc rfl
        | sin => exact hns ⟨0, by rw [h0]; simp⟩
        | tan => exact hns ⟨0, by rw [h0]; simp⟩
      rw [ite_eq_right (by omega), ite_eq_left ⟨hc, lt_of_le_of_ne hs hne⟩]
      exact acc_neg hacc

/-- The word at `|x| = 45m`. -/
theorem dgF_grid {P : CRTab} {W : CRWords} {fn : PiFn} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : DgOK P W fn hard p) {x : Binary32} (hx : F32.Fin32 x) {m : ℤ} (hm : |F32.val x| = 45 * m)
    {w : Nat} (hmem : (fn, (32 * m % 256).toNat, w) ∈ pfExact) :
    ExecFloat.Binary.toNatBits (dgF W fn (pfEx hard) x) =
      if fn = .cos then w else w ^^^ (ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31) := by
  have hb := dgB_spec hx
  rw [dgF_fin W fn _ hx]
  set b := dgB x
  obtain ⟨q, hq⟩ := hb.per
  have hw := dgPos_grid h hb.fin hb.word hb.nonneg hb.lt (m := m - 8 * q)
    (by push_cast; linarith only [hq, hm]) (w := w)
    (by rw [show 32 * (m - 8 * q) % 256 = 32 * m % 256 by omega]; exact hmem)
  by_cases hc : fn = .cos
  · subst hc; simp only [↓reduceIte]; exact hw
  · simp only [hc, ↓reduceIte]; rw [pfSign_word hc, hw]

/-- `|x| = 180|n|`. -/
theorem abs_180 {X : ℝ} {n : ℤ} (hn : X = 180 * n) : |X| = 45 * ((4 * (n.natAbs : ℤ) : ℤ) : ℝ) := by
  rw [hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 180), Int.natCast_natAbs, ← Int.cast_abs]
  push_cast; ring

/-- `|180n + 90| = 180k + 90` with `k = n` or `-n - 1`. -/
theorem abs_90 {X : ℝ} {n : ℤ} (hn : X = 180 * n + 90) :
    |X| = 45 * ((4 * (if 0 ≤ n then n else -n - 1) + 2 : ℤ) : ℝ) := by
  rw [hn]
  split_ifs with h
  · rw [abs_of_nonneg (by have : (0 : ℝ) ≤ n := by exact_mod_cast h
                          linarith only [this])]
    push_cast; ring
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_neg (by linarith only [this])]; push_cast; ring

theorem dgF_sin_zero {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : DgOK P W .sin hard p) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = 180 * n) :
    ExecFloat.Binary.toNatBits (dgF W .sin (pfEx hard) x) = zeroOf32 x := by
  have hi : (32 * (4 * (n.natAbs : ℤ)) % 256).toNat = 128 * (n.natAbs % 2) := by omega
  rw [dgF_grid h hx (abs_180 hn) (w := 0) (by
    rw [hi]; rcases Nat.mod_two_eq_zero_or_one n.natAbs with e | e <;> rw [e] <;> simp [pfExact])]
  simp [zeroOf32]

theorem dgF_cos_zero {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : DgOK P W .cos hard p) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = 180 * n + 90) :
    ExecFloat.Binary.toNatBits (dgF W .cos (pfEx hard) x) = 0 := by
  have hi : (32 * (4 * (if 0 ≤ n then n else -n - 1) + 2) % 256).toNat =
      64 + 128 * ((if 0 ≤ n then n else -n - 1) % 2).toNat := by split_ifs <;> omega
  rw [dgF_grid h hx (abs_90 hn) (w := 0) (by
    rw [hi]
    rcases Int.emod_two_eq_zero_or_one (if 0 ≤ n then n else -n - 1) with e | e <;> rw [e] <;>
      simp [pfExact])]
  simp

theorem dgF_tan_zero {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : DgOK P W .tan hard p) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = 180 * n) :
    ExecFloat.Binary.toNatBits (dgF W .tan (pfEx hard) x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 := by
  have hs01 : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by have := F32.bits32_lt x; omega
  have hi : (32 * (4 * (n.natAbs : ℤ)) % 256).toNat = 128 * (n.natAbs % 2) := by omega
  rw [dgF_grid h hx (abs_180 hn) (w := n.natAbs % 2 * 2 ^ 31) (by
    rw [hi]; rcases Nat.mod_two_eq_zero_or_one n.natAbs with e | e <;> rw [e] <;> simp [pfExact])]
  simp only [show PiFn.tan ≠ .cos by decide, ↓reduceIte]
  rw [xor_sign _ _ (Nat.mod_lt _ (by norm_num)) hs01]
  omega

theorem dgF_tan_pole {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : DgOK P W .tan hard p) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = 180 * n + 90) :
    ExecFloat.Binary.toNatBits (dgF W .tan (pfEx hard) x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 := by
  have ha := abs_90 hn
  set k : ℤ := if 0 ≤ n then n else -n - 1 with hk
  have hi : (32 * (4 * k + 2) % 256).toNat = 64 + 128 * (k % 2).toNat := by omega
  rw [dgF_grid h hx ha (w := 0x7f800000 + (k % 2).toNat * 2 ^ 31) (by
    rw [hi]; rcases Int.emod_two_eq_zero_or_one k with e | e <;> rw [e] <;> simp [pfExact])]
  simp only [show PiFn.tan ≠ .cos by decide, ↓reduceIte]
  have hk2 : (k % 2).toNat < 2 := by omega
  rcases sign_facts hx with ⟨-, -, s, hv⟩ | ⟨-, -, s, hv⟩ <;> rw [s] <;> rw [hn] at hv
  · have : (-1 : ℝ) < n := by linarith only [hv]
    have : (-1 : ℤ) < n := by exact_mod_cast this
    have hkn : k = n := by rw [hk]; simp only [show 0 ≤ n by omega, ↓reduceIte]
    rw [zero_mul, Nat.xor_zero]
    omega
  · have : (n : ℝ) < 0 := by linarith only [hv]
    have : n < 0 := by exact_mod_cast this
    have hkn : k = -n - 1 := by rw [hk]; simp only [show ¬ 0 ≤ n by omega, ↓reduceIte]
    rw [xor_inf _ 1 hk2 (by norm_num)]
    omega

/-- **The promise of the binary32 `sind`, `cosd`, `tand`** (`DegSpec32`). -/
theorem dgFn_spec {P : CRTab} {W : CRWords} {fn : PiFn} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    {H : ExHash} (h : DgOK P W fn hard p) (name : String) :
    DegSpec32 fn (dgFn W fn (pfEx hard) name H).run p := by
  have hrun : ∀ x, (dgFn W fn (pfEx hard) name H).run x = dgF W fn (pfEx hard) x :=
    dgFn_run W fn _ name H
  have hnan : ∀ x : Binary32, ¬ F32.Fin32 x →
      ExecFloat.Binary.isNaN ((dgFn W fn (pfEx hard) name H).run x) = true := fun x hx => by
    rw [hrun]; exact dgF_nan W fn _ hx
  cases fn with
  | sin =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact dgF_acc h hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact dgF_sin_zero h hx hn
  | cos =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact dgF_acc h hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact dgF_cos_zero h hx hn
  | tan =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact dgF_acc h hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact dgF_tan_zero h hx hn
    · rw [hrun]; exact dgF_tan_pole h hx hn

end Mathri.Special.Deg
