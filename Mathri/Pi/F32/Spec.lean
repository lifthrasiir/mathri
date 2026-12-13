/-
The promises of the binary32 `sinpi`, `cospi` and `tanpi` programs (`Mathri.Pi.pfFn`): faithful
with no axiom (`pfFn_faithful`), correctly rounded under `Mathri.TMD.PifTMD` with its hard cases as
exceptions (`pfFn_cr`), and the IEEE values at the zeros and poles in both cases.
-/
import Mathri.Pi.F32.Fn

namespace Mathri.Pi

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open Mathri.F32 (lookup_mem round_eq_of_tmd32)
open Mathri.F32 (word_abs_toNat)
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-! ## Helpers -/

/-- An ulp of a nonzero value is at least the least subnormal. -/
theorem ulp_ge_min {v : ℝ} (hv : v ≠ 0) : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by
  unfold F32.ulp Model.ulpAt
  rw [ulp.of_ne_zero _ _ _ hv]
  unfold cexp Model.fexpOf fltExp
  have h2 : bpow binaryRadix F32.fmt.minSubnormalExponent ≤
      bpow binaryRadix (max (magnitude binaryRadix v - (F32.fmt.fracWidth + 1 : ℕ))
        F32.fmt.minSubnormalExponent) :=
    (bpow_le_bpow_iff _ _ _).2 (le_max_right _ _)
  refine le_trans (le_of_eq ?_) h2
  simp only [bpow, binaryRadix, Radix.toReal, F32.fmt_minSub]
  norm_num

theorem sin_pi_ne_zero {A : ℝ} (h : ∀ n : ℤ, A ≠ n) : Real.sin (Real.pi * A) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
  exact h n (by have := Real.pi_pos.ne'; field_simp at hn; linarith)

theorem cos_pi_ne_zero {A : ℝ} (h : ∀ n : ℤ, A ≠ n + 1 / 2) : Real.cos (Real.pi * A) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 h0
  exact h n (by have := Real.pi_pos.ne'; field_simp at hn; linarith)

/-- `|x|` is `x` or `-x` by the sign bit. -/
theorem abs_cases32 (x : Binary32) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ ExecFloat.Binary.abs x = x) ∨
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ x = -ExecFloat.Binary.abs x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  set xa := ExecFloat.Binary.abs x with hxa
  have hwa : ExecFloat.Binary.toNatBits xa = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.toNatBits_abs32 x
  have hw31 : ExecFloat.Binary.toNatBits xa < 2 ^ 31 := by rw [hwa]; exact Nat.mod_lt _ (by norm_num)
  have hxa' : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits xa) : Binary32) = xa :=
    ExecFloat.Binary.ofNatBits_toNatBits xa
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · left
    refine ⟨hs, ?_⟩
    rw [← ExecFloat.Binary.ofNatBits_toNatBits xa, ← ExecFloat.Binary.ofNatBits_toNatBits x, hwa,
      Nat.mod_eq_of_lt hs]
  · right
    have hxw : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits xa + 2 ^ 31 := by
      rw [hwa]; omega
    refine ⟨by omega, ?_⟩
    rw [← hxa', ← F32.ofNatBits_xor_sign, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by
      change ExecFloat.Binary.toNatBits xa < 2 ^ 32; omega), toNat_xor_sign hw31, ← hxw,
      ExecFloat.Binary.ofNatBits_toNatBits]

theorem sign_mask (w : ℕ) (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w &&& 0x80000000#32) = if w < 2 ^ 31 then 0#32 else 0x80000000#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow]
  split_ifs with h
  · have : w.testBit 31 = false := Nat.testBit_lt_two_pow h
    simp [this]
  · have : w.testBit 31 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    simp [this]

/-- The sign of `x` on `d`: `d` for a positive `x`, `-d` for a negative one. -/
theorem pfSign_eq {fn : PiFn} (hfn : fn ≠ .cos) (x d : Binary32) :
    pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) d =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then d else -d := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hd : ExecFloat.Binary.toNatBits d < 2 ^ 32 := (ExecFloat.Binary.toModel d).toNatBits_lt_two_pow
  have e : ∀ ux : BitVec 32, ux = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) →
      pfSign fn ux d = ExecFloat.Binary.ofNatBits
        ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits d) ^^^ (ux &&& 0x80000000#32)).toNat) := by
    intro ux _; cases fn <;> first | rfl | exact absurd rfl hfn
  rw [e _ rfl, sign_mask _ hw]
  split_ifs
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, ExecFloat.Binary.ofNatBits_toNatBits]
  · exact F32.ofNatBits_xor_sign d

/-- The word of `pfSign` on a known word. -/
theorem pfSign_word {fn : PiFn} (hfn : fn ≠ .cos) (x d : Binary32) :
    ExecFloat.Binary.toNatBits (pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) d) =
      ExecFloat.Binary.toNatBits d ^^^ (ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hd : ExecFloat.Binary.toNatBits d < 2 ^ 32 := (ExecFloat.Binary.toModel d).toNatBits_lt_two_pow
  have e : ∀ ux : BitVec 32, ux = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) →
      pfSign fn ux d = ExecFloat.Binary.ofNatBits
        ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits d) ^^^ (ux &&& 0x80000000#32)).toNat) := by
    intro ux _; cases fn <;> first | rfl | exact absurd rfl hfn
  rw [e _ rfl, sign_mask _ hw]
  have hlt : ∀ v : BitVec 32, v.toNat < 2 ^ 32 := fun v => v.isLt
  rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (hlt _)]
  split_ifs with h
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
      show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 0 by omega]; simp
  · rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
      show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 by omega]; rfl

/-! ## The exact points -/

/-- The word of the positive path at the exact points, by function and table entry: every entry
`0 mod 64`, the zeros, the poles and `±1`, and `tanpi`'s `±1` on the entries `32 mod 64`. -/
def pfExact : List (PiFn × Nat × Nat) :=
  [(.sin, 0, 0), (.sin, 128, 0), (.cos, 64, 0), (.cos, 192, 0), (.cos, 0, 0x3f800000),
    (.tan, 0, 0), (.tan, 128, 0x80000000), (.tan, 64, 0x7f800000), (.tan, 192, 0xff800000),
    (.sin, 64, 0x3f800000), (.sin, 192, 0xbf800000), (.cos, 128, 0xbf800000),
    (.tan, 32, 0x3f800000), (.tan, 96, 0xbf800000), (.tan, 160, 0x3f800000), (.tan, 224, 0xbf800000)]

/-- The positive path at `t = ±0` on the table entries of `pfExact`, by evaluation. -/
def pfZeroOK (W : CRWords) : Bool :=
  [0, 2 ^ 63].all fun z => pfExact.all fun e =>
    ExecFloat.Binary.toNatBits
      (rndF (pfVal W e.1 (ExecFloat.Binary.ofNatBits z) (BitVec.ofNat 32 e.2.1))) == e.2.2

/-- Whether the reduction of the word `w` is exact on an entry `0 mod 64`: true at every exact
point, so no exception may be one. -/
def pfExactPt (w : Nat) : Bool :=
  ExecFloat.Binary.toNatBits (pfRed (ExecFloat.Binary.ofNatBits w)).1 % 2 ^ 63 == 0 &&
    (pfIdx (pfRed (ExecFloat.Binary.ofNatBits w)).2).toNat % 64 == 0

/-- The value depends on the index modulo 256 only. -/
theorem pfVal_idx {W : CRWords} (hSN : W.SN.length = 256) (hCS : W.CS.length = 256) (fn : PiFn)
    (t : Binary64) (i : BitVec 32) :
    pfVal W fn t i = pfVal W fn t (BitVec.ofNat 32 (i.toNat % 256)) := by
  have h1 : (BitVec.ofNat 32 (i.toNat % 256)).toNat = i.toNat % 256 := by
    rw [BitVec.toNat_ofNat]; have := i.isLt; omega
  have h2 : (BitVec.ofNat 32 (i.toNat % 256) + 64#32).toNat % 256 = (i + 64#32).toNat % 256 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h1]; have := i.isLt
    simp only [show (64#32).toNat = 64 from rfl]; omega
  cases fn <;> simp only [pfVal, tfQ, crKerF, hSN, hCS, h1, h2, Nat.mod_mod]

/-- The positive path at an exact point. -/
theorem pfPos_exact {W : CRWords} (hSN : W.SN.length = 256) (hCS : W.CS.length = 256)
    (hZ : pfZeroOK W = true) {fn : PiFn} {j w : Nat} (hmem : (fn, j, w) ∈ pfExact) {a : Binary32}
    (hfin : Fin64 (pfRed a).1) (ht0 : val (pfRed a).1 = 0)
    (hidx : (pfIdx (pfRed a).2).toNat % 256 = j) :
    ExecFloat.Binary.toNatBits (rndF (pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2))) = w := by
  rw [pfVal_idx hSN hCS, hidx]
  have h := List.all_eq_true.1 hZ
  have key : ∀ z ∈ [0, 2 ^ 63], ExecFloat.Binary.toNatBits
      (rndF (pfVal W fn (ExecFloat.Binary.ofNatBits z) (BitVec.ofNat 32 j))) = w := by
    intro z hz
    have h1 := List.all_eq_true.1 (h z hz) (fn, j, w) hmem
    exact beq_iff_eq.1 h1
  rcases eq_zero_word hfin ht0 with e | e <;> rw [e]
  · exact key 0 (by simp)
  · exact key (2 ^ 63) (by simp)

/-- At an exact point the word of `a` is no exception's. -/
theorem pfExactPt_of {a : Binary32} (hfin : Fin64 (pfRed a).1) (ht0 : val (pfRed a).1 = 0)
    (hidx : (pfIdx (pfRed a).2).toNat % 64 = 0) :
    pfExactPt (ExecFloat.Binary.toNatBits a) = true := by
  unfold pfExactPt
  rw [ExecFloat.Binary.ofNatBits_toNatBits]
  have hw : ExecFloat.Binary.toNatBits (pfRed a).1 < 2 ^ 64 :=
    (ExecFloat.Binary.toModel (pfRed a).1).toNatBits_lt_two_pow
  have hz : ∀ z : ℕ, z < 2 ^ 64 → z % 2 ^ 63 = 0 →
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits z : Binary64) % 2 ^ 63 = 0 := by
    intro z hz h0
    rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change z < 2 ^ 64; exact hz)]; exact h0
  rcases eq_zero_word hfin ht0 with e | e <;> rw [e]
  · rw [hz 0 (by norm_num) (by norm_num)]; simp [hidx]
  · rw [hz (2 ^ 63) (by norm_num) (by norm_num)]; simp [hidx]

/-! ## The positive path -/

/-- The interval of `sinpi` and `cospi` is within half an ulp. -/
theorem bnd_sc {R : ℝ} (hR : R ≠ 0) (h1 : |R| ≤ 1) :
    0 ≤ 25 / 2 ^ 54 * |R| + 1 / 2 ^ 190 ∧ 25 / 2 ^ 54 * |R| + 1 / 2 ^ 190 ≤ F32.ulp R / 2 ∧
      |R| ≤ 2 ^ 24 ∧ 25 / 2 ^ 54 * |R| + 1 / 2 ^ 190 ≤ 1 := by
  have u1 := ulp_ge_min hR
  have u2 := F32.ulp_ge R
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at u1
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u2
  have h0 := abs_nonneg R
  refine ⟨by positivity, ?_, by linarith, by linarith⟩
  linarith

/-- The interval of `tanpi` relative to `tan`, where `|S·C| ≥ 2^-148` and `|C| ≥ 2^-24`. -/
theorem bnd_tan_rel {S C T : ℝ} (hT : T = S / C) (hSC : 1 / 2 ^ 148 ≤ |S| * |C|)
    (hC : 1 / 2 ^ 24 ≤ |C|) (hC1 : |C| ≤ 1) :
    1 / 2 ^ 48 * |T| + 2 * (1 / 2 ^ 190 * (1 + |T|) / |C|) ≤ 1 / 2 ^ 25 * |T| ∧
      1 / 2 ^ 148 ≤ |T| := by
  have hc0 : 0 < |C| := lt_of_lt_of_le (by norm_num) hC
  have hs0 := abs_nonneg S
  have hslo : 1 / 2 ^ 148 ≤ |S| := by nlinarith
  have eT : |T| * |C| = |S| := by rw [hT, abs_div]; field_simp
  have hT0 : 0 ≤ |T| := abs_nonneg _
  have e : 2 * (1 / 2 ^ 190 * (1 + |T|) / |C|) = 2 / 2 ^ 190 * (1 / |C|) + 2 / 2 ^ 190 * (|T| / |C|) := by
    field_simp
  have h1 : 1 / |C| ≤ 2 ^ 148 * |T| := by
    rw [div_le_iff₀ hc0]; nlinarith
  have h2 : |T| / |C| ≤ 2 ^ 24 * |T| := by
    rw [div_le_iff₀ hc0]; nlinarith
  have hrel : 1 / 2 ^ 48 * |T| + 2 * (1 / 2 ^ 190 * (1 + |T|) / |C|) ≤ 1 / 2 ^ 25 * |T| := by
    rw [e]; nlinarith
  have hTS : |S| ≤ |T| := by nlinarith [mul_le_mul_of_nonneg_left hC1 hT0]
  exact ⟨hrel, hslo.trans hTS⟩

/-- The interval of `tanpi` is within half an ulp, where `|S·C| ≥ 2^-148` and `|C| ≥ 2^-24`. -/
theorem bnd_tan {S C T : ℝ} (hT : T = S / C) (hSC : 1 / 2 ^ 148 ≤ |S| * |C|)
    (hC : 1 / 2 ^ 24 ≤ |C|) (hS1 : |S| ≤ 1) (hC1 : |C| ≤ 1) :
    0 ≤ 1 / 2 ^ 48 * |T| + 2 * (1 / 2 ^ 190 * (1 + |T|) / |C|) ∧
      1 / 2 ^ 48 * |T| + 2 * (1 / 2 ^ 190 * (1 + |T|) / |C|) ≤ F32.ulp T / 2 ∧
      |T| ≤ 2 ^ 24 ∧ 1 / 2 ^ 48 * |T| + 2 * (1 / 2 ^ 190 * (1 + |T|) / |C|) ≤ 1 := by
  obtain ⟨hrel, -⟩ := bnd_tan_rel hT hSC hC hC1
  have hc0 : 0 < |C| := lt_of_lt_of_le (by norm_num) hC
  have hs0 := abs_nonneg S
  have hslo : 1 / 2 ^ 148 ≤ |S| := by nlinarith
  have eT : |T| * |C| = |S| := by rw [hT, abs_div]; field_simp
  have hT0 : 0 ≤ |T| := abs_nonneg _
  have hTb : |T| ≤ 2 ^ 24 := by nlinarith
  have u := F32.half_ulp_rel T
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at u
  refine ⟨by positivity, hrel.trans u, hTb, by nlinarith⟩

set_option maxHeartbeats 2000000 in
/-- **The kernel's value** at `0 ≤ a < 2^24` off the exact points: finite, within `pifB` of the
function, below half an ulp of it, and its `RN` a finite binary32. -/
theorem pfKer_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn) {a : Binary32}
    (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a) (h24 : F32.val a < 2 ^ 24)
    (hns : ¬ pifSpecial fn (F32.val a)) :
    Fin64 (pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2)) ∧
      |val (pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2)) - pifR fn (F32.val a)| ≤
        pifB fn (F32.val a) ∧
      0 ≤ pifB fn (F32.val a) ∧ pifB fn (F32.val a) ≤ F32.ulp (pifR fn (F32.val a)) / 2 ∧
      |val (pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2))| ≤ 2 ^ (127 : ℤ) := by
  set A := F32.val a with hA
  obtain ⟨K, -, hidx, hft, htv, hT⟩ := pfRed_spec ha h0 h24
  have hg := F32.onGrid_val ha
  -- the lower bounds tan needs
  have hlow : fn = .tan → 1 / 2 ^ 148 ≤ |Real.sin (Real.pi * A)| * |Real.cos (Real.pi * A)| ∧
      1 / 2 ^ 24 ≤ |Real.cos (Real.pi * A)| := by
    intro hf; subst hf
    have hn : ∀ n : ℤ, 2 * A ≠ n := fun n h => hns ⟨n, h⟩
    exact ⟨sincos_pi_lower hg hn, cos_pi_lower hg h0 hn⟩
  have hS : fn = .tan → 1 / 2 ^ 148 ≤ |Real.sin (Real.pi * A)| := by
    intro hf; obtain ⟨h1, -⟩ := hlow hf
    have := Real.abs_cos_le_one (Real.pi * A)
    nlinarith [abs_nonneg (Real.sin (Real.pi * A)), abs_nonneg (Real.cos (Real.pi * A))]
  have hC : fn = .tan → 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)| := by
    intro hf; obtain ⟨-, h2⟩ := hlow hf; linarith [show (1 : ℝ) / 2 ^ 61 ≤ 1 / 2 ^ 24 by norm_num]
  obtain ⟨hvf, hvb⟩ := pfVal_spec hI fn hidx hft htv hT hS hC
  set v := pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2)
  have hB : 0 ≤ pifB fn A ∧ pifB fn A ≤ F32.ulp (pifR fn A) / 2 ∧ |pifR fn A| ≤ 2 ^ 24 ∧
      pifB fn A ≤ 1 := by
    cases fn with
    | sin => exact bnd_sc (sin_pi_ne_zero (fun n h => hns ⟨n, h⟩)) (Real.abs_sin_le_one _)
    | cos => exact bnd_sc (cos_pi_ne_zero (fun n h => hns ⟨n, h⟩)) (Real.abs_cos_le_one _)
    | tan =>
      obtain ⟨hSC, hC24⟩ := hlow rfl
      exact bnd_tan (Real.tan_eq_sin_div_cos _) hSC hC24 (Real.abs_sin_le_one _)
        (Real.abs_cos_le_one _)
  set R := pifR fn A
  set B := pifB fn A
  obtain ⟨hB0, hBu, hR24, hB1⟩ := hB
  have hv2 : |val v| ≤ 2 ^ (127 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (val v) R
    have : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by
      rw [show (2 : ℝ) ^ 26 = 2 ^ (26 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  exact ⟨hvf, hvb, hB0, hBu, hv2⟩

/-- **The positive path before the exceptions**, at `0 ≤ a < 2^24` off the exact points: finite,
faithful, and `RN` of the exact value where the axiom's interval rounds one way. -/
theorem pfMain_acc {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn) {a : Binary32}
    (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a) (h24 : F32.val a < 2 ^ 24)
    (hns : ¬ pifSpecial fn (F32.val a)) :
    F32.Fin32 (rndF (pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2))) ∧
      |F32.val (rndF (pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2))) - pifR fn (F32.val a)| ≤
        F32.ulp (pifR fn (F32.val a)) ∧
      (Model.roundAt F32.fmt (pifR fn (F32.val a) - pifB fn (F32.val a)) =
          Model.roundAt F32.fmt (pifR fn (F32.val a) + pifB fn (F32.val a)) →
        F32.val (rndF (pfVal W fn (pfRed a).1 (pfIdx (pfRed a).2))) =
          Model.roundAt F32.fmt (pifR fn (F32.val a))) := by
  obtain ⟨hvf, hvb, hB0, hBu, hv2⟩ := pfKer_spec hI fn ha h0 h24 hns
  obtain ⟨hdf, hdv⟩ := rnd_spec hvf hv2
  refine ⟨hdf, ?_, ?_⟩
  · rw [hdv]; exact F32.faithful (hvb.trans hBu)
  · intro htmd
    rw [hdv]
    exact round_eq_of_tmd32 hB0 htmd hvb

/-! ## The exceptions -/

/-- The exceptions from a list of hard cases. -/
def pfEx (hard : List (ℕ × ℕ)) : List (BitVec 32 × BitVec 32) :=
  hard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2)

/-- The checks on a list of hard cases: positive words, finite results, no exact point. -/
def pfHardOK (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 31) && decide (p.2 < 2 ^ 32) &&
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32) && !pfExactPt p.1

theorem pfEx_lookup {hard : List (ℕ × ℕ)} (hok : pfHardOK hard = true) {w : ℕ} (hw : w < 2 ^ 32)
    (d : Binary32) :
    crCosExF (pfEx hard) (BitVec.ofNat 32 w) d =
      match hard.lookup w with
      | some y => ExecFloat.Binary.ofNatBits y
      | none => d := by
  induction hard with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w', y'⟩ := p
    simp only [pfHardOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hw', hy'⟩, -⟩, -⟩, hl⟩ := hok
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

theorem pfHard_not_exact {hard : List (ℕ × ℕ)} (hok : pfHardOK hard = true) {w : ℕ}
    (hx : pfExactPt w = true) : hard.lookup w = none := by
  cases hl : hard.lookup w with
  | none => rfl
  | some y =>
    have hm := List.all_eq_true.1 hok _ (lookup_mem hl)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
    rw [hm.2] at hx; exact absurd hx (by simp)

/-- The accuracy at `-x` from the accuracy at `x`. -/
theorem acc_neg {p : Option ℤ} {d : Binary32} {R : ℝ} (h : Acc32 p d R) : Acc32 p (-d) (-R) := by
  obtain ⟨hf, h⟩ := h
  refine ⟨F32.neg_fin hf, ?_⟩
  cases p with
  | none => rw [F32.val_neg hf, h, Model.roundAt_neg_nearest]
  | some p =>
    rw [F32.val_neg hf, Sin.ulp_neg, show -F32.val d - -R = -(F32.val d - R) by ring, abs_neg]
    exact h

/-- What the mode promises: faithful with no exceptions, or correctly rounded under the axiom. -/
def PfMode (fn : PiFn) (hard : List (ℕ × ℕ)) : Option ℤ → Prop
  | none => PifTMD fn hard
  | some p => p = 0 ∧ hard = []

set_option maxHeartbeats 1000000 in
/-- **The positive path** at `0 ≤ a < 2^24` off the exact points (and off `a = 0` for `cospi`). -/
theorem pfPos_acc {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn) {hard : List (ℕ × ℕ)}
    (hok : pfHardOK hard = true) {p : Option ℤ} (hp : PfMode fn hard p) {a : Binary32}
    (ha : F32.Fin32 a) (hw31 : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) (hns : ¬ pifSpecial fn (F32.val a)) (hpos : 0 < F32.val a) :
    Acc32 p (pfPos W fn (pfEx hard) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a)
      (pifR fn (F32.val a)) := by
  obtain ⟨hdf, hfa, hcr⟩ := pfMain_acc (W := W) hI fn ha h0 h24 hns
  unfold pfPos
  rw [pfEx_lookup hok (by omega)]
  cases p with
  | some q =>
    obtain ⟨rfl, rfl⟩ := hp
    simp only [List.lookup_nil]
    refine ⟨hdf, ?_⟩
    show _ ≤ (2 : ℝ) ^ (0 : ℤ) * _
    rw [zpow_zero, one_mul]; exact hfa
  | none =>
    have h := hp a ha hpos h24 hns
    cases hl : hard.lookup (ExecFloat.Binary.toNatBits a) with
    | none =>
      rw [hl] at h
      exact ⟨hdf, hcr h⟩
    | some y =>
      rw [hl] at h
      have hm := List.all_eq_true.1 hok _ (lookup_mem hl)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact ⟨hm.1.2, h.symm⟩

/-- **The positive path at an exact point** gives the word of `pfExact`. -/
theorem pfPos_word {W : CRWords} (hSN : W.SN.length = 256) (hCS : W.CS.length = 256)
    (hZ : pfZeroOK W = true) {hard : List (ℕ × ℕ)} (hok : pfHardOK hard = true) {fn : PiFn}
    {j w : Nat} (hmem : (fn, j, w) ∈ pfExact) {a : Binary32}
    (hw31 : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (hfin : Fin64 (pfRed a).1) (ht0 : val (pfRed a).1 = 0)
    (hidx : (pfIdx (pfRed a).2).toNat % 256 = j) (hj : j % 64 = 0) :
    ExecFloat.Binary.toNatBits
      (pfPos W fn (pfEx hard) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) = w := by
  unfold pfPos
  rw [pfEx_lookup hok (by omega), pfHard_not_exact hok (pfExactPt_of hfin ht0 (by omega))]
  exact pfPos_exact hSN hCS hZ hmem hfin ht0 hidx

/-! ## The branches of the whole function -/

theorem pfF_nan (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : ¬ F32.Fin32 x) : ExecFloat.Binary.isNaN (pfF W fn ex x) = true := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  unfold pfF
  rw [word_abs_toNat _ hw, hinf]; simp only [hlt, ite_false]
  decide

theorem ax_eq (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  apply BitVec.eq_of_toNat_eq
  rw [word_abs_toNat _ hw, F32.toNatBits_abs32, BitVec.toNat_ofNat]; omega

/-- The word `w` is a finite binary32 of value `q`. -/
def dec32 (w : Nat) (q : ℚ) : Bool :=
  ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) == some q

theorem of_dec32 {w : Nat} {q : ℚ} (h : dec32 w q = true) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = q := by
  have h' : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) = some q := by
    simpa [dec32] using h
  exact ⟨Model.Algebraic.isFinite_of_toRat?_eq_some
    (value := ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits w : Binary32)) h',
    ExecFloat.Binary.toReal_of_toRat?_eq_some h'⟩

theorem h24_decodes : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) = ((2 ^ 24 : ℚ) : ℝ) :=
  of_dec32 (by decide +kernel)

theorem one_decodes : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = ((1 : ℚ) : ℝ) :=
  of_dec32 (by decide +kernel)

theorem pfF_main (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24) :
    pfF W fn ex x = pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (pfPos W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))
        (ExecFloat.Binary.abs x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  obtain ⟨hf, hv⟩ := h24_decodes
  have hlt : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) hf, F32.val_abs hx, hv]; push_cast; exact hs
  unfold pfF
  rw [word_abs_toNat _ hw, hinf]
  simp only [hfinlt, hlt, ite_true]
  rw [ax_eq]

theorem pfF_big (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (hs : ¬ |F32.val x| < 2 ^ 24) :
    pfF W fn ex x = pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  obtain ⟨hf, hv⟩ := h24_decodes
  have hlt : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) hf, F32.val_abs hx, hv]; push_cast; exact hs
  unfold pfF
  rw [word_abs_toNat _ hw, hinf]
  simp only [hfinlt, hlt, ite_true, ite_false]

/-- A binary32 value of magnitude at least `2^24` is an even integer. -/
theorem big_even {x : Binary32} (hx : F32.Fin32 x) (hs : ¬ |F32.val x| < 2 ^ 24) :
    ∃ m : ℤ, F32.val x = 2 * m := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 (by
    rw [show (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 by norm_num]; exact not_lt.1 hs)
  exact ⟨n, by rw [hn]; norm_num; ring⟩

/-- The facts about `a = |x|` on the main path. -/
theorem abs_facts {x : Binary32} (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24) :
    F32.Fin32 (ExecFloat.Binary.abs x) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 2 ^ 31 ∧
      F32.val (ExecFloat.Binary.abs x) = |F32.val x| ∧ 0 ≤ F32.val (ExecFloat.Binary.abs x) ∧
      F32.val (ExecFloat.Binary.abs x) < 2 ^ 24 := by
  have hv := F32.val_abs hx
  refine ⟨F32.abs_fin hx, ?_, hv, by rw [hv]; exact abs_nonneg _, by rw [hv]; exact hs⟩
  rw [F32.toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num)

/-- The sign of `x` read off its word, and `x` from `|x|`. -/
theorem sign_facts {x : Binary32} (hx : F32.Fin32 x) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ ExecFloat.Binary.abs x = x ∧
        ExecFloat.Binary.toNatBits x / 2 ^ 31 = 0 ∧ 0 ≤ F32.val x) ∨
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ x = -ExecFloat.Binary.abs x ∧
        ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 ∧ F32.val x ≤ 0) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rcases abs_cases32 x with ⟨hb, hax⟩ | ⟨hb, hax⟩
  · left
    refine ⟨hb, hax, by omega, ?_⟩
    have := F32.val_abs hx; rw [hax] at this; rw [this]; exact abs_nonneg _
  · right
    refine ⟨hb, hax, by omega, ?_⟩
    have h1 := F32.val_abs hx
    have h2 : F32.val x = -F32.val (ExecFloat.Binary.abs x) := by
      conv_lhs => rw [hax]
      exact F32.val_neg (F32.abs_fin hx)
    rw [h2, h1]; exact neg_nonpos.2 (abs_nonneg _)

/-! ## The promise -/

/-- The reduction at a multiple of `1/128` is exact: `K = 128·a`. -/
theorem red_exact {A : ℝ} {K L : ℤ} (hL : 128 * A = L) (hT : |128 * A - K| ≤ 1 / 2) : K = L := by
  rw [hL, show (L : ℝ) - K = ((L - K : ℤ) : ℝ) by push_cast; ring] at hT
  have : ((|L - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith
  have : |L - K| < 1 := by exact_mod_cast this
  have := abs_lt.1 this
  omega

/-- **The positive path at `a = L/128`** with `L ≡ 0 mod 64` gives the word of `pfExact`. -/
theorem pfPos_grid {W : CRWords} (hSN : W.SN.length = 256) (hCS : W.CS.length = 256)
    (hZ : pfZeroOK W = true) {hard : List (ℕ × ℕ)} (hok : pfHardOK hard = true) {fn : PiFn}
    {a : Binary32} (ha : F32.Fin32 a) (hw31 : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (h0 : 0 ≤ F32.val a) (h24 : F32.val a < 2 ^ 24) {L : ℤ} (hL : 128 * F32.val a = L)
    {w : Nat} (hmem : (fn, (L % 256).toNat, w) ∈ pfExact) (hj : L % 64 = 0) :
    ExecFloat.Binary.toNatBits
      (pfPos W fn (pfEx hard) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) = w := by
  obtain ⟨K, -, hidx, hft, htv, hT⟩ := pfRed_spec ha h0 h24
  have hK := red_exact hL hT
  subst hK
  refine pfPos_word hSN hCS hZ hok hmem hw31 hft (by rw [htv, hL]; ring) hidx (by omega)

theorem bits_lt (x : Binary32) : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
  (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow

/-- The word of `pfBig` for the odd functions: a zero with the sign of `x`. -/
theorem pfBig_word {fn : PiFn} (hfn : fn ≠ .cos) (x : Binary32) :
    ExecFloat.Binary.toNatBits (pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) =
      zeroOf32 x := by
  have e : pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
      ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat := by
    cases fn <;> first | rfl | exact absurd rfl hfn
  have hw := bits_lt x
  have hlt : ∀ v : BitVec 32, v.toNat < 2 ^ 32 := fun v => v.isLt
  rw [e, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (hlt _), sign_mask _ hw, zeroOf32]
  split_ifs with h
  · rw [Nat.div_eq_of_lt h]; rfl
  · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 by omega]; rfl

/-- The value `1` meets either promise. -/
theorem acc_one (p : Option ℤ) {R : ℝ} (hR : R = 1) :
    Acc32 p (ExecFloat.Binary.ofNatBits 0x3f800000) R := by
  obtain ⟨hf, hv⟩ := one_decodes
  refine ⟨hf, ?_⟩
  push_cast at hv
  cases p with
  | none =>
    rw [hv, hR, F32.roundAt_of_onGrid (by rw [← hv]; exact F32.onGrid_val hf)]
  | some p =>
    rw [hv, hR, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (ulp_nonneg32 _)

theorem sin_pi_neg (A : ℝ) : Real.sin (Real.pi * -A) = -Real.sin (Real.pi * A) := by
  rw [mul_neg, Real.sin_neg]

theorem tan_pi_neg (A : ℝ) : Real.tan (Real.pi * -A) = -Real.tan (Real.pi * A) := by
  rw [mul_neg, Real.tan_neg]

theorem cos_pi_even (m : ℤ) : Real.cos (Real.pi * (2 * m)) = 1 := by
  rw [show Real.pi * (2 * m) = (m : ℝ) * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]

theorem pifR_neg {fn : PiFn} (hfn : fn ≠ .cos) (A : ℝ) : pifR fn (-A) = -pifR fn A := by
  cases fn
  · exact sin_pi_neg A
  · exact absurd rfl hfn
  · exact tan_pi_neg A

theorem pifSpecial_abs {fn : PiFn} {X : ℝ} (h : ¬ pifSpecial fn X) : ¬ pifSpecial fn |X| := by
  rintro hs
  apply h
  rcases abs_choice X with e | e <;> rw [e] at hs
  · exact hs
  · cases fn with
    | sin => obtain ⟨n, hn⟩ := hs; exact ⟨-n, by push_cast; linarith⟩
    | cos => obtain ⟨n, hn⟩ := hs; exact ⟨-n - 1, by push_cast; linarith⟩
    | tan => obtain ⟨n, hn⟩ := hs; exact ⟨-n, by push_cast; linarith⟩

/-- The hypotheses the promise rests on. -/
structure PfOK (P : CRTab) (W : CRWords) (fn : PiFn) (hard : List (ℕ × ℕ)) (p : Option ℤ) :
    Prop where
  inst : CRInst P W
  sn : W.SN.length = 256
  cs : W.CS.length = 256
  zero : pfZeroOK W = true
  hok : pfHardOK hard = true
  mode : PfMode fn hard p

set_option maxHeartbeats 2000000 in
/-- **The accuracy off the special points.** -/
theorem pfF_acc {P : CRTab} {W : CRWords} {fn : PiFn} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : PfOK P W fn hard p) {x : Binary32} (hx : F32.Fin32 x) (hns : ¬ pifSpecial fn (F32.val x)) :
    Acc32 p (pfF W fn (pfEx hard) x) (pifR fn (F32.val x)) := by
  by_cases hs : |F32.val x| < 2 ^ 24
  · rw [pfF_main W fn _ hx hs]
    obtain ⟨haf, hw31, hav, ha0, ha24⟩ := abs_facts hx hs
    set a := ExecFloat.Binary.abs x
    have hns' : ¬ pifSpecial fn (F32.val a) := hav ▸ pifSpecial_abs hns
    by_cases hpos : 0 < F32.val a
    · have hacc := pfPos_acc h.inst fn h.hok h.mode haf hw31 ha0 ha24 hns' hpos
      by_cases hc : fn = .cos
      · subst hc
        have : pifR .cos (F32.val x) = pifR .cos (F32.val a) := by
          change Real.cos _ = Real.cos _
          rw [hav]; rcases abs_choice (F32.val x) with e | e <;> rw [e]
          rw [mul_neg, Real.cos_neg]
        rw [this]; exact hacc
      · rw [pfSign_eq hc]
        rcases sign_facts hx with ⟨hb, hax, -, -⟩ | ⟨hb, hax, -, -⟩
        · simp only [hb, ↓reduceIte]; rw [← hax]; exact hacc
        · have hb' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by omega
          simp only [hb', ↓reduceIte]
          have : F32.val x = -F32.val a := by
            conv_lhs => rw [hax]
            exact F32.val_neg haf
          rw [this, pifR_neg hc]
          exact acc_neg hacc
    · -- `a = 0`: only `cospi` is not special there
      have hA0 : F32.val a = 0 := le_antisymm (not_lt.1 hpos) ha0
      have hX0 : F32.val x = 0 := abs_eq_zero.1 (hav ▸ hA0)
      cases fn with
      | sin => exact absurd ⟨0, by rw [hX0]; simp⟩ hns
      | tan => exact absurd ⟨0, by rw [hX0]; simp⟩ hns
      | cos =>
        have hw := pfPos_grid h.sn h.cs h.zero h.hok (fn := .cos) haf hw31 ha0 ha24
          (L := 0) (by rw [hA0]; simp) (w := 0x3f800000) (by simp [pfExact]) (by norm_num)
        change Acc32 p (pfPos W .cos (pfEx hard) _ a) _
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (pfPos W .cos (pfEx hard) _ a), hw]
        exact acc_one p (by change Real.cos _ = 1; rw [hX0, mul_zero, Real.cos_zero])
  · rw [pfF_big W fn _ hx hs]
    obtain ⟨m, hm⟩ := big_even hx hs
    cases fn with
    | sin => exact absurd ⟨2 * m, by rw [hm]; push_cast; ring⟩ hns
    | tan => exact absurd ⟨4 * m, by rw [hm]; push_cast; ring⟩ hns
    | cos => exact acc_one p (by change Real.cos _ = 1; rw [hm]; exact cos_pi_even m)

/-- At an integer, `a = |x|` is `|n|`. -/
theorem abs_int {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    F32.val (ExecFloat.Binary.abs x) = (n.natAbs : ℤ) := by
  rw [F32.val_abs hx, hn, Int.natCast_natAbs, Int.cast_abs]

/-- At a half-integer, `a = |x|` is `k + 1/2` with `k = n` or `-n - 1`. -/
theorem abs_half {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n + 1 / 2) :
    F32.val (ExecFloat.Binary.abs x) = ((if 0 ≤ n then n else -n - 1 : ℤ) : ℝ) + 1 / 2 := by
  rw [F32.val_abs hx, hn]
  split_ifs with h
  · rw [abs_of_nonneg (by have : (0 : ℝ) ≤ n := by exact_mod_cast h
                          linarith)]
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]; push_cast; ring

theorem half_small {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n + 1 / 2) :
    |F32.val x| < 2 ^ 24 := by
  by_contra hs
  obtain ⟨m, hm⟩ := big_even hx hs
  rw [hn] at hm
  have : ((2 * n + 1 : ℤ) : ℝ) = ((4 * m : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective this
  omega

/-- The word on the main path at a multiple `a = L/128`. -/
theorem pfF_grid {P : CRTab} {W : CRWords} {fn : PiFn} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : PfOK P W fn hard p) {x : Binary32} (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24)
    {L : ℤ} (hL : 128 * F32.val (ExecFloat.Binary.abs x) = L) {w : Nat}
    (hmem : (fn, (L % 256).toNat, w) ∈ pfExact) (hj : L % 64 = 0) :
    ExecFloat.Binary.toNatBits (pfF W fn (pfEx hard) x) =
      if fn = .cos then w else w ^^^ (ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31) := by
  rw [pfF_main W fn _ hx hs]
  obtain ⟨haf, hw31, -, ha0, ha24⟩ := abs_facts hx hs
  have hw := pfPos_grid h.sn h.cs h.zero h.hok haf hw31 ha0 ha24 hL hmem hj
  by_cases hc : fn = .cos
  · subst hc; simp only [↓reduceIte]; exact hw
  · simp only [hc, ↓reduceIte]; rw [pfSign_word hc, hw]

theorem xor_sign (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    a * 2 ^ 31 ^^^ b * 2 ^ 31 = (a + b) % 2 * 2 ^ 31 := by
  interval_cases a <;> interval_cases b <;> rfl

theorem xor_inf (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (0x7f800000 + a * 2 ^ 31) ^^^ b * 2 ^ 31 = 0x7f800000 + (a + b) % 2 * 2 ^ 31 := by
  interval_cases a <;> interval_cases b <;> rfl

/-- The table entry and the parity at an integer `|x| = m`. -/
theorem int_entry {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    128 * F32.val (ExecFloat.Binary.abs x) = ((128 * (n.natAbs : ℤ) : ℤ) : ℝ) ∧
      ((128 * (n.natAbs : ℤ)) % 256).toNat = 128 * (n.natAbs % 2) ∧
      128 * (n.natAbs : ℤ) % 64 = 0 := by
  refine ⟨by rw [abs_int hx hn]; push_cast; ring, ?_, by omega⟩
  omega

/-- The table entry and the parity at a half-integer `|x| = k + 1/2`. -/
theorem half_entry {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n + 1 / 2) :
    128 * F32.val (ExecFloat.Binary.abs x) =
        ((128 * (if 0 ≤ n then n else -n - 1) + 64 : ℤ) : ℝ) ∧
      ((128 * (if 0 ≤ n then n else -n - 1) + 64) % 256).toNat =
        64 + 128 * ((if 0 ≤ n then n else -n - 1) % 2).toNat ∧
      (128 * (if 0 ≤ n then n else -n - 1) + 64) % 64 = 0 := by
  refine ⟨by rw [abs_half hx hn]; push_cast; ring, ?_, by omega⟩
  split_ifs <;> omega

theorem pfF_sin_int {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : PfOK P W .sin hard p) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (pfF W .sin (pfEx hard) x) = zeroOf32 x := by
  by_cases hs : |F32.val x| < 2 ^ 24
  · obtain ⟨hL, hi, hj⟩ := int_entry hx hn
    have hmem : (PiFn.sin, ((128 * (n.natAbs : ℤ)) % 256).toNat, 0) ∈ pfExact := by
      rw [hi]; rcases Nat.mod_two_eq_zero_or_one n.natAbs with e | e <;> rw [e] <;> simp [pfExact]
    rw [pfF_grid h hx hs hL hmem hj]
    simp [zeroOf32]
  · rw [pfF_big W .sin _ hx hs]; exact pfBig_word (by decide) x

theorem pfF_cos_half {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : PfOK P W .cos hard p) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (pfF W .cos (pfEx hard) x) = 0 := by
  obtain ⟨hL, hi, hj⟩ := half_entry hx hn
  have hmem : (PiFn.cos, ((128 * (if 0 ≤ n then n else -n - 1) + 64) % 256).toNat, 0) ∈ pfExact := by
    rw [hi]
    rcases Int.emod_two_eq_zero_or_one (if 0 ≤ n then n else -n - 1) with e | e <;> rw [e] <;>
      simp [pfExact]
  rw [pfF_grid h hx (half_small hx hn) hL hmem hj]
  simp

theorem pfF_tan_int {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : PfOK P W .tan hard p) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (pfF W .tan (pfEx hard) x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 := by
  have hs01 : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by have := bits_lt x; omega
  by_cases hs : |F32.val x| < 2 ^ 24
  · obtain ⟨hL, hi, hj⟩ := int_entry hx hn
    have hmem : (PiFn.tan, ((128 * (n.natAbs : ℤ)) % 256).toNat, n.natAbs % 2 * 2 ^ 31) ∈
        pfExact := by
      rw [hi]; rcases Nat.mod_two_eq_zero_or_one n.natAbs with e | e <;> rw [e] <;> simp [pfExact]
    rw [pfF_grid h hx hs hL hmem hj]
    simp only [show PiFn.tan ≠ .cos by decide, ↓reduceIte]
    rw [xor_sign _ _ (Nat.mod_lt _ (by norm_num)) hs01]
    omega
  · rw [pfF_big W .tan _ hx hs, pfBig_word (by decide) x, zeroOf32]
    obtain ⟨m, hm⟩ := big_even hx hs
    have hnm : n = 2 * m := by
      have : ((n : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    have : n.natAbs % 2 = 0 := by omega
    omega

theorem pfF_tan_half {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    (h : PfOK P W .tan hard p) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (pfF W .tan (pfEx hard) x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 := by
  obtain ⟨hL, hi, hj⟩ := half_entry hx hn
  set k : ℤ := if 0 ≤ n then n else -n - 1 with hk
  have hmem : (PiFn.tan, ((128 * k + 64) % 256).toNat, 0x7f800000 + (k % 2).toNat * 2 ^ 31) ∈
      pfExact := by
    rw [hi]
    rcases Int.emod_two_eq_zero_or_one k with e | e <;> rw [e] <;> simp [pfExact]
  rw [pfF_grid h hx (half_small hx hn) hL hmem hj]
  simp only [show PiFn.tan ≠ .cos by decide, ↓reduceIte]
  have hk2 : (k % 2).toNat < 2 := by omega
  rcases sign_facts hx with ⟨-, -, s, hv⟩ | ⟨-, -, s, hv⟩ <;> rw [s]
  · have : (-1 : ℝ) < n := by rw [hn] at hv; linarith
    have : (-1 : ℤ) < n := by exact_mod_cast this
    have hkn : k = n := by rw [hk]; simp only [show 0 ≤ n by omega, ↓reduceIte]
    rw [zero_mul, Nat.xor_zero]
    omega
  · have : (n : ℝ) < 0 := by rw [hn] at hv; linarith
    have : n < 0 := by exact_mod_cast this
    have hkn : k = -n - 1 := by rw [hk]; simp only [show ¬ 0 ≤ n by omega, ↓reduceIte]
    rw [xor_inf _ 1 hk2 (by norm_num)]
    omega

/-- **The promise of the binary32 `sinpi`, `cospi`, `tanpi`** (`PiSpec32`). -/
theorem pfFn_spec {P : CRTab} {W : CRWords} {fn : PiFn} {hard : List (ℕ × ℕ)} {p : Option ℤ}
    {H : ExHash} (h : PfOK P W fn hard p) (name : String) :
    PiSpec32 fn (pfFn W fn (pfEx hard) name H).run p := by
  have hrun : ∀ x, (pfFn W fn (pfEx hard) name H).run x = pfF W fn (pfEx hard) x :=
    pfFn_run W fn _ name H
  have hnan : ∀ x : Binary32, ¬ F32.Fin32 x →
      ExecFloat.Binary.isNaN ((pfFn W fn (pfEx hard) name H).run x) = true := fun x hx => by
    rw [hrun]; exact pfF_nan W fn _ hx
  cases fn with
  | sin =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact pfF_acc h hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact pfF_sin_int h hx hn
  | cos =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact pfF_acc h hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact pfF_cos_half h hx hn
  | tan =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact pfF_acc h hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact pfF_tan_int h hx hn
    · rw [hrun]; exact pfF_tan_half h hx hn

end Mathri.Pi
