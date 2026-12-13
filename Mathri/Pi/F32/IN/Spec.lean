/-
`sinpif_in`, `cospif_in` and `tanpif_in` meet `PiSpec32In` (`pfInFn_spec`).

* Off the exact points the ends come from the kernel (`F32.absTail_enclX`): its value is
  within `pifB |x|` of `f(x)` (`pfKer_spec`), and the strict axiom either lists the ends or leaves
  no binary32 within `pifB |x|` of `f(x)`. As `|f(x)| ≥ 2^-148` and `pifB |x| ≤ |f(x)|/2`
  (`pifB_half`), the kernel's value rounds to no zero.
* At the exact points (`pfExactF`: `128|x| = L` with `L ≡ 0` modulo `64`, or `32` for `tanpi`), and
  from `2^24` on, both ends are the result of the faithful program `pfF W fn []`: there the IEEE
  zeros and poles (`pfF_sin_int` and the like), and elsewhere `±1`, which is `f(x)` itself
  (`pfF_exact_val`).
* `cospi` below `2^-14`: `[1⁻, 1]`, as `cosf` (`Mathri.Cos.cosTiny_enclX_at`, at `t = πx`).
-/
module

public import Mathri.Pi.F32.IN.Fn
public import Mathri.Pi.F32.IN.TMD
public import Mathri.Pi.F32.Spec
public import Mathri.F32.InShellSpec
import Mathri.Cos.F32.IN.Spec
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.Cos Mathri.F64 Mathri.TMD FloatLib.Floats
open Mathri.F32 (absTailF absTail_enclX hardWords inHardOK word_lt_fin)
open Mathri.F32 (m63 word32_lit word_and_abs)
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-! ## The exact points -/

/-- The modulus behind `pfExMask`. -/
def pfExM : PiFn → ℕ
  | .tan => 32
  | _ => 64

private theorem pfExMask_toNat (fn : PiFn) (i : BitVec 32) :
    (i &&& pfExMask fn).toNat = i.toNat % pfExM fn := by
  cases fn
  · rw [BitVec.toNat_and, show (pfExMask .sin).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  · rw [BitVec.toNat_and, show (pfExMask .cos).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  · rw [BitVec.toNat_and, show (pfExMask .tan).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem pfExM_cases (fn : PiFn) : pfExM fn = 64 ∨ pfExM fn = 32 := by
  cases fn <;> simp [pfExM]

/-- **The exact test**: `128a` is an integer `L`, `0` modulo `pfExM fn`. -/
private theorem pfExactF_iff (fn : PiFn) {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) :
    pfExactF fn a = true ↔ ∃ L : ℤ, 128 * F32.val a = L ∧ L % (pfExM fn : ℤ) = 0 := by
  obtain ⟨K, hK0, hidx, hft, htv, hT⟩ := pfRed_spec ha h0 h24
  have hm := pfExM_cases fn
  have hiw : ∀ i : BitVec 32, (i.setWidth 64 = 0#64 ↔ i = 0#32) := fun i => by
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := i.isLt; omega)] at this
      exact this
    · intro h; rw [h]; rfl
  have hz : ∀ i : BitVec 32, (i = 0#32 ↔ i.toNat = 0) := fun i =>
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have hz64 : ∀ i : BitVec 64, (i = 0#64 ↔ i.toNat = 0) := fun i =>
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have hwt : ExecFloat.Binary.toNatBits (pfRed a).1 < 2 ^ 64 :=
    (ExecFloat.Binary.toModel (pfRed a).1).toNatBits_lt_two_pow
  have hm63 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pfRed a).1) &&& m63).toNat =
      ExecFloat.Binary.toNatBits (pfRed a).1 % 2 ^ 63 := by
    rw [BitVec.toNat_and, show m63.toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwt]
  unfold pfExactF
  rw [beq_iff_eq, BitVec.or_eq_zero_iff, hiw, hz, hz64, hm63, pfExMask_toNat]
  constructor
  · rintro ⟨ht0, hi0⟩
    have hv0 := (F64.val_word_sign _ hft).2.2.2 ht0
    refine ⟨K, by linarith, ?_⟩
    rcases hm with e | e <;> rw [e] at hi0 ⊢ <;> omega
  · rintro ⟨L, hL, hLm⟩
    have hKL := red_exact hL hT
    subst hKL
    have hv0 : val (pfRed a).1 = 0 := by rw [htv, hL]; ring
    refine ⟨?_, ?_⟩
    · rcases eq_zero_word hft hv0 with e | e <;> rw [e]
      · rfl
      · rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change (2 : ℕ) ^ 63 < 2 ^ 64; norm_num)]
        norm_num
    · rcases hm with e | e <;> rw [e] at hLm ⊢ <;> omega

/-! ## The branches -/

private theorem pfInF_nan (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (pfInF W fn ex x).1 = true ∧
      ExecFloat.Binary.isNaN (pfInF W fn ex x).2.1 = true := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have hlt : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := by
    rw [word_and_abs _ hw, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]; omega
  unfold pfInF
  simp only [hlt, ite_false]
  decide

/-- From `2^24` on, both ends are the faithful program's result. -/
private theorem pfInF_big (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (hs : ¬ |F32.val x| < 2 ^ 24) :
    pfInF W fn ex x = (pfF W fn [] x, pfF W fn [] x, ()) := by
  obtain ⟨hf, hv⟩ := h24_decodes
  have hlt : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) hf, F32.val_abs hx, hv]; push_cast; exact hs
  rw [pfF_big W fn [] hx hs]
  unfold pfInF
  simp only [word_lt_fin hx, hlt, ite_true, ite_false]

private theorem pfInF_small (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24) :
    pfInF W fn ex x = pfInSmallF W fn ex x := by
  obtain ⟨hf, hv⟩ := h24_decodes
  have hlt : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) hf, F32.val_abs hx, hv]; push_cast; exact hs
  unfold pfInF
  simp only [word_lt_fin hx, hlt, ite_true]

/-- At an exact point, both ends are the faithful program's result. -/
private theorem pfInMainF_exact (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32))
    {x : Binary32} (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24)
    (he : pfExactF fn (ExecFloat.Binary.abs x) = true) :
    pfInMainF W fn ex x = (pfF W fn [] x, pfF W fn [] x, ()) := by
  rw [pfF_main W fn [] hx hs]
  unfold pfInMainF
  simp only [he, ite_true, ax_eq]

private theorem pfInMainF_tail (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32))
    {x : Binary32} (he : pfExactF fn (ExecFloat.Binary.abs x) = false) :
    pfInMainF W fn ex x = absTailF fn.odd ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
      (pfSVF W fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ExecFloat.Binary.abs x)) := by
  unfold pfInMainF
  simp only [he, Bool.false_eq_true, ite_false]

/-- The tiny test of `cospi` on words: `|x| < 2^-14`. -/
private theorem pi_tiny_test {x : Binary32} (hx : F32.Fin32 x) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x38800000#32).toNat ↔
      |F32.val x| < 1 / 16384 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨htf, htv⟩ := F32.of_decodes (w := 0x38800000) (q := 1 / 16384) (by decide +kernel)
  have fa := F32.abs_fin hx
  have va := F32.val_abs hx
  have hwa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.toNatBits_abs32 x
  have hw31 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 2 ^ 31 := by
    rw [hwa]; exact Nat.mod_lt _ (by norm_num)
  have e1 := F32.val_eq_wordVal fa hw31
  have e2 := F32.val_eq_wordVal htf (by rw [word32_lit _ (by norm_num)]; norm_num)
  rw [word32_lit _ (by norm_num), htv] at e2
  rw [word_and_abs _ hw, show (0x38800000#32).toNat = 0x38800000 from rfl, ← va, e1, hwa]
  push_cast at e2
  constructor
  · intro h; rw [e2]; exact F32.wordVal_lt h
  · intro h
    by_contra h'
    have := F32.wordVal_le (not_lt.1 h')
    rw [← e2] at this
    linarith

/-! ## The values at the exact points -/

private theorem tan_quarter (q : ℤ) : Real.tan (Real.pi / 4 + q * Real.pi) = 1 := by
  rw [Real.tan_add_int_mul_pi, Real.tan_pi_div_four]

private theorem tan_mquarter (q : ℤ) : Real.tan (-(Real.pi / 4) + q * Real.pi) = -1 := by
  rw [Real.tan_add_int_mul_pi, Real.tan_neg, Real.tan_pi_div_four]

/-- **At an exact point off the zeros and poles** the function is `±1`, the word `pfExact` lists. -/
private theorem pifR_exact {fn : PiFn} {L : ℤ} (hm : L % (pfExM fn : ℤ) = 0)
    (hns : ¬ pifSpecial fn (L / 128)) :
    ∃ w : ℕ, (fn, (L % 256).toNat, w) ∈ pfExact ∧ F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = pifR fn (L / 128) := by
  obtain ⟨p1, v1⟩ := one_decodes
  obtain ⟨m1, w1⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
  push_cast at v1 w1
  set q := L / 256 with hq
  have hLq : (L : ℝ) = ((L % 256 : ℤ) : ℝ) + 256 * q := by
    have h : L = L % 256 + 256 * q := by omega
    exact_mod_cast h
  cases fn with
  | sin =>
    have hm' : L % 64 = 0 := by simpa [pfExM] using hm
    have hj : L % 256 = 0 ∨ L % 256 = 64 ∨ L % 256 = 128 ∨ L % 256 = 192 := by omega
    rcases hj with hj | hj | hj | hj <;> rw [hj] at hLq
    · exact absurd ⟨2 * q, by rw [hLq]; push_cast; ring⟩ hns
    · refine ⟨0x3f800000, by rw [hj]; simp [pfExact], p1, ?_⟩
      rw [v1]; show _ = Real.sin _
      rw [hLq, show Real.pi * ((((64 : ℤ) : ℝ) + 256 * q) / 128) = Real.pi / 2 + q * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    · exact absurd ⟨2 * q + 1, by rw [hLq]; push_cast; ring⟩ hns
    · refine ⟨0xbf800000, by rw [hj]; simp [pfExact], m1, ?_⟩
      rw [w1]; show _ = Real.sin _
      rw [hLq, show Real.pi * ((((192 : ℤ) : ℝ) + 256 * q) / 128) =
        Real.pi / 2 + Real.pi + q * (2 * Real.pi) by push_cast; ring, Real.sin_add_int_mul_two_pi,
        Real.sin_add_pi, Real.sin_pi_div_two]
  | cos =>
    have hm' : L % 64 = 0 := by simpa [pfExM] using hm
    have hj : L % 256 = 0 ∨ L % 256 = 64 ∨ L % 256 = 128 ∨ L % 256 = 192 := by omega
    rcases hj with hj | hj | hj | hj <;> rw [hj] at hLq
    · refine ⟨0x3f800000, by rw [hj]; simp [pfExact], p1, ?_⟩
      rw [v1]; show _ = Real.cos _
      rw [hLq, show Real.pi * ((((0 : ℤ) : ℝ) + 256 * q) / 128) = 0 + q * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    · exact absurd ⟨2 * q, by rw [hLq]; push_cast; ring⟩ hns
    · refine ⟨0xbf800000, by rw [hj]; simp [pfExact], m1, ?_⟩
      rw [w1]; show _ = Real.cos _
      rw [hLq, show Real.pi * ((((128 : ℤ) : ℝ) + 256 * q) / 128) = Real.pi + q * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    · exact absurd ⟨2 * q + 1, by rw [hLq]; push_cast; ring⟩ hns
  | tan =>
    have hm' : L % 32 = 0 := by simpa [pfExM] using hm
    have hj : L % 256 = 0 ∨ L % 256 = 32 ∨ L % 256 = 64 ∨ L % 256 = 96 ∨ L % 256 = 128 ∨
        L % 256 = 160 ∨ L % 256 = 192 ∨ L % 256 = 224 := by omega
    rcases hj with hj | hj | hj | hj | hj | hj | hj | hj <;> rw [hj] at hLq
    · exact absurd ⟨4 * q, by rw [hLq]; push_cast; ring⟩ hns
    · refine ⟨0x3f800000, by rw [hj]; simp [pfExact], p1, ?_⟩
      rw [v1]; show _ = Real.tan _
      rw [hLq, show Real.pi * ((((32 : ℤ) : ℝ) + 256 * q) / 128) =
        Real.pi / 4 + ((2 * q : ℤ) : ℝ) * Real.pi by push_cast; ring, tan_quarter]
    · exact absurd ⟨4 * q + 1, by rw [hLq]; push_cast; ring⟩ hns
    · refine ⟨0xbf800000, by rw [hj]; simp [pfExact], m1, ?_⟩
      rw [w1]; show _ = Real.tan _
      rw [hLq, show Real.pi * ((((96 : ℤ) : ℝ) + 256 * q) / 128) =
        -(Real.pi / 4) + ((2 * q + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring, tan_mquarter]
    · exact absurd ⟨4 * q + 2, by rw [hLq]; push_cast; ring⟩ hns
    · refine ⟨0x3f800000, by rw [hj]; simp [pfExact], p1, ?_⟩
      rw [v1]; show _ = Real.tan _
      rw [hLq, show Real.pi * ((((160 : ℤ) : ℝ) + 256 * q) / 128) =
        Real.pi / 4 + ((2 * q + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring, tan_quarter]
    · exact absurd ⟨4 * q + 3, by rw [hLq]; push_cast; ring⟩ hns
    · refine ⟨0xbf800000, by rw [hj]; simp [pfExact], m1, ?_⟩
      rw [w1]; show _ = Real.tan _
      rw [hLq, show Real.pi * ((((224 : ℤ) : ℝ) + 256 * q) / 128) =
        -(Real.pi / 4) + ((2 * q + 2 : ℤ) : ℝ) * Real.pi by push_cast; ring, tan_mquarter]

private theorem pifR_even {fn : PiFn} (hc : fn = .cos) (A : ℝ) : pifR fn (-A) = pifR fn A := by
  subst hc; show Real.cos _ = Real.cos _; rw [mul_neg, Real.cos_neg]

/-- **The faithful program at an exact point off the zeros and poles** gives `f(x)` itself. -/
private theorem pfF_exact_val {P : CRTab} {W : CRWords} {fn : PiFn} {p : Option ℤ}
    (h : PfOK P W fn [] p) {x : Binary32} (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24) {L : ℤ}
    (hL : 128 * F32.val (ExecFloat.Binary.abs x) = L) (hm : L % (pfExM fn : ℤ) = 0)
    (hns : ¬ pifSpecial fn (F32.val x)) :
    F32.Fin32 (pfF W fn [] x) ∧ F32.val (pfF W fn [] x) = pifR fn (F32.val x) := by
  rw [pfF_main W fn [] hx hs]
  obtain ⟨haf, -, hav, ha0, ha24⟩ := abs_facts hx hs
  set a := ExecFloat.Binary.abs x
  have hnsa : ¬ pifSpecial fn (F32.val a) := hav ▸ pifSpecial_abs hns
  have hA : F32.val a = L / 128 := by rw [← hL]; ring
  rw [hA] at hnsa
  obtain ⟨w, hmem, hwf, hwv⟩ := pifR_exact hm hnsa
  obtain ⟨K, -, hidx, hft, htv, hT⟩ := pfRed_spec haf ha0 ha24
  have hKL := red_exact hL hT
  subst hKL
  have hd : ExecFloat.Binary.toNatBits
      (pfPos W fn [] (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) = w :=
    pfPos_exact h.sn h.cs h.zero hmem hft (by rw [htv, hL]; ring) hidx
  set d := pfPos W fn [] (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a
  have hdw : d = ExecFloat.Binary.ofNatBits w := by rw [← hd, ExecFloat.Binary.ofNatBits_toNatBits]
  have hdf : F32.Fin32 d := hdw ▸ hwf
  have hdv : F32.val d = pifR fn (F32.val a) := by rw [hdw, hwv, hA]
  by_cases hc : fn = .cos
  · subst hc
    refine ⟨hdf, ?_⟩
    change F32.val d = _
    rw [hdv, hav]; rcases abs_choice (F32.val x) with e | e <;> rw [e]
    exact pifR_even rfl _
  · rw [pfSign_eq hc]
    rcases sign_facts hx with ⟨hb, hax, -, -⟩ | ⟨hb, hax, -, -⟩
    · simp only [hb, ↓reduceIte]
      refine ⟨hdf, ?_⟩
      rw [hdv, ← hax]
    · have hb' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by omega
      simp only [hb', ↓reduceIte]
      refine ⟨F32.neg_fin hdf, ?_⟩
      have : F32.val x = -F32.val a := by
        conv_lhs => rw [hax]
        exact F32.val_neg haf
      rw [F32.val_neg hdf, hdv, this, pifR_neg hc]

/-! ## The tail -/

private theorem pifR_ne_zero {fn : PiFn} {A : ℝ} (hns : ¬ pifSpecial fn A) : pifR fn A ≠ 0 := by
  cases fn with
  | sin => exact sin_pi_ne_zero (fun n h => hns ⟨n, h⟩)
  | cos => exact cos_pi_ne_zero (fun n h => hns ⟨n, h⟩)
  | tan =>
    show Real.tan _ ≠ 0
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero (sin_pi_ne_zero (fun n h => hns ⟨2 * n, by rw [h]; push_cast; ring⟩))
      (cos_pi_ne_zero (fun n h => hns ⟨2 * n + 1, by rw [h]; push_cast; ring⟩))

private theorem pifR_parity (fn : PiFn) (t : ℝ) :
    pifR fn (-t) = if fn.odd then -pifR fn t else pifR fn t := by
  cases fn
  · exact pifR_neg (by decide) t
  · exact pifR_even rfl t
  · exact pifR_neg (by decide) t

/-- An exact point of the axioms is an exact point of the program. -/
private theorem exactPt_of {fn : PiFn} {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) (h : pifExactPt fn (F32.val a)) : pfExactF fn a = true := by
  rw [pfExactF_iff fn ha h0 h24]
  cases fn with
  | tan => obtain ⟨n, hn⟩ := h; exact ⟨32 * n, by push_cast; linarith, by simp [pfExM]⟩
  | sin => obtain ⟨n, hn⟩ := h; exact ⟨64 * n, by push_cast; linarith, by simp [pfExM]⟩
  | cos => obtain ⟨n, hn⟩ := h; exact ⟨64 * n, by push_cast; linarith, by simp [pfExM]⟩

private theorem exactPt_abs {fn : PiFn} {A : ℝ} (h : pifExactPt fn A) : pifExactPt fn |A| := by
  cases fn with
  | tan =>
    obtain ⟨n, hn⟩ := h
    exact ⟨|n|, by rw [Int.cast_abs, ← hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]⟩
  | sin =>
    obtain ⟨n, hn⟩ := h
    exact ⟨|n|, by rw [Int.cast_abs, ← hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
  | cos =>
    obtain ⟨n, hn⟩ := h
    exact ⟨|n|, by rw [Int.cast_abs, ← hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]⟩

/-- A zero or pole is an exact point of the axioms. -/
private theorem exactPt_of_special {fn : PiFn} {A : ℝ} (h : pifSpecial fn A) : pifExactPt fn A := by
  cases fn with
  | sin => obtain ⟨n, hn⟩ := h; exact ⟨2 * n, by rw [hn]; push_cast; ring⟩
  | cos => obtain ⟨n, hn⟩ := h; exact ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩
  | tan => obtain ⟨n, hn⟩ := h; exact ⟨2 * n, by push_cast; linarith⟩

/-- Off the exact points `|f| ≥ 2^-148`, and the kernel's bound is at most `|f|/2`. -/
private theorem pifB_half (fn : PiFn) {A : ℝ} (hg : F32.OnGrid A) (h0 : 0 ≤ A) (hn : ∀ n : ℤ, 2 * A ≠ n) :
    1 / 2 ^ 148 ≤ |pifR fn A| ∧ pifB fn A ≤ |pifR fn A| / 2 := by
  have hSC := sincos_pi_lower hg hn
  have hC := cos_pi_lower hg h0 hn
  have hS1 := Real.abs_sin_le_one (Real.pi * A)
  have hC1 := Real.abs_cos_le_one (Real.pi * A)
  have hS : 1 / 2 ^ 148 ≤ |Real.sin (Real.pi * A)| := by
    nlinarith [abs_nonneg (Real.sin (Real.pi * A)), abs_nonneg (Real.cos (Real.pi * A))]
  cases fn with
  | sin =>
    show 1 / 2 ^ 148 ≤ |Real.sin _| ∧ 25 / 2 ^ 54 * |Real.sin _| + 1 / 2 ^ 190 ≤ |Real.sin _| / 2
    exact ⟨hS, by linarith only [hS]⟩
  | cos =>
    show 1 / 2 ^ 148 ≤ |Real.cos _| ∧ 25 / 2 ^ 54 * |Real.cos _| + 1 / 2 ^ 190 ≤ |Real.cos _| / 2
    exact ⟨le_trans (by norm_num) hC, by linarith only [hC]⟩
  | tan =>
    obtain ⟨hrel, hT⟩ := bnd_tan_rel (Real.tan_eq_sin_div_cos _) hSC hC hC1
    refine ⟨hT, ?_⟩
    show 1 / 2 ^ 48 * |Real.tan (Real.pi * A)| +
      2 * (1 / 2 ^ 190 * (1 + |Real.tan (Real.pi * A)|) / |Real.cos (Real.pi * A)|) ≤
        |Real.tan (Real.pi * A)| / 2
    linarith only [hrel, hT]

/-- The kernel's value on `|x|`, signed for `x`, and its rounding. -/
private theorem pfSV_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn) {x : Binary32}
    (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24) (hns : ¬ pifSpecial fn (F32.val x)) :
    Fin64 (pfSVF W fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ExecFloat.Binary.abs x)) ∧
      |val (pfSVF W fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ExecFloat.Binary.abs x)) -
        pifR fn (F32.val x)| ≤ pifB fn |F32.val x| ∧
      |val (pfSVF W fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ExecFloat.Binary.abs x))| ≤
        2 ^ (127 : ℤ) := by
  obtain ⟨haf, -, hav, ha0, ha24⟩ := abs_facts hx hs
  set a := ExecFloat.Binary.abs x
  have hnsa : ¬ pifSpecial fn (F32.val a) := hav ▸ pifSpecial_abs hns
  obtain ⟨hvf, hvb, -, -, hv2⟩ := pfKer_spec hI fn haf ha0 ha24 hnsa
  rw [← hav]
  have hw := F32.bits32_lt x
  by_cases hc : fn = .cos
  · subst hc
    have e : pifR .cos (F32.val x) = pifR .cos (F32.val a) := by
      rw [hav]; rcases abs_choice (F32.val x) with e | e <;> rw [e]
      exact (pifR_even rfl _).symm
    rw [e]; exact ⟨hvf, hvb, hv2⟩
  · have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32).toNat ↔
        ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]; rfl
    rw [pfSVF_odd hc, if_congr e rfl rfl]
    rcases sign_facts hx with ⟨hb, hax, -, -⟩ | ⟨hb, hax, -, -⟩
    · simp only [hb, ↓reduceIte]
      have hax' : a = x := hax
      rw [hax']
      rw [hax'] at hvf hvb hv2
      exact ⟨hvf, hvb, hv2⟩
    · have hb' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by omega
      simp only [hb', ↓reduceIte]
      have e : F32.val x = -F32.val a := by
        conv_lhs => rw [hax]
        exact F32.val_neg haf
      rw [F64.val_neg hvf, e, pifR_neg hc, abs_neg]
      refine ⟨F64.neg_fin hvf, ?_, hv2⟩
      rw [neg_sub_neg, abs_sub_comm]
      exact hvb

/-- **The ends from the kernel** off the exact points. -/
private theorem pfIn_tail {P : CRTab} {W : CRWords} {fn : PiFn} {ex : List (BitVec 32 × BitVec 32)}
    {hard : List (ℕ × ℕ × ℕ)} (hI : CRInst P W) (htmd : PifInTMD fn hard)
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (hhard : inHardOK fn.odd (pfInF W fn ex) hard = true) {x : Binary32} (hx : F32.Fin32 x)
    (hs : |F32.val x| < 2 ^ 24)
    (hS : pfInF W fn ex x = absTailF fn.odd ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
      (pfSVF W fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ExecFloat.Binary.abs x)))
    (hne : pfExactF fn (ExecFloat.Binary.abs x) = false)
    (hcos : fn = .cos → 1 / 16384 ≤ |F32.val x|) :
    F32.EnclX (pfInF W fn ex x).1 (pfInF W fn ex x).2.1 (pifR fn (F32.val x)) := by
  obtain ⟨haf, -, hav, ha0, ha24⟩ := abs_facts hx hs
  set a := ExecFloat.Binary.abs x
  have hnx : ¬ pifExactPt fn (F32.val a) := fun h => by
    rw [exactPt_of haf ha0 ha24 h] at hne; exact absurd hne (by decide)
  have hns : ¬ pifSpecial fn (F32.val x) := fun h =>
    hnx (by rw [hav]; exact exactPt_abs (exactPt_of_special h))
  have hpos : 0 < F32.val a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · have : pifExactPt fn 0 := by cases fn <;> exact ⟨0, by simp⟩
      exact absurd (h ▸ this) hnx
  have hT0 := htmd a haf hpos ha24 hnx (fun hc => hav ▸ hcos hc)
  have hT : match hard.lookup (ExecFloat.Binary.toNatBits a) with
      | some (l, h) => F32.Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h)
          (pifR fn (F32.val a)) ∧
          (l ≠ h → ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ pifR fn (F32.val a))
      | none => ∀ y : Binary32, F32.Fin32 y →
          pifB fn |F32.val a| < |F32.val y - pifR fn (F32.val a)| := by
    rw [abs_of_nonneg ha0]; exact hT0
  refine absTail_enclX (B := fun t => pifB fn |t|) (pifR_parity fn)
    (fun t => by simp only [abs_neg]) hx hS hT (fun _ => ?_) hw hex hhard
  obtain ⟨kf, kb, k2⟩ := pfSV_spec hI fn hx hs hns
  obtain ⟨rf, rv⟩ := rnd_spec kf k2
  refine ⟨kf, rf, rv, kb, .inr ?_⟩
  -- `|f(x)| ≥ 2^-148` and the kernel within `|f(x)|/2`: `|v| > 2^-150`
  have hn2 : ∀ n : ℤ, 2 * F32.val a ≠ n := fun n h => hnx (by
    cases fn
    · exact ⟨n, h⟩
    · exact ⟨n, h⟩
    · exact ⟨2 * n, by push_cast; linarith⟩)
  obtain ⟨hlo, hhalf⟩ := pifB_half fn (F32.onGrid_val haf) ha0 hn2
  have hFa : |pifR fn (F32.val x)| = |pifR fn (F32.val a)| := by
    rw [hav]; rcases abs_choice (F32.val x) with e | e <;> rw [e]
    rw [pifR_parity]; split <;> simp only [abs_neg]
  rw [← hav] at kb
  rw [rv]
  apply F32.rn_ne_zero
  have h150 : (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 := by norm_num
  rw [h150]
  have := abs_sub_abs_le_abs_sub (pifR fn (F32.val x))
    (val (pfSVF W fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) a))
  rw [abs_sub_comm] at this
  linarith only [this, kb, hhalf, hlo, hFa]

/-! ## The promise -/

/-- The hypotheses the interval versions rest on. -/
structure PfInOK (P : CRTab) (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32))
    (hard : List (ℕ × ℕ × ℕ)) : Prop where
  ok : PfOK P W fn [] (some 0)
  tmd : PifInTMD fn hard
  words : hardWords hard = true
  exOK : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true
  hard : inHardOK fn.odd (pfInF W fn ex) hard = true

/-- At the zeros and poles both ends are the faithful program's result. -/
private theorem pfInF_special (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (hsp : pifSpecial fn (F32.val x)) :
    pfInF W fn ex x = (pfF W fn [] x, pfF W fn [] x, ()) := by
  by_cases hs : |F32.val x| < 2 ^ 24
  · obtain ⟨haf, -, hav, ha0, ha24⟩ := abs_facts hx hs
    have he : pfExactF fn (ExecFloat.Binary.abs x) = true :=
      exactPt_of haf ha0 ha24 (by rw [hav]; exact exactPt_abs (exactPt_of_special hsp))
    rw [pfInF_small W fn ex hx hs, ← pfInMainF_exact W fn ex hx hs he]
    cases fn
    · rfl
    · -- a half-integer is no tiny input
      obtain ⟨n, hn⟩ := hsp
      have hb : 1 / 2 ≤ |F32.val x| := by
        rw [hn]
        rcases le_or_gt 0 n with h0 | h0
        · have : (0 : ℝ) ≤ n := by exact_mod_cast h0
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          rw [abs_of_neg (by linarith)]; linarith
      have ht : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x38800000#32).toNat := fun h => by
        have := (pi_tiny_test hx).1 h; linarith
      simp only [pfInSmallF, ht, ite_false]
    · rfl
  · exact pfInF_big W fn ex hx hs

/-- **The strict enclosure off the zeros and poles.** -/
private theorem pfInF_enclX {P : CRTab} {W : CRWords} {fn : PiFn} {ex : List (BitVec 32 × BitVec 32)}
    {hard : List (ℕ × ℕ × ℕ)} (h : PfInOK P W fn ex hard) {x : Binary32} (hx : F32.Fin32 x)
    (hns : ¬ pifSpecial fn (F32.val x)) :
    F32.EnclX (pfInF W fn ex x).1 (pfInF W fn ex x).2.1 (pifR fn (F32.val x)) := by
  -- both ends the faithful program's result, which is `f(x)`
  have hpt : ∀ r : Binary32, pfInF W fn ex x = (r, r, ()) → F32.Fin32 r →
      F32.val r = pifR fn (F32.val x) → F32.EnclX (pfInF W fn ex x).1 (pfInF W fn ex x).2.1
        (pifR fn (F32.val x)) := fun r e hr hv => by
    rw [e, ← hv]; exact F32.enclX_self hr
  by_cases hs : |F32.val x| < 2 ^ 24
  · obtain ⟨haf, -, hav, ha0, ha24⟩ := abs_facts hx hs
    have hmain : ¬ (fn = .cos ∧ |F32.val x| < 1 / 16384) →
        pfInF W fn ex x = pfInMainF W fn ex x := fun hnt => by
      rw [pfInF_small W fn ex hx hs]
      cases fn
      · rfl
      · have ht : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
            (0x38800000#32).toNat := fun h' => hnt ⟨rfl, (pi_tiny_test hx).1 h'⟩
        simp only [pfInSmallF, ht, ite_false]
      · rfl
    by_cases hnt : fn = .cos ∧ |F32.val x| < 1 / 16384
    · obtain ⟨hc, ht⟩ := hnt
      subst hc
      have ht' := (pi_tiny_test hx).2 ht
      rw [pfInF_small W .cos ex hx hs]
      simp only [pfInSmallF, ht', ite_true]
      have hpi := Real.pi_gt_three
      have hpi4 := Real.pi_lt_four
      refine cosTiny_enclX_at hx ?_ ?_
      · rw [abs_mul, abs_of_pos Real.pi_pos]
        have := abs_nonneg (F32.val x)
        nlinarith
      · rw [mul_eq_zero]; exact ⟨fun e => .inr e, fun e => e.resolve_left Real.pi_ne_zero⟩
    rw [hmain hnt]
    cases he : pfExactF fn (ExecFloat.Binary.abs x)
    · rw [← hmain hnt]
      refine pfIn_tail h.ok.inst h.tmd h.words h.exOK h.hard hx hs ?_ he
        (fun hc => le_of_not_gt fun h' => hnt ⟨hc, h'⟩)
      rw [hmain hnt, pfInMainF_tail W fn ex he]
    · obtain ⟨L, hL, hm⟩ := (pfExactF_iff fn haf ha0 ha24).1 he
      obtain ⟨hr, hv⟩ := pfF_exact_val h.ok hx hs hL hm hns
      rw [← hmain hnt]
      exact hpt _ (by rw [hmain hnt, pfInMainF_exact W fn ex hx hs he]) hr hv
  · rw [pfInF_big W fn ex hx hs, pfF_big W fn [] hx hs]
    obtain ⟨m, hm⟩ := big_even hx hs
    cases fn with
    | sin => exact absurd ⟨2 * m, by rw [hm]; push_cast; ring⟩ hns
    | tan => exact absurd ⟨4 * m, by rw [hm]; push_cast; ring⟩ hns
    | cos =>
      obtain ⟨hf, hv⟩ := one_decodes
      push_cast at hv
      have := F32.enclX_self hf
      rw [hv] at this
      have hF : pifR .cos (F32.val x) = 1 := by
        change Real.cos _ = 1; rw [hm]; exact cos_pi_even m
      rw [hF]; exact this

/-- **The promise of the binary32 interval `sinpi`, `cospi`, `tanpi`** (`PiSpec32In`). -/
theorem pfInFn_spec {P : CRTab} {W : CRWords} {fn : PiFn} {ex : List (BitVec 32 × BitVec 32)}
    {hard : List (ℕ × ℕ × ℕ)} {H : ExHash} (h : PfInOK P W fn ex hard) (name : String) :
    PiSpec32In fn (pfInFn W fn ex name H).run := by
  have hrun : ∀ x, (pfInFn W fn ex name H).run x = ((pfInF W fn ex x).1, (pfInF W fn ex x).2.1) :=
    pfInFn_run W fn ex name H
  have hnan : ∀ x : Binary32, ¬ F32.Fin32 x →
      ExecFloat.Binary.isNaN ((pfInFn W fn ex name H).run x).1 = true ∧
        ExecFloat.Binary.isNaN ((pfInFn W fn ex name H).run x).2 = true := fun x hx => by
    rw [hrun]; exact pfInF_nan W fn ex hx
  have hsp : ∀ x : Binary32, F32.Fin32 x → pifSpecial fn (F32.val x) →
      ((pfInFn W fn ex name H).run x).1 = pfF W fn [] x ∧
        ((pfInFn W fn ex name H).run x).2 = pfF W fn [] x := fun x hx hs => by
    rw [hrun, pfInF_special W fn ex hx hs]; exact ⟨rfl, rfl⟩
  have hen : ∀ x : Binary32, F32.Fin32 x → ¬ pifSpecial fn (F32.val x) →
      F32.EnclX ((pfInFn W fn ex name H).run x).1 ((pfInFn W fn ex name H).run x).2
        (pifR fn (F32.val x)) := fun x hx hns => by
    rw [hrun]; exact pfInF_enclX h hx hns
  cases fn with
  | sin =>
    refine ⟨fun x hx hn => hen x hx (fun ⟨m, hm⟩ => hn m hm), fun x hx n hn => ?_, hnan⟩
    obtain ⟨e1, e2⟩ := hsp x hx ⟨n, hn⟩
    rw [e1, e2]; have := pfF_sin_int h.ok hx hn; exact ⟨this, this⟩
  | cos =>
    refine ⟨fun x hx hn => hen x hx (fun ⟨m, hm⟩ => hn m hm), fun x hx n hn => ?_, hnan⟩
    obtain ⟨e1, e2⟩ := hsp x hx ⟨n, hn⟩
    rw [e1, e2]; have := pfF_cos_half h.ok hx hn; exact ⟨this, this⟩
  | tan =>
    refine ⟨fun x hx hn => hen x hx (fun ⟨m, hm⟩ => hn m hm), fun x hx n hn => ?_,
      fun x hx n hn => ?_, hnan⟩
    · obtain ⟨e1, e2⟩ := hsp x hx ⟨2 * n, by rw [hn]; push_cast; ring⟩
      rw [e1, e2]; have := pfF_tan_int h.ok hx hn; exact ⟨this, this⟩
    · obtain ⟨e1, e2⟩ := hsp x hx ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩
      rw [e1, e2]; have := pfF_tan_half h.ok hx hn; exact ⟨this, this⟩

end Mathri.Pi
