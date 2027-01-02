/-
`sindf_in`, `cosdf_in` and `tandf_in` meet `DegSpec32In` (`dgInFn_spec`).

* Off the rational points the ends come from the kernel (`F32.absTail_enclX`, and `F32.tail_enclX` from
  `2^39` on, where no exception is listed): its value is within `difB` of `f(x)` (`dgKer_spec`), and
  the strict axiom either lists the ends or leaves no binary32 within `difB` of `f(x)`.
* At the rational points, which the numerator of the reduction tells (`dgExactF_iff`), both ends are
  the result of the faithful program `dgF W fn []`: the zeros and poles, `±1` (`Mathri.Pi.pfExact`),
  and `±1/2`, checked by evaluation (`dgHalfOK`).
* `cosd` below `2^-7`: `[1⁻, 1]`, as `cosf` (`Mathri.Cos.cosTiny_enclX_at`, at `t = πx/180`).
* `sind` and `tand` at `0 < |x| < 29·2^-149`, where the value lies strictly between 0 and `2^-149`:
  these two, with the sign of `x` (`dgTiny_enclX`). From there on `|f(x)| > 2^-150`, and the kernel's
  value rounds to no zero.
-/
module

public import Mathri.Special.Deg.F32.IN.Fn
public import Mathri.Special.Deg.F32.IN.TMD
public import Mathri.Special.Deg.F32.Spec
public import Mathri.F32.InShellSpec
public import Mathri.Pi.F32.IN.Spec
import Mathri.IR.ExHashNodup
import Mathri.Cos.F32.IN.Spec
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Deg

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.F64 Mathri.TMD FloatLib.Floats
open Mathri.F32 (word_lt_fin m63 word_and_abs hardWords inHardOK absTailF absExF absTail_enclX exWordF exNone
  exWordF_look)
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-! ## The half points -/

/-- The words of the positive path where `f = ±1/2`: the function, the sign of `y = ±15`, the table
entry and the word. -/
def dgHalves : List (PiFn × Bool × Nat × Nat) :=
  [(.sin, false, 21, 0x3f000000), (.sin, true, 107, 0x3f000000),
    (.sin, false, 149, 0xbf000000), (.sin, true, 235, 0xbf000000),
    (.cos, true, 43, 0x3f000000), (.cos, false, 85, 0xbf000000),
    (.cos, true, 171, 0xbf000000), (.cos, false, 213, 0x3f000000)]

/-- The word of `±15`. -/
def y15 (s : Bool) : Nat := if s then 0xc02e000000000000 else 0x402e000000000000

/-- The positive path on the entries of `dgHalves`, by evaluation. -/
def dgHalfOK (W : CRWords) : Bool :=
  dgHalves.all fun e =>
    ExecFloat.Binary.toNatBits (rndF (pfVal W e.1
      (ExecFloat.Binary.ofNatBits (y15 e.2.1) / ExecFloat.Binary.ofNatBits w45)
      (BitVec.ofNat 32 e.2.2.1))) == e.2.2.2

private theorem y15_decodes : ∀ s, Fin64 (ExecFloat.Binary.ofNatBits (y15 s) : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits (y15 s) : Binary64) = ((if s then -15 else 15 : ℚ) : ℝ) := by
  intro s; cases s
  · exact of_decodes (by decide +kernel)
  · exact of_decodes (by decide +kernel)

private theorem y15_word (s : Bool) :
    BitVec.ofNat 64 (y15 s) = if s then wm15 else w15 := by cases s <;> rfl

/-- A binary64 of a known nonzero value, by its word. -/
private theorem eq_of_val64 {x y : Binary64} (hv : val x = val y) (h0 : val y ≠ 0) : x = y := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel y) hv (fun h => h0 (by rw [← hv]; exact h))
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits y]
  congr 1
  show (ExecFloat.Binary.toModel x).bits.toNat = (ExecFloat.Binary.toModel y).bits.toNat
  rw [this]

/-! ## The exact points -/

/-- What `dgExactF` finds: a table entry of `pfExMask` met exactly, or a half point. -/
def ExactAt (fn : PiFn) (y : Binary64) (i : ℕ) : Prop :=
  (val y = 0 ∧ i % pfExM fn = 0) ∨
    ∃ s w, y = ExecFloat.Binary.ofNatBits (y15 s) ∧ (fn, s, i % 256, w) ∈ dgHalves

private theorem and127 (i : BitVec 32) : (i &&& 127#32).toNat = i.toNat % 128 := by
  rw [BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem and_mask (fn : PiFn) (i : BitVec 32) :
    (i &&& pfExMask fn).toNat = i.toNat % pfExM fn := by
  cases fn
  · rw [BitVec.toNat_and, show (pfExMask .sin).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  · rw [BitVec.toNat_and, show (pfExMask .cos).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  · rw [BitVec.toNat_and, show (pfExMask .tan).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem zero_test {y : Binary64} (hy : Fin64 y) (fn : PiFn) (i : BitVec 32) :
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& m63) |||
      (i &&& pfExMask fn).setWidth 64) == 0#64) = true ↔ val y = 0 ∧ i.toNat % pfExM fn = 0 := by
  have hwt : ExecFloat.Binary.toNatBits y < 2 ^ 64 := (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow
  have hiw : ∀ i : BitVec 32, (i.setWidth 64 = 0#64 ↔ i.toNat = 0) := fun i => by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := i.isLt; omega)] at this
      exact this
    · intro h; rw [BitVec.eq_of_toNat_eq (y := 0#32) h]; rfl
  have hz64 : ∀ i : BitVec 64, (i = 0#64 ↔ i.toNat = 0) := fun i =>
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have hm63 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& m63).toNat =
      ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    rw [BitVec.toNat_and, show m63.toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwt]
  rw [beq_iff_eq, BitVec.or_eq_zero_iff, hiw, hz64, hm63, and_mask]
  obtain ⟨-, -, s3, s4⟩ := F64.val_word_sign y hy
  refine and_congr ⟨s4, fun h => ?_⟩ Iff.rfl
  by_contra h'; exact s3 h' h

/-- **The exact test** on the numerator and the index. -/
private theorem dgExactW_iff {y : Binary64} (hy : Fin64 y) (fn : PiFn) (i : BitVec 32) :
    dgExactW fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) i = true ↔ ExactAt fn y i.toNat := by
  have hwt : ExecFloat.Binary.toNatBits y < 2 ^ 64 := (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow
  have hword : ∀ s, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = BitVec.ofNat 64 (y15 s) ↔
      y = ExecFloat.Binary.ofNatBits (y15 s) := by
    intro s
    have hs : y15 s < 2 ^ 64 := by cases s <;> simp [y15]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwt, Nat.mod_eq_of_lt hs] at this
      rw [← this, ExecFloat.Binary.ofNatBits_toNatBits]
    · intro h
      rw [h, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by exact hs)]
  have w0 := hword false
  have w1 := hword true
  rw [y15_word] at w0 w1
  simp only [Bool.false_eq_true, ite_false, ite_true] at w0 w1
  have hv : ∀ s, y = ExecFloat.Binary.ofNatBits (y15 s) → val y ≠ 0 := by
    intro s h; rw [h, (y15_decodes s).2]; cases s <;> norm_num
  have hne : (ExecFloat.Binary.ofNatBits (y15 false) : Binary64) ≠ ExecFloat.Binary.ofNatBits (y15 true) := by
    intro h
    have := congrArg val h
    rw [(y15_decodes false).2, (y15_decodes true).2] at this
    norm_num at this
  have hmask : ∀ c : BitVec 32, ((i &&& 127#32 == c) = true ↔ i.toNat % 128 = c.toNat) := by
    intro c
    rw [beq_iff_eq, ← and127]
    exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩
  unfold dgExactW ExactAt
  by_cases h0 : y = ExecFloat.Binary.ofNatBits (y15 false)
  · rw [ite_eq_left (w0.2 h0), hmask]
    constructor
    · intro h
      right
      cases fn
      · rcases (by omega : i.toNat % 256 = i.toNat % 128 ∨ i.toNat % 256 = i.toNat % 128 + 128) with e | e
        · exact ⟨false, 0x3f000000, h0, by rw [e, h]; simp [dgHalves, dgHalf]⟩
        · exact ⟨false, 0xbf000000, h0, by rw [e, h]; simp [dgHalves, dgHalf]⟩
      · rcases (by omega : i.toNat % 256 = i.toNat % 128 ∨ i.toNat % 256 = i.toNat % 128 + 128) with e | e
        · exact ⟨false, 0xbf000000, h0, by rw [e, h]; simp [dgHalves, dgHalf]⟩
        · exact ⟨false, 0x3f000000, h0, by rw [e, h]; simp [dgHalves, dgHalf]⟩
      · exact absurd h (by simp only [dgHalf]; have : (128#32).toNat = 128 := rfl; omega)
    · rintro (⟨h, -⟩ | ⟨s, w, hs, hm⟩)
      · exact absurd h (hv false h0)
      · cases s
        · cases fn <;> simp [dgHalves] at hm <;> simp only [dgHalf, BitVec.toNat_ofNat] <;> omega
        · exact absurd (h0.symm.trans hs) hne
  · rw [ite_eq_right (fun h => h0 (w0.1 h))]
    by_cases h1 : y = ExecFloat.Binary.ofNatBits (y15 true)
    · rw [ite_eq_left (w1.2 h1), hmask]
      constructor
      · intro h
        right
        cases fn
        · rcases (by omega : i.toNat % 256 = i.toNat % 128 ∨ i.toNat % 256 = i.toNat % 128 + 128) with e | e
          · exact ⟨true, 0x3f000000, h1, by rw [e, h]; simp [dgHalves, dgHalf]⟩
          · exact ⟨true, 0xbf000000, h1, by rw [e, h]; simp [dgHalves, dgHalf]⟩
        · rcases (by omega : i.toNat % 256 = i.toNat % 128 ∨ i.toNat % 256 = i.toNat % 128 + 128) with e | e
          · exact ⟨true, 0x3f000000, h1, by rw [e, h]; simp [dgHalves, dgHalf]⟩
          · exact ⟨true, 0xbf000000, h1, by rw [e, h]; simp [dgHalves, dgHalf]⟩
        · exact absurd h (by simp only [dgHalf]; have : (128#32).toNat = 128 := rfl; omega)
      · rintro (⟨h, -⟩ | ⟨s, w, hs, hm⟩)
        · exact absurd h (hv true h1)
        · cases s
          · exact absurd hs h0
          · cases fn <;> simp [dgHalves] at hm <;> simp only [dgHalf, BitVec.toNat_ofNat] <;> omega
    · rw [ite_eq_right (fun h => h1 (w1.1 h)), zero_test hy]
      constructor
      · exact Or.inl
      · rintro (h | ⟨s, w, hs, -⟩)
        · exact h
        · cases s
          · exact absurd hs h0
          · exact absurd hs h1

/-- The value of `f(a)` at a point `dgExactF` finds, and the word of the positive path there: `f(a)`
itself, or the zero or pole of `pfExact`. -/
private theorem dgPos_exact {P : CRTab} {W : CRWords} {fn : PiFn} (h : DgOK P W fn [] (some 0))
    (hH : dgHalfOK W = true) {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39)
    (he : dgExactF fn a = true) (hns : ¬ difSpecial fn (F32.val a)) :
    F32.Fin32 (dgPos W fn [] (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) ∧
      F32.val (dgPos W fn [] (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a) =
        pifR fn (F32.val a / 180) := by
  obtain ⟨K, hidx, hft, -, hT, -, hy⟩ := dgRed_spec ha hw h0 h39
  have hyf := dgRed_num_fin ha hw h0 h39
  have he' := (dgExactW_iff hyf fn _).1 he
  have hKi : ∀ n : ℕ, n ∣ 256 → (pfIdx (dgRed a).2).toNat % n = (K % n).toNat := by
    intro n hn
    have h1 : (pfIdx (dgRed a).2).toNat % n = (K % 256).toNat % n := by
      rw [← hidx, Nat.mod_mod_of_dvd _ hn]
    have h2 : ((K % 256).toNat : ℤ) = K % 256 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    have h3 : (((K % 256).toNat % n : ℕ) : ℤ) = K % n := by
      rw [Int.natCast_mod, h2]; exact Int.emod_emod_of_dvd _ (by exact_mod_cast hn)
    rw [h1]; omega
  set d := dgPos W fn [] (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a with hd
  have hword : ∀ {w : ℕ} {q : ℚ}, ExecFloat.Binary.toNatBits d = w → F32.decodes w q = true →
      (q : ℝ) = pifR fn (F32.val a / 180) → F32.Fin32 d ∧ F32.val d = pifR fn (F32.val a / 180) := by
    intro w q e hq hv
    obtain ⟨f1, v1⟩ := F32.of_decodes hq
    rw [← e, ExecFloat.Binary.ofNatBits_toNatBits] at f1 v1
    exact ⟨f1, v1.trans hv⟩
  rcases he' with ⟨y0, i0⟩ | ⟨s, w, ys, hm⟩
  · -- a multiple of 45 degrees
    rw [y0] at hy
    have hA : F32.val a = 45 * (K / 32 : ℝ) := by linarith only [hy]
    have hdvd : pfExM fn ∣ 256 := by cases fn <;> simp [pfExM]
    rw [hKi _ hdvd] at i0
    have hK32 : ∃ m : ℤ, K = 32 * m ∧ (fn ≠ .tan → m % 2 = 0) := by
      refine ⟨K / 32, ?_, ?_⟩
      · cases fn <;> simp only [pfExM] at i0 <;> omega
      · intro hf; cases fn <;> simp only [pfExM] at i0 <;> first | omega | exact absurd rfl hf
    obtain ⟨m, hm, hm2⟩ := hK32
    have hA' : F32.val a = 45 * m := by rw [hA, hm]; push_cast; ring
    have hgrid := fun {w : ℕ} => dgPos_grid h ha hw h0 h39 hA' (w := w)
    set q := m / 8 with hq
    have hmq : (m : ℝ) = ((m % 8 : ℤ) : ℝ) + 8 * q := by
      have h : m = m % 8 + 8 * q := by omega
      exact_mod_cast h
    have hang : Real.pi * (F32.val a / 180) = Real.pi / 4 * ((m % 8 : ℤ) : ℝ) + q * (2 * Real.pi) := by
      rw [hA', hmq]; ring
    cases fn with
    | sin =>
      have hj : m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 4 ∨ m % 8 = 6 := by have := hm2 (by decide); omega
      rcases hj with hj | hj | hj | hj
      · exact absurd ⟨2 * q, by rw [hA', hmq, hj]; push_cast; ring⟩ hns
      · refine hword (hgrid (w := 0x3f800000) (by
          rw [show 32 * m % 256 = 64 by omega]; simp [pfExact])) (q := 1) (by decide +kernel) ?_
        show _ = Real.sin _
        rw [hang, hj, Real.sin_add_int_mul_two_pi,
          show Real.pi / 4 * ((2 : ℤ) : ℝ) = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]
        norm_num
      · exact absurd ⟨2 * q + 1, by rw [hA', hmq, hj]; push_cast; ring⟩ hns
      · refine hword (hgrid (w := 0xbf800000) (by
          rw [show 32 * m % 256 = 192 by omega]; simp [pfExact])) (q := -1) (by decide +kernel) ?_
        show _ = Real.sin _
        rw [hang, hj, Real.sin_add_int_mul_two_pi,
          show Real.pi / 4 * ((6 : ℤ) : ℝ) = Real.pi / 2 + Real.pi by push_cast; ring,
          Real.sin_add_pi, Real.sin_pi_div_two]
        norm_num
    | cos =>
      have hj : m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 4 ∨ m % 8 = 6 := by have := hm2 (by decide); omega
      rcases hj with hj | hj | hj | hj
      · refine hword (hgrid (w := 0x3f800000) (by
          rw [show 32 * m % 256 = 0 by omega]; simp [pfExact])) (q := 1) (by decide +kernel) ?_
        show _ = Real.cos _
        rw [hang, hj, Real.cos_add_int_mul_two_pi]; simp
      · exact absurd ⟨2 * q, by rw [hA', hmq, hj]; push_cast; ring⟩ hns
      · refine hword (hgrid (w := 0xbf800000) (by
          rw [show 32 * m % 256 = 128 by omega]; simp [pfExact])) (q := -1) (by decide +kernel) ?_
        show _ = Real.cos _
        rw [hang, hj, Real.cos_add_int_mul_two_pi,
          show Real.pi / 4 * ((4 : ℤ) : ℝ) = Real.pi by push_cast; ring, Real.cos_pi]
        norm_num
      · exact absurd ⟨2 * q + 1, by rw [hA', hmq, hj]; push_cast; ring⟩ hns
    | tan =>
      have t1 : ∀ k : ℤ, Real.tan (Real.pi / 4 + k * Real.pi) = 1 := fun k => by
        rw [Real.tan_add_int_mul_pi, Real.tan_pi_div_four]
      have t2 : ∀ k : ℤ, Real.tan (-(Real.pi / 4) + k * Real.pi) = -1 := fun k => by
        rw [Real.tan_add_int_mul_pi, Real.tan_neg, Real.tan_pi_div_four]
      have hj : m % 2 = 0 ∨ m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
      rcases hj with hj | hj | hj | hj | hj
      · obtain ⟨n, hn⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
        exact absurd ⟨n, by rw [hA', hn]; push_cast; ring⟩ hns
      · refine hword (hgrid (w := 0x3f800000) (by
          rw [show 32 * m % 256 = 32 by omega]; simp [pfExact])) (q := 1) (by decide +kernel) ?_
        show _ = Real.tan _
        rw [hang, hj, show Real.pi / 4 * ((1 : ℤ) : ℝ) + q * (2 * Real.pi) =
          Real.pi / 4 + ((2 * q : ℤ) : ℝ) * Real.pi by push_cast; ring, t1]
        norm_num
      · refine hword (hgrid (w := 0xbf800000) (by
          rw [show 32 * m % 256 = 96 by omega]; simp [pfExact])) (q := -1) (by decide +kernel) ?_
        show _ = Real.tan _
        rw [hang, hj, show Real.pi / 4 * ((3 : ℤ) : ℝ) + q * (2 * Real.pi) =
          -(Real.pi / 4) + ((2 * q + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring, t2]
        norm_num
      · refine hword (hgrid (w := 0x3f800000) (by
          rw [show 32 * m % 256 = 160 by omega]; simp [pfExact])) (q := 1) (by decide +kernel) ?_
        show _ = Real.tan _
        rw [hang, hj, show Real.pi / 4 * ((5 : ℤ) : ℝ) + q * (2 * Real.pi) =
          Real.pi / 4 + ((2 * q + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring, t1]
        norm_num
      · refine hword (hgrid (w := 0xbf800000) (by
          rw [show 32 * m % 256 = 224 by omega]; simp [pfExact])) (q := -1) (by decide +kernel) ?_
        show _ = Real.tan _
        rw [hang, hj, show Real.pi / 4 * ((7 : ℤ) : ℝ) + q * (2 * Real.pi) =
          -(Real.pi / 4) + ((2 * q + 2 : ℤ) : ℝ) * Real.pi by push_cast; ring, t2]
        norm_num
  · -- a half point
    have hdw : ExecFloat.Binary.toNatBits d = w := by
      have e := beq_iff_eq.1 (List.all_eq_true.1 hH _ hm)
      have hdd : d = rndF (pfVal W fn (dgRed a).1 (pfIdx (dgRed a).2)) := rfl
      rw [hdd, pfVal_mod h.sn h.cs]
      rw [show (dgRed a).1 = (dgY (dgR a)).1 / ExecFloat.Binary.ofNatBits w45 from rfl, ys]
      exact e
    have hyv := (y15_decodes s).2
    rw [← ys, hy] at hyv
    rw [hidx] at hm
    set q := K / 256 with hq
    have hKq : (K : ℝ) = ((K % 256 : ℤ) : ℝ) + 256 * q := by
      have h : K = K % 256 + 256 * q := by omega
      exact_mod_cast h
    have hang : ∀ j : ℕ, (K % 256).toNat = j → Real.pi * (F32.val a / 180) =
        Real.pi / 128 * (j + (((if s then -15 else 15 : ℚ) : ℝ)) / 45) + q * (2 * Real.pi) := by
      intro j hj
      have e1 : K % 256 = (j : ℤ) := by omega
      rw [e1] at hKq; push_cast at hKq
      have : 128 * (F32.val a / 180) = j + (((if s then -15 else 15 : ℚ) : ℝ)) / 45 + 256 * q := by
        linarith only [hyv, hKq]
      linear_combination (Real.pi / 128) * this
    have s6 := Real.sin_pi_div_six
    have c3 := Real.cos_pi_div_three
    cases fn with
    | tan => simp [dgHalves] at hm
    | sin =>
      simp only [dgHalves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, true_and,
        reduceCtorEq, false_and] at hm
      rcases hm with ⟨rfl, hj, rfl⟩ | ⟨rfl, hj, rfl⟩ | ⟨rfl, hj, rfl⟩ | ⟨rfl, hj, rfl⟩
      · refine hword hdw (q := 1 / 2) (by decide +kernel) ?_
        show _ = Real.sin _
        rw [hang _ hj, Real.sin_add_int_mul_two_pi,
          show Real.pi / 128 * ((21 : ℕ) + (((if false then -15 else 15 : ℚ) : ℝ)) / 45) = Real.pi / 6 by
            norm_num; ring, s6]; norm_num
      · refine hword hdw (q := 1 / 2) (by decide +kernel) ?_
        show _ = Real.sin _
        rw [hang _ hj, Real.sin_add_int_mul_two_pi,
          show Real.pi / 128 * ((107 : ℕ) + (((if true then -15 else 15 : ℚ) : ℝ)) / 45) =
            Real.pi - Real.pi / 6 by norm_num; ring, Real.sin_pi_sub, s6]; norm_num
      · refine hword hdw (q := -1 / 2) (by decide +kernel) ?_
        show _ = Real.sin _
        rw [hang _ hj, Real.sin_add_int_mul_two_pi,
          show Real.pi / 128 * ((149 : ℕ) + (((if false then -15 else 15 : ℚ) : ℝ)) / 45) =
            Real.pi / 6 + Real.pi by norm_num; ring, Real.sin_add_pi, s6]; norm_num
      · refine hword hdw (q := -1 / 2) (by decide +kernel) ?_
        show _ = Real.sin _
        rw [hang _ hj, Real.sin_add_int_mul_two_pi,
          show Real.pi / 128 * ((235 : ℕ) + (((if true then -15 else 15 : ℚ) : ℝ)) / 45) =
            Real.pi - Real.pi / 6 + Real.pi by norm_num; ring, Real.sin_add_pi, Real.sin_pi_sub, s6]
        norm_num
    | cos =>
      simp only [dgHalves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, true_and,
        reduceCtorEq, false_and, false_or] at hm
      rcases hm with ⟨rfl, hj, rfl⟩ | ⟨rfl, hj, rfl⟩ | ⟨rfl, hj, rfl⟩ | ⟨rfl, hj, rfl⟩
      · refine hword hdw (q := 1 / 2) (by decide +kernel) ?_
        show _ = Real.cos _
        rw [hang _ hj, Real.cos_add_int_mul_two_pi,
          show Real.pi / 128 * ((43 : ℕ) + (((if true then -15 else 15 : ℚ) : ℝ)) / 45) = Real.pi / 3 by
            norm_num; ring, c3]; norm_num
      · refine hword hdw (q := -1 / 2) (by decide +kernel) ?_
        show _ = Real.cos _
        rw [hang _ hj, Real.cos_add_int_mul_two_pi,
          show Real.pi / 128 * ((85 : ℕ) + (((if false then -15 else 15 : ℚ) : ℝ)) / 45) =
            Real.pi - Real.pi / 3 by norm_num; ring, Real.cos_pi_sub, c3]; norm_num
      · refine hword hdw (q := -1 / 2) (by decide +kernel) ?_
        show _ = Real.cos _
        rw [hang _ hj, Real.cos_add_int_mul_two_pi,
          show Real.pi / 128 * ((171 : ℕ) + (((if true then -15 else 15 : ℚ) : ℝ)) / 45) =
            Real.pi / 3 + Real.pi by norm_num; ring, Real.cos_add_pi, c3]; norm_num
      · refine hword hdw (q := 1 / 2) (by decide +kernel) ?_
        show _ = Real.cos _
        rw [hang _ hj, Real.cos_add_int_mul_two_pi,
          show Real.pi / 128 * ((213 : ℕ) + (((if false then -15 else 15 : ℚ) : ℝ)) / 45) =
            Real.pi - Real.pi / 3 + Real.pi by norm_num; ring, Real.cos_add_pi, Real.cos_pi_sub, c3]
        norm_num

/-- **The program finds every point the axioms leave out.** -/
private theorem exact_of_pt {fn : PiFn} {a : Binary32} (ha : F32.Fin32 a)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) (h0 : 0 ≤ F32.val a) (h39 : F32.val a < 2 ^ 39)
    (hp : difExactPt fn (F32.val a)) : dgExactF fn a = true := by
  obtain ⟨K, hidx, hft, -, hT, -, hy⟩ := dgRed_spec ha hw h0 h39
  have hyf := dgRed_num_fin ha hw h0 h39
  refine (dgExactW_iff hyf fn _).2 ?_
  have hT' := abs_le.1 hT
  -- `K` from an integer near `32a/45`
  have near : ∀ (L : ℤ) (r : ℝ), 128 * (F32.val a / 180) = L + r → |r| ≤ 1 / 3 → K = L := by
    intro L r e hr
    have hr' := abs_le.1 hr
    have h1 : |((K - L : ℤ) : ℝ)| < 1 := by
      push_cast; rw [abs_lt]; constructor <;> linarith only [hT'.1, hT'.2, e, hr'.1, hr'.2]
    have h2 : |K - L| < 1 := by exact_mod_cast h1
    have := abs_lt.1 h2; omega
  have whole : ∀ L : ℤ, 128 * (F32.val a / 180) = L → L % (pfExM fn : ℤ) = 0 → ExactAt fn
      (dgY (dgR a)).1 (pfIdx (dgRed a).2).toNat := by
    intro L e hL
    have hK := near L 0 (by rw [e, add_zero]) (by norm_num)
    refine .inl ⟨by rw [hy, e, hK]; ring, ?_⟩
    cases fn <;> simp only [pfExM] at hL ⊢ <;> omega
  have half : ∀ (s : Bool) (L : ℤ),
      128 * (F32.val a / 180) = L + ((if s then -15 else 15 : ℚ) : ℝ) / 45 →
      (∃ w, (fn, s, (L % 256).toNat, w) ∈ dgHalves) →
      ExactAt fn (dgY (dgR a)).1 (pfIdx (dgRed a).2).toNat := by
    rintro s L e ⟨w, hw⟩
    have hK := near L _ e (by cases s <;> norm_num [abs_le])
    refine .inr ⟨s, w, eq_of_val64 ?_ ?_, by rw [hidx, hK]; exact hw⟩
    · rw [hy, e, hK, (y15_decodes s).2]; ring
    · rw [(y15_decodes s).2]; cases s <;> norm_num
  cases fn with
  | tan =>
    obtain ⟨n, hn⟩ := hp
    exact whole (32 * n) (by rw [hn]; push_cast; ring) (by simp [pfExM])
  | sin =>
    obtain ⟨n, hn | hn | hn⟩ := hp
    · exact whole (64 * n) (by rw [hn]; push_cast; ring) (by simp [pfExM])
    · refine half false (128 * n + 21) (by rw [hn]; push_cast; norm_num; ring) ?_
      rcases (by omega : (128 * n + 21) % 256 = 21 ∨ (128 * n + 21) % 256 = 149) with e | e <;> rw [e]
      · exact ⟨0x3f000000, by simp [dgHalves]⟩
      · exact ⟨0xbf000000, by simp [dgHalves]⟩
    · refine half true (128 * n + 107) (by rw [hn]; push_cast; norm_num; ring) ?_
      rcases (by omega : (128 * n + 107) % 256 = 107 ∨ (128 * n + 107) % 256 = 235) with e | e <;> rw [e]
      · exact ⟨0x3f000000, by simp [dgHalves]⟩
      · exact ⟨0xbf000000, by simp [dgHalves]⟩
  | cos =>
    obtain ⟨n, hn | hn | hn⟩ := hp
    · exact whole (64 * n) (by rw [hn]; push_cast; ring) (by simp [pfExM])
    · refine half true (128 * n + 43) (by rw [hn]; push_cast; norm_num; ring) ?_
      rcases (by omega : (128 * n + 43) % 256 = 43 ∨ (128 * n + 43) % 256 = 171) with e | e <;> rw [e]
      · exact ⟨0x3f000000, by simp [dgHalves]⟩
      · exact ⟨0xbf000000, by simp [dgHalves]⟩
    · refine half false (128 * n + 85) (by rw [hn]; push_cast; norm_num; ring) ?_
      rcases (by omega : (128 * n + 85) % 256 = 85 ∨ (128 * n + 85) % 256 = 213) with e | e <;> rw [e]
      · exact ⟨0xbf000000, by simp [dgHalves]⟩
      · exact ⟨0x3f000000, by simp [dgHalves]⟩

/-- A zero or pole is a point the axioms leave out. -/
private theorem pt_of_special {fn : PiFn} {X : ℝ} (h : difSpecial fn X) : difExactPt fn X := by
  cases fn with
  | sin => obtain ⟨n, hn⟩ := h; exact ⟨2 * n, .inl (by rw [hn]; push_cast; ring)⟩
  | cos => obtain ⟨n, hn⟩ := h; exact ⟨2 * n + 1, .inl (by rw [hn]; push_cast; ring)⟩
  | tan => obtain ⟨n, hn⟩ := h; exact ⟨2 * n, by rw [hn]; push_cast; ring⟩

/-! ## The branches -/

theorem dgInF_nan (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (dgInF W fn ex x).1 = true ∧
      ExecFloat.Binary.isNaN (dgInF W fn ex x).2.1 = true := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have hlt : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := by
    rw [word_and_abs _ hw, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]; omega
  unfold dgInF
  simp only [hlt, ite_false]
  decide

private theorem dgInF_fin (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32} (hx : F32.Fin32 x) :
    dgInF W fn ex x = dgInFinF W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (dgB x))) (dgB x) := by
  rw [← (dgB_spec hx).key]
  unfold dgInF
  simp only [word_lt_fin hx, ite_true]
  rfl

/-- The tiny test of `cosd` on words: `|x| < 2^-7`. -/
private theorem tiny_iff {x : Binary32} (hx : F32.Fin32 x) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x3c000000#32).toNat ↔
      |F32.val x| < 1 / 128 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨c1, c2, c3⟩ := F32.word_cmp32 hx (c := 0x3c000000) (by norm_num)
  have e : F32.wordAbs32 0x3c000000 = 1 / 128 := by unfold F32.wordAbs32; norm_num
  rw [e] at c1 c2 c3
  rw [word_and_abs _ hw, show (0x3c000000#32).toNat = 0x3c000000 from rfl]
  refine ⟨c1, fun h => ?_⟩
  by_contra h'
  rcases Nat.lt_or_ge 0x3c000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with g | g
  · linarith only [c3 g, h]
  · linarith only [c2 (by omega), h]

/-- At a rational point both ends are the faithful program's result. -/
private theorem dgInMain_exact {W : CRWords} {fn : PiFn} (ex : List (BitVec 32 × BitVec 32)) {x : Binary32} (hx : F32.Fin32 x)
    (he : dgExactF fn (dgB x) = true) :
    dgInMainF W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (dgB x))) (dgB x) =
        (dgF W fn [] x, dgF W fn [] x, ()) := by
  rw [dgF_fin W fn [] hx]
  unfold dgInMainF
  simp only [he, ite_true]

/-- The hypotheses the interval versions rest on. -/
structure DgInOK (P : CRTab) (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32))
    (hard : List (ℕ × ℕ × ℕ)) : Prop where
  ok : DgOK P W fn [] (some 0)
  half : dgHalfOK W = true
  tmd : DifInTMD fn hard
  words : hardWords hard = true
  exOK : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true
  runs : inHardOK fn.odd (dgInF W fn ex) hard = true
  /-- Every exception is below `2^27`, where no wrapped input lies. -/
  small : hard.all (fun p => decide (p.1 < 0x4d000000)) = true

/-- **The faithful program at a rational point** gives `f(x)` itself. -/
private theorem dgF_exact {P : CRTab} {W : CRWords} {fn : PiFn} {ex : List (BitVec 32 × BitVec 32)}
    {hard : List (ℕ × ℕ × ℕ)} (h : DgInOK P W fn ex hard) {x : Binary32}
    (hx : F32.Fin32 x) (hns : ¬ difSpecial fn (F32.val x)) (he : dgExactF fn (dgB x) = true) :
    F32.Fin32 (dgF W fn [] x) ∧ F32.val (dgF W fn [] x) = pifR fn (F32.val x / 180) := by
  have hb := dgB_spec hx
  rw [dgF_fin W fn _ hx]
  obtain ⟨df, dv⟩ := dgPos_exact h.ok h.half hb.fin hb.word hb.nonneg hb.lt he (special_wrap hb hns)
  rw [← pifR_wrap hb] at dv
  rw [pifR_sign]
  by_cases hc : fn = .cos
  · subst hc
    simp only [ne_eq, not_true_eq_false, false_and, ite_false]
    exact ⟨df, dv⟩
  · rw [pfSign_eq hc]
    rcases sign_facts hx with ⟨hb', -, -, hs⟩ | ⟨hb', -, -, hs⟩
    · rw [ite_eq_left hb', ite_eq_right (fun h => not_lt.2 hs h.2)]; exact ⟨df, dv⟩
    · have hne : F32.val x ≠ 0 := by
        intro h0
        cases fn with
        | cos => exact hc rfl
        | sin => exact hns ⟨0, by rw [h0]; simp⟩
        | tan => exact hns ⟨0, by rw [h0]; simp⟩
      rw [ite_eq_right (by omega), ite_eq_left ⟨hc, lt_of_le_of_ne hs hne⟩]
      exact ⟨F32.neg_fin df, by rw [F32.val_neg df, dv]⟩

/-- Off the multiples of 90 `|f| ≥ 2^-156`, and `difB` is at most `|f|/2`. -/
private theorem dgSV_spec {P : CRTab} {W : CRWords} (hI : CRInst P W) {fn : PiFn} {x : Binary32}
    (hx : F32.Fin32 x) (hns : ¬ difSpecial fn (F32.val x)) :
    let v := dgSV fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (pfVal W fn (dgRed (dgB x)).1 (pfIdx (dgRed (dgB x)).2))
    Fin64 v ∧ |val v - pifR fn (F32.val x / 180)| ≤ difB fn (F32.val (dgB x) / 180) ∧
      |val v| ≤ 2 ^ (127 : ℤ) := by
  have hb := dgB_spec hx
  obtain ⟨hvf, hvb, -, -, hv2⟩ := dgKer_spec hI fn hb.fin hb.word hb.nonneg hb.lt (special_wrap hb hns)
  rw [← pifR_wrap hb] at hvb
  have hw := F32.bits32_lt x
  rw [pifR_sign]
  by_cases hc : fn = .cos
  · subst hc
    simp only [ne_eq, not_true_eq_false, false_and, ite_false]
    exact ⟨hvf, hvb, hv2⟩
  · have hsv : ∀ (ux : BitVec 32) (v : Binary64), dgSV fn ux v =
        if ux.toNat < (0x80000000#32).toNat then v else -v := by
      intro ux v; cases fn <;> first | rfl | exact absurd rfl hc
    have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32).toNat ↔
        ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]; rfl
    simp only [hsv, e]
    rcases sign_facts hx with ⟨hb', -, -, hs⟩ | ⟨hb', -, -, hs⟩
    · rw [ite_eq_left hb', ite_eq_right (fun h => not_lt.2 hs h.2)]; exact ⟨hvf, hvb, hv2⟩
    · have hne : F32.val x ≠ 0 := by
        intro h0
        cases fn with
        | cos => exact hc rfl
        | sin => exact hns ⟨0, by rw [h0]; simp⟩
        | tan => exact hns ⟨0, by rw [h0]; simp⟩
      rw [ite_eq_right (by omega), ite_eq_left ⟨hc, lt_of_le_of_ne hs hne⟩, F64.val_neg hvf, abs_neg]
      refine ⟨F64.neg_fin hvf, ?_, hv2⟩
      rw [neg_sub_neg, abs_sub_comm]; exact hvb

/-! ### Results that round to zero -/

private theorem grid149 {A : ℝ} (h : F32.OnGrid A) : ∃ z : ℤ, A = z * (1 / 2 ^ 149) := by
  obtain ⟨n, e, rfl, -, he⟩ := h
  refine ⟨n * 2 ^ (e + 149).toNat, ?_⟩
  rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

private theorem encl01 {v : ℝ} (h0 : 0 < v) (h1 : v < 1 / 2 ^ 149) :
    F32.Encl (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) v := by
  obtain ⟨f0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
  push_cast at v0 v1
  refine ⟨.inr ⟨f0, by rw [v0]; exact h0.le⟩, .inr ⟨f1, by rw [v1]; exact h1.le⟩, fun z hz l h => ?_⟩
  have hl : 0 < F32.val z := by
    rcases l with e | ⟨-, e⟩
    · exact absurd e (by decide +kernel)
    · rwa [v0] at e
  have hh : F32.val z < 1 / 2 ^ 149 := by
    rcases h with e | ⟨-, e⟩
    · exact absurd e (by decide +kernel)
    · rwa [v1] at e
  obtain ⟨k, hk⟩ := grid149 (F32.onGrid_val hz)
  rw [hk] at hl hh
  have k0 : (0 : ℝ) < k := (mul_pos_iff_of_pos_right (by positivity)).1 hl
  have k1 : (k : ℝ) < 1 := by
    by_contra h'; linarith only [hh, h']
  have : 0 < k := by exact_mod_cast k0
  have : k < 1 := by exact_mod_cast k1
  omega

private theorem no_grid {v : ℝ} (h0 : 0 < |v|) (h1 : |v| < 1 / 2 ^ 149) (z : Binary32)
    (hz : F32.Fin32 z) : F32.val z ≠ v := by
  intro e
  obtain ⟨k, hk⟩ := grid149 (F32.onGrid_val hz)
  rw [← e, hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 149)] at h0 h1
  have k0 : (0 : ℝ) < |(k : ℝ)| := (mul_pos_iff_of_pos_right (by positivity)).1 h0
  have k1 : |(k : ℝ)| < 1 := by by_contra h'; linarith only [h1, h']
  have : 0 < |k| := by exact_mod_cast k0
  have : |k| < 1 := by exact_mod_cast k1
  omega

/-- The ends of `dgTinyF` around a value between 0 and `2^-149` in magnitude, of the sign of `x`. -/
theorem dgTiny_enclX {ux : BitVec 32} {v : ℝ} (h0 : 0 < |v|) (h1 : |v| < 1 / 2 ^ 149)
    (hs : if ux.toNat < (0x80000000#32).toNat then 0 < v else v < 0) :
    F32.EnclX (dgTinyF ux).1 (dgTinyF ux).2.1 v := by
  unfold dgTinyF
  split_ifs at hs ⊢ with h
  · rw [abs_of_pos hs] at h1
    refine F32.enclX_of (encl01 hs h1) (no_grid h0 (by rwa [abs_of_pos hs])) (fun _ _ _ => ?_)
      (fun hn => absurd hn (not_lt.2 hs.le))
    decide +kernel
  · rw [abs_of_neg hs] at h1
    have hE := F32.encl_neg (encl01 (neg_pos.2 hs) h1)
    rw [neg_neg, show -(ExecFloat.Binary.ofNatBits 1 : Binary32) = ExecFloat.Binary.ofNatBits 0x80000001 by
      decide +kernel, show -(ExecFloat.Binary.ofNatBits 0 : Binary32) = ExecFloat.Binary.ofNatBits 0x80000000 by
      decide +kernel] at hE
    refine F32.enclX_of hE (no_grid h0 (by rwa [abs_of_neg hs])) (fun hp => absurd hp (not_lt.2 hs.le))
      (fun _ _ _ => ?_)
    decide +kernel

/-- `sin θ` and `tan θ` between `θ(1 - 2^-100)` and `θ(1 + 2^-100)` for a tiny `θ`. -/
theorem tiny_fn {fn : PiFn} (hc : fn ≠ .cos) {A : ℝ} (h0 : 0 < A) (h1 : A ≤ 1 / 2 ^ 60) :
    Real.pi * A * (1 - 1 / 2 ^ 100) ≤ pifR fn A ∧ pifR fn A ≤ Real.pi * A * (1 + 1 / 2 ^ 100) := by
  set t := Real.pi * A with ht
  have hpi := Real.pi_pos
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 / 2 ^ 58 := by
    have := mul_le_mul Real.pi_lt_four.le h1 h0.le (by norm_num)
    linarith only [this, ht]
  have tt : t ^ 2 ≤ 1 / 2 ^ 116 := by
    have := pow_le_pow_left₀ t0.le t1 2
    linarith only [this]
  have s1 := Real.sin_gt_sub_cube t0
  have s2 := Real.sin_lt t0
  have c1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have c2 := Real.cos_le_one t
  have t3 : t ^ 3 ≤ t * (1 / 2 ^ 116) := by
    have := mul_le_mul_of_nonneg_left tt t0.le
    linarith only [this, show t ^ 3 = t * t ^ 2 by ring]
  have hS : t * (1 - 1 / 2 ^ 100) ≤ Real.sin t := by linarith only [s1, t3, t0]
  cases fn with
  | cos => exact absurd rfl hc
  | sin => exact ⟨hS, by change Real.sin t ≤ _; linarith only [s2, t0]⟩
  | tan =>
    change _ ≤ Real.tan t ∧ Real.tan t ≤ _
    have c0 : 0 < Real.cos t := by linarith only [c1, tt]
    have hS0 : 0 < Real.sin t := by linarith only [hS, t0]
    rw [Real.tan_eq_sin_div_cos]
    constructor
    · rw [le_div_iff₀ c0]
      refine le_trans ?_ hS
      exact mul_le_of_le_one_right (by linarith only [t0]) c2
    · rw [div_le_iff₀ c0]
      have h2 : 1 ≤ (1 + 1 / 2 ^ 100) * Real.cos t := by linarith only [c1, tt]
      have := mul_le_mul_of_nonneg_left h2 t0.le
      linarith only [this, s2]

/-- From `29·2^-149` on, off the rational points, `|f| - difB > 2^-150`. -/
private theorem big_enough {fn : PiFn} {X : ℝ} (hg : F32.OnGrid X)
    (h0 : fn ≠ .cos → 29 / 2 ^ 149 ≤ X) (hX0 : 0 ≤ X) (hX : ∀ n : ℤ, X ≠ 90 * n) :
    1 / 2 ^ 150 < |pifR fn (X / 180)| - difB fn (X / 180) := by
  have hC := cos_deg_lower hg hX0 hX
  by_cases hc : fn = .cos
  · subst hc
    show _ < |Real.cos _| - (25 / 2 ^ 54 * |Real.cos _| + 1 / 2 ^ 189)
    linarith only [hC]
  have key : 101 / 200 / 2 ^ 149 ≤ |pifR fn (X / 180)| := by
    by_cases hs : X < 1 / 2 ^ 55
    · have hl := h0 hc
      obtain ⟨t1, -⟩ := tiny_fn hc (A := X / 180) (by linarith only [hl]) (by linarith only [hs])
      refine le_trans (le_trans ?_ t1) (le_abs_self _)
      have hp : 3.1415 * (29 / 2 ^ 149 / 180) ≤ Real.pi * (X / 180) :=
        mul_le_mul Real.pi_gt_d4.le (by linarith only [hl]) (by norm_num) Real.pi_pos.le
      linarith only [hp]
    · obtain ⟨z, hz⟩ := F32.exists_int_of_le hg (-55) (by
        rw [abs_of_nonneg hX0]; norm_num; linarith only [hs])
      have hSC := sincos_deg_grid (z := z) (k := 78) (by rw [hz]; norm_num; ring) hX
      have c1 := Real.abs_cos_le_one (Real.pi * (X / 180))
      have s0 := abs_nonneg (Real.sin (Real.pi * (X / 180)))
      have hS : 1 / (90 * 2 ^ 78) ≤ |Real.sin (Real.pi * (X / 180))| :=
        hSC.trans (mul_le_of_le_one_right s0 c1)
      cases fn with
      | cos => exact absurd rfl hc
      | sin => exact le_trans (by norm_num) hS
      | tan =>
        show _ ≤ |Real.tan _|
        rw [Real.tan_eq_sin_div_cos, abs_div]
        refine le_trans (le_trans (by norm_num) hS) ?_
        rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
        exact mul_le_of_le_one_right s0 c1
  cases fn with
  | cos => exact absurd rfl hc
  | sin =>
    change _ ≤ |Real.sin _| at key
    show _ < |Real.sin _| - (25 / 2 ^ 54 * |Real.sin _| + 1 / 2 ^ 189)
    linarith only [key]
  | tan =>
    change _ ≤ |Real.tan _| at key
    show _ < |Real.tan _| - (1 / 2 ^ 48 * |Real.tan _| +
      2 * (1 / 2 ^ 189 * (1 + |Real.tan _|) / |Real.cos _|))
    set T := |Real.tan (Real.pi * (X / 180))|
    have hT0 : 0 ≤ T := abs_nonneg _
    have : 1 / 2 ^ 189 * (1 + T) / |Real.cos (Real.pi * (X / 180))| ≤ 1 / 2 ^ 164 * (1 + T) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
      have := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 1 / 2 ^ 164 * (1 + T))
      linarith only [this]
    linarith only [this, key]

/-- The tiny test of `sind` and `tand` on words: `0 < |x| < 29·2^-149`. -/
private theorem tiny0_iff {x : Binary32} (hx : F32.Fin32 x) :
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat < (28#32).toNat ↔
      0 < |F32.val x| ∧ |F32.val x| < 29 / 2 ^ 149 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hv := F32.val_abs hx
  have hwa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.toNatBits_abs32 x
  rw [BitVec.toNat_sub, word_and_abs _ hw, show (1#32).toNat = 1 from rfl,
    show (28#32).toNat = 28 from rfl, ← hv]
  generalize ExecFloat.Binary.toNatBits x % 2 ^ 31 = m at hwa
  have hm31 : m < 2 ^ 31 := by
    have := F32.toNatBits_abs32 x; rw [hwa] at this; omega
  have hf := F32.abs_fin hx
  by_cases hE : m < 2 ^ 23
  · have := F32.val_of_word_sub (ExecFloat.Binary.abs x) (by rw [hwa]; omega)
    rw [hwa, ite_eq_right (by omega), one_mul, Nat.mod_eq_of_lt hE,
      show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at this
    rw [this]
    have hp : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
    constructor
    · intro h
      have h1 : 0 < m := by omega
      have h2 : m < 29 := by omega
      have h1' : (0 : ℝ) < m := by exact_mod_cast h1
      have h2' : (m : ℝ) < 29 := by exact_mod_cast h2
      exact ⟨by positivity, by linarith only [mul_lt_mul_of_pos_right h2' hp]⟩
    · rintro ⟨h1, h2⟩
      have h1' : (0 : ℝ) < m := (mul_pos_iff_of_pos_right hp).1 h1
      have h2' : (m : ℝ) < 29 := by by_contra h; linarith only [h, h2]
      have : 0 < m := by exact_mod_cast h1'
      have : m < 29 := by exact_mod_cast h2'
      omega
  · constructor
    · intro h; omega
    · rintro ⟨-, h2⟩
      obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hf (c := 2 ^ 23) le_rfl
      rw [hwa, Nat.mod_eq_of_lt hm31, hv, abs_abs] at c2 c3
      rw [hv] at h2
      have e : F32.wordAbs32 (2 ^ 23) = 1 / 2 ^ 126 := by unfold F32.wordAbs32; norm_num
      rw [e] at c2 c3
      rcases Nat.lt_or_ge (2 ^ 23) m with g | g
      · linarith only [c3 g, h2]
      · linarith only [c2 (by omega), h2]

/-- **`sind` and `tand` at `0 < |x| < 29·2^-149`.** -/
private theorem dgIn_tiny {fn : PiFn} (hc : fn ≠ .cos) {x : Binary32} (hx : F32.Fin32 x)
    (h : 0 < |F32.val x| ∧ |F32.val x| < 29 / 2 ^ 149) :
    F32.EnclX (dgTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (dgTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (pifR fn (F32.val x / 180)) := by
  have hw := F32.bits32_lt x
  -- `|x| ≤ 28·2^-149`
  have h28 : |F32.val x| ≤ 28 / 2 ^ 149 := by
    obtain ⟨k, hk⟩ := grid149 (F32.onGrid_val (F32.abs_fin hx))
    rw [F32.val_abs hx] at hk
    have h2 := h.2
    rw [hk] at h2 ⊢
    have : (k : ℝ) < 29 := by by_contra g; linarith only [g, h2]
    have : k < 29 := by exact_mod_cast this
    have : (k : ℝ) ≤ 28 := by exact_mod_cast (by omega : k ≤ 28)
    linarith only [this]
  obtain ⟨t1, t2⟩ := tiny_fn hc (A := |F32.val x| / 180) (by linarith only [h.1]) (by linarith only [h28])
  have hP : 0 < pifR fn (|F32.val x| / 180) := by
    refine lt_of_lt_of_le ?_ t1
    have := mul_pos Real.pi_pos (by linarith only [h.1] : 0 < |F32.val x| / 180)
    linarith only [this]
  have hU : pifR fn (|F32.val x| / 180) < 1 / 2 ^ 149 := by
    refine lt_of_le_of_lt t2 ?_
    have := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by linarith only [h.1] : 0 ≤ |F32.val x| / 180)
    linarith only [this, h28]
  have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32).toNat ↔
      ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]; rfl
  have hne : F32.val x ≠ 0 := abs_pos.1 h.1
  rcases sign_facts hx with ⟨hb', -, -, hs⟩ | ⟨hb', -, -, hs⟩
  · have hf : pifR fn (F32.val x / 180) = pifR fn (|F32.val x| / 180) := by rw [abs_of_nonneg hs]
    rw [hf]
    exact dgTiny_enclX (by rw [abs_of_pos hP]; exact hP) (by rw [abs_of_pos hP]; exact hU)
      (by rw [ite_eq_left (e.2 hb')]; exact hP)
  · have hf : pifR fn (F32.val x / 180) = -pifR fn (|F32.val x| / 180) := by
      rw [pifR_sign, ite_eq_left ⟨hc, lt_of_le_of_ne hs hne⟩]
    rw [hf]
    exact dgTiny_enclX (by rw [abs_neg, abs_of_pos hP]; exact hP) (by rw [abs_neg, abs_of_pos hP]; exact hU)
      (by rw [ite_eq_right (fun g => absurd (e.1 g) (by omega))]; exact neg_neg_of_pos hP)

/-- **The strict enclosure off the zeros and poles.** -/
theorem dgInF_enclX {P : CRTab} {W : CRWords} {fn : PiFn} {ex : List (BitVec 32 × BitVec 32)}
    {hard : List (ℕ × ℕ × ℕ)} (h : DgInOK P W fn ex hard) {x : Binary32}
    (hx : F32.Fin32 x) (hns : ¬ difSpecial fn (F32.val x)) :
    F32.EnclX (dgInF W fn ex x).1 (dgInF W fn ex x).2.1 (pifR fn (F32.val x / 180)) := by
  have hb := dgB_spec hx
  rw [dgInF_fin W fn ex hx]
  by_cases ht : fn = .cos ∧ |F32.val x| < 1 / 128
  · obtain ⟨hc, ht⟩ := ht
    subst hc
    have ht' := (tiny_iff hx).2 ht
    simp only [dgInFinF, ht', ite_true]
    refine cosTiny_enclX_at hx (t := Real.pi * (F32.val x / 180)) ?_ ?_
    · rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180)]
      have := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
        (by positivity : 0 ≤ |F32.val x| / 180)
      linarith only [this, ht]
    · rw [mul_eq_zero, div_eq_zero_iff]
      exact ⟨fun e => .inr (.inl e), fun e => (e.resolve_left Real.pi_ne_zero).resolve_right (by norm_num)⟩
  by_cases ht0 : fn ≠ .cos ∧ 0 < |F32.val x| ∧ |F32.val x| < 29 / 2 ^ 149
  · obtain ⟨hc, ht0⟩ := ht0
    have ht' := (tiny0_iff hx).2 ht0
    have e : dgInFinF W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (dgB x))) (dgB x) =
        dgTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
      cases fn
      · simp only [dgInFinF, ht', ite_true]
      · exact absurd rfl hc
      · simp only [dgInFinF, ht', ite_true]
    rw [e]; exact dgIn_tiny hc hx ht0
  have hmain : dgInFinF W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (dgB x))) (dgB x) =
      dgInMainF W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (dgB x))) (dgB x) := by
    cases fn
    · have ht' := fun h' => ht0 ⟨by decide, (tiny0_iff hx).1 h'⟩
      simp only [dgInFinF]; exact ite_eq_right ht'
    · have ht' := fun h' => ht ⟨rfl, (tiny_iff hx).1 h'⟩
      simp only [dgInFinF]; exact ite_eq_right ht'
    · have ht' := fun h' => ht0 ⟨by decide, (tiny0_iff hx).1 h'⟩
      simp only [dgInFinF]; exact ite_eq_right ht'
  rw [hmain]
  cases he : dgExactF fn (dgB x)
  · -- the kernel
    have hnp : ¬ difExactPt fn (F32.val (dgB x)) := fun hp => by
      rw [exact_of_pt hb.fin hb.word hb.nonneg hb.lt hp] at he; exact absurd he (by decide)
    have hpos : 0 < F32.val (dgB x) := by
      rcases hb.nonneg.lt_or_eq with g | g
      · exact g
      · exfalso; apply hnp; rw [← g]
        cases fn
        · exact ⟨0, .inl (by simp)⟩
        · exact ⟨0, .inl (by simp)⟩
        · exact ⟨0, by simp⟩
    have hbig : fn = .cos → 1 / 128 ≤ F32.val (dgB x) := by
      intro hc
      by_cases hs : |F32.val x| < 2 ^ 39
      · rw [hb.small hs, F32.val_abs hx]
        exact le_of_not_gt fun h' => ht ⟨hc, h'⟩
      · exact le_trans (by norm_num) (hb.big (not_lt.1 hs))
    have hT0 := h.tmd (dgB x) hb.fin hpos hb.lt hnp hbig
    obtain ⟨kf, kb, k2⟩ := dgSV_spec h.ok.inst hx hns
    obtain ⟨rf, rv⟩ := rnd_spec kf k2
    -- the value rounds to no zero
    have hn90 : ∀ n : ℤ, F32.val (dgB x) ≠ 90 * n := fun n e => hnp (by
      cases fn
      · exact ⟨n, .inl e⟩
      · exact ⟨n, .inl e⟩
      · exact ⟨2 * n, by rw [e]; push_cast; ring⟩)
    have hlow : fn ≠ .cos → 29 / 2 ^ 149 ≤ F32.val (dgB x) := by
      intro hc
      by_cases hs : |F32.val x| < 2 ^ 39
      · have hbx : F32.val (dgB x) = |F32.val x| := by rw [hb.small hs, F32.val_abs hx]
        rw [hbx] at hpos ⊢
        exact le_of_not_gt fun h' => ht0 ⟨hc, hpos, h'⟩
      · exact le_trans (by norm_num) (hb.big (not_lt.1 hs))
    have hnz := by
      have hbe := big_enough (F32.onGrid_val hb.fin) hlow hb.nonneg hn90
      have hFa : |pifR fn (F32.val x / 180)| = |pifR fn (F32.val (dgB x) / 180)| := by
        rw [← pifR_wrap hb, pifR_sign]; split_ifs <;> simp only [abs_neg]
      have h1 := abs_sub_abs_le_abs_sub (pifR fn (F32.val x / 180))
        (val (dgSV fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
          (pfVal W fn (dgRed (dgB x)).1 (pfIdx (dgRed (dgB x)).2))))
      rw [abs_sub_comm] at h1
      exact rv ▸ F32.rn_ne_zero (by
        rw [show (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 by norm_num]
        linarith only [h1, kb, hbe, hFa])
    have hmainF : dgInMainF W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (dgB x))) (dgB x) =
        absTailF fn.odd ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (dgB x)))
          (dgSV fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
            (pfVal W fn (dgRed (dgB x)).1 (pfIdx (dgRed (dgB x)).2))) := by
      unfold dgInMainF
      simp only [he, Bool.false_eq_true, ite_false]
    by_cases hs : |F32.val x| < 2 ^ 39
    · -- below `2^39` the key is the word of `|x|`
      have hbx := hb.small hs
      have hF : ∀ t, pifR fn (-t / 180) = if fn.odd then -pifR fn (t / 180) else pifR fn (t / 180) := by
        intro t
        rw [neg_div]
        cases fn
        · exact pifR_neg (by decide) _
        · show Real.cos _ = Real.cos _; rw [mul_neg, Real.cos_neg]
        · exact pifR_neg (by decide) _
      have hva : F32.val (dgB x) = |F32.val x| := by rw [hbx, F32.val_abs hx]
      rw [← hmain, ← dgInF_fin W fn ex hx]
      refine absTail_enclX (F := fun t => pifR fn (t / 180)) (B := fun t => difB fn (|t| / 180)) hF
        (fun t => by simp only [abs_neg]) hx
        (by rw [dgInF_fin W fn ex hx, hmain, hmainF, ax_eq, ← hbx]) ?_
        (fun _ => ⟨kf, rf, rv, by rw [← hva]; exact kb, .inr hnz⟩) h.words h.exOK h.runs
      rw [← hbx]
      simp only [abs_of_nonneg hb.nonneg]
      exact hT0
    · -- from there on nothing is listed
      have hbig1 := hb.big' (not_lt.1 hs)
      have hwb := hb.word
      have hl : hard.lookup (ExecFloat.Binary.toNatBits (dgB x)) = none := by
        cases hl : hard.lookup (ExecFloat.Binary.toNatBits (dgB x)) with
        | none => rfl
        | some y =>
          have := List.all_eq_true.1 h.small _ (F32.lookup_mem hl)
          simp only [decide_eq_true_eq] at this
          omega
      have hskip : exWordF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (dgB x))) = exNone := by
        rw [exWordF_look, IR.exLook_none]
        · rfl
        · intro p hp e
          have := List.all_eq_true.1 h.exOK p hp
          rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hl] at this
          simp at this
      rw [hl, ← pifR_wrap hb] at hT0
      have hS : ∀ y : Binary32, F32.Fin32 y →
          difB fn (F32.val (dgB x) / 180) < |F32.val y - pifR fn (F32.val x / 180)| := by
        intro y hy
        rw [pifR_sign]
        split_ifs with hc
        · have := hT0 (-y) (F32.neg_fin hy)
          rwa [F32.val_neg hy, show -F32.val y - pifR fn (|F32.val x| / 180) =
            -(F32.val y - -pifR fn (|F32.val x| / 180)) by ring, abs_neg] at this
        · exact hT0 y hy
      have hc := F32.tail_enclX kf rf rv (.inr hnz) kb hS
      rw [hmainF]
      unfold absTailF absExF
      simp only [hskip, ite_true, ite_self]
      exact hc
  · obtain ⟨hr, hv⟩ := dgF_exact h hx hns he
    rw [dgInMain_exact ex hx he, ← hv]
    exact F32.enclX_self hr

/-- At the zeros and poles both ends are the faithful program's result. -/
private theorem dgInF_special (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32} (hx : F32.Fin32 x)
    (hsp : difSpecial fn (F32.val x)) : dgInF W fn ex x = (dgF W fn [] x, dgF W fn [] x, ()) := by
  have hb := dgB_spec hx
  have hsb : difSpecial fn (F32.val (dgB x)) := by
    by_contra hn
    obtain ⟨q, hq⟩ := hb.per
    have h1 : difSpecial fn |F32.val x| := by
      rcases abs_choice (F32.val x) with e | e <;> rw [e]
      · exact hsp
      · exact difSpecial_neg hsp
    refine hn ?_
    have := difSpecial_period (-q) h1
    rwa [hq, show F32.val (dgB x) + 360 * q + 360 * ((-q : ℤ) : ℝ) = F32.val (dgB x) by
      push_cast; ring] at this
  have he := exact_of_pt hb.fin hb.word hb.nonneg hb.lt (pt_of_special hsb)
  rw [dgInF_fin W fn ex hx, ← dgInMain_exact ex hx he]
  -- a nonzero multiple of 90 is no tiny input
  have h29 : ∀ n : ℤ, F32.val x = 90 * n → ¬ (0 < |F32.val x| ∧ |F32.val x| < 29 / 2 ^ 149) := by
    rintro n hn ⟨g1, g2⟩
    rw [hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 90)] at g1 g2
    have k0 : (0 : ℝ) < |(n : ℝ)| := by linarith only [g1]
    have k1 : |(n : ℝ)| < 1 := by linarith only [g2]
    have : 0 < |n| := by exact_mod_cast k0
    have : |n| < 1 := by exact_mod_cast k1
    omega
  cases fn
  · obtain ⟨n, hn⟩ := hsp
    have ht := fun h => h29 (2 * n) (by rw [hn]; push_cast; ring) ((tiny0_iff hx).1 h)
    simp only [dgInFinF]; exact ite_eq_right ht
  · obtain ⟨n, hn⟩ := hsp
    have h90 : 90 ≤ |F32.val x| := by
      rw [hn]
      rcases le_or_gt 0 n with h0 | h0
      · have : (0 : ℝ) ≤ n := by exact_mod_cast h0
        rw [abs_of_nonneg (by linarith only [this])]; linarith only [this]
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        rw [abs_of_neg (by linarith only [this])]; linarith only [this]
    have ht := mt (tiny_iff hx).1 (by linarith only [h90] : ¬ |F32.val x| < 1 / 128)
    simp only [dgInFinF]; exact ite_eq_right ht
  · obtain ⟨n, hn⟩ := hsp
    have ht := fun h => h29 n hn ((tiny0_iff hx).1 h)
    simp only [dgInFinF]; exact ite_eq_right ht

/-- **The promise of the binary32 interval `sind`, `cosd`, `tand`** (`DegSpec32In`). -/
theorem dgInFn_spec {P : CRTab} {W : CRWords} {fn : PiFn} {ex : List (BitVec 32 × BitVec 32)}
    {hard : List (ℕ × ℕ × ℕ)} {H : ExHash} (h : DgInOK P W fn ex hard) (name : String) :
    DegSpec32In fn (dgInFn W fn ex name H).run := by
  have hrun : ∀ x, (dgInFn W fn ex name H).run x = ((dgInF W fn ex x).1, (dgInF W fn ex x).2.1) :=
    dgInFn_run W fn ex name H
  have hnan : ∀ x : Binary32, ¬ F32.Fin32 x →
      ExecFloat.Binary.isNaN ((dgInFn W fn ex name H).run x).1 = true ∧
        ExecFloat.Binary.isNaN ((dgInFn W fn ex name H).run x).2 = true := fun x hx => by
    rw [hrun]; exact dgInF_nan W fn ex hx
  have hsp : ∀ x : Binary32, F32.Fin32 x → difSpecial fn (F32.val x) →
      ((dgInFn W fn ex name H).run x).1 = dgF W fn [] x ∧
        ((dgInFn W fn ex name H).run x).2 = dgF W fn [] x := fun x hx hs => by
    rw [hrun, dgInF_special W fn ex hx hs]; exact ⟨rfl, rfl⟩
  have hen : ∀ x : Binary32, F32.Fin32 x → ¬ difSpecial fn (F32.val x) →
      F32.EnclX ((dgInFn W fn ex name H).run x).1 ((dgInFn W fn ex name H).run x).2
        (pifR fn (F32.val x / 180)) := fun x hx hns => by
    rw [hrun]; exact dgInF_enclX h hx hns
  cases fn with
  | sin =>
    refine ⟨fun x hx hn => hen x hx (fun ⟨m, hm⟩ => hn m hm), fun x hx n hn => ?_, hnan⟩
    obtain ⟨e1, e2⟩ := hsp x hx ⟨n, hn⟩
    rw [e1, e2]; have := dgF_sin_zero (dgVal_ok h.ok) hx hn; exact ⟨this, this⟩
  | cos =>
    refine ⟨fun x hx hn => hen x hx (fun ⟨m, hm⟩ => hn m hm), fun x hx n hn => ?_, hnan⟩
    obtain ⟨e1, e2⟩ := hsp x hx ⟨n, hn⟩
    rw [e1, e2]; have := dgF_cos_zero (dgVal_ok h.ok) hx hn; exact ⟨this, this⟩
  | tan =>
    refine ⟨fun x hx hn => hen x hx (fun ⟨m, hm⟩ => hn m hm), fun x hx n hn => ?_,
      fun x hx n hn => ?_, hnan⟩
    · obtain ⟨e1, e2⟩ := hsp x hx ⟨2 * n, by rw [hn]; push_cast; ring⟩
      rw [e1, e2]; have := dgF_tan_zero (dgVal_ok h.ok) hx hn; exact ⟨this, this⟩
    · obtain ⟨e1, e2⟩ := hsp x hx ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩
      rw [e1, e2]; have := dgF_tan_pole (dgVal_ok h.ok) hx hn; exact ⟨this, this⟩

end Mathri.Special.Deg
