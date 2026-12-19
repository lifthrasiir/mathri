/-
**The interval CellPoly `sinpif` and `cospif` keep the interval promise in every mode**
(`pcInSinFn_spec`, `pcInCosFn_spec`): the cases of `pcSinF_spec`, `pcCosF_spec` with ends for the
roundings (`Mathri.Pi.F32.IN.CellRound`), and both ends at an exact result.
-/
module

public import Mathri.Pi.F32.IN.CellRound
public import Mathri.Pi.F32.CR.CellPoly.CosSpec
public import Mathri.Pi.Spec
import Mathri.F32.EndsX
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-! ## The branch -/

theorem pcBranchIn_ker (m : Mode) (P : PCPoly) {r : Binary64} (hr : Fin64 r) (h0 : 0 < val r)
    (h1 : val r < 1 / 2) (sg : BitVec 32) (zero : Binary32) :
    pcBranchIn m P r sg zero =
      F32.tail2FM m (pcSigned sg (pcKer m (f64w P.c) (P.cs.map f64w) r)) := by
  obtain ⟨⟨z0f, z0v⟩, ⟨hhf, hhv⟩⟩ := pc_zero_half
  unfold pcBranchIn
  simp only [lt_iff z0f hr, lt_iff hr hhf, z0v, hhv, h0, h1, ↓reduceIte]

theorem pcBranchIn_one (m : Mode) (P : PCPoly) {r : Binary64} (hr : Fin64 r) (h1 : val r = 1 / 2)
    (sg : BitVec 32) (zero : Binary32) : pcBranchIn m P r sg zero = pcBoth (pcOne sg) := by
  obtain ⟨⟨z0f, z0v⟩, ⟨hhf, hhv⟩⟩ := pc_zero_half
  unfold pcBranchIn
  have a : (0 : ℝ) < 1 / 2 := by norm_num
  simp only [lt_iff z0f hr, lt_iff hr hhf, z0v, hhv, h1, a, lt_irrefl, ↓reduceIte]

theorem pcBranchIn_zero (m : Mode) (P : PCPoly) {r : Binary64} (hr : Fin64 r) (h0 : val r = 0)
    (sg : BitVec 32) (zero : Binary32) : pcBranchIn m P r sg zero = pcBoth zero := by
  obtain ⟨⟨z0f, z0v⟩, -⟩ := pc_zero_half
  unfold pcBranchIn
  simp only [lt_iff z0f hr, z0v, h0, lt_irrefl, ↓reduceIte]

/-- `[±1, ±1]` encloses `±1` strictly. -/
theorem pcBoth_one (sg : BitVec 32) {v : ℝ} (hv : v = pcSgn sg) :
    F32.EnclX (pcBoth (pcOne sg)).1 (pcBoth (pcOne sg)).2.1 v := by
  obtain ⟨hf, hval⟩ := pcOne_spec sg
  rw [hv, ← hval]
  exact F32.enclX_self hf

theorem pcInSinC_eq (m : Mode) (P : PCPoly) (x : Binary32) :
    pcInSinC m P x =
      if 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff then
        F32.tail2FM m (mul64M m (extM m x) (f64w wPCPi))
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 then
        pcBranchIn m P (pcRS m x) (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
          (ExecFloat.Binary.ofNatBits
            (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat)
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 then
        pcBoth (ExecFloat.Binary.ofNatBits
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat)
      else F32.endsW 0x7fc00000#32 0x7fc00000#32 := by
  unfold pcInSinC
  simp only [show (0x30ffffff#32).toNat = 0x30ffffff from rfl,
    pc_tiny_word x 0x30ffffff (by norm_num), pc_ax, show (0x4b000000#32).toNat = 0x4b000000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl]

theorem pcInCosC_eq (m : Mode) (P : PCPoly) (x : Binary32) :
    pcInCosC m P x =
      if 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x387fffff then
        F32.tail2FM m (f64w wPCCos1)
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 then
        pcBranchIn m P (pcRC m x) (pcSgC m x) (ExecFloat.Binary.ofNatBits 0)
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 then
        pcBoth (pcOne (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 1#32))
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 then
        pcBoth (ExecFloat.Binary.ofNatBits 0x3f800000)
      else F32.endsW 0x7fc00000#32 0x7fc00000#32 := by
  unfold pcInCosC
  simp only [show (0x387fffff#32).toNat = 0x387fffff from rfl,
    pc_tiny_word x 0x387fffff (by norm_num), pc_ax, show (0x4b000000#32).toNat = 0x4b000000 from rfl,
    show (0x4b800000#32).toNat = 0x4b800000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl]

/-- NaN at both ends. -/
theorem pc_nan_ends : ExecFloat.Binary.isNaN (F32.endsW 0x7fc00000#32 0x7fc00000#32).1 = true ∧
    ExecFloat.Binary.isNaN (F32.endsW 0x7fc00000#32 0x7fc00000#32).2.1 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## `sinpif` -/

set_option maxHeartbeats 1000000 in
/-- **Off the integers.** -/
theorem pcInSinF_acc {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK false P c cs N ε 0x31000000 E near hard skip)
    (hax : Mathri.TMD.PifCell (fun v => Real.sin (Real.pi * v)) 0 (2 ^ 22) 2 near)
    {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash} (hi : PCExcIn false 0x31000000 E hard EIn near H)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hni : ∀ n : ℤ, F32.val x ≠ n) :
    F32.EnclX (pcInSinF m P EIn x).1 (pcInSinF m P EIn x).2.1 (Real.sin (Real.pi * F32.val x)) := by
  have hX0 : F32.val x ≠ 0 := by have := hni 0; simpa using this
  have ha0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc; exact hX0 ((pc_zero_word hx).2 (by omega))
  have hA0 : 0 < |F32.val x| := abs_pos.2 hX0
  have h23 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 := by
    by_contra hc
    have := pc_ge_word hx (by norm_num) (not_lt.1 hc)
    rw [wordAbs_23] at this
    obtain ⟨k, hk⟩ := pc_int_of_big hx this
    exact hni k hk
  have h23' : |F32.val x| < 2 ^ 23 := by rw [← wordAbs_23]; exact pc_lt_word hx (by norm_num) h23
  have hFa := pc_sin_abs (F32.val x)
  unfold pcInSinF
  rcases pcExcIn_cases m EIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcInSinC m P x) with
    ⟨he, hE⟩ | ⟨p, hp, hpw, he⟩
  · rw [he, pcInSinC_eq]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff
    · simp only [ha0, ht, and_self, ↓reduceIte]
      exact pcSin_tiny_in hax h.tinyOK m hx ha0 ht
    have hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| := by
      right; rw [← wordAbs_29]; exact pc_ge_word hx (by norm_num) (by omega)
    simp only [ht, and_false, h23, ↓reduceIte]
    obtain ⟨hrf, hr0, hr1, hk, ⟨K, hK, hrK⟩, hsin⟩ := pcSin_path m hx hA h23'
    have hrK' : val (pcRS m x) = pcRR false (|F32.val x| - K) := by
      rw [hrK]; simp [pcRR]
    by_cases hh : ∃ k : ℤ, 2 * F32.val x = k
    · -- a half-integer: `r = 1/2`, `±1`
      obtain ⟨k, hk2⟩ := hh
      obtain ⟨j, hj⟩ : ∃ j : ℤ, |F32.val x| = j + 1 / 2 := by
        rcases Int.emod_two_eq_zero_or_one k with e | e
        · exact absurd (by rw [show F32.val x = ((k / 2 : ℤ) : ℝ) by
            have : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by
              exact_mod_cast (show k = 2 * (k / 2) by omega)
            linarith]) (hni (k / 2))
        · have hk' : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by
            have : (k : ℝ) = 1 + 2 * ((k / 2 : ℤ) : ℝ) := by
              exact_mod_cast (show k = 1 + 2 * (k / 2) by omega)
            linarith
          rcases abs_choice (F32.val x) with e' | e' <;> rw [e']
          · exact ⟨k / 2, by linarith⟩
          · exact ⟨-(k / 2) - 1, by push_cast; linarith⟩
      have hr12 : val (pcRS m x) = 1 / 2 := by rw [hrK']; exact (pcRR_half hK hj).1
      rw [pcBranchIn_one m P hrf hr12]
      refine pcBoth_one _ ?_
      rw [hsin, hr12, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    · push Not at hh
      obtain ⟨hp0, hp1⟩ := pcRR_strict false hK (fun k e => by
        rcases abs_choice (F32.val x) with e' | e' <;> rw [e'] at e
        · exact hh k e
        · exact hh (-k) (by push_cast; linarith))
      rw [← hrK'] at hp0 hp1
      rw [pcBranchIn_ker m P hrf hp0 hp1]
      have h22 : |F32.val x| < 2 ^ 22 := by
        by_contra hc
        obtain ⟨k, hk'⟩ := pc_half_of_big hx (not_lt.1 hc)
        exact hh k hk'
      exact pc_kernel_in (cos := false) h hax hi m hx (fun p hp => hE p hp) hFa hA0 hA0.le h22
        (pc_abs_nonhalf hh) hrf (pc_r52 hp0 hk) hr1 ⟨K, hK, hrK'⟩ hsin
  · -- an exception
    rw [he]
    have hw := pc_exc_word hi.excOK hp hpw
    obtain ⟨-, hlo, h22w, hnh⟩ := pc_exc_dom hi.excOK hp hw
    have hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| := by
      right; rw [← wordAbs_29]; exact pc_ge_word hx (by norm_num) hlo
    have h22 : |F32.val x| < 2 ^ 22 := by
      rw [← wordAbs_22]; exact pc_lt_word hx (by norm_num) h22w
    obtain ⟨hrf, hr0, hr1, hk, ⟨K, hK, hrK⟩, hsin⟩ := pcSin_path m hx hA h23'
    have hrK' : val (pcRS m x) = pcRR false (|F32.val x| - K) := by
      rw [hrK]; simp [pcRR]
    obtain ⟨hp0, -⟩ := pcRR_strict false hK (fun k e => by
      have := pc_abs_nonhalf hnh k; push_cast at this; exact this e)
    rw [← hrK'] at hp0
    exact pc_exc_in (cos := false) hi hax m hx hp hw hFa hA0 hA0.le h22 (pc_abs_nonhalf hnh)
      (pc_r52 hp0 hk) hr1 hsin

set_option maxHeartbeats 1000000 in
/-- **At the integers**: the zero with the sign of `x` at both ends. -/
theorem pcInSinF_int {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash} (hi : PCExcIn false 0x31000000 E hard EIn near H)
    (P : PCPoly) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (pcInSinF m P EIn x).1 = zeroOf32 x ∧
      ExecFloat.Binary.toNatBits (pcInSinF m P EIn x).2.1 = zeroOf32 x := by
  have hfa : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := (pc_fin_word x).1 hx
  unfold pcInSinF
  rcases pcExcIn_cases m EIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcInSinC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, pcInSinC_eq]
    by_cases ht : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff
    · exfalso
      have hX0 : F32.val x ≠ 0 := fun e => by rw [(pc_zero_word hx).1 e] at ht; omega
      have hA1 : |F32.val x| < 2 ^ (-29 : ℤ) := by
        rw [← wordAbs_29]; exact pc_lt_word hx (by norm_num) (by omega)
      have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact hX0 hn
      have : (1 : ℝ) ≤ |F32.val x| := by
        rw [hn, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      have : (2 : ℝ) ^ (-29 : ℤ) < 1 := by norm_num
      linarith
    simp only [ht, ↓reduceIte]
    by_cases h23 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000
    · simp only [h23, ↓reduceIte]
      have hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| := by
        by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
        · left; rw [(pc_zero_word hx).2 h0, abs_zero]
        · right; rw [← wordAbs_29]; exact pc_ge_word hx (by norm_num) (by omega)
      have h23' : |F32.val x| < 2 ^ 23 := by
        rw [← wordAbs_23]; exact pc_lt_word hx (by norm_num) h23
      obtain ⟨hrf, -, -, -, ⟨K, hK, hrK⟩, -⟩ := pcSin_path m hx hA h23'
      have hr0 : val (pcRS m x) = 0 := by
        rw [hrK]
        have := (pcRR_int hK (n := |n|) (by rw [hn, Int.cast_abs])).1
        simpa [pcRR] using this
      rw [pcBranchIn_zero m P hrf hr0]
      exact ⟨pc_zero_of x, pc_zero_of x⟩
    · simp only [h23, hfa, ↓reduceIte]
      exact ⟨pc_zero_of x, pc_zero_of x⟩
  · exfalso
    have hw := pc_exc_word hi.excOK hp hpw
    obtain ⟨-, -, -, hnh⟩ := pc_exc_dom hi.excOK hp hw
    exact hnh (2 * n) (by rw [hn]; push_cast; ring)

/-- **NaN and the infinities** give NaN at both ends. -/
theorem pcInSinF_nan {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash} {cos : Bool} {lo : ℕ}
    (hi : PCExcIn cos lo E hard EIn near H) (P : PCPoly) (m : Mode)
    {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (pcInSinF m P EIn x).1 = true ∧
      ExecFloat.Binary.isNaN (pcInSinF m P EIn x).2.1 = true := by
  have hfa : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := fun e => hx ((pc_fin_word x).2 e)
  unfold pcInSinF
  rcases pcExcIn_cases m EIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcInSinC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, pcInSinC_eq]
    have h1 : ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff) := by omega
    have h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 := by omega
    simp only [h1, h2, hfa, ↓reduceIte]
    exact pc_nan_ends
  · exfalso
    have hw := pc_exc_word hi.excOK hp hpw
    exact hx (pc_exc_dom hi.excOK hp hw).1

/-- **The interval CellPoly `sinpif` keeps the interval promise in every mode.** -/
theorem pcInSinFn_spec {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK false P c cs N ε 0x31000000 E near hard skip)
    (hax : Mathri.TMD.PifCell (fun v => Real.sin (Real.pi * v)) 0 (2 ^ 22) 2 near)
    {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash} (hi : PCExcIn false 0x31000000 E hard EIn near H)
    (name : String) (m : Mode) : SinPiSpec32In ((pcInSinFn P EIn H name).runM m) := by
  rw [funext (pcInSinFn_runM m P hi.hashOK name)]
  exact ⟨fun _ hx hni => pcInSinF_acc h hax hi m hx hni, fun _ hx _ hn => pcInSinF_int hi P m hx hn,
    fun _ hx => pcInSinF_nan hi P m hx⟩

/-! ## `cospif` -/

/-- **The tiny inputs**: the ends of `1 - 2^-31`, `[1⁻, 1]`, enclose `cos(πx)`. -/
theorem pcCos_tiny_in (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (ha0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x387fffff) :
    F32.EnclX (F32.tail2FM m (f64w wPCCos1)).1 (F32.tail2FM m (f64w wPCCos1)).2.1
      (Real.cos (Real.pi * F32.val x)) := by
  have hX0 : F32.val x ≠ 0 := fun e => by rw [(pc_zero_word hx).1 e] at ha0; exact absurd ha0 (by omega)
  have hA1 : |F32.val x| < 2 ^ (-14 : ℤ) := by
    rw [← wordAbs_14]; exact pc_lt_word hx (by norm_num) (by omega)
  have hA1' : |F32.val x| < 1 / 2 ^ 14 := by
    rw [show (1 : ℝ) / 2 ^ 14 = 2 ^ (-14 : ℤ) by norm_num]; exact hA1
  obtain ⟨zf, zv⟩ : Fin64 (f64w wPCCos1) ∧ val (f64w wPCCos1) = (2147483647 / 2147483648 : ℚ) :=
    of_decodes (by decide +kernel)
  have g1 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by norm_num [F32.g25]
  have g2 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by norm_num [F32.g25]
  have hc1 : Real.cos (Real.pi * F32.val x) < 1 := by
    have hpi := Real.pi_pos
    have hpi4 := Real.pi_lt_d2
    have hle := Real.cos_le_one (Real.pi * F32.val x)
    refine lt_of_le_of_ne hle fun e => ?_
    have hb : |Real.pi * F32.val x| < Real.pi := by
      rw [abs_mul, abs_of_pos hpi]
      have : |F32.val x| < 1 := by linarith only [hA1']
      nlinarith [abs_nonneg (F32.val x)]
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 e
    rcases mul_eq_zero.1 this with h | h
    · exact hpi.ne' h
    · exact hX0 h
  have hc0 : 1 - 1 / 2 ^ 25 < Real.cos (Real.pi * F32.val x) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi * F32.val x)
    have hsq : (Real.pi * F32.val x) ^ 2 < 16 / 2 ^ 28 := by
      rw [mul_pow, ← sq_abs (F32.val x)]
      have h1 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have h2 : |F32.val x| ^ 2 < 1 / 2 ^ 28 := by
        have := abs_nonneg (F32.val x)
        nlinarith
      nlinarith [sq_nonneg Real.pi, sq_nonneg (|F32.val x|)]
    linarith
  have hcp : 0 < Real.cos (Real.pi * F32.val x) := lt_trans (by norm_num) hc0
  have hzp : (0 : ℝ) < val (f64w wPCCos1) := by rw [zv]; norm_num
  rw [← abs_of_pos hcp] at hc0 hc1
  rw [← abs_of_pos hzp] at zv
  refine F32.tail2M_enclX_cell_signed m zf (n := 127 * 2 ^ 24 - 1) (by rw [zv, F32.maxR,
      F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num)
    (le_trans (by norm_num) hc0.le)
    ⟨fun e => absurd e (not_lt.2 hzp.le), fun e => absurd e (not_lt.2 hcp.le)⟩
    ?_ ?_ (by rw [g1]; exact hc0) (by rw [g2]; exact hc1)
  · rw [g1, zv]; norm_num
  · rw [g2, zv]; norm_num

set_option maxHeartbeats 1000000 in
/-- **Off the half-integers.** -/
theorem pcInCosF_acc {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK true P c cs N ε 0x38800000 E near hard skip)
    (hax : Mathri.TMD.PifCell (fun v => Real.cos (Real.pi * v)) (2 ^ (-14 : ℤ)) (2 ^ 22) 2 near)
    {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash} (hi : PCExcIn true 0x38800000 E hard EIn near H)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hnh : ∀ n : ℤ, F32.val x ≠ n + 1 / 2) :
    F32.EnclX (pcInCosF m P EIn x).1 (pcInCosF m P EIn x).2.1 (Real.cos (Real.pi * F32.val x)) := by
  have hfa : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := (pc_fin_word x).1 hx
  have hFa : |Real.cos (Real.pi * |F32.val x|)| = |Real.cos (Real.pi * F32.val x)| := by
    rw [pc_cos_abs]
  unfold pcInCosF
  rcases pcExcIn_cases m EIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcInCosC m P x) with
    ⟨he, hE⟩ | ⟨p, hp, hpw, he⟩
  · rw [he, pcInCosC_eq]
    by_cases ht : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x387fffff
    · simp only [ht, and_self, ↓reduceIte]
      exact pcCos_tiny_in m hx ht.1 ht.2
    simp only [ht, ↓reduceIte]
    by_cases h23 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000
    · simp only [h23, ↓reduceIte]
      have h0w : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 ∨
          0x38800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
      have hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| := by
        rcases h0w with h0 | h0
        · left; rw [(pc_zero_word hx).2 h0, abs_zero]
        · right
          have := pc_ge_word hx (by norm_num) h0
          rw [wordAbs_14] at this
          exact le_trans (by norm_num) this
      have h23' : |F32.val x| < 2 ^ 23 := by
        rw [← wordAbs_23]; exact pc_lt_word hx (by norm_num) h23
      obtain ⟨hrf, hr0, hr1, hk, ⟨K, hK, hrK⟩, hcos⟩ := pcCos_path m hx hA h23'
      have hrK' : val (pcRC m x) = pcRR true (|F32.val x| - K) := by
        rw [hrK]; simp [pcRR]
      by_cases hi' : ∃ n : ℤ, F32.val x = n
      · -- an integer: `r = 1/2`, `±1`
        obtain ⟨n, hn⟩ := hi'
        have hr12 : val (pcRC m x) = 1 / 2 := by
          rw [hrK']; exact (pcRR_int hK (n := |n|) (by rw [hn, Int.cast_abs])).2
        rw [pcBranchIn_one m P hrf hr12]
        refine pcBoth_one _ ?_
        rw [hcos, hr12, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
      · push Not at hi'
        have hh : ∀ k : ℤ, 2 * F32.val x ≠ k := by
          intro k hk
          rcases Int.emod_two_eq_zero_or_one k with e | e
          · exact hi' (k / 2) (by
              have : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by
                exact_mod_cast (show k = 2 * (k / 2) by omega)
              linarith)
          · exact hnh (k / 2) (by
              have : (k : ℝ) = 1 + 2 * ((k / 2 : ℤ) : ℝ) := by
                exact_mod_cast (show k = 1 + 2 * (k / 2) by omega)
              linarith)
        obtain ⟨hp0, hp1⟩ := pcRR_strict true hK (fun k e => by
          have := pc_abs_nonhalf hh k; push_cast at this; exact this e)
        rw [← hrK'] at hp0 hp1
        rw [pcBranchIn_ker m P hrf hp0 hp1]
        have hX0 : F32.val x ≠ 0 := fun e => hi' 0 (by rw [e]; simp)
        have hlo : 2 ^ (-14 : ℤ) ≤ |F32.val x| := by
          rcases h0w with h0 | h0
          · exact absurd ((pc_zero_word hx).2 h0) hX0
          · rw [← wordAbs_14]; exact pc_ge_word hx (by norm_num) h0
        have h22 : |F32.val x| < 2 ^ 22 := by
          by_contra hc
          obtain ⟨k, hk'⟩ := pc_half_of_big hx (not_lt.1 hc)
          exact hh k hk'
        exact pc_kernel_in (cos := true) h hax hi m hx (fun p hp => hE p hp) hFa (abs_pos.2 hX0)
          hlo h22 (pc_abs_nonhalf hh) hrf (pc_r52 hp0 hk) hr1 ⟨K, hK, hrK'⟩ hcos
    · simp only [h23, ↓reduceIte]
      by_cases h24 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000
      · simp only [h24, ↓reduceIte]
        exact pcBoth_one _ (pc_cos_23 hx (by omega) h24)
      · simp only [h24, hfa, ↓reduceIte]
        rw [pc_one_word]
        refine pcBoth_one _ ?_
        have hb := pc_ge_word hx (by norm_num) (not_lt.1 h24)
        rw [wordAbs_24] at hb
        obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 (by
          rw [show (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 by norm_num]; exact hb)
        rw [hn, show Real.pi * (n * 2 ^ ((24 : ℤ) - 23)) = (n : ℝ) * (2 * Real.pi) by
          norm_num; ring, Real.cos_int_mul_two_pi]
        simp [pcSgn]
  · -- an exception
    rw [he]
    have hw := pc_exc_word hi.excOK hp hpw
    obtain ⟨-, hlo, h22w, hnh'⟩ := pc_exc_dom hi.excOK hp hw
    have hlo' : 2 ^ (-14 : ℤ) ≤ |F32.val x| := by
      rw [← wordAbs_14]; exact pc_ge_word hx (by norm_num) hlo
    have hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| :=
      Or.inr (le_trans (by norm_num) hlo')
    have h22 : |F32.val x| < 2 ^ 22 := by
      rw [← wordAbs_22]; exact pc_lt_word hx (by norm_num) h22w
    have h23' : |F32.val x| < 2 ^ 23 := by linarith only [h22]
    obtain ⟨hrf, hr0, hr1, hk, ⟨K, hK, hrK⟩, hcos⟩ := pcCos_path m hx hA h23'
    have hrK' : val (pcRC m x) = pcRR true (|F32.val x| - K) := by
      rw [hrK]; simp [pcRR]
    obtain ⟨hp0, -⟩ := pcRR_strict true hK (fun k e => by
      have := pc_abs_nonhalf hnh' k; push_cast at this; exact this e)
    rw [← hrK'] at hp0
    have hA0 : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) hlo'
    exact pc_exc_in (cos := true) hi hax m hx hp hw hFa hA0 hlo' h22 (pc_abs_nonhalf hnh')
      (pc_r52 hp0 hk) hr1 hcos

set_option maxHeartbeats 1000000 in
/-- **At the half-integers**: `+0` at both ends. -/
theorem pcInCosF_half {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash} (hi : PCExcIn true 0x38800000 E hard EIn near H)
    (P : PCPoly) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (pcInCosF m P EIn x).1 = 0 ∧
      ExecFloat.Binary.toNatBits (pcInCosF m P EIn x).2.1 = 0 := by
  have hA : |F32.val x| = ((if 0 ≤ n then n else -n - 1 : ℤ) : ℝ) + 1 / 2 := by
    rw [hn]
    split_ifs with h0
    · rw [abs_of_nonneg (by have : (0 : ℝ) ≤ n := by exact_mod_cast h0
                            linarith)]
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]; push_cast; ring
  have hA2 : 1 / 2 ≤ |F32.val x| := by
    rw [hA]
    have : (0 : ℝ) ≤ ((if 0 ≤ n then n else -n - 1 : ℤ) : ℝ) := by
      exact_mod_cast (show 0 ≤ (if 0 ≤ n then n else -n - 1) by split_ifs <;> omega)
    linarith
  unfold pcInCosF
  rcases pcExcIn_cases m EIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcInCosC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, pcInCosC_eq]
    have ht : ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x387fffff) := by
      rintro ⟨-, h1⟩
      have t1 := pc_lt_word hx (c := 0x38800000) (by norm_num) (by omega)
      rw [wordAbs_14, show (2 : ℝ) ^ (-14 : ℤ) = 1 / 2 ^ 14 by norm_num] at t1
      linarith only [t1, hA2]
    have h23 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 := by
      by_contra hc
      have := pc_ge_word hx (by norm_num) (not_lt.1 hc)
      rw [wordAbs_23] at this
      obtain ⟨k, hk⟩ := pc_int_of_big hx this
      rw [hn] at hk
      have : ((2 * n + 1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective this
      omega
    simp only [ht, h23, ↓reduceIte]
    have hA' : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| :=
      Or.inr (le_trans (by norm_num) hA2)
    have h23' : |F32.val x| < 2 ^ 23 := by
      rw [← wordAbs_23]; exact pc_lt_word hx (by norm_num) h23
    obtain ⟨hrf, -, -, -, ⟨K, hK, hrK⟩, -⟩ := pcCos_path m hx hA' h23'
    have hr0 : val (pcRC m x) = 0 := by
      rw [hrK]
      have := (pcRR_half hK hA).2
      simpa [pcRR] using this
    rw [pcBranchIn_zero m P hrf hr0]
    exact ⟨rfl, rfl⟩
  · exfalso
    have hw := pc_exc_word hi.excOK hp hpw
    obtain ⟨-, -, -, hnh⟩ := pc_exc_dom hi.excOK hp hw
    exact hnh (2 * n + 1) (by rw [hn]; push_cast; ring)

/-- **NaN and the infinities** give NaN at both ends. -/
theorem pcInCosF_nan {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash} {cos : Bool} {lo : ℕ}
    (hi : PCExcIn cos lo E hard EIn near H) (P : PCPoly) (m : Mode)
    {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (pcInCosF m P EIn x).1 = true ∧
      ExecFloat.Binary.isNaN (pcInCosF m P EIn x).2.1 = true := by
  have hfa : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := fun e => hx ((pc_fin_word x).2 e)
  unfold pcInCosF
  rcases pcExcIn_cases m EIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcInCosC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, pcInCosC_eq]
    have h1 : ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x387fffff) := by omega
    have h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 := by omega
    have h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := by omega
    simp only [h1, h2, h3, hfa, ↓reduceIte]
    exact pc_nan_ends
  · exfalso
    have hw := pc_exc_word hi.excOK hp hpw
    exact hx (pc_exc_dom hi.excOK hp hw).1

/-- **The interval CellPoly `cospif` keeps the interval promise in every mode.** -/
theorem pcInCosFn_spec {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK true P c cs N ε 0x38800000 E near hard skip)
    (hax : Mathri.TMD.PifCell (fun v => Real.cos (Real.pi * v)) (2 ^ (-14 : ℤ)) (2 ^ 22) 2 near)
    {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash} (hi : PCExcIn true 0x38800000 E hard EIn near H)
    (name : String) (m : Mode) : CosPiSpec32In ((pcInCosFn P EIn H name).runM m) := by
  rw [funext (pcInCosFn_runM m P hi.hashOK name)]
  exact ⟨fun _ hx hnh => pcInCosF_acc h hax hi m hx hnh, fun _ hx _ hn => pcInCosF_half hi P m hx hn,
    fun _ hx => pcInCosF_nan hi P m hx⟩

end Mathri.Pi
