/-
**The CellPoly `sinpif` keeps its promise in every rounding mode** (`pcSinF_spec`), under
`Mathri.TMD.sinpif_cell` and the checks of `PCOK`:

* off the integers: the exceptions (`pc_exc`), the tiny inputs (`pcSin_tiny`), `±1` at the
  half-integers (`r = 1/2`), the kernel elsewhere (`pc_kernel`, `0 < r < 1/2`); from `2^22` up
  every binary32 is a multiple of `1/2`, from `2^23` up an integer;
* at the integers: `r = 0` gives the zero with the sign of `x`, as do the values from `2^23` up;
* NaN for NaN and the infinities.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Tiny
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- What `sinpif` promises in the mode `m`: the rounding of `sin(πx)` in `m` off the integers
(`F32.IsRound`), the zero with the sign of `x` at the integers, NaN for NaN and the infinities. -/
def SinPiSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ n) →
    F32.IsRound m (Real.sin (Real.pi * F32.val x)) (f x)) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n →
    ExecFloat.Binary.toNatBits (f x) = zeroOf32 x) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The constants `0` and `1/2` of the branch. -/
theorem pc_zero_half : (Fin64 (ExecFloat.Binary.ofNatBits 0 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0) ∧
    (Fin64 (f64w wPCHalf) ∧ val (f64w wPCHalf) = 1 / 2) := by
  refine ⟨?_, ?_⟩
  · have h := of_decodes (w := 0) (q := 0) (by decide +kernel)
    push_cast at h; exact h
  · have h := of_decodes (w := wPCHalf) (q := 1 / 2) (by decide +kernel)
    push_cast at h; exact h

/-- The branch at `0 < r < 1/2`: the kernel. -/
theorem pcBranch_ker (m : Mode) (P : PCPoly) {r : Binary64} (hr : Fin64 r) (h0 : 0 < val r)
    (h1 : val r < 1 / 2) (sg : BitVec 32) (zero : Binary32) :
    pcBranch m P r sg zero = rndM m (pcSigned sg (pcKer m (f64w P.c) (P.cs.map f64w) r)) := by
  obtain ⟨⟨z0f, z0v⟩, ⟨hhf, hhv⟩⟩ := pc_zero_half
  unfold pcBranch
  simp only [lt_iff z0f hr, lt_iff hr hhf, z0v, hhv, h0, h1, ↓reduceIte]

/-- The branch at `r = 1/2`: `±1`. -/
theorem pcBranch_one (m : Mode) (P : PCPoly) {r : Binary64} (hr : Fin64 r) (h1 : val r = 1 / 2)
    (sg : BitVec 32) (zero : Binary32) : pcBranch m P r sg zero = pcOne sg := by
  obtain ⟨⟨z0f, z0v⟩, ⟨hhf, hhv⟩⟩ := pc_zero_half
  unfold pcBranch
  have a : (0 : ℝ) < 1 / 2 := by norm_num
  simp only [lt_iff z0f hr, lt_iff hr hhf, z0v, hhv, h1, a, lt_irrefl, ↓reduceIte]

/-- The branch at `r = 0`: `zero`. -/
theorem pcBranch_zero (m : Mode) (P : PCPoly) {r : Binary64} (hr : Fin64 r) (h0 : val r = 0)
    (sg : BitVec 32) (zero : Binary32) : pcBranch m P r sg zero = zero := by
  obtain ⟨⟨z0f, z0v⟩, -⟩ := pc_zero_half
  unfold pcBranch
  simp only [lt_iff z0f hr, z0v, h0, lt_irrefl, ↓reduceIte]

/-- `sinpif`'s core by the word `a` of `|x|`. -/
theorem pcSinC_eq (m : Mode) (P : PCPoly) (x : Binary32) :
    pcSinC m P x =
      if 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff then
        rndM m (mul64M m (extM m x) (f64w wPCPi))
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 then
        pcBranch m P (pcRS m x) (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
          (ExecFloat.Binary.ofNatBits
            (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat)
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 then
        ExecFloat.Binary.ofNatBits
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32).toNat
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
  unfold pcSinC
  simp only [show (0x30ffffff#32).toNat = 0x30ffffff from rfl,
    pc_tiny_word x 0x30ffffff (by norm_num), pc_ax, show (0x4b000000#32).toNat = 0x4b000000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl]

/-- `|sin(π|x|)| = |sin(πx)|`. -/
theorem pc_sin_abs (X : ℝ) : |Real.sin (Real.pi * |X|)| = |Real.sin (Real.pi * X)| := by
  rcases abs_choice X with e | e <;> rw [e]
  rw [mul_neg, Real.sin_neg, abs_neg]

/-- The word of an exception is that of `x`. -/
theorem pc_exc_word {lo : ℕ} {near E : List (ℕ × ℕ)} (h : pcExcOK lo near E = true)
    {p : ℕ × ℕ} (hp : p ∈ E) {x : Binary32}
    (hw : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 32 p.1) :
    ExecFloat.Binary.toNatBits x = p.1 := by
  have he := all_mem h hp
  simp only [pcDom, Bool.and_eq_true, decide_eq_true_eq] at he
  have h1 : p.1 < 2 ^ 32 := he.1.1.1.1
  have := congrArg BitVec.toNat hw
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x),
    Nat.mod_eq_of_lt h1] at this

/-- The facts of `pcDom` at `x`. -/
theorem pc_exc_dom {lo : ℕ} {near E : List (ℕ × ℕ)} (h : pcExcOK lo near E = true)
    {p : ℕ × ℕ} (hp : p ∈ E) {x : Binary32} (hw : ExecFloat.Binary.toNatBits x = p.1) :
    F32.Fin32 x ∧ lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4a800000 ∧ ∀ k : ℤ, 2 * F32.val x ≠ k := by
  have he := all_mem h hp
  simp only [Bool.and_eq_true] at he
  rw [← hw] at he
  exact pcDom_spec he.1

/-- `2|x|` is no integer when `2x` is none. -/
theorem pc_abs_nonhalf {X : ℝ} (h : ∀ k : ℤ, 2 * X ≠ k) : ∀ k : ℤ, ((2 : ℕ) : ℝ) * |X| ≠ k := by
  intro k hk
  rcases abs_choice X with e | e <;> rw [e] at hk
  · exact h k (by exact_mod_cast hk)
  · exact h (-k) (by push_cast at hk ⊢; linarith)

/-- `r ≥ 2^-52` from `r = k·2^-52 > 0`. -/
theorem pc_r52 {r : ℝ} (h0 : 0 < r) (hk : ∃ k : ℤ, r = k * 2 ^ (-52 : ℤ)) :
    2 ^ (-52 : ℤ) ≤ r := by
  obtain ⟨k, rfl⟩ := hk
  have hp : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  have : (0 : ℝ) < k := by
    by_contra hc; push Not at hc; nlinarith
  have : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by exact_mod_cast this)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Off the integers.** -/
theorem pcSinF_acc {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK false P c cs N ε 0x31000000 E near hard skip)
    (hax : Mathri.TMD.PifCell (fun v => Real.sin (Real.pi * v)) 0 (2 ^ 22) 2 near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hni : ∀ n : ℤ, F32.val x ≠ n) :
    F32.IsRound m (Real.sin (Real.pi * F32.val x)) (pcSinF m P E x) := by
  have hfa : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := (pc_fin_word x).1 hx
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
  unfold pcSinF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcSinC m P x) with
    ⟨he, hE⟩ | ⟨p, hp, hpw, he⟩
  · rw [he, pcSinC_eq]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff
    · simp only [ha0, ht, and_self, ↓reduceIte]
      exact pcSin_tiny hax h.tinyOK m hx ha0 ht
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
      rw [pcBranch_one m P hrf hr12]
      refine pcOne_isRound m _ ?_
      rw [hsin, hr12, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    · push Not at hh
      obtain ⟨hp0, hp1⟩ := pcRR_strict false hK (fun k e => by
        rcases abs_choice (F32.val x) with e' | e' <;> rw [e'] at e
        · exact hh k e
        · exact hh (-k) (by push_cast; linarith))
      rw [← hrK'] at hp0 hp1
      rw [pcBranch_ker m P hrf hp0 hp1]
      have h22 : |F32.val x| < 2 ^ 22 := by
        by_contra hc
        obtain ⟨k, hk'⟩ := pc_half_of_big hx (not_lt.1 hc)
        exact hh k hk'
      exact pc_kernel (cos := false) h hax m hx hE hFa hA0 hA0.le h22 (pc_abs_nonhalf hh) hrf
        (pc_r52 hp0 hk) hr1 ⟨K, hK, hrK'⟩ hsin
  · -- an exception
    rw [he]
    have hw := pc_exc_word h.excOK hp hpw
    obtain ⟨-, hlo, h22w, hnh⟩ := pc_exc_dom h.excOK hp hw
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
    exact pc_exc (cos := false) h hax m hx hp hw hFa hA0 hA0.le h22 (pc_abs_nonhalf hnh) hp0 hr1
      hsin

set_option maxHeartbeats 1000000 in
/-- **At the integers**: the zero with the sign of `x`. -/
theorem pcSinF_int {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK false P c cs N ε 0x31000000 E near hard skip) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (pcSinF m P E x) = zeroOf32 x := by
  have hfa : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := (pc_fin_word x).1 hx
  unfold pcSinF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcSinC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, pcSinC_eq]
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
      rw [pcBranch_zero m P hrf hr0]
      exact pc_zero_of x
    · simp only [h23, hfa, ↓reduceIte]
      exact pc_zero_of x
  · exfalso
    have hw := pc_exc_word h.excOK hp hpw
    obtain ⟨-, -, -, hnh⟩ := pc_exc_dom h.excOK hp hw
    exact hnh (2 * n) (by rw [hn]; push_cast; ring)

/-- **NaN and the infinities** give NaN. -/
theorem pcSinF_nan {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK false P c cs N ε 0x31000000 E near hard skip) (m : Mode)
    {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (pcSinF m P E x) = true := by
  have hfa : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := fun e => hx ((pc_fin_word x).2 e)
  unfold pcSinF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcSinC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, pcSinC_eq]
    have h1 : ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff) := by omega
    have h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 := by omega
    simp only [h1, h2, hfa, ↓reduceIte]
    decide +kernel
  · exfalso
    have hw := pc_exc_word h.excOK hp hpw
    exact hx (pc_exc_dom h.excOK hp hw).1

/-- **The CellPoly `sinpif` keeps its promise in every mode.** -/
theorem pcSinF_spec {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK false P c cs N ε 0x31000000 E near hard skip)
    (hax : Mathri.TMD.PifCell (fun v => Real.sin (Real.pi * v)) 0 (2 ^ 22) 2 near) (m : Mode) :
    SinPiSpec32RM m (pcSinF m P E) :=
  ⟨fun _ hx hni => pcSinF_acc h hax m hx hni, fun _ hx _ hn => pcSinF_int h m hx hn,
    fun _ hx => pcSinF_nan h m hx⟩

/-- A binary32 rounding to nearest of a value of magnitude at most 1 is `Acc32 none`. -/
theorem pc_acc_of_isRound {v : ℝ} (hv : |v| ≤ 1) {y : Binary32}
    (h : F32.IsRound .nearest v y) : Acc32 none y v := by
  have h1 : Model.roundAt F32.fmt (1 : ℝ) .nearest = 1 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨1, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h2 : Model.roundAt F32.fmt (-1 : ℝ) .nearest = -1 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨-1, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  obtain ⟨a1, a2⟩ := abs_le.1 hv
  have r1 := h1 ▸ Model.roundAt_mono F32.fmt a2 .nearest
  have r2 := h2 ▸ Model.roundAt_mono F32.fmt a1 .nearest
  have hle : |Model.roundAt F32.fmt v .nearest| ≤ F32.maxR := by
    have : (1 : ℝ) ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num
    exact (abs_le.2 ⟨by linarith, by linarith⟩)
  unfold F32.IsRound at h
  simp only [hle, ↓reduceIte] at h
  exact ⟨h.1, h.2.1⟩

/-- **Round-to-nearest**: `sinpif`'s promise in `.nearest` gives the family's `.cr` promise. -/
theorem sinPiSpec32_of_RM {f : Binary32 → Binary32} (h : SinPiSpec32RM .nearest f) :
    SinPiSpec32 f none :=
  ⟨fun x hx hni => pc_acc_of_isRound (Real.abs_sin_le_one _) (h.1 x hx hni), h.2.1, h.2.2⟩

end Mathri.Pi
