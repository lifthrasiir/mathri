/-
**The CellPoly `cospif` keeps its promise in every rounding mode** (`pcCosF_spec`), under
`Mathri.TMD.cospif_cell` and the checks of `PCOK`:

* off the half-integers: the exceptions (`pc_exc`); `rnd(1 - 2^-31)` for `0 < |x| < 2^-14`, where
  `cos(πx)` lies in the cell `(1 - 2^-25, 1)`; `±1` at the integers (`r = 1/2`, and the parity
  of the word on `[2^23, 2^24)`, `1` above); the kernel elsewhere (`pc_kernel`);
* at the half-integers: `r = 0` gives `+0`;
* NaN for NaN and the infinities.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.SinSpec
import Mathri.F32.Cmp
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- What `cospif` promises in the mode `m`: the rounding of `cos(πx)` in `m` off the
half-integers, `+0` at them, NaN for NaN and the infinities. -/
def CosPiSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ n + 1 / 2) →
    F32.IsRound m (Real.cos (Real.pi * F32.val x)) (f x)) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x) = 0) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- `cospif`'s core by the word `a` of `|x|`. -/
theorem pcCosC_eq (m : Mode) (P : PCPoly) (x : Binary32) :
    pcCosC m P x =
      if 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x387fffff then
        rndM m (f64w wPCCos1)
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 then
        pcBranch m P (pcRC m x) (pcSgC m x) (ExecFloat.Binary.ofNatBits 0)
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 then
        pcOne (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 1#32)
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 then
        ExecFloat.Binary.ofNatBits 0x3f800000
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
  unfold pcCosC
  simp only [show (0x387fffff#32).toNat = 0x387fffff from rfl,
    pc_tiny_word x 0x387fffff (by norm_num), pc_ax, show (0x4b000000#32).toNat = 0x4b000000 from rfl,
    show (0x4b800000#32).toNat = 0x4b800000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl]

theorem pc_cos_abs (X : ℝ) : Real.cos (Real.pi * |X|) = Real.cos (Real.pi * X) := by
  rcases abs_choice X with e | e <;> rw [e]
  rw [mul_neg, Real.cos_neg]

/-- **The tiny inputs**: `cos(πx)` and `1 - 2^-31` share the cell `(1 - 2^-25, 1)`. -/
theorem pcCos_tiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (ha0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x387fffff) :
    F32.IsRound m (Real.cos (Real.pi * F32.val x)) (rndM m (f64w wPCCos1)) := by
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
  refine isRound_of_cell m zf (by rw [zv, F32.maxR, F32.posMax_eq,
      show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num)
    (n := 127 * 2 ^ 24 - 1) ?_ ?_ (by rw [g1]; exact hc0) (by rw [g2]; exact hc1)
  · rw [g1, zv]; norm_num
  · rw [g2, zv]; norm_num

/-- The parity word of `x` on `[2^23, 2^24)`, and `cos(πx)` there. -/
theorem pc_cos_23 {x : Binary32} (hx : F32.Fin32 x)
    (h1 : 0x4b000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000) :
    Real.cos (Real.pi * F32.val x) =
      pcSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 1#32) := by
  have hw := F32.bits32_lt x
  have he : (ExecFloat.Binary.toNatBits x % 2 ^ 31) / 2 ^ 23 = 150 := by omega
  have hA : |F32.val x| =
      ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 : ℕ) : ℝ) := by
    rw [F32.abs_val_word hx (by omega), F32.wordAbs32, he]; norm_num
  have hb : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 1#32 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#32).toNat = 1 from rfl,
      Nat.and_one_is_mod]
    omega
  generalize hN : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 = N at hA
  have hpar : N % 2 = ExecFloat.Binary.toNatBits x % 2 := by omega
  rw [← pc_cos_abs, hA, hb,
    show Real.pi * ((N : ℕ) : ℝ) = ((N : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_int_mul_pi, zpow_natCast]
  rcases Nat.mod_two_eq_zero_or_one (ExecFloat.Binary.toNatBits x) with e | e
  · rw [e] at hpar ⊢
    rw [Even.neg_one_pow (Nat.even_iff.2 hpar)]
    simp [pcSgn]
  · rw [e] at hpar ⊢
    rw [Odd.neg_one_pow (Nat.odd_iff.2 hpar)]
    simp [pcSgn]

/-- `1` is `pcOne 0`. -/
theorem pc_one_word : (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = pcOne 0#32 := by
  simp [pcOne]

set_option maxHeartbeats 1000000 in
/-- **Off the half-integers.** -/
theorem pcCosF_acc {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK true P c cs N ε 0x38800000 E near hard skip)
    (hax : Mathri.TMD.PifCell (fun v => Real.cos (Real.pi * v)) (2 ^ (-14 : ℤ)) (2 ^ 22) 2 near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hnh : ∀ n : ℤ, F32.val x ≠ n + 1 / 2) :
    F32.IsRound m (Real.cos (Real.pi * F32.val x)) (pcCosF m P E x) := by
  have hfa : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := (pc_fin_word x).1 hx
  have hFa : |Real.cos (Real.pi * |F32.val x|)| = |Real.cos (Real.pi * F32.val x)| := by
    rw [pc_cos_abs]
  unfold pcCosF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcCosC m P x) with
    ⟨he, hE⟩ | ⟨p, hp, hpw, he⟩
  · rw [he, pcCosC_eq]
    by_cases ht : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x387fffff
    · simp only [ht, and_self, ↓reduceIte]
      exact pcCos_tiny m hx ht.1 ht.2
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
      by_cases hi : ∃ n : ℤ, F32.val x = n
      · -- an integer: `r = 1/2`, `±1`
        obtain ⟨n, hn⟩ := hi
        have hr12 : val (pcRC m x) = 1 / 2 := by
          rw [hrK']; exact (pcRR_int hK (n := |n|) (by rw [hn, Int.cast_abs])).2
        rw [pcBranch_one m P hrf hr12]
        refine pcOne_isRound m _ ?_
        rw [hcos, hr12, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
      · push Not at hi
        have hh : ∀ k : ℤ, 2 * F32.val x ≠ k := by
          intro k hk
          rcases Int.emod_two_eq_zero_or_one k with e | e
          · exact hi (k / 2) (by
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
        rw [pcBranch_ker m P hrf hp0 hp1]
        have hX0 : F32.val x ≠ 0 := fun e => hi 0 (by rw [e]; simp)
        have hlo : 2 ^ (-14 : ℤ) ≤ |F32.val x| := by
          rcases h0w with h0 | h0
          · exact absurd ((pc_zero_word hx).2 h0) hX0
          · rw [← wordAbs_14]; exact pc_ge_word hx (by norm_num) h0
        have h22 : |F32.val x| < 2 ^ 22 := by
          by_contra hc
          obtain ⟨k, hk'⟩ := pc_half_of_big hx (not_lt.1 hc)
          exact hh k hk'
        exact pc_kernel (cos := true) h hax m hx hE hFa (abs_pos.2 hX0) hlo h22
          (pc_abs_nonhalf hh) hrf (pc_r52 hp0 hk) hr1 ⟨K, hK, hrK'⟩ hcos
    · simp only [h23, ↓reduceIte]
      by_cases h24 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000
      · simp only [h24, ↓reduceIte]
        exact pcOne_isRound m _ (pc_cos_23 hx (by omega) h24)
      · simp only [h24, hfa, ↓reduceIte]
        rw [pc_one_word]
        refine pcOne_isRound m _ ?_
        have hb := pc_ge_word hx (by norm_num) (not_lt.1 h24)
        rw [wordAbs_24] at hb
        obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 (by
          rw [show (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 by norm_num]; exact hb)
        rw [hn, show Real.pi * (n * 2 ^ ((24 : ℤ) - 23)) = (n : ℝ) * (2 * Real.pi) by
          norm_num; ring, Real.cos_int_mul_two_pi]
        simp [pcSgn]
  · -- an exception
    rw [he]
    have hw := pc_exc_word h.excOK hp hpw
    obtain ⟨-, hlo, h22w, hnh'⟩ := pc_exc_dom h.excOK hp hw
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
    exact pc_exc (cos := true) h hax m hx hp hw hFa hA0 hlo' h22 (pc_abs_nonhalf hnh') hp0 hr1
      hcos

set_option maxHeartbeats 1000000 in
/-- **At the half-integers**: `+0`. -/
theorem pcCosF_half {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK true P c cs N ε 0x38800000 E near hard skip) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (pcCosF m P E x) = 0 := by
  have hfa : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := (pc_fin_word x).1 hx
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
  unfold pcCosF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcCosC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, pcCosC_eq]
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
    rw [pcBranch_zero m P hrf hr0]
    rfl
  · exfalso
    have hw := pc_exc_word h.excOK hp hpw
    obtain ⟨-, -, -, hnh⟩ := pc_exc_dom h.excOK hp hw
    exact hnh (2 * n + 1) (by rw [hn]; push_cast; ring)

/-- **NaN and the infinities** give NaN. -/
theorem pcCosF_nan {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK true P c cs N ε 0x38800000 E near hard skip) (m : Mode)
    {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (pcCosF m P E x) = true := by
  have hfa : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := fun e => hx ((pc_fin_word x).2 e)
  unfold pcCosF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcCosC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, pcCosC_eq]
    have h1 : ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x387fffff) := by omega
    have h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 := by omega
    have h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := by omega
    simp only [h1, h2, h3, hfa, ↓reduceIte]
    decide +kernel
  · exfalso
    have hw := pc_exc_word h.excOK hp hpw
    exact hx (pc_exc_dom h.excOK hp hw).1

/-- **The CellPoly `cospif` keeps its promise in every mode.** -/
theorem pcCosF_spec {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK true P c cs N ε 0x38800000 E near hard skip)
    (hax : Mathri.TMD.PifCell (fun v => Real.cos (Real.pi * v)) (2 ^ (-14 : ℤ)) (2 ^ 22) 2 near)
    (m : Mode) : CosPiSpec32RM m (pcCosF m P E) :=
  ⟨fun _ hx hnh => pcCosF_acc h hax m hx hnh, fun _ hx _ hn => pcCosF_half h m hx hn,
    fun _ hx => pcCosF_nan h m hx⟩

/-- **Round-to-nearest**: `cospif`'s promise in `.nearest` gives the family's `.cr` promise. -/
theorem cosPiSpec32_of_RM {f : Binary32 → Binary32} (h : CosPiSpec32RM .nearest f) :
    CosPiSpec32 f none :=
  ⟨fun x hx hnh => pc_acc_of_isRound (Real.abs_cos_le_one _) (h.1 x hx hnh), h.2.1, h.2.2⟩

end Mathri.Pi
