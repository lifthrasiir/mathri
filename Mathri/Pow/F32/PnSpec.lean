/-
The binary32 powers within `2^N` ulp (`Mathri.Pow.pzG`, `Mathri.Pow.pznG`) against their
promises.

On the fast path (`pz_fast`), `x` is positive, normal and not `1`, and `y` finite. The `log2`
kernel is within `ρ·|log2 x|` of `log2 x` (`PzLog`, from a bound in ulps by `pzLog_of_ulp`), the
product `t = y·L` is one rounding, `|t| < 125`, and the fast path of `exp2f_pN` is within `ε·2^t` of
`2^t` (`Mathri.Exp2.e2pFastL_spec`); `pz_real` then bounds the result relatively, and
`PzBound` turns that into `2^N` ulp. Every other input runs the faithful fallback, whose special
values are those of Annex F and which is within an ulp (`pzG_powf`, `pzG_powrf`, `pznG_pownf`).
-/
module

public import Mathri.Pow.F32.PnFn
public import Mathri.Pow.F32.PnErr
public import Mathri.Pow.Spec
public import Mathri.Exp2.F32.PnRed
public import Mathri.Log2.F32.P1.Red
import Mathri.F32.Class
import Mathri.Pow.F32.Shell

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats

/-! ## The kernels' promises -/

/-- The `log2` kernel, relatively within `ρ` on positive normal `x ≠ 1`. -/
def PzLog (Lg : Binary32 → Binary32) (ρ : ℝ) : Prop :=
  ∀ x : Binary32, 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x < 0x7f800000 →
    val x ≠ 1 → Fin32 (Lg x) ∧
      |val (Lg x) - Real.log (val x) / Real.log 2| ≤ ρ * |Real.log (val x) / Real.log 2|

/-- The `2^r` kernel, relatively within `ε` on `|r| ≤ 1/2`. -/
def PzKer (K : Binary32 → Binary32) (ε : ℝ) : Prop :=
  ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
    Fin32 (K r) ∧ |val (K r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r

/-- The numbers of an instance within `2^N` ulp. -/
structure PzBound (ρ ε : ℝ) (N : ℤ) : Prop where
  ρ0 : 0 ≤ ρ
  ρ1 : ρ ≤ 1 / 2 ^ 10
  ε0 : 0 ≤ ε
  ε8 : ε ≤ 1 / 2 ^ 8
  N0 : 0 ≤ N
  a : ∃ a : ℝ, 6931472 / 10 ^ 7 * (126 * (ρ + 1 / 2 ^ 24)) ≤ a ∧ a ≤ 1 ∧
    ε * (1 + a + a ^ 2) + a + a ^ 2 ≤ 2 ^ N * 2 ^ (-24 : ℤ)

/-- A positive normal word has a positive value. -/
private theorem pz_pos {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) : Fin32 x ∧ 0 < val x := by
  obtain ⟨hf, hv⟩ := Mathri.Log2.f32_self h1 h2
  refine ⟨hf, ?_⟩
  rw [hv, Mathri.Log2.wordAbs32]
  exact mul_pos (by positivity) (zpow_pos (by norm_num) _)

/-- A bound in ulps on `log2` is a relative one, `2^NL·2^-23`. -/
theorem pzLog_of_ulp {Lg : Binary32 → Binary32} {NL : ℕ}
    (h : ∀ x : Binary32, 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x →
      ExecFloat.Binary.toNatBits x < 0x7f800000 → Fin32 (Lg x) ∧
        |val (Lg x) - Real.log (val x) / Real.log 2| ≤
          2 ^ (NL : ℤ) * ulp (Real.log (val x) / Real.log 2)) :
    PzLog Lg (2 ^ (NL : ℤ) * 2 ^ (-23 : ℤ)) := by
  intro x h1 h2 hx1
  obtain ⟨hf, hb⟩ := h x h1 h2
  refine ⟨hf, hb.trans ?_⟩
  obtain ⟨fx, hx0⟩ := pz_pos h1 h2
  have hl := abs_log_ne_one32 fx hx0 hx1
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2' := Real.log_two_lt_d9
  have hlx : (2 : ℝ) ^ (-126 : ℤ) ≤ |Real.log (val x) / Real.log 2| := by
    rw [abs_div, abs_of_pos hL2, le_div_iff₀ hL2]
    have : (2 : ℝ) ^ (-126 : ℤ) * Real.log 2 ≤ 1 / 2 ^ 25 := by
      have : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 2 ^ 26 := by norm_num
      nlinarith only [this, hL2, hL2']
    exact this.trans hl
  have hu := ulp_le_rel32 hlx
  calc 2 ^ (NL : ℤ) * ulp (Real.log (val x) / Real.log 2)
      ≤ 2 ^ (NL : ℤ) * (2 ^ (-23 : ℤ) * |Real.log (val x) / Real.log 2|) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 2 ^ (NL : ℤ) * 2 ^ (-23 : ℤ) * |Real.log (val x) / Real.log 2| := by ring

/-! ## The tests -/

private theorem fast_or3 {a b c : BitVec 32} {K : Nat} (h : (a ||| b ||| c).toNat < K) :
    a.toNat < K ∧ b.toNat < K ∧ c.toNat < K := by
  simp only [BitVec.toNat_or] at h
  exact ⟨lt_of_le_of_lt (Nat.left_le_or.trans Nat.left_le_or) h,
    lt_of_le_of_lt (Nat.right_le_or.trans Nat.left_le_or) h, lt_of_le_of_lt Nat.right_le_or h⟩

private theorem mask_lt {p : Prop} [Decidable p]
    (h : (if p then 0xffffffff#32 else 0#32).toNat < (0x7f000000#32).toNat) : ¬p := by
  intro hp; rw [ite_eq_left hp] at h; exact absurd h (by decide)

/-- What the fast test says. -/
theorem pzTestW_bits {x y : Binary32} (h : pzTestW (wordOf x) (wordOf y) = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 ∧
      ExecFloat.Binary.toNatBits x ≠ 0x3f800000 ∧ 0x0d800000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x7b800000 := by
  simp only [pzTestW, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := fast_or3 h
  have hx := wordOf_toNat x
  have hy := ax_toNat y
  have m := mask_lt h3
  have m2 : ((wordOf y &&& 0x7fffffff#32) - 0x0d800000#32).toNat < (0x6e000000#32).toNat := by
    by_contra hc
    simp only [hc, ite_false] at h2
    exact absurd h2 (by decide)
  rw [BitVec.toNat_sub, hx] at h1
  rw [BitVec.toNat_sub, hy] at m2
  simp only [BitVec.toNat_ofNat] at h1 m2
  have hb := bits32_lt x
  have hyb : ExecFloat.Binary.toNatBits y % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  refine ⟨by omega, by omega, fun e => m (BitVec.eq_of_toNat_eq (by rw [hx, e]; rfl)), by omega,
    by omega⟩

theorem pzTestNW_bits {x : Binary32} (h : pzTestNW (wordOf x) = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 ∧
      ExecFloat.Binary.toNatBits x ≠ 0x3f800000 := by
  simp only [pzTestNW, decide_eq_true_eq, BitVec.toNat_or] at h
  have h1 := lt_of_le_of_lt Nat.left_le_or h
  have h2 := lt_of_le_of_lt Nat.right_le_or h
  have hx := wordOf_toNat x
  have m := mask_lt h2
  rw [BitVec.toNat_sub, hx] at h1
  simp only [BitVec.toNat_ofNat] at h1
  have hb := bits32_lt x
  exact ⟨by omega, by omega, fun e => m (BitVec.eq_of_toNat_eq (by rw [hx, e]; rfl))⟩

theorem pzSmallN_spec {n : BitVec 64} (h : pzSmallN n = true) : |n.toInt| < 2 ^ 24 := by
  simp only [pzSmallN, decide_eq_true_eq] at h
  rw [BitVec.toNat_add] at h
  have e1 : (0xffffff#64).toNat = 16777215 := rfl
  have e2 : (0x1ffffff#64).toNat = 33554431 := rfl
  rw [e1, e2] at h
  have := n.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs <;> rw [abs_lt] <;> constructor <;> omega

/-- The gate: `t` finite and `|t| < 125`. -/
theorem pzGate_spec {t : Binary32} (h : pzGate t = true) : Fin32 t ∧ |val t| < 125 := by
  simp only [pzGate, decide_eq_true_eq, wordOf] at h
  obtain ⟨hf, hv⟩ := Mathri.Exp2.abs_lt_of_word (x := t) (M := 16384000) (by norm_num) (by norm_num)
    (h.trans_eq rfl)
  exact ⟨hf, hv.trans_eq (by norm_num)⟩

/-- The value of a positive normal word other than that of `1` is not `1`. -/
private theorem pz_ne_one {x : Binary32} (hf : Fin32 x) (h2 : ExecFloat.Binary.toNatBits x < 2 ^ 31)
    (h : ExecFloat.Binary.toNatBits x ≠ 0x3f800000) (hv : 0 < val x) : val x ≠ 1 := by
  intro e
  obtain ⟨hlo, -, hhi⟩ := abs_one_word hf
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt h2
  rw [abs_of_pos hv, e] at hlo hhi
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) (127 * 2 ^ 23) with c | c | c
  · exact absurd (hlo c) (lt_irrefl _)
  · exact h (by omega)
  · exact absurd (hhi c) (lt_irrefl _)

/-! ## The fast path -/

/-- **The fast path**: within `2^N` ulp of `x^y`. -/
theorem pz_fast {Lg K : Binary32 → Binary32} {ρ ε : ℝ} {N : ℤ} (hL : PzLog Lg ρ) (hK : PzKer K ε)
    (hB : PzBound ρ ε N) {x y : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) (hx1 : ExecFloat.Binary.toNatBits x ≠ 0x3f800000)
    (hg : pzGate (y * Lg x) = true) :
    Fin32 (Exp2.e2pFast K (y * Lg x)) ∧
      |val (Exp2.e2pFast K (y * Lg x)) - val x ^ val y| ≤ 2 ^ N * ulp (val x ^ val y) := by
  obtain ⟨fx, hx0⟩ := pz_pos h1 h2
  have hne := pz_ne_one fx (by omega) hx1 hx0
  obtain ⟨fL, hLb⟩ := hL x h1 h2 hne
  obtain ⟨ft, ht⟩ := pzGate_spec hg
  have hm := mul_err ft
  obtain ⟨fE, hE⟩ := Exp2.e2pFastL_spec hB.ε8 hK ft ht
  obtain ⟨a, ha, ha1, hN⟩ := hB.a
  have hr := pz_real hx0 hLb hB.ρ0 hB.ρ1 (by simpa [u, η] using hm) ht hE hB.ε0 ha ha1
  refine ⟨fE, hr.trans ?_⟩
  have hP0 : 0 < val x ^ val y := Real.rpow_pos_of_pos hx0 _
  have hu := ulp_ge (val x ^ val y)
  rw [abs_of_pos hP0] at hu
  calc (ε * (1 + a + a ^ 2) + a + a ^ 2) * val x ^ val y
      ≤ 2 ^ N * 2 ^ (-24 : ℤ) * val x ^ val y := mul_le_mul_of_nonneg_right hN hP0.le
    _ = 2 ^ N * (2 ^ (-24 : ℤ) * val x ^ val y) := by ring
    _ ≤ 2 ^ N * ulp (val x ^ val y) := mul_le_mul_of_nonneg_left hu (by positivity)

/-! ## Within `2^0` ulp is within `2^N` ulp -/

theorem close32_mono {z : Binary32} {r : ℝ} {N : ℤ} (h : Close32 z r 0) (hN : 0 ≤ N) :
    Close32 z r N := by
  have hp : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ N := zpow_le_zpow_right₀ (by norm_num) hN
  have hu : 0 ≤ ulp r := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge r)
  have hm := mul_le_mul_of_nonneg_right hp hu
  rcases h with ⟨hf, hb⟩ | ⟨hz, hb⟩
  · exact Or.inl ⟨hf, hb.trans hm⟩
  · exact Or.inr ⟨hz, by linarith only [hb, hm]⟩

/-! ## The functions -/

private theorem one32 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw32.one : Binary32) =
    0x3f800000 := by decide

/-- **`powf` within `2^N` ulp**, around a faithful `slow`. -/
theorem pzG_powf {Lg K : Binary32 → Binary32} {ρ ε : ℝ} {N : ℤ} (hL : PzLog Lg ρ) (hK : PzKer K ε)
    (hB : PzBound ρ ε N) {slow : Binary32 → Binary32 → Binary32} (hs : PowSpec32 slow 0) :
    PowSpec32 (pzG Lg K slow) N := by
  have hsl : ∀ x y, ¬ (2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 ∧
      ExecFloat.Binary.toNatBits x ≠ 0x3f800000 ∧ 0x0d800000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x7b800000) → pzG Lg K slow x y = slow x y := by
    intro x y hn
    unfold pzG
    rw [ite_eq_right (fun h => hn (pzTestW_bits h))]
  refine ⟨fun x y hd => ?_, ?_⟩
  · unfold pzG
    split_ifs with ht hg
    · obtain ⟨h1, h2, h3, -, -⟩ := pzTestW_bits ht
      exact Or.inl (pz_fast hL hK hB h1 h2 h3 hg)
    · exact close32_mono (hs.1 x y hd) hB.N0
    · exact close32_mono (hs.1 x y hd) hB.N0
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hs.2
    refine ⟨fun x y hz => ?_, fun y => ?_, fun x y hn hz h1 => ?_, fun x y hz hn hz' => ?_,
      fun x y hi hf h0 => ?_, fun x y hi hn hz => ?_, fun x y hf h0 hfy hi => ?_⟩
    · rw [hsl x y (fun h => by have := word_zero hz.1 hz.2; omega)]; exact e1 x y hz
    · rw [hsl _ y (fun h => h.2.2.1 one32)]; exact e2 y
    · rw [hsl x y (fun h => by
        rcases hn with hn | hn
        · exact nan_not_fin hn (pz_pos h.1 h.2.1).1
        · exact nan_not_fin hn (fin_of_magword (by omega)))]
      exact e3 x y hn hz h1
    · rw [hsl x y (fun h => by have := (pz_pos h.1 h.2.1).2; rw [hz.2] at this; exact lt_irrefl _ this)]
      exact e4 x y hz hn hz'
    · rw [hsl x y (fun h => by
        exact Bool.false_ne_true (hi.1.symm.trans (fin_of_magword (x := y) (by omega))))]
      exact e5 x y hi hf h0
    · rw [hsl x y (fun h => by
        exact Bool.false_ne_true (hi.1.symm.trans (pz_pos h.1 h.2.1).1))]
      exact e6 x y hi hn hz
    · rw [hsl x y (fun h => by have := (pz_pos h.1 h.2.1).2; linarith only [this, h0])]
      exact e7 x y hf h0 hfy hi

/-- **`powrf` within `2^N` ulp**, around a faithful `slow`. -/
theorem pzG_powrf {Lg K : Binary32 → Binary32} {ρ ε : ℝ} {N : ℤ} (hL : PzLog Lg ρ) (hK : PzKer K ε)
    (hB : PzBound ρ ε N) {slow : Binary32 → Binary32 → Binary32} (hs : PowrSpec32 slow 0) :
    PowrSpec32 (pzG Lg K slow) N := by
  have hsl : ∀ x y, ¬ (2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 ∧
      ExecFloat.Binary.toNatBits x ≠ 0x3f800000 ∧ 0x0d800000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x7b800000) → pzG Lg K slow x y = slow x y := by
    intro x y hn
    unfold pzG
    rw [ite_eq_right (fun h => hn (pzTestW_bits h))]
  have fx : ∀ x : Binary32, 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x →
      ExecFloat.Binary.toNatBits x < 0x7f800000 → Fin32 x ∧ 0 < val x := fun _ h1 h2 => pz_pos h1 h2
  refine ⟨fun x y hd => ?_, ?_⟩
  · unfold pzG
    split_ifs with ht hg
    · obtain ⟨h1, h2, h3, -, -⟩ := pzTestW_bits ht
      exact Or.inl (pz_fast hL hK hB h1 h2 h3 hg)
    · exact close32_mono (hs.1 x y hd) hB.N0
    · exact close32_mono (hs.1 x y hd) hB.N0
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hs.2
    refine ⟨fun x y hn => ?_, fun x y hy hx => ?_, fun x y hx hz => ?_, fun x y hf h0 hz => ?_,
      fun x y hz hn hz' => ?_, fun x y hi hng hn hz => ?_, fun y hi => ?_, fun y hf => ?_,
      fun x y hi hf h0 h1 => ?_⟩
    · rw [hsl x y (fun h => by
        rcases hn with hn | hn
        · exact nan_not_fin hn (fx x h.1 h.2.1).1
        · exact nan_not_fin hn (fin_of_magword (by omega)))]
      exact e1 x y hn
    · rw [hsl x y (fun h => by
        obtain ⟨f1, p1⟩ := fx x h.1 h.2.1
        rcases hx with ⟨-, hx⟩ | ⟨hx, -⟩
        · linarith only [p1, hx]
        · exact Bool.false_ne_true (hx.1.symm.trans f1))]
      exact e2 x y hy hx
    · rw [hsl x y (fun h => by have := word_zero hz.1 hz.2; omega)]; exact e3 x y hx hz
    · rw [hsl x y (fun h => by have := word_zero hz.1 hz.2; omega)]; exact e4 x y hf h0 hz
    · rw [hsl x y (fun h => by have := (fx x h.1 h.2.1).2; rw [hz.2] at this; exact lt_irrefl _ this)]
      exact e5 x y hz hn hz'
    · rw [hsl x y (fun h => by
        exact Bool.false_ne_true (hi.1.symm.trans (fx x h.1 h.2.1).1))]
      exact e6 x y hi hng hn hz
    · rw [hsl _ y (fun h => h.2.2.1 one32)]; exact e7 y hi
    · rw [hsl _ y (fun h => h.2.2.1 one32)]; exact e8 y hf
    · rw [hsl x y (fun h => by
        exact Bool.false_ne_true (hi.1.symm.trans (fin_of_magword (x := y) (by omega))))]
      exact e9 x y hi hf h0 h1

/-- **`pownf` within `2^N` ulp**, around a faithful `slow`. -/
theorem pznG_pownf {Lg K : Binary32 → Binary32} {ρ ε : ℝ} {N : ℤ} (hL : PzLog Lg ρ) (hK : PzKer K ε)
    (hB : PzBound ρ ε N) {slow : Binary32 → BitVec 64 → Binary32} (hs : PownSpec32 slow 0) :
    PownSpec32 (pznG Lg K slow) N := by
  have h0 : ∀ x, pznG Lg K slow x 0#64 = slow x 0#64 := by
    intro x
    have e : slow x 0#64 = ExecFloat.Binary.ofNatBits 0x3f800000 := hs.2.1 x
    unfold pznG
    by_cases ht : pzTestNW (wordOf x) = true
    · rw [ite_eq_left ht, ite_eq_left (decide_eq_true rfl), e]
    · rw [ite_eq_right ht]
  have hsl : ∀ x n, ¬ (2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 ∧
      ExecFloat.Binary.toNatBits x ≠ 0x3f800000 ∧ n ≠ 0#64) → pznG Lg K slow x n = slow x n := by
    intro x n hn
    by_cases hz : n = 0#64
    · rw [hz]; exact h0 x
    unfold pznG
    rw [ite_eq_right (fun h => hn ⟨(pzTestNW_bits h).1, (pzTestNW_bits h).2.1, (pzTestNW_bits h).2.2, hz⟩)]
  refine ⟨fun x n hxf hx0 => ?_, ?_⟩
  · by_cases hz : n = 0#64
    · rw [hz, h0 x]; exact close32_mono (hs.1 x 0#64 hxf hx0) hB.N0
    unfold pznG
    split_ifs with ht hz' hn hg
    · exact absurd (of_decide_eq_true hz') hz
    · obtain ⟨h1, h2, h3⟩ := pzTestNW_bits ht
      have hn' := pzSmallN_spec hn
      obtain ⟨fy, vy⟩ := cvt_spec n
      have hy : val (cvtF n) = (n.toInt : ℝ) := by
        rw [vy, show ((n.toInt : ℤ) : ℝ) = (n.toInt : ℝ) * 2 ^ (0 : ℤ) by simp]
        rw [roundAt_int_mul _ _ hn' (by norm_num)]
      obtain ⟨hf, hb⟩ := pz_fast hL hK hB h1 h2 h3 hg
      rw [hy, Real.rpow_intCast] at hb
      exact Or.inl ⟨hf, hb⟩
    · exact close32_mono (hs.1 x n hxf hx0) hB.N0
    · exact close32_mono (hs.1 x n hxf hx0) hB.N0
    · exact close32_mono (hs.1 x n hxf hx0) hB.N0
  · obtain ⟨e1, e2, e3, e4⟩ := hs.2
    refine ⟨fun x => ?_, fun x n hn h0 => ?_, fun x n hz h0 => ?_, fun x n hi h0 => ?_⟩
    · rw [hsl x 0 (fun h => h.2.2.2 rfl)]; exact e1 x
    · rw [hsl x n (fun h => nan_not_fin hn (pz_pos h.1 h.2.1).1)]; exact e2 x n hn h0
    · rw [hsl x n (fun h => by have := (pz_pos h.1 h.2.1).2; rw [hz.2] at this; exact lt_irrefl _ this)]
      exact e3 x n hz h0
    · rw [hsl x n (fun h => by
        exact Bool.false_ne_true (hi.1.symm.trans (pz_pos h.1 h.2.1).1))]
      exact e4 x n hi h0

end Mathri.Pow
