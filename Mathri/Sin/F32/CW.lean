/-
`sin` on binary32 for `|x| ≤ M`: reduction modulo π by a three-constant Cody–Waite with FMA, an
arbitrary kernel on the reduced argument, and the sign from the parity of the quotient.

    if |x| < T:  return x
    t  = fma(x, 1/π, 0x1.8p23)            -- k = t - 0x1.8p23 is round(x/π), t's low bit its parity
    kf = t - 0x1.8p23                      -- exact
    r  = fma(kf, -P3, fma(kf, -P2, fma(kf, -P1, x)))   -- the innermost FMA is exact
    y  = K(r)
    return y with its sign flipped when t's word is odd

`sinCW_spec` proves the relative error of this program from facts about its constants, the kernel's
own relative error on `[rlo, B]` and the distance `δ` from binary32 values to nonzero multiples
of π. All its other hypotheses are numeric.
-/
module

public import Mathri.Sin.F32.OddPolyIR
import Mathri.Real.SinTaylor
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Sin

open Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- `y`, negated when the word of `t` is odd. -/
def flipSign (y t : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) ^^^
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t) <<< 31)).toNat)

theorem flipSign_eq (y t : Binary32) :
    flipSign y t = if ExecFloat.Binary.toNatBits t % 2 = 1 then -y else y := by
  unfold flipSign
  generalize ExecFloat.Binary.toNatBits t = w
  have hshift : BitVec.ofNat 32 w <<< 31 =
      if w % 2 = 1 then 0x80000000#32 else 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    split_ifs with h <;> simp <;> omega
  rw [hshift]
  split_ifs
  · exact ofNatBits_xor_sign y
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · exact ExecFloat.Binary.ofNatBits_toNatBits y
    · exact (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow

/-- A binary32 value `t` that is the rounding of `z ∈ [10485760, 14680065]` is an integer of the
binade `[2^23, 2^24)`, within `1/2` of `z`. -/
theorem round_to_int {t : Binary32} {z : ℝ} (hfin : Fin32 t) (hval : val t = Model.roundAt fmt z)
    (hzlo : 10485760 ≤ z) (hzhi : z ≤ 14680065) :
    ∃ n : ℤ, val t = n ∧ |(n : ℝ) - z| ≤ 1 / 2 ∧ 8388608 ≤ n ∧ n < 16777216 := by
  -- the nearest integer is a grid point, so the rounded value is at least as close
  obtain ⟨n0, hn0a, hn0b⟩ : ∃ n0 : ℤ, (n0 : ℝ) ≤ z + 1 / 2 ∧ z + 1 / 2 < n0 + 1 :=
    ⟨⌊z + 1 / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have hn0g : OnGrid (n0 : ℝ) := by
    have h1 : (n0 : ℝ) < 16777216 := by linarith
    have h2 : (0 : ℝ) < n0 := by linarith
    have h3 : |n0| < 2 ^ 24 := by
      rw [abs_lt]; constructor
      · have : (0 : ℤ) < n0 := by exact_mod_cast h2
        linarith
      · have : n0 < (16777216 : ℤ) := by exact_mod_cast h1
        norm_num; exact this
    simpa using onGrid_of_int n0 0 h3 (by norm_num)
  have hnear : |val t - z| ≤ 1 / 2 := by
    rw [hval]
    refine (Model.abs_roundAt_sub_le_abs_sub fmt ((onGrid_iff _).2 hn0g) z).trans ?_
    rw [abs_le]; constructor <;> linarith
  -- the rounded value is a grid point of the binade of `2^23`, hence an integer
  have hnear' := abs_le.mp hnear
  have hge : (2 : ℝ) ^ (23 : ℤ) ≤ |val t| := by
    rw [abs_of_pos (by linarith)]; norm_num; linarith
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hfin) 23 hge
  norm_num at hn
  rw [hn] at hnear'
  refine ⟨n, hn, by rw [← hn]; exact hnear, ?_, ?_⟩
  · have : (8388608 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have : (n : ℝ) < 16777216 := by linarith
    exact_mod_cast this

/-- `t = fma(x, ip, 1.5·2^23 + c)`, `c ≤ 1`, is the nearest integer to `x·ip + 1.5·2^23 + c`, of the
binade `[2^23, 2^24)`. -/
theorem shift_round_c {x IP SH : Binary32} {c : ℕ} (hc : c ≤ 1) (hx : Fin32 x) (hip : Fin32 IP)
    (hsh : Fin32 SH) (hSH : val SH = 12582912 + c) (hsmall : |val x * val IP| ≤ 2097152) :
    Fin32 (ExecFloat.Binary.fma x IP SH) ∧ ∃ n : ℤ, val (ExecFloat.Binary.fma x IP SH) = n ∧
      |(n : ℝ) - (val x * val IP + (12582912 + c))| ≤ 1 / 2 ∧ 8388608 ≤ n ∧ n < 16777216 := by
  have hz := abs_le.mp hsmall
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hfin : Fin32 (ExecFloat.Binary.fma x IP SH) := fma_fin hx hip hsh (by
    rw [hSH, two_127, abs_le]; constructor <;> linarith)
  refine ⟨hfin, ?_⟩
  have hval : val (ExecFloat.Binary.fma x IP SH) =
      Model.roundAt fmt (val x * val IP + (12582912 + c)) := by
    rw [val, ExecFloat.Binary.toReal_fma_eq_roundAt hfin, ← hSH]; rfl
  exact round_to_int hfin hval (by linarith) (by linarith)

/-- `t = x·ip + 1.5·2^23` with the product rounded first, within `u·|x·ip| + η` of the nearest
integer more than the FMA's: the rounding of the product. -/
theorem shift_round_add {x IP SH : Binary32} (hx : Fin32 x) (hip : Fin32 IP) (hsh : Fin32 SH)
    (hSH : val SH = 12582912) (hsmall : |val x * val IP| ≤ 2097150) :
    Fin32 (x * IP + SH) ∧ ∃ n : ℤ, val (x * IP + SH) = n ∧
      |(n : ℝ) - (val x * val IP + 12582912)| ≤ 1 / 2 + (u * |val x * val IP| + η) ∧
      8388608 ≤ n ∧ n < 16777216 := by
  have hm := abs_le.mp hsmall
  have hmf : Fin32 (x * IP) := mul_fin hx hip (hsmall.trans (by norm_num [two_127]))
  have hme := mul_err hmf
  have hu : u = 1 / 16777216 := u_eq
  have hη1 : η ≤ 1 / 8 := by rw [η_eq]; norm_num
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hme' : |val (x * IP) - val x * val IP| ≤ 1 / 4 := by
    have h2 : u * |val x * val IP| ≤ 1 / 8 := by
      rw [hu]; nlinarith [abs_nonneg (val x * val IP)]
    have h4 : |val (x * IP) - val x * val IP| ≤ u * |val x * val IP| + η := hme
    lin
  have h3 := abs_le.mp hme'
  have hfin : Fin32 (x * IP + SH) := add_fin hmf hsh (by
    rw [hSH, two_127, abs_le]; constructor <;> linarith)
  refine ⟨hfin, ?_⟩
  have hval : val (x * IP + SH) = Model.roundAt fmt (val (x * IP) + 12582912) := by
    rw [add_val hfin, hSH]
  obtain ⟨n, hn, hn1, hn2, hn3⟩ := round_to_int hfin hval (by linarith) (by linarith)
  refine ⟨n, hn, ?_, hn2, hn3⟩
  have e : (n : ℝ) - (val x * val IP + 12582912) =
      ((n : ℝ) - (val (x * IP) + 12582912)) + (val (x * IP) - val x * val IP) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hn1 hme)

/-- `t = fma(x, ip, 1.5·2^23)` is the nearest integer to `x·ip + 1.5·2^23`, of the binade
`[2^23, 2^24)`. -/
theorem shift_round {x IP SH : Binary32} (hx : Fin32 x) (hip : Fin32 IP) (hsh : Fin32 SH)
    (hSH : val SH = 12582912) (hsmall : |val x * val IP| ≤ 2097152) :
    Fin32 (ExecFloat.Binary.fma x IP SH) ∧ ∃ n : ℤ, val (ExecFloat.Binary.fma x IP SH) = n ∧
      |(n : ℝ) - (val x * val IP + 12582912)| ≤ 1 / 2 ∧ 8388608 ≤ n ∧ n < 16777216 := by
  obtain ⟨h1, n, h2, h3, h4, h5⟩ :=
    shift_round_c (c := 0) (by norm_num) hx hip hsh (by rw [hSH]; norm_num) hsmall
  exact ⟨h1, n, h2, by simpa using h3, h4, h5⟩

/-- The program, as a function of its constants and its kernel. -/
def sinCWF (T IP SH NP1 NP2 NP3 : Binary32) (K : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  if decide (ExecFloat.Binary.abs x < T) = true then x else
    flipSign (K (ExecFloat.Binary.fma (ExecFloat.Binary.fma x IP SH - SH) NP3
      (ExecFloat.Binary.fma (ExecFloat.Binary.fma x IP SH - SH) NP2
        (ExecFloat.Binary.fma (ExecFloat.Binary.fma x IP SH - SH) NP1 x))))
      (ExecFloat.Binary.fma x IP SH)

/-- The program with the quotient `tf x` and the three steps `st`: `sinCWF` is the instance with FMA. -/
def sinCWG (tf : Binary32 → Binary32) (st : Binary32 → Binary32 → Binary32 → Binary32)
    (T SH NP1 NP2 NP3 : Binary32) (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if decide (ExecFloat.Binary.abs x < T) = true then x else
    flipSign (K (st (tf x - SH) NP3 (st (tf x - SH) NP2 (st (tf x - SH) NP1 x)))) (tf x)

/-- The kernel step shared by every reduction: a reduced argument `r` with relative error `εred`
against the exact `ρ = x - kπ`, `δ ≤ |ρ| ≤ B0`, gives `K r` within `ε` of `sin ρ`. -/
theorem kernel_finish {K : Binary32 → Binary32} {B0 B rlo δ εk εred Lmin ε : ℝ}
    (hK : ∀ r, Fin32 r → rlo ≤ |val r| → |val r| ≤ B →
      Fin32 (K r) ∧ |val (K r) - Real.sin (val r)| ≤ εk * |Real.sin (val r)|)
    (hδ : 0 < δ) (hεred0 : 0 ≤ εred)
    (hrlo : rlo ≤ δ * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hL : ∀ t ∈ Set.Icc 0 (B0 ^ 2), Lmin ≤ sinL t) (hLmin : 0 < Lmin) (hεk : 0 ≤ εk)
    (hmain : εk + (1 + εk) * εred / Lmin ≤ ε)
    {r : Binary32} (hrfin : Fin32 r) {ρ : ℝ} (hδρ : δ ≤ |ρ|) (hρB0 : |ρ| ≤ B0)
    (hred : |val r - ρ| ≤ εred * |ρ|) :
    Fin32 (K r) ∧ |val (K r) - Real.sin ρ| ≤ ε * |Real.sin ρ| := by
  -- the kernel's input range
  have hrlo' : rlo ≤ |val r| := by
    have := abs_sub_abs_le_abs_sub ρ (val r); rw [abs_sub_comm] at this
    have h6 : δ * (1 - εred) ≤ |ρ| * (1 - εred) ∨ 1 - εred < 0 := by
      rcases le_or_gt 0 (1 - εred) with h | h
      · exact Or.inl (mul_le_mul_of_nonneg_right hδρ h)
      · exact Or.inr h
    have h8 : |ρ| * (1 - εred) = |ρ| - εred * |ρ| := by ring
    rcases h6 with h6 | h6
    · linarith only [this, h6, h8, hred, hrlo]
    · have : δ * (1 - εred) < 0 := mul_neg_of_pos_of_neg hδ h6
      linarith only [this, hrlo, abs_nonneg (val r)]
  have hrhi : |val r| ≤ B := by
    have h9 := abs_sub_abs_le_abs_sub (val r) ρ
    have h10 : |ρ| * (1 + εred) ≤ B0 * (1 + εred) :=
      mul_le_mul_of_nonneg_right hρB0 (by linarith only [hεred0])
    linarith only [h9, h10, hred, hB]
  obtain ⟨hyf, hy⟩ := hK r hrfin hrlo' hrhi
  -- from `sin r` to `sin ρ`
  have hsinρ : Lmin * |ρ| ≤ |Real.sin ρ| := by
    have := abs_sin_ge' ρ
    have hLρ := hL (ρ ^ 2) ⟨sq_nonneg _, by
      rw [← sq_abs ρ]; exact pow_le_pow_left₀ (abs_nonneg _) hρB0 2⟩
    have h11 := mul_le_mul_of_nonneg_left hLρ (abs_nonneg ρ)
    linarith only [this, h11]
  have hd : |Real.sin (val r) - Real.sin ρ| ≤ εred / Lmin * |Real.sin ρ| := by
    refine (Real.abs_sin_sub_sin_le _ _).trans (hred.trans ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hLmin]
    have h12 := mul_le_mul_of_nonneg_left hsinρ hεred0
    linarith only [h12]
  have hyρ : |val (K r) - Real.sin ρ| ≤ ε * |Real.sin ρ| := by
    have h7 : |Real.sin (val r)| ≤ |Real.sin ρ| + εred / Lmin * |Real.sin ρ| := by
      have := abs_sub_abs_le_abs_sub (Real.sin (val r)) (Real.sin ρ); linarith only [this, hd]
    calc |val (K r) - Real.sin ρ| ≤ |val (K r) - Real.sin (val r)| +
          |Real.sin (val r) - Real.sin ρ| := abs_sub_le _ _ _
      _ ≤ εk * (|Real.sin ρ| + εred / Lmin * |Real.sin ρ|) + εred / Lmin * |Real.sin ρ| :=
          add_le_add (hy.trans (mul_le_mul_of_nonneg_left h7 hεk)) hd
      _ = (εk + (1 + εk) * εred / Lmin) * |Real.sin ρ| := by ring
      _ ≤ ε * |Real.sin ρ| := mul_le_mul_of_nonneg_right hmain (abs_nonneg _)
  exact ⟨hyf, hyρ⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem sinCWG_spec
    {tf : Binary32 → Binary32} {st : Binary32 → Binary32 → Binary32 → Binary32}
    {T SH NP1 NP2 NP3 : Binary32} {K : Binary32 → Binary32}
    {tT ip p1 p2 p3 M B0 B rlo δ τ2 τ εk εred Lmin ε κ : ℝ} {m1 Kmax : ℤ}
    (hTf : Fin32 T) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 NP2)
    (hP3f : Fin32 NP3)
    (hT : val T = tT) (hSH : val SH = 12582912) (hκ : 0 ≤ κ)
    (htf : ∀ x : Binary32, Fin32 x → |val x| ≤ M → Fin32 (tf x) ∧ ∃ n : ℤ, val (tf x) = n ∧
      |(n : ℝ) - (val x * ip + 12582912)| ≤ 1 / 2 + κ ∧ 8388608 ≤ n ∧ n < 16777216)
    (hst : ∀ (k : ℤ) (kf b c : Binary32), val kf = k → |k| ≤ Kmax →
      (b = NP1 ∨ b = NP2 ∨ b = NP3) → Fin32 kf → Fin32 b → Fin32 c →
      |val kf * val b + val c| ≤ 2 ^ (127 : ℤ) →
      Fin32 (st kf b c) ∧ val (st kf b c) = Model.roundAt fmt (val kf * val b + val c))
    (hP1 : val NP1 = -p1) (hP2 : val NP2 = -p2) (hP3 : val NP3 = -p3) (hm1 : p1 = m1 * 2 ^ (-22 : ℤ))
    (hK : ∀ r, Fin32 r → rlo ≤ |val r| → |val r| ≤ B →
      Fin32 (K r) ∧ |val (K r) - Real.sin (val r)| ≤ εk * |Real.sin (val r)|)
    (hdist : ∀ x : Binary32, Fin32 x → |val x| ≤ M → ∀ k : ℤ, k ≠ 0 → |k| ≤ Kmax →
      δ ≤ |val x - k * Real.pi|)
    (hip2 : |ip| ≤ 1 / 2 - κ) (hκ2 : κ < 1 / 2) (hKmax : M * |ip| + (1 / 2 + κ) ≤ Kmax)
    (hB0 : Real.pi * (1 / 2 + κ + M * |1 / Real.pi - ip|) ≤ B0)
    (h2 : B0 + Kmax * |Real.pi - p1| < 2)
    (hτ2 : |Real.pi - p1 - p2| ≤ τ2) (hKτ2 : Kmax * τ2 ≤ 1)
    (hτ : |Real.pi - p1 - p2 - p3| ≤ τ) (hKτ : Kmax * τ ≤ 1)
    (hδ : 0 < δ) (hδT : δ ≤ tT)
    (hεred : u * (2 + u) + ((1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η) / δ ≤ εred)
    (hrlo : rlo ≤ δ * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hL : ∀ t ∈ Set.Icc 0 (B0 ^ 2), Lmin ≤ sinL t) (hLmin : 0 < Lmin) (hεk : 0 ≤ εk)
    (hmain : εk + (1 + εk) * εred / Lmin ≤ ε)
    (htiny : ∀ t ∈ Set.Icc 0 (tT ^ 2), tT ^ 2 / 6 ≤ ε * sinL t)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    Fin32 (sinCWG tf st T SH NP1 NP2 NP3 K x) ∧
      |val (sinCWG tf st T SH NP1 NP2 NP3 K x) - Real.sin (val x)| ≤ ε * |Real.sin (val x)| := by
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hτ
  have hτ20 : 0 ≤ τ2 := (abs_nonneg _).trans hτ2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hK0 : (0 : ℝ) ≤ Kmax := by linarith [mul_nonneg hM0 (abs_nonneg ip)]
  have hεred0 : 0 ≤ εred := by
    refine le_trans ?_ hεred
    have : (0 : ℝ) ≤ u := by positivity
    have : (0 : ℝ) ≤ η := by positivity
    positivity
  have hε : 0 ≤ ε := le_trans (by positivity) hmain
  unfold sinCWG
  by_cases htin : ExecFloat.Binary.abs x < T
  · -- tiny inputs: `sin x ≈ x`
    simp only [htin, decide_true, ite_true]
    refine ⟨hx, ?_⟩
    have hlt : |val x| < tT := by rw [← hT, ← val_abs hx]; exact (lt_iff (abs_fin hx) hTf).1 htin
    have h1 := Mathri.Real.abs_sin_sub_self_le (val x)
    have h2 := abs_sin_ge' (val x)
    have h3 := htiny (val x ^ 2) ⟨sq_nonneg _, by
      rw [← sq_abs (val x)]; exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2⟩
    rw [abs_sub_comm]
    have hx3 : |val x| ^ 3 / 6 ≤ |val x| * (tT ^ 2 / 6) := by
      have : |val x| ^ 2 ≤ tT ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      calc |val x| ^ 3 / 6 = |val x| * (|val x| ^ 2 / 6) := by ring
        _ ≤ |val x| * (tT ^ 2 / 6) :=
            mul_le_mul_of_nonneg_left (by linarith only [this]) (abs_nonneg _)
    calc _ ≤ |val x| * (tT ^ 2 / 6) := h1.trans hx3
      _ ≤ |val x| * (ε * sinL (val x ^ 2)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = ε * (|val x| * sinL (val x ^ 2)) := by ring
      _ ≤ ε * |Real.sin (val x)| := mul_le_mul_of_nonneg_left h2 hε
  simp only [htin, decide_false, Bool.false_eq_true, ite_false]
  have hge : tT ≤ |val x| := by
    rw [← hT, ← val_abs hx]
    exact not_lt.1 (fun h => htin ((lt_iff (abs_fin hx) hTf).2 h))
  have hπ0 : 0 < Real.pi := Real.pi_pos
  -- the quotient `k`
  obtain ⟨htf, n, hn, hnz, hnlo, hnhi⟩ := htf x hx hM
  generalize tf x = t at htf hn ⊢
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k + 12582912 := ⟨n - 12582912, by ring⟩
  push_cast at hnz hn
  have hk : |val x * ip - k| ≤ 1 / 2 + κ := by
    rw [abs_le] at hnz ⊢; constructor <;> linarith [hnz.1, hnz.2]
  have hkr1 : (-4194304 : ℝ) ≤ k := by exact_mod_cast (by omega : (-4194304 : ℤ) ≤ k)
  have hkr2 : (k : ℝ) < 4194304 := by exact_mod_cast (by omega : k < (4194304 : ℤ))
  have hkK : |(k : ℝ)| ≤ Kmax := by
    have := abs_sub_abs_le_abs_sub (k : ℝ) (val x * ip)
    rw [abs_sub_comm] at this
    have : |val x * ip| ≤ M * |ip| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
    linarith
  have hkKi : |k| ≤ Kmax := by exact_mod_cast hkK
  -- `kf = t - 1.5·2^23 = k` exactly
  have hkfin : Fin32 (t - SH) := sub_fin htf hSHf (by
    rw [hn, hSH, two_127, abs_le]; constructor <;> linarith)
  have hkf : val (t - SH) = k := by
    have hk24 : |k| < 2 ^ 24 := by
      rw [abs_lt]; constructor <;> omega
    rw [sub_exact hkfin (by rw [hn, hSH]; simpa using onGrid_of_int k 0 hk24 (by norm_num)),
      hn, hSH]
    ring
  generalize t - SH = kf at hkfin hkf ⊢
  -- the exact reduced argument `ρ = x - kπ`
  have hρB0 : |val x - k * Real.pi| ≤ B0 := by
    have e : val x - k * Real.pi = Real.pi * ((val x * ip - k) + val x * (1 / Real.pi - ip)) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos hπ0]
    refine le_trans ?_ hB0
    apply mul_le_mul_of_nonneg_left _ hπ0.le
    refine (abs_add_le _ _).trans (add_le_add hk ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  -- first Cody–Waite step, exact: `r1 = x - k·p1`
  have hxkp1 : |val x - k * p1| < 2 := by
    have e : val x - k * p1 = (val x - k * Real.pi) + k * (Real.pi - p1) := by ring
    rw [e]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add hρB0 ?_)) h2
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hkK (abs_nonneg _)
  have hs1 := hst k kf NP1 x hkf hkKi (Or.inl rfl) hkfin hP1f hx (by
    rw [hkf, hP1, show (k : ℝ) * -p1 + val x = val x - k * p1 by ring, two_127]
    linarith [abs_le.mp hxkp1.le])
  have hr1fin : Fin32 (st kf NP1 x) := hs1.1
  have hg1 : OnGrid (val x - k * p1) := by
    by_cases hk0 : k = 0
    · simpa [hk0] using onGrid_val hx
    -- `|x| ≥ 1`, so `x` is a multiple of `2^-23`; `p1` is one of `2^-22`
    have hx1 : (2 : ℝ) ^ (0 : ℤ) ≤ |val x| := by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have h1 : |(k : ℝ)| ≤ |val x * ip| + (1 / 2 + κ) := by
        have := abs_sub_abs_le_abs_sub (k : ℝ) (val x * ip); rw [abs_sub_comm] at this; linarith
      rw [abs_mul] at h1
      have h3 : |val x| * |ip| ≤ |val x| * (1 / 2 - κ) :=
        mul_le_mul_of_nonneg_left hip2 (abs_nonneg _)
      rw [zpow_zero]
      by_contra hlt
      have hlt' := not_le.1 hlt
      have h4 : |val x| * (1 / 2 - κ) < 1 * (1 / 2 - κ) :=
        mul_lt_mul_of_pos_right hlt' (by linarith)
      linarith only [hk1, h1, h3, h4]
    obtain ⟨mx, hmx⟩ := exists_int_of_le (onGrid_val hx) 0 hx1
    have e : val x - k * p1 = ((mx - 2 * k * m1 : ℤ) : ℝ) * 2 ^ (-23 : ℤ) := by
      rw [hmx, hm1]; push_cast
      rw [show (-22 : ℤ) = 1 + (-23) by norm_num, zpow_add₀ (by norm_num)]
      norm_num; ring
    rw [e]
    apply onGrid_of_int _ _ _ (by norm_num)
    have : |((mx - 2 * k * m1 : ℤ) : ℝ)| * 2 ^ (-23 : ℤ) < 2 := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-23 : ℤ)), ← abs_mul, ← e]
      exact hxkp1
    have h23 : (2 : ℝ) ^ (-23 : ℤ) = 1 / 8388608 := by norm_num
    rw [h23] at this
    have : |((mx - 2 * k * m1 : ℤ) : ℝ)| < 16777216 := by linarith
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have hr1 : val (st kf NP1 x) = val x - k * p1 := by
    rw [hs1.2, hkf, hP1, show (k : ℝ) * -p1 + val x = val x - k * p1 by ring]
    exact roundAt_of_onGrid hg1
  generalize st kf NP1 x = r1 at hr1fin hr1 ⊢
  -- second Cody–Waite step: one rounding, against `ρ = x - kπ`
  generalize hρ : val x - k * Real.pi = ρ at hρB0
  have hz2 : |(k : ℝ) * -p2 + val r1 - ρ| ≤ Kmax * τ2 := by
    rw [hr1, ← hρ, show (k : ℝ) * -p2 + (val x - k * p1) - (val x - k * Real.pi) =
      k * (Real.pi - p1 - p2) by ring, abs_mul]
    exact mul_le_mul hkK hτ2 (abs_nonneg _) hK0
  have hs2 := hst k kf NP2 r1 hkf hkKi (Or.inr (Or.inl rfl)) hkfin hP2f hr1fin (by
    rw [hkf, hP2, two_127]
    have h1 := abs_sub_abs_le_abs_sub ((k : ℝ) * -p2 + val r1) ρ
    have h4 : 0 ≤ (Kmax : ℝ) * |Real.pi - p1| := mul_nonneg hK0 (abs_nonneg _)
    linarith only [h1, h2, h4, hz2, hKτ2, hρB0])
  have hr2fin : Fin32 (st kf NP2 r1) := hs2.1
  have hr2err : |val (st kf NP2 r1) - (val kf * val NP2 + val r1)| ≤
      u * |val kf * val NP2 + val r1| + η := by
    rw [hs2.2]; exact round_err _
  rw [hkf, hP2] at hr2err
  generalize st kf NP2 r1 = r2 at hr2fin hr2err ⊢
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hη0 : (0 : ℝ) ≤ η := by positivity
  -- third Cody–Waite step: one more rounding
  have hz3 : |(k : ℝ) * -p3 + val r2 - ρ| ≤ u * |ρ| + (u * Kmax * τ2 + η) + Kmax * τ := by
    -- `k·(-p3) + r2 - ρ = (r2 - (r1 - k p2)) + k(π - p1 - p2 - p3)`
    have e : (k : ℝ) * -p3 + val r2 - ρ =
        (val r2 - ((k : ℝ) * -p2 + val r1)) + k * (Real.pi - p1 - p2 - p3) := by
      rw [hr1, ← hρ]; ring
    have h7 : |(k : ℝ) * (Real.pi - p1 - p2 - p3)| ≤ Kmax * τ := by
      rw [abs_mul]; exact mul_le_mul hkK hτ (abs_nonneg _) hK0
    have h8 : |val r2 - ((k : ℝ) * -p2 + val r1)| ≤ u * (|ρ| + Kmax * τ2) + η := by
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * -p2 + val r1) ρ
      have h5 : |(k : ℝ) * -p2 + val r1| ≤ |ρ| + Kmax * τ2 := by linarith
      exact hr2err.trans (by gcongr)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [h7, h8, mul_nonneg hu0 hK0]
  have hs3 := hst k kf NP3 r2 hkf hkKi (Or.inr (Or.inr rfl)) hkfin hP3f hr2fin (by
    rw [hkf, hP3, two_127]
    have h1 := abs_sub_abs_le_abs_sub ((k : ℝ) * -p3 + val r2) ρ
    have hu1 : u ≤ 1 := by unfold u; norm_num
    have h9 : u * |ρ| ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hu1 (abs_nonneg ρ)
      linarith only [this, hρB0, h2, mul_nonneg hK0 (abs_nonneg (Real.pi - p1))]
    have h10 : u * Kmax * τ2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hK0 hτ20)
      linarith only [this, hKτ2]
    have hη1 : η ≤ 1 := by unfold η; norm_num
    linarith only [h1, hz3, hρB0, h2, mul_nonneg hK0 (abs_nonneg (Real.pi - p1)), hKτ, hKτ2,
      h9, h10, hη1])
  have hrfin : Fin32 (st kf NP3 r2) := hs3.1
  have hrerr : |val (st kf NP3 r2) - (val kf * val NP3 + val r2)| ≤
      u * |val kf * val NP3 + val r2| + η := by
    rw [hs3.2]; exact round_err _
  rw [hkf, hP3] at hrerr
  generalize st kf NP3 r2 = r at hrfin hrerr ⊢
  -- relative error of the reduction
  have hδρ : δ ≤ |ρ| := by
    by_cases hk0 : k = 0
    · rw [← hρ, hk0]; simp only [Int.cast_zero, zero_mul, sub_zero]; linarith
    · rw [← hρ]; exact hdist x hx hM k hk0 hkKi
  have hred : |val r - ρ| ≤ εred * |ρ| := by
    set c := (1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η with hc
    have h1 : |val r - ρ| ≤ u * (2 + u) * |ρ| + c := by
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * -p3 + val r2) ρ
      calc |val r - ρ| ≤ |val r - ((k : ℝ) * -p3 + val r2)| + |(k : ℝ) * -p3 + val r2 - ρ| :=
            abs_sub_le _ _ _
        _ ≤ (u * |(k : ℝ) * -p3 + val r2| + η) + |(k : ℝ) * -p3 + val r2 - ρ| :=
            add_le_add hrerr (le_refl _)
        _ ≤ (u * (|ρ| + |(k : ℝ) * -p3 + val r2 - ρ|) + η) + |(k : ℝ) * -p3 + val r2 - ρ| := by
            gcongr; linarith
        _ = u * |ρ| + η + (1 + u) * |(k : ℝ) * -p3 + val r2 - ρ| := by ring
        _ ≤ u * |ρ| + η + (1 + u) * (u * |ρ| + (u * Kmax * τ2 + η) + Kmax * τ) := by
            gcongr
        _ = u * (2 + u) * |ρ| + c := by rw [hc]; ring
    have hc0 : 0 ≤ c := by rw [hc]; have := mul_nonneg hu0 hK0; positivity
    have h2 : c ≤ c / δ * |ρ| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left hδρ hc0
    calc |val r - ρ| ≤ u * (2 + u) * |ρ| + c / δ * |ρ| := h1.trans (add_le_add (le_refl _) h2)
      _ = (u * (2 + u) + c / δ) * |ρ| := by ring
      _ ≤ εred * |ρ| := mul_le_mul_of_nonneg_right (by rw [hc] at *; exact hεred) (abs_nonneg _)
  obtain ⟨hyf, hyρ⟩ := kernel_finish hK hδ hεred0 hrlo hB hL hLmin hεk hmain hrfin hδρ hρB0 hred
  -- the sign: `sin x = (-1)^k sin ρ`, and the low bit of `t` is the parity of `k`
  have hpar := toNatBits_mod_two t htf (k + 12582912) (by rw [hn]; push_cast; ring)
    (by omega) (by omega)
  have hsx : Real.sin (val x) = (-1) ^ k * Real.sin ρ := by
    rw [show val x = ρ + k * Real.pi by rw [← hρ]; ring, Real.sin_add_int_mul_pi]
  rw [flipSign_eq, hsx]
  rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2
  · have hb : ¬ ExecFloat.Binary.toNatBits t % 2 = 1 := by omega
    have hpow : ((-1 : ℝ)) ^ k = 1 := Even.neg_one_zpow (Int.even_iff.2 hk2)
    simp only [hb, ite_false]
    rw [hpow, one_mul]
    exact ⟨hyf, hyρ⟩
  · have hb : ExecFloat.Binary.toNatBits t % 2 = 1 := by omega
    have hpow : ((-1 : ℝ)) ^ k = -1 := Odd.neg_one_zpow (Int.odd_iff.2 hk2)
    simp only [hb, ite_true]
    rw [hpow, neg_one_mul, val_neg hyf, abs_neg,
      show -val (K r) - -Real.sin ρ = -(val (K r) - Real.sin ρ) by ring, abs_neg]
    exact ⟨neg_fin hyf, hyρ⟩


set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- `sinCWG_spec` for the program with FMA: the quotient `t = fma(x, ip, SH)` is within `1/2`
(`κ = 0`) and every step is one FMA. -/
theorem sinCW_spec
    {T IP SH NP1 NP2 NP3 : Binary32} {K : Binary32 → Binary32}
    {tT ip p1 p2 p3 M B0 B rlo δ τ2 τ εk εred Lmin ε : ℝ} {m1 Kmax : ℤ}
    (hTf : Fin32 T) (hIPf : Fin32 IP) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 NP2)
    (hP3f : Fin32 NP3)
    (hT : val T = tT) (hIP : val IP = ip) (hSH : val SH = 12582912) (hP1 : val NP1 = -p1)
    (hP2 : val NP2 = -p2) (hP3 : val NP3 = -p3) (hm1 : p1 = m1 * 2 ^ (-22 : ℤ))
    (hK : ∀ r, Fin32 r → rlo ≤ |val r| → |val r| ≤ B →
      Fin32 (K r) ∧ |val (K r) - Real.sin (val r)| ≤ εk * |Real.sin (val r)|)
    (hdist : ∀ x : Binary32, Fin32 x → |val x| ≤ M → ∀ k : ℤ, k ≠ 0 → |k| ≤ Kmax →
      δ ≤ |val x - k * Real.pi|)
    (hMip : M * |ip| ≤ 2097152) (hip2 : |ip| ≤ 1 / 2) (hKmax : M * |ip| + 1 / 2 ≤ Kmax)
    (hB0 : Real.pi * (1 / 2 + M * |1 / Real.pi - ip|) ≤ B0)
    (h2 : B0 + Kmax * |Real.pi - p1| < 2)
    (hτ2 : |Real.pi - p1 - p2| ≤ τ2) (hKτ2 : Kmax * τ2 ≤ 1)
    (hτ : |Real.pi - p1 - p2 - p3| ≤ τ) (hKτ : Kmax * τ ≤ 1)
    (hδ : 0 < δ) (hδT : δ ≤ tT)
    (hεred : u * (2 + u) + ((1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η) / δ ≤ εred)
    (hrlo : rlo ≤ δ * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hL : ∀ t ∈ Set.Icc 0 (B0 ^ 2), Lmin ≤ sinL t) (hLmin : 0 < Lmin) (hεk : 0 ≤ εk)
    (hmain : εk + (1 + εk) * εred / Lmin ≤ ε)
    (htiny : ∀ t ∈ Set.Icc 0 (tT ^ 2), tT ^ 2 / 6 ≤ ε * sinL t)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    Fin32 (sinCWF T IP SH NP1 NP2 NP3 K x) ∧
      |val (sinCWF T IP SH NP1 NP2 NP3 K x) - Real.sin (val x)| ≤ ε * |Real.sin (val x)| := by
  have e : sinCWF T IP SH NP1 NP2 NP3 K x =
      sinCWG (fun y => ExecFloat.Binary.fma y IP SH) (fun a b c => ExecFloat.Binary.fma a b c)
        T SH NP1 NP2 NP3 K x := rfl
  rw [e]
  refine sinCWG_spec (κ := 0) (ip := ip) hTf hSHf hP1f hP2f hP3f hT hSH le_rfl ?_ ?_ hP1 hP2 hP3 hm1 hK hdist
    (by linarith only [hip2]) (by norm_num) (by linarith only [hKmax]) (by linarith only [hB0]) h2 hτ2 hKτ2 hτ hKτ hδ hδT hεred hrlo hB hL
    hLmin hεk hmain htiny x hx hM
  · intro y hy hyM
    have hsmall : |val y * val IP| ≤ 2097152 := by
      rw [abs_mul, hIP]
      exact (mul_le_mul_of_nonneg_right hyM (abs_nonneg ip)).trans hMip
    obtain ⟨h1, n, h2, h3, h4, h5⟩ := shift_round hy hIPf hSHf hSH hsmall
    rw [hIP] at h3
    exact ⟨h1, n, h2, by linarith only [h3], h4, h5⟩
  · intro k kf b c hkf _ _ hkff hbf hcf hr
    exact ⟨fma_fin hkff hbf hcf hr, fma_val (fma_fin hkff hbf hcf hr)⟩

end Mathri.Sin
