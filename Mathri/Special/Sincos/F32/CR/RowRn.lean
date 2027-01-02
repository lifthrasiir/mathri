/-
The row kernel of `mathri_sinf_cr` (`Mathri.Sin.F32.CR.RowKernel`) in round-to-nearest-even for `2^-12 ≤ |x| < 2^20`, on the
reduction of `mathri_sinf_p0` (`Mathri.Sin.Row.r20`), which the sine and the cosine share. `mathri_sinf_cr` itself reduces
each in binary32, below `2^10` only. It needs no list of exceptions: where the axiom lists an input, evaluation shows
the right rounding (`rnNearOK`).
-/
module

public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.Sin.F32.RowShell
import Mathri.Tan.F32.Lower
import Mathri.F32.Hard
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Sin Mathri.Sin.Row FloatLib.Floats

/-- The value before the rounding (`c`: the cosine, 32 rows on). -/
def rnK (c : Bool) (x : Binary32) : Binary64 :=
  ksin (kerI c ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (r20 (rwC false) x).1)).setWidth 32)) (r20 (rwC false) x).2

/-- The errors added up: `V` the function, `S` the sine at the rounded `r`, `y` the kernel's value. -/
private theorem budget {y S V ρ R X p e : ℝ} (hp0 : 0 < p) (hp : p ≤ 4) (h1 : |y - S| ≤ 7 / 2 ^ 53 * |S| + e)
    (h2 : |S - V| ≤ p * |R - ρ|) (h3 : |R - ρ| ≤ 1 / 2 ^ 51 * |ρ| + |X| / 2 ^ 105) (h4 : p * |ρ| ≤ 2 * |V|)
    (h5 : |X| ≤ 1048576) (h6 : 1 / 2 ^ 32 ≤ |V|) (he : e ≤ 1 / 2 ^ 190) :
    |y - V| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |V| := by
  have a := mul_le_mul_of_nonneg_left h3 hp0.le
  have b : p * (|X| / 2 ^ 105) ≤ 4 * (|X| / 2 ^ 105) := mul_le_mul_of_nonneg_right hp (by positivity)
  have c := abs_sub_abs_le_abs_sub S V
  have d := abs_sub_le y S V
  linarith only [a, b, c, d, h1, h2, h4, h5, h6, he]

/-- **The value before the rounding.** -/
theorem rnK_err (c : Bool) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 1048576) : Fin64 (rnK c x) ∧ 1 / 2 ^ 32 ≤ |scpFun c (F32.val x)| ∧
      |val (rnK c x) - scpFun c (F32.val x)| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |scpFun c (F32.val x)| := by
  obtain ⟨hC, vC⟩ := rwC_dec false
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := red20 hC vC (by norm_num) (by norm_num) hx hhi
  obtain ⟨l1, l2, -⟩ := Mathri.Tan.f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact hlo) (by norm_num; exact hhi)
  have hV0 : 1 / 2 ^ 32 ≤ |scpFun c (F32.val x)| := by cases c <;> [exact l1; exact l2]
  unfold rnK r20
  dsimp only
  generalize r20K (rwC false) x = k0 at *
  generalize r20R (rwC false) x = r at *
  set k : BitVec 32 := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k0)).setWidth 32 with hk
  have hkn : (k.toNat : ℤ) % 128 = K % 128 := by
    have hw64 := toNatBits_lt64 k0
    have : k.toNat = ExecFloat.Binary.toNatBits k0 % 2 ^ 32 := by
      rw [hk, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64]
    simp only [Bool.false_eq_true, ite_false] at hw
    omega
  set X := F32.val x
  set ρ := X / Real.pi - K / 64 with hρd
  have hp := Real.pi_pos
  set j := (if c then k + 32#32 else k).toNat % 128 with hj
  have hj128 : j < 128 := Nat.mod_lt _ (by norm_num)
  have hi : (kerI c k).toNat = 8 * j := by
    rw [kerI, BitVec.toNat_shiftLeft, BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  have hρ' : |ρ| ≤ 1 / 2 ^ 7 + 1 / 70000 := hρ.trans (by norm_num)
  have hRb : |val r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub (val r) ρ
    linarith only [a, hRρ, hρ', hhi]
  obtain ⟨kf, ke⟩ := ksin_err hi hj128 hR hRb
  have hV : Real.sin (Real.pi * (j / 64 + ρ)) = scpFun c X := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + (if c then 32 else 0) - 128 * t :=
      ⟨(K + (if c then 32 else 0)) / 128, by
        rw [hj]; cases c
        · simp only [Bool.false_eq_true, ite_false]; push_cast; omega
        · simp only [ite_true]; rw [BitVec.toNat_add, show (32#32).toNat = 32 from rfl]; push_cast; omega⟩
    have hjr : (j : ℝ) = K + (if c then 32 else 0 : ℤ) - 128 * t := by exact_mod_cast ht
    have e : Real.pi * (j / 64 + ρ) = X + (if c then Real.pi / 2 else 0) - t * (2 * Real.pi) := by
      rw [hjr, hρd]
      cases c <;> norm_num <;> field_simp <;> ring
    rw [e, Real.sin_sub_int_mul_two_pi, scpFun]
    cases c
    · simp
    · simp [Real.sin_add_pi_div_two]
  have hφ := phi_le_sin hj128 (hρ'.trans (by norm_num))
  rw [hV] at hφ
  have hLip := Real.abs_sin_sub_sin_le (Real.pi * (j / 64 + val r)) (Real.pi * (j / 64 + ρ))
  rw [hV, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos hp] at hLip
  have hη : 100 * η ≤ 1 / 2 ^ 190 := by have := F64.η_le; linarith only [this]
  exact ⟨kf, hV0, budget hp Real.pi_le_four ke hLip hRρ hφ hhi.le hV0 hη⟩

/-- At the word `w` the rounded value is that of the CellPoly program. -/
noncomputable def rnSame (c : Bool) (W : ScpWords) (E : List (ℕ × ℕ)) (w : ℕ) : Bool :=
  ExecFloat.Binary.toNatBits (rndF (rnK c (ExecFloat.Binary.ofNatBits w))) ==
    ExecFloat.Binary.toNatBits (cpExc .nearest E (BitVec.ofNat 32 w) (rndM .nearest (scpKerM .nearest c W (ExecFloat.Binary.ofNatBits w))))

/-- `rnSame` at every listed input of the range, and at its negative. -/
noncomputable def rnNearOK (c : Bool) (W : ScpWords) (E near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (0x49800000 ≤ p.1) || (rnSame c W E p.1 && rnSame c W E (p.1 + 2 ^ 31))

/-- **Correct rounding** of the range, in round-to-nearest. -/
theorem rnK_isRound {c : Bool} {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq : List ℚ}
    {a : ScpAcc} {b : ℚ} {rest : List ℚ} (h : ScpOK c W E H near cq a b rest) (hax : ScpCell c near)
    (hN : rnNearOK c W E near = true) {x : Binary32} (hin : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    F32.IsRound .nearest (scpFun c (F32.val x)) (rndF (rnK c x)) := by
  obtain ⟨hx, hs, hs2, hlo, hhi⟩ := dirIn_spec hin
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
  | none =>
    obtain ⟨fy, h0, err⟩ := rnK_err c hx hlo hhi
    exact cell_isRound hax .nearest hx hlo fy h0 err hl
  | some n =>
    have hm := List.all_eq_true.1 hN _ (F32.lookup_mem hl)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_le.2 hs2, false_or] at hm
    have hx' : rnSame c W E (ExecFloat.Binary.toNatBits x) = true := by
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hl | hl
      · rw [Nat.mod_eq_of_lt hl] at hm; exact hm.1
      · have hw := F32.bits32_lt x
        rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega] at hm
        exact hm.2
    rw [rnSame, beq_iff_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hx'
    have e := congrArg (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) hx'
    simp only [ExecFloat.Binary.ofNatBits_toNatBits] at e
    rw [e]
    exact scp_main h hax .nearest hx hs

end Mathri.Special.Sincos
