/-
The roundings to the nearest integer of `Mathri.IR.PrimNear`: for `|x| < 2^31` both `rintdS x` and the low bits of
`rintwS x` are an integer `K` with `|x - K| ≤ 1/2` (`rint_spec`).
-/
module

public import Mathri.IR.PrimNear
public import Mathri.F64.Ops
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open Mathri.IR Mathri.IR.Prim FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem wC52 : Fin64 (doubleW 0x4338000000000000#64) ∧ val (doubleW 0x4338000000000000#64) = 6755399441055744 := by
  obtain ⟨a, b⟩ := of_decodes (w := 0x4338000000000000) (q := 6755399441055744) (by decide +kernel)
  exact ⟨a, b.trans (by norm_num)⟩

private theorem w31 : Fin64 (doubleW 0x41e0000000000000#64) ∧ val (doubleW 0x41e0000000000000#64) = 2147483648 := by
  obtain ⟨a, b⟩ := of_decodes (w := 0x41e0000000000000) (q := 2147483648) (by decide +kernel)
  exact ⟨a, b.trans (by norm_num)⟩

private theorem w51 : Fin64 (doubleW 0x4320000000000000#64) ∧ val (doubleW 0x4320000000000000#64) = 2251799813685248 := by
  obtain ⟨a, b⟩ := of_decodes (w := 0x4320000000000000) (q := 2251799813685248) (by decide +kernel)
  exact ⟨a, b.trans (by norm_num)⟩

private theorem wz (w : BitVec 64) (h : w = 0x8000000000000000#64 ∨ w = 0#64) : Fin64 (doubleW w) ∧ val (doubleW w) = 0 := by
  rcases h with rfl | rfl
  · obtain ⟨a, b⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩

/-- **The integer next to `x`**, as a binary64 and in the low bits of a word. -/
theorem rint_spec {x : Binary64} (hx : Fin64 x) (h : |val x| < 2147483648) :
    ∃ K : ℤ, |val x - K| ≤ 1 / 2 ∧ Fin64 (rintdS x) ∧ val (rintdS x) = K ∧
      ((rintwS x).toNat : ℤ) % 128 = K % 128 := by
  obtain ⟨fC, vC⟩ := wC52
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fk : Fin64 (rintK x) := add_fin hx fC (by
    rw [vC]; refine (abs_le.2 ⟨?_, ?_⟩).trans big <;> linarith only [h1, h2])
  have vk : val (rintK x) = Model.roundAt fmt (val x + 6755399441055744) := by rw [← vC]; exact add_val fk
  have hg : ∀ N : ℤ, |N| ≤ 2 ^ 53 → OnGrid (N : ℝ) := fun N hN => by
    have := onGrid_of_int_le N 0 hN (by norm_num); simpa using this
  set Z := val x + 6755399441055744 with hZ
  have hn0 := abs_sub_round Z
  have hb : |round Z| ≤ 2 ^ 53 := by
    have : |((round Z : ℤ) : ℝ)| ≤ 2 ^ 53 := by
      rw [abs_le] at hn0 ⊢; constructor <;> linarith only [hn0.1, hn0.2, hZ, h1, h2]
    exact_mod_cast this
  have hr0 : |val (rintK x) - Z| ≤ 1 / 2 := by
    rw [vk]; refine (round_nearest (hg _ hb) Z).trans ?_; rw [abs_sub_comm]; exact hn0
  obtain ⟨r1, r2⟩ := abs_le.1 hr0
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (rintK x) = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fk) 52 (by
      rw [abs_of_pos (by linarith only [r1, hZ, h1]), show (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 by norm_num]
      linarith only [r1, hZ, h1])
    exact ⟨n, by rw [hn]; norm_num⟩
  have hNlo : (4503599627370496 : ℤ) ≤ N := by
    have : (4503599627370496 : ℝ) ≤ N := by linarith only [hN, r1, hZ, h1]
    exact_mod_cast this
  have hNhi : N < 9007199254740992 := by
    have : (N : ℝ) < 9007199254740992 := by linarith only [hN, r2, hZ, h2]
    exact_mod_cast this
  have hw := toNatBits_mod_normal (rintK x) fk N 0 (by rw [hN]; norm_num) hNlo hNhi (by norm_num)
  have ev : val (rintK x) - val (doubleW 0x4338000000000000#64) = ((N - 6755399441055744 : ℤ) : ℝ) := by
    rw [hN, vC]; push_cast; ring
  have gK : OnGrid ((N - 6755399441055744 : ℤ) : ℝ) := hg _ (by rw [abs_le]; constructor <;> omega)
  have fn : Fin64 (rintK x - doubleW 0x4338000000000000#64) := sub_fin fk fC (by
    rw [hN, vC]; refine (abs_le.2 ⟨?_, ?_⟩).trans big <;> linarith only [hN, r1, r2, hZ, h1, h2])
  have vn : val (rintK x - doubleW 0x4338000000000000#64) = ((N - 6755399441055744 : ℤ) : ℝ) := by
    rw [sub_exact fn (by rw [ev]; exact gK), ev]
  have hl : ∀ {w : Binary64}, Fin64 w → 2147483648 ≤ val w → ExecFloat.Binary.abs x < w := fun fw hv =>
    (lt_iff (abs_fin hx) fw).2 (by rw [val_abs hx]; exact h.trans_le hv)
  refine ⟨N - 6755399441055744, ?_, ?_⟩
  · rw [show val x - ((N - 6755399441055744 : ℤ) : ℝ) = -(val (rintK x) - Z) by rw [hN, hZ]; push_cast; ring, abs_neg]
    exact hr0
  · have c1 := hl w51.1 (by rw [w51.2]; norm_num)
    have c2 := hl w31.1 (by rw [w31.2])
    have hd : Fin64 (rintdS x) ∧ val (rintdS x) = ((N - 6755399441055744 : ℤ) : ℝ) := by
      unfold rintdS
      rw [ite_eq_left c1]
      dsimp only
      have hz : wordD (rintK x - doubleW 0x4338000000000000#64) = 0#64 → ((N - 6755399441055744 : ℤ) : ℝ) = 0 := by
        intro h0
        have a := toNatBits_lt64 (rintK x - doubleW 0x4338000000000000#64)
        have b : ExecFloat.Binary.toNatBits (rintK x - doubleW 0x4338000000000000#64) = 0 := by
          have b := congrArg BitVec.toNat h0
          rwa [wordD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a] at b
        rw [← vn, ← ExecFloat.Binary.ofNatBits_toNatBits (rintK x - doubleW 0x4338000000000000#64), b]
        exact (wz _ (.inr rfl)).2
      split_ifs with h0 h3
      · rw [hz h0]; exact wz _ (.inl rfl)
      · rw [hz h0]; exact wz _ (.inr rfl)
      · exact ⟨fn, vn⟩
    refine ⟨hd.1, hd.2, ?_⟩
    unfold rintwS
    rw [ite_eq_left c2, BitVec.toNat_setWidth, wordD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    omega

end Mathri.F64
