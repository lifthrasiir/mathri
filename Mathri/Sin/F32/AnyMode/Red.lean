/-
The fast reduction in a rounding mode `m`, with its correction (`Mathri.Sin.crRedFM`): `t` is
within `2u·|T| + δ` of the exact `T = x·128/π - K`, `|T| ≤ 1/2 + 2^-20`, `K ≡ index (mod 256)`,
`δ ≤ 2^-47`, and `δ ≤ 2^-74·|x|` from `|x| ≥ 2^-7` on (`crRedM_spec`).
-/
module

public import Mathri.Sin.F32.AnyMode.Fast

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 400000 in
/-- **The fast reduction in any mode.** -/
theorem crRedM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 2 ^ 20) :
    ∃ K : ℤ, ∃ δ : ℝ, (crRedFM m x).2.toNat % 256 = (K % 256).toNat ∧ Fin64 (crRedFM m x).1 ∧
      |F32.val x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 ∧ 0 ≤ δ ∧ δ ≤ 1 / 2 ^ 47 ∧
      (1 / 128 ≤ |F32.val x| → δ ≤ |F32.val x| / 2 ^ 74) ∧
      |val (crRedFM m x).1 - (F32.val x * (128 / Real.pi) - K)| ≤
        2 * u * |F32.val x * (128 / Real.pi) - K| + δ := by
  obtain ⟨K0, hidx, hkf, hkv, hK⟩ := redM_kf m hx hhi
  obtain ⟨hzf, hZb, hze, hzx⟩ := redM_z m hx hhi hkf hkv hK
  obtain ⟨⟨hHf, hHv⟩, ⟨hMHf, hMHv⟩, ⟨h1f, h1v⟩, ⟨hM1f, hM1v⟩⟩ := redM_consts
  push_cast at hHv hMHv h1v hM1v
  set X := F32.val x with hXdef
  set Zr := X * (170891319 / 4194304) - K0 with hZr
  set ez : ℝ := if |X| < 1 / 128 then 1 / 2 ^ 49 else 0 with hezd
  have hez0 : 0 ≤ ez := by rw [hezd]; split_ifs <;> norm_num
  have hez1 : ez ≤ 1 / 2 ^ 49 := by rw [hezd]; split_ifs <;> norm_num
  have hX0 := abs_nonneg X
  have hX20 : |X| ≤ 1048576 := by linarith only [hhi]
  set δ : ℝ := 2 * ez + |X| / 2 ^ 75 with hδd
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 2 ^ 47 := by
    have : |X| / 2 ^ 75 ≤ 1048576 / 2 ^ 75 := by gcongr
    have : (1048576 : ℝ) / 2 ^ 75 ≤ 1 / 2 ^ 50 := by norm_num
    linarith
  have hδ2 : 1 / 128 ≤ |X| → δ ≤ |X| / 2 ^ 74 := by
    intro h
    have : ez = 0 := by rw [hezd, ite_eq_right (not_lt.2 h)]
    rw [hδd, this]; linarith
  -- `z` within `ez` of `Zr`
  have hzE : |val (redZM m x) - Zr| ≤ ez := by
    by_cases h : |X| < 1 / 128
    · rw [hezd, ite_eq_left h]; exact hze.trans (by norm_num)
    · rw [hezd, ite_eq_right h]
      obtain ⟨-, -, hv⟩ := hzx (not_lt.1 h)
      rw [hv, sub_self, abs_zero]
  -- the exact reduced arguments
  obtain ⟨hip1, hip2⟩ := ip_bounds
  unfold ipLo at hip1
  unfold ipHi at hip2
  push_cast at hip1 hip2
  have hXip : |X * (128 / Real.pi) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 28 := by
    rw [← mul_sub, abs_mul]
    have : |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 1 / 2 ^ 48 := by
      rw [abs_le]; constructor <;> linarith only [hip1, hip2]
    calc |X| * |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 1048576 * (1 / 2 ^ 48) :=
          mul_le_mul hX20 this (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 28 := by norm_num
  have hXM : |X * (128 / Real.pi - 170891319 / 4194304)| ≤ 1 / 16 := by
    rw [abs_mul]
    have : |128 / Real.pi - 170891319 / 4194304| ≤ 1 / 2 ^ 24 := by
      rw [abs_le]; constructor <;> linarith only [hip1, hip2]
    calc |X| * |128 / Real.pi - 170891319 / 4194304| ≤ 1048576 * (1 / 2 ^ 24) :=
          mul_le_mul hX20 this (abs_nonneg _) (by norm_num)
      _ = 1 / 16 := by norm_num
  set T0 := X * (128 / Real.pi) - K0 with hT0
  have eT0 : T0 = Zr + X * (128 / Real.pi - 170891319 / 4194304) := by rw [hT0, hZr]; ring
  have hT0b : |T0| ≤ 1 + 1 / 2 ^ 25 := by
    have e : T0 = (X * (128 / Real.pi) - X * (5734161139222659 / 140737488355328)) +
        (X * (5734161139222659 / 140737488355328) - K0) := by rw [hT0]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hXip, hK]
  have hu : 2 * u = 1 / 4503599627370496 := by rw [u_eq]; norm_num
  -- `t0`
  obtain ⟨ht0f, ht0e⟩ := redM_tail m hx hlo hhi hzf hez0 (hez1.trans (by norm_num))
    (by linarith only [hZb]) hzE
  rw [← eT0] at ht0e
  have ht0d : ExecFloat.Binary.add (redZM m x) (redPM m x) m = redT0M m x := rfl
  rw [ht0d] at ht0f ht0e
  have ht0T : |val (redT0M m x) - T0| ≤ 1 / 2 ^ 46 := by
    rw [hu] at ht0e
    have : 1 / 4503599627370496 * |T0| ≤ 1 / 4503599627370496 * (1 + 1 / 2 ^ 25) :=
      mul_le_mul_of_nonneg_left hT0b (by norm_num)
    linarith only [this, ht0e, hδ1, hδd]
  have hlt1 := F64.lt_iff hHf ht0f
  have hlt2 := F64.lt_iff ht0f hMHf
  rw [hHv] at hlt1
  rw [hMHv] at hlt2
  have ht0a := abs_le.1 ht0T
  by_cases c1 : (ExecFloat.Binary.ofNatBits wRHalf : Binary64) < redT0M m x
  · -- `t0 > 1/2`: one entry up
    have hc := hlt1.1 c1
    simp only [crRedFM, ite_eq_left c1]
    have hZp : 0 < Zr := by
      rw [eT0] at ht0a; have := (abs_le.1 hXM).2; linarith only [ht0a.2, hc, this]
    have hpos : 0 < ((1 : ℤ) : ℝ) * Zr := by push_cast; linarith only [hZp]
    obtain ⟨hsf, hse, hsx⟩ := redM_shift m hzf h1f (σ := 1) (Or.inl rfl) (by rw [h1v]; norm_num)
      hZb hpos hze
    have hsE : |val (ExecFloat.Binary.sub (redZM m x) (ExecFloat.Binary.ofNatBits wROne) m) -
        (Zr - ((1 : ℤ) : ℝ))| ≤ ez := by
      by_cases h : |X| < 1 / 128
      · rw [hezd, ite_eq_left h]; exact hse
      · rw [hezd, ite_eq_right h]
        obtain ⟨n, hn, hv⟩ := hzx (not_lt.1 h)
        rw [hsx ⟨n, hn⟩ hv, sub_self, abs_zero]
    obtain ⟨htf, hte⟩ := redM_tail m hx hlo hhi hsf hez0 (hez1.trans (by norm_num))
      (by push_cast; rw [abs_le] at hZb ⊢; constructor <;> linarith only [hZb.1, hZb.2, hZp]) hsE
    have eT : X * (128 / Real.pi) - ((K0 + 1 : ℤ) : ℝ) =
        Zr - ((1 : ℤ) : ℝ) + X * (128 / Real.pi - 170891319 / 4194304) := by
      rw [hZr]; push_cast; ring
    refine ⟨K0 + 1, δ, ?_, htf, ?_, hδ0, hδ1, hδ2, by rw [eT]; exact hte⟩
    · have := (redI0M m x).isLt
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]
      omega
    · have e : X * (128 / Real.pi) - ((K0 + 1 : ℤ) : ℝ) = T0 - 1 := by rw [hT0]; push_cast; ring
      rw [e, abs_le]; constructor <;> linarith only [ht0a.1, ht0a.2, hc, abs_le.1 hT0b]
  by_cases c2 : redT0M m x < (ExecFloat.Binary.ofNatBits wRMHalf : Binary64)
  · -- `t0 < -1/2`: one entry down
    have hc := hlt2.1 c2
    simp only [crRedFM, ite_eq_right c1, ite_eq_left c2]
    have hZp : Zr < 0 := by
      rw [eT0] at ht0a; have := (abs_le.1 hXM).1; linarith only [ht0a.1, hc, this]
    have hpos : 0 < ((-1 : ℤ) : ℝ) * Zr := by push_cast; linarith only [hZp]
    obtain ⟨hsf, hse, hsx⟩ := redM_shift m hzf hM1f (σ := -1) (Or.inr rfl) (by rw [hM1v]; norm_num)
      hZb hpos hze
    have hsE : |val (ExecFloat.Binary.sub (redZM m x) (ExecFloat.Binary.ofNatBits wRMOne) m) -
        (Zr - ((-1 : ℤ) : ℝ))| ≤ ez := by
      by_cases h : |X| < 1 / 128
      · rw [hezd, ite_eq_left h]; exact hse
      · rw [hezd, ite_eq_right h]
        obtain ⟨n, hn, hv⟩ := hzx (not_lt.1 h)
        rw [hsx ⟨n, hn⟩ hv, sub_self, abs_zero]
    obtain ⟨htf, hte⟩ := redM_tail m hx hlo hhi hsf hez0 (hez1.trans (by norm_num))
      (by push_cast; rw [abs_le] at hZb ⊢; constructor <;> linarith only [hZb.1, hZb.2, hZp]) hsE
    have eT : X * (128 / Real.pi) - ((K0 - 1 : ℤ) : ℝ) =
        Zr - ((-1 : ℤ) : ℝ) + X * (128 / Real.pi - 170891319 / 4194304) := by
      rw [hZr]; push_cast; ring
    refine ⟨K0 - 1, δ, ?_, htf, ?_, hδ0, hδ1, hδ2, by rw [eT]; exact hte⟩
    · have := (redI0M m x).isLt
      rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl]
      omega
    · have e : X * (128 / Real.pi) - ((K0 - 1 : ℤ) : ℝ) = T0 + 1 := by rw [hT0]; push_cast; ring
      rw [e, abs_le]; constructor <;> linarith only [ht0a.1, ht0a.2, hc, abs_le.1 hT0b]
  · -- no correction
    simp only [crRedFM, ite_eq_right c1, ite_eq_right c2]
    have h1 : val (redT0M m x) ≤ 1 / 2 := not_lt.1 (fun h => c1 (hlt1.2 h))
    have h2 : -1 / 2 ≤ val (redT0M m x) := not_lt.1 (fun h => c2 (hlt2.2 h))
    refine ⟨K0, δ, hidx, ht0f, ?_, hδ0, hδ1, hδ2, ht0e⟩
    rw [abs_le]; constructor <;> linarith only [ht0a.1, ht0a.2, h1, h2]

end Mathri.Sin
