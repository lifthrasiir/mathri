/-
What the programs of `Mathri.Pi.F64.AnyMode.RowFn` compute in any mode: the exact reduction (`rowRedM_spec`), then
the three cases of the main path, a zero, `±1`, or the last step on a pair close to the value (`sinRow_out`,
`cosRow_out`).
-/
module

public import Mathri.Pi.F64.AnyMode.RowFn
public import Mathri.Pi.F64.AnyMode.NoFma.Spec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

private theorem consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wAn128 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAn128 : Binary64) = 128) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wAnN128th : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAnN128th : Binary64) = -(1 / 128)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wCd : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wCd : Binary64) = 6755399441055744) := by
  have a := of_decodes (w := wAn128) (q := 128) (by decide +kernel)
  have b := of_decodes (w := wAnN128th) (q := -(1 / 128)) (by decide +kernel)
  have c := of_decodes (w := wCd) (q := 6755399441055744) (by decide +kernel)
  push_cast at a b c
  exact ⟨a, b, c⟩

/-- **The reduction is exact in every mode.** -/
theorem rowRedM_spec (m : Mode) {y : Binary64} (hy : Fin64 y) (hlo : val y = 0 ∨ 1 / 2 ^ 60 ≤ |val y|)
    (hhi : |val y| < 2 ^ 27) :
    ∃ K : ℤ, ((rowIM m y).toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32 ∧ Fin64 (rowTM m y) ∧ val (rowTM m y) = val y - K / 128 ∧
      |val (rowTM m y)| ≤ 1 / 256 ∧ (val (rowTM m y) = 0 ∨ 1 / 2 ^ 200 ≤ |val (rowTM m y)|) := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩⟩ := consts
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hp : |val y * 128| < 2 ^ 34 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]; linarith only [hhi]
  have g128 : OnGrid (val y * val (ExecFloat.Binary.ofNatBits wAn128 : Binary64)) := by
    obtain ⟨M, e, hM, hMb, he⟩ := onGrid_val hy
    exact ⟨M, e + 7, by
      rw [v1, hM, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num]; ring,
      hMb, by omega⟩
  obtain ⟨fp, vp⟩ := mulM_exact m hy f1 (by rw [v1]; linarith only [hp, big]) g128
  rw [v1] at vp
  obtain ⟨fk, K, vk, hK⟩ := rneD_spec fp (by rw [vp]; exact hp.trans (by norm_num))
  rw [vp] at hK
  change Fin64 (rowKM m y) at fk
  change val (rowKM m y) = K at vk
  have hK' := abs_le.1 hK
  have hp' := abs_lt.1 hp
  have Kb : |K| ≤ 2 ^ 34 := by
    have h1 : (K : ℝ) < 2 ^ 34 + 1 := by linarith only [hK'.1, hp'.2]
    have h2 : -(2 ^ 34 + 1 : ℝ) < K := by linarith only [hK'.2, hp'.1]
    have h1' : K < 2 ^ 34 + 1 := by exact_mod_cast h1
    have h2' : -(2 ^ 34 + 1) < K := by exact_mod_cast h2
    rw [abs_le]; omega
  have Kb' := abs_le.1 Kb
  have KbR : |(K : ℝ)| ≤ 2 ^ 34 := by rw [← Int.cast_abs]; exact_mod_cast Kb
  -- the index
  have gi : OnGrid (((K + 6755399441055744 : ℤ) : ℝ) * 2 ^ (0 : ℤ)) :=
    onGrid_of_int_le _ _ (by rw [abs_le]; omega) (by norm_num)
  rw [zpow_zero, mul_one] at gi
  have ei : val (rowKM m y) + val (ExecFloat.Binary.ofNatBits wCd : Binary64) = ((K + 6755399441055744 : ℤ) : ℝ) := by
    rw [vk, v3]; push_cast; rfl
  obtain ⟨fi, vi⟩ := addM_exact m fk f3 (by
    rw [vk, v3]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)]; linarith only [KbR, big]) (by rw [ei]; exact gi)
  rw [ei] at vi
  have hi : ((rowIM m y).toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32 := by
    have h := toNatBits_int _ fi _ vi (by omega) (by omega)
    have hlt := toNatBits_lt64 (ExecFloat.Binary.add (rowKM m y) (ExecFloat.Binary.ofNatBits wCd) m)
    unfold rowIM
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  -- the reduced argument
  have hr : |val y - K / 128| ≤ 1 / 256 := by
    rw [abs_le]; constructor <;> linarith only [hK'.1, hK'.2]
  have hg : OnGrid (val y - K / 128) ∧ (val y - K / 128 = 0 ∨ 1 / 2 ^ 200 ≤ |val y - K / 128|) := by
    by_cases h0 : K = 0
    · rw [h0, Int.cast_zero, zero_div, sub_zero]
      exact ⟨onGrid_val hy, hlo.imp_right fun h => le_trans (by norm_num) h⟩
    have h1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 : (2 : ℝ) ^ (-8 : ℤ) ≤ |val y| := by
      have h3 := abs_sub_abs_le_abs_sub ((K : ℝ) / 128) (val y)
      rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at h3
      rw [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num]; linarith only [h1, h3, hr]
    obtain ⟨q, hq⟩ := exists_int_of_le (onGrid_val hy) _ h2
    have e : val y - K / 128 = ((q - K * 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-60 : ℤ) := by
      rw [hq]; push_cast; norm_num; ring
    have hp : (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 := by norm_num
    have hb : |q - K * 2 ^ 53| ≤ 2 ^ 52 := by
      rw [e, abs_mul, abs_of_pos (two_zpow_pos _), hp] at hr
      have : |((q - K * 2 ^ 53 : ℤ) : ℝ)| ≤ 2 ^ 52 := by
        generalize |((q - K * 2 ^ 53 : ℤ) : ℝ)| = A at hr ⊢; linarith only [hr]
      rw [← Int.cast_abs] at this; exact_mod_cast this
    refine ⟨by rw [e]; exact onGrid_of_int_le _ _ (hb.trans (by norm_num)) (by norm_num), ?_⟩
    by_cases hz : q - K * 2 ^ 53 = 0
    · left; rw [e, hz, Int.cast_zero, zero_mul]
    · right
      have h5 : (1 : ℝ) ≤ |((q - K * 2 ^ 53 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      rw [e, abs_mul, abs_of_pos (two_zpow_pos _), hp]
      generalize |((q - K * 2 ^ 53 : ℤ) : ℝ)| = A at h5 ⊢; linarith only [h5]
  have et : val (rowKM m y) * val (ExecFloat.Binary.ofNatBits wAnN128th : Binary64) + val y = val y - K / 128 := by
    rw [vk, v2]; ring
  obtain ⟨ft, vt⟩ := fmaM_val m fk f2 hy (by rw [et]; exact hr.trans (le_trans (by norm_num) big))
  rw [et, roundAtM_of_onGrid m hg.1] at vt
  change Fin64 (rowTM m y) at ft
  change val (rowTM m y) = _ at vt
  exact ⟨K, hi, ft, vt, by rw [vt]; exact hr, by rw [vt]; exact hg.2⟩

/-- What the last step is given: a pair close to `v`, which is at most 1 and not tiny. -/
structure RowNear (h l : Binary64) (v : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  err : |val h + val l - v| ≤ 336 / 2 ^ 69 * |v|
  hl : |val l| ≤ 1 / 4000 * |v|
  lo : 1 / 2 ^ 70 ≤ |v|
  hi : |v| ≤ 1

/-- The kernel's pair at `y` off the multiples of 1/2. -/
theorem rowKerM_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (m : Mode) (cos : Bool) {y : Binary64} (hy : Fin64 y)
    (hlo : val y = 0 ∨ 1 / 2 ^ 60 ≤ |val y|) (hhi : |val y| < 2 ^ 27) (hn : ∀ i : ℤ, val y ≠ i / 2) :
    RowNear (rowKerM W m (rowOff cos (rowIM m y)) (rowTM m y)).1 (rowKerM W m (rowOff cos (rowIM m y)) (rowTM m y)).2
      (if cos then Real.cos (Real.pi * val y) else Real.sin (Real.pi * val y)) := by
  obtain ⟨K, hK, ft, vt, ht, ht0⟩ := rowRedM_spec m hy hlo hhi
  have y60 : 1 / 2 ^ 60 ≤ |val y| := hlo.resolve_left fun h0 => hn 0 (by rw [h0]; simp)
  have hKo : ((rowOff cos (rowIM m y)).toNat : ℤ) % 256 = (K + if cos then 64 else 0) % 256 := by
    cases cos
    · simp only [rowOff, Bool.false_eq_true, ite_false]; omega
    · simp only [rowOff, ite_true, BitVec.toNat_add, show (64#32).toNat = 64 from rfl]; omega
  have ev : (if cos then Real.cos (Real.pi * val y) else Real.sin (Real.pi * val y)) =
      Real.sin (((K + if cos then 64 else 0 : ℤ) : ℝ) * Real.pi / 128 + val (rowTM m y) * Real.pi) := by
    cases cos
    · simp only [Bool.false_eq_true, ite_false]; congr 1; rw [vt]; push_cast; ring
    · simp only [ite_true]; rw [← Real.sin_add_pi_div_two]; congr 1; rw [vt]; push_cast; ring
  have lo : 1 / 2 ^ 70 ≤ |if cos then Real.cos (Real.pi * val y) else Real.sin (Real.pi * val y)| := by
    refine le_trans (by norm_num : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61) ?_
    cases cos
    · exact pi_sin_low (onGrid_val hy) y60 fun n e => hn (2 * n) (by rw [e]; push_cast; ring)
    · exact pi_cos_low (onGrid_val hy) fun n e => hn (2 * n + 1) (by rw [e]; push_cast; ring)
  obtain ⟨f1, f2, e1, e2⟩ := rowKerM_rel m hok hcr hW hKo ft ht ht0 ev lo
  refine ⟨f1, f2, e1, e2, lo, ?_⟩
  cases cos
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

/-- The main path at `y`: an exact point with its index, or the pair near the value. -/
private theorem rowMid_cases {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (m : Mode) (cos : Bool) (E : BitVec 32 → Binary64)
    (Z : Binary64 → Binary64 → Binary64) {y : Binary64} (hy : Fin64 y) (hlo : val y = 0 ∨ 1 / 2 ^ 60 ≤ |val y|)
    (hhi : |val y| < 2 ^ 27) :
    (∃ i : ℤ, val y = i / 2 ∧ ((rowIM m y).toNat : ℤ) % 2 ^ 32 = 64 * i % 2 ^ 32 ∧ rowMidF W m cos E Z y = E (rowIM m y)) ∨
    ((∀ i : ℤ, val y ≠ i / 2) ∧ ∃ h l : Binary64, rowMidF W m cos E Z y = Z h l ∧
      RowNear h l (if cos then Real.cos (Real.pi * val y) else Real.sin (Real.pi * val y))) := by
  obtain ⟨K, hK, ft, vt, ht, ht0⟩ := rowRedM_spec m hy hlo hhi
  unfold rowMidF
  have ex : piExW (rowTM m y) (rowIM m y) 63#32 0#32 = 0#64 ↔ ∃ i : ℤ, val y = i / 2 := by
    rw [pi_exW ft, pi_and63 hK]
    refine ⟨fun ⟨h0, hm⟩ => ⟨K / 64, ?_⟩, fun ⟨j, hj⟩ => ?_⟩
    · have e : K = K / 64 * 64 := by omega
      rw [h0] at vt
      have e' : (K : ℝ) = ((K / 64 : ℤ) : ℝ) * 64 := by exact_mod_cast e
      linarith only [vt, e']
    · obtain ⟨h1, h2⟩ := pi_grid (x := val y) (r := val (rowTM m y)) (K := K) (j := 64 * j) (by rw [vt]; ring)
        (ht.trans (by norm_num)) (by rw [hj]; push_cast; ring)
      exact ⟨h1, by omega⟩
  by_cases h : piExW (rowTM m y) (rowIM m y) 63#32 0#32 = 0#64
  · left
    obtain ⟨j, hj⟩ := ex.1 h
    obtain ⟨-, h2⟩ := pi_grid (x := val y) (r := val (rowTM m y)) (K := K) (j := 64 * j) (by rw [vt]; ring)
      (ht.trans (by norm_num)) (by rw [hj]; push_cast; ring)
    exact ⟨j, hj, by rw [hK, h2], ite_eq_left h⟩
  · right
    have hn : ∀ i : ℤ, val y ≠ i / 2 := fun i hi => h (ex.2 ⟨i, hi⟩)
    exact ⟨hn, _, _, ite_eq_right h, rowKerM_near hok hcr hW m cos hy hlo hhi hn⟩

/-- **`sinpi`**, main path: at an integer the zero of `x`'s sign, at a half-integer `±1`, else the last step. -/
theorem sinRow_out {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (m : Mode) (Z : Binary64 → Binary64 → Binary64)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) {r : Binary64}
    (hr : r = rowMidF W m false (fun i => ExecFloat.Binary.ofNatBits (piNfSinW x i).toNat) Z (piArg m x)) :
    (∃ n : ℤ, val x = n ∧ r = ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat) ∨
    ((∀ n : ℤ, val x ≠ n) ∧ Fin64 r ∧ ∃ n : ℕ, val r = (-1) ^ n ∧ Real.sin (Real.pi * val x) = (-1) ^ n) ∨
    ((∀ n : ℤ, val x ≠ n) ∧ ∃ h l : Binary64, r = Z h l ∧ RowNear h l (Real.sin (Real.pi * val x))) := by
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx hlo
  have es : Real.sin (Real.pi * val x) = Real.sin (Real.pi * val (piArg m x)) := by
    rw [hj, show Real.pi * (val (piArg m x) + 2 * j) = Real.pi * val (piArg m x) + j * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  subst hr
  rcases rowMid_cases hok hcr hW m false (fun i => ExecFloat.Binary.ofNatBits (piNfSinW x i).toNat) Z fy hylo hy27 with
    ⟨i, hi, hk, e⟩ | ⟨hn, h, l, e, H⟩
  · rw [e]
    obtain ⟨w0, w1⟩ := pnf_sinW (x := x) hk
    have hxi : val x = (i + 4 * j : ℤ) / 2 := by rw [hj, hi]; push_cast; ring
    rcases Int.even_or_odd' i with ⟨n, hn | hn⟩
    · left
      exact ⟨n + 2 * j, by rw [hxi, hn]; push_cast; ring, by rw [w0 n hn]⟩
    · obtain ⟨a, b⟩ := w1 n hn
      refine .inr (.inl ⟨fun N hN => ?_, a, n.natAbs, b, by rw [es, hi, (pnf_sin_half i).2.1 n hn]⟩)
      rw [hxi] at hN
      have : ((i + 4 * j : ℤ) : ℝ) = (2 * N : ℤ) := by push_cast at hN ⊢; linarith only [hN]
      have : i + 4 * j = 2 * N := by exact_mod_cast this
      omega
  · refine .inr (.inr ⟨fun N hN => hn (2 * (N - 2 * j)) ?_, h, l, e, by rw [es]; simpa using H⟩)
    push_cast; linarith only [hj, hN]

/-- **`cospi`**, main path: at a half-integer `+0`, at an integer `±1`, else the last step. -/
theorem cosRow_out {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (m : Mode) (Z : Binary64 → Binary64 → Binary64)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) {r : Binary64}
    (hr : r = rowMidF W m true (fun i => ExecFloat.Binary.ofNatBits (piNfCosW i).toNat) Z (piArg m x)) :
    (∃ n : ℤ, val x = n + 1 / 2 ∧ r = ExecFloat.Binary.ofNatBits (0#64).toNat) ∨
    ((∀ n : ℤ, val x ≠ n + 1 / 2) ∧ Fin64 r ∧ ∃ n : ℕ, val r = (-1) ^ n ∧ Real.cos (Real.pi * val x) = (-1) ^ n) ∨
    ((∀ n : ℤ, val x ≠ n + 1 / 2) ∧ ∃ h l : Binary64, r = Z h l ∧ RowNear h l (Real.cos (Real.pi * val x))) := by
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx hlo
  have es : Real.cos (Real.pi * val x) = Real.cos (Real.pi * val (piArg m x)) := by
    rw [hj, show Real.pi * (val (piArg m x) + 2 * j) = Real.pi * val (piArg m x) + j * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  subst hr
  rcases rowMid_cases hok hcr hW m true (fun i => ExecFloat.Binary.ofNatBits (piNfCosW i).toNat) Z fy hylo hy27 with
    ⟨i, hi, hk, e⟩ | ⟨hn, h, l, e, H⟩
  · rw [e]
    obtain ⟨w0, w1⟩ := pnf_cosW hk
    have hxi : val x = (i + 4 * j : ℤ) / 2 := by rw [hj, hi]; push_cast; ring
    rcases Int.even_or_odd' i with ⟨n, hn | hn⟩
    · obtain ⟨a, b⟩ := w1 n hn
      refine .inr (.inl ⟨fun N hN => ?_, a, n.natAbs, b, by rw [es, hi, (pnf_sin_half i).2.2 n hn]⟩)
      rw [hxi] at hN
      have : ((i + 4 * j : ℤ) : ℝ) = (2 * N + 1 : ℤ) := by push_cast at hN ⊢; linarith only [hN]
      have : i + 4 * j = 2 * N + 1 := by exact_mod_cast this
      omega
    · left
      exact ⟨n + 2 * j, by rw [hxi, hn]; push_cast; ring, by rw [w0 n hn]⟩
  · refine .inr (.inr ⟨fun N hN => hn (2 * (N - 2 * j) + 1) ?_, h, l, e, by rw [es]; simpa using H⟩)
    push_cast; linarith only [hj, hN]

end Mathri.Pi
