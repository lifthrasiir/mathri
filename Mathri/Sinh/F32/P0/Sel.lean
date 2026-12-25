/-
`Mathri.Sinh.Sel`'s `sinhf` and `coshf` are faithful, with no axiom: `sinhF_spec`, `coshF_spec`. In
round-to-nearest.
-/
module

public import Mathri.Sinh.F32.P0.SelFn
public import Mathri.Sinh.Spec
import Mathri.Atan.F32.Spec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.MulOvf
import Mathri.F32.RndB
import Mathri.F64.Cvt
import Mathri.Real.Sinh
import Mathri.Sinh.F32.P0.SelKer
import Mathri.Sinh.F32.P0.SelReal
import Mathri.Sinh.F32.Spec

@[expose] public section

namespace Mathri.Sinh.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf inf32 ninf32)

set_option exponentiation.threshold 2000

/-! ## One rounding -/

/-- The rounding of a value within `2^-25` of `Y`, relatively, below the overflow, is faithful. -/
private theorem rnd_rel {y : Binary64} {Y : ℝ} (h : Fin64 y ∧ |val y - Y| ≤ 1 / 2 ^ 25 * |Y|)
    (hY : |Y| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) + 1) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - Y| ≤ 2 ^ (0 : ℤ) * F32.ulp Y := by
  obtain ⟨fy, ey⟩ := h
  have hy : |val y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    have h1 := abs_le_of_sub ey
    rw [F32.posMax_eq]; norm_num at h1 hY ⊢; linarith only [h1, hY]
  obtain ⟨f, e⟩ := F32.rndBF_spec .nearest fy hy
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul]
  refine F32.faithful_of_le e (ey.trans ?_)
  have := F32.half_ulp_rel Y
  rwa [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at this

/-- `cosh` up to the threshold. -/
private theorem cosh_le {X : ℝ} (h : |X| ≤ 11719932 / 131072) :
    |Real.cosh X| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) + 1 ∧ |Real.sinh X| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) + 1 := by
  have h1 := Mathri.Real.exp_ovf_lo h
  have h2 : Real.exp (-|X|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg X))
  have h3 : Real.cosh X ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) + 1 := by
    rw [← Real.cosh_abs, Real.cosh_eq]; norm_num at h1 ⊢; linarith only [h1, h2]
  refine ⟨by rw [abs_of_pos (Real.cosh_pos X)]; exact h3, le_trans ?_ h3⟩
  rw [Real.abs_sinh, ← Real.cosh_abs X]; exact (Real.sinh_lt_cosh _).le

/-! ## The words -/

private theorem ax_eq (x : Binary32) : axF x = wordOf x &&& 0x7fffffff#32 := rfl

private theorem ax_nat (x : Binary32) : (axF x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  F32.word_abs_toNat _ (F32.bits32_lt x)

private theorem range_iff (x : Binary32) : (axF x - wLo).toNat < (wOv - wLo).toNat ↔
    ¬ (axF x).toNat < wLo.toNat ∧ (axF x).toNat < wOv.toNat := by
  have h : (axF x).toNat < 2 ^ 32 := (axF x).isLt
  have e1 : wLo.toNat = 0x39800000 := rfl
  have e2 : wOv.toNat = 0x42b2d4fd := rfl
  have e3 : (wOv - wLo).toNat = 0x42b2d4fd - 0x39800000 := rfl
  rw [BitVec.toNat_sub, e1, e2, e3]
  omega

/-- `2^-12`'s word against `|x|`. -/
private theorem lo_iff {x : Binary32} (hx : F32.Fin32 x) :
    ((axF x).toNat < wLo.toNat → |F32.val x| < 1 / 4096) ∧ (¬ (axF x).toNat < wLo.toNat → 1 / 4096 ≤ |F32.val x|) := by
  have hc : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
  have e1 : wLo.toNat = 0x39800000 := rfl
  obtain ⟨h1, h2, h3⟩ := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  rw [ax_nat, e1]
  refine ⟨fun h => hc ▸ h1 h, fun h => ?_⟩
  rcases Nat.lt_or_ge 0x39800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact hc ▸ (h3 h').le
  · exact hc ▸ (h2 (by omega)).ge

/-- What is not below the threshold is not below `2^-12`. -/
private theorem not_lo {x : Binary32} (h : ¬ (axF x).toNat < wOv.toNat) : ¬ (axF x).toNat < wLo.toNat := by
  have e1 : wLo.toNat = 0x39800000 := rfl
  have e2 : wOv.toNat = 0x42b2d4fd := rfl
  omega

private theorem not_one {x : Binary32} (h : ¬ (axF x).toNat < wOv.toNat) :
    ¬ (axF x - 1#32).toNat < (wOv - 1#32).toNat := by
  have h' : (axF x).toNat < 2 ^ 32 := (axF x).isLt
  have e2 : wOv.toNat = 0x42b2d4fd := rfl
  have e3 : (wOv - 1#32).toNat = 0x42b2d4fc := rfl
  have e4 : (1#32).toNat = 1 := rfl
  rw [BitVec.toNat_sub, e3, e4]
  omega

/-! ## Past the overflow threshold -/

private theorem up_val : F32.Fin32 (ExecFloat.Binary.ofNatBits wUp) ∧
    F32.val (ExecFloat.Binary.ofNatBits wUp) = 2 ^ 122 := by
  have := F32.of_decodes (w := wUp) (q := 2 ^ 122) (by decide +kernel)
  push_cast at this; exact this

private theorem up_big {c : Prop} [Decidable c] (hc : ¬ c) {x : Binary32} (hx : F32.Fin32 x) (h : 64 ≤ |F32.val x|) :
    upF c x = if F32.val x < 0 then ninf32 else inf32 := by
  obtain ⟨f, v⟩ := up_val
  unfold upF
  rw [ite_eq_right hc, F32.mul_ovf hx f (by
    rw [v, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 122)]; norm_num; linarith only [h])]
  rw [v]
  by_cases h0 : F32.val x < 0
  · rw [ite_eq_left h0, ite_eq_left (mul_neg_of_neg_of_pos h0 (by norm_num))]
  · rw [ite_eq_right h0, ite_eq_right (not_lt.2 (mul_nonneg (not_lt.1 h0) (by norm_num)))]

private theorem nan_bits {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (axF x).toNat : Binary32) = true := by
  have h1 := F32.nan_ax h
  have hw := F32.bits32_lt x
  refine F32.nan_of_word ?_
  rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (axF x).isLt, ax_nat]
  rw [← ax_eq, ax_nat] at h1
  change ¬ _ < 0x7f800001 at h1
  omega

private theorem nan_not {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) : ¬ (axF x).toNat < wOv.toNat :=
  nan_ge hx (c := wOv) (by decide)

/-! ## The promises -/

/-- `x` for `|x| < 2^-12`. -/
private theorem sinh_tiny {x : Binary32} (h : |F32.val x| < 1 / 4096) :
    |F32.val x - Real.sinh (F32.val x)| ≤ F32.ulp (Real.sinh (F32.val x)) := by
  set X := F32.val x
  have hs : |X| ≤ |Real.sinh X| := by rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg X)
  have p := polS_real (r := X) (h.le.trans (by norm_num))
  have h2 : X ^ 2 ≤ 1 / 4096 ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg X) h.le 2).trans (by norm_num)
  have h0 := sq_nonneg X
  have t := abs_sub (X + X ^ 3 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * X ^ 2) - Real.sinh X)
    (X * (X ^ 2 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * X ^ 2)))
  rw [show X + X ^ 3 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * X ^ 2) - Real.sinh X -
    X * (X ^ 2 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * X ^ 2)) = X - Real.sinh X by ring,
    abs_mul X] at t
  have q : |X ^ 2 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * X ^ 2)| ≤ 1 / 67108864 := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul h2 (show 750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * X ^ 2 ≤ 1 / 5 by
      norm_num at h2 ⊢; linarith only [h2]) (by positivity) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have q' := mul_le_mul_of_nonneg_left q (abs_nonneg X)
  have u := F32.ulp_ge (Real.sinh X)
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 16777216 by norm_num] at u
  linarith only [t, p, q', u, hs, abs_nonneg X]

/-- **`sinhf` is faithful.** -/
theorem sinhF_spec : SinhSpec32 sinhF 0 := by
  have hbig : ∀ {x : Binary32}, ¬ (axF x).toNat < wOv.toNat → sinhF x = upF ((axF x).toNat < wOv.toNat) x := by
    intro x h
    unfold sinhF
    rw [ite_eq_right (fun hc => h ((range_iff x).1 hc).2), ite_eq_right (not_lo h)]
  refine ⟨fun x hx hs => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · have hb : (axF x).toNat < wOv.toNat := below_thr_sinh hx hs
    have hv := abs_le_thr hx hb
    by_cases hl : (axF x).toNat < wLo.toNat
    · have e : sinhF x = x := by
        unfold sinhF; rw [ite_eq_right (fun hc => ((range_iff x).1 hc).1 hl), ite_eq_left hl]
      rw [e, zpow_zero, one_mul]
      exact ⟨hx, sinh_tiny ((lo_iff hx).1 hl)⟩
    · have e : sinhF x = rndF (sinhK (extF x)) := by
        unfold sinhF; rw [ite_eq_left ((range_iff x).2 ⟨hl, hb⟩), ite_eq_left ((range_iff x).2 ⟨hl, hb⟩)]
      obtain ⟨fd, vd⟩ := ext_spec hx
      have k := sinh_ker fd (by rw [vd]; exact hv.trans (by norm_num)) (by rw [vd]; exact (lo_iff hx).2 hl)
      rw [vd] at k
      rw [e]
      exact rnd_rel k (cosh_le hv).2
  · have hb : ¬ (axF x).toNat < wOv.toNat := not_below hx (h.trans (le_abs_self _))
    have hv := thr_ge hx hb
    have hp : 0 < F32.val x := Real.sinh_pos_iff.1 (lt_of_lt_of_le (by norm_num) h)
    rw [hbig hb, up_big hb hx (le_trans (by norm_num) hv), ite_eq_right (not_lt.2 hp.le)]
  · have hb : ¬ (axF x).toNat < wOv.toNat := not_below hx (by
      rw [abs_of_neg (by linarith only [h, show (0 : ℝ) < 2 ^ 128 by norm_num])]; linarith only [h])
    have hv := thr_ge hx hb
    have hn : F32.val x < 0 := Real.sinh_neg_iff.1 (by linarith only [h, show (0 : ℝ) < 2 ^ 128 by norm_num])
    rw [hbig hb, up_big hb hx (le_trans (by norm_num) hv), ite_eq_left hn]
  · decide +kernel
  · decide +kernel
  · have hb := nan_not hx
    rw [hbig hb]; unfold upF; rw [ite_eq_right hb]; exact F32.nan_mul _ hx
  · intro x hx h0
    have hl : (axF x).toNat < wLo.toNat := by
      by_contra hc
      have := (lo_iff hx).2 hc
      rw [h0, abs_zero] at this; norm_num at this
    unfold sinhF; rw [ite_eq_right (fun hc => ((range_iff x).1 hc).1 hl), ite_eq_left hl]

/-- **`coshf` is faithful.** -/
theorem coshF_spec : CoshSpec32 coshF 0 := by
  have hbig : ∀ {x : Binary32}, ¬ (axF x).toNat < wOv.toNat →
      coshF x = ExecFloat.Binary.ofNatBits (axF (upF ((axF x - 1#32).toNat < (wOv - 1#32).toNat) x)).toNat := by
    intro x h
    unfold coshF; rw [ite_eq_right h]
  refine ⟨fun x hx hs => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · have hb : (axF x).toNat < wOv.toNat := below_thr hx hs
    have hv := abs_le_thr hx hb
    obtain ⟨fd, vd⟩ := ext_spec hx
    have k := cosh_ker fd (by rw [vd]; exact hv.trans (by norm_num))
    rw [vd] at k
    unfold coshF; rw [ite_eq_left hb, ite_eq_left hb]
    exact rnd_rel k (cosh_le hv).1
  · have hb : ¬ (axF x).toNat < wOv.toNat := by
      intro hc
      have := (small_of_le (abs_nonneg _) (abs_le_thr hx hc)).1
      rw [Real.cosh_abs] at this
      linarith only [this, h]
    have hv := thr_ge hx hb
    rw [hbig hb, up_big (not_one hb) hx (le_trans (by norm_num) hv)]
    split_ifs <;> decide +kernel
  · have hb := nan_not hx
    rw [hbig hb]
    refine nan_bits ?_
    unfold upF; rw [ite_eq_right (not_one hb)]; exact F32.nan_mul _ hx
  · decide +kernel
  · decide +kernel

end Mathri.Sinh.Sel
