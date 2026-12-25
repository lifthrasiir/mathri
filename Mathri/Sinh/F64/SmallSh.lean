/-
The path of `sinh` below `1/16` (`Mathri.Sinh.smallShFn`): `x + x·w` is within `2^-54·|x|` of
`sinh x`, so its rounding is faithful (`shLow_faithful`), and a zero comes back with its sign
(`shLow_zero`). No axiom.
-/
module

public import Mathri.Sinh.F64.SmallShFn
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Sinh.F32.Poly
import Mathri.Sinh.F64.SinhPoly
import Mathri.Sinh.F64.Wide

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `z·p(z)` for `2^-40 ≤ b ≤ 1/16`. -/
private theorem shLowW_spec {b : Binary64} (fb : Fin64 b) (h0 : 1 / 2 ^ 40 ≤ val b)
    (h1 : val b ≤ 1 / 16) : Fin64 (shLowW b) ∧ 0 ≤ val (shLowW b) ∧
      |val (shLowW b) - val b ^ 2 * (1 / 6 + val b ^ 2 / 120 + (val b ^ 2) ^ 2 / 5040 +
        (val b ^ 2) ^ 3 / 362880)| ≤ val b ^ 2 / 2 ^ 52 := by
  obtain ⟨⟨f3, r3⟩, ⟨f5, r5⟩, ⟨f7, r7⟩, ⟨f9, r9⟩⟩ := shCoefs64
  have one : ∀ {c d e : ℝ}, |c - d| ≤ e → |d| + e ≤ 1 → |c| ≤ 1 := fun h h' => (abs_le_of_sub h).trans h'
  have b3 := one r3 (by norm_num [abs_of_pos])
  have b5 := one r5 (by norm_num [abs_of_pos])
  have b7 := one r7 (by norm_num [abs_of_pos])
  have b9 := one r9 (by norm_num [abs_of_pos])
  have hb0 : 0 < val b := lt_of_lt_of_le (by norm_num) h0
  have hA : |val b| ≤ 1 / 8 := by rw [abs_of_pos hb0]; linarith only [h1]
  obtain ⟨g2, e2, a2b⟩ := rn_mul fb fb hA hA (by norm_num)
  obtain ⟨g9, e9, a9⟩ := rn_mul g2 f9 a2b b9 (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rn_add f7 g9 b7 a9 (by norm_num)
  obtain ⟨g7', e7', a7'⟩ := rn_mul g2 g7 a2b a7 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rn_add f5 g7' b5 a7' (by norm_num)
  obtain ⟨g5', e5', a5'⟩ := rn_mul g2 g5 a2b a5 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_add f3 g5' b3 a5' (by norm_num)
  obtain ⟨gw, ew, -⟩ := rn_mul g2 g3 a2b a3 (by norm_num)
  have hX0 : 0 ≤ val b * val b := by positivity
  have hX1 : val b * val b ≤ 1 / 256 := by
    have := mul_le_mul h1 h1 hb0.le (by norm_num); linarith only [this]
  have hXl : 1 / 2 ^ 80 ≤ val b * val b := by
    have := mul_le_mul h0 h0 (by positivity) hb0.le; norm_num at this ⊢; linarith only [this]
  have ep' := e2
  rw [abs_of_nonneg hX0] at ep'
  obtain ⟨hq, hq'⟩ := sh_horner u_eq η_le hX0 (hX1.trans (by norm_num)) ep' r3 r5 r7 r9 e9 e7 e7' e5 e5' e3
  unfold shLowW
  dsimp only
  set z := b * b
  set q := d64 wS3d + z * (d64 wS5d + z * (d64 wS7d + z * d64 wS9d))
  set s := val b * val b with hs
  have hs2 : val b ^ 2 = s := by rw [hs, sq]
  rw [hs2]
  set p := 1 / 6 + s / 120 + s ^ 2 / 5040 + s ^ 3 / 362880 with hp
  have hη := η_le
  have hu := u_eq
  have ez : |val z - s| ≤ s * (1 / 2 ^ 52) := by
    rw [hu] at ep'; norm_num at hη hXl ep' ⊢; linarith only [ep', hη, hXl]
  have hz : |val z| ≤ s * (1 + 1 / 2 ^ 52) := by
    have := abs_le_of_sub ez; rw [abs_of_nonneg hX0] at this; linarith only [this]
  have m1 := pm ez hq'
  have m2 := pm (abs_of_nonneg hX0).le hq
  have m3 := pm hz hq'
  have E : |val (z * q) - s * p| ≤ s / 2 ^ 52 := by
    rw [show val (z * q) - s * p = (val (z * q) - val z * val q) + ((val z - s) * val q + s * (val q - p)) by ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le ((val z - s) * val q) (s * (val q - p))
    rw [hu] at ew m2
    norm_num [-abs_mul] at ew m1 m2 m3 hη hXl ⊢; linarith only [a, ew, m1, m2, m3, hη, hXl]
  refine ⟨gw, ?_, E⟩
  have hp0 : 1 / 6 ≤ p := by
    have : 0 ≤ s / 120 + s ^ 2 / 5040 + s ^ 3 / 362880 := by positivity
    rw [hp]; linarith only [this]
  have := (abs_le.1 E).1
  have h6 := mul_le_mul_of_nonneg_left hp0 hX0
  norm_num at this ⊢; linarith only [this, h6, hX0]

/-- `b = max(|x|, 2^-40)`. -/
private theorem coshArg_max {x : Binary64} (hx : Fin64 x) : Fin64 (coshArg x) ∧
    (val (coshArg x) = |val x| ∧ 1 / 2 ^ 40 ≤ |val x| ∨ val (coshArg x) = 1 / 2 ^ 40 ∧ |val x| < 1 / 2 ^ 40) := by
  obtain ⟨fa, va⟩ := wideAbs_spec hx
  change Fin64 (absF64 x) at fa
  change val (absF64 x) = |val x| at va
  obtain ⟨fc, vc⟩ := of_decodes (w := wTinyC) (q := 1 / 2 ^ 40) (by decide +kernel)
  push_cast at vc
  unfold coshArg
  split_ifs with h
  · rw [lt_iff fa fc, va, vc] at h; exact ⟨fc, .inr ⟨vc, h⟩⟩
  · rw [lt_iff fa fc, va, vc] at h; exact ⟨fa, .inl ⟨va, not_lt.1 h⟩⟩

/-- **The path is faithful.** -/
theorem shLow_faithful {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 16) :
    Fin64 (shLowF x) ∧ |val (shLowF x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)) := by
  obtain ⟨fb, hb⟩ := coshArg_max hx
  have hb1 : 1 / 2 ^ 40 ≤ val (coshArg x) ∧ val (coshArg x) ≤ 1 / 16 := by
    rcases hb with ⟨e, h'⟩ | ⟨e, -⟩ <;> rw [e]
    · exact ⟨h', h⟩
    · norm_num
  obtain ⟨fw, w0, ew⟩ := shLowW_spec fb hb1.1 hb1.2
  have a0 := abs_nonneg (val x)
  have hsh : |val x| ≤ |Real.sinh (val x)| := by
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 a0
  -- on `|x|`
  have key : abs (|val x| + |val x| * val (shLowW (coshArg x)) - Real.sinh |val x|) ≤ |val x| / 2 ^ 54 := by
    set X := |val x|
    have tay := Mathri.Real.sinh_taylor9 a0 (h.trans (by norm_num))
    have x2 : X ^ 2 ≤ 1 / 256 := by
      have := pow_le_pow_left₀ a0 h 2; norm_num at this ⊢; exact this
    rcases hb with ⟨e, h'⟩ | ⟨e, h'⟩ <;> rw [e] at ew
    · have m := mul_le_mul_of_nonneg_left ew a0
      rw [← abs_of_nonneg a0, ← abs_mul, abs_of_nonneg a0] at m
      have t11 : X ^ 11 / 2 ^ 25 ≤ X * (1 / 2 ^ 65) := by
        have := pow_le_pow_left₀ (by positivity) x2 5
        have m5 := mul_le_mul_of_nonneg_left this a0
        rw [show X ^ 11 = X * (X ^ 2) ^ 5 by ring]; norm_num at m5 ⊢; linarith only [m5]
      have mx := mul_le_mul_of_nonneg_left x2 a0
      have s := abs_sub (X * (val (shLowW (coshArg x)) - X ^ 2 * (1 / 6 + X ^ 2 / 120 + (X ^ 2) ^ 2 / 5040 +
        (X ^ 2) ^ 3 / 362880))) (Real.sinh X - (X + X ^ 3 / 6 + X ^ 5 / 120 + X ^ 7 / 5040 + X ^ 9 / 362880))
      rw [show X * (val (shLowW (coshArg x)) - X ^ 2 * (1 / 6 + X ^ 2 / 120 + (X ^ 2) ^ 2 / 5040 +
        (X ^ 2) ^ 3 / 362880)) - (Real.sinh X - (X + X ^ 3 / 6 + X ^ 5 / 120 + X ^ 7 / 5040 + X ^ 9 / 362880)) =
        X + X * val (shLowW (coshArg x)) - Real.sinh X by ring] at s
      norm_num [-abs_mul] at m t11 mx ⊢; linarith only [s, m, tay, t11, mx, a0]
    · -- both are `X` to the last place
      have w1 : val (shLowW (coshArg x)) ≤ 17 / 100 / 2 ^ 80 := by
        have := (abs_le.1 ew).2; norm_num at this ⊢; linarith only [this]
      have m := mul_le_mul_of_nonneg_left w1 a0
      have m0 := mul_nonneg a0 w0
      have y2 : X ^ 2 ≤ 1 / 2 ^ 80 := by
        have := pow_le_pow_left₀ a0 h'.le 2; norm_num at this ⊢; exact this
      have c3 : X ^ 3 ≤ X * (1 / 2 ^ 80) := by
        rw [show X ^ 3 = X * X ^ 2 by ring]; exact mul_le_mul_of_nonneg_left y2 a0
      have pw : ∀ n : ℕ, X ^ (n + 3) ≤ X ^ 3 := fun n =>
        pow_le_pow_of_le_one a0 (h.trans (by norm_num)) (by omega)
      have p5 := pw 2
      have p7 := pw 4
      have p9 := pw 6
      have p11 := pw 8
      have t2 := (abs_le.1 tay).2
      have hs := Real.self_le_sinh_iff.2 a0
      norm_num at m c3 t2 p5 p7 p9 p11 ⊢
      rw [abs_le]; constructor <;> linarith only [m, m0, c3, t2, hs, p5, p7, p9, p11, a0]
  -- with the sign of `x`
  have hV : |val x * val (shLowW (coshArg x)) + val x - Real.sinh (val x)| ≤ |val x| / 2 ^ 54 := by
    rcases le_total 0 (val x) with h0 | h0
    · rw [abs_of_nonneg h0] at key ⊢; rwa [add_comm (val x * _)]
    · rw [abs_of_nonpos h0, Real.sinh_neg] at key
      rw [abs_of_nonpos h0, ← abs_neg]
      rwa [show -(val x * val (shLowW (coshArg x)) + val x - Real.sinh (val x)) =
        -val x + -val x * val (shLowW (coshArg x)) - -Real.sinh (val x) by ring]
  unfold shLowF
  have hs1 : |Real.sinh (val x)| ≤ 2 := by
    have h1 : |Real.sinh (val x)| ≤ Real.sinh 1 := by
      rw [Real.abs_sinh]; exact Real.sinh_le_sinh.2 (h.trans (by norm_num))
    refine h1.trans ?_
    rw [Real.sinh_eq]
    have e1 := Real.exp_one_lt_d9
    have e2 := Real.exp_pos (-1)
    linarith only [e1, e2]
  have ff := fma_fin hx fw hx (by
    have b1 := abs_le_of_sub hV
    refine b1.trans (le_trans (b := (2 : ℝ) ^ (5 : ℤ)) ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    norm_num; linarith only [hs1, h])
  refine ⟨ff, ?_⟩
  rw [fma_val ff]
  refine faithful (hV.trans ?_)
  have := ulp_ge (Real.sinh (val x))
  rw [zpow_neg] at this
  norm_num at this ⊢; linarith only [this, hsh]

/-- A zero comes back. -/
theorem shLow_zero {x : Binary64} (hx : Fin64 x) (h : val x = 0) : shLowF x = x := by
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    by_contra hc; exact (val_word_sign x hx).2.2.1 hc h
  have hl := toNatBits_lt64 x
  have hw : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by omega
  have e : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases hw with hw | hw <;> rw [hw] at e <;> rw [e] <;> decide +kernel

/-! ## The function -/

/-- A property of the composition from those of its three parts. -/
private theorem low_comp {α : Type} {P : Binary64 → α → Prop} {lo hi : BitVec 64}
    {main low slow : Binary64 → α} (hm : ∀ x, P x (main x)) (hs : ∀ x, P x (slow x))
    (h : ∀ x, Fin64 x → |val x| ≤ 1 / 16 → P x (low x)) (x : Binary64) :
    P x (quickShellF lo hi main (lowShellF low slow) x) := by
  have hin : P x (lowShellF low slow x) := by
    unfold lowShellF
    split_ifs with hw
    · rw [sp64_absW] at hw
      have e : wSmallHi.toNat = 0x3fb0000000000000 := rfl
      have hx : Fin64 x := fin_of_magword (by omega)
      have := (word_cmp hx (c := wSmallHi.toNat) (by rw [e]; norm_num)).1 hw
      rw [show wordAbs wSmallHi.toNat = 1 / 16 from wordAbs_loS] at this
      exact h x hx this.le
    · exact hs x
  unfold quickShellF at hin ⊢
  split_ifs
  · exact hm x
  · exact hin

/-- **`sinh`** within `2^p` ulp with the path below `1/16`. -/
theorem smallSh_spec {p : ℤ} (hp : 0 ≤ p) {lo hi : BitVec 64} {main slow : Fn1D}
    (hm : SinhSpec64 main.run p) (hs : SinhSpec64 slow.run 0) (slowName name : String) :
    SinhSpec64 (smallShFn lo hi main slow slowName name).run p := by
  rw [funext (smallShFn_run lo hi main slow slowName name)]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hm
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hs
  have up : ∀ Y : ℝ, 2 ^ (0 : ℤ) * ulp Y ≤ 2 ^ p * ulp Y := fun Y =>
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
      ((by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) * |Y|).trans (ulp_ge Y))
  have big : ∀ X : ℝ, |X| ≤ 1 / 16 → ¬ (2 : ℝ) ^ 1024 ≤ Real.cosh X := fun X hX hc => by
    have := wide_big hc; linarith only [this, hX]
  exact ⟨low_comp (P := fun x y => Fin64 x → |Real.sinh (val x)| < 2 ^ 1024 →
      Fin64 y ∧ |val y - Real.sinh (val x)| ≤ 2 ^ p * ulp (Real.sinh (val x))) m1
      (fun x hx h => ⟨(s1 x hx h).1, (s1 x hx h).2.trans (up _)⟩) (fun x hx a _ _ => by
        obtain ⟨f, e⟩ := shLow_faithful hx a
        exact ⟨f, (by rwa [zpow_zero, one_mul] : _ ≤ 2 ^ (0 : ℤ) * ulp (Real.sinh (val x))).trans (up _)⟩),
    low_comp (P := fun x y => Fin64 x → 2 ^ 1024 ≤ Real.sinh (val x) → y = inf64) m2 s2
      (fun x _ a _ h => absurd (h.trans (Real.sinh_lt_cosh _).le) (big _ a)),
    low_comp (P := fun x y => Fin64 x → Real.sinh (val x) ≤ -2 ^ 1024 → y = ninf64) m3 s3
      (fun x _ a _ h => absurd (show (2 : ℝ) ^ 1024 ≤ Real.cosh (-val x) from
        le_trans (by rw [Real.sinh_neg]; linarith only [h]) (Real.sinh_lt_cosh (-val x)).le)
        (big _ (by rwa [abs_neg]))),
    low_comp (P := fun x y => x = inf64 → y = inf64) (fun x h => h ▸ m4) (fun x h => h ▸ s4)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    low_comp (P := fun x y => x = ninf64 → y = ninf64) (fun x h => h ▸ m5) (fun x h => h ▸ s5)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    low_comp (P := fun x y => ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN y = true)
      m6 s6 (fun x hx _ h => absurd hx (not_fin_of_nan h)),
    low_comp (P := fun x y => Fin64 x → val x = 0 → y = x) m7 s7 (fun x hx _ _ h => shLow_zero hx h)⟩

end Mathri.Sinh
