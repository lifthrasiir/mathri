/-
The fast path of the correctly rounded binary64 `exp2`: the kernel of `p0`, then Ziv's test.

* `e64_ziv`: as `Mathri.Sin.c64_ziv`, for a positive `y ∈ [1/4, 2]`: if `h + l` is within
  `δ ≤ 44·2^-69·y` of `y` and `|l| ≤ 2^-12·y`, the roundings `RN(h + RN(l - e))` and
  `RN(h + RN(l + e))`, `e = RN(h·2^-63)`, bracket `RN(y)`; when they agree they are `RN(y)`.
* `e64FastF_spec`: from `-1022` up, when the test passes, `lb = RN(T)`, `T = 2^(x - ie)`, and the
  word of `lb` plus `ie·2^52` is `RN(T)·2^ie = RN(2^x)` (rounding commutes with `2^ie` in the
  normal range, and `RN(2^x)` stays below `2^1024` since `x ≤ 1024 - 2^-43`).
-/
module

public import Mathri.Exp2.F64.Spec
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem le_8_1023 {v : ℝ} (h : |v| ≤ 8) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_of_eq_of_le (by norm_num : (8 : ℝ) = 2 ^ (3 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **Ziv's rounding test** on a positive `y ∈ [1/4, 2]`. -/
theorem e64_ziv {h l E : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = 1 / 2 ^ 63) (hy : |val h + val l - y| ≤ δ) (hδ : δ ≤ 44 / 2 ^ 69 * y)
    (hl : |val l| ≤ y / 2 ^ 12) (hlow : 1 / 4 ≤ y) (hy1 : y ≤ 2)
    (heq : val (h + (l - h * E)) = val (h + (l + h * E))) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = Model.roundAt fmt y := by
  have hu := u_val
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set H := val h with hHd
  set L := val l with hLd
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  obtain ⟨hlb1, hlb2⟩ := abs_le.1 hl
  have hp : 1 / 8 ≤ H := by linarith only [hyb1, hδ, hlb2, hlow]
  have hHy : y ≤ (1 + 1 / 2 ^ 11) * H := by linarith only [hyb1, hδ, hlb2, hlow]
  have hH : H ≤ 3 := by linarith only [hyb2, hδ, hlb1, hy1]
  have hL1 : |L| ≤ 1 := by linarith only [hl, hy1]
  have fe : Fin64 (h * E) := mul_fin fh fE (le_2_1023 (by
    rw [hE, abs_mul, abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)]; norm_num; linarith only [hH]))
  have ee : |val (h * E) - H * val E| ≤ u * |H * val E| + η := by
    rw [mul_val fe]; exact roundAt_err _
  rw [hE, hu, abs_of_pos (by positivity : (0 : ℝ) < H * (1 / 2 ^ 63))] at ee
  set ev := val (h * E) with hev
  obtain ⟨hey1, hey2⟩ := abs_le.1 ee
  have be : |ev| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hey1, hey2, hp, hH, hη]
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (le_2_1023 (by
    have := abs_sub L ev; linarith only [this, hL1, be]))
  have f2 : Fin64 (l + h * E) := add_fin fl fe (le_2_1023 (by
    have := abs_add_le L ev; linarith only [this, hL1, be]))
  have e1 : |val (l - h * E) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + h * E) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  have hev0 : 0 ≤ ev := by linarith only [hey1, hp, hη]
  rw [abs_of_nonneg hev0] at a1 a2
  have b1 : |val (l - h * E)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (l - h * E)) (L - ev)
    linarith only [this, e1, a1, hL1, be, hη, abs_of_nonneg hev0]
  have b2 : |val (l + h * E)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (l + h * E)) (L + ev)
    linarith only [this, e2, a2, hL1, be, hη, abs_of_nonneg hev0]
  have g1 : Fin64 (h + (l - h * E)) := add_fin fh f1 (le_8_1023 (by
    rw [← hHd]
    have := abs_add_le H (val (l - h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b1, hH]))
  have g2 : Fin64 (h + (l + h * E)) := add_fin fh f2 (le_8_1023 (by
    rw [← hHd]
    have := abs_add_le H (val (l + h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b2, hH]))
  refine ⟨g1, ?_⟩
  set d1 := val (l - h * E)
  set d2 := val (l + h * E)
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  have hLy : |L| ≤ y / 2 ^ 12 := hl
  have c1 : H + d1 ≤ y := by
    linarith only [h1b2, a1, hLy, hey1, hey2, hyb2, hδ, hHy, hp, hη, hev0]
  have c2 : y ≤ H + d2 := by
    linarith only [h2b1, a2, hLy, hey1, hey2, hyb1, hδ, hHy, hp, hη, hev0]
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← add_val g1] at m1
  rw [← add_val g2, ← heq] at m2
  exact le_antisymm m1 m2

set_option maxRecDepth 10000 in
private theorem wE63_spec : Fin64 (d64 wE63) ∧ val (d64 wE63) = 1 / 2 ^ 63 := by
  have := of_decodes (w := wE63) (q := 1 / 2 ^ 63) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Equal words give equal values. -/
theorem eq_of_xor {a b : Binary64}
    (h : ¬ 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)).toNat) : a = b := by
  have hx : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) = 0 :=
    BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
  have h1 := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 hx)
  rw [word64_toNat, word64_toNat] at h1
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, h1]

set_option maxRecDepth 100000 in
/-- `RN(T)·2^ie` by the word, for `x ≥ -1022`: it is `RN(2^x)`. -/
theorem cr_scale {X : ℝ} {lb : Binary64} {ie : ℤ} (hhi : X ≤ 1024 - 1 / 2 ^ 45) (hlo : -1022 ≤ X)
    (h1 : X - 1 + 1 / 16384 ≤ ie) (h2 : ie ≤ X + 1 / 4096) (flb : Fin64 lb)
    (vlb : val lb = Model.roundAt fmt ((2 : ℝ) ^ (X - ie))) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) +
        BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64) = Model.roundAt fmt ((2 : ℝ) ^ X) := by
  obtain ⟨hT1, -, hX⟩ := e64T h1 h2
  set T := (2 : ℝ) ^ (X - ie)
  have hT0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T| := by
    rw [abs_of_pos (by linarith only [hT1])]; exact le_trans m1022_le (by linarith only [hT1])
  have h2x0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ X := zpow_two_rpow (by push_cast; exact hlo)
  have h2x : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T * 2 ^ ie| := by
    rw [← hX, abs_of_pos (Mathri.Real.two_rpow_pos _)]; exact h2x0
  have hs := roundAt_mul_two_zpow ie hT0 h2x
  rw [← hX] at hs
  have hlb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val lb := by
    rw [vlb]
    have e : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    have := roundAt_ge_pow (j := -1) (w := T) (by norm_num) (by rw [e]; linarith only [hT1])
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) this
  have hR1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ Model.roundAt fmt ((2 : ℝ) ^ X) :=
    roundAt_ge_pow (j := -1022) (by norm_num)
      ((mul_le_of_le_one_right (two_zpow_pos _).le (by norm_num)).trans h2x0)
  have hR2 : Model.roundAt fmt ((2 : ℝ) ^ X) < 2 ^ (1024 : ℤ) := by
    have h2 := two_rpow_hi hhi
    have hpm := posMax_eq
    have e : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 53 * 2 ^ (971 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e] at h2 ⊢
    have h971 := two_zpow_pos 971
    have hle : (2 : ℝ) ^ X ≤ (Model.posMaxFinite fmt).toReal := by
      rw [hpm]
      generalize (2 : ℝ) ^ (971 : ℤ) = c at h2 h971 ⊢
      linarith only [h2, h971]
    have := roundAt_le_posMax hle
    rw [hpm] at this
    generalize (2 : ℝ) ^ (971 : ℤ) = c at this h971 ⊢
    linarith only [this, h971]
  rw [hs, ← vlb] at hR1 hR2
  obtain ⟨fr, vr⟩ := scale_word flb ie hlb hR1 hR2
  exact ⟨fr, by rw [vr, vlb, ← hs]⟩

set_option maxRecDepth 100000 in
/-- **The fast path is correctly rounded on `2^X` when its test passes** (from `X = -1022` up),
for a kernel that keeps `E64KerOK`. -/
theorem e64FastG_spec {ker : Ker64} {x : Binary64} {X : ℝ} (hK : E64KerOK X (ker x))
    (hlo : -1022 ≤ X) (hhi : X ≤ 1024 - 1 / 2 ^ 45)
    (hfin : finW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (e64FastG ker x))) = true) :
    Fin64 (e64FastG ker x) ∧ val (e64FastG ker x) = Model.roundAt fmt ((2 : ℝ) ^ X) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, -⟩ := e64T h1 h2
  obtain ⟨fE, vE⟩ := wE63_spec
  unfold e64FastG scaleF at hfin ⊢
  simp only [hsb] at hfin ⊢
  split_ifs at hfin ⊢ with hb
  · exfalso; revert hfin; decide
  · have heq := eq_of_xor hb
    obtain ⟨flb, vlb⟩ := e64_ziv fth ffl fE vE herr le_rfl hfl
      (by linarith only [hT1]) (by linarith only [hT2]) (by rw [heq])
    exact cr_scale hhi hlo h1 h2 flb vlb

/-- **The fast path is correctly rounded when its test passes** (from `-1022` up). -/
theorem e64FastF_spec {W : E64Words} (hK : E64KerSpec W) {x : Binary64} (hx : Fin64 x)
    (hlo : -1022 ≤ val x) (hhi : val x < 1024) (htiny : 1 / 2 ^ 56 ≤ |val x|)
    (hfin : finW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (e64FastF W x))) = true) :
    Fin64 (e64FastF W x) ∧ val (e64FastF W x) = Model.roundAt fmt ((2 : ℝ) ^ val x) :=
  e64FastG_spec (e64Ker_weak hK hx (by linarith only [hlo]) hhi htiny) hlo (f64_lt_1024 hx hhi) hfin

end Mathri.Exp2
