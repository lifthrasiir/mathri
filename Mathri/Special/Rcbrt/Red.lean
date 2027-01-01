/-
The reduction of `rcbrtf` and `rcbrt` (`Mathri.Special.Rcbrt.Kernel`) on the word of a normal binary64 `x`:
`1/∛x = h·(1 + W) = h·(1 + lam)·(1 + V)`, with `(1 + V)³·(M·R[j])` within `2^-98` of `1` (`red`), for any
polynomial; and a value whose cube times `M·R[j]` is near `1` is near `V` (`near`).
-/
module

public import Mathri.Special.Rcbrt.Kernel
public import Mathri.Special.Rcbrt.Spec
import Mathri.Cbrt.F64.CR.D6Word
import Mathri.Cbrt.F32.Dec
import Mathri.Cbrt.Red
import Mathri.Cbrt.Err
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Rcbrt

open Mathri.Cbrt Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.Cbrt.F64 (dK dN dNormal dNormal_iff and_mask63 dK_toNat dN_toNat)

set_option exponentiation.threshold 2000

/-! ## The words -/

/-- **`lam`.** -/
private theorem rL_eq {w : ℕ} (hw : w < 2 ^ 64) (hT : Data.T.length = 1024) :
    rL (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits (Data.T.getD
      (2 * (128 * (w % 2 ^ 63 / 2 ^ 52 % 3) + w % 2 ^ 52 / 2 ^ 45) + 1) 0).toNat := by
  unfold rL
  rw [hT, BitVec.toNat_setWidth, BitVec.toNat_add, dN_toNat hw, show (1#64).toNat = 1 from rfl]
  congr 4
  omega

/-- The words of `[1/2, 1)`. -/
private theorem half_val {gw : ℕ} (hg : gw / 2 ^ 52 = 1022) :
    val (ExecFloat.Binary.ofNatBits gw : Binary64) = wordAbs gw := by
  have := (ofWord_val (v := gw) (s := 0) (by omega) (by omega) (by omega) (.inl rfl)).2
  rwa [add_zero, ite_eq_left rfl, one_mul] at this

private theorem half_bounds {gw : ℕ} (hg : gw / 2 ^ 52 = 1022) :
    1 / 2 ≤ val (ExecFloat.Binary.ofNatBits gw : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits gw : Binary64) < 1 := by
  have hb := wordAbs_bounds gw
  rw [hg, ← half_val hg] at hb
  norm_num at hb
  exact hb

/-- **`h`.** -/
private theorem rH_val {w : ℕ} (hw : w < 2 ^ 64) (h1 : 2 ^ 52 ≤ w % 2 ^ 63)
    (h2 : w % 2 ^ 63 < 2047 * 2 ^ 52) (hT : Data.T.length = 1024) {gw : BitVec 64}
    (hgw : Data.T.getD (2 * (128 * (w % 2 ^ 63 / 2 ^ 52 % 3) + w % 2 ^ 52 / 2 ^ 45)) 0 = gw)
    (hg : gw.toNat / 2 ^ 52 = 1022) :
    Fin64 (rH (BitVec.ofNat 64 w)) ∧ val (rH (BitVec.ofNat 64 w)) =
      (if w < 2 ^ 63 then 1 else -1) * (val (ExecFloat.Binary.ofNatBits gw.toNat : Binary64) *
        2 ^ (341 - ((w % 2 ^ 63 / 2 ^ 52 / 3 : ℕ) : ℤ))) := by
  have hgl := gw.isLt
  set k := w % 2 ^ 63 / 2 ^ 52 / 3 with hk
  have hk2 : k ≤ 682 := by omega
  have e : rH (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits
      ((gw.toNat + 341 * 2 ^ 52 - k * 2 ^ 52) + if w < 2 ^ 63 then 0 else 2 ^ 63) := by
    unfold rH
    refine congrArg ExecFloat.Binary.ofNatBits ?_
    have hidx : ((dN (BitVec.ofNat 64 w)).setWidth 32).toNat % Data.T.length =
        2 * (128 * (w % 2 ^ 63 / 2 ^ 52 % 3) + w % 2 ^ 52 / 2 ^ 45) := by
      rw [hT, BitVec.toNat_setWidth, dN_toNat hw]; omega
    rw [hidx, hgw, BitVec.toNat_or, F32.signW hw, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_sub, dK_toNat hw, ← hk, show (341#64).toNat = 341 from rfl, Nat.shiftLeft_eq]
    have hsum : (gw.toNat + (2 ^ 64 - k + 341) % 2 ^ 64 * 2 ^ 52 % 2 ^ 64) % 2 ^ 64 =
        gw.toNat + 341 * 2 ^ 52 - k * 2 ^ 52 := by omega
    rw [hsum]
    split_ifs with hs
    · rw [Nat.or_zero, add_zero]
    · rw [Nat.or_two_pow_eq_add_of_lt (by omega)]
  have hs : (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 ∨ (if w < 2 ^ 63 then 0 else 2 ^ 63) = 2 ^ 63 := by
    split_ifs
    exacts [.inl rfl, .inr rfl]
  obtain ⟨f, v⟩ := ofWord_val (v := gw.toNat + 341 * 2 ^ 52 - k * 2 ^ 52) (by omega) (by omega)
    (by omega) hs
  rw [e]
  refine ⟨f, ?_⟩
  have hσ : (if (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 then (1 : ℝ) else -1) =
      if w < 2 ^ 63 then 1 else -1 := by
    by_cases h : w < 2 ^ 63
    · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right (by norm_num), ite_eq_right h]
  rw [v, hσ, half_val hg]
  refine congrArg _ ?_
  unfold wordAbs
  rw [show (gw.toNat + 341 * 2 ^ 52 - k * 2 ^ 52) % 2 ^ 52 = gw.toNat % 2 ^ 52 by omega,
    show (gw.toNat + 341 * 2 ^ 52 - k * 2 ^ 52) / 2 ^ 52 = 1363 - k by omega, hg, mul_assoc,
    ← zpow_add₀ (by norm_num), Nat.cast_sub (by omega)]
  congr 2
  push_cast; ring

/-! ## The real numbers -/

/-- `1/(∛(2^i·M)·H)`, for `H³·2^i` near `r`: its cube times `M·r` is near `1`. -/
private theorem ratio {r H M c e : ℝ} (hH : 0 < H) (r0 : 1 / 2 < r) (c0 : 0 < c) (M0 : 0 < M)
    (h : |H ^ 3 * c - r| ≤ e) (he : e ≤ 1 / 100) :
    |((cbrt (c * M))⁻¹ / H) ^ 3 * (M * r) - 1| ≤ 3 * e := by
  have h' := abs_le.1 h
  have hX : 0 < H ^ 3 * c := mul_pos (pow_pos hH 3) c0
  have e1 : ((cbrt (c * M))⁻¹ / H) ^ 3 * (M * r) - 1 = -(H ^ 3 * c - r) / (H ^ 3 * c) := by
    have := hH.ne'
    have := c0.ne'
    have := M0.ne'
    rw [div_pow, inv_pow, cbrt_pow3]; field_simp; ring
  rw [e1, abs_div, abs_neg, abs_of_pos hX, div_le_iff₀ hX]
  have e0 := (abs_nonneg _).trans h
  have := mul_le_mul_of_nonneg_left (show 1 / 3 ≤ H ^ 3 * c by linarith only [h'.1, he, r0]) e0
  linarith only [this, h]

/-- **A value whose cube times `X ≈ 1` is near `1` is near `1`.** -/
private theorem small {Y X : ℝ} (hY : 0 < Y) (hX : |X - 1| ≤ 299 / 65536)
    (h : |Y ^ 3 * X - 1| ≤ 1 / 2 ^ 49) : |Y - 1| ≤ 1599 / 1000000 := by
  have hX' := abs_le.1 hX
  have h3' := abs_le.1 h
  have X0 : 0 < X := by linarith only [hX'.1]
  have Y3 : 0 < Y ^ 3 := pow_pos hY 3
  rw [abs_le]
  constructor
  · by_contra hc
    have hp := pow_lt_pow_left₀ (show Y < 1 - 1599 / 1000000 by linarith only [not_le.1 hc]) hY.le
      (by norm_num : (3 : ℕ) ≠ 0)
    have := mul_le_mul hp.le (show X ≤ 1 + 299 / 65536 by linarith only [hX'.2]) X0.le (by norm_num)
    norm_num at this h3'
    linarith only [this, h3'.1]
  · by_contra hc
    have hp := pow_lt_pow_left₀ (show 1 + 1599 / 1000000 < Y by linarith only [not_le.1 hc]) (by norm_num)
      (by norm_num : (3 : ℕ) ≠ 0)
    have := mul_le_mul hp.le (show 1 - 299 / 65536 ≤ X by linarith only [hX'.1]) (by norm_num) Y3.le
    norm_num at this h3'
    linarith only [this, h3'.2]

/-- **The polynomial near `V`**: `p` of the rounded `t` against `V` of the exact `X`. -/
theorem near {p t V X e : ℝ} (hV : |V| ≤ 16 / 10000) (hX : |X - 1| ≤ 299 / 65536)
    (hp : |p| ≤ 1 / 100) (hc : |(1 + p) ^ 3 * (1 + t) - 1| ≤ e) (ht : |t - (X - 1)| ≤ 101 / 100 / 2 ^ 53)
    (hv : |(1 + V) ^ 3 * X - 1| ≤ 1 / 2 ^ 90) (he : e ≤ 1 / 2000) :
    |p - V| ≤ (e + 11 / 10 / 2 ^ 53) * (338 / 1000) := by
  have hX' := abs_le.1 hX
  have hp' := abs_le.1 hp
  have X0 : 995 / 1000 ≤ X := by linarith only [hX'.1]
  have p3 : |(1 + p) ^ 3| ≤ 104 / 100 := by
    rw [abs_of_pos (pow_pos (by linarith only [hp'.1]) 3)]
    exact (pow_le_pow_left₀ (by linarith only [hp'.1]) (show 1 + p ≤ 101 / 100 by linarith only [hp'.2]) 3).trans
      (by norm_num)
  have h1 : |((1 + p) ^ 3 - (1 + V) ^ 3) * X| ≤ e + 107 / 100 / 2 ^ 53 := by
    rw [show ((1 + p) ^ 3 - (1 + V) ^ 3) * X = ((1 + p) ^ 3 * (1 + t) - 1) +
      -((1 + p) ^ 3 * (t - (X - 1))) + -((1 + V) ^ 3 * X - 1) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg]
    exact (add_le_add (add_le_add hc (pm p3 ht)) hv).trans (by linarith only [show
      (104 / 100 * (101 / 100 / 2 ^ 53) + 1 / 2 ^ 90 : ℝ) ≤ 107 / 100 / 2 ^ 53 by norm_num])
  have e0 := (abs_nonneg _).trans h1
  rw [abs_mul, abs_of_pos (show 0 < X by linarith only [X0])] at h1
  have h2 := mul_le_mul_of_nonneg_left X0 (abs_nonneg ((1 + p) ^ 3 - (1 + V) ^ 3))
  have e1 : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  have h3 := near_of_cube (A := 1 + p) (B := 1 + V) (by rwa [add_sub_cancel_left])
    (e := (e + 107 / 100 / 2 ^ 53) / (995 / 1000)) (by
      rw [le_div_iff₀ (by norm_num)]; exact h2.trans h1) (by
      rw [div_le_iff₀ (by norm_num)]
      linarith only [he, show (107 / 100 / 2 ^ 53 : ℝ) ≤ 1 / 10000 by norm_num])
  rw [show 1 + p - (1 + V) = p - V by ring] at h3
  refine h3.trans ?_
  rw [div_div, div_le_iff₀ (by norm_num)]
  have e2 : 0 ≤ e := (abs_nonneg _).trans hc
  linarith only [e2, e1]

/-! ## The reduction -/

/-- What the reduction gives on the word `u` of a normal number, `v = 1/∛x`. -/
structure Red (u : BitVec 64) (v W V : ℝ) : Prop where
  fh : Fin64 (rH u)
  h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val (rH u)|
  h2 : |val (rH u)| ≤ 2 ^ (400 : ℤ)
  v : v = val (rH u) * (1 + W)
  w : |W| ≤ 16 / 10000
  fs : Fin64 (cbSig u)
  fr : Fin64 (cbR u)
  r1 : 1 / 2 < val (cbR u)
  r2 : val (cbR u) ≤ 1
  rM : ∃ n : ℤ, val (cbR u) = n / 2 ^ 9
  t : |val (cbSig u) * val (cbR u) - 1| ≤ 299 / 65536
  fl : Fin64 (rL u)
  l : |val (rL u)| ≤ 1 / 2 ^ 53
  wv : 1 + W = (1 + val (rL u)) * (1 + V)
  vs : |V| ≤ 1599 / 1000000
  vc : |(1 + V) ^ 3 * (val (cbSig u) * val (cbR u)) - 1| ≤ 1 / 2 ^ 90

private theorem red' {w : ℕ} (hw : w < 2 ^ 64) (h1 : 2 ^ 52 ≤ w % 2 ^ 63)
    (h2 : w % 2 ^ 63 < 2047 * 2 ^ 52) :
    ∃ W V : ℝ, Red (BitVec.ofNat 64 w)
      (rcbrtR ((if w < 2 ^ 63 then 1 else -1) * wordAbs (w % 2 ^ 63))) W V := by
  obtain ⟨hRl, -, ht⟩ := cbTabOK_spec Cbrt.Data.tabOK
  obtain ⟨hTl, hL⟩ := rcTabOK_spec Data.tabOK
  set E := w % 2 ^ 63 / 2 ^ 52 with hEd
  set j := w % 2 ^ 52 / 2 ^ 45 with hjd
  have hj : j < 128 := by omega
  obtain ⟨fr, hR, -⟩ := ht j hj
  set i := E % 3 with hid
  have hi : i < 3 := by omega
  obtain ⟨hgE, fl, hl⟩ := hL j hj i hi
  obtain ⟨fG, vG⟩ := rH_val hw h1 h2 hTl rfl hgE
  obtain ⟨fs, vs⟩ := cbSig_spec hw
  have eL := rL_eq hw hTl
  have eR := cbR_eq hw hRl
  rw [← hEd, ← hid, ← hjd] at eL vG
  rw [← hjd] at eR
  have hM1 : 1 + (j : ℝ) / 128 ≤ val (cbSig (BitVec.ofNat 64 w)) := by
    have h : ((2 ^ 52 + j * 2 ^ 45 : ℕ) : ℝ) ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + j * 2 ^ 45 ≤ 2 ^ 52 + w % 2 ^ 52)
    rw [vs, le_div_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  have hM2 : val (cbSig (BitVec.ofNat 64 w)) ≤ 1 + ((j : ℝ) + 1) / 128 := by
    have h : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) ≤ ((2 ^ 52 + (j + 1) * 2 ^ 45 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + w % 2 ^ 52 ≤ 2 ^ 52 + (j + 1) * 2 ^ 45)
    rw [vs, div_le_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  have hMr := mr_near hR hM1 hM2
  have hsplit : wordAbs (w % 2 ^ 63) = 2 ^ i * val (cbSig (BitVec.ofNat 64 w)) *
      2 ^ (3 * (((E / 3 : ℕ) : ℤ) - 341)) := by
    unfold wordAbs
    rw [vs, show w % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 by omega,
      show ((w % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1075 = (i : ℤ) + 3 * (((E / 3 : ℕ) : ℤ) - 341) - 52 by
        omega, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]
    ring
  have k1 : (2 : ℝ) ^ (-341 : ℤ) ≤ 2 ^ (341 - ((E / 3 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have k2 : (2 : ℝ) ^ (341 - ((E / 3 : ℕ) : ℤ)) ≤ 2 ^ (341 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have k0 := two_zpow_pos (341 - ((E / 3 : ℕ) : ℤ))
  have kinv : ((2 : ℝ) ^ (((E / 3 : ℕ) : ℤ) - 341))⁻¹ = 2 ^ (341 - ((E / 3 : ℕ) : ℤ)) := by
    rw [← zpow_neg]; congr 1; ring
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
  have M0 : 0 < val (cbSig (BitVec.ofNat 64 w)) := by linarith only [hM1, hj0]
  have c0 : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨g1, g2⟩ := half_bounds hgE
  have ls := abs_le.1 hl.small
  have e53 : (1 : ℝ) / 2 ^ 53 ≤ 1 / 1000000000 := by norm_num
  have l0 : 0 < 1 + val (ExecFloat.Binary.ofNatBits
      (Data.T.getD (2 * (128 * i + j) + 1) 0).toNat : Binary64) := by linarith only [ls.1, e53]
  have hV3 := (ratio (mul_pos (by linarith only [g1]) l0) hR.r1 c0 M0 hl.cube (by norm_num)).trans
    (show _ ≤ (1 : ℝ) / 2 ^ 90 by norm_num)
  have r1 := hR.r1
  have r2 := hR.r2
  have rM := hR.rM
  rw [← eR] at hMr hV3 fr r1 r2 rM
  have hls := hl.small
  rw [← eL] at fl hV3 l0 hls
  have hσ : rcbrtR ((if w < 2 ^ 63 then (1 : ℝ) else -1) * wordAbs (w % 2 ^ 63)) =
      (if w < 2 ^ 63 then (1 : ℝ) else -1) * ((cbrt (2 ^ i * val (cbSig (BitVec.ofNat 64 w))))⁻¹ *
        2 ^ (341 - ((E / 3 : ℕ) : ℤ))) := by
    unfold rcbrtR
    rw [hsplit, ← kinv, ← mul_inv]
    split_ifs
    · rw [one_mul, one_mul, cbrt_mul, cbrt_two_zpow_three]
    · rw [neg_one_mul, neg_one_mul, cbrt_neg, cbrt_mul, cbrt_two_zpow_three, inv_neg]
  have hsg : |(if w < 2 ^ 63 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
  have hy0 : 0 < (cbrt (2 ^ i * val (cbSig (BitVec.ofNat 64 w))))⁻¹ :=
    inv_pos.2 (cbrt_pos (mul_pos c0 M0))
  rw [hσ]
  clear hσ hgE ht hL hl hR hsplit eL eR kinv hRl hTl hM1 hM2 vs
  generalize val (ExecFloat.Binary.ofNatBits (Data.T.getD (2 * (128 * i + j)) 0).toNat : Binary64) = G at *
  generalize (2 : ℝ) ^ (341 - ((E / 3 : ℕ) : ℤ)) = K at *
  generalize (if w < 2 ^ 63 then (1 : ℝ) else -1) = σ at *
  generalize (cbrt (2 ^ i * val (cbSig (BitVec.ofNat 64 w))))⁻¹ = Y at *
  have G0 : 0 < G := by linarith only [g1]
  have hab : |val (rH (BitVec.ofNat 64 w))| = G * K := by
    rw [vG, abs_mul, hsg, one_mul, abs_of_pos (mul_pos G0 k0)]
  have hVs := small (div_pos hy0 (mul_pos G0 l0)) hMr (hV3.trans (by norm_num))
  have hWV : 1 + (Y / G - 1) = (1 + val (rL (BitVec.ofNat 64 w))) *
      (1 + (Y / (G * (1 + val (rL (BitVec.ofNat 64 w)))) - 1)) := by
    rw [add_sub_cancel, add_sub_cancel]
    have := G0.ne'
    have := l0.ne'
    field_simp
  refine ⟨Y / G - 1, Y / (G * (1 + val (rL (BitVec.ofNat 64 w)))) - 1, fG, ?_, ?_, ?_, ?_, fs, fr, r1, r2, rM,
    hMr, fl, hls, hWV, hVs, by rwa [add_sub_cancel]⟩
  · rw [hab]
    have := mul_le_mul g1 k1 (two_zpow_pos _).le G0.le
    exact le_trans (by norm_num) this
  · rw [hab]
    exact (mul_le_mul g2.le k2 k0.le (by norm_num)).trans (by norm_num)
  · rw [vG, add_sub_cancel]
    have h5 : G * (Y / G) = Y := mul_div_cancel₀ _ G0.ne'
    linear_combination (-σ * K) * h5
  · generalize Y / (G * (1 + val (rL (BitVec.ofNat 64 w)))) - 1 = V at *
    rw [show Y / G - 1 = V + val (rL (BitVec.ofNat 64 w)) * (1 + V) by linear_combination hWV]
    have a := abs_add_le V (val (rL (BitVec.ofNat 64 w)) * (1 + V))
    have hV2 := abs_le.1 hVs
    have b := pm hls (show |1 + V| ≤ 2 by
      rw [abs_le]; constructor <;> linarith only [hV2.1, hV2.2])
    linarith only [a, b, hVs, e53]

/-- **The reduction** on a normal `x`. -/
theorem red {x : Binary64} (h : dNormal (bits64 x)) :
    Fin64 x ∧ val x ≠ 0 ∧ ∃ W V : ℝ, Red (bits64 x) (rcbrtR (val x)) W V := by
  have hw := toNatBits_lt64 x
  obtain ⟨h1, h2⟩ := (dNormal_iff hw).1 h
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨fx, (val_word_sign x fx).2.2.1 (by omega), ?_⟩
  rw [val_word fx h1]
  exact red' hw h1 h2

end Mathri.Special.Rcbrt
