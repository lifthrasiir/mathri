/-
**The enclosure of the binary64 `hypot`.** On the words `wM ≥ wm` of `|x|` and `|y|`, `inCore`
returns the correctly rounded `c = crCore` (`inCore_fst`) and a word whose sign is that of
`h - c`, `h = √(X² + Y²)` (`inCore_sign`):

    wm = 0               → 0 (exact)
    wM < 2^52            → 4wM² + 4wm² - 4wc² modulo 2^64, wc the word of c (`den_sign`)
    clamps               → 1 (`h > X = c`)
    kernel paths         → the sign of the kernel (`hkSgn_spec`), scaled by `2^±600`

and `endsF` turns them into the enclosure (`inCore_encl`). It is strict (`Mathri.F64.EnclX`):
`c = RN(h)` and the sign word is exact, so `h` is a binary64 exactly when the word is zero, and the
ends are then `[c, c]` (`Mathri.F64.enclX_rn`).
-/
module

public import Mathri.Hypot.F64.IN.Sign
public import Mathri.Hypot.F64.CR.Spec
public import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The sign word of the subnormal path: `4wM² + 4wm² - 4wc²`. -/
def denE (wM wm : BitVec 64) (c : Binary64) : BitVec 64 :=
  4#64 * wM * wM + 4#64 * wm * wm -
    4#64 * BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) * BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)

/-- The cases of `crCore`, each with the sign word of `h - c`. -/
def inCore (nf : Bool) (wM wm : BitVec 64) : Binary64 × BitVec 64 :=
  if wm.toNat < (1#64).toNat then (ExecFloat.Binary.ofNatBits wM.toNat, 0#64)
  else if wM.toNat < (0x10000000000000#64).toNat then (denK wM wm, denE wM wm (denK wM wm))
  else if ((wM >>> 52) - (wm >>> 52)).toNat < (27#64).toNat then
    if (1423#64).toNat < (wM >>> 52).toNat then
      (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * dn) (ExecFloat.Binary.ofNatBits wm.toNat * dn) * up,
        hkSgn nf (ExecFloat.Binary.ofNatBits wM.toNat * dn) (ExecFloat.Binary.ofNatBits wm.toNat * dn)
          (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * dn) (ExecFloat.Binary.ofNatBits wm.toNat * dn)))
    else if (wM >>> 52).toNat < (623#64).toNat then
      if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wM.toNat * up)) >>> 52) -
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wm.toNat * up)) >>> 52)).toNat <
          (27#64).toNat then
        (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * up) (ExecFloat.Binary.ofNatBits wm.toNat * up) * dn,
          hkSgn nf (ExecFloat.Binary.ofNatBits wM.toNat * up) (ExecFloat.Binary.ofNatBits wm.toNat * up)
            (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * up) (ExecFloat.Binary.ofNatBits wm.toNat * up)))
      else (ExecFloat.Binary.ofNatBits wM.toNat, 1#64)
    else (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat) (ExecFloat.Binary.ofNatBits wm.toNat),
      hkSgn nf (ExecFloat.Binary.ofNatBits wM.toNat) (ExecFloat.Binary.ofNatBits wm.toNat)
        (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat) (ExecFloat.Binary.ofNatBits wm.toNat)))
  else (ExecFloat.Binary.ofNatBits wM.toNat, 1#64)

/-- The first component is the correctly rounded result. -/
private theorem inCore_fst (nf : Bool) (wM wm : BitVec 64) : (inCore nf wM wm).1 = crCore nf wM wm := by
  unfold inCore crCore
  split_ifs <;> rfl

/-! ## The sign words -/

set_option maxRecDepth 8000 in
private theorem signW_one {r : ℝ} (h : 0 < r) : SignW 1#64 r :=
  ⟨fun h' => absurd h' (by decide), fun _ _ => h, fun _ h' => absurd (by decide) h'⟩

set_option maxRecDepth 8000 in
private theorem signW_zero : SignW 0#64 0 :=
  ⟨fun _ => rfl, fun h' => absurd (by decide) h', fun h' => absurd (by decide) h'⟩

/-- `√(X² + Y²) > X` for `Y > 0`. -/
private theorem lt_norm {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 < Y) : X < Real.sqrt (X ^ 2 + Y ^ 2) := by
  rw [show X = Real.sqrt (X ^ 2) from (Real.sqrt_sq hX).symm]
  refine Real.sqrt_lt_sqrt (sq_nonneg X) ?_
  rw [Real.sq_sqrt (sq_nonneg X)]; linarith only [pow_pos hY 2]

set_option maxRecDepth 8000 in
/-- A sign through an exact scaling by `2^k`: `RN(h·2^k) = RN(h)·2^k` for normal results. -/
private theorem sign_scaled {e : BitVec 64} {h c cs : ℝ} (k : ℤ) (hh : (2 : ℝ) ^ (-1022 : ℤ) ≤ h)
    (hhk : (2 : ℝ) ^ (-1022 : ℤ) ≤ h * 2 ^ k) (vc : c = Model.roundAt fmt h)
    (vcs : cs = Model.roundAt fmt (h * 2 ^ k)) (s : SignW e (h * 2 ^ k - cs)) : SignW e (h - c) := by
  have hp := two_zpow_pos (-1022 : ℤ)
  rw [vcs, roundAt_mul_two_zpow k (by rwa [abs_of_nonneg (by linarith only [hh, hp])])
    (by rwa [abs_of_nonneg (by linarith only [hhk, hp])]), ← vc, ← sub_mul] at s
  have := signW_mul s (two_zpow_pos (-k))
  rwa [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at this

set_option exponentiation.threshold 1100 in
/-- `2^-1021`, the word `2^53`. -/
private theorem w53_val : Fin64 (ExecFloat.Binary.ofNatBits (2 ^ 53) : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits (2 ^ 53) : Binary64) = 2 ^ (-1021 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 2 ^ 53) (q := 1 / 2 ^ 1021) (by decide +kernel)
  exact ⟨f, by rw [v, zpow_neg, zpow_ofNat]; push_cast; ring⟩

set_option maxRecDepth 8000 in
/-- **The sign of the subnormal path.** -/
private theorem den_sign {wM wm : BitVec 64} (h1 : 1 ≤ wm.toNat) (h2 : wm.toNat ≤ wM.toNat)
    (h3 : wM.toNat < 2 ^ 52) :
    SignW (denE wM wm (denK wM wm))
      (Real.sqrt (((wM.toNat : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2 + ((wm.toNat : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2) -
        val (denK wM wm)) := by
  obtain ⟨fc, vc⟩ := denK_spec h1 h2 h3
  generalize denK wM wm = c at fc vc ⊢
  generalize ha : wM.toNat = a at h1 h2 h3 vc
  generalize hb : wm.toNat = b at h1 h2 h3 vc
  have hp := two_zpow_pos (-1074 : ℤ)
  -- `h = H·2^-1074`
  set H := Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) with hHdef
  have hS : (((a : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2 + ((b : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2) =
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * ((2 : ℝ) ^ (-1074 : ℤ)) ^ 2 := by ring
  have hh : Real.sqrt (((a : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2 + ((b : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2) =
      H * 2 ^ (-1074 : ℤ) := by
    rw [hS, Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]
  rw [hh] at vc ⊢
  have hH2 : H ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hA : (a : ℝ) < 2 ^ 52 := by exact_mod_cast h3
  have hB : (b : ℝ) < 2 ^ 52 := by exact_mod_cast (show b < 2 ^ 52 by omega)
  have hH1 : 1 ≤ H := by
    rw [hHdef]; exact Real.le_sqrt_of_sq_le (by nlinarith only [ha1, sq_nonneg (b : ℝ)])
  have hHb : H < 2 ^ 53 - 1 := by
    have hab : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 < (2 ^ 53 - 1) ^ 2 := by
      nlinarith only [hA, hB, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    exact (abs_lt_of_sq_lt_sq (hH2 ▸ hab) (by norm_num)).trans_le' (le_abs_self _)
  -- the word of `c` is an integer `K < 2^53`, `c = K·2^-1074`
  have g1 : OnGrid (((2 ^ 53 - 1 : ℤ) : ℝ) * 2 ^ (-1074 : ℤ)) :=
    onGrid_of_int _ _ (by norm_num) (by norm_num)
  have hc1 : val c ≤ (2 ^ 53 - 1) * 2 ^ (-1074 : ℤ) := by
    have := Model.roundAt_mono fmt (mul_le_mul_of_nonneg_right hHb.le hp.le)
    rw [← vc] at this
    have e := roundAt_of_onGrid g1
    push_cast at e
    rw [show ((2 : ℝ) ^ 53 - 1) = 9007199254740991 by norm_num] at this ⊢
    rwa [e] at this
  have hc0 : 0 < val c := by
    have := Model.roundAt_mono fmt (mul_le_mul_of_nonneg_right hH1 hp.le)
    have g : OnGrid ((2 : ℝ) ^ (-1074 : ℤ)) := by
      simpa using onGrid_of_int 1 (-1074) (by norm_num) (by norm_num)
    rw [← vc, one_mul, roundAt_of_onGrid g] at this
    exact hp.trans_le this
  obtain ⟨w0, w1⟩ := word_pos fc hc0
  obtain ⟨f53, v53⟩ := w53_val
  have hK53 : ExecFloat.Binary.toNatBits c < 2 ^ 53 := by
    have := word_lt_of_val fc f53 (by omega) (by rw [bits_lt64 _ (by norm_num)]; norm_num) (by
      rw [v53]
      refine hc1.trans_lt ?_
      rw [show (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ 53 * 2 ^ (-1074 : ℤ) by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num]
      exact mul_lt_mul_of_pos_right (by norm_num) hp)
    rwa [bits_lt64 _ (by norm_num)] at this
  obtain ⟨-, vK⟩ := val_int_word hK53
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at vK
  generalize hK : ExecFloat.Binary.toNatBits c = K at hK53 vK w0 w1
  rw [vK] at vc ⊢
  -- `D = 4a² + 4b² - 4K²`, below `2^63`
  have hD : denE wM wm c = ((4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - 4 * (K : ℤ) ^ 2 : ℤ) : BitVec 64) := by
    unfold denE
    rw [hK, bv_cast ha, bv_cast hb, bv_cast (show (BitVec.ofNat 64 K).toNat = K by
      rw [BitVec.toNat_ofNat]; omega)]
    push_cast
    simp only [show (4#64) = (4 : BitVec 64) from rfl]
    ring
  rw [hD]
  have hDr : ((4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - 4 * (K : ℤ) ^ 2 : ℤ) : ℝ) =
      4 * ((H - K) * (H + K)) := by push_cast; linear_combination (-4 : ℝ) * hH2
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hHK : 0 < H + K := by linarith only [hH1, hK0]
  -- `|K - H| ≤ 1`
  have rc := roundAt_err (H * 2 ^ (-1074 : ℤ))
  rw [← vc, abs_of_pos (mul_pos (by linarith only [hH1]) hp),
    show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 * 2 ^ (-1074 : ℤ) by
      rw [show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num,
    ← sub_mul, abs_mul, abs_of_pos hp, show u = 1 / 2 ^ 53 by norm_num [u]] at rc
  have rc' : |(K : ℝ) - H| ≤ 2 := by
    have : |(K : ℝ) - H| * 2 ^ (-1074 : ℤ) ≤ 2 * 2 ^ (-1074 : ℤ) := by
      refine rc.trans ?_
      rw [show 1 / 2 ^ 53 * (H * 2 ^ (-1074 : ℤ)) + 1 / 2 * 2 ^ (-1074 : ℤ) =
        (H / 2 ^ 53 + 1 / 2) * 2 ^ (-1074 : ℤ) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hHb]) hp.le
    exact le_of_mul_le_mul_right this hp
  have rk := abs_le.1 rc'
  refine signW_of_int ?_ (fun hz => ?_) (fun hp' => ?_) (fun hn => ?_)
  · have : |((4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - 4 * (K : ℤ) ^ 2 : ℤ) : ℝ)| < 2 ^ 63 := by
      rw [hDr, abs_mul, abs_mul, abs_of_pos hHK, abs_sub_comm, show |(4 : ℝ)| = 4 by norm_num]
      have := mul_le_mul rc' (show H + K ≤ 2 ^ 54 by linarith only [rk.2, hHb])
        hHK.le (by norm_num)
      linarith only [this]
    exact_mod_cast this
  · have : (4 : ℝ) * ((H - K) * (H + K)) = 0 := by rw [← hDr, hz]; simp
    have : H - K = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · norm_num at h
      · exact (mul_eq_zero.1 h).resolve_right hHK.ne'
    rw [← sub_mul, this, zero_mul]
  · have : (0 : ℝ) < 4 * ((H - K) * (H + K)) := by rw [← hDr]; exact_mod_cast hp'
    have : 0 < H - K := by nlinarith only [this, hHK]
    rw [← sub_mul]; exact mul_pos this hp
  · have : 4 * ((H - K) * (H + K)) < (0 : ℝ) := by rw [← hDr]; exact_mod_cast hn
    have : H - K < 0 := by nlinarith only [this, hHK]
    rw [← sub_mul]; exact mul_neg_of_neg_of_pos this hp

set_option maxRecDepth 8000 in
/-- **The sign word of `h - c`** on every path with `wm ≠ 0`, given `c = RN(h)`. -/
private theorem inCore_sign (nf : Bool) {wM wm : BitVec 64} (hM : wM.toNat < 0x7ff0000000000000)
    (hmM : wm.toNat ≤ wM.toNat) (h1 : 1 ≤ wm.toNat)
    (vc : val (inCore nf wM wm).1 = Model.roundAt fmt
      (Real.sqrt (val (ExecFloat.Binary.ofNatBits wM.toNat : Binary64) ^ 2 +
        val (ExecFloat.Binary.ofNatBits wm.toNat : Binary64) ^ 2))) :
    SignW (inCore nf wM wm).2 (Real.sqrt (val (ExecFloat.Binary.ofNatBits wM.toNat : Binary64) ^ 2 +
      val (ExecFloat.Binary.ofNatBits wm.toNat : Binary64) ^ 2) - val (inCore nf wM wm).1) := by
  have tX := toNatBits_ofNatBits_lt wM.toNat (by omega)
  have tY := toNatBits_ofNatBits_lt wm.toNat (by omega)
  obtain ⟨fX, X0, X1, X2⟩ := word_val (ExecFloat.Binary.ofNatBits wM.toNat) (by rw [tX]; exact hM)
  obtain ⟨fY, Y0, -, -⟩ := word_val (ExecFloat.Binary.ofNatBits wm.toNat) (by rw [tY]; omega)
  have kY := val_ge_tiny (ExecFloat.Binary.ofNatBits wm.toNat) (by rw [tY]; omega) (by rw [tY]; exact h1)
  have Yp : 0 < val (ExecFloat.Binary.ofNatBits wm.toNat : Binary64) := (two_zpow_pos _).trans_le kY
  have hgt := lt_norm X0 Yp
  rw [tX] at X1 X2
  have sM : (wM >>> 52).toNat = wM.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have sm : (wm >>> 52).toNat = wm.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold inCore at vc ⊢
  simp only [show (1#64).toNat = 1 from rfl, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
    show (27#64).toNat = 27 from rfl, show (1423#64).toNat = 1423 from rfl,
    show (623#64).toNat = 623 from rfl] at vc ⊢
  rw [ite_eq_right (by omega)] at vc ⊢
  by_cases hd : wM.toNat < 2 ^ 52
  · rw [ite_eq_left hd] at vc ⊢
    have := den_sign h1 hmM hd
    obtain ⟨-, vX⟩ := val_sub_word hd
    obtain ⟨-, vY⟩ := val_sub_word (n := wm.toNat) (by omega)
    rwa [vX, vY]
  rw [ite_eq_right hd] at vc ⊢
  have hgap : ((wM >>> 52) - (wm >>> 52)).toNat = wM.toNat / 2 ^ 52 - wm.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_sub, sM, sm]
    have : wm.toNat / 2 ^ 52 ≤ wM.toNat / 2 ^ 52 := Nat.div_le_div_right hmM
    omega
  rw [hgap, sM] at vc ⊢
  generalize hX : (ExecFloat.Binary.ofNatBits wM.toNat : Binary64) = X at *
  generalize hY : (ExecFloat.Binary.ofNatBits wm.toNat : Binary64) = Y at *
  set h := Real.sqrt (val X ^ 2 + val Y ^ 2) with hdef
  have hXh : val X ≤ h := hgt.le
  have kX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X := (zle (by omega)).trans (X2 (by omega))
  have kh : (2 : ℝ) ^ (-1022 : ℤ) ≤ h := kX.trans hXh
  have hp0 := two_zpow_pos (-1022 : ℤ)
  by_cases hg : wM.toNat / 2 ^ 52 - wm.toNat / 2 ^ 52 < 27
  · rw [ite_eq_left hg] at vc ⊢
    by_cases hb : 1423 < wM.toNat / 2 ^ 52
    · rw [ite_eq_left hb] at vc ⊢
      obtain ⟨fXs, fYs, vXs, vYs, kYs, hYXs, hXs, hgs⟩ :=
        big_pre (X := X) (Y := Y) (by rw [tX]; exact hM) (by rw [tX, tY]; exact hmM) (by rw [tX]; exact hb)
          (by rw [tX, tY]; omega)
      have s := hkSgn_spec nf fXs fYs kYs hYXs hXs hgs
      obtain ⟨-, vz⟩ := hk_spec nf fXs fYs kYs hYXs hXs hgs
      rw [vXs, vYs, sqrt_scale] at vz s
      refine sign_scaled (-600) kh ?_ vc vz s
      have : val X * 2 ^ (-600 : ℤ) ≤ h * 2 ^ (-600 : ℤ) :=
        mul_le_mul_of_nonneg_right hXh (two_zpow_pos _).le
      exact (zle (by norm_num)).trans ((kYs.trans hYXs).trans (vXs ▸ this))
    rw [ite_eq_right hb] at vc ⊢
    by_cases ht : wM.toNat / 2 ^ 52 < 623
    · rw [ite_eq_left ht] at vc ⊢
      obtain ⟨fXs, fYs, vXs, vYs, kYs, hYXs, hXs, hw, -⟩ := tiny_pre (X := X) (Y := Y) (by rw [tX]; exact hM)
        (by rw [tX, tY]; exact hmM) (by rw [tX]; omega) (by rw [tX]; exact ht) (by rw [tY]; exact h1)
      rw [hw] at vc ⊢
      split_ifs at vc ⊢ with hc
      · have s := hkSgn_spec nf fXs fYs kYs hYXs hXs (by omega)
        obtain ⟨-, vz⟩ := hk_spec nf fXs fYs kYs hYXs hXs (by omega)
        rw [vXs, vYs, sqrt_scale] at vz s
        exact sign_scaled 600 kh (kh.trans (le_mul_of_one_le_right (hp0.le.trans kh)
          (one_le_zpow₀ (by norm_num) (by norm_num)))) vc vz s
      · exact signW_one (by linarith only [hgt])
    rw [ite_eq_right ht] at vc ⊢
    obtain ⟨-, -, -, Y2⟩ := word_val Y (by rw [tY]; omega)
    rw [tY] at Y2
    exact hkSgn_spec nf fX fY ((zle (by omega)).trans (Y2 (by omega)))
      (val_mono (by rw [tX]; exact hM) (by rw [tX, tY]; exact hmM)) (X1.le.trans (zle (by omega)))
      (by rw [tX, tY]; omega)
  · rw [ite_eq_right hg] at vc ⊢
    exact signW_one (by linarith only [hgt])

/-! ## The enclosure -/

set_option maxRecDepth 8000 in
/-- A zero sign word gives `c` at both ends. -/
private theorem ends_zero {c : Binary64} (hw : ExecFloat.Binary.toNatBits c < 0x7ff0000000000000) :
    endsF c 0#64 = (c, c) := by
  have hwc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; omega
  unfold endsF
  rw [ite_eq_left (by rw [hwc]; exact hw)]
  obtain ⟨d0, d1⟩ := (steps 0#64 _ (and_mask 0#64)).1 (by decide)
  rw [d1, d0, sub_zero, add_zero, hwc, ExecFloat.Binary.ofNatBits_toNatBits]

set_option maxRecDepth 8000 in
private theorem posMax_lt_ovf : (Model.posMaxFinite fmt).toReal < ovf64 := by
  rw [posMax_eq, ovf64_eq]; exact lt_add_of_pos_right _ (two_zpow_pos _)

set_option maxRecDepth 8000 in
/-- **The strict enclosure** of `√(X² + Y²)` on the words `wM ≥ wm`. -/
private theorem inCore_encl (nf : Bool) {wM wm : BitVec 64} (hM : wM.toNat < 0x7ff0000000000000)
    (hmM : wm.toNat ≤ wM.toNat) :
    EnclX (endsF (inCore nf wM wm).1 (inCore nf wM wm).2).1 (endsF (inCore nf wM wm).1 (inCore nf wM wm).2).2
      (Real.sqrt (val (ExecFloat.Binary.ofNatBits wM.toNat : Binary64) ^ 2 +
        val (ExecFloat.Binary.ofNatBits wm.toNat : Binary64) ^ 2)) := by
  have tX := toNatBits_ofNatBits_lt wM.toNat (by omega)
  obtain ⟨fX, X0, -, -⟩ := word_val (ExecFloat.Binary.ofNatBits wM.toNat) (by rw [tX]; exact hM)
  by_cases h0 : wm.toNat < 1
  · have e : inCore nf wM wm = (ExecFloat.Binary.ofNatBits wM.toNat, 0#64) := by
      unfold inCore; rw [ite_eq_left (by exact h0)]
    obtain ⟨-, v⟩ := val_sub_word (n := wm.toNat) (by omega)
    rw [e, ends_zero (by rw [tX]; exact hM), v, show wm.toNat = 0 by omega, Nat.cast_zero, zero_mul,
      sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq X0]
    exact enclX_self fX
  have kX := val_ge_tiny (ExecFloat.Binary.ofNatBits wM.toNat) (by rw [tX]; exact hM)
    (by rw [tX]; omega)
  have hXh : val (ExecFloat.Binary.ofNatBits wM.toNat : Binary64) ≤ Real.sqrt
      (val (ExecFloat.Binary.ofNatBits wM.toNat : Binary64) ^ 2 +
        val (ExecFloat.Binary.ofNatBits wm.toNat : Binary64) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hv : (2 : ℝ) ^ (-1074 : ℤ) ≤ |Real.sqrt (val (ExecFloat.Binary.ofNatBits wM.toNat : Binary64) ^ 2 +
      val (ExecFloat.Binary.ofNatBits wm.toNat : Binary64) ^ 2)| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact kX.trans hXh
  have g := crCore_good nf hM hmM
  rw [← inCore_fst] at g
  rcases g with ⟨f, v, -⟩ | ⟨e, ho⟩
  · have c0 : 0 < val (inCore nf wM wm).1 := by
      rw [v]
      have := Model.roundAt_mono fmt hXh
      rw [roundAt_of_onGrid (onGrid_val fX)] at this
      exact (two_zpow_pos _).trans_le (kX.trans this)
    exact enclX_rn f c0 v (inCore_sign nf hM hmM (by omega) v) hv
  · refine enclX_of_ne (ends_encl (.inr ⟨e, posMax_lt_ovf.le.trans ho⟩)) (ne_of_big ?_) hv
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact posMax_lt_ovf.trans_le ho

/-- The kernel: the ends on the larger and the smaller word of `|x|` and `|y|`. -/
def inK (nf : Bool) (x y : Binary64) : Binary64 × Binary64 :=
  if (wAbs x).toNat < (wAbs y).toNat then
    endsF (inCore nf (wAbs y) (wAbs x)).1 (inCore nf (wAbs y) (wAbs x)).2
  else endsF (inCore nf (wAbs x) (wAbs y)).1 (inCore nf (wAbs x) (wAbs y)).2

set_option maxRecDepth 8000 in
/-- **The kernel encloses** `√(x² + y²)` strictly on finite inputs. -/
theorem inK_encl (nf : Bool) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    EnclX (inK nf x y).1 (inK nf x y).2 (norm (val x) (val y)) := by
  obtain ⟨-, va⟩ := absW_spec hx
  obtain ⟨-, vb⟩ := absW_spec hy
  have wx := (fin_iff_wAbs x).1 hx
  have wy := (fin_iff_wAbs y).1 hy
  unfold absW at va vb
  unfold inK norm
  split_ifs with hc
  · have := inCore_encl nf wy hc.le
    rwa [va, vb, sq_abs, sq_abs, add_comm] at this
  · have := inCore_encl nf wx (not_lt.1 hc)
    rwa [va, vb, sq_abs, sq_abs] at this

set_option maxRecDepth 8000 in
/-- The kernel at two zeros: `+0` at both ends. -/
theorem inK_zero (nf : Bool) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (hx0 : val x = 0)
    (hy0 : val y = 0) : inK nf x y = (zero64, zero64) := by
  have ex := absW_zero hx hx0
  have ey := absW_zero hy hy0
  unfold absW at ex ey
  have zx : (wAbs x).toNat = 0 := by
    rw [← toNatBits_ofNatBits_lt (wAbs x).toNat (by omega), ex]; decide
  have zy : (wAbs y).toNat = 0 := by
    rw [← toNatBits_ofNatBits_lt (wAbs y).toNat (by omega), ey]; decide
  unfold inK
  rw [ite_eq_right (by rw [zx, zy]; decide)]
  have e : inCore nf (wAbs x) (wAbs y) = (ExecFloat.Binary.ofNatBits (wAbs x).toNat, 0#64) := by
    unfold inCore; rw [ite_eq_left (by rw [zy]; decide)]
  rw [e, ends_zero (by rw [toNatBits_ofNatBits_lt _ (by omega), zx]; decide), zx]
  rfl

end Mathri.Hypot.F64
