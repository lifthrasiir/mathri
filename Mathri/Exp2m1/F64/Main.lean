/-
`mathri_exp2m1_p0` from `2^-7` up is faithful, around any kernel that meets `E64KerOK`:
`mainD_spec` for `-54 ≤ x < 60` (`h + e = 2^ie·th - 1` exactly by Fast2Sum on operands of opposite
signs, `f2s_opp`), `bigD_spec` from `60` up (the `exp2` result scaled, `-1` below its ulp).
-/
module

public import Mathri.Exp2m1.F64.Fn
public import Mathri.Exp2.F64.Spec
import Mathri.Exp2m1.F64.ErrReal
import Mathri.Exp2m1.F64.Tiny
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `u - v` is exact for `v` within `|u|/2` of `u` (Sterbenz, either sign). -/
private theorem sterbNear {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h : |v - u| ≤ |u| / 2) :
    Model.roundAt fmt (u - v) = u - v := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_trichotomy u 0 with hn | h0 | hp
  · rw [abs_of_neg hn] at h1 h2
    have := sterbenz (onGrid_neg hv) (onGrid_neg hu) (by linarith only [h1, h2, hn])
      (by linarith only [h1, h2, hn])
    rwa [show -v - -u = u - v by ring] at this
  · subst h0
    have hv0 : v = 0 := by rw [abs_zero] at h1 h2; linarith only [h1, h2]
    subst hv0
    rw [sub_zero]; exact roundAt_of_onGrid onGrid_zero
  · rw [abs_of_pos hp] at h1 h2
    exact sterbenz hu hv (by linarith only [h1, h2, hp]) (by linarith only [h1, h2, hp])

set_option maxRecDepth 8000 in
/-- **Fast2Sum on operands of opposite signs**, `|b| ≤ |a|`: `b - (RN(a + b) - a)` is exact, the
rounding error of `RN(a + b)`. -/
theorem f2s_opp {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hab : (0 < val a ∧ val b ≤ 0 ∧ -val b ≤ val a) ∨ (val a < 0 ∧ 0 ≤ val b ∧ val b ≤ -val a))
    (ga2 : OnGrid (val a / 2)) (hA : |val a| ≤ 2 ^ 62) :
    Fin64 (a + b) ∧ Fin64 (b - (a + b - a)) ∧
      val (a + b) = Model.roundAt fmt (val a + val b) ∧
      val (b - (a + b - a)) = val a + val b - val (a + b) := by
  have hz : |val a + val b| ≤ |val a| := by
    rcases hab with ⟨a0, b0, ba⟩ | ⟨a0, b0, ba⟩
    · rw [abs_of_pos a0, abs_le]; constructor <;> linarith only [a0, b0, ba]
    · rw [abs_of_neg a0, abs_le]; constructor <;> linarith only [a0, b0, ba]
  obtain ⟨fh, vh⟩ := add_ok fa fb (hz.trans (hA.trans (by norm_num)))
  have ga := onGrid_val fa
  have gb := onGrid_val fb
  have key : Model.roundAt fmt (val (a + b) - val a) = val (a + b) - val a := by
    rcases hab with ⟨a0, b0, ba⟩ | ⟨a0, b0, ba⟩
    · by_cases hb2 : val b ≤ -(val a) / 2
      · have hs := sterbNear ga (onGrid_neg gb) (by
          rw [abs_of_pos a0, abs_le]; constructor <;> linarith only [a0, b0, ba, hb2])
        rw [sub_neg_eq_add] at hs
        rw [vh, hs, add_sub_cancel_left]; exact roundAt_of_onGrid gb
      · push Not at hb2
        have l1 : val a / 2 ≤ val (a + b) := by rw [vh]; exact rn_ge ga2 (by linarith only [hb2])
        have l2 : val (a + b) ≤ val a := by rw [vh]; exact rn_le ga (by linarith only [b0])
        exact sterbenz (onGrid_val fh) ga (by linarith only [l2, a0]) (by linarith only [l1])
    · by_cases hb2 : -(val a) / 2 ≤ val b
      · have hs := sterbNear ga (onGrid_neg gb) (by
          rw [abs_of_neg a0, abs_le]; constructor <;> linarith only [a0, b0, ba, hb2])
        rw [sub_neg_eq_add] at hs
        rw [vh, hs, add_sub_cancel_left]; exact roundAt_of_onGrid gb
      · push Not at hb2
        have l1 : val (a + b) ≤ val a / 2 := by rw [vh]; exact rn_le ga2 (by linarith only [hb2])
        have l2 : val a ≤ val (a + b) := by rw [vh]; exact rn_ge ga (by linarith only [b0])
        have := sterbenz (onGrid_neg ga) (onGrid_neg (onGrid_val fh)) (by linarith only [l1])
          (by linarith only [l2, a0])
        rwa [show -val a - -val (a + b) = val (a + b) - val a by ring] at this
  have hh := rn_abs (val a + val b)
  rw [← vh] at hh
  obtain ⟨fd, vd⟩ := sub_ok fh fa (by
    have := abs_sub (val (a + b)) (val a)
    have k : |val a + val b| / 2 ^ 53 ≤ |val a| := by
      have := div_le_div_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 53 by norm_num)
      linarith only [this, abs_nonneg (val a)]
    have k2 : (1 : ℝ) / 2 ^ 200 ≤ 2 ^ 62 := by norm_num
    linarith only [this, hh, hz, hA, k, k2])
  rw [key] at vd
  have he : val b - val (a + b - a) = -(Model.roundAt fmt (val a + val b) - (val a + val b)) := by
    rw [vd, vh]; ring
  have ge : OnGrid (val b - val (a + b - a)) := by
    rw [he, neg_sub]; exact add_err_onGrid ga gb
  obtain ⟨fe, ve⟩ := sub_ex fb fd ge (by
    rw [he, abs_neg]
    have := rn_err (val a + val b)
    have k : |val a + val b| / 2 ^ 53 ≤ 2 ^ 62 := by
      have := div_le_div_of_nonneg_right (hz.trans hA) (show (0 : ℝ) ≤ 2 ^ 53 by norm_num)
      have k3 : (2 : ℝ) ^ 62 / 2 ^ 53 ≤ 2 ^ 62 := by norm_num
      linarith only [this, k3]
    have k2 : (1 : ℝ) / 2 ^ 200 ≤ 2 ^ 62 := by norm_num
    linarith only [this, k, k2])
  exact ⟨fh, fe, vh, by rw [ve, vd]; ring⟩

set_option maxRecDepth 8000 in
/-- The tail of the main path, `RN(h + RN(e + f))` with `h + e = a + b` by `f2s_opp`. -/
theorem mainTail {a b f : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ff : Fin64 f)
    (hab : (0 < val a ∧ val b ≤ 0 ∧ -val b ≤ val a) ∨ (val a < 0 ∧ 0 ≤ val b ∧ val b ≤ -val a))
    (ga2 : OnGrid (val a / 2)) (hA : |val a| ≤ 2 ^ 62) (hf : |val f| ≤ 2 ^ 62) :
    ∃ h e s : ℝ, Fin64 (a + b + (b - (a + b - a) + f)) ∧
      val (a + b + (b - (a + b - a) + f)) = Model.roundAt fmt (h + s) ∧
      h + e = val a + val b ∧ |e| ≤ |h + e| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |s - (e + val f)| ≤ |e + val f| / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨fh, fe, vh, ve⟩ := f2s_opp fa fb hab ga2 hA
  have hz : |val a + val b| ≤ |val a| := by
    rcases hab with ⟨a0, b0, ba⟩ | ⟨a0, b0, ba⟩
    · rw [abs_of_pos a0, abs_le]; constructor <;> linarith only [a0, b0, ba]
    · rw [abs_of_neg a0, abs_le]; constructor <;> linarith only [a0, b0, ba]
  have hs : val (a + b) + val (b - (a + b - a)) = val a + val b := by rw [ve]; ring
  have heb : |val (b - (a + b - a))| ≤ |val a + val b| / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := rn_err (val a + val b)
    rw [← vh, abs_sub_comm] at this
    rw [ve]; exact this
  have k : |val a + val b| / 2 ^ 53 ≤ 2 ^ 9 := by
    have := div_le_div_of_nonneg_right (hz.trans hA) (show (0 : ℝ) ≤ 2 ^ 53 by norm_num)
    have k3 : (2 : ℝ) ^ 62 / 2 ^ 53 = 2 ^ 9 := by norm_num
    linarith only [this, k3]
  have heb' : |val (b - (a + b - a))| ≤ 2 ^ 10 := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 2 ^ 9 := by norm_num
    linarith only [heb, k, this]
  have hef : |val (b - (a + b - a)) + val f| ≤ 2 ^ 10 + 2 ^ 62 :=
    (abs_add_le _ _).trans (add_le_add heb' hf)
  obtain ⟨fs, vs⟩ := add_ok fe ff (hef.trans (by norm_num))
  have es := rn_err (val (b - (a + b - a)) + val f)
  rw [← vs] at es
  have hsb : |val (b - (a + b - a) + f)| ≤ 2 ^ 63 := by
    have := rn_abs (val (b - (a + b - a)) + val f)
    rw [← vs] at this
    have k2 := div_le_div_of_nonneg_right hef (show (0 : ℝ) ≤ 2 ^ 53 by norm_num)
    have k3 : (2 ^ 10 + 2 ^ 62 : ℝ) + (2 ^ 10 + 2 ^ 62) / 2 ^ 53 + 1 / 2 ^ 200 ≤ 2 ^ 63 := by norm_num
    linarith only [this, hef, k2, k3]
  have hhb : |val (a + b)| ≤ 2 ^ 63 := by
    have := rn_abs (val a + val b)
    rw [← vh] at this
    have k3 : (2 ^ 62 : ℝ) + 2 ^ 9 + 1 / 2 ^ 200 ≤ 2 ^ 63 := by norm_num
    linarith only [this, hz, hA, k, k3]
  obtain ⟨fy, vy⟩ := add_ok fh fs ((abs_add_le _ _).trans (by linarith only [hhb, hsb]))
  refine ⟨val (a + b), val (b - (a + b - a)), val (b - (a + b - a) + f), fy, vy, hs, ?_, es⟩
  rw [hs]; exact heb

/-- `2^ie` from the kernel's word. -/
theorem scW_spec {sb : BitVec 64} {ie : ℤ} (hsb : (sb >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52))
    (h1 : -1022 ≤ ie) (h2 : ie ≤ 1023) : Fin64 (scW sb) ∧ val (scW sb) = 2 ^ ie := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have e : scW sb = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (d64 wOne64)) + BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    unfold scW; rw [hsb, toNatBits_ofNatBits_lt _ (by norm_num [wOne64]), BitVec.add_comm]; rfl
  obtain ⟨fr, vr⟩ := scale_word f1 ie (by rw [v1]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    (by rw [v1, one_mul]; exact zpow_le_zpow_right₀ (by norm_num) h1)
    (by rw [v1, one_mul]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega))
  rw [e]; exact ⟨fr, by rw [vr, v1, one_mul]⟩

theorem vM1 : Fin64 (f64w wM1) ∧ val (f64w wM1) = -1 := by
  have := of_decodes (q := -1) (w := wM1) (by decide +kernel)
  simpa using this

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- **The main path is faithful** on `-54 ≤ X < 60`, `|X| ≥ 2^-7`. -/
theorem mainD_spec {r : Binary64 × Binary64 × BitVec 64} {X : ℝ} (hK : E64KerOK X r)
    (hX : 1 / 128 ≤ |X|) (hlo : -54 ≤ X) (hhi : X < 60) {pos : Bool} (hpos : pos = true ↔ 0 < X) :
    Fin64 (mainD pos r) ∧ |val (mainD pos r) - ((2 : ℝ) ^ X - 1)| ≤ ulp ((2 : ℝ) ^ X - 1) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, hT, hfl⟩ := hK
  obtain ⟨hA1, hA2, hXe⟩ := e64T h1 h2
  have hie1 : -55 ≤ ie := by
    have : (-56 : ℝ) < ie := by linarith only [h1, hlo]
    have : (-56 : ℤ) < ie := by exact_mod_cast this
    omega
  have hie2 : ie ≤ 60 := by
    have : (ie : ℝ) < 61 := by linarith only [h2, hhi]
    have : ie < (61 : ℤ) := by exact_mod_cast this
    omega
  obtain ⟨fG, vG⟩ := scW_spec hsb (by omega) (by omega)
  set A := (2 : ℝ) ^ (X - ie) with hAd
  set G := (2 : ℝ) ^ ie with hGd
  have hG0 : 0 < G := two_zpow_pos ie
  have hGlo : (2 : ℝ) ^ (-55 : ℤ) ≤ G := zpow_le_zpow_right₀ (by norm_num) hie1
  have hGhi : G ≤ (2 : ℝ) ^ (60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hie2
  have hG60 : G ≤ 2 ^ 60 := by rw [show (2 : ℝ) ^ 60 = 2 ^ (60 : ℤ) by norm_num]; exact hGhi
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  obtain ⟨l1, l2⟩ := abs_le.1 hfl
  have hth1 : 1 / 4 ≤ val r.1 := by linarith only [t1, l2, hA1, hA2]
  have hth2 : val r.1 ≤ 3 := by linarith only [t2, l1, hA1, hA2]
  -- T = th·G, exact
  have hm1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-57 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hthG : (2 : ℝ) ^ (-57 : ℤ) ≤ val r.1 * G := by
    have e : (2 : ℝ) ^ (-57 : ℤ) = 1 / 4 * 2 ^ (-55 : ℤ) := by norm_num
    rw [e]; exact mul_le_mul hth1 hGlo (by positivity) (by linarith only [hth1])
  have hth0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val r.1| :=
    (hm1022.trans (show (2 : ℝ) ^ (-57 : ℤ) ≤ 1 / 4 by norm_num)).trans (hth1.trans (le_abs_self _))
  have hTv : Model.roundAt fmt (val r.1 * G) = val r.1 * G := by
    rw [roundAt_mul_two_zpow (v := val r.1) ie hth0 ((hm1022.trans hthG).trans (le_abs_self _)),
      roundAt_of_onGrid (onGrid_val fth)]
  have hTb : val r.1 * G ≤ 3 * 2 ^ 60 := mul_le_mul hth2 hG60 hG0.le (by norm_num)
  obtain ⟨fT, vT⟩ := mul_ok fth fG (by
    rw [vG, abs_of_pos (by positivity)]; linarith only [hTb])
  rw [vG, hTv] at vT
  -- f = RN(fl·G)
  have hfl1 : |val r.2.1| ≤ 1 := hfl.trans (by linarith only [hA2])
  have hflG : |val r.2.1 * G| ≤ 2 ^ 60 := by
    rw [abs_mul, abs_of_pos hG0]; exact (mul_le_mul hfl1 hG60 hG0.le (by norm_num)).trans
      (by norm_num)
  obtain ⟨ff, vf⟩ := mul_ok ffl fG (by rw [vG]; linarith only [hflG])
  rw [vG] at vf
  have ef := rn_err (val r.2.1 * G)
  rw [← vf] at ef
  have hfb : |val (r.2.1 * scW r.2.2)| ≤ 2 ^ 62 := by
    have := rn_abs (val r.2.1 * G)
    rw [← vf] at this
    have k := div_le_div_of_nonneg_right hflG (show (0 : ℝ) ≤ 2 ^ 53 by norm_num)
    have k3 : (2 ^ 60 : ℝ) + 2 ^ 60 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 2 ^ 62 := by norm_num
    linarith only [this, hflG, k, k3]
  obtain ⟨fm, vm⟩ := vM1
  have hYF : (2 : ℝ) ^ X ≤ 190 * |(2 : ℝ) ^ X - 1| := two_rpow_le_abs_sub_one hX
  have hAG : A * G = (2 : ℝ) ^ X := hXe.symm
  -- th·G against 2^X
  have hthY1 : (2 : ℝ) ^ X * (1 - 1 / 2 ^ 11) ≤ val r.1 * G := by
    have : A * (1 - 1 / 2 ^ 11) ≤ val r.1 := by linarith only [t1, l2, hA1]
    rw [← hAG, show A * G * (1 - 1 / 2 ^ 11) = A * (1 - 1 / 2 ^ 11) * G by ring]
    exact mul_le_mul_of_nonneg_right this hG0.le
  have hthY2 : val r.1 * G ≤ (2 : ℝ) ^ X * (1 + 1 / 2 ^ 11) := by
    have : val r.1 ≤ A * (1 + 1 / 2 ^ 11) := by linarith only [t2, l1, hA1]
    rw [← hAG, show A * G * (1 + 1 / 2 ^ 11) = A * (1 + 1 / 2 ^ 11) * G by ring]
    exact mul_le_mul_of_nonneg_right this hG0.le
  have hY0 := Mathri.Real.two_rpow_pos X
  have hfin : ∀ y : Binary64, Fin64 y → (∃ h e s : ℝ, val y = Model.roundAt fmt (h + s) ∧
      h + e = val r.1 * G - 1 ∧ |e| ≤ |h + e| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |s - (e + val (r.2.1 * scW r.2.2))| ≤ |e + val (r.2.1 * scW r.2.2)| / 2 ^ 53 + 1 / 2 ^ 200) →
      Fin64 y ∧ |val y - ((2 : ℝ) ^ X - 1)| ≤ ulp ((2 : ℝ) ^ X - 1) := by
    rintro y fy ⟨h, e, s, vy, hhe, heh, es⟩
    refine ⟨fy, ?_⟩
    rw [vy]
    exact faith54 (main64_real hX (by positivity) hG0 hAG hT hfl ef hhe heh es)
  rcases Bool.eq_false_or_eq_true pos with hp | hp
  · -- x > 0: T ≥ 1, T + (-1)
    have hX0 : 0 < X := hpos.1 hp
    have hY1 : 1 + 1 / 190 ≤ (2 : ℝ) ^ X := by
      have h1' : 1 ≤ (2 : ℝ) ^ X := Real.one_le_rpow (by norm_num) hX0.le
      rw [abs_of_nonneg (by linarith only [h1'])] at hYF
      linarith only [hYF]
    have hT1 : 1 ≤ val r.1 * G := by
      have : (1 + 1 / 190 : ℝ) * (1 - 1 / 2 ^ 11) ≤ (2 : ℝ) ^ X * (1 - 1 / 2 ^ 11) :=
        mul_le_mul_of_nonneg_right hY1 (by norm_num)
      have k : (1 : ℝ) ≤ (1 + 1 / 190) * (1 - 1 / 2 ^ 11) := by norm_num
      linarith only [this, k, hthY1]
    have ga2 : OnGrid (val (r.1 * scW r.2.2) / 2) := by
      rw [vT, show val r.1 * G / 2 = val r.1 * 2 ^ (ie - 1) by
        rw [hGd, zpow_sub₀ (by norm_num), zpow_one]; ring]
      rw [← roundAt_of_onGrid (onGrid_val fth), ← roundAt_mul_two_zpow (v := val r.1) (ie - 1) hth0
        (by
          rw [zpow_sub₀ (by norm_num), zpow_one, ← hGd, ← mul_div_assoc]
          have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-58 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          have e : (2 : ℝ) ^ (-58 : ℤ) = 2 ^ (-57 : ℤ) / 2 := by norm_num
          rw [e] at this
          exact (this.trans (div_le_div_of_nonneg_right hthG (by norm_num))).trans (le_abs_self _))]
      exact onGrid_roundAt _
    obtain ⟨h, e, s, fy, vy, hhe, heh, es⟩ := mainTail fT fm ff
      (.inl ⟨by rw [vT]; linarith only [hT1], by rw [vm]; norm_num, by rw [vm, vT]; linarith only [hT1]⟩)
      ga2 (by rw [vT, abs_of_pos (by linarith only [hT1])]; linarith only [hTb]) hfb
    subst hp
    exact hfin _ fy ⟨h, e, s, vy, by rw [hhe, vT, vm]; ring, heh, es⟩
  · -- x < 0: T < 1, -1 + T
    have hX0 : X < 0 := by
      have : ¬ 0 < X := fun h => by have := hpos.2 h; rw [hp] at this; exact Bool.false_ne_true this
      rcases lt_or_eq_of_le (not_lt.1 this) with h | h
      · exact h
      · rw [h, abs_zero] at hX; norm_num at hX
    have hY1 : (2 : ℝ) ^ X ≤ 190 / 191 := by
      have h1' : (2 : ℝ) ^ X < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hX0
      rw [abs_of_neg (by linarith only [h1'])] at hYF
      linarith only [hYF]
    have hT1 : val r.1 * G ≤ 1 := by
      have : (2 : ℝ) ^ X * (1 + 1 / 2 ^ 11) ≤ 190 / 191 * (1 + 1 / 2 ^ 11) :=
        mul_le_mul_of_nonneg_right hY1 (by norm_num)
      have k : (190 / 191 : ℝ) * (1 + 1 / 2 ^ 11) ≤ 1 := by norm_num
      linarith only [this, k, hthY2]
    have ga2 : OnGrid (val (f64w wM1) / 2) := by
      rw [vm, show (-1 : ℝ) / 2 = -(1 / 2 ^ 1) by norm_num]; exact onGrid_neg (onGrid_pow 1 (by norm_num))
    obtain ⟨h, e, s, fy, vy, hhe, heh, es⟩ := mainTail fm fT ff
      (.inr ⟨by rw [vm]; norm_num, by rw [vT]; positivity, by rw [vm, vT]; linarith only [hT1]⟩)
      ga2 (by rw [vm]; norm_num) hfb
    subst hp
    exact hfin _ fy ⟨h, e, s, vy, by rw [hhe, vT, vm]; ring, heh, es⟩

set_option maxRecDepth 100000 in
/-- **The large path is faithful** from `60` up. -/
theorem bigD_spec {r : Binary64 × Binary64 × BitVec 64} {X : ℝ} (hK : E64KerOK X r)
    (hlo : 60 ≤ X) (hhi : X ≤ 1024 - 1 / 2 ^ 45) :
    Fin64 (bigD r) ∧ |val (bigD r) - ((2 : ℝ) ^ X - 1)| ≤ ulp ((2 : ℝ) ^ X - 1) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, hT, -⟩ := hK
  obtain ⟨hA1, hA2, hXe⟩ := e64T h1 h2
  obtain ⟨fy, vy, hv1, hv2, hy1, hy2, -⟩ :=
    e64Y (ε := 44 / 2 ^ 69) hA1 hA2 (by norm_num) (by norm_num) fth ffl hT
  have hie1 : 59 ≤ ie := by
    have : (58 : ℝ) < ie := by linarith only [h1, hlo]
    have : (58 : ℤ) < ie := by exact_mod_cast this
    omega
  set A := (2 : ℝ) ^ (X - ie) with hAd
  set G := (2 : ℝ) ^ ie with hGd
  have hG0 : 0 < G := two_zpow_pos ie
  have hG1 : 1 ≤ G := one_le_zpow₀ (by norm_num) (by omega)
  set v := val r.1 + val r.2.1 with hvd
  have hm : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 := by norm_num
  have hv0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := by
    have : (1 / 4 : ℝ) ≤ A * (1 - 44 / 2 ^ 69) := by linarith only [hA1]
    exact hm.trans (this.trans (hv1.trans (le_abs_self v)))
  have hvG0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * G| := by
    rw [abs_mul, abs_of_pos hG0]
    exact hv0.trans (le_mul_of_one_le_right (abs_nonneg v) hG1)
  have hsc := roundAt_mul_two_zpow ie hv0 hvG0
  -- the top
  have htop := two_rpow_hi hhi
  have hvG : v * G ≤ (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 49) := by
    have k : v * G ≤ A * (1 + 44 / 2 ^ 69) * G := mul_le_mul_of_nonneg_right hv2 hG0.le
    have e : A * (1 + 44 / 2 ^ 69) * G = (2 : ℝ) ^ X * (1 + 44 / 2 ^ 69) := by rw [hXe]; ring
    have k2 : (2 : ℝ) ^ X * (1 + 44 / 2 ^ 69) ≤
        (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) * (1 + 44 / 2 ^ 69) :=
      mul_le_mul_of_nonneg_right htop (by norm_num)
    have k3 : (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) * (1 + 44 / 2 ^ 69) ≤
        (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 49) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    exact k.trans (e.le.trans (k2.trans k3))
  have hgc : OnGrid ((2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 49)) := by
    have := onGrid_of_int_le (2 ^ 53 - 16) 971 (by norm_num) (by norm_num)
    convert this using 1; push_cast; norm_num
  have hyG : Model.roundAt fmt v * G < (2 : ℝ) ^ (1024 : ℤ) := by
    rw [← hsc]
    have := rn_le hgc hvG
    have k : (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 49) < 2 ^ (1024 : ℤ) :=
      mul_lt_of_lt_one_right (two_zpow_pos 1024) (by norm_num)
    exact lt_of_le_of_lt this k
  have hy1' : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (r.1 + r.2.1) := by rw [vy]; exact hm.trans hy1
  have hyG1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (r.1 + r.2.1) * G := by
    rw [vy]
    exact (hm.trans hy1).trans (le_mul_of_one_le_right (by linarith only [hy1]) hG1)
  have vy' : val (add64M RN r.1 r.2.1) = Model.roundAt fmt v := vy
  obtain ⟨fr, vr⟩ := scale_word (y := add64M RN r.1 r.2.1) fy ie hy1' hyG1 (by rw [vy']; exact hyG)
  unfold bigD scaleF
  rw [hsb]
  refine ⟨fr, ?_⟩
  rw [vr, vy', ← hsc]
  exact faith54 (big64_real hlo hG0 hXe.symm hT)

end Mathri.Exp2m1
