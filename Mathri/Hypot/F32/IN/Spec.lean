/-
**The enclosure of `hypotf_in`.** The kernel `ikF` returns `[lo, hi]` around `h = √(x² + y²)` with
no binary32 strictly between, and `lo = hi` exactly when `h` is a binary32 (`ik_enclX`); the whole
function keeps `HypotSpec32In` (`hypotfIn_spec`).

With `r = RN(√RN(x² + y²))` within `2^-50·h` of `h` and `c = RN32(r)`, no binary32 lies strictly
between `h` and `c`, nor at `h` unless it is `c` (`F32.rn_above`, `rn_below`); the sign of `x² + y² - c²` is that of
`RN(sl - d)`, `sl = x² + y² - s` and `d = c² - s` both exact: above `2^-126` as in the slow path
of `mathri_hypotf_cr` (`e_spec`, `c` within `√s/8` of `√s`), below it because `x² + y²` and `c²`
are multiples of `2^-298` below `2^-250` (`mm_tiny`).
-/
module

public import Mathri.Hypot.F32.IN.Kernel
public import Mathri.Hypot.F32.CR.Spec
public import Mathri.F32.EndsX

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

/-! ## `r` and `c` -/

set_option maxRecDepth 8000 in
/-- `r ≥ 2^-149`. -/
private theorem r_ge149 {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) : (2 : ℝ) ^ (-149 : ℤ) ≤ val (rF x y) := by
  obtain ⟨-, vs⟩ := sF_spec hx hy
  obtain ⟨-, vr, -⟩ := rF_spec hx hy
  have g1 : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
    simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
  have g2 : OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
    simpa using onGrid_of_int 1 (-149) (by norm_num) (by norm_num)
  have hs : (2 : ℝ) ^ (-298 : ℤ) ≤ val (sF x y) := by
    rw [vs, ← roundAt_of_onGrid g1]; exact Model.roundAt_mono fmt (norm2_ge hx hy h0)
  have hq : (2 : ℝ) ^ (-149 : ℤ) ≤ Real.sqrt (val (sF x y)) := by
    rw [show (2 : ℝ) ^ (-149 : ℤ) = Real.sqrt (((2 : ℝ) ^ (-149 : ℤ)) ^ 2) from
      (Real.sqrt_sq (two_zpow_pos _).le).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [← zpow_natCast, ← zpow_mul, show (-149 : ℤ) * ((2 : ℕ) : ℤ) = -298 by norm_num]; exact hs
  rw [vr, ← roundAt_of_onGrid g2]; exact Model.roundAt_mono fmt hq

/-- `r` is within `2^-50·h` of `h`. -/
private theorem r_close {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) :
    |val (rF x y) - norm (F32.val x) (F32.val y)| ≤ 2 ^ (-50 : ℤ) * norm (F32.val x) (F32.val y) := by
  refine (rF_err hx hy h0).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  norm_num

set_option maxRecDepth 8000 in
/-- `c = RN32(r)` is at least `2^-149`. -/
private theorem c_ge {r : ℝ} (hr : (2 : ℝ) ^ (-149 : ℤ) ≤ r) : (2 : ℝ) ^ (-149 : ℤ) ≤ Model.roundAt F32.fmt r := by
  have g : F32.OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
    simpa using F32.onGrid_of_int 1 (-149) (by norm_num) (by norm_num)
  rw [← F32.roundAt_of_onGrid g]; exact Model.roundAt_mono F32.fmt hr

/-! ## The exact test below `2^-126` -/

private theorem sq149 : ((2 : ℝ) ^ (-149 : ℤ)) ^ 2 = 2 ^ (-298 : ℤ) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

set_option maxRecDepth 8000 in
/-- Below `2^-126`, `s = x² + y²` and `c·c - s = c² - s`, exactly: both are multiples of
`2^-298` below `2^-250`. -/
private theorem mm_tiny {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) {c : Binary32}
    (fc : F32.Fin32 c) (c0 : 0 ≤ F32.val c) (hc : F32.val c ≤ 2 ^ (-126 : ℤ))
    (hN : F32.val x ^ 2 + F32.val y ^ 2 ≤ 2 ^ (-250 : ℤ)) :
    Fin64 (extF c * extF c - sF x y) ∧
      val (extF c * extF c - sF x y) = val (extF c) ^ 2 - val (sF x y) ∧
      val (sF x y) = F32.val x ^ 2 + F32.val y ^ 2 := by
  obtain ⟨a, ha⟩ := F32_onGrid_int (F32.onGrid_val hx)
  obtain ⟨b, hb⟩ := F32_onGrid_int (F32.onGrid_val hy)
  obtain ⟨K, hK⟩ := F32_onGrid_int (F32.onGrid_val fc)
  obtain ⟨fm, vm⟩ := ext_spec fc
  have hg := two_zpow_pos (-298 : ℤ)
  have e250 : (2 : ℝ) ^ (-250 : ℤ) = 2 ^ 48 * 2 ^ (-298 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have e126 : (2 : ℝ) ^ (-126 : ℤ) = 2 ^ 23 * 2 ^ (-149 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  -- the integers
  have hN' : F32.val x ^ 2 + F32.val y ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) * 2 ^ (-298 : ℤ) := by
    rw [ha, hb, ← sq149]; push_cast; ring
  have hab : a ^ 2 + b ^ 2 ≤ 2 ^ 48 := by
    have : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) * 2 ^ (-298 : ℤ) ≤ 2 ^ 48 * 2 ^ (-298 : ℤ) := by
      rw [← hN', ← e250]; exact hN
    exact_mod_cast le_of_mul_le_mul_right this hg
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ K * 2 ^ (-149 : ℤ) := hK ▸ c0
    exact_mod_cast nonneg_of_mul_nonneg_left this (two_zpow_pos _)
  have hK1 : K ≤ 2 ^ 23 := by
    have : (K : ℝ) * 2 ^ (-149 : ℤ) ≤ 2 ^ 23 * 2 ^ (-149 : ℤ) := by rw [← hK, ← e126]; exact hc
    exact_mod_cast le_of_mul_le_mul_right this (two_zpow_pos _)
  have hc2 : val (extF c) ^ 2 = ((K ^ 2 : ℤ) : ℝ) * 2 ^ (-298 : ℤ) := by
    rw [vm, hK, ← sq149]; push_cast; ring
  have hK2 : K ^ 2 ≤ 2 ^ 46 := by nlinarith only [hK0, hK1]
  have ha2 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  -- `s` is exact
  have gN : OnGrid (F32.val x ^ 2 + F32.val y ^ 2) := by
    rw [hN']; exact onGrid_of_int _ _ (by rw [abs_of_nonneg ha2]; omega) (by norm_num)
  have vs : val (sF x y) = F32.val x ^ 2 + F32.val y ^ 2 := by
    rw [(sF_spec hx hy).2, roundAt_of_onGrid gN]
  -- `c·c`
  have big : (2 : ℝ) ^ 48 * 2 ^ (-298 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hsq : val (extF c) * val (extF c) = val (extF c) ^ 2 := (sq _).symm
  have hK2r : ((K ^ 2 : ℤ) : ℝ) ≤ 2 ^ 48 := by exact_mod_cast (by omega : K ^ 2 ≤ 2 ^ 48)
  have hK2p : (0 : ℝ) ≤ ((K ^ 2 : ℤ) : ℝ) := by positivity
  have f1 : Fin64 (extF c * extF c) := mul_fin fm fm (by
    rw [hsq, hc2, abs_of_nonneg (mul_nonneg hK2p hg.le)]
    exact (mul_le_mul_of_nonneg_right hK2r hg.le).trans big)
  have g1 : OnGrid (val (extF c) * val (extF c)) := by
    rw [hsq, hc2]; exact onGrid_of_int _ _ (by rw [abs_of_nonneg (by positivity)]; omega) (by norm_num)
  have v1 : val (extF c * extF c) = val (extF c) ^ 2 := by rw [mul_exact f1 g1, hsq]
  -- `c·c - s`
  have hd : val (extF c) ^ 2 - val (sF x y) = ((K ^ 2 - (a ^ 2 + b ^ 2) : ℤ) : ℝ) * 2 ^ (-298 : ℤ) := by
    rw [hc2, vs, hN']; push_cast; ring
  have hK2n : 0 ≤ K ^ 2 := sq_nonneg K
  have hdb : |K ^ 2 - (a ^ 2 + b ^ 2)| ≤ 2 ^ 48 := by rw [abs_le]; constructor <;> omega
  have hdr : |((K ^ 2 - (a ^ 2 + b ^ 2) : ℤ) : ℝ)| ≤ 2 ^ 48 := by
    rw [← Int.cast_abs]; exact_mod_cast hdb
  have f2 : Fin64 (extF c * extF c - sF x y) := sub_fin f1 (sF_spec hx hy).1 (by
    rw [v1, hd, abs_mul, abs_of_pos hg]
    exact (mul_le_mul_of_nonneg_right hdr hg.le).trans big)
  have g2 : OnGrid (val (extF c * extF c) - val (sF x y)) := by
    rw [v1, hd]; exact onGrid_of_int _ _ (by omega) (by norm_num)
  exact ⟨f2, by rw [sub_exact f2 g2, v1], vs⟩

/-! ## The kernel -/

/-- The words of `w ± 1` for a word strictly between `0` and `2^32 - 1`. -/
private theorem w_pm (n : ℕ) (h0 : 0 < n) (h1 : n < 2 ^ 32 - 1) :
    (BitVec.ofNat 32 n + 1#32).toNat = n + 1 ∧ (BitVec.ofNat 32 n - 1#32).toNat = n - 1 := by
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega

/-- The value of the largest finite binary32. -/
private theorem max_word : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = 16777215 * 2 ^ (104 : ℤ) := by
  have f : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) := F32.fin_of_word (by norm_num)
  refine ⟨f, ?_⟩
  rw [F32.val_eq_wordVal f (by rw [F32.bits_lt32 _ (by norm_num)]; norm_num),
    F32.bits_lt32 _ (by norm_num)]
  unfold F32.wordVal F32.wordAbs32
  norm_num

private theorem ninf_ne_of_fin {a : Binary32} (ha : F32.Fin32 a) : a ≠ F32.ninf := by
  rintro rfl; exact absurd ha (by decide)

private theorem pinf_ne_of_fin {a : Binary32} (ha : F32.Fin32 a) : a ≠ F32.pinf := by
  rintro rfl; exact absurd ha (by decide)

/-- The kernel on `X = |x|`, `Y = |y|`, as the program computes it. -/
def inKer (x y : Binary32) : Binary32 × Binary32 × Unit := ikF (X64 x) (X64 y)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- **The kernel encloses `h` strictly** on finite inputs not both zero. -/
private theorem ik_enclX {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) :
    F32.EnclX (inKer x y).1 (inKer x y).2.1 (norm (F32.val x) (F32.val y)) := by
  set h := norm (F32.val x) (F32.val y) with hh
  set N := F32.val x ^ 2 + F32.val y ^ 2 with hNd
  have hh0 : 0 < h := Real.sqrt_pos.2 h0
  have hhN : h ^ 2 = N := Real.sq_sqrt h0.le
  obtain ⟨fr, -, r0⟩ := rF_spec hx hy
  have r149 := r_ge149 hx hy h0
  have hr := r_close hx hy h0
  have hr' := abs_le.1 hr
  have e50 : (2 : ℝ) ^ (-50 : ℤ) = 1 / 2 ^ 50 := by norm_num
  rw [e50] at hr'
  -- the kernel, in the names of `Mathri.Hypot.F32.Err`
  have ek : inKer x y =
      let c := rndF (rF x y)
      let wc := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)
      if wc.toNat < (0x7f800000#32).toNat then
        let cc := decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sqF x))).toNat <
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sqF y))).toNat)
        let sl := (if cc = true then sqF x else sqF y) - (sF x y - (if cc = true then sqF y else sqF x))
        ikEnds c wc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sl - (extF c * extF c - sF x y))))
      else (ExecFloat.Binary.ofNatBits (wc - 1#32).toNat, c, ()) := rfl
  rw [ek]
  clear ek
  dsimp only
  rw [toNat_ofNat_bits, toNat_ofNat_bits]
  set c := rndF (rF x y) with hcd
  rcases lt_or_ge (val (rF x y)) 340282356779733661637539395458142568448 with hov | hov
  · -- `c = RN32(r)`, finite and positive
    obtain ⟨fc, vc⟩ := rnd_spec_ovf fr r0 hov
    rw [← hcd] at fc vc
    have c149 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.val c := vc ▸ c_ge r149
    have c0 : 0 < F32.val c := (two_zpow_pos _).trans_le c149
    obtain ⟨w0, w1⟩ := F32.word_pos fc c0
    obtain ⟨wp, wm⟩ := w_pm (ExecFloat.Binary.toNatBits c) w0 (by omega)
    have hW : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat < (0x7f800000#32).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact w1
    rw [ite_eq_left hW]
    generalize hcc : decide (ExecFloat.Binary.toNatBits (sqF x) < ExecFloat.Binary.toNatBits (sqF y)) = cc
    obtain ⟨fsl, vsl⟩ := sl_spec hx hy cc (by rw [← hcc]; exact decide_eq_true_iff)
    obtain ⟨fm, vm⟩ := ext_spec fc
    -- `RN(x² + y² - c²)`, with its gap
    have hE : Fin64 (((if cc = true then sqF x else sqF y) - (sF x y - (if cc = true then sqF y else sqF x))) -
          (extF c * extF c - sF x y)) ∧
        val (((if cc = true then sqF x else sqF y) - (sF x y - (if cc = true then sqF y else sqF x))) -
          (extF c * extF c - sF x y)) = Model.roundAt fmt (N - val (extF c) ^ 2) ∧
        (N - val (extF c) ^ 2 = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |N - val (extF c) ^ 2|) := by
      obtain ⟨M, E, hME, hM, hE149⟩ := F32.onGrid_val fc
      have hM0 : 0 < M := by
        have : (0 : ℝ) < M * 2 ^ E := hME ▸ c0
        exact_mod_cast pos_of_mul_pos_left this (two_zpow_pos _).le
      have hm : val (extF c) = (M : ℝ) * 2 ^ E := vm.trans hME
      have hM' : M < 2 ^ 25 := by have := (abs_lt.1 hM).2; omega
      obtain ⟨fs, vs⟩ := sF_spec hx hy
      have hs0 : 0 < val (sF x y) := by
        have g : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
          simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
        have : (2 : ℝ) ^ (-298 : ℤ) ≤ val (sF x y) := by
          rw [vs, ← roundAt_of_onGrid g]; exact Model.roundAt_mono fmt (norm2_ge hx hy h0)
        exact (two_zpow_pos _).trans_le this
      by_cases hrt : (2 : ℝ) ^ (-126 : ℤ) ≤ val (rF x y)
      · -- above `2^-126`: `c` within `√s/8` of `√s`
        refine e_spec hx hy fsl vsl fm hm hM0 hM' (by omega) hs0 ?_
        set q := Real.sqrt (val (sF x y)) with hq
        have hq0 : 0 ≤ q := Real.sqrt_nonneg _
        obtain ⟨-, vr, -⟩ := rF_spec hx hy
        have h1 := round_err q
        rw [← vr, abs_of_nonneg hq0] at h1
        have h2 := F32.round_err (val (rF x y))
        rw [← vc, abs_of_nonneg r0, F32.u_eq, F32.η_eq] at h2
        rw [vm]
        have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
        have hη : η ≤ 1 / 2 ^ 200 := by
          unfold η; rw [one_div, ← zpow_natCast, ← zpow_neg]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have hη0 : 0 ≤ η := (two_zpow_pos _).le
        have h126 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
        rw [hu] at h1
        rw [h126] at hrt
        obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨b1, b2⟩ := abs_le.1 h2
        have hq1 : 1 / 2 ^ 127 ≤ q := by linarith only [a2, hrt, hη, hq0]
        have hr2 : val (rF x y) ≤ 2 * q := by linarith only [a2, hq1, hη]
        rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, hq1, hr2, hη, hη0]
      · -- below `2^-126`: exact on the grid of `2^-298`
        have hrt' : val (rF x y) < 2 ^ (-126 : ℤ) := not_le.1 hrt
        have g126 : F32.OnGrid ((2 : ℝ) ^ (-126 : ℤ)) := by
          simpa using F32.onGrid_of_int 1 (-126) (by norm_num) (by norm_num)
        have hc126 : F32.val c ≤ 2 ^ (-126 : ℤ) := by
          rw [vc, ← F32.roundAt_of_onGrid g126]; exact Model.roundAt_mono F32.fmt hrt'.le
        have h126 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
        have hN250 : N ≤ 2 ^ (-250 : ℤ) := by
          have hhl : h ≤ 2 * (1 / 2 ^ 126) := by
            rw [h126] at hrt'; linarith only [hr'.1, hrt', hh0]
          rw [← hhN, show (2 : ℝ) ^ (-250 : ℤ) = 4 * (1 / 2 ^ 126) ^ 2 by norm_num]
          nlinarith only [hhl, hh0]
        obtain ⟨fd, vd, vs'⟩ := mm_tiny hx hy fc c0.le hc126 hN250
        refine e_core hx hy fsl vsl hm (by omega) fd vd ?_
        -- `c ≤ r + 2^-150 ≤ 3/2·r`, `r ≤ (1 + 2^-49)·h`
        have h2 := F32.round_err (val (rF x y))
        rw [← vc, abs_of_nonneg r0, F32.u_eq, F32.η_eq] at h2
        have h2' := abs_le.1 h2
        have h149 : (2 : ℝ) ^ (-149 : ℤ) = 2 / 1427247692705959881058285969449495136382746624 := by
          norm_num
        rw [h149] at r149
        have hcr : F32.val c ≤ 8 / 5 * h := by nlinarith only [h2'.2, r149, hr'.2, hh0]
        rw [vm, vs', ← hNd, ← hhN]
        nlinarith only [hcr, c0, hh0]
    obtain ⟨fe, ve, gap⟩ := hE
    have st := sign_test fe ve gap
    rw [vm] at st
    set v := N - F32.val c ^ 2 with hv
    have hcr : F32.val c = Model.roundAt F32.fmt (val (rF x y)) := vc
    have hr50 : |val (rF x y) - h| ≤ 2 ^ (-50 : ℤ) * h := hr
    unfold ikEnds
    rcases lt_trichotomy v 0 with hv0 | hv0 | hv0
    · -- `h < c`: `[w - 1, c]`
      rw [ite_eq_right (fun h' => hv0.ne (st.1.1 h')),
        ite_eq_right (fun h' => absurd ((st.2 hv0.ne).1 h') (not_lt.2 hv0.le))]
      dsimp only
      rw [wm]
      have hhc : h < F32.val c := by
        rw [← abs_of_pos hh0, ← abs_of_pos c0]; exact sq_lt_sq.1 (by rw [hhN]; linarith only [hv0, hv])
      obtain ⟨fp, -, pc, pz⟩ := F32.prev_spec (.inl ⟨fc, c0⟩)
      have below := F32.rn_below fc hcr hh0 hr50 _ fp (pc fc)
      have he : F32.Encl (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1)) c h := by
        refine ⟨.inr ⟨fp, below.le⟩, .inr ⟨fc, hhc.le⟩, fun z hz hlo hhi => ?_⟩
        rcases hlo with hlo | ⟨-, hlo⟩
        · exact ninf_ne_of_fin fp hlo
        rcases hhi with hhi | ⟨-, hhi⟩
        · exact pinf_ne_of_fin fc hhi
        exact absurd (pz z hz (.inr hhi)) (not_le.2 hlo)
      refine F32.enclX_of he (F32.encl_ne he (.inr ⟨fp, below⟩) (.inr ⟨fc, hhc⟩))
        (fun _ _ _ => ?_) (fun hn => absurd hn (not_lt.2 hh0.le))
      rw [F32.signBit_word _ (by omega)]
      simp only [decide_eq_false_iff_not]
      omega
    · -- `h = c`: `[c, c]`
      rw [ite_eq_left (st.1.2 hv0)]
      have : h = F32.val c := by
        rw [hh, Mathri.Hypot.norm, ← hNd, show N = F32.val c ^ 2 by linarith only [hv0, hv],
          Real.sqrt_sq c0.le]
      rw [this]; exact F32.enclX_self fc
    · -- `h > c`: `[c, w + 1]`
      rw [ite_eq_right (fun h' => hv0.ne' (st.1.1 h')), ite_eq_left ((st.2 hv0.ne').2 hv0)]
      dsimp only
      rw [wp]
      have hch : F32.val c < h := by
        rw [← abs_of_pos hh0, ← abs_of_pos c0]; exact sq_lt_sq.1 (by rw [hhN]; linarith only [hv0, hv])
      obtain ⟨nx, nz⟩ := F32.next_spec fc c0
      have above := F32.rn_above fc hcr c0 hr50
      have hgt : F32.GtR (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)) h := by
        rcases nx with nx | ⟨fn, cn⟩
        · exact .inl nx
        · exact .inr ⟨fn, above _ fn cn⟩
      have he : F32.Encl c (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)) h := by
        refine ⟨.inr ⟨fc, hch.le⟩, ?_, fun z hz hlo hhi => ?_⟩
        · rcases hgt with g | ⟨fn, g⟩
          · exact .inl g
          · exact .inr ⟨fn, g.le⟩
        · rcases hlo with hlo | ⟨-, hlo⟩
          · exact ninf_ne_of_fin fc hlo
          obtain ⟨fn, nle⟩ := nz z hz hlo
          rcases hhi with hhi | ⟨-, hhi⟩
          · exact pinf_ne_of_fin fn hhi
          exact absurd nle (not_le.2 hhi)
      exact F32.enclX_of he (F32.encl_ne he (.inr ⟨fc, hch⟩) hgt) (fun _ _ e => absurd e c0.ne')
        (fun hn => absurd hn (not_lt.2 hh0.le))
  · -- `c = +∞`: `[largest finite, +∞]`
    have hc : c = F32.pinf := rnd_inf fr hov
    have hW : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat < (0x7f800000#32).toNat := by
      rw [hc]; decide
    rw [ite_eq_right hW]
    dsimp only
    have hw : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - 1#32).toNat =
        ExecFloat.Binary.toNatBits c - 1 := by rw [hc]; decide
    rw [hw]
    obtain ⟨fp, -, -, pz⟩ := F32.prev_spec (.inr hc)
    have hmax : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) =
        ExecFloat.Binary.ofNatBits 0x7f7fffff := by rw [hc]; decide
    obtain ⟨-, vmax⟩ := max_word
    have hlt : F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) < h := by
      rw [hmax, vmax]
      have : (16777215 : ℝ) * 2 ^ (104 : ℤ) = 340282346638528859811704183484516925440 := by norm_num
      rw [this]
      linarith only [hr'.2, hov, hh0]
    have he : F32.Encl (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1)) c h := by
      refine ⟨.inr ⟨fp, hlt.le⟩, .inl hc, fun z hz hlo hhi => ?_⟩
      rcases hlo with hlo | ⟨-, hlo⟩
      · exact ninf_ne_of_fin fp hlo
      exact absurd (pz z hz (.inl hc)) (not_le.2 hlo)
    refine F32.enclX_of he (F32.encl_ne he (.inr ⟨fp, hlt⟩) (.inl hc)) (fun _ _ e => ?_)
      (fun hn => absurd hn (not_lt.2 hh0.le))
    rw [hmax, vmax] at e
    norm_num at e

set_option maxRecDepth 8000 in
/-- The kernel at two zeros: `[+0, +0]`. -/
private theorem inKer_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hx0 : F32.val x = 0)
    (hy0 : F32.val y = 0) : inKer x y = (zero32, zero32, ()) := by
  unfold inKer X64
  rw [abs_zero_word hx hx0, abs_zero_word hy hy0]
  decide

/-! ## The whole function -/

/-- `hypotf_in`. -/
def hypotfIn (x y : Binary32) : Binary32 × Binary32 :=
  ((hShellI inKer x y).1, (hShellI inKer x y).2.1)

/-- **`hypotf_in` encloses `hypot`.** -/
theorem hypotfIn_spec : HypotSpec32In hypotfIn := by
  have zero_ends : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → F32.val x = 0 → F32.val y = 0 →
      (inKer x y).1 = zero32 ∧ (inKer x y).2.1 = zero32 := fun x y hx hy hx0 hy0 => by
    rw [inKer_zero hx hy hx0 hy0]; exact ⟨rfl, rfl⟩
  refine ⟨fun x y hx hy => ?_, ?_, ?_⟩
  · simp only [hypotfIn, (hShellI_ends inKer x y).1, (hShellI_ends inKer x y).2, hShell_fin _ hx hy]
    by_cases h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2
    · exact ik_enclX hx hy h0
    · have hx0 : F32.val x = 0 := by nlinarith only [h0, sq_nonneg (F32.val x), sq_nonneg (F32.val y)]
      have hy0 : F32.val y = 0 := by nlinarith only [h0, sq_nonneg (F32.val x), sq_nonneg (F32.val y)]
      obtain ⟨z1, z2⟩ := zero_ends x y hx hy hx0 hy0
      rw [z1, z2, Mathri.Hypot.norm, hx0, hy0]
      have h' : ExecFloat.Binary.toRat? (zero32 : Binary32) = some 0 := by decide +kernel
      have hz := ExecFloat.Binary.toReal_of_toRat?_eq_some h'
      have fz : F32.Fin32 (zero32 : Binary32) := by decide
      have vz : F32.val (zero32 : Binary32) = Real.sqrt (0 ^ 2 + 0 ^ 2) := by
        norm_num; simpa using hz
      rw [← vz]; exact F32.enclX_self fz
  · have := hShell_ends (kerF := fun x y => (inKer x y).1) fun x y hx hy hx0 hy0 =>
      (zero_ends x y hx hy hx0 hy0).1
    simpa only [hypotfIn, (hShellI_ends inKer _ _).1] using this
  · have := hShell_ends (kerF := fun x y => (inKer x y).2.1) fun x y hx hy hx0 hy0 =>
      (zero_ends x y hx hy hx0 hy0).2
    simpa only [hypotfIn, (hShellI_ends inKer _ _).2] using this

end Mathri.Hypot.F32
