/-
`log(X + T)` in the caller's rounding mode, for a double-double argument and without a division: the kernel
of `Mathri.Log.F64.CR.FastDD`, every operation rounding in the mode `m`. With `X = 2^k·z`, `v = z·R - 1`,
`s` and `lo` as in `Mathri.Log.F64.AnyMode.CrFn`:

    d = T·(2^-k·R)                  ≈ (T/X)·(1 + v)
    a = lo + fma(-v, d, d)          ≈ lo + (T/X)·(1 - v²)

`lcrDD_front`: for `|T|` up to `6.5·2^-53·X` and `X + T` within `2^-98·Z` of `Z`, `v`, `s` and `a` are what
`Mathri.Log.lcrEnd_gen` asks for `log Z`, with `(T/X)·v²` as a part of the polynomial's error.
-/
module

public import Mathri.Log.F64.AnyMode.CrSpec
public import Mathri.Log.F64.CR.FastDD
import Mathri.Log1p.F64.AnyMode.Spec
import Mathri.Real.Log2
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `d`, in the mode `m`. -/
noncomputable def lcrDD (m : Mode) (P : LFWords) (X T : Binary64) : Binary64 :=
  ExecFloat.Binary.mul T (ExecFloat.Binary.mul (lfSc X) (l64Tab P.R (lfI X)) m) m

/-- `a`, in the mode `m`. -/
noncomputable def lcrDA (m : Mode) (P : LFWords) (X T : Binary64) : Binary64 :=
  ExecFloat.Binary.add (lcrLo m P X)
    (ExecFloat.Binary.fma (-(lcrV m P X)) (lcrDD m P X T) (lcrDD m P X T) m) m

/-- The front on `[X, T]`, `fin` on `[a, t, s, v, …]`. -/
def lcrDDIR (P : LFWords) {Γ : List Ty} {t : Ty} (fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: .f64 :: Γ) t :=
  lfFrontIR P
    -- d: [lo, s, kf, v, iw, kk, u, ix, X, T, …]
    (.note (.rem "\nd = (T/X)*(1 + v) without a division: log(X + T) = log(X) + d - d*v") <|
     .let_ "d" (.mul64 (v# 9) (.mul64 (.ofBits64 (.shl (.isub (.word 2047#64) (v# 5)) 52))
      (l64TabIR P.R (v# 4))))
    -- v, s, t = v, a on top of [d, lo, s, kf, v, …]
    (.let_ "v" (v# 4) (.let_ "s" (v# 3) (.let_ "t" (v# 1)
      (.let_ "a" (.add64 (v# 4) (.fma64 (.neg64 (v# 2)) (v# 3) (v# 3))) fin)))))

theorem lcrDDIR_evalM (P : LFWords) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: Γ) t)
    (X T : Binary64) (ρ : Env Γ) :
    (lcrDDIR P fin).evalM m pool (.cons X (.cons T ρ)) = fin.evalM m pool
      (.cons (lcrDA m P X T) (.cons (lcrV m P X) (.cons (lcrS m P X) (.cons (lcrV m P X)
        (.cons (lcrDD m P X T) (.cons (lcrLo m P X) (.cons (lcrS m P X) (.cons (cvt64M m (lfK X))
          (.cons (lcrV m P X) (.cons (lfI X) (.cons (lfK X)
            (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd)
              (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)) (.cons X
                (.cons T ρ))))))))))))))) := by
  unfold lcrDDIR
  rw [lcrFront_evalM]
  simp only [l64TabIR, Exp.evalM, Env.get]
  rfl

/-! ## `d` -/

/-- The scale: `2^-k` up to `k = 1020`, and finite up to `1023`. -/
private theorem sc_spec {X : Binary64} {k : ℤ} (hk : (lfK X).toNat = k + 1024) (h1 : -1022 ≤ k)
    (h2 : k ≤ 1023) : Fin64 (lfSc X) ∧ 0 ≤ val (lfSc X) ∧ val (lfSc X) ≤ 2 ^ (1022 : ℤ) ∧
      (k ≤ 1020 → val (lfSc X) = 2 ^ (-k)) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (lfK X).toNat = q := ⟨_, rfl⟩
  have hw : ((2047#64 - lfK X) <<< 52).toNat = (2047 - q) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hq]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]
    omega
  unfold lfSc
  rw [hw]
  rcases Nat.eq_zero_or_pos (2047 - q) with h0 | h0
  · obtain ⟨f, v⟩ := of_decodes (w := 0 * 2 ^ 52) (q := 0) (by decide +kernel)
    rw [Rat.cast_zero] at v
    rw [h0]
    refine ⟨f, v.ge, v.le.trans (two_zpow_pos _).le, fun h => ?_⟩
    omega
  · obtain ⟨f, v⟩ := lf_word_fin (a := (2047 - q) * 2 ^ 52) (by omega) (by omega)
    rw [lf_wordAbs_exp, show ((2047 - q : ℕ) : ℤ) - 1023 = -k by omega] at v
    exact ⟨f, v ▸ (two_zpow_pos _).le, v ▸ zpow_le_zpow_right₀ (by norm_num) (by omega), fun _ => v⟩

/-- **`d`**: `T/X·(1 + v)`, rounded. -/
private theorem dd_spec (m : Mode) {P : LFWords} {X T : Binary64} {k : ℤ} {r : ℝ}
    (h : LFRed P 1 X k r) (hX0 : 0 < val X)
    (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)) (fT : Fin64 T)
    (hδ : |val T / val X| ≤ 1 / 2 ^ 50) :
    Fin64 (lcrDD m P X T) ∧ RndM (val (lcrDD m P X T)) (val T / val X * (1 + val (lfV P X))) := by
  have hr0 := h.hr0
  have hv := h.hv
  have kb : ∀ n : ℤ, val X ≤ 2 ^ n → k ≤ n := fun n hn => by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-k) ≤ 2 ^ (-(n + 1)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul hn h1 (two_zpow_pos _).le (two_zpow_pos _).le
    rw [← zpow_add₀ (by norm_num), show n + -(n + 1) = -1 by ring,
      show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h2
    linarith only [h2, h.hz.1]
  have hk : k ≤ 1023 := by
    rcases hX1 with h1 | ⟨-, h1⟩
    · exact (kb _ h1).trans (by norm_num)
    · exact kb _ h1
  obtain ⟨fs, s0, s1, sv⟩ := sc_spec h.hk h.hk1 hk
  have hsr : |val (lfSc X) * val (l64Tab P.R (lfI X))| ≤ 2 ^ (1023 : ℤ) := by
    rw [h.vR, abs_of_nonneg (mul_nonneg s0 hr0.le), show (1023 : ℤ) = 1022 + 1 by norm_num,
      zpow_add_one₀ (by norm_num)]
    exact mul_le_mul s1 (h.hr1.trans (by norm_num)) hr0.le (two_zpow_pos _).le
  obtain ⟨fsr, vsr⟩ := mulM_spec m fs h.fR hsr
  have h1v : |1 + val (lfV P X)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hv).1, (abs_le.1 hv).2]
  rcases hX1 with h1 | ⟨hT0, -⟩
  · -- `sc·R`, exact
    have hr7 : 7 / 10 ≤ r := by
      have h1 := mul_le_mul_of_nonneg_right h.hz.2 hr0.le
      rw [h.hX] at h1; linarith only [h1, (abs_le.1 hv).1]
    rw [sv (kb _ h1), h.vR, roundAtM_of_onGrid m (by
      obtain ⟨n, e, hm, hmb, -⟩ := (h.vR ▸ onGrid_val h.fR : OnGrid r)
      have he : -53 ≤ e := by
        by_contra hc
        have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 : |(n : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hmb.le
        have h3 := mul_le_mul h2 h1 (two_zpow_pos _).le (by norm_num)
        rw [← abs_of_pos (two_zpow_pos e), ← abs_mul, ← hm, abs_of_pos hr0] at h3
        rw [show (2 : ℝ) ^ 53 * 2 ^ (-54 : ℤ) = 1 / 2 by norm_num] at h3
        linarith only [hr7, h3]
      have := kb _ h1
      refine ⟨n, -k + e, ?_, hmb, by omega⟩
      rw [hm, zpow_add₀ (by norm_num)]; ring)] at vsr
    have hD : val T * (2 ^ (-k) * r) = val T / val X * (1 + val (lfV P X)) := by
      rw [← h.hX]; field_simp
    obtain ⟨fd, rd⟩ := lcr_mul m fT fsr (by
      rw [vsr, hD, abs_mul]
      have := mul_le_mul hδ h1v (abs_nonneg _) (by norm_num)
      exact this.trans (by norm_num))
    rw [vsr, hD] at rd
    exact ⟨fd, rd⟩
  · obtain ⟨fd, rd⟩ := lcr_mul m fT fsr (by rw [hT0, zero_mul, abs_zero]; norm_num)
    rw [hT0, zero_mul] at rd
    refine ⟨fd, ?_⟩
    rw [hT0, zero_div, zero_mul]
    exact rd

/-! ## The front -/

/-- `a` and the sum, on real numbers, for the error `E` of the front of `X` alone. -/
private theorem dd_real {st v lo d d1 a δ lX lZ G E : ℝ} (hv : |v| ≤ 23 / 4000)
    (hδ : |δ| ≤ 13 / 2 / 2 ^ 53)
    (hd : RndM d (δ * (1 + v))) (hd1 : RndM d1 (-v * d + d)) (ha : RndM a (lo + d1))
    (hlo : |lo| ≤ |st| / 2 ^ 24) (hX : |st + lo + G - lX| ≤ E)
    (hZ : |lX + Real.log (1 + δ) - lZ| ≤ 51 / 50 / 2 ^ 98) :
    |a| ≤ |st| / 2 ^ 23 + 86 / 100 / 2 ^ 50 ∧
      |st + a + (G + δ * (v * v)) - lZ| ≤ E + |st| / 2 ^ 76 + 137 / 100 / 2 ^ 98 := by
  have hv1 : |1 + v| ≤ 101 / 100 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hv).1, (abs_le.1 hv).2]
  have hv2 : |1 - v| ≤ 101 / 100 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hv).1, (abs_le.1 hv).2]
  have b0 : |δ * (1 + v)| ≤ 66 / 10 / 2 ^ 53 := by
    rw [abs_mul]
    have := mul_le_mul hδ hv1 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨e1, b1⟩ := hd.abs_le b0
  have b2 : |-v * d + d| ≤ 67 / 10 / 2 ^ 53 := by
    rw [show -v * d + d = d * (1 - v) by ring, abs_mul]
    have := mul_le_mul b1 hv2 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨e2, b3⟩ := hd1.abs_le b2
  have c1 : |d1 - δ * (1 - v * v)| ≤ 14 / 2 ^ 105 := by
    have e : d1 - δ * (1 - v * v) = (d1 - (-v * d + d)) + (d - δ * (1 + v)) * (1 - v) := by ring
    rw [e]
    have a1 := abs_add_le (d1 - (-v * d + d)) ((d - δ * (1 + v)) * (1 - v))
    rw [abs_mul] at a1
    have a2 := mul_le_mul e1 hv2 (abs_nonneg _) (by norm_num)
    linarith only [a1, a2, e2]
  have b4 : |lo + d1| ≤ |st| / 2 ^ 24 + 68 / 10 / 2 ^ 53 := by
    have := abs_add_le lo d1; linarith only [this, hlo, b3]
  obtain ⟨e3, b5⟩ := ha.abs_le b4
  have hst := abs_nonneg st
  have c2 : |Real.log (1 + δ) - δ| ≤ 44 / 2 ^ 106 := by
    have h1 := Mathri.Log1p.AnyMode.log_near (hδ.trans (by norm_num))
    have h2 := mul_le_mul hδ hδ (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h2
    linarith only [h1, h2]
  refine ⟨by linarith only [b5, hst], ?_⟩
  have e : st + a + (G + δ * (v * v)) - lZ = (st + lo + G - lX) + (a - (lo + d1)) +
      (d1 - δ * (1 - v * v)) - (Real.log (1 + δ) - δ) + (lX + Real.log (1 + δ) - lZ) := by ring
  rw [e]
  have a1 := abs_add_le ((st + lo + G - lX) + (a - (lo + d1)) +
      (d1 - δ * (1 - v * v)) - (Real.log (1 + δ) - δ)) (lX + Real.log (1 + δ) - lZ)
  have a2 := abs_sub ((st + lo + G - lX) + (a - (lo + d1)) +
      (d1 - δ * (1 - v * v))) (Real.log (1 + δ) - δ)
  have a3 := abs_add_le ((st + lo + G - lX) + (a - (lo + d1))) (d1 - δ * (1 - v * v))
  have a4 := abs_add_le (st + lo + G - lX) (a - (lo + d1))
  linarith only [a1, a2, a3, a4, hX, e3, c1, c2, hZ]

/-- **The front**: what `lcrEnd_gen` asks of `v`, `s` and `a`, for `log Z`. -/
theorem lcrDD_front (m : Mode) {P : LFWords} (hP : LFAll P 1) {X T : Binary64} {Z : ℝ}
    (fX : Fin64 X) (fT : Fin64 T) (h0 : 1 / 2 ^ 60 ≤ val X)
    (h1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ))
    (hT : |val T| ≤ 13 / 2 / 2 ^ 53 * val X) (hZ0 : 0 < Z) (hZ : |val X + val T - Z| ≤ Z / 2 ^ 98)
    (hY : 1 / 2 ^ 27 ≤ |Real.log Z|) :
    LCRPre (lcrV m P X) (lcrS m P X) (lcrV m P X) (lcrDA m P X T) ∧
      (∃ δ : ℝ, |δ| ≤ 13 / 2 / 2 ^ 53 ∧
        |val (lcrS m P X) + val (lcrV m P X) + val (lcrDA m P X T) +
          (lfG 1 (val (lcrV m P X)) + δ * (val (lcrV m P X) * val (lcrV m P X))) - Real.log Z| ≤
          |val (lcrS m P X) + val (lcrV m P X)| / 2 ^ 70 +
            |val (lcrS m P X) + val (lcrV m P X)| / 2 ^ 75) ∧
      val (lcrV m P X) * val (lcrV m P X) ≤ |val (lcrS m P X) + val (lcrV m P X)| / 48 := by
  have hX0 : 0 < val X := lt_of_lt_of_le (by norm_num) h0
  have hn : 2 ^ (-1022 : ℤ) ≤ val X := by
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -60)
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at h2
    exact h2.trans h0
  -- `δ` and `log Z`
  set δ := val T / val X with hδd
  have hδ : |δ| ≤ 13 / 2 / 2 ^ 53 := by
    rw [hδd, abs_div, abs_of_pos hX0, div_le_iff₀ hX0]; exact hT
  have hδ1 : 0 < 1 + δ := by
    linarith only [(abs_le.1 hδ).1, show (13 : ℝ) / 2 / 2 ^ 53 ≤ 1 / 2 by norm_num]
  have hXT : Real.log (val X + val T) = Real.log (val X) + Real.log (1 + δ) := by
    rw [← Real.log_mul hX0.ne' hδ1.ne']; congr 1; rw [hδd]; field_simp
  have hlZ : |Real.log (val X) + Real.log (1 + δ) - Real.log Z| ≤ 51 / 50 / 2 ^ 98 := by
    rw [← hXT]
    obtain ⟨z1, z2⟩ := abs_le.1 hZ
    have hp : 0 < val X + val T := by linarith only [z1, hZ0]
    rw [← Real.log_div hp.ne' hZ0.ne']
    obtain ⟨lo, hi⟩ := Mathri.Real.log_bounds (div_pos hp hZ0)
    have e1 : (val X + val T) / Z ≤ 1 + 1 / 2 ^ 98 := by
      rw [div_le_iff₀ hZ0]; linarith only [z2]
    have e2 : 1 / ((val X + val T) / Z) ≤ 1 + 51 / 50 / 2 ^ 98 := by
      rw [one_div_div, div_le_iff₀ hp]; linarith only [z1, hZ0]
    rw [abs_le]; constructor <;> linarith only [lo, hi, e1, e2]
  have hl1 : |Real.log (1 + δ)| ≤ 1 / 2 ^ 50 := by
    have h1 := Mathri.Log1p.AnyMode.log_near (hδ.trans (by norm_num))
    have h2 := mul_le_mul hδ hδ (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h2
    have := abs_sub_abs_le_abs_sub (Real.log (1 + δ)) δ
    linarith only [h1, h2, this, hδ]
  have hlX : 999 / 1000 / 2 ^ 27 ≤ |Real.log (val X)| := by
    have e : Real.log Z = Real.log (val X) + Real.log (1 + δ) -
        (Real.log (val X) + Real.log (1 + δ) - Real.log Z) := by ring
    have a1 := abs_sub (Real.log (val X) + Real.log (1 + δ))
      (Real.log (val X) + Real.log (1 + δ) - Real.log Z)
    rw [← e] at a1
    have a2 := abs_add_le (Real.log (val X)) (Real.log (1 + δ))
    linarith only [a1, a2, hY, hlZ, hl1]
  have hne : val X ≠ 1 := by
    intro h; rw [h, Real.log_one, abs_zero] at hlX; norm_num at hlX
  -- the front of `X`
  obtain ⟨F, key, hlo⟩ := lcrLn_front m hP fX hn hne
  obtain ⟨⟨_, _, _, _, _, _, hI⟩, -⟩ := hP
  obtain ⟨k, r, h⟩ := lfRed_spec hI fX hn
  obtain ⟨-, vv, -, vs, -, hlov⟩ := lcr_vals m h
  obtain ⟨fd, rd⟩ := dd_spec m h hX0 h1 fT (hδ.trans (by norm_num))
  rw [← hδd, ← vv] at rd
  have hv := F.hv
  set v := val (lcrV m P X) with hvd
  set st := val (lcrS m P X) + v with hst
  have hst0 := abs_nonneg st
  have hGv : |lfG 1 v| ≤ |st| / 16 := by
    have n := Mathri.Log1p.AnyMode.log_near (hv.trans (by norm_num))
    have e : lfG 1 v = Real.log (1 + v) - v := by rw [lfG, div_one]
    have hvM := F.hvM
    rw [← hvd, ← hst] at hvM
    rw [e]; linarith only [n, hvM, hst0]
  have hstlo : 93 / 100 / 2 ^ 27 ≤ |st| := by
    have a1 := abs_sub_abs_le_abs_sub (Real.log (val X)) (st + val (lcrLo m P X) + lfG 1 v)
    rw [abs_sub_comm] at a1
    have a2 := abs_add_le (st + val (lcrLo m P X)) (lfG 1 v)
    have a3 := abs_add_le st (val (lcrLo m P X))
    linarith only [a1, a2, a3, key, hlo, hGv, hlX, hst0]
  -- the two cases
  obtain ⟨E, hE, hE2, hw⟩ : ∃ E, |st + val (lcrLo m P X) + lfG 1 v - Real.log (val X)| ≤ E ∧
      E + 137 / 100 / 2 ^ 98 ≤ |st| / 2 ^ 70 + |st| / 2 ^ 76 ∧ v * v ≤ |st| / 48 := by
    rcases h.hs with ⟨s0, l0, hk, -⟩ | ⟨s1, -⟩
    · refine ⟨1 / 2 ^ 197, ?_, by linarith only [hstlo], ?_⟩
      · rw [s0, l0, abs_zero, zero_div, zero_add, sub_zero] at hlov
        rw [h.hlog, hk, ← vv, zero_add, hst, vs, s0, zero_add, lfG, div_one,
          show v + val (lcrLo m P X) + (Real.log (1 + v) - v) - Real.log (1 + v) =
            val (lcrLo m P X) by ring]
        exact hlov
      · rw [hst, vs, s0, zero_add, ← abs_mul_abs_self]
        have := mul_le_mul_of_nonneg_right hv (abs_nonneg v)
        linarith only [this, abs_nonneg v]
    · rw [mul_one, ← vs] at s1
      have hs2 : 195 / 100000 ≤ |st| := by
        have := abs_sub_abs_le_abs_sub (val (lcrS m P X)) (-v)
        rw [abs_neg, sub_neg_eq_add, ← hst] at this
        linarith only [this, s1, hv]
      refine ⟨_, key, by linarith only [hs2], ?_⟩
      rw [← abs_mul_abs_self]
      have := mul_le_mul hv hv (abs_nonneg _) (by norm_num)
      linarith only [this, hs2]
  -- `d1` and `a`
  have hstb : |st| ≤ 1101 := by
    have := abs_add_le (val (lcrS m P X)) v
    linarith only [this, F.hsb, F.htb]
  have hδv : |δ * (1 + v)| ≤ 1 / 2 := by
    rw [abs_mul]
    have h1v : |1 + v| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [(abs_le.1 hv).1, (abs_le.1 hv).2]
    have := mul_le_mul hδ h1v (abs_nonneg _) (by norm_num); linarith only [this]
  have bd : |val (lcrDD m P X T)| ≤ 1 := by
    have := (rd.abs_le hδv).2; linarith only [this]
  have fnv := neg_fin F.fv
  obtain ⟨f1, r1⟩ := lcr_fma m fnv fd fd (A := 1) (by rw [val_neg F.fv, abs_neg, ← hvd]; linarith only [hv])
    bd bd (by norm_num)
  rw [val_neg F.fv, ← hvd] at r1
  have b1 := (r1.abs_le (X := 2) (by
    have a1 := abs_add_le (-v * val (lcrDD m P X T)) (val (lcrDD m P X T))
    rw [abs_mul, abs_neg] at a1
    have := mul_le_mul hv bd (abs_nonneg _) (by norm_num)
    linarith only [a1, this, bd])).2
  obtain ⟨fa, ra⟩ := lcr_add m F.fa f1 (by
    have := abs_add_le (val (lcrLo m P X))
      (val (ExecFloat.Binary.fma (-(lcrV m P X)) (lcrDD m P X T) (lcrDD m P X T) m))
    linarith only [this, b1, hlo, hstb])
  obtain ⟨g1, g2⟩ := dd_real hv hδ rd r1 ra hlo hE hlZ
  refine ⟨⟨F.fv, F.fs, F.fv, fa, hv, F.hsg, F.hsb, F.htb, F.hts, F.hM0, F.hvM, ?_⟩, ⟨δ, hδ, ?_⟩, hw⟩
  · rw [← hst]
    refine (show |val (lcrDA m P X T)| ≤ _ from g1).trans ?_
    linarith only [hstlo, hst0]
  · refine (show |st + val (lcrDA m P X T) + _ - _| ≤ _ from g2).trans ?_
    linarith only [hE2, hst0]

end Mathri.Log
