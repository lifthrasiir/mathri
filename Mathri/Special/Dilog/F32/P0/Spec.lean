/-
The binary32 `dilog` on a binary64 `log` within an ulp (`Mathri.Special.Dilog.F32.P0.Fn`) is faithful
(`dilogFn_spec`): the error of each range of `x` against the size of `Li₂(x)` there. Around the zero
`12.595…` no binary32 number brings `|Li₂|` below `2^-24` (`dilog_zero_far`), and the error is below
half an ulp of that.
-/
module

public import Mathri.Special.Dilog.F32.P0.Fn
public import Mathri.Special.Dilog.Spec
public import Mathri.Log.Spec
import Mathri.Special.Dilog.Bounds
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.InShellSpec
import Mathri.F32.EFT
import Mathri.Real.PiBounds
import Mathri.Pi.F32.Spec
import Mathri.Sin.F32.CR.Faithful
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Dilog

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `log` within an ulp, in the form of `LogOK`. -/
private theorem logOK {g : Binary64 → Binary64} (h : Log.LogSpec64 g 0) : LogOK g := by
  intro p hp hp0
  obtain ⟨a, b⟩ := h.1 p hp hp0
  refine ⟨a, b.trans ?_⟩
  have h1 := halfUlp_le (Real.log (val p))
  have h2 : ulp (Real.log (val p)) = 2 * Model.halfUlpAt fmt (Real.log (val p)) := by
    unfold ulp Model.halfUlpAt; ring
  have h3 := η_le
  rw [u_eq] at h1
  rw [zpow_zero, one_mul, h2]
  generalize η = e at h1 h3
  norm_num at h1 h3 ⊢
  linarith only [h1, h3]

private theorem pi_sq20 : |Real.pi ^ 2 - 98696044010893586188344910 / 10 ^ 25| ≤ 1 / 10 ^ 23 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  simp only [Mathri.Real.piLo, Mathri.Real.piHi] at h1 h2
  push_cast at h1 h2
  have a1 : (31415926535897932384626433 / 10 ^ 25 : ℝ) < Real.pi := lt_trans (by norm_num) h1
  have a2 : Real.pi < 31415926535897932384626434 / 10 ^ 25 := lt_trans h2 (by norm_num)
  have b1 := mul_lt_mul'' a1 a1 (by norm_num) (by norm_num)
  have b2 := mul_lt_mul'' a2 a2 Real.pi_pos.le Real.pi_pos.le
  rw [sq, abs_le]
  norm_num at b1 b2 ⊢
  constructor <;> linarith only [b1, b2]

/-! ## The constants -/

private def kTab : List (ℕ × ℚ) :=
  [(0x3ff0000000000000, 1),
   (0xbff0000000000000, -1),
   (0x4000000000000000, 2),
   (0xc000000000000000, -2),
   (0x3fe0000000000000, 1 / 2),
   (0xbfe0000000000000, -(1 / 2)),
   (0, 0),
   (wC6, 7408124450506707 / 2 ^ 52),
   (0xbffa51a6625307d3, -(7408124450506707 / 2 ^ 52)),
   (wC3, 7408124450506707 / 2 ^ 51)]

private theorem kTab_ok : kTab.all (fun p => decodes p.1 p.2) = true := by decide +kernel

private theorem kOK (p : ℕ × ℚ) (h : p ∈ kTab) : decodes p.1 p.2 = true :=
  List.all_eq_true.1 kTab_ok p h

private theorem k1 : Fin64 (k64 0x3ff0000000000000) ∧ val (k64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1)
    (kOK (0x3ff0000000000000, 1) (by simp [kTab]))
  simpa using this
private theorem kn1 : Fin64 (k64 0xbff0000000000000) ∧ val (k64 0xbff0000000000000) = -1 := by
  have := of_decodes (w := 0xbff0000000000000) (q := -1)
    (kOK (0xbff0000000000000, -1) (by simp [kTab]))
  simpa using this
private theorem k2 : Fin64 (k64 0x4000000000000000) ∧ val (k64 0x4000000000000000) = 2 := by
  have := of_decodes (w := 0x4000000000000000) (q := 2)
    (kOK (0x4000000000000000, 2) (by simp [kTab]))
  simpa using this
private theorem kn2 : Fin64 (k64 0xc000000000000000) ∧ val (k64 0xc000000000000000) = -2 := by
  have := of_decodes (w := 0xc000000000000000) (q := -2)
    (kOK (0xc000000000000000, -2) (by simp [kTab]))
  simpa using this
private theorem kh : Fin64 (k64 0x3fe0000000000000) ∧ val (k64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2)
    (kOK (0x3fe0000000000000, 1 / 2) (by simp [kTab]))
  simpa using this
private theorem knh : Fin64 (k64 0xbfe0000000000000) ∧ val (k64 0xbfe0000000000000) = -(1 / 2) := by
  have := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2))
    (kOK (0xbfe0000000000000, -(1 / 2)) (by simp [kTab]))
  simpa using this
private theorem k0 : Fin64 (k64 0) ∧ val (k64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0)
    (kOK (0, 0) (by simp [kTab]))
  simpa using this

private theorem kc6 : Fin64 (k64 wC6) ∧ |val (k64 wC6) - Real.pi ^ 2 / 6| ≤ 6 / 10 / 2 ^ 53 := by
  obtain ⟨a, b⟩ := of_decodes (w := wC6) (q := 7408124450506707 / 2 ^ 52)
    (kOK (wC6, 7408124450506707 / 2 ^ 52) (by simp [kTab]))
  refine ⟨a, ?_⟩
  have := abs_le.1 pi_sq20
  rw [b]; push_cast; rw [abs_le]
  norm_num at this ⊢
  constructor <;> linarith only [this.1, this.2]
private theorem knc6 : Fin64 (k64 0xbffa51a6625307d3) ∧
    |val (k64 0xbffa51a6625307d3) - -(Real.pi ^ 2 / 6)| ≤ 6 / 10 / 2 ^ 53 := by
  obtain ⟨a, b⟩ := of_decodes (w := 0xbffa51a6625307d3) (q := -(7408124450506707 / 2 ^ 52))
    (kOK (0xbffa51a6625307d3, -(7408124450506707 / 2 ^ 52)) (by simp [kTab]))
  refine ⟨a, ?_⟩
  have := abs_le.1 pi_sq20
  rw [b]; push_cast; rw [abs_le]
  norm_num at this ⊢
  constructor <;> linarith only [this.1, this.2]
private theorem kc3 : Fin64 (k64 wC3) ∧ |val (k64 wC3) - Real.pi ^ 2 / 3| ≤ 6 / 10 / 2 ^ 53 := by
  obtain ⟨a, b⟩ := of_decodes (w := wC3) (q := 7408124450506707 / 2 ^ 51)
    (kOK (wC3, 7408124450506707 / 2 ^ 51) (by simp [kTab]))
  refine ⟨a, ?_⟩
  have := abs_le.1 pi_sq20
  rw [b]; push_cast; rw [abs_le]
  norm_num at this ⊢
  constructor <;> linarith only [this.1, this.2]

private theorem c6_bounds : 16449 / 10000 ≤ Real.pi ^ 2 / 6 ∧ Real.pi ^ 2 / 6 ≤ 1645 / 1000 := by
  obtain ⟨a, b⟩ := pi_sq_bounds
  norm_num at a b ⊢; constructor <;> linarith only [a, b]

/-! ## From binary64 to binary32 -/

/-- The promise at one value. -/
def Cl (y : Binary32) (v : ℝ) : Prop := F32.Fin32 y ∧ |F32.val y - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v

private theorem close_half {y : Binary64} (hy : Fin64 y) {v : ℝ} (hv : |v| ≤ 2 ^ 100)
    (h : |val y - v| ≤ F32.ulp v / 2) (h1 : |val y - v| ≤ 2 ^ 100) : Cl (rndF y) v := by
  have h2 : |val y| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val y) v
    refine le_trans (show |val y| ≤ 2 ^ 101 by norm_num at hv h1 ⊢; linarith only [this, hv, h1]) ?_
    norm_num
  obtain ⟨a, b⟩ := rnd_spec hy h2
  refine ⟨a, ?_⟩
  rw [zpow_zero, one_mul, b]
  exact F32.faithful h

private theorem close_rel {y : Binary64} (hy : Fin64 y) {v : ℝ} (hv : |v| ≤ 2 ^ 100)
    (h : |val y - v| ≤ 1 / 2 ^ 25 * |v|) : Cl (rndF y) v := by
  refine close_half hy hv (h.trans ?_) (h.trans ?_)
  · have := F32.half_ulp_rel v
    rwa [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at this
  · norm_num at hv ⊢; linarith only [hv, abs_nonneg v]

/-- `core` where `|Li₂(x)|` is not small. -/
private theorem core_close {g : Binary64 → Binary64} (hg : LogOK g) {c n d p q h s : Binary64}
    (hc : Fin64 c) (hn : Fin64 n) (hd : Fin64 d) (hp : Fin64 p) (hq : Fin64 q) (hh : Fin64 h)
    (hs : Fin64 s) {C z L K v : ℝ} (hC : |val c - C| ≤ 6 / 10 / 2 ^ 53) (hC1 : |C| ≤ 4)
    (hd0 : val d ≠ 0) (hz : val n / val d = z) (hzr : |z| ≤ 1 / 2)
    (hs1 : |val s| = 1) (hp0 : 0 < val p) (hq0 : 0 < val q) (hh1 : |val h| ≤ 1 / 2)
    (hL : Real.log (val p) = L) (hK : Real.log (val q) = K) (hL1 : |L| ≤ 100) (hK1 : |K| ≤ 100)
    (hv : v = C + L * (val h * L - K) + val s * dilog z) (h1 : 1 / 4 ≤ |v|) (h2 : |z| ≤ 2 * |v|)
    (h3 : |L| * (1 / 2 * |L| + |K|) ≤ 100 * |v|) : Cl (rndF (core g c n d p q h s)) v := by
  obtain ⟨a, b⟩ := core_spec hg hc hn hd hp hq hh hs hC hC1 hd0 hz (r := 51 / 100)
    (hzr.trans (by norm_num)) le_rfl hs1 hp0 hq0 hh1 hL hK hL1 hK1 (by norm_num)
  rw [← hv] at b
  have hT : (51 / 100 : ℝ) ^ 30 / (1 - 51 / 100) ≤ 35 / 10 ^ 10 := by norm_num
  have hT' := mul_le_mul_of_nonneg_right hT (show 0 ≤ 101 / 100 * |z| + 1 / 2 ^ 190 by positivity)
  have hD := dilog_abs_le (hzr.trans (by norm_num))
  have hA0 := abs_nonneg L
  have hAb : |L| * (1 / 2 * |L| + |K|) ≤ 15000 :=
    (mul_le_mul hL1 (by linarith only [hL1, hK1] : _ ≤ (150 : ℝ)) (by positivity)
      (by norm_num)).trans (by norm_num)
  have hM : |L * (val h * L - K)| ≤ |L| * (1 / 2 * |L| + |K|) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hA0
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right hh1 hA0]
  have t1 := abs_add_le C (L * (val h * L - K))
  have t2 := abs_add_le (C + L * (val h * L - K)) (val s * dilog z)
  rw [← hv, abs_mul (val s), hs1, one_mul] at t2
  refine close_rel a ?_ (b.trans ?_)
  · norm_num [-abs_mul]
    linarith only [t1, t2, hM, hAb, hC1, hD, hzr]
  · refine (add_le_add le_rfl hT').trans ?_
    norm_num [-abs_mul]
    linarith only [t1, hM, h1, h2, h3, hC1, abs_nonneg z]

/-! ## The ranges -/

private theorem one_sub_grid {x : Binary32} (hx : F32.Fin32 x) (h1 : 1 / 2 ≤ |F32.val x|)
    (h2 : |F32.val x| ≤ 2) : ∃ n : ℤ, 1 - F32.val x = n * 2 ^ (-24 : ℤ) ∧ |n| < 2 ^ 53 := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-1) (by norm_num; linarith only [h1])
  refine ⟨2 ^ 24 - n, ?_, ?_⟩
  · rw [hn]; push_cast; norm_num; ring
  · have h3 : |(n : ℝ)| ≤ 2 ^ 25 := by
      rw [hn, abs_mul] at h2
      norm_num at h2 ⊢; linarith only [h2]
    have h4 : |n| ≤ 2 ^ 25 := by exact_mod_cast h3
    have := abs_le.1 h4
    rw [abs_lt]; constructor <;> linarith only [this.1, this.2]

private theorem log_le100 {t : ℝ} (h1 : 1 ≤ t) (h2 : t < 2 ^ (128 : ℤ)) : |Real.log t| ≤ 100 := by
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  have h := Real.log_le_log (by linarith only [h1]) h2.le
  rw [Real.log_zpow] at h
  have := Real.log_two_lt_d9
  push_cast at h; linarith only [h, this]

/-- The logarithm of a small distance to `1`. -/
private theorem log_small {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 1) {n : ℤ} (hn : w = n * 2 ^ (-24 : ℤ)) :
    |Real.log w| ≤ 100 ∧ w * |Real.log w| ≤ 1 := by
  have h := Real.abs_log_mul_self_lt w h0 h1
  rw [abs_mul, abs_of_pos h0] at h
  refine ⟨?_, by linarith only [h]⟩
  have hp : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
  have hn0 : (0 : ℝ) < n := by
    rw [hn] at h0; exact pos_of_mul_pos_left h0 hp.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 hn0 : 0 < n)
  have hw : (2 : ℝ) ^ (-24 : ℤ) ≤ w := by rw [hn]; exact le_mul_of_one_le_left hp.le hn1
  have hl := Real.log_le_log hp hw
  rw [Real.log_zpow] at hl
  have := Real.log_two_lt_d9
  rw [abs_of_nonpos (Real.log_nonpos h0.le h1)]
  push_cast at hl; linarith only [hl, this]

/-- The zeros go to themselves. -/
private theorem ser_zero {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    rndF (serF (extF x)) = x := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31 := by omega
  have ex : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits (2 ^ 31) := by
    rcases this with e | e
    · left; rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
    · right; rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
  rcases ex with rfl | rfl <;> decide +kernel

private theorem hlog1 : Real.log (val (k64 0x3ff0000000000000)) = 0 := by rw [k1.2, Real.log_one]

/-- The differences with `1` are exact. -/
private theorem sub1 {x : Binary32} (hx : F32.Fin32 x) {X : Binary64} (Xf : Fin64 X) {t : ℝ}
    (ht : t = F32.val x) (Xv : val X = t) (h1 : 1 / 2 ≤ |t|) (h2 : |t| ≤ 2) :
    (Fin64 (k64 0x3ff0000000000000 - X) ∧ val (k64 0x3ff0000000000000 - X) = 1 - t) ∧
      (Fin64 (X - k64 0x3ff0000000000000) ∧ val (X - k64 0x3ff0000000000000) = t - 1) := by
  have hgr := one_sub_grid hx
  rw [← ht] at hgr
  obtain ⟨n, hn, hn1⟩ := hgr h1 h2
  have a1 : |(1 : ℝ) - t| ≤ 3 := (abs_sub _ _).trans (by norm_num; linarith only [h2])
  have f1 : Fin64 (k64 0x3ff0000000000000 - X) := sub_fin k1.1 Xf (by
    rw [k1.2, Xv]; exact a1.trans (le_trans (by norm_num) two64_le))
  have f2 : Fin64 (X - k64 0x3ff0000000000000) := sub_fin Xf k1.1 (by
    rw [k1.2, Xv, abs_sub_comm]; exact a1.trans (le_trans (by norm_num) two64_le))
  refine ⟨⟨f1, ?_⟩, ⟨f2, ?_⟩⟩
  · rw [sub_exact f1 (by rw [k1.2, Xv, hn]; exact onGrid_of_int n _ hn1 (by norm_num)), k1.2, Xv]
  · rw [sub_exact f2 (by
      rw [k1.2, Xv, show t - 1 = ((-n : ℤ) : ℝ) * 2 ^ (-24 : ℤ) by push_cast; linarith only [hn]]
      exact onGrid_of_int (-n) _ (by rwa [abs_neg]) (by norm_num)), k1.2, Xv]

/-- `t < -2` -/
private theorem close_lt_neg_two {g : Binary64 → Binary64} (hg : LogOK g) {x : Binary32} (hx : F32.Fin32 x)
    {X : Binary64} (Xf : Fin64 X) {t : ℝ} (ht : t = F32.val x) (Xv : val X = t)
    (h2 : t < -2) :
    Cl (rndF (core g (k64 0xbffa51a6625307d3) (k64 0x3ff0000000000000) X (-X) (k64 0x3ff0000000000000)
      (k64 0xbfe0000000000000) (k64 0xbff0000000000000))) (dilog t) := by
  have hbig := F32.abs_val_lt x hx
  rw [← ht] at hbig
  obtain ⟨c61, c62⟩ := c6_bounds
  have hz : |1 / t| ≤ 1 / 2 := by
    rw [abs_div, abs_one, abs_of_neg (by linarith only [h2] : t < 0)]
    rw [div_le_div_iff₀ (by linarith only [h2]) (by norm_num)]; linarith only [h2]
  have hl := log_le100 (t := -t) (by linarith only [h2])
    (by rw [abs_of_neg (by linarith only [h2] : t < 0)] at hbig; exact hbig)
  have hD := dilog_ge (x := 1 / t) (by have := (abs_le.1 hz).2; linarith only [this])
  have hz' := abs_le.1 hz
  have hv := dilog_inv_neg (x := t) (by linarith only [h2])
  have hsq := mul_self_nonneg (Real.log (-t))
  have hv1 : 1 + 1 / 2 * (Real.log (-t) * Real.log (-t)) ≤ |dilog t| := by
    refine le_trans ?_ (neg_le_abs _)
    rw [hv]; linarith only [hD, hz'.1, c61]
  refine core_close hg knc6.1 k1.1 Xf (neg_fin Xf) k1.1 knh.1 kn1.1 knc6.2
    (C := -(Real.pi ^ 2 / 6)) (z := 1 / t) (L := Real.log (-t)) (K := 0)
    (by rw [abs_neg, abs_of_pos (by linarith only [c61])]; linarith only [c62])
    (by rw [Xv]; linarith only [h2]) (by rw [k1.2, Xv]) hz (by rw [kn1.2]; norm_num)
    (by rw [val_neg Xf, Xv]; linarith only [h2]) (by rw [k1.2]; norm_num)
    (by rw [knh.2]; norm_num) (by rw [val_neg Xf, Xv]) hlog1 hl (by norm_num)
    (by rw [hv, knh.2, kn1.2]; ring) (by linarith only [hv1, hsq])
    (by linarith only [hv1, hsq, hz]) ?_
  rw [abs_zero, add_zero, mul_left_comm, abs_mul_abs_self]
  linarith only [hv1, hsq]

/-- `-2 ≤ t < -1` -/
private theorem close_neg_mid {g : Binary64 → Binary64} (hg : LogOK g) {x : Binary32} (hx : F32.Fin32 x)
    {X : Binary64} (Xf : Fin64 X) {t : ℝ} (ht : t = F32.val x) (Xv : val X = t)
    (h2 : ¬ t < -2) (h3 : t < -1) :
    Cl (rndF (core g (k64 0xbffa51a6625307d3) (k64 0x3ff0000000000000) (k64 0x3ff0000000000000 - X)
      (k64 0x3ff0000000000000 - X) (-X) (k64 0x3fe0000000000000) (k64 0x3ff0000000000000))) (dilog t) := by
  obtain ⟨c61, c62⟩ := c6_bounds
  have h2 := not_lt.1 h2
  obtain ⟨⟨f1, v1⟩, -⟩ := sub1 hx Xf ht Xv (by rw [abs_of_neg (by linarith only [h3])]; linarith only [h3])
    (by rw [abs_of_neg (by linarith only [h3])]; linarith only [h2])
  have hp : 0 < 1 - t := by linarith only [h3]
  have L0 := Real.log_nonneg (show 1 ≤ 1 - t by linarith only [h3])
  have L1 := Real.log_le_sub_one_of_pos hp
  have K0 := Real.log_nonneg (show 1 ≤ -t by linarith only [h3])
  have K1 := Real.log_le_sub_one_of_pos (show 0 < -t by linarith only [h3])
  have hz : |1 / (1 - t)| ≤ 1 / 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ hp (by norm_num)]; linarith only [h3]
  have hv := dilog_inv_neg (x := t) (by linarith only [h3])
  have hi : -1 ≤ 1 / t := by
    rw [le_div_iff_of_neg (by linarith only [h3])]; linarith only [h3]
  have hD := dilog_ge (x := 1 / t)
    ((one_div_neg.2 (by linarith only [h3] : t < 0)).le.trans (by norm_num))
  have hsq := mul_self_nonneg (Real.log (-t))
  have hv1 : 6 / 10 ≤ |dilog t| := by
    refine le_trans ?_ (neg_le_abs _)
    rw [hv]; linarith only [hD, hi, c61, hsq]
  refine core_close hg knc6.1 k1.1 f1 f1 (neg_fin Xf) kh.1 k1.1 knc6.2
    (C := -(Real.pi ^ 2 / 6)) (z := 1 / (1 - t)) (L := Real.log (1 - t)) (K := Real.log (-t))
    (by rw [abs_neg, abs_of_pos (by linarith only [c61])]; linarith only [c62])
    (by rw [v1]; exact hp.ne') (by rw [k1.2, v1]) hz (by rw [k1.2]; norm_num)
    (by rw [v1]; exact hp) (by rw [val_neg Xf, Xv]; linarith only [h3])
    (by rw [kh.2]; norm_num) (by rw [v1]) (by rw [val_neg Xf, Xv])
    (by rw [abs_of_nonneg L0]; linarith only [L1, h2])
    (by rw [abs_of_nonneg K0]; linarith only [K1, h2])
    (by rw [dilog_neg_mid (by linarith only [h3]), kh.2, k1.2]; ring) (by linarith only [hv1])
    (by linarith only [hv1, hz]) ?_
  rw [abs_of_nonneg L0, abs_of_nonneg K0]
  have := mul_le_mul (show Real.log (1 - t) ≤ 2 by linarith only [L1, h2])
    (show 1 / 2 * Real.log (1 - t) + Real.log (-t) ≤ 2 by linarith only [L1, K1, h2])
    (by linarith only [L0, K0]) (by norm_num)
  linarith only [this, hv1]

/-- `-1 ≤ t < -1/2` -/
private theorem close_neg_small {g : Binary64 → Binary64} (hg : LogOK g) {x : Binary32} (hx : F32.Fin32 x)
    {X : Binary64} (Xf : Fin64 X) {t : ℝ} (ht : t = F32.val x) (Xv : val X = t)
    (h1 : t < -(1 / 2)) (h3 : ¬ t < -1) :
    Cl (rndF (core g (k64 0) X (X - k64 0x3ff0000000000000) (k64 0x3ff0000000000000 - X)
      (k64 0x3ff0000000000000) (k64 0xbfe0000000000000) (k64 0xbff0000000000000))) (dilog t) := by
  have h3 := not_lt.1 h3
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩⟩ := sub1 hx Xf ht Xv (by rw [abs_of_neg (by linarith only [h1])]; linarith only [h1])
    (by rw [abs_of_neg (by linarith only [h1])]; linarith only [h3])
  have hp : 0 < 1 - t := by linarith only [h1]
  have L0 := Real.log_nonneg (show 1 ≤ 1 - t by linarith only [h1])
  have L1 := Real.log_le_sub_one_of_pos hp
  have e : t / (t - 1) = -t / (1 - t) := by
    rw [← neg_div_neg_eq]; congr 1; ring
  have z1 : 1 / 3 ≤ t / (t - 1) := by
    rw [e, div_le_div_iff₀ (by norm_num) hp]; linarith only [h1]
  have z2 : t / (t - 1) ≤ 1 / 2 := by
    rw [e, div_le_div_iff₀ hp (by norm_num)]; linarith only [h3]
  have hz : |t / (t - 1)| ≤ 1 / 2 := by
    rw [abs_of_pos (by linarith only [z1])]; exact z2
  have hD := dilog_ge (x := t / (t - 1)) (by linarith only [z2])
  have hv := dilog_landen (x := t) (by linarith only [h1])
  have hsq := mul_self_nonneg (Real.log (1 - t))
  have hv1 : 1 / 3 ≤ |dilog t| := by
    refine le_trans ?_ (neg_le_abs _)
    rw [hv]; linarith only [hD, z1, hsq]
  refine core_close hg k0.1 Xf f2 f1 k1.1 knh.1 kn1.1 (C := 0) (z := t / (t - 1))
    (L := Real.log (1 - t)) (K := 0) (by rw [k0.2]; norm_num) (by norm_num)
    (by rw [v2]; linarith only [h1]) (by rw [Xv, v2]) hz (by rw [kn1.2]; norm_num)
    (by rw [v1]; exact hp) (by rw [k1.2]; norm_num) (by rw [knh.2]; norm_num) (by rw [v1]) hlog1
    (by rw [abs_of_nonneg L0]; linarith only [L1, h3]) (by norm_num)
    (by rw [hv, knh.2, kn1.2]; ring) (by linarith only [hv1]) (by linarith only [hv1, hz]) ?_
  rw [abs_zero, add_zero, abs_of_nonneg L0]
  have := mul_le_mul (show Real.log (1 - t) ≤ 1 by linarith only [L1, h3])
    (show 1 / 2 * Real.log (1 - t) ≤ 1 by linarith only [L1, h3]) (by linarith only [L0])
    (by norm_num)
  linarith only [this, hv1]

/-- `1/2 < t < 1` -/
private theorem close_below_one {g : Binary64 → Binary64} (hg : LogOK g) {x : Binary32} (hx : F32.Fin32 x)
    {X : Binary64} (Xf : Fin64 X) {t : ℝ} (ht : t = F32.val x) (Xv : val X = t)
    (h4 : 1 / 2 < t) (h5 : t < 1) :
    Cl (rndF (core g (k64 wC6) (k64 0x3ff0000000000000 - X) (k64 0x3ff0000000000000) X
      (k64 0x3ff0000000000000 - X) (k64 0) (k64 0xbff0000000000000))) (dilog t) := by
  have hgr := one_sub_grid hx
  rw [← ht] at hgr
  obtain ⟨c61, c62⟩ := c6_bounds
  have t0 : 0 < t := by linarith only [h4]
  obtain ⟨⟨f1, v1⟩, -⟩ := sub1 hx Xf ht Xv (by rw [abs_of_pos t0]; exact h4.le)
    (by rw [abs_of_pos t0]; linarith only [h5])
  obtain ⟨n, hn, -⟩ := hgr (by rw [abs_of_pos t0]; exact h4.le) (by rw [abs_of_pos t0]; linarith only [h5])
  have hp : 0 < 1 - t := by linarith only [h5]
  obtain ⟨K1, K2⟩ := log_small hp (by linarith only [t0]) hn
  have L0 := Real.log_nonpos t0.le h5.le
  have L1 : -Real.log t ≤ 2 * (1 - t) := by
    have a := Real.one_sub_inv_le_log_of_pos t0
    have b : t⁻¹ ≤ 1 + 2 * (1 - t) := by
      rw [inv_eq_one_div, div_le_iff₀ t0]
      have := mul_nonneg (show 0 ≤ 2 * t - 1 by linarith only [h4]) hp.le
      linarith only [this]
    linarith only [a, b]
  have hv1 : 1 / 2 ≤ |dilog t| := (h4.le.trans (dilog_ge h5.le)).trans (le_abs_self _)
  have hz : |1 - t| ≤ 1 / 2 := by rw [abs_of_pos hp]; linarith only [h4]
  refine core_close hg kc6.1 f1 k1.1 Xf f1 k0.1 kn1.1 kc6.2
    (z := 1 - t) (L := Real.log t) (K := Real.log (1 - t))
    (by rw [abs_of_pos (by linarith only [c61])]; linarith only [c62])
    (by rw [k1.2]; norm_num) (by rw [k1.2, v1, div_one]) hz (by rw [kn1.2]; norm_num)
    (by rw [Xv]; exact t0) (by rw [v1]; exact hp) (by rw [k0.2]; norm_num) (by rw [Xv]) (by rw [v1])
    (by rw [abs_of_nonpos L0]; linarith only [L1, h4]) K1
    (by rw [dilog_reflect t0 h5, k0.2, kn1.2]; ring) (by linarith only [hv1])
    (by linarith only [hv1, hz]) ?_
  rw [abs_of_nonpos L0]
  have a := mul_le_mul_of_nonneg_right L1 (abs_nonneg (Real.log (1 - t)))
  have b := mul_le_mul (show -Real.log t ≤ 1 by linarith only [L1, h4])
    (show -Real.log t ≤ 1 by linarith only [L1, h4]) (by linarith only [L0]) (by norm_num)
  linarith only [a, b, K2, hv1]

/-- `1 < t < 2` -/
private theorem close_above_one {g : Binary64 → Binary64} (hg : LogOK g) {x : Binary32} (hx : F32.Fin32 x)
    {X : Binary64} (Xf : Fin64 X) {t : ℝ} (ht : t = F32.val x) (Xv : val X = t)
    (h6 : 1 < t) (h7 : t < 2) :
    Cl (rndF (core g (k64 wC6) (X - k64 0x3ff0000000000000) X X (X - k64 0x3ff0000000000000)
      (k64 0x3fe0000000000000) (k64 0x3ff0000000000000))) (dilog t) := by
  have hgr := one_sub_grid hx
  rw [← ht] at hgr
  obtain ⟨c61, c62⟩ := c6_bounds
  have t0 : 0 < t := by linarith only [h6]
  obtain ⟨-, ⟨f2, v2⟩⟩ := sub1 hx Xf ht Xv (by rw [abs_of_pos t0]; linarith only [h6])
    (by rw [abs_of_pos t0]; exact h7.le)
  obtain ⟨n, hn, -⟩ := hgr (by rw [abs_of_pos t0]; linarith only [h6]) (by rw [abs_of_pos t0]; exact h7.le)
  have hp : 0 < t - 1 := by linarith only [h6]
  obtain ⟨K1, K2⟩ := log_small (n := -n) hp (by linarith only [h7]) (by push_cast; linarith only [hn])
  have K0 := Real.log_nonpos hp.le (by linarith only [h7])
  have L0 := Real.log_nonneg h6.le
  have L1 := Real.log_le_sub_one_of_pos t0
  have z0 : 0 < (t - 1) / t := div_pos hp t0
  have hz : |(t - 1) / t| ≤ 1 / 2 := by
    rw [abs_of_pos z0, div_le_div_iff₀ t0 (by norm_num)]; linarith only [h7]
  have hD := dilog_ge (x := (t - 1) / t) (by have := (abs_le.1 hz).2; linarith only [this])
  have hv := dilog_gt_one h6
  have hLK := mul_nonneg L0 (neg_nonneg.2 K0)
  have hsq := mul_self_nonneg (Real.log t)
  have hv1 : 1 ≤ |dilog t| := by
    refine le_trans ?_ (le_abs_self _)
    rw [hv]; linarith only [hD, z0, c61, hLK, hsq]
  refine core_close hg kc6.1 f2 Xf Xf f2 kh.1 k1.1 kc6.2
    (z := (t - 1) / t) (L := Real.log t) (K := Real.log (t - 1))
    (by rw [abs_of_pos (by linarith only [c61])]; linarith only [c62])
    (by rw [Xv]; exact t0.ne') (by rw [Xv, v2]) hz (by rw [k1.2]; norm_num)
    (by rw [Xv]; exact t0) (by rw [v2]; exact hp) (by rw [kh.2]; norm_num) (by rw [Xv]) (by rw [v2])
    (by rw [abs_of_nonneg L0]; linarith only [L1, h7]) K1
    (by rw [hv, kh.2, k1.2]; ring) (by linarith only [hv1])
    (by linarith only [hv1, hz]) ?_
  rw [abs_of_nonneg L0]
  have a := mul_le_mul_of_nonneg_right L1 (abs_nonneg (Real.log (t - 1)))
  have b := mul_le_mul (show Real.log t ≤ 1 by linarith only [L1, h7])
    (show Real.log t ≤ 1 by linarith only [L1, h7]) L0 (by norm_num)
  linarith only [a, b, K2, hv1]

/-- `2 ≤ t` -/
private theorem close_ge_two {g : Binary64 → Binary64} (hg : LogOK g) {x : Binary32} (hx : F32.Fin32 x)
    {X : Binary64} (Xf : Fin64 X) {t : ℝ} (ht : t = F32.val x) (Xv : val X = t)
    (h6 : 1 < t) (h7 : ¬ t < 2) :
    Cl (rndF (core g (k64 wC3) (k64 0x3ff0000000000000) X X (k64 0x3ff0000000000000)
      (k64 0xbfe0000000000000) (k64 0xbff0000000000000))) (dilog t) := by
  have hbig := F32.abs_val_lt x hx
  rw [← ht] at hbig
  obtain ⟨c61, c62⟩ := c6_bounds
  have h7 := not_lt.1 h7
  have t0 : 0 < t := by linarith only [h7]
  have L0 := Real.log_nonneg h6.le
  have hl := log_le100 h6.le (by rw [abs_of_pos t0] at hbig; exact hbig)
  have z0 : 0 < 1 / t := by positivity
  have hv := dilog_inv h6
  have hC4 : |Real.pi ^ 2 / 3| ≤ 4 := by
    rw [abs_of_pos (by positivity)]; linarith only [c62]
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have l16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hvv : dilog t = Real.pi ^ 2 / 3 + Real.log t * (-(1 / 2) * Real.log t - 0) + -1 * dilog (1 / t) := by
    rw [hv]; ring
  have hz : |1 / t| ≤ 1 / 2 := by
    rw [abs_of_pos z0, div_le_div_iff₀ t0 (by norm_num)]; linarith only [h7]
  have hD0 := dilog_ge (x := 1 / t) (by have := (abs_le.1 hz).2; linarith only [this])
  have hD := dilog_abs_le (hz.trans (by norm_num))
  have hD1 := (abs_le.1 hD).2
  rw [abs_of_pos z0] at hD1
  have hsq := mul_self_nonneg (Real.log t)
  by_cases hm : 8 ≤ t ∧ t ≤ 16
  · -- around the zero
    have hz8 : 1 / t ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hm.1
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 3
      (by rw [← ht, abs_of_pos t0]; norm_num; exact hm.1)
    have hfar := dilog_zero_far (x := t) h7 (n := n) (by rw [ht, hn]; norm_num [div_eq_mul_inv])
    have hu := F32.ulp_ge_pow (v := dilog t) (E := -24) (by
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; exact hfar)
    rw [show (2 : ℝ) ^ (-24 - 23 : ℤ) = 1 / 2 ^ 47 by norm_num] at hu
    obtain ⟨a, b⟩ := core_spec hg kc3.1 k1.1 Xf Xf k1.1 knh.1 kn1.1 kc3.2 hC4
      (z := 1 / t) (L := Real.log t) (K := 0) (r := 13 / 100)
      (by rw [Xv]; exact t0.ne') (by rw [k1.2, Xv])
      (by rw [abs_of_pos z0]; exact hz8.trans (by norm_num)) (by norm_num) (by rw [kn1.2]; norm_num)
      (by rw [Xv]; exact t0) (by rw [k1.2]; norm_num) (by rw [knh.2]; norm_num) (by rw [Xv]) hlog1
      hl (by norm_num) (by norm_num)
    rw [knh.2, kn1.2, ← hvv, abs_zero, add_zero, abs_of_nonneg L0, abs_of_pos z0] at b
    have m1 := Real.log_le_log (by norm_num) hm.1
    have m2 := Real.log_le_log t0 hm.2
    rw [l8] at m1
    rw [l16] at m2
    have n1 := mul_le_mul (show 2079 / 1000 ≤ Real.log t by linarith only [m1, l2a])
      (show 2079 / 1000 ≤ Real.log t by linarith only [m1, l2a]) (by norm_num) L0
    have n2 := mul_le_mul (show Real.log t ≤ 27726 / 10000 by linarith only [m2, l2b])
      (show Real.log t ≤ 27726 / 10000 by linarith only [m2, l2b]) L0 (by norm_num)
    have hT : (13 / 100 : ℝ) ^ 30 / (1 - 13 / 100) * (101 / 100 * (1 / t) + 1 / 2 ^ 190) ≤ 1 / 2 ^ 80 := by
      refine (mul_le_mul_of_nonneg_left (show _ ≤ (1 : ℝ) by
        norm_num at hz8 ⊢; linarith only [hz8]) (by norm_num)).trans (by norm_num)
    have hE : |val (core g (k64 wC3) (k64 0x3ff0000000000000) X X (k64 0x3ff0000000000000)
        (k64 0xbfe0000000000000) (k64 0xbff0000000000000)) - dilog t| ≤ 1 / 2 ^ 48 := by
      refine (b.trans (add_le_add le_rfl hT)).trans ?_
      rcases abs_cases (Real.pi ^ 2 / 3 + Real.log t * (-(1 / 2) * Real.log t - 0)) with
        ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · norm_num at n1 n2 hz8 ⊢; linarith only [n1, n2, hz8, c62]
      · norm_num at n1 n2 hz8 ⊢; linarith only [n1, n2, hz8, c61]
    refine close_half a ?_ (hE.trans ?_) (hE.trans (by norm_num))
    · rw [abs_le]; norm_num at n2 ⊢
      constructor <;> linarith only [hvv, n2, hsq, c61, c62, hD0, hD1, z0, hz8]
    · norm_num at hu ⊢; linarith only [hu]
  · have hv1 : 1 / 4 ≤ |dilog t| ∧ 1 / 2 * (Real.log t * Real.log t) ≤ 100 * |dilog t| := by
      rcases lt_or_ge t 8 with h8 | h8
      · have m2 := Real.log_le_log t0 h8.le
        rw [l8] at m2
        have n2 := mul_le_mul (show Real.log t ≤ 2080 / 1000 by linarith only [m2, l2b])
          (show Real.log t ≤ 2080 / 1000 by linarith only [m2, l2b]) L0 (by norm_num)
        have a8 := dilog_anti h7 h8.le
        have v8 := dilog_inv (x := 8) (by norm_num)
        have D8 := (abs_le.1 (dilog_abs_le (x := 1 / 8) (by norm_num [abs_of_pos]))).2
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at D8
        have n8 := mul_le_mul (show Real.log 8 ≤ 2080 / 1000 by rw [l8]; linarith only [l2b])
          (show Real.log 8 ≤ 2080 / 1000 by rw [l8]; linarith only [l2b])
          (Real.log_nonneg (by norm_num)) (by norm_num)
        have h14 : 1 / 4 ≤ dilog t := by
          rw [sq] at v8
          linarith only [a8, v8, D8, n8, c61]
        have := le_abs_self (dilog t)
        exact ⟨h14.trans this, by linarith only [h14, this, n2]⟩
      · have h16 : 16 < t := by
          by_contra hc; exact hm ⟨h8, not_lt.1 hc⟩
        have m1 := Real.log_le_log (by norm_num) h16.le
        rw [l16] at m1
        have n1 := mul_le_mul (show 2772 / 1000 ≤ Real.log t by linarith only [m1, l2a])
          (show 2772 / 1000 ≤ Real.log t by linarith only [m1, l2a]) (by norm_num) L0
        have h14 : 1 / 2 * (Real.log t * Real.log t) - 329 / 100 ≤ |dilog t| := by
          refine le_trans ?_ (neg_le_abs _)
          linarith only [hvv, hD0, z0, c62]
        exact ⟨by linarith only [h14, n1], by linarith only [h14, n1]⟩
    refine core_close hg kc3.1 k1.1 Xf Xf k1.1 knh.1 kn1.1 kc3.2 hC4
      (z := 1 / t) (L := Real.log t) (K := 0)
      (by rw [Xv]; exact t0.ne') (by rw [k1.2, Xv]) hz (by rw [kn1.2]; norm_num)
      (by rw [Xv]; exact t0) (by rw [k1.2]; norm_num) (by rw [knh.2]; norm_num) (by rw [Xv]) hlog1
      hl (by norm_num) (by rw [knh.2, kn1.2]; exact hvv) hv1.1 (by linarith only [hv1.1, hz]) ?_
    rw [abs_zero, add_zero, abs_of_nonneg L0]
    linarith only [hv1.2]

/-- `|t| ≤ 1/2` -/
private theorem close_small {x : Binary32} (hx : F32.Fin32 x)
    {X : Binary64} (Xf : Fin64 X) {t : ℝ} (ht : t = F32.val x) (Xv : val X = t) (hX : X = extF x)
    (h1 : ¬ t < -(1 / 2)) (h4 : ¬ 1 / 2 < t) :
    Cl (rndF (serF X)) (dilog t) := by
  have hr : |t| ≤ 1 / 2 := abs_le.2 ⟨not_lt.1 h1, not_lt.1 h4⟩
  obtain ⟨a, b⟩ := ser_spec Xf (r := 51 / 100) (by rw [Xv]; exact hr.trans (by norm_num)) le_rfl
  rw [Xv] at b
  have hD := dilog_abs_le (hr.trans (by norm_num))
  have hE := dilog_abs_ge hr
  have hT : (51 / 100 : ℝ) ^ 30 / (1 - 51 / 100) ≤ 35 / 10 ^ 10 := by norm_num
  by_cases h0 : t = 0
  · rw [hX, ser_zero hx (ht.symm.trans h0), h0, dilog_zero]
    refine ⟨hx, ?_⟩
    rw [← ht, h0, sub_zero, abs_zero, zpow_zero, one_mul]
    exact Mathri.Sin.ulp_nonneg32 _
  · have hu1 := F32.half_ulp_rel (dilog t)
    have hv0 : dilog t ≠ 0 := by
      intro e; rw [e, abs_zero] at hE
      have := abs_pos.2 h0; linarith only [this, hE]
    have hu2 := Mathri.Pi.ulp_ge_min hv0
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at hu2
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hu1
    have hb : |val (serF X) - dilog t| ≤ 36 / 10 ^ 10 * |t| + 1 / 2 ^ 200 := by
      have := mul_le_mul_of_nonneg_right hT (abs_nonneg t)
      rw [add_mul] at b
      norm_num at b this ⊢; linarith only [b, this, abs_nonneg t]
    refine close_half a ?_ (hb.trans ?_) (hb.trans ?_)
    · norm_num; linarith only [hD, hr]
    · norm_num at hu1 hu2 hE ⊢; linarith only [hu1, hu2, hE, abs_nonneg t]
    · norm_num; linarith only [hr]

private theorem mainF_close {g : Binary64 → Binary64} (hg : LogOK g) {x : Binary32}
    (hx : F32.Fin32 x) : Cl (rndF (mainF g (extF x))) (dilog (F32.val x)) := by
  obtain ⟨Xf, Xv⟩ := ext_spec hx
  unfold mainF
  simp only [lt_iff Xf knh.1, lt_iff Xf kn2.1, lt_iff Xf kn1.1, lt_iff kh.1 Xf, lt_iff Xf k1.1,
    lt_iff k1.1 Xf, lt_iff Xf k2.1, knh.2, kn2.2, kn1.2, kh.2, k1.2, k2.2, Xv]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact close_lt_neg_two hg hx Xf rfl Xv h2
  · exact close_neg_mid hg hx Xf rfl Xv h2 h3
  · exact close_neg_small hg hx Xf rfl Xv h1 h3
  · exact close_below_one hg hx Xf rfl Xv h4 h5
  · exact close_above_one hg hx Xf rfl Xv h6 h7
  · exact close_ge_two hg hx Xf rfl Xv h6 h7
  · obtain ⟨c61, c62⟩ := c6_bounds
    have : F32.val x = 1 := le_antisymm (not_lt.1 h6) (not_lt.1 h5)
    rw [this, dilog_one]
    refine close_rel kc6.1 ?_ (kc6.2.trans ?_) <;> rw [abs_of_pos (by linarith only [c61])]
    · norm_num at c62 ⊢; linarith only [c62]
    · norm_num at c61 ⊢; linarith only [c61]
  · exact close_small hx Xf rfl Xv rfl h1 h4

/-! ## The whole function -/

private theorem word_lt_inf {x : Binary32} :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat ↔
      F32.Fin32 x := by
  refine ⟨fun h => ?_, F32.word_lt_fin⟩
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [F32.word_and_abs _ hw, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at h
  exact (F32.fin_iff_word x).2 (by omega)

/-- **The promise of the binary32 `dilog`** on a faithful binary64 `log`. -/
theorem dilogFn_spec {n64 : String} {body : Exp [.f64] .f64}
    (h : Log.LogSpec64 (Fn1D.run ⟨n64, body⟩) 0) (name : String) :
    DilogSpec32 (dilogFn body name).run 0 := by
  have hrun := dilogFn_run n64 body name
  set g := Fn1D.run ⟨n64, body⟩
  have hg := logOK h
  have hfin : ∀ x : Binary32, F32.Fin32 x → dilogF g x = rndF (mainF g (extF x)) := fun x hx => by
    unfold dilogF; exact ite_eq_left (word_lt_inf.2 hx)
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hrun, hfin x hx]; exact mainF_close hg hx
  · rw [hrun, hfin x hx]
    obtain ⟨Xf, Xv⟩ := ext_spec hx
    have e : mainF g (extF x) = serF (extF x) := by
      unfold mainF
      simp only [lt_iff Xf knh.1, lt_iff kh.1 Xf, knh.2, kh.2, Xv, h0]
      norm_num
    rw [e]; exact ser_zero hx h0
  · rw [hrun]; unfold dilogF
    rw [ite_eq_right (fun g => absurd (word_lt_inf.1 g) (by decide +kernel))]
    decide +kernel
  · rw [hrun]; unfold dilogF
    rw [ite_eq_right (fun g => absurd (word_lt_inf.1 g) (by decide +kernel))]
    decide +kernel
  · have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hnf : ¬ F32.Fin32 x := F32.nan_not_fin hx
    rw [hrun]; unfold dilogF; rw [ite_eq_right (fun g => hnf (word_lt_inf.1 g))]
    have hne : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0x7f800000#32 := by
      intro e
      have e' := congrArg BitVec.toNat e
      rw [F32.word_and_abs _ hw] at e'
      have e2 : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
          ExecFloat.Binary.toNatBits x = 0xff800000 := by
        rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl] at e'; omega
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x] at hx
      rcases e2 with e2 | e2 <;> rw [e2] at hx <;> exact absurd hx (by decide +kernel)
    rw [ite_eq_right hne]
    decide +kernel

end Mathri.Special.Dilog
