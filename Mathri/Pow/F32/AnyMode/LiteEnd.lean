/-
The exponential and the ending of `Mathri.Pow.F32.AnyMode.LiteKer` against `2^X`, `t` within `κ·|X|` of `X`:
`endV_spec`, within `2^7` or `2^14` ulp in every mode.
-/
module

public import Mathri.Pow.F32.AnyMode.LiteKer
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.DdData
import Mathri.Pow.F32.FastTier
import Mathri.Pow.F32.FastCore
import Mathri.Pow.F32.AnyMode.Poly
import Mathri.F32.RoundUlp
import Mathri.F32.EFT
import Mathri.F32.Interval
import Mathri.F32.Bits
import Mathri.F64.Bits
import Mathri.F64.ModeDD
import Mathri.Pow.F32.PnErr
import Mathri.Pow.F32.Shell
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F32.Any.Lite

open Mathri.IR Mathri.F64 Mathri.Pow.F32.Fast Mathri.Pow.F32.Any FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (fsT fsTt fsExp fsT_spec)

set_option exponentiation.threshold 2000

private theorem shift_spec : Fin64 (f64w wSh44) ∧ val (f64w wSh44) = 26388279066624 := by
  have := of_decodes (w := wSh44) (q := 26388279066624) (by decide +kernel)
  push_cast at this; exact this

/-- The reduction in any mode: `k/256` is a multiple of `1/256` next to `t`. -/
private theorem redT (m : Mode) {t : Binary64} (ft : Fin64 t) (hlo : -152 ≤ val t) (hhi : val t ≤ 129) :
    ∃ k : ℤ, |k| ≤ 39000 ∧ |val t - k / 256| ≤ 1 / 256 ∧ Fin64 (sub64M m t (sub64M m (add64M m t (f64w wSh44)) (f64w wSh44))) ∧
      |val (sub64M m t (sub64M m (add64M m t (f64w wSh44)) (f64w wSh44)))| ≤ 1 / 256 ∧
      |val (sub64M m t (sub64M m (add64M m t (f64w wSh44)) (f64w wSh44))) - (val t - k / 256)| ≤ 1 / 2 ^ 56 ∧
      (ExecFloat.Binary.toNatBits (add64M m t (f64w wSh44)) : ℤ) % 4503599627370496 = 2251799813685248 + k := by
  set X := val t with hXd
  obtain ⟨hSf, hSv⟩ := shift_spec
  set SH : ℝ := 26388279066624 with hSHd
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨hsf, hsv0⟩ := addM_spec m ft hSf (by
    rw [hSv, ← hXd]
    refine le_trans ?_ big
    rw [abs_le, hSHd]; constructor <;> linarith only [hlo, hhi])
  rw [hSv, ← hXd] at hsv0
  set k0 : ℤ := ⌊256 * X⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 256 * X := Int.floor_le _
  have hk0b : 256 * X < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -38920 < k0 := by
    have : (-38920 : ℝ) < k0 := by linarith only [hk0b, hlo]
    exact_mod_cast this
  have hk0hi : k0 < 33100 := by
    have : (k0 : ℝ) < 33100 := by linarith only [hk0a, hhi]
    exact_mod_cast this
  have h8 : (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
  have hg0 : OnGrid (SH + k0 / 256) := by
    refine ⟨6755399441055744 + k0, -8, ?_, ?_, by norm_num⟩
    · rw [hSHd, h8]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have hg1 : OnGrid (SH + (k0 + 1 : ℤ) / 256) := by
    refine ⟨6755399441055744 + (k0 + 1), -8, ?_, ?_, by norm_num⟩
    · rw [hSHd, h8]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := X + SH) (by linarith only [hk0a])
    (by push_cast; linarith only [hk0b])
  rw [← hsv0] at hb0 hb1
  change SH + k0 / 256 ≤ val (add64M m t (f64w wSh44)) at hb0
  change val (add64M m t (f64w wSh44)) ≤ SH + (k0 + 1 : ℤ) / 256 at hb1
  change Fin64 (add64M m t (f64w wSh44)) at hsf
  set s := add64M m t (f64w wSh44) with hsd
  have k0r : (-38920 : ℝ) < k0 := by exact_mod_cast hk0lo
  have hsbig : (2 : ℝ) ^ (44 : ℤ) ≤ |val s| := by
    have h44 : (2 : ℝ) ^ (44 : ℤ) = 17592186044416 := by norm_num
    rw [hSHd] at hb0
    rw [h44, abs_of_nonneg (by linarith only [hb0, k0r])]
    linarith only [hb0, k0r]
  obtain ⟨mm, hm⟩ := exists_int_of_le (onGrid_val hsf) 44 hsbig
  rw [show (44 : ℤ) - 52 = -8 by norm_num] at hm
  set k : ℤ := mm - 6755399441055744 with hkd
  have hsk : val s = SH + k / 256 := by rw [hm, h8, hkd, hSHd]; push_cast; ring
  rw [hsk] at hb0 hb1
  push_cast at hb1
  have j1 : (k0 : ℝ) ≤ k := by linarith only [hb0]
  have j2 : (k : ℝ) ≤ k0 + 1 := by linarith only [hb1]
  have i1 : k0 ≤ k := by exact_mod_cast j1
  have i2 : k ≤ k0 + 1 := by exact_mod_cast j2
  have hkX : |X - k / 256| ≤ 1 / 256 := by
    rw [abs_le]; constructor <;> linarith only [j1, j2, hk0a, hk0b]
  have hkg : OnGrid ((k : ℝ) / 256) :=
    ⟨k, -8, by rw [h8]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hsSH : val s - val (f64w wSh44) = k / 256 := by rw [hsk, hSv, hSHd]; ring
  have k1r : (-38920 : ℝ) ≤ k := k0r.le.trans j1
  have k2r : (k : ℝ) ≤ 33100 := by exact_mod_cast (by omega : k ≤ 33100)
  obtain ⟨hkdf, hkdv0⟩ := subM_exact m hsf hSf (by
    rw [hsSH]
    refine le_trans ?_ big
    rw [abs_le]; constructor <;> linarith only [k1r, k2r]) (by rw [hsSH]; exact hkg)
  set kd := sub64M m s (f64w wSh44) with hkdd
  have hkdv : val kd = k / 256 := hkdv0.trans hsSH
  have hXk : |val t - val kd| ≤ 1 / 256 := by rw [hkdv, ← hXd]; exact hkX
  obtain ⟨hrf, vr⟩ := subM_spec m ft hkdf (hXk.trans (le_trans (by norm_num) big))
  obtain ⟨-, er⟩ := subM_err m ft hkdf (hXk.trans (le_trans (by norm_num) big))
  have g256 : OnGrid (1 / 256 : ℝ) := ⟨1, -8, by rw [h8]; norm_num, by norm_num, by norm_num⟩
  have gm : OnGrid (-(1 / 256) : ℝ) := onGrid_neg g256
  obtain ⟨z1, z2⟩ := abs_le.1 hXk
  obtain ⟨b1, b2⟩ := roundAtM_between m gm g256 z1 z2
  rw [← vr] at b1 b2
  rw [hkdv, ← hXd] at er
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at er
  refine ⟨k, by rw [abs_le]; constructor <;> omega, hkX, hrf, abs_le.2 ⟨b1, b2⟩, er.trans ?_, ?_⟩
  · have a : 1 / 2 ^ 52 * |X - k / 256| ≤ 1 / 2 ^ 52 * (1 / 256) := mul_le_mul_of_nonneg_left hkX (by norm_num)
    have e9 := eta_small
    have c : (1 : ℝ) / 2 ^ 52 * (1 / 256) + 2 * (1 / 2 ^ 900) ≤ 1 / 2 ^ 56 := by norm_num
    linarith only [a, e9, c]
  · have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) (-8)
      (by rw [hsk, h8, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
    rw [hbits]; ring

/-- **`2^t` in any mode.** -/
theorem expV_spec (m : Mode) {t : Binary64} (ft : Fin64 t) (hlo : -152 ≤ val t) (hhi : val t ≤ 129) :
    Fin64 (expV m t) ∧ |val (expV m t) - (2 : ℝ) ^ val t| ≤ 384 / 10 ^ 8 * (2 : ℝ) ^ val t := by
  obtain ⟨k, hk, hkX, fr, br, er, hb⟩ := redT m ft hlo hhi
  obtain ⟨fT, -, pT, uT, tT, eT⟩ := fsT_spec (E := Mathri.Exp2.F64.P0.Data.T256) Mathri.Exp2.F64.P0.Data.tab256OK
    Mathri.Pow.F64.CR.DdData.expOK (hk.trans (by norm_num)) hb
  unfold expV eTab
  simp only
  set r := sub64M m t (sub64M m (add64M m t (f64w wSh44)) (f64w wSh44))
  generalize fsT (fsExp Mathri.Exp2.F64.P0.Data.T256) (add64M m t (f64w wSh44)) = T at *
  generalize fsTt (fsExp Mathri.Exp2.F64.P0.Data.T256) (add64M m t (f64w wSh44)) = Tt at *
  obtain ⟨fc, vc⟩ := dec (w := wSl) (q := 1560830599148691 / 2251799813685248) (by decide +kernel)
  -- `q = r·c`
  have hc : |val (f64w wSl)| ≤ 7 / 10 := by
    change |val (d64 wSl)| ≤ _
    rw [vc, abs_of_pos (by norm_num)]; norm_num
  have brc : |val r * val (f64w wSl)| ≤ 1 / 256 * (7 / 10) := by
    rw [abs_mul]; exact mul_le_mul br hc (abs_nonneg _) (by norm_num)
  obtain ⟨fq, eq⟩ := mulM_err m fr fc (brc.trans (by norm_num))
  obtain ⟨-, eq'⟩ := mulM_err .nearest fr fc (brc.trans (by norm_num))
  have tp : |val (ExecFloat.Binary.mul r (f64w wSl) .nearest) - ((2 : ℝ) ^ val r - 1)| ≤ 38 / 10 ^ 7 + 1 / 2 ^ 58 :=
    (t14_ok.p r fr br).2.2
  change Fin64 (mul64M m r (f64w wSl)) at fq
  change |val (mul64M m r (f64w wSl)) - val r * val (f64w wSl)| ≤ _ at eq
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have e9 := eta_small
  rw [hu] at eq eq'
  generalize mul64M m r (f64w wSl) = q at *
  have b : |val q - ((2 : ℝ) ^ val r - 1)| ≤ 381 / 10 ^ 8 := by
    have a1 := abs_sub_le (val q) (val r * val (f64w wSl)) (val (ExecFloat.Binary.mul r (f64w wSl) .nearest))
    have a2 := abs_sub_le (val q) (val (ExecFloat.Binary.mul r (f64w wSl) .nearest)) ((2 : ℝ) ^ val r - 1)
    rw [abs_sub_comm (val r * _)] at a1
    linarith only [a1, a2, eq, eq', tp, brc, e9]
  -- the powers
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (2 : ℝ) ^ val t := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (2 : ℝ) ^ ((k : ℝ) / 256) := ⟨_, rfl⟩
  have Y0 : 0 < Y := hY ▸ Mathri.Real.two_rpow_pos _
  have P0 : 0 < P := hP ▸ Mathri.Real.two_rpow_pos _
  have ePY : P * (2 : ℝ) ^ (val t - k / 256) = Y := by
    rw [hP, hY, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have eYP : P = Y * (2 : ℝ) ^ (k / 256 - val t) := by
    rw [hP, hY, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have er2 : (2 : ℝ) ^ val r = (2 : ℝ) ^ (val t - k / 256) * (2 : ℝ) ^ (val r - (val t - k / 256)) := by
    rw [← Mathri.Real.two_rpow_add]; congr 1; ring
  have n1 := abs_le.1 (pow_near (d := k / 256 - val t) (by rw [abs_sub_comm]; exact hkX))
  rw [abs_sub_comm ((k : ℝ) / 256)] at n1
  have n2 := pow_near (er.trans (by norm_num))
  have n3 := abs_le.1 (pow_near br)
  have PY : P ≤ Y * (100273 / 100000) := by
    rw [eYP]; exact mul_le_mul_of_nonneg_left (by linarith only [n1.2, hkX]) Y0.le
  -- `T` against `P`
  rw [← hP] at eT
  have TP : |val T - P| ≤ val T * (1 / 2 ^ 52) := by
    have a := abs_sub_le (val T) (val T * (1 + val Tt)) P
    have c : |val T - val T * (1 + val Tt)| ≤ val T * (1 / 2 ^ 53) := by
      rw [show val T - val T * (1 + val Tt) = -(val T * val Tt) by ring, abs_neg, abs_mul, abs_of_pos pT]
      exact mul_le_mul_of_nonneg_left tT pT.le
    linarith only [a, c, eT, pT]
  have TP2 : val T ≤ P * (1 + 1 / 2 ^ 51) ∧ P / 2 ≤ val T := by
    obtain ⟨a1, a2⟩ := abs_le.1 TP
    constructor <;> linarith only [a1, a2, pT, P0]
  have Pb : P ≤ 2 ^ (153 : ℤ) ∧ 2 ^ (-153 : ℤ) ≤ P := by
    obtain ⟨k1, k2⟩ := abs_le.1 hk
    have k1 : (-39000 : ℝ) ≤ k := by exact_mod_cast k1
    have k2 : (k : ℝ) ≤ 39000 := by exact_mod_cast k2
    rw [hP, ← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_int]
    exact ⟨Mathri.Real.two_rpow_le (by push_cast; linarith only [k2]),
      Mathri.Real.two_rpow_le (by push_cast; linarith only [k1])⟩
  have q1 : 99 / 100 ≤ 1 + val q ∧ 1 + val q ≤ 101 / 100 := by
    obtain ⟨b1, b2⟩ := abs_le.1 b
    constructor <;> linarith only [b1, b2, n3.1, n3.2, br]
  have z : val T * val q + val T = val T * (1 + val q) := by ring
  have z0 : |val T * (1 + val q)| = val T * (1 + val q) := abs_of_pos (mul_pos pT (by linarith only [q1.1]))
  have zl : val T * (99 / 100) ≤ val T * (1 + val q) := mul_le_mul_of_nonneg_left q1.1 pT.le
  have zh : val T * (1 + val q) ≤ val T * (101 / 100) := mul_le_mul_of_nonneg_left q1.2 pT.le
  have F := fmaM_val m fT fq fT (by
    rw [z, z0]
    have : (2 : ℝ) ^ (153 : ℤ) * 3 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [zh, TP2.1, Pb.1, this, P0])
  rw [z] at F
  have R := roundAtM_relErr m (z := val T * (1 + val q)) (by
    rw [z0]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-153 : ℤ) * (1 / 4) := by norm_num
    have a : P * (1 / 4) ≤ val T * (1 + val q) := by linarith only [zl, TP2.2, P0]
    exact this.trans ((mul_le_mul_of_nonneg_right Pb.2 (by norm_num)).trans a))
  rw [← F.2, hu, z0] at R
  refine ⟨F.1, ?_⟩
  change |val (fma64M m T q T) - _| ≤ _ at R
  rw [← hY]
  have e1 : |P * (val q - ((2 : ℝ) ^ val r - 1))| ≤ P * (381 / 10 ^ 8) := by
    rw [abs_mul, abs_of_pos P0]; exact mul_le_mul_of_nonneg_left b P0.le
  have e2 : |Y * ((2 : ℝ) ^ (val r - (val t - k / 256)) - 1)| ≤ Y * (1 / 2 ^ 56) := by
    rw [abs_mul, abs_of_pos Y0]
    exact mul_le_mul_of_nonneg_left (n2.trans (by linarith only [er])) Y0.le
  have e3 : |(val T - P) * (1 + val q)| ≤ val T * (1 / 2 ^ 52) * (101 / 100) := by
    rw [abs_mul, abs_of_pos (by linarith only [q1.1] : 0 < 1 + val q)]
    exact mul_le_mul TP q1.2 (by linarith only [q1.1]) (by positivity)
  have id : val (fma64M m T q T) - Y = (val (fma64M m T q T) - val T * (1 + val q)) + ((val T - P) * (1 + val q) +
      (P * (val q - ((2 : ℝ) ^ val r - 1)) + Y * ((2 : ℝ) ^ (val r - (val t - k / 256)) - 1))) := by
    have : P * (2 : ℝ) ^ val r = Y * (2 : ℝ) ^ (val r - (val t - k / 256)) := by rw [er2, ← ePY]; ring
    linear_combination this
  rw [id]
  refine (abs_add_le _ _).trans ((add_le_add R ((abs_add_le _ _).trans (add_le_add e3
    ((abs_add_le _ _).trans (add_le_add e1 e2))))).trans ?_)
  linarith only [zh, TP2.1, PY, Y0, P0]

/-! ## The ending -/

/-- The error of `t`, relative to `y·log2 x`, and the accuracy. -/
noncomputable def κt (d : Bool) : ℝ := if d then 63 / 10 ^ 10 else 83 / 10 ^ 7
def pL (d : Bool) : ℤ := if d then 7 else 14

private theorem ulp_low (v : ℝ) : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v ∧ 1 / 2 ^ 24 * |v| ≤ F32.ulp v := by
  obtain ⟨c, h1, h2, h3, -⟩ := F32.ulp_spec v
  rw [h2]
  refine ⟨zpow_le_zpow_right₀ (by norm_num) h1, ?_⟩
  rw [zpow_add₀ (by norm_num)] at h3
  norm_num at h3 ⊢
  linarith only [h3]

private theorem ulp_high {v : ℝ} (v0 : 0 < v) : F32.ulp v ≤ 1 / 2 ^ 23 * v + 2 ^ (-149 : ℤ) := by
  have p := two_zpow_pos (-149)
  rcases le_or_gt ((2 : ℝ) ^ (-126 : ℤ)) v with h | h
  · have := ulp_le_rel32 (v := v) (by rwa [abs_of_pos v0])
    rw [abs_of_pos v0] at this
    refine this.trans ?_
    norm_num at p ⊢
  · have := F32.ulp_le_pow (E := -126) v0.ne' (by
      rw [abs_of_pos v0]; exact h.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))) le_rfl
    rw [show (-126 : ℤ) - 23 = -149 by norm_num] at this
    exact this.trans (le_add_of_nonneg_left (by positivity))

private theorem rndM_roundAt (m : Mode) {a : Binary64} (ha : Fin64 a) (h : |val a| ≤ F32.maxR) :
    F32.Fin32 (rndM m a) ∧ F32.val (rndM m a) = Model.roundAt F32.fmt (val a) m := by
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha h
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndM F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

private theorem rnd_zero (m : Mode) : rndM m (ExecFloat.Binary.ofNatBits (0#64).toNat) = w32 0 := by
  cases m <;> decide +kernel

private theorem rnd_inf (m : Mode) :
    rndM m (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat) = w32 0x7f800000 := by
  cases m <;> decide +kernel

/-- The select: where it passes, `t` is between `-150` and `128 - 7·10^-6`, elsewhere beyond or next to them. -/
private theorem at_spec (m : Mode) {t : Binary64} (ft : Fin64 t) (tb : |val t| ≤ 2 ^ 200) :
    ((atW m t).toNat < wHalf.toNat → -150 ≤ val t ∧ val t ≤ 128 - 70034 / 10 ^ 10) ∧
      (¬ (atW m t).toNat < wHalf.toNat → val t ≤ -1499 / 10 ∨ 128 - 70037 / 10 ^ 10 ≤ val t) := by
  obtain ⟨fc, vc⟩ := dec (w := wMid) (q := 11) (by decide +kernel)
  push_cast at vc
  obtain ⟨fa, ea⟩ := addM_err m ft fc (by
    rw [vc]
    refine (abs_add_le _ _).trans ?_
    have : (2 : ℝ) ^ 200 + |(11 : ℝ)| ≤ 2 ^ (1023 : ℤ) := by rw [abs_of_pos (by norm_num)]; norm_num
    linarith only [tb, this])
  rw [vc] at ea
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at ea
  have e9 := eta_small
  have wc := word_cmp fa (c := wHalf.toNat) (by decide)
  rw [show wordAbs wHalf.toNat = 4664065813 / 33554432 by
    rw [show wHalf.toNat = 0x40615ffff1500000 from rfl]; unfold wordAbs; norm_num] at wc
  have hw : (atW m t).toNat = ExecFloat.Binary.toNatBits (add64M m t (f64w wMid)) % 2 ^ 63 := word64_abs_toNat _
  rw [hw]
  change |val (add64M m t (f64w wMid)) - (val t + 11)| ≤ _ at ea
  have l := abs_le_of_sub ea
  have l' := abs_sub_abs_le_abs_sub (val t + 11) (val (add64M m t (f64w wMid)))
  rw [abs_sub_comm] at l'
  constructor
  · intro h
    have g := wc.1 h
    have k : |val t + 11| ≤ 1389999929965 / 10 ^ 10 := by linarith only [g, l', ea, e9]
    obtain ⟨k1, k2⟩ := abs_le.1 k
    constructor <;> linarith only [k1, k2]
  · intro h
    have g : 4664065813 / 33554432 ≤ |val (add64M m t (f64w wMid))| := by
      rcases (not_lt.1 h).eq_or_lt with c | c
      · exact (wc.2.1 c.symm).ge
      · exact (wc.2.2 c).le
    have k : 1389999929963 / 10 ^ 10 ≤ |val t + 11| := by linarith only [g, l, e9]
    rcases le_total 0 (val t + 11) with c | c
    · rw [abs_of_nonneg c] at k; right; linarith only [k]
    · rw [abs_of_nonpos c] at k; left; linarith only [k]

/-- **`2^t` rounded to binary32**, in any mode. -/
theorem endV_spec (d : Bool) (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t) (tb : |val t| ≤ 2 ^ 200)
    (h : |val t - X| ≤ κt d * |X|) : Close32 (endV m t) ((2 : ℝ) ^ X) (pL d) := by
  have V0 := Mathri.Real.two_rpow_pos X
  have κ0 : 0 ≤ κt d ∧ κt d ≤ 1 / 10 ^ 5 := by unfold κt; split_ifs <;> constructor <;> norm_num
  have X0 := abs_nonneg X
  have h5 := mul_le_mul_of_nonneg_right κ0.2 X0
  obtain ⟨U1, U2⟩ := ulp_low ((2 : ℝ) ^ X)
  rw [abs_of_pos V0] at U2
  obtain ⟨a1, a2⟩ := at_spec m ft tb
  have Xt := abs_sub_abs_le_abs_sub X (val t)
  rw [abs_sub_comm] at Xt
  unfold endV
  by_cases c : (atW m t).toNat < wHalf.toNat
  · rw [ite_eq_left c]
    obtain ⟨t1, t2⟩ := a1 c
    have Xb : |X| ≤ 152 := by
      have : |val t| ≤ 150 := abs_le.2 ⟨by linarith only [t1], by linarith only [t2]⟩
      linarith only [Xt, h, h5, this]
    have dt : |val t - X| ≤ κt d * 152 := h.trans (mul_le_mul_of_nonneg_left Xb κ0.1)
    have n := pow_near (dt.trans (by linarith only [κ0.2]))
    obtain ⟨fE, eE⟩ := expV_spec m ft (by linarith only [t1]) (by linarith only [t2])
    have eV : (2 : ℝ) ^ val t = (2 : ℝ) ^ X * (2 : ℝ) ^ (val t - X) := by
      rw [← Mathri.Real.two_rpow_add]; congr 1; ring
    have top : (2 : ℝ) ^ val t * (1 + 485 / 10 ^ 8) ≤ 2 ^ 128 := by
      have l2 := Mathri.Real.log2_gt
      have g := Real.add_one_le_exp ((128 - val t) * Real.log 2)
      rw [← Mathri.Real.two_rpow_eq] at g
      have e : (2 : ℝ) ^ val t * (2 : ℝ) ^ (128 - val t) = 2 ^ 128 := by
        rw [← Mathri.Real.two_rpow_add, show val t + (128 - val t) = ((128 : ℤ) : ℝ) by push_cast; ring,
          Mathri.Real.two_rpow_int]
        norm_num
      rw [← e]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ g) (Mathri.Real.two_rpow_pos _).le
      have := mul_le_mul (show 70034 / 10 ^ 10 ≤ 128 - val t by linarith only [t2]) l2.le (by norm_num)
        (by linarith only [t2])
      norm_num at this ⊢
      linarith only [this]
    have W0 := Mathri.Real.two_rpow_pos (val t)
    generalize expV m t = E at *
    generalize (2 : ℝ) ^ (val t - X) = D at *
    generalize (2 : ℝ) ^ val t = W at *
    generalize (2 : ℝ) ^ X = V at *
    have WV : |W - V| ≤ V * (696 / 1000 * (κt d * 152)) := by
      rw [eV, show V * D - V = V * (D - 1) by ring, abs_mul, abs_of_pos V0]
      exact mul_le_mul_of_nonneg_left (n.trans (mul_le_mul_of_nonneg_left dt (by norm_num))) V0.le
    obtain ⟨e1, e2⟩ := abs_le.1 eE
    have E0 : 0 < val E := by linarith only [e1, W0]
    obtain ⟨fz, vz⟩ := rndM_roundAt m fE (by
      rw [abs_of_pos E0, F32.maxR, F32.posMax_eq]
      norm_num at top ⊢
      linarith only [e2, top, W0])
    have r := F32.roundAt_err_ulp m (val E)
    rw [← vz] at r
    have uE := ulp_high E0
    refine .inl ⟨fz, ?_⟩
    generalize F32.val (rndM m E) = z at *
    generalize F32.ulp V = U at *
    generalize F32.ulp (val E) = UE at *
    generalize (2 : ℝ) ^ (-149 : ℤ) = η' at *
    have t1 := abs_sub_le z (val E) V
    have t2 := abs_sub_le (val E) W V
    have t3 := (abs_le.1 WV).2
    unfold κt at WV t3
    unfold pL
    cases d
    · simp only [Bool.false_eq_true, ite_false] at WV t3 ⊢
      norm_num at U2 uE WV t3 eE ⊢
      linarith only [t1, t2, t3, r, uE, U1, U2, WV, eE, e2, V0]
    · simp only [ite_true] at WV t3 ⊢
      norm_num at U2 uE WV t3 eE ⊢
      linarith only [t1, t2, t3, r, uE, U1, U2, WV, eE, e2, V0]
  · rw [ite_eq_right c]
    obtain ⟨f0, v0⟩ := dec (w := 0) (q := 0) (by decide +kernel)
    have lt0 : t < f64w 0 ↔ val t < 0 := by
      rw [lt_iff ft f0, show val (f64w 0) = ((0 : ℚ) : ℝ) from v0, Rat.cast_zero]
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases a2 c with b | b
    · rw [ite_eq_left (lt0.2 (by linarith only [b])), rnd_zero]
      have Xn : X ≤ -149 := by
        rcases le_total 0 X with g | g
        · rw [abs_of_nonneg g] at h1 h2 h5; linarith only [b, h1, h5, g]
        · rw [abs_of_nonpos g] at h1 h2 h5; linarith only [b, h1, h5, g]
      have e := Mathri.Real.two_rpow_le (x := X) (y := ((-149 : ℤ) : ℝ)) (by push_cast; exact Xn)
      rw [Mathri.Real.two_rpow_int] at e
      obtain ⟨fz, vz⟩ := of_toRat32' (v := w32 0) (q := 0) (by decide +kernel)
      refine .inl ⟨fz, ?_⟩
      rw [vz, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos V0]
      refine (e.trans U1).trans (le_mul_of_one_le_left ((two_zpow_pos _).le.trans U1)
        (one_le_zpow₀ (by norm_num) (by unfold pL; split_ifs <;> norm_num)))
    · rw [ite_eq_right (fun g => by have := lt0.1 g; linarith only [this, b]), rnd_inf]
      have Xp : 0 ≤ X := by
        by_contra g
        have g := (not_le.1 g).le
        rw [abs_of_nonpos g] at h1 h2 h5; linarith only [b, h2, h5, g]
      rw [abs_of_nonneg Xp] at h1 h2 h5
      refine .inr ⟨by unfold infOf32 w32; rw [ite_eq_right (not_lt.2 V0.le)], ?_⟩
      rw [abs_of_pos V0, max32_def]
      have big : (2 : ℝ) ^ 128 * (1 - 696 / 1000 * (70037 / 10 ^ 10 + κt d * 129)) ≤ (2 : ℝ) ^ X := by
        have e128 : (2 : ℝ) ^ ((128 : ℤ) : ℝ) = 2 ^ 128 := by rw [Mathri.Real.two_rpow_int]; norm_num
        rcases le_total 128 X with g | g
        · have := Mathri.Real.two_rpow_le (x := ((128 : ℤ) : ℝ)) (y := X) (by push_cast; exact g)
          rw [e128] at this
          refine le_trans ?_ this
          have : 0 ≤ κt d * 129 := mul_nonneg κ0.1 (by norm_num)
          exact mul_le_of_le_one_right (by positivity) (by linarith only [this])
        · have k := mul_le_mul_of_nonneg_left (show X ≤ 129 by linarith only [g]) κ0.1
          have l : |X - 128| ≤ 70037 / 10 ^ 10 + κt d * 129 := by
            rw [abs_of_nonpos (by linarith only [g])]; linarith only [b, h2, k]
          have n := (abs_le.1 (pow_near (l.trans (by linarith only [κ0.2])))).1
          rw [show X = ((128 : ℤ) : ℝ) + (X - 128) by push_cast; ring, Mathri.Real.two_rpow_add, e128]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith only [n, l]
      generalize (2 : ℝ) ^ X = V at *
      generalize F32.ulp V = U at *
      unfold κt at big
      unfold pL
      cases d
      · simp only [Bool.false_eq_true, ite_false] at big ⊢
        norm_num at big U2 ⊢
        linarith only [big, U2]
      · simp only [ite_true] at big ⊢
        norm_num at big U2 ⊢
        linarith only [big, U2]

end Mathri.Pow.F32.Any.Lite
