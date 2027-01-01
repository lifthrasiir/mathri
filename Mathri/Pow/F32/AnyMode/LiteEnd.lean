/-
The exponential and the ending of `Mathri.Pow.F32.AnyMode.LiteKer` against `2^X`, `t` within `κ·|X|` of `X`:
`endV_spec`, within one, `2^7` or `2^14` ulp in every mode.
-/
module

public import Mathri.Pow.F32.AnyMode.LiteKer
import Mathri.Pow.F32.AnyMode.ClampErr
import Mathri.Pow.F64.AnyMode.Shift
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

open Mathri.Exp2 (wSH44)
open Mathri.IR Mathri.F64 Mathri.Pow.F32.Fast Mathri.Pow.F32.Any FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (fsT fsTt fsExp fsT_spec)

set_option exponentiation.threshold 2000

/-- The errors of `r·P(r)` and of `expV`. -/
noncomputable def βe : Tier → ℝ
  | .p0 => 86 / 10 ^ 11
  | _ => 381 / 10 ^ 8
noncomputable def εe : Tier → ℝ
  | .p0 => 87 / 10 ^ 11
  | _ => 384 / 10 ^ 8

/-- The polynomial in any mode. -/
private theorem pV_near (d : Tier) (m : Mode) {r : Binary64} (fr : Fin64 r) (br : |val r| ≤ 1 / 256) :
    Fin64 (mul64M m r (pV d m r)) ∧ |val (mul64M m r (pV d m r)) - ((2 : ℝ) ^ val r - 1)| ≤ βe d := by
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have e9 := eta_small
  have P : ∀ n : Mode, Fin64 (pV d n r) ∧ |val (pV d n r)| ≤ 1 ∧
      |val (pV d n r) - val (pV d .nearest r)| ≤ 1 / 2 ^ 49 := by
    intro n
    cases d
    · obtain ⟨fa, va⟩ := dec (w := 0x3fcebfbf3aad8196) (q := 4327538672713931 / 18014398509481984) (by decide +kernel)
      obtain ⟨fb, vb⟩ := dec (w := 0x3fe62e4453f4d230) (q := 390207530552611 / 562949953421312) (by decide +kernel)
      have A : |val (d64 0x3fcebfbf3aad8196)| ≤ 1 := by rw [va, abs_of_pos (by norm_num)]; norm_num
      have B : |val (d64 0x3fe62e4453f4d230)| ≤ 7 / 10 := by rw [vb, abs_of_pos (by norm_num)]; norm_num
      obtain ⟨f, e⟩ := maM_spec false n fr fa fb br A B (by norm_num)
      obtain ⟨-, e'⟩ := maM_spec false .nearest fr fa fb br A B (by norm_num)
      have p : |val r * val (d64 0x3fcebfbf3aad8196)| ≤ 1 / 256 * 1 := by
        rw [abs_mul]; exact mul_le_mul br A (abs_nonneg _) (by norm_num)
      have s := abs_add_le (val r * val (d64 0x3fcebfbf3aad8196)) (val (d64 0x3fe62e4453f4d230))
      change Fin64 (maM false n r _ _) ∧ |val (maM false n r _ _)| ≤ 1 ∧
        |val (maM false n r _ _) - val (maM false .nearest r _ _)| ≤ _
      have t := abs_sub_le (val (maM false n r (d64 0x3fcebfbf3aad8196) (d64 0x3fe62e4453f4d230)))
        (val r * val (d64 0x3fcebfbf3aad8196) + val (d64 0x3fe62e4453f4d230))
        (val (maM false .nearest r (d64 0x3fcebfbf3aad8196) (d64 0x3fe62e4453f4d230)))
      rw [abs_sub_comm (_ + _)] at t
      rw [hu] at e e'
      have l := abs_le_of_sub e
      exact ⟨f, by linarith only [l, e, p, s, B, e9], by linarith only [t, e, e', p, s, B, e9]⟩
    all_goals
      obtain ⟨fc, vc⟩ := dec (w := wSl) (q := 1560830599148691 / 2251799813685248) (by decide +kernel)
      refine ⟨fc, ?_, ?_⟩
      · change |val (d64 wSl)| ≤ _
        rw [vc, abs_of_pos (by norm_num)]; norm_num
      · change |val (d64 wSl) - val (d64 wSl)| ≤ _
        rw [sub_self, abs_zero]; positivity
  have tp : |val (mul64M .nearest r (pV d .nearest r)) - ((2 : ℝ) ^ val r - 1)| ≤ βe d - 9 / 10 ^ 12 := by
    cases d
    · exact (t0_ok.p r fr br).2.2.trans (by norm_num [βe])
    · exact (t14_ok.p r fr br).2.2.trans (by norm_num [βe])
    · exact (t14_ok.p r fr br).2.2.trans (by norm_num [βe])
  obtain ⟨fp, bp, dp⟩ := P m
  obtain ⟨fp', bp', -⟩ := P .nearest
  generalize pV d m r = q at *
  generalize pV d .nearest r = q' at *
  have b1 : |val r * val q| ≤ 1 / 256 * 1 := by
    rw [abs_mul]; exact mul_le_mul br bp (abs_nonneg _) (by norm_num)
  have b2 : |val r * val q'| ≤ 1 / 256 * 1 := by
    rw [abs_mul]; exact mul_le_mul br bp' (abs_nonneg _) (by norm_num)
  have b3 : |val r * (val q - val q')| ≤ 1 / 256 * (1 / 2 ^ 49) := by
    rw [abs_mul]; exact mul_le_mul br dp (abs_nonneg _) (by norm_num)
  obtain ⟨fq, eq⟩ := mulM_err m fr fp (b1.trans (by norm_num))
  obtain ⟨-, eq'⟩ := mulM_err .nearest fr fp' (b2.trans (by norm_num))
  change Fin64 (mul64M m r q) at fq
  change |val (mul64M m r q) - val r * val q| ≤ _ at eq
  change |val (mul64M .nearest r q') - val r * val q'| ≤ _ at eq'
  rw [hu] at eq eq'
  refine ⟨fq, ?_⟩
  rw [abs_sub_comm] at eq'
  rw [show val (mul64M m r q) - ((2 : ℝ) ^ val r - 1) = (val (mul64M m r q) - val r * val q) +
    (val r * (val q - val q') + ((val r * val q' - val (mul64M .nearest r q')) +
      (val (mul64M .nearest r q') - ((2 : ℝ) ^ val r - 1)))) by ring]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl
    (abs_add_le _ _)))).trans ?_)
  linarith only [eq, eq', tp, b1, b2, b3, e9]

/-- **`2^t` in any mode.** -/
theorem expV_spec (d : Tier) (m : Mode) {t : Binary64} (ft : Fin64 t) (hlo : -152 ≤ val t) (hhi : val t ≤ 129) :
    Fin64 (expV d m t) ∧ |val (expV d m t) - (2 : ℝ) ^ val t| ≤ εe d * (2 : ℝ) ^ val t := by
  obtain ⟨k, hk, hkX, fr, br, er, hb⟩ := Mathri.Pow.F64.AnyMode.shiftM m ft (by linarith only [hlo]) (by linarith only [hhi])
  obtain ⟨fT, -, pT, uT, tT, eT⟩ := fsT_spec (E := Mathri.Exp2.F64.P0.Data.T256) Mathri.Exp2.F64.P0.Data.tab256OK
    Mathri.Pow.F64.CR.DdData.expOK (hk.trans (by norm_num)) hb
  unfold expV eTab
  simp only
  set r := sub64M m t (sub64M m (add64M m t (d64 wSH44)) (d64 wSH44))
  generalize fsT (fsExp Mathri.Exp2.F64.P0.Data.T256) (add64M m t (d64 wSH44)) = T at *
  generalize fsTt (fsExp Mathri.Exp2.F64.P0.Data.T256) (add64M m t (d64 wSH44)) = Tt at *
  obtain ⟨fq, b⟩ := pV_near d m fr br
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have β1 : 0 ≤ βe d ∧ βe d ≤ 381 / 10 ^ 8 := by cases d <;> constructor <;> norm_num [βe]
  generalize mul64M m r (pV d m r) = q at *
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
  have Pb : P ≤ 2 ^ (1001 : ℤ) ∧ 2 ^ (-1001 : ℤ) ≤ P := by
    obtain ⟨k1, k2⟩ := abs_le.1 hk
    have k1 : (-256256 : ℝ) ≤ k := by exact_mod_cast k1
    have k2 : (k : ℝ) ≤ 256256 := by exact_mod_cast k2
    rw [hP, ← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_int]
    exact ⟨Mathri.Real.two_rpow_le (by push_cast; linarith only [k2]),
      Mathri.Real.two_rpow_le (by push_cast; linarith only [k1])⟩
  have q1 : 99 / 100 ≤ 1 + val q ∧ 1 + val q ≤ 101 / 100 := by
    obtain ⟨b1, b2⟩ := abs_le.1 b
    constructor <;> linarith only [b1, b2, n3.1, n3.2, br, β1.2]
  have z : val T * val q + val T = val T * (1 + val q) := by ring
  have z0 : |val T * (1 + val q)| = val T * (1 + val q) := abs_of_pos (mul_pos pT (by linarith only [q1.1]))
  have zl : val T * (99 / 100) ≤ val T * (1 + val q) := mul_le_mul_of_nonneg_left q1.1 pT.le
  have zh : val T * (1 + val q) ≤ val T * (101 / 100) := mul_le_mul_of_nonneg_left q1.2 pT.le
  have F := fmaM_val m fT fq fT (by
    rw [z, z0]
    have : (2 : ℝ) ^ (1001 : ℤ) * 3 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [zh, TP2.1, Pb.1, this, P0])
  rw [z] at F
  have R := roundAtM_relErr m (z := val T * (1 + val q)) (by
    rw [z0]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1001 : ℤ) * (1 / 4) := by norm_num
    have a : P * (1 / 4) ≤ val T * (1 + val q) := by linarith only [zl, TP2.2, P0]
    exact this.trans ((mul_le_mul_of_nonneg_right Pb.2 (by norm_num)).trans a))
  rw [← F.2, hu, z0] at R
  refine ⟨F.1, ?_⟩
  change |val (fma64M m T q T) - _| ≤ _ at R
  rw [← hY]
  have e1 : |P * (val q - ((2 : ℝ) ^ val r - 1))| ≤ P * βe d := by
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
  have PB : P * βe d ≤ Y * (100273 / 100000) * βe d := mul_le_mul_of_nonneg_right PY β1.1
  have fin : Y * (100273 / 100000) * βe d + Y * (1 / 10 ^ 13) ≤ εe d * Y := by
    rw [show Y * (100273 / 100000) * βe d + Y * (1 / 10 ^ 13) = (100273 / 100000 * βe d + 1 / 10 ^ 13) * Y by ring]
    exact mul_le_mul_of_nonneg_right (by cases d <;> norm_num [βe, εe]) Y0.le
  linarith only [zh, TP2.1, PY, Y0, P0, PB, fin]

/-! ## The ending -/

/-- The error of `t`, relative to `y·log2 x`, and the accuracy. -/
noncomputable def κt : Tier → ℝ
  | .p0 => 25 / 10 ^ 12
  | .p7 => 63 / 10 ^ 10
  | .p14 => 83 / 10 ^ 7
def pL : Tier → ℤ
  | .p0 => 0
  | .p7 => 7
  | .p14 => 14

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

/-- `2^t` rounded to binary32, for `p7` and `p14`. -/
private theorem endL_spec (d : Tier) (hd : d = .p7 ∨ d = .p14) (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t) (tb : |val t| ≤ 2 ^ 200)
    (h : |val t - X| ≤ κt d * |X|) : Close32 (endV d m t) ((2 : ℝ) ^ X) (pL d) := by
  have V0 := Mathri.Real.two_rpow_pos X
  have κ0 : 0 ≤ κt d ∧ κt d ≤ 1 / 10 ^ 5 := by cases d <;> constructor <;> norm_num [κt]
  have X0 := abs_nonneg X
  have h5 := mul_le_mul_of_nonneg_right κ0.2 X0
  obtain ⟨U1, U2⟩ := ulp_low ((2 : ℝ) ^ X)
  rw [abs_of_pos V0] at U2
  obtain ⟨a1, a2⟩ := at_spec m ft tb
  have Xt := abs_sub_abs_le_abs_sub X (val t)
  rw [abs_sub_comm] at Xt
  have eH : d.half = wHalf := by rcases hd with h | h <;> rw [h] <;> rfl
  have eR : ∀ e, rV d m e = rndM m e := by rcases hd with h | h <;> rw [h] <;> exact fun _ => rfl
  have eE' : εe d = 384 / 10 ^ 8 := by rcases hd with h | h <;> rw [h] <;> rfl
  unfold endV
  rw [eH, eR]
  by_cases c : (atW m t).toNat < wHalf.toNat
  · rw [ite_eq_left c]
    obtain ⟨t1, t2⟩ := a1 c
    have Xb : |X| ≤ 152 := by
      have : |val t| ≤ 150 := abs_le.2 ⟨by linarith only [t1], by linarith only [t2]⟩
      linarith only [Xt, h, h5, this]
    have dt : |val t - X| ≤ κt d * 152 := h.trans (mul_le_mul_of_nonneg_left Xb κ0.1)
    have n := pow_near (dt.trans (by linarith only [κ0.2]))
    obtain ⟨fE, eE⟩ := expV_spec d m ft (by linarith only [t1]) (by linarith only [t2])
    rw [eE'] at eE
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
    generalize expV d m t = E at *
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
    rcases hd with hd | hd <;> subst hd
    · simp only [κt, pL] at WV t3 ⊢
      norm_num at U2 uE WV t3 eE ⊢
      linarith only [t1, t2, t3, r, uE, U1, U2, WV, eE, e2, V0]
    · simp only [κt, pL] at WV t3 ⊢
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
        (one_le_zpow₀ (by norm_num) (by cases d <;> norm_num [pL])))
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
      rcases hd with hd | hd <;> subst hd
      · simp only [κt, pL] at big ⊢
        norm_num at big U2 ⊢
        linarith only [big, U2]
      · simp only [κt, pL] at big ⊢
        norm_num at big U2 ⊢
        linarith only [big, U2]

/-! ### The faithful one -/

private theorem at0_spec (m : Mode) {t : Binary64} (ft : Fin64 t) (tb : |val t| ≤ 2 ^ 200) :
    ((atW m t).toNat < Tier.p0.half.toNat → -150 - 1 / 2 ^ 40 ≤ val t ∧ val t ≤ 128 + 1 / 2 ^ 40) ∧
      (¬ (atW m t).toNat < Tier.p0.half.toNat → val t ≤ -150 + 1 / 2 ^ 40 ∨ 128 - 1 / 2 ^ 40 ≤ val t) := by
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
  have wc := word_cmp fa (c := Tier.p0.half.toNat) (by decide)
  rw [show wordAbs Tier.p0.half.toNat = 139 by
    rw [show Tier.p0.half.toNat = 0x4061600000000000 from rfl]; unfold wordAbs; norm_num] at wc
  have hw : (atW m t).toNat = ExecFloat.Binary.toNatBits (add64M m t (f64w wMid)) % 2 ^ 63 := word64_abs_toNat _
  rw [hw]
  change |val (add64M m t (f64w wMid)) - (val t + 11)| ≤ _ at ea
  have l := abs_le_of_sub ea
  have l' := abs_sub_abs_le_abs_sub (val t + 11) (val (add64M m t (f64w wMid)))
  rw [abs_sub_comm] at l'
  constructor
  · intro h
    have g := wc.1 h
    have k : |val t + 11| ≤ 139 + 1 / 2 ^ 40 := by linarith only [g, l', ea, e9]
    obtain ⟨k1, k2⟩ := abs_le.1 k
    constructor <;> linarith only [k1, k2]
  · intro h
    have g : 139 ≤ |val (add64M m t (f64w wMid))| := by
      rcases (not_lt.1 h).eq_or_lt with c | c
      · exact (wc.2.1 c.symm).ge
      · exact (wc.2.2 c).le
    have k : 139 - 1 / 2 ^ 40 ≤ |val t + 11| := by linarith only [g, l, e9]
    rcases le_total 0 (val t + 11) with c | c
    · rw [abs_of_nonneg c] at k; right; linarith only [k]
    · rw [abs_of_nonpos c] at k; left; linarith only [k]

private theorem n24_zero : n24 (ExecFloat.Binary.ofNatBits (0#64).toNat) = ExecFloat.Binary.ofNatBits (0#64).toNat := by
  decide +kernel

private theorem n24_inf : n24 (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat) =
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat := by decide +kernel

private theorem end0_spec (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t) (tb : |val t| ≤ 2 ^ 200)
    (h : |val t - X| ≤ κt .p0 * |X|) : Close32 (endV .p0 m t) ((2 : ℝ) ^ X) (pL .p0) := by
  have V0 := Mathri.Real.two_rpow_pos X
  have X0 := abs_nonneg X
  obtain ⟨a1, a2⟩ := at0_spec m ft tb
  have Xt := abs_sub_abs_le_abs_sub X (val t)
  rw [abs_sub_comm] at Xt
  have e128 : (2 : ℝ) ^ ((128 : ℤ) : ℝ) = 2 ^ 128 := by rw [Mathri.Real.two_rpow_int]; norm_num
  simp only [κt] at h
  unfold endV rV
  simp only
  by_cases c : (atW m t).toNat < Tier.p0.half.toNat
  · rw [ite_eq_left c]
    obtain ⟨t1, t2⟩ := a1 c
    have Xb : |X| ≤ 152 := by
      have : |val t| ≤ 151 := abs_le.2 ⟨by linarith only [t1], by linarith only [t2]⟩
      linarith only [Xt, h, this]
    have dt : |val t - X| ≤ 25 / 10 ^ 12 * 152 := h.trans (mul_le_mul_of_nonneg_left Xb (by norm_num))
    have n := pow_near (dt.trans (by norm_num))
    obtain ⟨fE, eE⟩ := expV_spec .p0 m ft (by linarith only [t1]) (by linarith only [t2])
    simp only [εe] at eE
    have eV : (2 : ℝ) ^ val t = (2 : ℝ) ^ X * (2 : ℝ) ^ (val t - X) := by
      rw [← Mathri.Real.two_rpow_add]; congr 1; ring
    have top : (2 : ℝ) ^ val t ≤ 2 ^ 128 * (1 + 1 / 2 ^ 40) := by
      have a := Mathri.Real.two_rpow_le (show val t ≤ ((128 : ℤ) : ℝ) + 1 / 2 ^ 40 by push_cast; exact t2)
      rw [Mathri.Real.two_rpow_add, e128] at a
      refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 2 ^ 40 := ⟨_, rfl⟩
      have δ0 : 0 < δ := by rw [hδ]; positivity
      have b := (abs_le.1 (pow_near (d := δ) (by rw [abs_of_pos δ0, hδ]; norm_num))).2
      rw [abs_of_pos δ0] at b
      rw [← hδ]
      generalize (2 : ℝ) ^ δ = D at *
      linarith only [b, δ0]
    have low : (2 : ℝ) ^ (-160 : ℤ) ≤ (2 : ℝ) ^ X := by
      rw [← Mathri.Real.two_rpow_int]
      exact Mathri.Real.two_rpow_le (by push_cast; linarith only [(abs_le.1 Xb).1])
    have WV : |(2 : ℝ) ^ val t - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X * (696 / 1000 * (25 / 10 ^ 12 * 152)) := by
      rw [eV, show ∀ V D : ℝ, V * D - V = V * (D - 1) from fun _ _ => by ring, abs_mul, abs_of_pos V0]
      exact mul_le_mul_of_nonneg_left (n.trans (mul_le_mul_of_nonneg_left dt (by norm_num))) V0.le
    have W0 := Mathri.Real.two_rpow_pos (val t)
    refine n24_close m le_rfl fE low ?_ ?_
    · have s := abs_sub_le (val (expV .p0 m t)) ((2 : ℝ) ^ val t) ((2 : ℝ) ^ X)
      have w := (abs_le.1 WV).2
      linarith only [s, w, WV, eE, V0]
    · have w := (abs_le.1 eE).2
      linarith only [w, top, W0]
  · rw [ite_eq_right c]
    obtain ⟨f0, v0⟩ := dec (w := 0) (q := 0) (by decide +kernel)
    have lt0 : t < f64w 0 ↔ val t < 0 := by
      rw [lt_iff ft f0, show val (f64w 0) = ((0 : ℚ) : ℝ) from v0, Rat.cast_zero]
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases a2 c with b | b
    · rw [ite_eq_left (lt0.2 (by linarith only [b])), n24_zero, rnd_zero]
      have Xn : X ≤ -149 := by
        rcases le_total 0 X with g | g
        · rw [abs_of_nonneg g] at h1 h2; linarith only [b, h1, g]
        · rw [abs_of_nonpos g] at h1 h2; linarith only [b, h1, g]
      have e := Mathri.Real.two_rpow_le (x := X) (y := ((-149 : ℤ) : ℝ)) (by push_cast; exact Xn)
      rw [Mathri.Real.two_rpow_int] at e
      obtain ⟨fz, vz⟩ := of_toRat32' (v := w32 0) (q := 0) (by decide +kernel)
      refine .inl ⟨fz, ?_⟩
      rw [vz, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos V0]
      simp only [pL]
      rw [zpow_zero, one_mul]
      exact e.trans (ulp_low _).1
    · rw [ite_eq_right (fun g => by have := lt0.1 g; linarith only [this, b]), n24_inf, rnd_inf]
      have Xp : 0 ≤ X := by
        by_contra g
        have g := (not_le.1 g).le
        rw [abs_of_nonpos g] at h1 h2; linarith only [b, h2, g]
      rw [abs_of_nonneg Xp] at h1 h2
      refine inf_close le_rfl ?_
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = -(1 / 10 ^ 8) := ⟨_, rfl⟩
      have a := Mathri.Real.two_rpow_le (show ((128 : ℤ) : ℝ) + δ ≤ X by
        rw [hδ]; push_cast; linarith only [b, h2])
      rw [Mathri.Real.two_rpow_add, e128] at a
      have aδ : |δ| = 1 / 10 ^ 8 := by rw [hδ, abs_neg, abs_of_pos (by positivity)]
      have n := (abs_le.1 (pow_near (d := δ) (by rw [aδ]; norm_num))).1
      rw [aδ] at n
      generalize (2 : ℝ) ^ δ = D at *
      generalize (2 : ℝ) ^ X = V at *
      norm_num at a n ⊢
      linarith only [a, n]

/-- **`2^t` rounded to binary32**, in any mode. -/
theorem endV_spec (d : Tier) (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t) (tb : |val t| ≤ 2 ^ 200)
    (h : |val t - X| ≤ κt d * |X|) : Close32 (endV d m t) ((2 : ℝ) ^ X) (pL d) := by
  cases d
  · exact end0_spec m ft tb h
  · exact endL_spec _ (.inl rfl) m ft tb h
  · exact endL_spec _ (.inr rfl) m ft tb h

end Mathri.Pow.F32.Any.Lite
