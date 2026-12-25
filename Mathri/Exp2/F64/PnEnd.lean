/-
The end of the `pN` tiers of the binary64 `exp`, `exp10` and `exp2` on the table of the first stage of
`mathri_exp2_cr` (`Mathri.Exp2.F64.CR.QuickTable`): `t = 2^k·h` and `q` with `t + t·q ≈ Y`
(`PnKer`), then `y = fma(t, q, t)`, or `y = t + t·q` without FMA, is the rounding of a value `V` whose
distance to `Y` is known (`PnV`), so `y` is

* faithful when `q` takes in the rest `tr` of the table (`pnEnd_p0`);
* within 2 ulp without it (`pnEnd_p1`): `t` alone is within half a unit of `2^(k + j/512)`, which the
  kernel checks on the table (`pnTabOK`);
* within `2^p` ulp for a `q` of larger error (`pnEnd_pN`).
-/
module

public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.F64.EFT
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Err
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The table without its tails -/

/-- The check that `h` alone is within half a unit (and `10^-3` of it) of `h·(1 + r)`, and exact or away
from `1`. -/
def pnEntryOK (h r : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? h, ExecFloat.Binary.toRat? r with
  | some h, some r => decide (h * |r| ≤ 1001 / 1000 / 2 ^ 53) && (decide (r = 0) || decide (1001 / 1000 ≤ h))
  | _, _ => false

/-- `pnEntryOK` on the whole table. -/
def pnTabOK (T : List (BitVec 64)) : Bool :=
  pairsAll (fun a b j => pnEntryOK
    (ExecFloat.Binary.ofNatBits (a + BitVec.ofNat 64 (j * 2 ^ 43)).toNat)
    (ExecFloat.Binary.ofNatBits b.toNat)) T 0

private theorem pnEntry_spec {h r : Binary64} (hj : pnEntryOK h r = true) :
    val h * |val r| ≤ 1001 / 1000 / 2 ^ 53 ∧ (val r = 0 ∨ 1001 / 1000 ≤ val h) := by
  unfold pnEntryOK at hj
  generalize hv : ExecFloat.Binary.toRat? h = o at hj
  generalize hw : ExecFloat.Binary.toRat? r = o' at hj
  cases o with
  | none => exact absurd hj (by simp)
  | some a =>
  cases o' with
  | none => exact absurd hj (by simp)
  | some b =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj
    obtain ⟨h1, h2⟩ := hj
    have ha : val h = a := ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    have hb : val r = b := ExecFloat.Binary.toReal_of_toRat?_eq_some hw
    rw [ha, hb]
    refine ⟨?_, h2.imp (fun h => by rw [h]; norm_num) fun h => ?_⟩
    · have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
    · have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

/-- `t` and `q` with `t + t·q ≈ Y`: `t = 2^k·h` of the table, `h·(1 + r) ≈ A`, `Y = 2^k·A·(1 + E)`, and
`q` within `δ·2^-63` of `E + b·r` (`b = 1` with the tail, `0` without). -/
def PnKer (t q : Binary64) (Y δ b : ℝ) : Prop :=
  ∃ (k : ℤ) (h r A E : ℝ), Fin64 t ∧ Fin64 q ∧ val t = 2 ^ k * h ∧ -1013 ≤ k ∧ k ≤ 1013 ∧
    1 ≤ h ∧ h ≤ 1998 / 1000 ∧ |r| ≤ 1 / 2 ^ 53 ∧
    (h * |r| ≤ 1001 / 1000 / 2 ^ 53 ∧ (r = 0 ∨ 1001 / 1000 ≤ h)) ∧
    |h * (1 + r) - A| ≤ h * (1 + r) / 2 ^ 74 ∧ |E| ≤ 678 / 1000000 ∧ Y = 2 ^ k * A * (1 + E) ∧
    |val q - (E + b * r)| ≤ δ / 2 ^ 63

/-- **The lookup** for `PnKer`: `Y = 2^(n/512)·(1 + E)`. -/
theorem pnKer_of {T : List (BitVec 64)} (htab : quickTabOK (1 / 2 ^ 53) T = true)
    (hT : pnTabOK T = true) (w : ℕ) (n : ℤ) (hn1 : -518400 ≤ n) (hn2 : n ≤ 518400)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) {q : Binary64} {Y E δ b : ℝ}
    (fq : Fin64 q) (hE : |E| ≤ 678 / 1000000)
    (hY : ∀ (k : ℤ) (j : ℕ), n = 512 * k + j → Y = 2 ^ k * 2 ^ ((j : ℝ) / 512) * (1 + E))
    (hq : |val q - (E + b * val (quickTrF T (BitVec.ofNat 64 w)))| ≤ δ / 2 ^ 63) :
    PnKer (quickTF T (BitVec.ofNat 64 w)) q Y δ b := by
  obtain ⟨k, j, hj, hn, ft, fr, vt, vr⟩ := quickT_entry htab w n hn1 hn2 hmod
  obtain ⟨hl, hs⟩ := quickTab_spec htab
  obtain ⟨-, -, h1, h2, h3, hTj⟩ := hs j hj
  push_cast at h3
  have hh := pairsAll_get j hT (by omega)
  rw [Nat.zero_add] at hh
  rw [vr] at hq
  exact ⟨k, _, _, _, E, ft, fq, by rw [vt, mul_comm], by omega, by omega, h1, h2, h3,
    pnEntry_spec hh, hTj, hE, hY k j hn, hq⟩

/-! ## The value before the last rounding -/

/-- `y = RN(V)` with `V` within `(δ + 4)·2^-63·T + ρ` of `Y`, `T` in `[2^k, 2^(k+1)]` and `ρ` what the
table without its tails adds (none for `b = 1`). -/
def PnV (y : Binary64) (Y δ b : ℝ) : Prop :=
  ∃ (V T ρ : ℝ) (k : ℤ), Fin64 y ∧ val y = Model.roundAt fmt V ∧ -1013 ≤ k ∧ 2 ^ k ≤ T ∧ T ≤ 2 * 2 ^ k ∧
    9993 / 10000 * T ≤ Y ∧ |V - Y| ≤ (δ + 4) / 2 ^ 63 * T + ρ ∧
    (ρ = 0 ∨ b = 0 ∧ ρ ≤ 1001 / 1000 * (2 ^ k / 2 ^ 53) ∧ 2 ^ k ≤ Y)

private theorem pn_big {k : ℤ} (hk : k ≤ 1013) : (2 : ℝ) ^ k * 4 ≤ 2 ^ (1023 : ℤ) := by
  have h1 : (2 : ℝ) ^ k ≤ 2 ^ (1013 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
  have h2 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1013 : ℤ) * 2 ^ (10 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  rw [h2]
  have h3 := two_zpow_pos 1013
  norm_num at h1 h3 ⊢
  linarith only [h1, h3]

private theorem pn_eta {k : ℤ} (hk : -1013 ≤ k) : η ≤ (2 : ℝ) ^ k / 2 ^ 62 := by
  have h1 : η = 2 ^ (-1013 : ℤ) / 2 ^ 62 := by unfold η; norm_num
  rw [h1]
  exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hk) (by norm_num)

/-- What a `PnKer` says of `t·q + t`. -/
theorem pnKer_V {t q : Binary64} {Y δ b : ℝ} (h : PnKer t q Y δ b) (hb : b = 0 ∨ b = 1)
    (hδ : δ ≤ 1000000) :
    ∃ (ρ : ℝ) (k : ℤ), Fin64 t ∧ Fin64 q ∧ -1013 ≤ k ∧ k ≤ 1013 ∧ 2 ^ k ≤ val t ∧ val t ≤ 2 * 2 ^ k ∧
      9993 / 10000 * val t ≤ Y ∧ |val q| ≤ 1001 / 1000000 ∧
      |val t * val q + val t - Y| ≤ (δ + 7 / 10) / 2 ^ 63 * val t + ρ ∧
      (ρ = 0 ∨ b = 0 ∧ ρ ≤ 1001 / 1000 * (2 ^ k / 2 ^ 53) ∧ 2 ^ k ≤ Y) := by
  obtain ⟨k, h, r, A, E, ft, fq, vt, hk1, hk2, h1, h2, hr, ⟨h3, h4⟩, hT, hE, hY, hq⟩ := h
  have hk := two_zpow_pos k
  have hh : 0 < h := by linarith only [h1]
  have hq' : |(val q + (1 - b) * r) - (E + r)| ≤ δ / 2 ^ 63 := by
    rw [show (val q + (1 - b) * r) - (E + r) = val q - (E + b * r) by ring]; exact hq
  obtain ⟨hqa, hV⟩ := quickV_err hk h1 hr hT hE hq' hδ
  have hbr : |(1 - b) * r| ≤ 1 / 2 ^ 53 := by
    rcases hb with rfl | rfl
    · rw [sub_zero, one_mul]; exact hr
    · rw [sub_self, zero_mul, abs_zero]; positivity
  have ht0 : 0 < 2 ^ k * h := mul_pos hk hh
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨T1, T2⟩ := abs_le.1 hT
  obtain ⟨E1, E2⟩ := abs_le.1 hE
  -- `A·(1 + E)` against `h`
  have hA1 : h * (1 - 1 / 2 ^ 52) ≤ A := by nlinarith only [T2, r1, hh]
  have hAE : h * (99932 / 100000) ≤ A * (1 + E) := by
    have : h * (1 - 1 / 2 ^ 52) * (1 - 678 / 1000000) ≤ A * (1 + E) :=
      mul_le_mul hA1 (by linarith only [E1]) (by norm_num)
        ((mul_nonneg hh.le (by norm_num)).trans hA1)
    linarith only [this, hh]
  have hYl : 2 ^ k * h * (99932 / 100000) ≤ Y := by
    rw [hY, mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hAE hk.le
  refine ⟨if r = 0 then 0 else (1 - b) * (2 ^ k * h * |r|), k, ft, fq, hk1, hk2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vt]; exact le_mul_of_one_le_right hk.le h1
  · rw [vt, mul_comm 2]; exact mul_le_mul_of_nonneg_left (by linarith only [h2]) hk.le
  · rw [vt]; linarith only [hYl, ht0]
  · have := abs_sub (val q + (1 - b) * r) ((1 - b) * r)
    rw [add_sub_cancel_right] at this
    linarith only [this, hqa, hbr]
  · rw [vt, hY]
    have e : 2 ^ k * h * val q + 2 ^ k * h - 2 ^ k * A * (1 + E) =
        (2 ^ k * h * (val q + (1 - b) * r) + 2 ^ k * h - 2 ^ k * A * (1 + E)) -
          (1 - b) * (2 ^ k * h * r) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add hV ?_)
    split_ifs with h0
    · rw [h0]; simp
    · have hb0 : 0 ≤ 1 - b := by rcases hb with rfl | rfl <;> norm_num
      rw [abs_mul, abs_of_nonneg hb0, abs_mul, abs_of_pos ht0]
  · split_ifs with h0
    · exact .inl rfl
    · rcases hb with rfl | rfl
      · refine .inr ⟨rfl, ?_, ?_⟩
        · have := mul_le_mul_of_nonneg_left h3 hk.le
          linarith only [this]
        · have := mul_le_mul_of_nonneg_left (h4.resolve_left h0) hk.le
          linarith only [this, hYl, hk]
      · exact .inl (by ring)

/-- **`fma(t, q, t)`.** -/
theorem pnV_fma {t q : Binary64} {Y δ b : ℝ} (h : PnKer t q Y δ b) (hb : b = 0 ∨ b = 1)
    (hδ : δ ≤ 1000000) : PnV (ExecFloat.Binary.fma t q t) Y δ b := by
  obtain ⟨ρ, k, ft, fq, hk1, hk2, t1, t2, hY, hq, hV, hρ⟩ := pnKer_V h hb hδ
  have hk := two_zpow_pos k
  have hbig := pn_big hk2
  have hm : |val t * val q| ≤ 2 * 2 ^ k * (1001 / 1000000) :=
    pm (by rw [abs_of_pos (hk.trans_le t1)]; exact t2) hq
  have fy : Fin64 (ExecFloat.Binary.fma t q t) := fma_fin ft fq ft (by
    obtain ⟨m1, m2⟩ := abs_le.1 hm
    rw [abs_le]; constructor <;> linarith only [m1, m2, t1, t2, hk, hbig])
  refine ⟨_, val t, ρ, k, fy, fma_val fy, hk1, t1, t2, hY, hV.trans ?_, hρ⟩
  have : (δ + 7 / 10) / 2 ^ 63 * val t ≤ (δ + 4) / 2 ^ 63 * val t :=
    mul_le_mul_of_nonneg_right (by linarith) (hk.le.trans t1)
  linarith only [this]

/-- The product `t·q` alone, rounded: what `t + t·q` without FMA adds to `t`. -/
theorem pnKer_prod {t q : Binary64} {Y δ b : ℝ} (h : PnKer t q Y δ b) (hb : b = 0 ∨ b = 1)
    (hδ : δ ≤ 1000000) :
    ∃ (ρ : ℝ) (k : ℤ), Fin64 t ∧ Fin64 q ∧ -1013 ≤ k ∧ k ≤ 1013 ∧ 2 ^ k ≤ val t ∧ val t ≤ 2 * 2 ^ k ∧
      9993 / 10000 * val t ≤ Y ∧ |val q| ≤ 1001 / 1000000 ∧ Fin64 (t * q) ∧
      |val (t * q)| ≤ 11 / 10000 * val t ∧
      |val t + val (t * q) - Y| ≤ (δ + 4) / 2 ^ 63 * val t + ρ ∧
      (ρ = 0 ∨ b = 0 ∧ ρ ≤ 1001 / 1000 * (2 ^ k / 2 ^ 53) ∧ 2 ^ k ≤ Y) := by
  obtain ⟨ρ, k, ft, fq, hk1, hk2, t1, t2, hY, hq, hV, hρ⟩ := pnKer_V h hb hδ
  have hk := two_zpow_pos k
  have hbig := pn_big hk2
  have hη := pn_eta hk1
  have hm : |val t * val q| ≤ val t * (1001 / 1000000) :=
    pm (abs_of_pos (hk.trans_le t1)).le hq
  have fm : Fin64 (t * q) := mul_fin ft fq (by
    refine hm.trans ?_
    linarith only [t2, hk, hbig])
  have em := roundAt_err (val t * val q)
  rw [← mul_val fm, u_val] at em
  have ha := abs_le_of_sub em
  refine ⟨ρ, k, ft, fq, hk1, hk2, t1, t2, hY, hq, fm, ?_, ?_, hρ⟩
  · linarith only [ha, hm, hη, t1, hk]
  · rw [show val t + val (t * q) - Y =
      (val (t * q) - val t * val q) + (val t * val q + val t - Y) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [em, hV, hm, hη, t1, hk]

/-- **`t + t·q`**, without FMA. -/
theorem pnV_add {t q : Binary64} {Y δ b : ℝ} (h : PnKer t q Y δ b) (hb : b = 0 ∨ b = 1)
    (hδ : δ ≤ 1000000) : PnV (t + t * q) Y δ b := by
  obtain ⟨ρ, k, ft, fq, hk1, hk2, t1, t2, hY, -, fm, hm, hV, hρ⟩ := pnKer_prod h hb hδ
  have hk := two_zpow_pos k
  have hbig := pn_big hk2
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have fy : Fin64 (t + t * q) := add_fin ft fm (by
    rw [abs_le]; constructor <;> linarith only [m1, m2, t1, t2, hk, hbig])
  exact ⟨_, val t, ρ, k, fy, add_val fy, hk1, t1, t2, hY, hV, hρ⟩

/-- What a `PnKer` with the table's tails says of `t` and `q`, for the scaled ends (`Mathri.Exp2.F64.Scaled`). -/
theorem pnKer_scl {t q : Binary64} {Y δ : ℝ} (h : PnKer t q Y δ 1) (hδ : δ ≤ 1000000) :
    Fin64 t ∧ Fin64 q ∧ (2 : ℝ) ^ (-1021 : ℤ) ≤ val t ∧ val t ≤ 2 ^ (1021 : ℤ) ∧
      |val q| ≤ 1001 / 1000000 ∧ |val t * val q + val t - Y| ≤ (δ + 7 / 10) / 2 ^ 63 * val t := by
  obtain ⟨ρ, k, ft, fq, hk1, hk2, t1, t2, -, hq, hV, hρ⟩ := pnKer_V h (.inr rfl) hδ
  rw [hρ.resolve_right fun h => absurd h.1 one_ne_zero, add_zero] at hV
  refine ⟨ft, fq, (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans t1, t2.trans ?_, hq, hV⟩
  rw [← zpow_one_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-! ## The errors in ulp -/

private theorem ulp_low {Y : ℝ} (hY : 0 ≤ Y) : Y / 2 ^ 53 ≤ ulp Y := by
  have := ulp_ge Y
  rw [abs_of_nonneg hY, zpow_neg] at this
  norm_num at this ⊢; linarith only [this]

/-- **Faithful**, with the table's tails. -/
theorem pnEnd_p0 {y : Binary64} {Y δ : ℝ} (h : PnV y Y δ 1) (hδ : δ ≤ 250) :
    Fin64 y ∧ |val y - Y| ≤ 2 ^ (0 : ℤ) * ulp Y := by
  obtain ⟨V, T, ρ, k, fy, vy, -, t1, -, hY, hV, hρ⟩ := h
  have hk := two_zpow_pos k
  have hρ0 : ρ = 0 := hρ.resolve_right fun h => absurd h.1 one_ne_zero
  have hT : 0 < T := hk.trans_le t1
  rw [vy, zpow_zero, one_mul]
  refine ⟨fy, faithful (hV.trans ?_)⟩
  have h1 := ulp_low (Y := Y) (by linarith only [hY, hT])
  have h2 : (δ + 4) / 2 ^ 63 * T ≤ 254 / 2 ^ 63 * T :=
    mul_le_mul_of_nonneg_right (by linarith) hT.le
  rw [hρ0]
  linarith only [h1, h2, hY, hT]

/-- **Within 2 ulp**, without the tails. -/
theorem pnEnd_p1 {y : Binary64} {Y δ b : ℝ} (h : PnV y Y δ b) (hδ : δ ≤ 240) :
    Fin64 y ∧ |val y - Y| ≤ 2 ^ (1 : ℤ) * ulp Y := by
  obtain ⟨V, T, ρ, k, fy, vy, -, t1, t2, hY, hV, hρ⟩ := h
  have hk := two_zpow_pos k
  have hT : 0 < T := hk.trans_le t1
  have hY0 : 0 < Y := by linarith only [hY, hT]
  have h1 := ulp_low hY0.le
  have h2 : (δ + 4) / 2 ^ 63 * T ≤ 244 / 2 ^ 63 * T :=
    mul_le_mul_of_nonneg_right (by linarith) hT.le
  have hc : |V - Y| ≤ 3 / 4 * ulp Y := by
    rcases hρ with h0 | ⟨-, h0, h3⟩
    · rw [h0] at hV; linarith only [hV, h1, h2, hY, hT]
    · have h4 := ulp_ge_pow (v := Y) (E := k) (by rwa [abs_of_pos hY0])
      rw [zpow_sub₀ (by norm_num), show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_cast] at h4
      linarith only [hV, h0, h2, h4, t2, hk]
  refine ⟨fy, ?_⟩
  rw [vy, zpow_one]
  have h5 := round_nearest (onGrid_roundAt Y) V
  have h6 : |Model.roundAt fmt Y - Y| ≤ ulp Y / 2 :=
    (Model.abs_roundAt_sub_le fmt Y).trans (le_of_eq rfl)
  have h7 := abs_sub_le (Model.roundAt fmt Y) Y V
  rw [abs_sub_comm Y V] at h7
  have h8 := abs_sub_le (Model.roundAt fmt V) V Y
  linarith only [hc, h5, h6, h7, h8]

/-- **Within `2^p` ulp.** -/
theorem pnEnd_pN {y : Binary64} {Y δ b : ℝ} {p : ℕ} (h : PnV y Y δ b) (h0 : 0 ≤ δ)
    (hδ : (δ + 1036) * (1001 / 1000) + 1026 ≤ 2 ^ p * 1024) (hδ' : δ ≤ 1000000) :
    Fin64 y ∧ |val y - Y| ≤ 2 ^ (p : ℤ) * ulp Y := by
  obtain ⟨V, T, ρ, k, fy, vy, hk1, t1, t2, hY, hV, hρ⟩ := h
  have hk := two_zpow_pos k
  have hT : 0 < T := hk.trans_le t1
  have hY0 : 0 < Y := by linarith only [hY, hT]
  have h1 := ulp_low hY0.le
  have hη := pn_eta hk1
  have hρ' : ρ ≤ 1026 / 2 ^ 63 * T := by
    rcases hρ with h0 | ⟨-, h0, -⟩
    · rw [h0]; positivity
    · linarith only [h0, t1, hk]
  have hTY : T ≤ 10007006 / 10000000 * Y := by linarith only [hY, hY0]
  have e1 : (δ + 4) / 2 ^ 63 * T + ρ ≤ (δ + 1030) / 2 ^ 63 * (10007006 / 10000000 * Y) := by
    have := mul_le_mul_of_nonneg_left hTY (by positivity : 0 ≤ (δ + 1030) / 2 ^ 63)
    linarith only [this, hρ']
  have e2 : (δ + 1030) / 2 ^ 63 * (10007006 / 10000000 * Y) ≤ Y / 1000000 := by
    have := mul_le_mul_of_nonneg_right hδ' hY0.le
    linarith only [this, hY0]
  have e3 := roundAt_err V
  rw [u_val] at e3
  have e4 : |V| ≤ Y + Y / 1000000 := by
    have := abs_le_of_sub hV
    rw [abs_of_pos hY0] at this
    linarith only [this, e1, e2]
  refine ⟨fy, ?_⟩
  rw [vy, zpow_natCast]
  have e5 := abs_sub_le (Model.roundAt fmt V) V Y
  have e6 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ p)
  have e7 := mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ Y / 2 ^ 63)
  refine le_trans ?_ e6
  have e8 : (2 : ℝ) ^ p * (Y / 2 ^ 53) = 2 ^ p * 1024 * (Y / 2 ^ 63) := by ring
  rw [e8]
  refine le_trans ?_ e7
  have e9 : 0 ≤ δ * Y := mul_nonneg h0 hY0.le
  linarith only [e1, e3, e4, e5, hV, hη, t1, hTY, hY0, e9]

end Mathri.Exp2
