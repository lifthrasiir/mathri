/-
The kernel of `mathri_exp2m1f_cr` on the table of `2^(j/128)` with a low word (docs/exp2m1f.md), for
`2^-7 ≤ |x| < 24` and in any rounding mode:

    s = x + 1.5·2^16;  r = x - (s - 1.5·2^16)       in binary32, exact: k/128 within 1/128 of x
    te = 2^(k/128) from the table;  w0 = fma(r, LN2, TL)
    y = fma(te, fma(r², p(r), w0), te - 1)          `Mathri.FastM.tail7F`

`y` is within `11·2^-52·|2^x - 1|` of `2^x - 1` (`kF_spec`) and exact at the integers (`kF_int`), so that
the axiom `Mathri.TMD.exp2m1f_cell` (margin `2^-47·|2^x - 1|` from `2^-7` up) decides every input it does
not list; those it lists are evaluated in each mode (`fast_spec`).
-/
module

public import Mathri.Exp2.F32.CR.CellKer
public import Mathri.Exp2.F32.CR.Tab128
public import Mathri.Exp2.F32.CR.Tail7
public import Mathri.Exp2m1.F32.CR.Tab
public import Mathri.Exp2m1.F32.CR.Spec
import Mathri.Exp2.F32.CR.M1
import Mathri.F32.CellNeg
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Special
import Mathri.F64.Err
import Mathri.F64.ModeRound
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- The fast path: `2^-7 ≤ |x| < 24`. -/
def range : Range := ⟨0x3c000000, 0x41c00000, 0⟩

/-- `log 2` in binary64. -/
def wL64 : ℕ := 0x3fe62e42fefa39ef

/-- The kernel in the mode `m`. -/
noncomputable def kF (m : Mode) (x : Binary32) : Binary64 :=
  let s := redS m 7 x
  let r := extM m (redR m 7 x)
  tail7F m CE2 (teF T7 45 s) (fma64M m r (f64w wL64) (tlF TL7 s)) r

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def kIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "s = x + 1.5*2^16, so s - 1.5*2^16 = k/128, within 1/128 of x") <|
  .let_ "s" (.add (v# 1) (.f32 (FastM.wBig 7)))
  (.note (.rem "r = x - k/128, exact") <|
    .let_ "r" (.ext (.sub (v# 2) (.sub (v# 0) (.f32 (FastM.wBig 7)))))
  (.note (.rem "\nte = 2^(k/128) from the table (double), TL its relative correction") <|
    .let_ "te" (teIR T7 45 (v# 1))
  (.note (.rem "w0 = r*log 2 + TL; then y = te - 1 + te*(w0 + r^2*p(r)) ~ 2^x - 1") <|
    .let_ "w0" (.fma64 (v# 1) (.f64 wL64) (tlIR TL7 (v# 2))) (tail7IR CE2))))

theorem kIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kF m x := (rfl)

private theorem l64 : Fin64 (f64w wL64) ∧
    val (f64w wL64) = 6243314768165359 / 9007199254740992 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wL64) (q := 6243314768165359 / 9007199254740992)
    (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

/-- The reduction: `x = k/128 + r`. -/
private theorem red (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 7 ≤ |F32.val x|)
    (hhi : |F32.val x| < 24) : ∃ k : ℤ, |k| ≤ 3073 ∧
      (ExecFloat.Binary.toNatBits (redS m 7 x) : ℤ) = FastM.wBig 7 + k ∧
      Fin64 (extM m (redR m 7 x)) ∧ val (extM m (redR m 7 x)) = F32.val x - k / (2 ^ 7 : ℕ) ∧
      |val (extM m (redR m 7 x))| ≤ 1 / 128 ∧ (∀ i : ℤ, F32.val x = i → k = 128 * i) := by
  have e7 : (2 : ℝ) ^ (-((7 : ℕ) : ℤ)) = 1 / 128 := by norm_num
  obtain ⟨k, -, hb, hrf, hrv, hra, hki⟩ := redAdd_spec m (b := 7) (by norm_num) hx
    (by rw [e7]; linarith only [hlo]) (by linarith only [hhi])
  obtain ⟨ef, ev⟩ := extM_spec m hrf
  rw [e7] at hrv hra
  have hrv' : F32.val (redR m 7 x) = F32.val x - k / (2 ^ 7 : ℕ) := by rw [hrv]; push_cast; ring
  refine ⟨k, ?_, hb, ef, ev.trans hrv', by rw [ev]; exact hra, fun i hi => ?_⟩
  · rw [hrv, abs_le] at hra
    have h1 := abs_lt.1 hhi
    have a1 : (k : ℝ) < 3074 := by linarith only [hra.1, h1.2]
    have a2 : (-3074 : ℝ) < k := by linarith only [hra.2, h1.1]
    have a1' : k < 3074 := by exact_mod_cast a1
    have a2' : -3074 < k := by exact_mod_cast a2
    rw [abs_le]; constructor <;> omega
  · exact hki (128 * i) (by rw [hi]; push_cast; ring)

/-- `w0 = fma(r, LN2, TL)`, one rounding. -/
private theorem w0_err (m : Mode) {r l : Binary64} (hr : Fin64 r) (hra : |val r| ≤ 1 / 128)
    (hl : Fin64 l) (hla : |val l| ≤ 505 / 1000 / 2 ^ 52) :
    Fin64 (fma64M m r (f64w wL64) l) ∧ |val (fma64M m r (f64w wL64) l) -
      (6243314768165359 / 9007199254740992 * val r + val l)| ≤
        2 * u * |6243314768165359 / 9007199254740992 * val r + val l| + 2 * η := by
  obtain ⟨lf, lv⟩ := l64
  have e : 6243314768165359 / 9007199254740992 * val r + val l =
      val r * val (f64w wL64) + val l := by rw [lv]; ring
  rw [e]
  exact fmaM_err' m hr lf hl (by
    rw [lv]
    have h1 := pm hra (show |(6243314768165359 / 9007199254740992 : ℝ)| ≤ 1 by
      rw [abs_le]; constructor <;> norm_num)
    have n : (1 : ℝ) / 128 * 1 + 505 / 1000 / 2 ^ 52 ≤ 1 := by norm_num
    refine ((abs_add_le _ _).trans ?_).trans (one_le_zpow₀ (by norm_num) (by norm_num))
    linarith only [h1, hla, n])

/-- **The kernel**: within `11·2^-52·|2^x - 1|` of `2^x - 1`. -/
theorem kF_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 7 ≤ |F32.val x|)
    (hhi : |F32.val x| < 24) :
    Fin64 (kF m x) ∧ |val (kF m x) - ((2 : ℝ) ^ F32.val x - 1)| ≤
      11 / 2 ^ 52 * |(2 : ℝ) ^ F32.val x - 1| := by
  obtain ⟨k, hk, hb, hrf, hrv, hra, -⟩ := red m hx hlo hhi
  have hk' := abs_le.1 hk
  obtain ⟨tlf, tlb, -⟩ := tl_spec TL7_ok hb
  obtain ⟨wf, we⟩ := w0_err m hrf hra tlf tlb
  obtain ⟨yf, ye⟩ := tail7_spec m T7_ok TL7_ok CE2_ok (R := 1 / 128) CE2_poly (by norm_num) ln2_near
    (by norm_num) (by unfold Mathri.Real.ln2Lo; push_cast; rw [abs_of_pos (by norm_num)]; norm_num)
    (by rw [abs_of_pos (by norm_num)]; norm_num) hb (by omega) (by omega) hrf hra wf we
  refine ⟨yf, ?_⟩
  obtain ⟨hL0, hL1⟩ := Mathri.Real.ln2_mem
  have n0 : (693 / 1000 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) := by
    unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have n1 : ((Mathri.Real.ln2Hi : ℚ) : ℝ) ≤ 694 / 1000 := by
    unfold Mathri.Real.ln2Hi; push_cast; norm_num
  have hLa : |Real.log 2| ≤ 694 / 1000 := by
    rw [abs_of_nonneg (by linarith only [hL0, n0])]; linarith only [hL1, n1]
  set r := val (extM m (redR m 7 x))
  set X := F32.val x
  have hX0 : X ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have hL2 : 0 < Real.log 2 := by linarith only [hL0, n0]
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 7 : ℕ)) * Real.exp (Real.log 2 * r) =
      Real.exp (X * Real.log 2) := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add, hrv]; congr 1; ring
  have ht' : |Real.log 2 * r| ≤ 1 / 180 := by
    have := pm hLa hra
    linarith only [this]
  have h := m1_finish (D := 0) (Mathri.Real.two_rpow_pos _) e le_rfl (by norm_num) ht'
    (by rw [sub_self, abs_zero, zero_div]) (exp_le_expm1 (mul_ne_zero hX0 hL2.ne')) ye
  rw [Mathri.Real.two_rpow_eq]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hq : 1 / |X * Real.log 2| ≤ 185 := by
    rw [div_le_iff₀ (abs_pos.2 (mul_ne_zero hX0 hL2.ne')), abs_mul, abs_of_pos hL2]
    have := mul_le_mul hlo (show (693 : ℝ) / 1000 ≤ Real.log 2 by linarith only [hL0, n0])
      (by norm_num) (abs_nonneg _)
    linarith only [this]
  linarith only [hq]

/-- At an integer the kernel is exact. -/
theorem kF_int (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 7 ≤ |F32.val x|)
    (hhi : |F32.val x| < 24) {i : ℤ} (hi : F32.val x = i) :
    Fin64 (kF m x) ∧ val (kF m x) = (2 : ℝ) ^ F32.val x - 1 := by
  obtain ⟨k, hk, hb, hrf, hrv, hra, hki⟩ := red m hx hlo hhi
  have hk' := abs_le.1 hk
  have hki := hki i hi
  have he : k / 2 ^ 7 = i := by norm_num; omega
  have hj : (k % 2 ^ 7).toNat = 0 := by norm_num; omega
  obtain ⟨tf, tv⟩ := te_spec T7_ok (.inl rfl) hb (by omega) (by omega)
  rw [hj, he, T7_zero, one_mul] at tv
  rw [show (52 : ℕ) - 7 = 45 from rfl] at tf tv
  have h0 : val (extM m (redR m 7 x)) = 0 := by rw [hrv, hi, hki]; push_cast; ring
  have hl0 : Fin64 (tlF TL7 (redS m 7 x)) ∧ val (tlF TL7 (redS m 7 x)) = 0 := by
    have e : tlF TL7 (redS m 7 x) = ExecFloat.Binary.ofNatBits (TL7.getD 0 0).toNat := by
      rw [tlF_eq TL7_ok hb, hj]
    rw [e]
    obtain ⟨a, b⟩ := of_decodes (w := (TL7.getD 0 0).toNat) (q := 0) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  have hi1 : |i| ≤ 23 := by
    have : |(i : ℝ)| < 24 := by rw [← hi]; exact hhi
    have : |i| < 24 := by rw [← Int.cast_abs] at this; exact_mod_cast this
    omega
  have hi2 := abs_le.1 hi1
  -- `2^i - 1` is a binary64
  have hg : OnGrid ((2 : ℝ) ^ i - 1) := by
    refine ⟨2 ^ (i + 23).toNat - 2 ^ 23, -23, ?_, ?_, by norm_num⟩
    · have e1 : (2 : ℝ) ^ i = 2 ^ (i + 23).toNat * 2 ^ (-23 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      rw [e1]; push_cast; rw [sub_mul]; congr 1; norm_num
    · have h1 : (2 : ℤ) ^ (i + 23).toNat ≤ 2 ^ 46 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (0 : ℤ) < 2 ^ (i + 23).toNat := by positivity
      rw [abs_lt]; constructor <;> omega
  obtain ⟨yf, yv⟩ := tail7_zero m CE2_ok tf (by
    rw [tv, abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)) hrf h0 hl0.1 hl0.2 l64.1 (by rw [tv]; exact hg)
  exact ⟨yf, by
    show val (tail7F m CE2 (teF T7 45 (redS m 7 x)) _ _) = _
    rw [yv, tv, hi, Mathri.Real.two_rpow_int]⟩

/-- What the axiom says of the kernel, but for the integers. -/
theorem fast_cell (m : Mode) {near : List (ℕ × ℕ)} (hax : Mathri.TMD.Exp2m1fCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 7 ≤ |F32.val x|) (hhi : |F32.val x| < 24) (hi : ¬ ∃ i : ℤ, F32.val x = i) :
    CellKer true near x ((2 : ℝ) ^ F32.val x - 1) (kF m x) := by

  have h0 : F32.val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have hp := Mathri.Real.two_rpow_pos (F32.val x)
  obtain ⟨h1, h2⟩ := abs_lt.1 hhi
  have hv : (2 : ℝ) ^ F32.val x ≤ 2 ^ (24 : ℤ) := by
    rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le (by push_cast; exact h2.le)
  have hv1 : |(2 : ℝ) ^ F32.val x - 1| ≤ 2 ^ (25 : ℤ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hp, abs_one]
    exact (add_le_add_left hv 1).trans (by norm_num)
  have hz : (2 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 2
  have hneg : (2 : ℝ) ^ F32.val x - 1 < 0 ↔ F32.val x < 0 := by
    rw [sub_neg, ← hz]
    exact Real.rpow_lt_rpow_left_iff (by norm_num)
  have hv0 : (2 : ℝ) ^ F32.val x - 1 ≠ 0 := by
    rcases h0.lt_or_gt with hn | hn
    · exact (hneg.2 hn).ne
    · have := Mathri.Real.two_rpow_lt hn
      rw [hz] at this; exact (sub_pos.2 this).ne'
  obtain ⟨yf, ye⟩ := kF_spec m hx hlo hhi
  have hc := hax x hx (by linarith only [h1]) (by linarith only [h2]) h0
    (fun k _ hk => hi ⟨k, hk⟩)
  unfold Mathri.TMD.exp2m1fCellB at hc
  rw [ite_eq_right (not_lt.2 ((by norm_num : (1 : ℝ) / 128 = 1 / 2 ^ 7).le.trans hlo))] at hc
  exact ⟨1 / 2 ^ 47, 11 / 2 ^ 52, sgn_iff hx h0 hneg, hv0,
    hv1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)), by norm_num, by norm_num, hc, yf, ye⟩

/-- **The fast path rounds correctly**, from the axiom and the checks of the listed inputs. -/
theorem fast_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range true kF near hard) (hax : Mathri.TMD.Exp2m1fCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hR : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    F32.IsRound m ((2 : ℝ) ^ F32.val x - 1) (rndM m (kF m x)) := by
  rw [show F32.wordAbs32 range.lo = 1 / 2 ^ 7 by unfold range F32.wordAbs32; norm_num] at hlo
  rw [show F32.wordAbs32 range.hi = 24 by unfold range F32.wordAbs32; norm_num] at hhi
  have h0 : F32.val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have hp := Mathri.Real.two_rpow_pos (F32.val x)
  obtain ⟨h1, h2⟩ := abs_lt.1 hhi
  have hv : (2 : ℝ) ^ F32.val x ≤ 2 ^ (24 : ℤ) := by
    rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le (by push_cast; exact h2.le)
  have hv1 : |(2 : ℝ) ^ F32.val x - 1| ≤ 2 ^ (25 : ℤ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hp, abs_one]
    exact (add_le_add_left hv 1).trans (by norm_num)
  have hz : (2 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 2
  have hneg : (2 : ℝ) ^ F32.val x - 1 < 0 ↔ F32.val x < 0 := by
    rw [sub_neg, ← hz]
    exact Real.rpow_lt_rpow_left_iff (by norm_num)
  have hv0 : (2 : ℝ) ^ F32.val x - 1 ≠ 0 := by
    rcases h0.lt_or_gt with hn | hn
    · exact (hneg.2 hn).ne
    · have := Mathri.Real.two_rpow_lt hn
      rw [hz] at this; exact (sub_pos.2 this).ne'
  by_cases hi : ∃ i : ℤ, F32.val x = i
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨yf, yv⟩ := kF_int m hx hlo hhi hi
    have hM : |val (kF m x)| ≤ F32.maxR := by
      rw [yv]; refine hv1.trans ?_
      rw [F32.maxR, F32.posMax_eq]; norm_num
    rcases hv0.lt_or_gt with hn | hn
    · exact rndM_isRound_neg m yf (yv ▸ hn) (abs_le.1 hM).1 hn (by rw [yv])
    · exact rndM_isRound m yf (yv ▸ hn) (abs_le.1 hM).2 hn (by rw [yv])
  · exact (fast_cell m hax hx hlo hhi hi).isRound h hR

/-- **The program**: the fast path in front of a program that keeps the promise in the mode `m`. -/
theorem fn_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range true kF near hard) (hax : Mathri.TMD.Exp2m1fCell near) {slow : Fn1}
    (hs : Exp2m1Spec32RM m (slow.runM m)) (name : String) :
    Exp2m1Spec32RM m ((fastFn range kIR slow name).runM m) := by
  have hR : range.ok := by unfold Range.ok range; norm_num
  have hK := fun ux x => kIR_evalM m ux x
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · exact fastFn_spec hR hK (P := fun x y => F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m ((2 : ℝ) ^ F32.val x - 1) y)
      (fun x hx => hs.1 x hx) (fun x hx hr hlo hhi _ _ => fast_spec m h hax hx hr hlo hhi) x hx
  · rw [fastFn_nan hR hK slow name hx]; exact hs.2.1 x hx
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.1
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.2.1
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.2.2.1
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.2.2.2

end Mathri.Exp2m1.Tab
