/-
The kernel of `mathri_exp10m1f_cr` on the table of `2^(j/128)` with a low word (docs/exp10m1f.md), for
`2^-6 ≤ |x| < 7.5` and in any rounding mode, but at the `x` of at most three significant bits, among
them the integers `1 … 7`, whose `10^x - 1` is a binary32:

    s = fma(x, C32, 1.5·2^16);  kd = s - 1.5·2^16      in binary32: k/128 within 1/128 of x·C32
    r = fma(-kd, L64, x)                             x - (k/128)·log10 2
    te = 2^(k/128) from the table;  w0 = fma(r, B64, TL)
    y = fma(te, fma(r², p(r), w0), te - 1)           `Mathri.FastM.tail7F`

`C32` is `log2 10`, `L64` `log10 2` and `B64` `log 10`. `y` is within `5·2^-52·|10^x - 1|` of `10^x - 1`
(`kF_spec`), so that the axiom `Mathri.TMD.exp10m1f_cell` (margin `2^-49·|10^x - 1|` from `2^-6` up) decides
every input it does not list; those it lists are evaluated in each mode (`fast_spec`).
-/
module

public import Mathri.Exp2.F32.CR.CellKer
public import Mathri.Exp2.F32.CR.RedInv
public import Mathri.Exp2.F32.CR.Tab128
public import Mathri.Exp2.F32.CR.Tail7
public import Mathri.Exp10m1.F32.CR.Tab
public import Mathri.Exp10m1.F32.CR.Spec
import Mathri.Exp2.F32.CR.M1
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Special
import Mathri.F64.Err
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10m1.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- The fast path: `2^-6 ≤ |x| < 7.5`, and one of the low 21 bits of the word set. -/
def range : Range := ⟨0x3c800000, 0x40f00000, 0x1fffff#32⟩

/-- `log2 10` in binary32, `log10 2` and `log 10` in binary64. -/
def wC32 : ℕ := 0x40549a78
def wL64 : ℕ := 0x3fd34413509f79ff
def wB64 : ℕ := 0x40026bb1bbb55516

/-- The kernel in the mode `m`. -/
noncomputable def kF (m : Mode) (x : Binary32) : Binary64 :=
  let s := redFS m 7 wC32 x
  let r := redInvF m 7 wL64 x s
  tail7F m CE10 (teF T7 45 s) (fma64M m r (f64w wB64) (tlF TL7 s)) r

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def kIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "Kernel: k/128 = x*log2(10) rounded, by adding 1.5*2^16 in binary32.") <|
  .let_ "s" (.fma (v# 1) (.f32 wC32) (.f32 (FastM.wBig 7)))
  (.note (.rem "r = x - (k/128)*log10(2) by one FMA in binary64.") <|
    .let_ "r" (.fma64 (.neg64 (.ext (.sub (v# 0) (.f32 (FastM.wBig 7))))) (.f64 wL64) (.ext (v# 2)))
  (.note (.rem "te = 2^(k/128) by table and exponent; TL(k) is its relative low word.") <|
    .let_ "te" (teIR T7 45 (v# 1))
  (.note (.rem "The result is (te - 1) + te*(w0 + r^2*p(r)), with w0 = r*log(10) + TL.") <|
    .let_ "w0" (.fma64 (v# 1) (.f64 wB64) (tlIR TL7 (v# 2))) (tail7IR CE10))))

theorem kIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kF m x := (rfl)

private theorem c32 : F32.Fin32 (f32w wC32) ∧ F32.val (f32w wC32) = 1741647 / 524288 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wC32) (q := 1741647 / 524288) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

private theorem l64 : Fin64 (f64w wL64) ∧
    val (f64w wL64) = 5422874305198591 / 18014398509481984 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wL64) (q := 5422874305198591 / 18014398509481984)
    (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

private theorem b64 : Fin64 (f64w wB64) ∧
    val (f64w wB64) = 2592480341699211 / 1125899906842624 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wB64) (q := 2592480341699211 / 1125899906842624)
    (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

private theorem l10_bounds : 2302 / 1000 ≤ Real.log 10 ∧ Real.log 10 ≤ 23026 / 10000 := by
  obtain ⟨h1, h2⟩ := Mathri.Exp10.ln10_mem
  have n1 : (2302 / 1000 : ℝ) ≤ (Mathri.Exp10.ln10Lo : ℚ) := by
    unfold Mathri.Exp10.ln10Lo; push_cast; norm_num
  have n2 : ((Mathri.Exp10.ln10Hi : ℚ) : ℝ) ≤ 23026 / 10000 := by
    unfold Mathri.Exp10.ln10Hi; push_cast; norm_num
  exact ⟨n1.trans h1, h2.trans n2⟩

/-- `log 2 - log 10·L64`. -/
private theorem l64_ln : |Real.log 2 - Real.log 10 * (5422874305198591 / 18014398509481984)| ≤
    291 / 10000 / 2 ^ 52 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := Mathri.Exp10.ln10_mem
  have n1 : -(291 / 10000 / 2 ^ 52 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) -
      (Mathri.Exp10.ln10Hi : ℚ) * (5422874305198591 / 18014398509481984) := by
    unfold Mathri.Real.ln2Lo Mathri.Exp10.ln10Hi; push_cast; norm_num
  have n2 : ((Mathri.Real.ln2Hi : ℚ) : ℝ) -
      (Mathri.Exp10.ln10Lo : ℚ) * (5422874305198591 / 18014398509481984) ≤
        291 / 10000 / 2 ^ 52 := by
    unfold Mathri.Real.ln2Hi Mathri.Exp10.ln10Lo; push_cast; norm_num
  rw [abs_le]; constructor <;> linarith only [h1, h2, t1, t2, n1, n2]

/-- The relative error, for `a = |x|`. -/
private theorem coeff {a q : ℝ} (h1 : 1 / 64 ≤ a) (h2 : a ≤ 15 / 2) (hq : q ≤ 435 / 1000 * (1 / a)) :
    1 / 2 ^ 52 * (2002 / 1000 + (449 / 10000 + 1001 / 1000 *
      (57 / 10000 + 97 / 1000 * a)) * (1 + q)) ≤ 5 / 2 ^ 52 := by
  have ha : 0 < a := by linarith only [h1]
  have hi : a * (1 / a) = 1 := by field_simp
  have hi1 : 1 / a ≤ 64 := by
    rw [div_le_iff₀ ha]; linarith only [h1]
  have hc : 0 ≤ 449 / 10000 + 1001 / 1000 * (57 / 10000 + 97 / 1000 * a) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_right hq 1) hc
  have e : (449 / 10000 + 1001 / 1000 * (57 / 10000 + 97 / 1000 * a)) *
      (1 + 435 / 1000 * (1 / a)) =
      (506057 / 10000000) * (1 + 435 / 1000 * (1 / a)) + 97097 / 1000000 * a +
        97097 / 1000000 * (435 / 1000) * (a * (1 / a)) := by ring
  rw [e, hi] at h3
  linarith only [h3, hi1, h2]

/-- `w0 = fma(r, B64, TL)`, one rounding. -/
private theorem w0_err (m : Mode) {r l : Binary64} (hr : Fin64 r) (hra : |val r| ≤ 2353 / 10 ^ 6)
    (hl : Fin64 l) (hla : |val l| ≤ 505 / 1000 / 2 ^ 52) :
    Fin64 (fma64M m r (f64w wB64) l) ∧ |val (fma64M m r (f64w wB64) l) -
      (2592480341699211 / 1125899906842624 * val r + val l)| ≤
        2 * u * |2592480341699211 / 1125899906842624 * val r + val l| + 2 * η := by
  obtain ⟨lf, lv⟩ := b64
  have e : 2592480341699211 / 1125899906842624 * val r + val l =
      val r * val (f64w wB64) + val l := by rw [lv]; ring
  rw [e]
  exact fmaM_err' m hr lf hl (by
    rw [lv]
    have h1 := pm hra (show |(2592480341699211 / 1125899906842624 : ℝ)| ≤ 3 by
      rw [abs_le]; constructor <;> norm_num)
    have n : (2353 : ℝ) / 10 ^ 6 * 3 + 505 / 1000 / 2 ^ 52 ≤ 1 := by norm_num
    refine ((abs_add_le _ _).trans ?_).trans (one_le_zpow₀ (by norm_num) (by norm_num))
    linarith only [h1, hla, n])

private theorem ten_rpow (x : ℝ) : (10 : ℝ) ^ x = Real.exp (x * Real.log 10) := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]

/-- **The kernel**: within `5·2^-52·|10^x - 1|` of `10^x - 1`. -/
theorem kF_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 64 ≤ |F32.val x|)
    (hhi : |F32.val x| < 15 / 2) :
    Fin64 (kF m x) ∧ |val (kF m x) - ((10 : ℝ) ^ F32.val x - 1)| ≤
      5 / 2 ^ 52 * |(10 : ℝ) ^ F32.val x - 1| := by
  have e7 : (2 : ℝ) ^ (-((7 : ℕ) : ℤ)) = 1 / 128 := by norm_num
  obtain ⟨k, -, hb, hkx, hz, hrf, hrv⟩ := redInv_spec m (b := 7) (by norm_num) hx c32 l64 hhi.le
    (e := 22 / 10 ^ 9) (l := 30103 / 10 ^ 5) (ρ := 2352 / 10 ^ 6)
    (by rw [abs_of_pos (by norm_num)]; norm_num) (by rw [abs_le]; constructor <;> norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [e7]; norm_num) (by norm_num)
  rw [e7] at hkx hz hrv
  set X := F32.val x
  set s := redFS m 7 wC32 x with hs
  set r := redInvF m 7 wL64 x s with hr
  obtain ⟨a0, a1⟩ := l10_bounds
  have hLp : 0 < Real.log 10 := by linarith only [a0]
  -- `k/128`, by `|x|`
  have hkr : |(k : ℝ) * (1 / 128)| ≤ 33220 / 10000 * |X| + 1 / 128 := by
    have e : (k : ℝ) * (1 / 128) = X * (1741647 / 524288) -
        (X * (1741647 / 524288) - k * (1 / 128)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1741647 / 524288)]
    linarith only [hkx, abs_nonneg X]
  have hk : |k| ≤ 25600 := by
    have h1 := abs_le.1 hkr
    have a1 : (k : ℝ) < 25600 := by linarith only [h1.2, hhi]
    have a2 : (-25600 : ℝ) < k := by linarith only [h1.1, hhi]
    have b1 : k < 25600 := by exact_mod_cast a1
    have b2 : -25600 < k := by exact_mod_cast a2
    rw [abs_le]; constructor <;> omega
  have hk' := abs_le.1 hk
  have hra : |val r| ≤ 2353 / 10 ^ 6 := by
    have h1 := abs_le_of_sub hrv
    have n : (1 : ℝ) / 2 ^ 52 * (2352 / 10 ^ 6) + 1 / 2 ^ 1000 + 2352 / 10 ^ 6 ≤ 2353 / 10 ^ 6 := by
      norm_num
    linarith only [h1, hz, n]
  obtain ⟨tlf, tlb, -⟩ := tl_spec TL7_ok hb
  obtain ⟨wf, we⟩ := w0_err m hrf hra tlf tlb
  obtain ⟨yf, ye⟩ := tail7_spec m T7_ok TL7_ok CE10_ok (R := 2353 / 10 ^ 6) (L := Real.log 10)
    (L0 := ((Mathri.Exp10.ln10Lo : ℚ) : ℝ)) (c := 2592480341699211 / 1125899906842624)
    (by convert CE10_poly using 1; norm_num) (by norm_num) ln10_near
    (by norm_num)
    (by unfold Mathri.Exp10.ln10Lo; push_cast; rw [abs_of_pos (by norm_num)]; norm_num)
    (by rw [abs_of_pos (by norm_num)]; norm_num) hb (by omega) (by omega) hrf hra wf we
  refine ⟨yf, ?_⟩
  -- the reduction
  have hd : |Real.log 10 * val r - (X * Real.log 10 - k / (2 ^ 7 : ℕ) * Real.log 2)| ≤
      (57 / 10000 + 97 / 1000 * |X|) / 2 ^ 52 := by
    have e : Real.log 10 * val r - (X * Real.log 10 - k / (2 ^ 7 : ℕ) * Real.log 2) =
        Real.log 10 * (val r - (X - k * (1 / 128) * (5422874305198591 / 18014398509481984))) +
          k * (1 / 128) *
            (Real.log 2 - Real.log 10 * (5422874305198591 / 18014398509481984)) := by
      push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 := pm hkr l64_ln
    have h2 := pm (show |Real.log 10| ≤ 23026 / 10000 by rw [abs_of_pos hLp]; exact a1) hrv
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10 ^ 6 / 2 ^ 52 := by norm_num
    linarith only [h2, h1, n, abs_nonneg X]
  have ht' : |X * Real.log 10 - k / (2 ^ 7 : ℕ) * Real.log 2| ≤ 1 / 180 := by
    have h1 := abs_sub_abs_le_abs_sub (X * Real.log 10 - k / (2 ^ 7 : ℕ) * Real.log 2)
      (Real.log 10 * val r)
    rw [abs_sub_comm _ (Real.log 10 * val r)] at h1
    have h3 := pm (show |Real.log 10| ≤ 23026 / 10000 by rw [abs_of_pos hLp]; exact a1) hra
    have n : (57 / 10000 + 97 / 1000 * (15 / 2) : ℝ) / 2 ^ 52 ≤ 1 / 10 ^ 6 := by norm_num
    have h2 : (57 / 10000 + 97 / 1000 * |X|) / 2 ^ 52 ≤
        (57 / 10000 + 97 / 1000 * (15 / 2) : ℝ) / 2 ^ 52 :=
      div_le_div_of_nonneg_right (by linarith only [hhi]) (by positivity)
    linarith only [h1, hd, h3, n, h2]
  have hX0 : X ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have hXp : 0 < |X| := abs_pos.2 hX0
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 7 : ℕ)) *
      Real.exp (X * Real.log 10 - k / (2 ^ 7 : ℕ) * Real.log 2) = Real.exp (X * Real.log 10) := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add]; congr 1; ring
  have h := m1_finish (Mathri.Real.two_rpow_pos _) e (by positivity)
    (by linarith only [hhi]) ht' hd (exp_le_expm1 (mul_ne_zero hX0 hLp.ne')) ye
  rw [ten_rpow]
  refine h.trans (mul_le_mul_of_nonneg_right (coeff hlo hhi.le ?_) (abs_nonneg _))
  rw [abs_mul, abs_of_pos hLp, ← div_div, div_le_iff₀ hLp]
  have := mul_le_mul_of_nonneg_left a0 (show (0 : ℝ) ≤ 435 / 1000 * (1 / |X|) by positivity)
  have h9 : 0 < 1 / |X| := by positivity
  linarith only [this, h9]

private theorem ints_off : (x1Ints.all fun p => !range.has p.1) = true := by decide

/-- What the axiom says of the kernel. -/
theorem fast_cell (m : Mode) {near : List (ℕ × ℕ)}
    (hax : Mathri.TMD.Exp10m1fCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hR : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    CellKer true near x (e10m1 (F32.val x)) (kF m x) := by
  rw [show F32.wordAbs32 range.lo = 1 / 64 by unfold range F32.wordAbs32; norm_num] at hlo
  rw [show F32.wordAbs32 range.hi = 15 / 2 by unfold range F32.wordAbs32; norm_num] at hhi
  unfold e10m1
  have h0 : F32.val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have hp : 0 < (10 : ℝ) ^ F32.val x := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨h1, h2⟩ := abs_lt.1 hhi
  have hv : (10 : ℝ) ^ F32.val x ≤ 10 ^ (8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h2])
  have hv1 : |(10 : ℝ) ^ F32.val x - 1| ≤ 2 ^ (127 : ℤ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hp, abs_one]
    rw [show (10 : ℝ) ^ (8 : ℝ) = 10 ^ (8 : ℕ) by exact_mod_cast Real.rpow_natCast 10 8] at hv
    exact (add_le_add_left hv 1).trans (by norm_num)
  have hz : (10 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 10
  have hneg : (10 : ℝ) ^ F32.val x - 1 < 0 ↔ F32.val x < 0 := by
    rw [sub_neg, ← hz]
    exact Real.rpow_lt_rpow_left_iff (by norm_num)
  have hv0 : (10 : ℝ) ^ F32.val x - 1 ≠ 0 := by
    rcases h0.lt_or_gt with hn | hn
    · exact (hneg.2 hn).ne
    · have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) hn
      rw [hz] at this; exact (sub_pos.2 this).ne'
  obtain ⟨yf, ye⟩ := kF_spec m hx hlo hhi
  have hc := hax x hx (by linarith only [h1]) (by linarith only [h2]) h0 (fun n n1 n7 hn => by
    have := List.all_eq_true.1 ints_off _ (Mathri.CellPoly.mem_of_lookup (x1Ints_of_val hx n1 n7 hn))
    rw [hR] at this
    exact absurd this (by decide))
  unfold Mathri.TMD.exp10m1fCellB at hc
  rw [ite_eq_right (not_lt.2 hlo)] at hc
  exact ⟨1 / 2 ^ 49, 5 / 2 ^ 52, sgn_iff hx h0 hneg, hv0, hv1, by norm_num, by norm_num, hc, yf, ye⟩

/-- **The fast path rounds correctly**, from the axiom and the checks of the listed inputs. -/
theorem fast_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range true kF near hard) (hax : Mathri.TMD.Exp10m1fCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hR : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    F32.IsRound m (e10m1 (F32.val x)) (rndM m (kF m x)) :=
  (fast_cell m hax hx hR hlo hhi).isRound h hR

/-- **The program**: the fast path in front of a program that keeps the promise in the mode `m`. -/
theorem fn_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range true kF near hard) (hax : Mathri.TMD.Exp10m1fCell near) {slow : Fn1}
    (hs : Exp10m1Spec32RM m (slow.runM m)) (name : String) :
    Exp10m1Spec32RM m ((fastFn range kIR slow name).runM m) := by
  have hR : range.ok := by unfold Range.ok range; norm_num
  have hK := fun ux x => kIR_evalM m ux x
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · exact fastFn_spec hR hK (P := fun x y => F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m (e10m1 (F32.val x)) y)
      (fun x hx => hs.1 x hx) (fun x hx hr hlo hhi _ _ => fast_spec m h hax hx hr hlo hhi) x hx
  · rw [fastFn_nan hR hK slow name hx]; exact hs.2.1 x hx
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.1
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.2.1
  · rw [fastFn_off hR hK slow name ?_]; exact hs.2.2.2.2 x hx h0
    rw [F32.word_zero hx h0]; decide

end Mathri.Exp10m1.Tab
