/-
The kernel of `mathri_expm1f_cr` on the table of `2^(j/128)` with a low word (docs/expm1f.md), for
`2^-8 ≤ |x| < 17.25` and in any rounding mode:

    s = fma(x, C32, 1.5·2^16);  kd = s - 1.5·2^16      in binary32: k/128 within 1/128 of x·C32
    r = fma(-kd, LN2, x)                             x - (k/128)·log 2
    te = 2^(k/128) from the table;  w0 = r + TL
    y = fma(te, fma(r², p(r), w0), te - 1)           `Mathri.FastM.tail7F`

`y` is within `15.9·2^-52·|e^x - 1|` of `e^x - 1` (`kF_spec`), so that the axiom
`Mathri.TMD.expm1f_cell` (margin `2^-48·|e^x - 1|`) decides every input it does not list; those it lists
are evaluated in each mode (`fast_spec`).
-/
module

public import Mathri.Exp2.F32.CR.CellKer
public import Mathri.Exp2.F32.CR.RedInv
public import Mathri.Exp2.F32.CR.Tab128
public import Mathri.Exp2.F32.CR.Tail7
public import Mathri.Expm1.F32.CR.Tab
public import Mathri.Expm1.F32.CR.TMD
public import Mathri.Expm1.Spec
import Mathri.Exp2.F32.CR.M1
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Special
import Mathri.F64.Err
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Expm1.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- The fast path: `2^-8 ≤ |x| < 17.25`. -/
def range : Range := ⟨0x3b800000, 0x418a0000, 0⟩

/-- `1/log 2` in binary32, `log 2` in binary64. -/
def wC32 : ℕ := 0x3fb8aa3b
def wL64 : ℕ := 0x3fe62e42fefa39ef

/-- The kernel in the mode `m`. -/
noncomputable def kF (m : Mode) (x : Binary32) : Binary64 :=
  let s := redFS m 7 wC32 x
  let r := redInvF m 7 wL64 x s
  tail7F m CE (teF T7 45 s) (add64M m r (tlF TL7 s)) r

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def kIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "kd = s - 1.5*2^16 = k/128, within 1/128 of x/log 2 (C32 ~ 1/log 2)") <|
  .let_ "s" (.fma (v# 1) (.f32 wC32) (.f32 (wBig 7)))
  (.note (.rem "r = x - kd * log 2") <|
    .let_ "r" (.fma64 (.neg64 (.ext (.sub (v# 0) (.f32 (wBig 7))))) (.f64 wL64) (.ext (v# 2)))
  (.note (.rem "\nte = 2^(k/128) from the table (double), TL its relative correction") <|
    .let_ "te" (teIR T7 45 (v# 1))
  (.note (.rem "w0 = r + TL; then y = te - 1 + te*(w0 + r^2*p(r)) ~ e^x - 1") <|
    .let_ "w0" (.add64 (v# 1) (tlIR TL7 (v# 2))) (tail7IR CE))))

theorem kIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kF m x := (rfl)

private theorem c32 : F32.Fin32 (f32w wC32) ∧ F32.val (f32w wC32) = 12102203 / 8388608 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wC32) (q := 12102203 / 8388608) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

private theorem l64 : Fin64 (f64w wL64) ∧
    val (f64w wL64) = 6243314768165359 / 9007199254740992 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wL64) (q := 6243314768165359 / 9007199254740992)
    (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

private theorem ln2_bounds : |(6243314768165359 / 9007199254740992 : ℝ) - Real.log 2| ≤
    1045 / 10000 / 2 ^ 52 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have n1 : (6243314768165359 / 9007199254740992 : ℝ) - (Mathri.Real.ln2Lo : ℚ) ≤
      1045 / 10000 / 2 ^ 52 := by
    unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have n2 : -(1045 / 10000 / 2 ^ 52) ≤ (6243314768165359 / 9007199254740992 : ℝ) -
      (Mathri.Real.ln2Hi : ℚ) := by
    unfold Mathri.Real.ln2Hi; push_cast; norm_num
  rw [abs_le]; constructor <;> linarith only [h1, h2, n1, n2]

/-- The relative error, for `a = |x|`. -/
private theorem coeff {a : ℝ} (h1 : 1 / 256 ≤ a) (h2 : a ≤ 69 / 4) :
    1 / 2 ^ 52 * (2002 / 1000 + (449 / 10000 + 1001 / 1000 *
      (63 / 10000 + 151 / 1000 * a)) * (1 + 1 / a)) ≤ 159 / 10 / 2 ^ 52 := by
  have ha : 0 < a := by linarith only [h1]
  have hi : a * (1 / a) = 1 := by field_simp
  have hi1 : 1 / a ≤ 256 := by
    rw [div_le_iff₀ ha]; linarith only [h1]
  have e : (449 / 10000 + 1001 / 1000 * (63 / 10000 + 151 / 1000 * a)) * (1 + 1 / a) =
      (512063 / 10000000) * (1 + 1 / a) + 151151 / 1000000 * a +
        151151 / 1000000 * (a * (1 / a)) := by ring
  rw [e, hi]
  rcases le_total a 1 with h | h
  · linarith only [hi1, h]
  · have : 1 / a ≤ 1 := by rw [div_le_one ha]; exact h
    linarith only [this, h2]

/-- **The kernel**: within `15.9·2^-52·|e^x - 1|` of `e^x - 1`. -/
theorem kF_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 256 ≤ |F32.val x|)
    (hhi : |F32.val x| < 69 / 4) :
    Fin64 (kF m x) ∧ |val (kF m x) - (Real.exp (F32.val x) - 1)| ≤
      159 / 10 / 2 ^ 52 * |Real.exp (F32.val x) - 1| := by
  have e7 : (2 : ℝ) ^ (-((7 : ℕ) : ℤ)) = 1 / 128 := by norm_num
  obtain ⟨k, -, hb, hkx, hz, hrf, hrv⟩ := redInv_spec m (b := 7) (by norm_num) hx c32 l64 hhi.le
    (e := 14 / 10 ^ 9) (l := 6931472 / 10 ^ 7) (ρ := 54157 / 10 ^ 7)
    (by rw [abs_of_pos (by norm_num)]; norm_num) (by rw [abs_le]; constructor <;> norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by rw [e7]; norm_num) (by norm_num)
  rw [e7] at hkx hz hrv
  set X := F32.val x
  set s := redFS m 7 wC32 x with hs
  set r := redInvF m 7 wL64 x s with hr
  have hxx := abs_lt.1 hhi
  -- `k/128`, by `|x|`
  have hkr : |(k : ℝ) * (1 / 128)| ≤ 14428 / 10000 * |X| + 1 / 128 := by
    have e : (k : ℝ) * (1 / 128) = X * (12102203 / 8388608) -
        (X * (12102203 / 8388608) - k * (1 / 128)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 8388608)]
    linarith only [hkx, abs_nonneg X]
  have hk : |k| ≤ 25600 := by
    have h1 := abs_le.1 hkr
    have a1 : (k : ℝ) < 25600 := by linarith only [h1.2, hhi]
    have a2 : (-25600 : ℝ) < k := by linarith only [h1.1, hhi]
    have b1 : k < 25600 := by exact_mod_cast a1
    have b2 : -25600 < k := by exact_mod_cast a2
    rw [abs_le]; constructor <;> omega
  have hk' := abs_le.1 hk
  have hra : |val r| ≤ 543 / 100000 := by
    have h1 := abs_le_of_sub hrv
    have n : (1 : ℝ) / 2 ^ 52 * (54157 / 10 ^ 7) + 1 / 2 ^ 1000 + 54157 / 10 ^ 7 ≤ 543 / 100000 := by
      norm_num
    linarith only [h1, hz, n]
  obtain ⟨tlf, tlb, -⟩ := tl_spec TL7_ok hb
  -- `w0`
  have hs1 : |val r + val (tlF TL7 s)| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    have n : (543 : ℝ) / 100000 + 505 / 1000 / 2 ^ 52 ≤ 1 := by norm_num
    linarith only [hra, tlb, n]
  obtain ⟨wf, we⟩ := addM_err m hrf tlf (hs1.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  obtain ⟨yf, ye⟩ := tail7_spec m T7_ok TL7_ok CE_ok (L := 1) (L0 := 1) (c := 1) CE_poly
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb (by omega) (by omega) hrf hra wf
    (by rw [one_mul]; exact we)
  refine ⟨yf, ?_⟩
  rw [one_mul] at ye
  -- the reduction
  have hd : |val r - (X - k / (2 ^ 7 : ℕ) * Real.log 2)| ≤ (63 / 10000 + 151 / 1000 * |X|) / 2 ^ 52 := by
    have e : val r - (X - k / (2 ^ 7 : ℕ) * Real.log 2) =
        (val r - (X - k * (1 / 128) * (6243314768165359 / 9007199254740992))) -
          k * (1 / 128) * ((6243314768165359 / 9007199254740992) - Real.log 2) := by
      push_cast; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 := pm hkr ln2_bounds
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10 ^ 6 / 2 ^ 52 := by norm_num
    linarith only [hrv, h1, n, abs_nonneg X]
  have ht' : |X - k / (2 ^ 7 : ℕ) * Real.log 2| ≤ 1 / 180 := by
    have h1 := abs_sub_abs_le_abs_sub (X - k / (2 ^ 7 : ℕ) * Real.log 2) (val r)
    rw [abs_sub_comm _ (val r)] at h1
    have n : (63 / 10000 + 151 / 1000 * (69 / 4) : ℝ) / 2 ^ 52 ≤ 1 / 10 ^ 6 := by norm_num
    have h2 : (63 / 10000 + 151 / 1000 * |X|) / 2 ^ 52 ≤
        (63 / 10000 + 151 / 1000 * (69 / 4) : ℝ) / 2 ^ 52 :=
      div_le_div_of_nonneg_right (by linarith only [hhi]) (by positivity)
    linarith only [h1, hd, hra, n, h2]
  have hX0 : X ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 7 : ℕ)) * Real.exp (X - k / (2 ^ 7 : ℕ) * Real.log 2) =
      Real.exp X := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add]; congr 1; ring
  have h := m1_finish (Mathri.Real.two_rpow_pos _) e (by positivity)
    (by linarith only [hhi]) ht' hd (exp_le_expm1 hX0) ye
  exact h.trans (mul_le_mul_of_nonneg_right (coeff hlo hhi.le) (abs_nonneg _))

/-- What the axiom says of the kernel. -/
theorem fast_cell (m : Mode) {near : List (ℕ × ℕ)}
    (hax : Mathri.TMD.HypCell (fun v => |Real.exp v - 1|) 0x33000000 0x42b17218 near ∧
      Mathri.TMD.HypCell (fun v => |Real.exp v - 1|) 0xb3000000 0xc1900000 near) {x : Binary32}
    (hx : F32.Fin32 x) (hR : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    CellKer true near x (Real.exp (F32.val x) - 1) (kF m x) := by
  rw [show F32.wordAbs32 range.lo = 1 / 256 by unfold range F32.wordAbs32; norm_num] at hlo
  rw [show F32.wordAbs32 range.hi = 69 / 4 by unfold range F32.wordAbs32; norm_num] at hhi
  have h0 : F32.val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  obtain ⟨yf, ye⟩ := kF_spec m hx hlo hhi
  have hv0 : Real.exp (F32.val x) - 1 ≠ 0 := by
    rw [sub_ne_zero]; intro hc; exact h0 (Real.exp_eq_one_iff _ |>.1 hc)
  have hc : match near.lookup (ExecFloat.Binary.toNatBits x) with
      | some n => F32.g25 n < |Real.exp (F32.val x) - 1| ∧
          |Real.exp (F32.val x) - 1| < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < |Real.exp (F32.val x) - 1| -
          1 / 2 ^ 48 * |Real.exp (F32.val x) - 1| ∧
          |Real.exp (F32.val x) - 1| + 1 / 2 ^ 48 * |Real.exp (F32.val x) - 1| <
            F32.g25 (n + 1) := by
    have hw := F32.bits32_lt x
    unfold Range.has range at hR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hs | hs
    · exact hax.1 x (by omega) (by omega)
    · exact hax.2 x (by omega) (by omega)
  refine ⟨1 / 2 ^ 48, 159 / 10 / 2 ^ 52, sgn_iff hx h0 (by rw [sub_neg]; exact Real.exp_lt_one_iff), hv0, ?_,
    by norm_num, by norm_num, hc, yf, ye⟩
  -- the range
  have hp := Real.exp_pos (F32.val x)
  have h1 : Real.exp (F32.val x) ≤ 2 ^ (69 : ℤ) := by
    rw [Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_int]
    refine Mathri.Real.two_rpow_le ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]
    have := Mathri.Real.ln2_mem.1
    have n : (1 / 4 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) := by
      unfold Mathri.Real.ln2Lo; push_cast; norm_num
    push_cast
    linarith only [(abs_lt.1 hhi).2, this, n]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos hp, abs_one]
  refine (add_le_add_left h1 1).trans (by norm_num)

/-- **The fast path rounds correctly**, from the axiom and the checks of the listed inputs. -/
theorem fast_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range true kF near hard)
    (hax : Mathri.TMD.HypCell (fun v => |Real.exp v - 1|) 0x33000000 0x42b17218 near ∧
      Mathri.TMD.HypCell (fun v => |Real.exp v - 1|) 0xb3000000 0xc1900000 near) {x : Binary32}
    (hx : F32.Fin32 x) (hR : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    F32.IsRound m (Real.exp (F32.val x) - 1) (rndM m (kF m x)) :=
  (fast_cell m hax hx hR hlo hhi).isRound h hR

/-- **The program**: the fast path in front of a program that keeps the promise in the mode `m`. -/
theorem fn_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range true kF near hard)
    (hax : Mathri.TMD.HypCell (fun v => |Real.exp v - 1|) 0x33000000 0x42b17218 near ∧
      Mathri.TMD.HypCell (fun v => |Real.exp v - 1|) 0xb3000000 0xc1900000 near) {slow : Fn1}
    (hs : Expm1Spec32RM m (slow.runM m)) (name : String) :
    Expm1Spec32RM m ((fastFn range kIR slow name).runM m) := by
  have hR : range.ok := by unfold Range.ok range; norm_num
  have hK := fun ux x => kIR_evalM m ux x
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · exact fastFn_spec hR hK (P := fun x y => F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m (Real.exp (F32.val x) - 1) y)
      (fun x hx => hs.1 x hx) (fun x hx hr hlo hhi _ _ => fast_spec m h hax hx hr hlo hhi) x hx
  · rw [fastFn_nan hR hK slow name hx]; exact hs.2.1 x hx
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.1
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.2.1
  · rw [fastFn_off hR hK slow name ?_]; exact hs.2.2.2.2 x hx h0
    rw [F32.word_zero hx h0]; decide

end Mathri.Expm1.Tab
