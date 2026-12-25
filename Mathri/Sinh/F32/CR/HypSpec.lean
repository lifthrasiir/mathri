/-
The two kernels of `mathri_sinhf_cr` and `mathri_coshf_cr` against `sinh` and `cosh` (docs/sinhf.md), in
any rounding mode:

* `hypF_spec`: the addition theorem (`Mathri.Sinh.Tab.hypF`) on `2^-7 ≤ |x| < 255/128`, within
  `7·2^-52·|f(x)|`;
* `bigF_spec`: `±(E/2 ∓ 1/(2E))` with `E ≈ e^|x|` the kernel of `mathri_expf_cr` (`Mathri.Exp.Tab.kF`), on
  `255/128 ≤ |x| < 88`, within `13·2^-52·|f(x)|`.
-/
module

public import Mathri.Sinh.F32.CR.HypKer
public import Mathri.Exp.F32.CR.TabSpec
import Mathri.Exp2.F32.CR.Tail8
import Mathri.F32.Bits
import Mathri.F32.Ops
import Mathri.F32.Sign
import Mathri.F64.Err
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Sinh.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `cosh` or `sinh`. -/
noncomputable def hypR (cosh : Bool) (x : ℝ) : ℝ := if cosh then Real.cosh x else Real.sinh x

/-! ## The table's index -/

private theorem idx {b : BitVec 32} {n : ℕ} {k : ℤ} (hb : b.toNat = n)
    (hs : (n : ℤ) = FastM.wBig 7 + k) :
    (b <<< 1 + 0#32).toNat % 1024 = 2 * (k % 512).toNat ∧
      (b <<< 1 + 1#32).toNat % 1024 = 2 * (k % 512).toNat + 1 := by
  have e : ((FastM.wBig 7 : ℕ) : ℤ) = 512 * 2351104 := by decide
  rw [e] at hs
  have hl := b.isLt
  rw [hb] at hl
  have h1 : (b <<< 1).toNat = 2 * n % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, hb, Nat.shiftLeft_eq]; omega
  constructor
  · rw [BitVec.toNat_add, h1, show (0#32).toNat = 0 from rfl]; omega
  · rw [BitVec.toNat_add, h1, show (1#32).toNat = 1 from rfl]; omega

private theorem scRd_eq {T : List (BitVec 64)} (h : scOK T = true) {s : Binary32} {k : ℤ}
    (hs : (ExecFloat.Binary.toNatBits s : ℤ) = FastM.wBig 7 + k) :
    scRd T 0 s = scF T (2 * (k % 512).toNat) ∧ scRd T 1 s = scF T (2 * (k % 512).toNat + 1) := by
  have hl : T.length = 1024 := by
    unfold scOK at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have hslt : ExecFloat.Binary.toNatBits s < 2 ^ 32 :=
    (ExecFloat.Binary.toModel s).toNatBits_lt_two_pow
  obtain ⟨h0, h1⟩ := idx (b := bits32 s) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslt]) hs
  unfold scRd scF
  rw [hl]
  exact ⟨by rw [show (0 : BitVec 32) = 0#32 from rfl, h0], by
    rw [show (1 : BitVec 32) = 1#32 from rfl, h1]⟩

/-! ## The terms against the result -/

private theorem cosh_h : Real.cosh (1 / 128) ≤ 10001 / 10000 ∧ Real.sinh (1 / 128) ≤ 8 / 1000 ∧
    1 / 128 ≤ Real.sinh (1 / 128) := by
  have h := Real.exp_bound (x := 1 / 128) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 4)
    (by norm_num)
  have h' := Real.exp_bound (x := -(1 / 128)) (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num)
    (n := 4) (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)] at h
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)] at h'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h h'
  norm_num at h h'
  have h := abs_le.1 h
  have h' := abs_le.1 h'
  refine ⟨?_, ?_, (Real.self_le_sinh_iff).2 (by norm_num)⟩
  · rw [Real.cosh_eq]; norm_num; linarith only [h.2, h'.2]
  · rw [Real.sinh_eq]; norm_num; linarith only [h.2, h'.1]

/-- For `|t| ≤ a + h`, `h = 1/128 ≤ a`: `sinh |t| ≤ 2.001·sinh a`, `h·cosh t ≤ 1.001·sinh a`. -/
theorem terms {a t : ℝ} (ha : 1 / 128 ≤ a) (ht : |t| ≤ a + 1 / 128) :
    |Real.sinh t| ≤ 2001 / 1000 * Real.sinh a ∧ Real.cosh t * (1 / 128) ≤ 1001 / 1000 * Real.sinh a ∧
      Real.cosh t ≤ 101 / 100 * Real.cosh a := by
  obtain ⟨c1, s1, s0⟩ := cosh_h
  have ha0 : 0 < a := by linarith only [ha]
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha0
  have hca := Real.cosh_pos a
  have hch := Real.cosh_pos (1 / 128)
  have hsc : Real.sinh a < Real.cosh a := Real.sinh_lt_cosh a
  -- `cosh a·sinh h ≤ sinh a·cosh h`
  have h1 : Real.cosh a * Real.sinh (1 / 128) ≤ Real.sinh a * Real.cosh (1 / 128) := by
    have := Real.sinh_nonneg_iff.2 (sub_nonneg.2 ha)
    rw [Real.sinh_sub] at this; linarith only [this]
  have h2 : Real.sinh a * Real.cosh (1 / 128) ≤ Real.sinh a * (10001 / 10000) :=
    mul_le_mul_of_nonneg_left c1 hsa.le
  have h3 : Real.cosh a * Real.cosh (1 / 128) ≤ Real.cosh a * (10001 / 10000) :=
    mul_le_mul_of_nonneg_left c1 hca.le
  have h4 : Real.sinh a * Real.sinh (1 / 128) ≤ Real.sinh a * (8 / 1000) :=
    mul_le_mul_of_nonneg_left s1 hsa.le
  have hct : Real.cosh t ≤ Real.cosh a * Real.cosh (1 / 128) + Real.sinh a * Real.sinh (1 / 128) := by
    rw [← Real.cosh_add]
    exact Real.cosh_le_cosh.2 (ht.trans (le_abs_self _))
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.abs_sinh]
    have := Real.sinh_le_sinh.2 ht
    rw [Real.sinh_add] at this
    linarith only [this, h1, h2, hsa]
  · have h5 : Real.cosh a * (1 / 128) ≤ Real.cosh a * Real.sinh (1 / 128) :=
      mul_le_mul_of_nonneg_left s0 hca.le
    linarith only [hct, h3, h4, h5, h1, h2, hsa]
  · linarith only [hct, h3, h4, hsc, hca]

/-- `cosh t ≤ 3.8` for `|t| ≤ 2`. -/
theorem cosh_two {t : ℝ} (ht : |t| ≤ 2) : Real.cosh t ≤ 38 / 10 := by
  have h : Real.cosh t ≤ Real.cosh 2 := Real.cosh_le_cosh.2 (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  refine h.trans ?_
  rw [Real.cosh_eq]
  have e1 := Real.exp_one_lt_d9
  have e0 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp 2 ≤ 739 / 100 := by
    rw [h2]
    have := mul_le_mul e1.le e1.le (Real.exp_pos _).le (by norm_num)
    exact this.trans (by norm_num)
  have h4 : Real.exp (-2) ≤ 1 / 7 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    rw [h2]
    have := mul_le_mul e0.le e0.le (by norm_num) (Real.exp_pos _).le
    exact (by norm_num : (7 : ℝ) ≤ 2.7182818283 * 2.7182818283).trans this
  linarith only [h3, h4]

/-! ## The kernel on the table -/

/-- In round-to-nearest the reduced argument is at most half a step of the table. -/
private theorem redR_near {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 255 / 128) {k : ℤ}
    (hb : (ExecFloat.Binary.toNatBits (redS .nearest 7 x) : ℤ) = FastM.wBig 7 + k) :
    |F32.val x - k / 128| ≤ 1 / 256 := by
  have e7 : (2 : ℝ) ^ (-((7 : ℕ) : ℤ)) = 1 / 128 := by norm_num
  obtain ⟨hBf, hBv⟩ := big_spec (b := 7) (by norm_num)
  obtain ⟨-, hsv⟩ := addM32_spec .nearest hx hBf (by
    rw [hBv, e7]
    refine (abs_add_le _ _).trans ?_
    have : (98305 : ℝ) + 2 ≤ 2 ^ (127 : ℤ) := by norm_num
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 12582912 * (1 / 128))]
    linarith only [hhi, this])
  rw [hBv] at hsv
  obtain ⟨k', -, -, -, hs, hb'⟩ := big_round .nearest (b := 7) (by norm_num)
    (z := F32.val x) (by linarith only [hhi]) hsv
  have hk : k' = k := by
    change (ExecFloat.Binary.toNatBits (redS .nearest 7 x) : ℤ) = _ at hb'
    omega
  rw [hk] at hs
  have hj : |round (F32.val x * 128)| ≤ 256 := by
    have h1 := abs_sub_round (F32.val x * 128)
    have h2 := abs_sub_abs_le_abs_sub (round (F32.val x * 128) : ℝ) (F32.val x * 128)
    rw [abs_sub_comm] at h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at h2
    have h3 : |(round (F32.val x * 128) : ℝ)| ≤ 256 := by linarith only [h1, h2, hhi]
    exact_mod_cast h3
  have hg : F32.OnGrid (((12582912 + round (F32.val x * 128) : ℤ) : ℝ) * 2 ^ (-7 : ℤ)) :=
    F32.onGrid_of_int _ _ (by rw [abs_le] at hj; rw [abs_lt]; omega) (by norm_num)
  have h := F32.round_nearest hg (F32.val x + 12582912 * (2 : ℝ) ^ (-((7 : ℕ) : ℤ)))
  rw [← hsv, hs, e7, show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num] at h
  push_cast at h
  have h1 := abs_sub_round (F32.val x * 128)
  rw [show (12582912 + (round (F32.val x * 128) : ℝ)) * (1 / 128) - (F32.val x + 12582912 * (1 / 128)) =
    -(1 / 128 * (F32.val x * 128 - round (F32.val x * 128))) by ring, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)] at h
  rw [show F32.val x - k / 128 = -((12582912 + (k : ℝ)) * (1 / 128) - (F32.val x + 12582912 * (1 / 128))) by
    ring, abs_neg]
  linarith only [h, h1]

/-- **The reduction and the table**: `x = t + r` with `t = k/128`, the entries `S` and `C` near
`sinh t` and `cosh t`. -/
theorem hyp_red {T : List (BitVec 64)} (hT : scOK T = true) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (hlo : 1 / 128 ≤ |F32.val x|) (hhi : |F32.val x| < 255 / 128) :
    let S := scRd T 0 (redS m 7 x)
    let C := scRd T 1 (redS m 7 x)
    let r := val (extM m (redR m 7 x))
    Fin64 (extM m (redR m 7 x)) ∧ |r| ≤ 1 / 128 ∧ (m = .nearest → |r| ≤ 1 / 256) ∧
      |F32.val x - r| < 2 ∧ Fin64 S ∧ Fin64 C ∧
      |val S - Real.sinh (F32.val x - r)| ≤ 505 / 1000 / 2 ^ 52 * |val S| ∧
      |val C - Real.cosh (F32.val x - r)| ≤ 505 / 1000 / 2 ^ 52 * |val C| := by
  have e7 : (2 : ℝ) ^ (-((7 : ℕ) : ℤ)) = 1 / 128 := by norm_num
  obtain ⟨k, -, hb, hrf, hrv, hra, -⟩ := redAdd_spec m (b := 7) (by norm_num) hx
    (by rw [e7]; exact hlo) (by linarith only [hhi])
  obtain ⟨ef, ev⟩ := extM_spec m hrf
  rw [e7] at hrv hra
  rw [← ev] at hrv hra
  intro S C r
  have hkt : (k : ℝ) / 128 = F32.val x - r := by
    change _ = F32.val x - val (extM m (redR m 7 x))
    rw [hrv]; ring
  have hta : |(k : ℝ) / 128| ≤ |F32.val x| + 1 / 128 := by
    rw [hkt]; exact (abs_sub _ _).trans (by linarith only [hra])
  have ht2 : |(k : ℝ) / 128| < 2 := by linarith only [hta, hhi]
  have hk : |k| ≤ 255 := by
    have h1 := abs_lt.1 ht2
    have a1 : (k : ℝ) < 256 := by linarith only [h1.2]
    have a2 : (-256 : ℝ) < k := by linarith only [h1.1]
    have b1 : k < 256 := by exact_mod_cast a1
    have b2 : -256 < k := by exact_mod_cast a2
    rw [abs_le]; constructor <;> omega
  obtain ⟨sf, cf, se, ce⟩ := sc_spec hT hk
  obtain ⟨i0, i1⟩ := scRd_eq hT hb
  have eE : ((scE : ℚ) : ℝ) = 505 / 1000 / 2 ^ 52 := by unfold scE; push_cast; ring
  rw [eE, hkt] at se ce
  rw [← i0] at sf se
  rw [← i1] at cf ce
  refine ⟨ef, hra, fun hm => ?_, by rw [← hkt]; exact ht2, sf, cf, se, ce⟩
  subst hm
  have h := redR_near hx hhi hb
  rw [show F32.val x - (k : ℝ) / 128 = r by rw [hkt]; ring] at h
  exact h

/-- **`2^-7 ≤ |x| < 255/128`**: within `7·2^-52·|f(x)|`. -/
theorem hypF_spec {T : List (BitVec 64)} (hT : scOK T = true) (cosh : Bool) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 128 ≤ |F32.val x|) (hhi : |F32.val x| < 255 / 128) :
    Fin64 (hypF T cosh m x) ∧ |val (hypF T cosh m x) - hypR cosh (F32.val x)| ≤
      7 / 2 ^ 52 * |hypR cosh (F32.val x)| := by
  have e7 : (2 : ℝ) ^ (-((7 : ℕ) : ℤ)) = 1 / 128 := by norm_num
  obtain ⟨k, -, hb, hrf, hrv, hra, -⟩ := redAdd_spec m (b := 7) (by norm_num) hx
    (by rw [e7]; exact hlo) (by linarith only [hhi])
  obtain ⟨ef, ev⟩ := extM_spec m hrf
  rw [e7] at hrv hra
  rw [← ev] at hrv hra
  set X := F32.val x
  set r := val (extM m (redR m 7 x)) with hr
  have hkt : (k : ℝ) / 128 = X - r := by rw [hrv]; ring
  have hta : |(k : ℝ) / 128| ≤ |X| + 1 / 128 := by
    rw [hkt]; exact (abs_sub _ _).trans (by linarith only [hra])
  have ht2 : |(k : ℝ) / 128| < 2 := by linarith only [hta, hhi]
  have hk : |k| ≤ 255 := by
    have h1 := abs_lt.1 ht2
    have a1 : (k : ℝ) < 256 := by linarith only [h1.2]
    have a2 : (-256 : ℝ) < k := by linarith only [h1.1]
    have b1 : k < 256 := by exact_mod_cast a1
    have b2 : -256 < k := by exact_mod_cast a2
    rw [abs_le]; constructor <;> omega
  obtain ⟨sf, cf, se, ce⟩ := sc_spec hT hk
  obtain ⟨i0, i1⟩ := scRd_eq hT hb
  set S := scF T (2 * (k % 512).toNat)
  set C := scF T (2 * (k % 512).toNat + 1)
  have eE : ((scE : ℚ) : ℝ) = 505 / 1000 / 2 ^ 52 := by unfold scE; push_cast; ring
  rw [eE] at se ce
  set t := (k : ℝ) / 128 with htd
  obtain ⟨t1, t2, t3⟩ := terms hlo hta
  have c2 := cosh_two ht2.le
  have hcp := Real.cosh_pos t
  -- the entries' sizes
  have n : (505 : ℝ) / 1000 / 2 ^ 52 ≤ 1 / 10 ^ 6 := by norm_num
  have grow : ∀ {A As : ℝ}, |A - As| ≤ 505 / 1000 / 2 ^ 52 * |A| → |A| ≤ 10001 / 10000 * |As| := by
    intro A As h
    have h1 := abs_sub_abs_le_abs_sub A As
    have h2 := mul_le_mul_of_nonneg_right n (abs_nonneg A)
    linarith only [h, h1, h2, abs_nonneg A]
  have sg := grow se
  have cg := grow ce
  rw [abs_of_pos hcp] at cg
  have hsc : |Real.sinh t| ≤ Real.cosh t := by
    rw [Real.abs_sinh, ← Real.cosh_abs t]; exact (Real.sinh_lt_cosh _).le
  have S4 : |val S| ≤ 4 := by linarith only [sg, hsc, c2]
  have C4 : |val C| ≤ 4 := by linarith only [cg, c2]
  have hSr : |val S * r| ≤ 10001 / 10000 * |Real.sinh t| * (1 / 128) := pm sg hra
  have hCr : |val C * r| ≤ 10001 / 10000 * (Real.cosh t * (1 / 128)) := by
    have := pm cg hra; linarith only [this]
  have hs0 : 1 / 128 ≤ Real.sinh |X| := hlo.trans ((Real.self_le_sinh_iff).2 (abs_nonneg _))
  have hn9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 52 * (1 / 10 ^ 4 * (1 / 128)) := by norm_num
  have hXt : X = t + r := by rw [hkt]; ring
  cases cosh with
  | false =>
    obtain ⟨yf, ye⟩ := addF_spec m sf cf ef S4 C4 hra se ce
    have e : Real.sinh t * Real.cosh r + Real.cosh t * Real.sinh r = Real.sinh X := by
      rw [hXt, Real.sinh_add]
    rw [e] at ye
    unfold hypF hypR
    simp only [Bool.false_eq_true, ite_false]
    rw [i0, i1]
    refine ⟨yf, ye.trans ?_⟩
    rw [Real.abs_sinh]
    linarith only [sg, t1, hCr, t2, hs0, hn9]
  | true =>
    obtain ⟨yf, ye⟩ := addF_spec m cf sf ef C4 S4 hra ce se
    have e : Real.cosh t * Real.cosh r + Real.sinh t * Real.sinh r = Real.cosh X := by
      rw [hXt, Real.cosh_add]
    rw [e] at ye
    unfold hypF hypR
    simp only [ite_true]
    rw [i0, i1]
    refine ⟨yf, ye.trans ?_⟩
    have hc1 := Real.one_le_cosh X
    rw [Real.cosh_abs] at t3
    rw [abs_of_pos (Real.cosh_pos X)]
    linarith only [cg, t3, hSr, hsc, hc1, hn9]

/-! ## Above -/

def wHalf : ℕ := 0x3fe0000000000000

/-- The signed half: `[1/2, -1/2]` by the sign of the input. -/
def halfT : List (BitVec 64) := [0x3fe0000000000000#64, 0xbfe0000000000000#64]

/-- `h·E ± h/E`, `E ≈ e^|x|`. -/
noncomputable def bigF (cosh : Bool) (m : Mode) (x : Binary32) : Binary64 :=
  let e := Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs x)
  if cosh then add64M m (mul64M m (f64w wHalf) e) (div64M m (f64w wHalf) e)
  else
    let h : Binary64 := ExecFloat.Binary.ofNatBits
      (halfT.getD ((bits32 x >>> 31).toNat % halfT.length) 0).toNat
    sub64M m (mul64M m h e) (div64M m h e)

/-- The kernel of `expf` at `|x|`, as a function; the context `[ux, x]`. -/
def expIR : Exp [.u32, .f32] .f64 :=
  .call (ps := [.f32, .u32]) (params := ["a", "ux"]) "expf_kernel" .hot Mathri.Exp.Tab.kIR
    (.tcons (.abs (v# 1)) (.tcons (v# 0) .tnil))

private theorem expIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    expIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs x) :=
  Mathri.Exp.Tab.kIR_evalM m ux (ExecFloat.Binary.abs x)

/-- The two terms, `e` in `v# 0` and `x` in `v# 2`. -/
def termsIR (cosh : Bool) : Exp [.f64, .u32, .f32] .f64 :=
  if cosh then .note (.rem "cosh x = e/2 + 1/(2e) with e = \
      e^|x|.") <| .add64 (.mul64 (.f64 wHalf) (v# 0)) (.div64 (.f64 wHalf) (v# 0))
  else .note (.rem "sinh x = h*e - h/e with h = 1/2 or -1/2 by the sign of x, e = e^|x|.") <|
    .let_ "h" (.ofBits64 (.table "" halfT (.shr (.bits (v# 2)) 31)))
    (.sub64 (.mul64 (v# 0) (v# 1)) (.div64 (v# 0) (v# 1)))

/-- The MathriIR of `bigF`, in the context `[ux, x]`. -/
def bigIR (cosh : Bool) : Exp [.u32, .f32] .f64 := .note (.rem "Large |x|: from e ~ e^|x|, the \
    kernel of expf.") <| .let_ "e" expIR (termsIR cosh)

theorem bigIR_evalM (cosh : Bool) (m : Mode) (ux : BitVec 32) (x : Binary32) :
    (bigIR cosh).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      bigF cosh m x := by
  unfold bigIR bigF
  rw [Exp.evalM, Exp.evalM, expIR_evalM]
  generalize Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs x) = e
  cases cosh <;> rfl

/-- `h·E ± h/E` against `h·G ± h/G`, `|h| = 1/2`, `Y ≥ 0.479·G` in magnitude. -/
private theorem big_real {h E G a b y H σ : ℝ} (hh : |h| = 1 / 2) (hσ : |σ| = 1) (hG : 49 / 10 ≤ G)
    (hE : |E - G| ≤ 88 / 10 / 2 ^ 52 * G) (hH : H ≤ 1 / 2 ^ 1000)
    (ea : |a - h * E| ≤ 1 / 2 ^ 52 * |h * E| + H) (eb : |b - h / E| ≤ 1 / 2 ^ 52 * |h / E| + H)
    (ey : |y - (a + σ * b)| ≤ 1 / 2 ^ 52 * |a + σ * b| + H) :
    |y - (h * G + σ * (h / G))| ≤ 13 / 2 ^ 52 * |h * G + σ * (h / G)| := by
  have hG0 : 0 < G := by linarith only [hG]
  have hE' := abs_le.1 hE
  have n0 : (88 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 10 ^ 6 := by norm_num
  have n1 := mul_le_mul_of_nonneg_right n0 hG0.le
  have hEl : G * (999999 / 1000000) ≤ E := by linarith only [hE'.1, n1]
  have hEu : E ≤ G * (1000001 / 1000000) := by linarith only [hE'.2, n1]
  have hE0 : 0 < E := by linarith only [hEl, hG0]
  have hH' : H ≤ G * (1 / 10 ^ 9 / 2 ^ 52) := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10 ^ 9 / 2 ^ 52 := by norm_num
    have h2 : 1 / 10 ^ 9 / 2 ^ 52 ≤ G * (1 / 10 ^ 9 / 2 ^ 52) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ G by linarith only [hG])
        (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 9 / 2 ^ 52)
      linarith only [this]
    linarith only [hH, this, h2]
  -- the first term
  have b1 : |h * E| ≤ G * (50001 / 100000) := by
    rw [abs_mul, hh, abs_of_pos hE0]; linarith only [hEu, hG0]
  have d1 : |a - h * G| ≤ G * (542 / 100 / 2 ^ 52) := by
    have e : a - h * G = (a - h * E) + h * (E - G) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul h, hh]
    linarith only [ea, b1, hE, hH', hG0]
  -- the second
  have hiG : 1 / G ≤ G * (1 / 24) := by
    rw [div_le_iff₀ hG0]
    have := mul_le_mul hG hG (by norm_num) hG0.le
    linarith only [this]
  have hiE : 1 / E ≤ G * (1 / 23) := by
    have h1 : 1 / E ≤ 1 / (G * (999999 / 1000000)) := one_div_le_one_div_of_le (by positivity) hEl
    have h2 : 1 / (G * (999999 / 1000000)) = 1000000 / 999999 * (1 / G) := by field_simp
    rw [h2] at h1
    linarith only [h1, hiG, hG0]
  have hiE0 : 0 < 1 / E := by positivity
  have b2 : |h / E| ≤ G * (1 / 46) := by
    rw [abs_div, hh, abs_of_pos hE0, show (1 : ℝ) / 2 / E = 1 / 2 * (1 / E) by ring]
    linarith only [hiE]
  have d2 : |b - h / G| ≤ G * (22 / 100 / 2 ^ 52) := by
    have e : b - h / G = (b - h / E) + h * ((G - E) * (1 / E) * (1 / G)) := by field_simp; ring
    rw [e]
    have h1 : |(G - E) * (1 / E) * (1 / G)| ≤ 88 / 10 / 2 ^ 52 * (G * (1 / 23)) := by
      rw [abs_mul, abs_mul, abs_of_pos hiE0, abs_of_pos (show 0 < 1 / G by positivity), abs_sub_comm]
      have h2 := mul_le_mul_of_nonneg_right hE (mul_nonneg hiE0.le (show 0 ≤ 1 / G by positivity))
      have h3 : 88 / 10 / 2 ^ 52 * G * (1 / E * (1 / G)) = 88 / 10 / 2 ^ 52 * (1 / E) := by field_simp
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_left hiE (by positivity : (0 : ℝ) ≤ 88 / 10 / 2 ^ 52)
      linarith only [h2, h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul h, hh]
    linarith only [eb, b2, h1, hH', hG0]
  set Y := h * G + σ * (h / G) with hY
  have hYl : G * (479 / 1000) ≤ |Y| := by
    have h1 := abs_sub_abs_le_abs_sub (h * G) (-(σ * (h / G)))
    rw [sub_neg_eq_add, abs_neg, ← hY, abs_mul σ, hσ, one_mul, abs_mul, abs_div, hh,
      abs_of_pos hG0, show (1 : ℝ) / 2 / G = 1 / 2 * (1 / G) by ring] at h1
    linarith only [h1, hiG, hG0]
  have hs : |(a + σ * b) - Y| ≤ G * (565 / 100 / 2 ^ 52) := by
    have e : (a + σ * b) - Y = (a - h * G) + σ * (b - h / G) := by rw [hY]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul σ, hσ, one_mul]
    linarith only [d1, d2, hG0]
  have hs' := abs_le_of_sub hs
  have e : y - Y = (y - (a + σ * b)) + ((a + σ * b) - Y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ey, hs, hs', hYl, hH', hG0]

private theorem half_spec (x : Binary32) (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ h : Binary64, h = ExecFloat.Binary.ofNatBits
      (halfT.getD ((bits32 x >>> 31).toNat % halfT.length) 0).toNat ∧ Fin64 h ∧
      val h = (if F32.val x < 0 then -(1 / 2) else 1 / 2) := by
  have hlt : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  obtain ⟨p1, p2⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  obtain ⟨m1, m2⟩ := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)
  have e : (bits32 x >>> 31).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 31 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  refine ⟨_, rfl, ?_⟩
  rw [e]
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
  · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 0 by omega, ite_eq_right (not_lt.2 (s1 h))]
    exact ⟨p1, p2.trans (by push_cast; norm_num)⟩
  · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 by omega,
      ite_eq_left (lt_of_le_of_ne (s2 h) h0)]
    exact ⟨m1, m2.trans (by push_cast; norm_num)⟩

/-- **`255/128 ≤ |x| < 88`**: within `13·2^-52·|f(x)|`. -/
theorem bigF_spec (cosh : Bool) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 255 / 128 ≤ |F32.val x|) (hhi : |F32.val x| < 88) :
    Fin64 (bigF cosh m x) ∧ |val (bigF cosh m x) - hypR cosh (F32.val x)| ≤
      13 / 2 ^ 52 * |hypR cosh (F32.val x)| := by
  have hax := F32.abs_fin hx
  have hav := F32.val_abs hx
  obtain ⟨ef, ee⟩ := Mathri.Exp.Tab.kF_err m hax
    (by rw [hav, abs_abs]; linarith only [hhi])
  rw [hav, abs_abs] at ee
  set X := F32.val x
  set E := Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs x)
  set G := Real.exp |X| with hG
  have hG0 : 0 < G := Real.exp_pos _
  have hGl : 49 / 10 ≤ G := by
    have := Real.quadratic_le_exp_of_nonneg (abs_nonneg X)
    have h2 := mul_le_mul hlo hlo (by norm_num) (abs_nonneg X)
    rw [hG]
    rw [show |X| ^ 2 = |X| * |X| by ring] at this
    linarith only [this, h2, hlo]
  have hGu : G ≤ 2 ^ (128 : ℤ) := by
    rw [hG, Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_int]
    refine Mathri.Real.two_rpow_le ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]
    have := Mathri.Real.ln2_mem.1
    have n : (69 / 100 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) := by
      unfold Mathri.Real.ln2Lo; push_cast; norm_num
    push_cast
    linarith only [hhi, this, n]
  have ee' : |val E - G| ≤ 88 / 10 / 2 ^ 52 * G := by
    refine ee.trans (mul_le_mul_of_nonneg_right ?_ hG0.le)
    exact div_le_div_of_nonneg_right (by linarith only [hhi]) (by positivity)
  have big : (2 : ℝ) ^ (140 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have n0 : (88 : ℝ) / 10 / 2 ^ 52 * G ≤ 1 / 10 ^ 6 * G :=
    mul_le_mul_of_nonneg_right (by norm_num) hG0.le
  have hE1 := abs_le.1 ee'
  have hEl : 48 / 10 ≤ val E := by linarith only [hE1.1, n0, hGl]
  have hE0 : 0 < val E := by linarith only [hEl]
  have hEu : val E ≤ 2 ^ (129 : ℤ) := by
    have n : (2 : ℝ) ^ (128 : ℤ) * (1 + 1 / 10 ^ 6) ≤ 2 ^ (129 : ℤ) := by norm_num
    linarith only [hE1.2, n0, hGu, n]
  -- the two terms and their sum, for a half `h`
  have key : ∀ {h : Binary64}, Fin64 h → |val h| = 1 / 2 →
      Fin64 (mul64M m h E) ∧ Fin64 (div64M m h E) ∧
      |val (mul64M m h E) - val h * val E| ≤ 1 / 2 ^ 52 * |val h * val E| + 2 * η ∧
      |val (div64M m h E) - val h / val E| ≤ 1 / 2 ^ 52 * |val h / val E| + 2 * η ∧
      |val (mul64M m h E)| ≤ 2 ^ (130 : ℤ) ∧ |val (div64M m h E)| ≤ 1 := by
    intro h hf hv
    have hm : |val h * val E| ≤ 2 ^ (128 : ℤ) := by
      rw [abs_mul, hv, abs_of_pos hE0]
      have n : (1 : ℝ) / 2 * 2 ^ (129 : ℤ) = 2 ^ (128 : ℤ) := by norm_num
      linarith only [hEu, n]
    have hd : |val h / val E| ≤ 1 / 2 := by
      rw [abs_div, hv, abs_of_pos hE0, div_le_iff₀ hE0]; linarith only [hEl]
    obtain ⟨f1, e1⟩ := mulM_err m hf ef (hm.trans ((zpow_le_zpow_right₀ (by norm_num)
      (by norm_num)).trans big))
    obtain ⟨f2, e2⟩ := divM_err m hf ef hE0.ne' (hd.trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans
      (one_le_zpow₀ (by norm_num) (by norm_num))))
    rw [two_u] at e1 e2
    refine ⟨f1, f2, e1, e2, ?_, ?_⟩
    · have := abs_le_of_sub e1
      have n : (2 : ℝ) ^ (128 : ℤ) + (1 / 2 ^ 52 * 2 ^ (128 : ℤ) + 1 / 2 ^ 1000) ≤ 2 ^ (130 : ℤ) := by
        norm_num
      linarith only [this, hm, two_η, n]
    · have := abs_le_of_sub e2
      have n : (1 : ℝ) / 2 + (1 / 2 ^ 52 * (1 / 2) + 1 / 2 ^ 1000) ≤ 1 := by norm_num
      linarith only [this, hd, two_η, n]
  have hsum : (2 : ℝ) ^ (130 : ℤ) + 1 ≤ 2 ^ (1023 : ℤ) :=
    (by norm_num : (2 : ℝ) ^ (130 : ℤ) + 1 ≤ 2 ^ (140 : ℤ)).trans big
  have hexp : Real.exp (-|X|) = 1 / G := by rw [Real.exp_neg, one_div]
  cases cosh with
  | true =>
    obtain ⟨hf, hv⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
    have hv' : val (f64w wHalf) = 1 / 2 := hv.trans (by push_cast; norm_num)
    obtain ⟨f1, f2, e1, e2, b1, b2⟩ := key hf (by rw [hv', abs_of_pos (by norm_num)])
    obtain ⟨yf, ye⟩ := addM_err m f1 f2 ((abs_add_le _ _).trans
      ((add_le_add b1 b2).trans hsum))
    rw [two_u] at ye
    unfold bigF hypR
    simp only [ite_true]
    refine ⟨yf, ?_⟩
    have h := big_real (σ := 1) (by rw [hv', abs_of_pos (by norm_num)]) abs_one hGl ee' two_η
      e1 e2 (by rw [one_mul]; exact ye)
    have e : val (f64w wHalf) * G + 1 * (val (f64w wHalf) / G) = Real.cosh X := by
      rw [← Real.cosh_abs X, Real.cosh_eq, hexp, hv']; ring
    rw [e] at h
    exact h
  | false =>
    have hX0 : X ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
    obtain ⟨h, hh, hf, hv⟩ := half_spec x hx hX0
    have hva : |val h| = 1 / 2 := by
      rw [hv]; split_ifs
      · rw [abs_neg, abs_of_pos (by norm_num)]
      · rw [abs_of_pos (by norm_num)]
    obtain ⟨f1, f2, e1, e2, b1, b2⟩ := key hf hva
    obtain ⟨yf, ye⟩ := subM_err m f1 f2 ((abs_sub _ _).trans ((add_le_add b1 b2).trans hsum))
    rw [two_u] at ye
    unfold bigF hypR
    simp only [Bool.false_eq_true, ite_false]
    rw [← hh]
    refine ⟨yf, ?_⟩
    have h' := big_real (σ := -1) hva (by rw [abs_neg, abs_one]) hGl ee' two_η e1 e2
      (by rw [neg_one_mul, ← sub_eq_add_neg]; exact ye)
    have e : val h * G + -1 * (val h / G) = Real.sinh X := by
      rw [hv]
      split_ifs with hs
      · have : Real.sinh X = -Real.sinh |X| := by rw [abs_of_neg hs, Real.sinh_neg, neg_neg]
        rw [this, Real.sinh_eq, hexp]; ring
      · have : Real.sinh X = Real.sinh |X| := by rw [abs_of_nonneg (show 0 ≤ X from not_lt.1 hs)]
        rw [this, Real.sinh_eq, hexp]; ring
    rw [e] at h'
    exact h'

end Mathri.Sinh.Tab
