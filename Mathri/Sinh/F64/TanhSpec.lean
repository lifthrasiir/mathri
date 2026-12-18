/-
The binary64 `tanh`'s `p0` (`Mathri.Sinh.tanhF64`) is faithful (`tanhF64_spec`, `tanhFn64_spec`),
with no axiom.

The shell reads `|x|` off the word of `x` and flips the sign of `x` into the result
(`Mathri.F64.sp64_odd`, `tanh` being odd): below `2^-27` it returns `x`, within `|x|³/2` of
`tanh x` (`Mathri.Sinh.tanh_tiny`), so within `2^-53` relative; below `1/8` the polynomial path
(`Mathri.Sinh.thPoly_spec`); below the word `wOneTh64` (`19.06…`) the exp path
(`Mathri.Sinh.thExp_spec`), on the kernel of `exp` at `-2|x|`; from it up `±1`, within `2^-53` of
`tanh x` (`Mathri.Sinh.tanh_big`), an ulp. `±∞` give `±1`, NaN gives NaN, `±0` give `±0`.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.TanhPoly
public import Mathri.Sinh.F64.TanhKernel
public import Mathri.Sinh.F64.Spec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Exact
import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words -/

theorem th_wa_tiny : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
theorem th_wa_poly : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num
theorem th_wa_one : wordAbs 0x40330fc1931f09ca = 2682674314446053 / 2 ^ 47 := by
  unfold wordAbs; norm_num

set_option maxRecDepth 10000 in
theorem th_one64 : Fin64 (F64.d64 F64.wOne64) ∧ val (F64.d64 F64.wOne64) = 1 := F64.wOne64_spec

set_option maxRecDepth 10000 in
private theorem th_neg_one : -(F64.d64 F64.wOne64) = none64 := by
  rw [← F64.sp64_xor_neg, toNatBits_ofNatBits_lt _ (by unfold F64.wOne64; norm_num)]
  rfl

/-! ## The ends -/

set_option maxRecDepth 100000 in
/-- `tanh` on NaN, `±∞` and `±0`. -/
theorem tanhG_ends (poly ex : Binary64 → Binary64) : TanhEnds64 (tanhG poly ex) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold tanhG inf64; rw [F64.sp64_absW, F64.sp64_inf_val, F64.sp64_sgn, F64.sp64_inf_val]
    simp only [show 0x7ff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num [wPolyTh64, wOneTh64]; rfl
  · unfold tanhG ninf64; rw [F64.sp64_absW, F64.sp64_ninf_val, F64.sp64_sgn, F64.sp64_ninf_val]
    simp only [show 0xfff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num [wPolyTh64, wOneTh64]; exact th_neg_one
  · have h := F64.sp64_nan_word hx
    unfold tanhG; rw [F64.sp64_absW]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold wPolyTh64; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by unfold wOneTh64; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact F64.sp64_isNaN_nan
  · have h := F64.sp64_zero hx h0
    unfold tanhG; rw [F64.sp64_absW, h]; norm_num [wPolyTh64, wTinyTh64]

/-! ## The paths -/

/-- Within `2^-53` relative: within an ulp. -/
private theorem th_rel_ulp {z f : ℝ} (h : |z - f| ≤ |f| / 2 ^ 53) : |z - f| ≤ 2 ^ (0 : ℤ) * ulp f := by
  have := ulp_ge f
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  rw [zpow_zero, one_mul]; linarith only [this, h]

/-- Below `2^-27`, `x` is within `2^-53` relative of `tanh x`. -/
private theorem th_tiny {x : ℝ} (h : |x| ≤ 1 / 2 ^ 27) : |x - Real.tanh x| ≤ |Real.tanh x| / 2 ^ 53 := by
  have ht := tanh_tiny (h.trans (by norm_num))
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 54 := by
    calc |x| ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h 2
      _ = 1 / 2 ^ 54 := by norm_num
  have h3 : |x| ^ 3 ≤ |x| * (1 / 2 ^ 54) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg x)
  have tri := abs_sub_abs_le_abs_sub x (Real.tanh x)
  have ht' : |x - Real.tanh x| ≤ |x| ^ 3 / 2 := by rw [abs_sub_comm]; exact ht
  linarith only [ht', h3, tri, abs_nonneg x]

/-- From `19` up, `1` is within an ulp of `tanh a`. -/
private theorem th_one {a : ℝ} (h : 19 ≤ a) : |1 - Real.tanh a| ≤ ulp (Real.tanh a) := by
  obtain ⟨h1, h2⟩ := tanh_big h
  have hu := ulp_ge_pow (v := Real.tanh a) (E := -1)
    (by rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hu
  rw [abs_le]; constructor <;> linarith only [h1, h2, hu]

/-- The tiny branch: `x`. -/
private theorem th_tiny_br {x : Binary64} (hx : Fin64 x)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000) :
    Fin64 x ∧ |val x - Real.tanh (val x)| ≤ 2 ^ (0 : ℤ) * ulp (Real.tanh (val x)) := by
  refine ⟨hx, th_rel_ulp (th_tiny ?_)⟩
  have := F64.sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h2
  rw [th_wa_tiny, max_eq_left (by norm_num)] at this
  exact this

/-- What the polynomial branch needs of its path: faithful on `2^-27 ≤ a < 1/8`. -/
def ThPolyGood (poly : Binary64 → Binary64) : Prop :=
  ∀ a : Binary64, Fin64 a → 1 / 2 ^ 27 ≤ val a → val a < 1 / 8 →
    Fin64 (poly a) ∧ |val (poly a) - Real.tanh (val a)| ≤ ulp (Real.tanh (val a))

/-- The polynomial branch, around any faithful path. -/
private theorem th_poly_brK {poly : Binary64 → Binary64} (hp : ThPolyGood poly) {x : Binary64} (hx : Fin64 x)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000) :
    Fin64 (F64.a64Sgn (poly (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) ∧
      |val (F64.a64Sgn (poly (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) -
        Real.tanh (val x)| ≤ 2 ^ (0 : ℤ) * ulp (Real.tanh (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, -, va, ha⟩ := F64.sp64_abs hx hn
  rw [F64.sp64_absW] at fa va
  have hm := hp _ fa
    (by rw [va, ← th_wa_tiny]; exact F64.sp64_le (by norm_num) (by omega))
    (by rw [va, ← th_wa_poly]; exact F64.sp64_lt hn h1)
  rw [va] at hm
  exact F64.sp64_odd Real.tanh_neg hx hn hm.1 hm.2

/-- The polynomial branch. -/
private theorem th_poly_br {x : Binary64} (hx : Fin64 x)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000) :
    Fin64 (F64.a64Sgn (thPolyF (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) ∧
      |val (F64.a64Sgn (thPolyF (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) -
        Real.tanh (val x)| ≤ 2 ^ (0 : ℤ) * ulp (Real.tanh (val x)) :=
  th_poly_brK (fun _ fa h0 h1 => thPoly_spec fa h0 h1) hx h1 h2

/-- The range of the kernel's argument `-2a`. -/
theorem th_kb {v : ℝ} (h0 : 1 / 8 ≤ v) (h1 : v ≤ 20) :
    -1075 * Real.log 2 < -(2 * v) ∧ -(2 * v) < 1024 * Real.log 2 := by
  have hL := thLog2_gt
  constructor <;> nlinarith only [h0, h1, hL]

/-- The exp branch, around any kernel and quotient. -/
private theorem th_exp_brK {ker : Ker64} {dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64}
    (hK : ChKerGood ker) (hdv : ThDivGood dv) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca) :
    Fin64 (F64.a64Sgn (thExpK ker dv (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) ∧
      |val (F64.a64Sgn (thExpK ker dv (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) -
        Real.tanh (val x)| ≤ 2 ^ (0 : ℤ) * ulp (Real.tanh (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, -, va, ha⟩ := F64.sp64_abs hx hn
  rw [F64.sp64_absW] at fa va
  have hlo : 1 / 8 ≤ val (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
    rw [va, ← th_wa_poly]; exact F64.sp64_le (by norm_num) (by omega)
  have hhi : val (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) ≤ 20 := by
    have := F64.sp64_lt hn h3
    rw [th_wa_one] at this; rw [va]; exact le_of_lt (lt_of_lt_of_le this (by norm_num))
  have aa : |val (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))| ≤ 2 ^ 60 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hlo)]; exact le_trans hhi (by norm_num)
  obtain ⟨fm, vm⟩ := th_m fa aa
  have kp := hK _ fm (by rw [vm]; exact (th_kb hlo hhi).1) (by rw [vm]; exact (th_kb hlo hhi).2)
  rw [vm] at kp
  have hm := thExpK_spec hdv hlo hhi kp
  rw [va] at hm
  exact F64.sp64_odd Real.tanh_neg hx hn hm.1 hm.2

/-- The exp branch. -/
private theorem th_exp_br {E : E64eWords} (hK : ChKerGood (efKer64F E)) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000)
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca) :
    Fin64 (F64.a64Sgn (thExpF E (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) ∧
      |val (F64.a64Sgn (thExpF E (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) x) -
        Real.tanh (val x)| ≤ 2 ^ (0 : ℤ) * ulp (Real.tanh (val x)) := by
  rw [thExpF_eq]
  exact th_exp_brK hK thDivF_good hx h1 h3

/-- The branch of `±1`. -/
private theorem th_one_br {x : Binary64} (hx : Fin64 x)
    (h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca) :
    Fin64 (F64.a64Sgn (F64.d64 F64.wOne64) x) ∧
      |val (F64.a64Sgn (F64.d64 F64.wOne64) x) - Real.tanh (val x)| ≤
        2 ^ (0 : ℤ) * ulp (Real.tanh (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨f1, v1⟩ := th_one64
  refine F64.sp64_odd Real.tanh_neg hx hn f1 ?_
  rw [v1]
  refine th_one ?_
  have := F64.sp64_le (by norm_num) (not_lt.1 h3)
  rw [th_wa_one] at this; exact le_trans (by norm_num) this

set_option maxRecDepth 100000 in
/-- **`p0` is faithful**, around a faithful polynomial path, a kernel that keeps
`E64KerOK` and a faithful quotient. -/
theorem tanhK_spec {poly : Binary64 → Binary64} {ker : Ker64}
    {dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64} (hp : ThPolyGood poly)
    (hK : ChKerGood ker) (hdv : ThDivGood dv) : TanhSpec64 (tanhG poly (thExpK ker dv)) 0 := by
  refine ⟨fun x hx => ?_, tanhG_ends _ _⟩
  have hfl := F64.sp64_fin_lt hx
  unfold tanhG
  rw [F64.sp64_absW]
  simp only [wTinyTh64, wPolyTh64, wOneTh64]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fc0000000000000
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000
    · simp only [h2, ↓reduceIte]
      exact th_tiny_br hx h2
    · simp only [h2, ↓reduceIte]
      exact th_poly_brK hp hx h1 h2
  · simp only [h1, ↓reduceIte]
    by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca
    · simp only [h3, ↓reduceIte]
      exact th_exp_brK hK hdv hx h1 h3
    · have h4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000001 := by omega
      simp only [h3, h4, ↓reduceIte]
      exact th_one_br hx h3

/-- **`p0` is faithful**, around a kernel that keeps `E64KerOK`. -/
private theorem tanhF64_spec' {E : E64eWords} (hK : ChKerGood (efKer64F E)) : TanhSpec64 (tanhF64 E) 0 := by
  show TanhSpec64 (tanhG thPolyF (thExpF E)) 0
  rw [thExpF_eq]
  exact tanhK_spec (fun _ fa h0 h1 => thPoly_spec fa h0 h1) hK thDivF_good

/-- **`p0` is faithful.** -/
private theorem tanhF64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) : TanhSpec64 (tanhF64 E) 0 :=
  tanhF64_spec' fun _ hx hl hhi => efKer64F_spec hI hx hl hhi

/-- **`p0` as a program is faithful.** -/
theorem tanhFn64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (name : String) : TanhSpec64 (tanhFn64 E name).run 0 := by
  rw [show (tanhFn64 E name).run = tanhF64 E from funext (tanhFn64_run E name)]
  exact tanhF64_spec hI

end Mathri.Sinh
