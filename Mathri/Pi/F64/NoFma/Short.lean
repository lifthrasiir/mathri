/-
The binary64 `sinpi`, `cospi` and `tanpi` without FMA on the short reduction: `t·π/128` as the single
product `rh = RN(t·P1)` with `rl = -0` (`ppn1DD`), within `2^-52` relative (`ppn1DD_spec`), enough
for the kernels within `2^9` ulps and more. The C compiler drops the additions of `-0`, so the
kernels see `rh` alone.

`tanpi` divides a `sin` kernel at `K` and `K + 64` (`Mathri.Tan.tanKerD`); `ppKerOKe_tanD` is
`Mathri.Tan.tanKerD_ok` for a reduction within any `ε` the kernel accepts.
-/
module

public import Mathri.Pi.F64.Spec
public import Mathri.Tan.F64.Div

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.Cos Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `-0`. -/
def wNZ : Nat := 0x8000000000000000

theorem nz_val : Fin64 (ExecFloat.Binary.ofNatBits wNZ : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wNZ : Binary64) = ((0 : ℚ) : ℝ) :=
  F64.of_decodes (by decide +kernel)

/-- `t·π/128` as one product, and `-0`. -/
def ppn1DD (t : Binary64) : Binary64 × Binary64 :=
  (t * ExecFloat.Binary.ofNatBits wP1, ExecFloat.Binary.ofNatBits wNZ)

set_option maxHeartbeats 1000000 in
/-- **The short reduction is `t·π/128` to `2^-52` relative**, with the bounds the kernels ask, for
`|t| ≤ 1/2` a multiple of `2^-105`. -/
theorem ppn1DD_spec {t : Binary64} (ht : Fin64 t) (htb : |val t| ≤ 1 / 2)
    (hz : ∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppn1DD t).1 ∧ Fin64 (ppn1DD t).2 ∧ |val (ppn1DD t).1| ≤ 1 / 80 ∧
      |val (ppn1DD t).2| ≤ 1 / 2 ^ 51 * |val (ppn1DD t).1| + 1 / 2 ^ 76 ∧
      (val (ppn1DD t).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppn1DD t).1|) ∧
      |val (ppn1DD t).1 + val (ppn1DD t).2 - val t * Real.pi / 128| ≤
        1 / 2 ^ 52 * |val t * Real.pi / 128| + 1 / 2 ^ 200 := by
  obtain ⟨-, -, -, ⟨hP1f, hP1v⟩, -, -⟩ := ppConsts
  push_cast at hP1v
  obtain ⟨fNZ, vNZ⟩ := nz_val
  push_cast at vNZ
  simp only [ppn1DD]
  set T := val t with hT
  set P1 : Binary64 := ExecFloat.Binary.ofNatBits wP1
  have hP1b : |val P1| ≤ 1 / 40 := by rw [hP1v]; norm_num [abs_le]
  obtain ⟨frh, erh, -⟩ := rn_mul ht hP1f htb hP1b (by norm_num)
  rw [hP1v] at erh
  have hη := η_le
  have hTa := abs_nonneg T
  set P : ℝ := 7074237752028440 / 2 ^ 58 with hP
  have hP0 : (0 : ℝ) < P := by rw [hP]; norm_num
  have hTP : |T * P| = |T| * P := by rw [abs_mul, abs_of_pos hP0]
  rw [hTP] at erh
  have hdd := pp_pi_dd
  have hpi := Real.pi_gt_d2
  have hpi4 := Real.pi_lt_d2
  -- `|P - π/128| ≤ 2^-59`
  have hPe : |P - Real.pi / 128| ≤ 9 / 2 ^ 63 := by
    have e : P - Real.pi / 128 = (P + 4967757600021511 / 2 ^ 112 - Real.pi / 128) -
        4967757600021511 / 2 ^ 112 := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 112)]
    linarith only [hdd]
  have hTpi : |T * Real.pi / 128| = |T| * (Real.pi / 128) := by
    rw [mul_div_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
  have hrhb : |val (t * P1)| ≤ |T| * P + (1 / 9007199254740992 * (|T| * P) + 1 / 2 ^ 200) := by
    have := abs_le_of_sub erh; rw [hTP] at this; rw [u_eq] at this; linarith only [this, hη]
  refine ⟨frh, fNZ, ?_, ?_, ?_, ?_⟩
  · have : |T| * P ≤ 1 / 2 * P := mul_le_mul_of_nonneg_right htb hP0.le
    rw [hP] at this hrhb; linarith only [this, hrhb, hTa]
  · rw [vNZ, abs_zero]; positivity
  · obtain ⟨z, hz⟩ := hz
    rcases eq_or_ne z 0 with h0 | h0
    · left
      rw [mul_val frh, ← hT, hz, h0, Int.cast_zero, zero_mul, zero_mul, Model.roundAt_zero]
    · right
      have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      have hT1 : 1 / 2 ^ 105 ≤ |T| := by
        rw [hz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-105 : ℤ))]
        have : (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 := by norm_num
        rw [this]; exact le_mul_of_one_le_left (by positivity) hz1
      have h1 := abs_sub_abs_le_abs_sub (T * P) (val (t * P1))
      rw [abs_sub_comm, hTP] at h1
      have h2 : 1 / 2 ^ 105 * P ≤ |T| * P := mul_le_mul_of_nonneg_right hT1 hP0.le
      rw [u_eq] at erh
      rw [hP] at h2 erh h1
      linarith only [h1, h2, erh, hη, hTa]
  · rw [vNZ, add_zero, hTpi]
    have e : val (t * P1) - T * Real.pi / 128 = (val (t * P1) - T * P) + T * (P - Real.pi / 128) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 : |T| * |P - Real.pi / 128| ≤ |T| * (9 / 2 ^ 63) := mul_le_mul_of_nonneg_left hPe hTa
    have h2 : |T| * P ≤ |T| * (Real.pi / 128 + 9 / 2 ^ 63) := by
      apply mul_le_mul_of_nonneg_left _ hTa
      have := le_abs_self (P - Real.pi / 128); linarith only [this, hPe]
    have h3 : |T| * (9 / 2 ^ 63) ≤ |T| * (Real.pi / 128) * (1 / 2 ^ 54) := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hTa; linarith only [hpi]
    have h4 : 0 ≤ |T| * (Real.pi / 128) := by positivity
    rw [u_eq] at erh
    linarith only [erh, h1, h2, h3, h4, hη, hTa]

theorem ppn1DD_ok : PPDDOK ppn1DD (1 / 2 ^ 52) (1 / 2 ^ 200) :=
  fun ht htb hz => ppn1DD_spec ht htb hz

/-- The rest of the main path on the short reduction and the kernel program `kerIR`, in the
context `RestCtx`. -/
def ppn1RestIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn) :
    Exp RestCtx .f64 :=
  -- [rh, i, t, …]
  .note (.rem "Short reduction: t*pi/128 as the single product rh = t*P1 (P1 about pi/128)") <|
  .note (.rem "with rl = -0, which the compiler drops; rh is within 2^-52 relative.") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wP1)) <|
  -- [rl, rh, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ "rl" (.f64 wNZ) <|
  .note (.rem "The kernel on rh + rl, with the sign of the result applied by XOR.") <|
  .ofBits64 (.xor (.bits64 kerIR) (ppSgnIR fn (v# 11)))

set_option maxRecDepth 10000 in
private theorem ppn1RestIR_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (fn : PiFn) :
    RestIROK (ppn1RestIR kerIR fn) (ppRestT (ppKtD ppn1DD ker) fn) := by
  intro i t kf y a2 n2 h a ax ux x
  cases fn <;>
  · simp only [ppn1RestIR, ppSgnIR, Exp.evalP, Env.get]
    rw [hk]
    unfold ppRestT ppKtD ppn1DD ppSgn
    rfl

/-- The program without FMA on the short reduction and the kernel program `kerIR`. -/
def ppn1FnK (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn)
    (name : String) : Fn1D :=
  ⟨name, ppIRG fn (ppMainIRG fn (ppn1RestIR kerIR fn)) (ppTinyIR fn)⟩

/-- **The binary64 `sinpi`, `cospi` and `tanpi` on the short reduction within `2^p` ulps**, on a
kernel program `kerIR` that keeps the promise `PPKerOKe` on a reduction within `2^-52` relative. -/
theorem ppn1FnK_spec (fn : PiFn) {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hir : D1KerIR kerIR ker)
    (hk : PPKerOKe fn ker p (1 / 2 ^ 52) (1 / 2 ^ 200)) (hp : 0 ≤ p) (name : String) :
    PiSpec64 fn (ppn1FnK kerIR fn name).run (some p) := by
  have e : (ppn1FnK kerIR fn name).run = ppFT (ppKtD ppn1DD ker) fn :=
    funext (ppIRG_run fn (ppn1RestIR_ok hir fn) (ppTinyIR_ok fn) name)
  rw [e]
  exact ppFT_spec fn (ppKtD_ok ppn1DD_ok hk) hp

set_option maxRecDepth 10000 in
/-- **`tanpi` on the quotient of a `sin` kernel** within `E·|sin X|` from a reduction within `ε`:
`Mathri.Tan.tanKerD_ok` on a reduction within `ε' ≤ ε`. -/
theorem ppKerOKe_tanD {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {ε ε' δ E : ℝ} {p : ℤ}
    (hk : D1KerRel ker ε E) (hε : ε' ≤ ε) (hδ : δ ≤ 1 / 2 ^ 125) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 4)
    (hp : (2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139) * 2 ^ 53 ≤
      2 ^ p) :
    PPKerOKe .tan (tanKerD ker) p ε' δ := by
  intro i K m rh rl A r hidx frh frl hh hl hrh0 hrb hred hX hS hC
  set x := Real.pi * A - m * (2 * Real.pi) with hx
  have hxr : x = K * Real.pi / 128 + r := by rw [hx, hX]; ring
  have hsx : Real.sin x = Real.sin (Real.pi * A) := by rw [hx, Real.sin_sub_int_mul_two_pi]
  have hcx : Real.cos x = Real.cos (Real.pi * A) := by rw [hx, Real.cos_sub_int_mul_two_pi]
  have htx : Real.tan x = Real.tan (Real.pi * A) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsx, hcx]
  rw [← hsx] at hS; rw [← hcx] at hC
  have hl' : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70 := by
    have := abs_nonneg (val rh); linarith only [this, hl]
  have hred' : |val rh + val rl - r| ≤ ε * |r| + 1 / 2 ^ 125 := by
    have := mul_le_mul_of_nonneg_right hε (abs_nonneg r); linarith only [this, hred, hδ]
  obtain ⟨fs, es⟩ := hk (X := x) (r := r) hidx frh frl hh hl' hrh0 (by rw [hxr]) hrb hred' hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc, ec⟩ := hk (X := x + Real.pi / 2) (r := r) (idx_add64 hidx) frh frl
    hh hl' hrh0 (by rw [hxr]; congr 1; push_cast; ring) hrb hred' hS'
  rw [Real.sin_add_pi_div_two] at ec
  have hCp : 0 < |Real.cos x| := lt_of_lt_of_le (by norm_num) hC
  obtain ⟨hc0, hq⟩ := quot_rel es ec hE0 hE (abs_pos.1 hCp)
  rw [← Real.tan_eq_sin_div_cos] at hq
  have hTl : 1 / 2 ^ 61 ≤ |Real.tan x| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hCp]
    exact (mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one x)).trans hS
  have ha : 2 * E * (1 + 2 * E) ≤ 1 := by
    have := mul_le_mul (by linarith only [hE] : 2 * E ≤ 1 / 2) (by linarith only [hE] : 1 + 2 * E ≤ 3 / 2)
      (by linarith only [hE0]) (by norm_num)
    linarith only [this]
  have fq : Fin64 (tanKerD ker i rh rl) := by
    refine div_fin fs fc hc0 (fin_le ?_)
    have hT : |Real.tan x| ≤ 2 ^ 61 := by
      rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ hCp]
      calc |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
        _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
        _ ≤ 2 ^ 61 * |Real.cos x| := by gcongr
    have h1 := abs_le_of_sub hq
    have h2 : 2 * E * (1 + 2 * E) * |Real.tan x| ≤ |Real.tan x| :=
      mul_le_of_le_one_left (abs_nonneg _) ha
    linarith only [h1, h2, hT]
  refine ⟨fq, ?_⟩
  have hpf : TMD.pifR PiFn.tan A = Real.tan x := by rw [htx]; rfl
  rw [hpf]
  unfold tanKerD at fq ⊢
  rw [div_val fc fq]
  exact ulp_of_rel64 (rel_round64 hq hTl) hp

end Mathri.Pi
