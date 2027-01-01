/-
The FMA-free programs of `Mathri.Tan.F64.AnyMode.NoFma.Fn` in every rounding mode: `q + t` is within
`673·2^-69` of `tan x` (`tanNf_near`), so `tanNfF` is faithful in the directed modes (`tanNfF_spec`),
`tanNfCR` is NaN or `tan x` rounded in the mode from `2^-1020` (`tanNfCR_spec`), and the interval version
encloses strictly in all (`tanNfIn_spec`).
-/
module

public import Mathri.Tan.F64.AnyMode.NoFma.Fn
public import Mathri.Tan.Promise
public import Mathri.Tan.F64.AnyMode.Spec
public import Mathri.Sin.F64.AnyMode.NoFma.Spec
public import Mathri.Cos.F64.AnyMode.NoFma.Spec
import Mathri.Tan.F64.CR.Fn
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.IR.Lin Mathri.Sin Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `|sin x|` from `2^-27`. -/
theorem tnSin_low {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    1 / 2 ^ 61 ≤ |Real.sin (val x)| := by
  rcases lt_or_ge |val x| (1 / 2 ^ 26) with h | h
  · have h1 := Real.sin_ge_sub_cube (abs_nonneg (val x))
    have h2 : |val x| ^ 3 ≤ |val x| := by
      calc |val x| ^ 3 ≤ |val x| ^ 1 :=
            pow_le_pow_of_le_one (abs_nonneg _) (h.le.trans (by norm_num)) (by norm_num)
        _ = |val x| := pow_one _
    have h3 : Real.sin |val x| ≤ |Real.sin (val x)| := by
      rcases abs_choice (val x) with e | e <;> rw [e]
      · exact le_abs_self _
      · rw [Real.sin_neg]; exact neg_le_abs _
    linarith only [h1, h2, h3, hlo]
  · exact d1_sin_lower (onGrid_val hx) h (abs_val_lt_1024 hx)

private theorem wTanE_val' : Fin64 (ExecFloat.Binary.ofNatBits wTanE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wTanE : Binary64) = 768 / 2 ^ 69 := by
  have := of_decodes (w := wTanE) (q := 768 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- `|tan x|` from `2^-27`. -/
theorem tnTan_range {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    1 / 2 ^ 61 ≤ |Real.tan (val x)| ∧ |Real.tan (val x)| ≤ 2 ^ 61 := by
  have s1 := tnSin_low hx hlo
  have c1 := Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have c0 : 0 < |Real.cos (val x)| := lt_of_lt_of_le (by norm_num) c1
  have et : |Real.tan (val x)| = |Real.sin (val x)| / |Real.cos (val x)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div]
  constructor
  · rw [et, le_div_iff₀ c0]; linarith only [s1, Real.abs_cos_le_one (val x)]
  · rw [et, div_le_iff₀ c0]; linarith only [c1, Real.abs_sin_le_one (val x)]

/-- **`q + t` in any mode**, against `tan x`. -/
theorem tanNf_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wTanE) (tanNfQT T.ws m x).1 (tanNfQT T.ws m x).2
      (Real.tan (val x)) (768 / 2 ^ 69) (673 / 2 ^ 69) := by
  have s := anNfSin_near hok hcr m hx hlo
  have c := Mathri.Cos.anNfCos_near hok hcr m hx hlo
  have s1 := tnSin_low hx hlo
  have c1 := Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have sb := Real.abs_sin_le_one (val x)
  have cb := Real.abs_cos_le_one (val x)
  have le70 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61 := by norm_num
  obtain ⟨fq, ft, e1, e2⟩ := qtNf_spec m s.fh s.fl c.fh c.fl (le70.trans s1) sb (le70.trans c1) cb
    s.hv s.hl c.hv c.hl
  rw [← Real.tan_eq_sin_div_cos] at e1 e2
  obtain ⟨y1, y2⟩ := tnTan_range hx hlo
  obtain ⟨fE, vE⟩ := wTanE_val'
  refine ⟨fq, ft, fE, vE, by norm_num, by norm_num, by norm_num, e1,
    e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), le_trans ?_ y1,
    y2.trans ?_⟩
  · rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) ^ 61 = 2 ^ (61 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `tan y` just above a small `y ≥ 0`. -/
theorem tn_tan_near {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2 ^ 26) :
    y ≤ Real.tan y ∧ Real.tan y - y ≤ 1 / 2 ^ 53 * Real.tan y := by
  have hy1 : y ≤ 1 := h1.trans (by norm_num)
  have s2 := Real.sin_le h0
  have c1 := Real.one_sub_sq_div_two_le_cos (x := y)
  have y2 : y ^ 2 ≤ 1 / 2 ^ 52 := by
    calc y ^ 2 ≤ (1 / 2 ^ 26) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = _ := by norm_num
  have c0 : 0 < Real.cos y := by linarith only [c1, y2]
  have t1 : y ≤ Real.tan y := by
    rcases h0.lt_or_eq with h2 | h2
    · exact (Real.lt_tan h2 (by have := Real.pi_gt_three; linarith only [this, hy1])).le
    · rw [← h2, Real.tan_zero]
  have t3 : Real.tan y * Real.cos y = Real.sin y := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ c0.ne']
  have t4 : 1 - 1 / 2 ^ 53 ≤ Real.cos y := by linarith only [c1, y2]
  have := mul_le_mul_of_nonneg_left t4 (h0.trans t1)
  exact ⟨t1, by linarith only [this, t3, s2]⟩

private theorem tnTiny_cond {x : Binary64} (hx : Fin64 x) :
    (alt64Cond wTanNfTiny x → |val x| ≤ 1 / 2 ^ 26) ∧
      (¬ alt64Cond wTanNfTiny x → 1 / 2 ^ 27 ≤ |val x|) := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wTanNfTiny.toNat = 997 * 2 ^ 52 + 1 from rfl]
  have hw := toNatBits_lt64 x
  have e26 : (2 : ℝ) ^ (((997 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 26 := by norm_num
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases h' : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · have := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
      rw [e26] at this; exact this.le
    · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 997 * 2 ^ 52 := by omega
      have hw2 : ExecFloat.Binary.toNatBits x = 997 * 2 ^ 52 ∨
          ExecFloat.Binary.toNatBits x = 2 ^ 63 + 997 * 2 ^ 52 := by omega
      have v26 : val (ExecFloat.Binary.ofNatBits (997 * 2 ^ 52) : Binary64) = 1 / 2 ^ 26 ∧
          val (ExecFloat.Binary.ofNatBits (2 ^ 63 + 997 * 2 ^ 52) : Binary64) = -(1 / 2 ^ 26) := by
        constructor
        · have := (of_decodes (w := 997 * 2 ^ 52) (q := 1 / 2 ^ 26) (by decide +kernel)).2
          push_cast at this; exact this
        · have := (of_decodes (w := 2 ^ 63 + 997 * 2 ^ 52) (q := -(1 / 2 ^ 26)) (by decide +kernel)).2
          push_cast at this; exact this
      have ex := ExecFloat.Binary.ofNatBits_toNatBits x
      rcases hw2 with h2 | h2 <;> rw [h2] at ex <;> rw [← ex]
      · rw [v26.1, abs_of_pos (by positivity)]
      · rw [v26.2, abs_neg, abs_of_pos (by positivity)]
  · have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at this
    exact le_trans (by norm_num) this

/-- **`tan` in the directed modes without FMA**, faithful; `x` itself at `±0`. -/
theorem tanNfF_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    Fin64 (tanNfF T.ws m x) ∧
      |val (tanNfF T.ws m x) - Real.tan (val x)| ≤ ulp (Real.tan (val x)) ∧
      (val x = 0 → tanNfF T.ws m x = x) := by
  unfold tanNfF
  split_ifs with h
  · refine ⟨hx, ?_, fun _ => rfl⟩
    have hb := (tnTiny_cond hx).1 h
    refine le_trans ?_ (ulp_ge _)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    rcases le_total 0 (val x) with h0 | h0
    · rw [abs_of_nonneg h0] at hb
      obtain ⟨t1, t2⟩ := tn_tan_near h0 hb
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [t1]), abs_of_nonneg (h0.trans t1)]
      exact t2
    · rw [abs_of_nonpos h0] at hb
      obtain ⟨t1, t2⟩ := tn_tan_near (neg_nonneg.2 h0) hb
      rw [Real.tan_neg] at t1 t2
      rw [abs_of_nonneg (by linarith only [t1]), abs_of_nonpos (by linarith only [t1, h0])]
      linarith only [t2]
  · have hlo := (tnTiny_cond hx).2 h
    obtain ⟨h1, h2⟩ := (tanNf_near hok hcr m hx hlo).faithful (by norm_num) hm
    refine ⟨h1, h2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

/-- `tan x` is beyond `x`, away from zero, and close to it, below `2^-27`. -/
private theorem tn_tiny_side {v : ℝ} (h0 : v ≠ 0) (h : |v| < 1 / 2 ^ 27) :
    0 < (Real.tan v - v) * v ∧ |Real.tan v - v| ≤ |v| / 2 ^ 54 := by
  have key : ∀ y : ℝ, 0 < y → y < 1 / 2 ^ 27 → y < Real.tan y ∧ Real.tan y - y ≤ y / 2 ^ 54 := by
    intro y h0 h1
    have hy1 : y ≤ 1 := h1.le.trans (by norm_num)
    have s2 := Real.sin_le h0.le
    have c1 := Real.one_sub_sq_div_two_le_cos (x := y)
    have y2 : y ^ 2 ≤ 1 / 2 ^ 54 := by
      calc y ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
        _ = _ := by norm_num
    have c0 : 0 < Real.cos y := by linarith only [c1, y2]
    have t1 : y < Real.tan y :=
      Real.lt_tan h0 (by have := Real.pi_gt_three; linarith only [this, hy1])
    have t3 : Real.tan y * Real.cos y = Real.sin y := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ c0.ne']
    have t4 : 1 - 1 / 2 ^ 55 ≤ Real.cos y := by linarith only [c1, y2]
    have := mul_le_mul_of_nonneg_left t4 (h0.trans t1).le
    exact ⟨t1, by linarith only [this, t3, s2, h0]⟩
  rcases lt_or_gt_of_ne h0 with hn | hp
  · rw [abs_of_neg hn] at h ⊢
    obtain ⟨t1, t2⟩ := key (-v) (neg_pos.2 hn) h
    rw [Real.tan_neg] at t1 t2
    refine ⟨mul_pos_of_neg_of_neg (by linarith only [t1]) hn, ?_⟩
    rw [abs_of_neg (by linarith only [t1])]; linarith only [t2]
  · rw [abs_of_pos hp] at h ⊢
    obtain ⟨t1, t2⟩ := key v hp h
    refine ⟨mul_pos (by linarith only [t1]) hp, ?_⟩
    rw [abs_of_pos (by linarith only [t1])]; exact t2

/-- The word of `2^-1020`. -/
def wTanNfLo : BitVec 64 := 0x0030000000000000#64

/-- What a step off `x` below `2^-27` needs (`Mathri.F64.subStepM_isRound`, `fmaStepM_isRound`). -/
theorem tnTiny_step {x : Binary64} (hx : Fin64 x)
    (hl : ¬ alt64Cond wTanNfLo x) (h : alt64Cond wAnLo x) :
    2 ^ (-1020 : ℤ) ≤ |val x| ∧ |val x| ≤ 2 ^ (900 : ℤ) ∧
      0 < (Real.tan (val x) - val x) * (if true then val x else -val x) ∧
      |Real.tan (val x) - val x| ≤ |val x| / 2 ^ 54 := by
  have hw := toNatBits_lt64 x
  have low : 2 ^ (-1020 : ℤ) ≤ |val x| := by
    unfold alt64Cond at hl
    rw [word64_abs_toNat, show wTanNfLo.toNat = 3 * 2 ^ 52 from rfl] at hl
    have := (le_abs_of_word hx (T := 3) (by norm_num) (by omega)).1
    rwa [show ((3 : ℕ) : ℤ) - 1023 = -1020 by norm_num] at this
  have hb := (anLo_cond hx).1 h
  have h0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos _).trans_le low)
  obtain ⟨s1, s2⟩ := tn_tiny_side h0 hb
  refine ⟨low, (hb.le.trans (le_trans (by norm_num)
    (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 900)))), ?_, s2⟩
  simpa using s1

/-- The step off `x` below `2^-27`. -/
theorem tnTiny_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hl : ¬ alt64Cond wTanNfLo x) (h : alt64Cond wAnLo x) :
    IsRound m (Real.tan (val x)) (subStepM m true x) := by
  obtain ⟨h1, h2, h3, h4⟩ := tnTiny_step hx hl h
  exact subStepM_isRound hm hx h1 h2 h3 h4

/-- **`tan` in the directed modes without FMA**, rounded in the mode or NaN, from `2^-1020`. -/
theorem tanNfCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hl : ¬ alt64Cond wTanNfLo x) :
    tanNfCR T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.tan (val x)) (tanNfCR T.ws m x) := by
  unfold tanNfCR
  split_ifs with h
  · exact .inr (tnTiny_isRound hm hx hl h)
  · have hlo := (anLo_cond hx).2 h
    have e : tanNfArg x = x := by unfold tanNfArg; exact ite_eq_right h
    rw [e]
    exact zivDDN_spec m (tanNf_near hok hcr m hx hlo)

/-! ## The interval version -/

private theorem accTSCall_noRnd (Γ : List Ty) : (accTSCall Γ).noRnd = true := by
  have h : (accTSIR [.u64, .u64, .u64, .u64, .u64]).noRnd = true :=
    compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _
  simp only [accTSCall, accTSIRG, Exp.noRnd, Bool.true_and, Bool.and_true]
  exact excIR_noRnd rfl (by simp only [Exp.noRnd, h, Bool.and_self]) _

/-- The ends around `tan x` below `2^-27`: `x` and the next double away from zero. -/
private theorem tn_tiny_ends {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52) :
    (val x = 0 → endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) = (x, x)) ∧
      EnclX (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1
        (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2 (Real.tan (val x)) := by
  by_cases h0 : val x = 0
  · have hz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [word64_abs_toNat, show (0 : BitVec 64).toNat = 0 from rfl]
      by_contra hc
      exact (val_word_sign _ hx).2.2.1 hc h0
    have he := endsSF_zero_mag x hz
    refine ⟨fun _ => he, ?_⟩
    rw [he, h0, Real.tan_zero]
    exact ⟨by rw [← h0]; exact encl_self hx, fun h => absurd rfl h, fun h => absurd h (lt_irrefl 0),
      fun h => absurd h (lt_irrefl 0)⟩
  refine ⟨fun h => absurd h h0, enclX_ends ?_⟩
  have hlt := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
  rw [show (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 by norm_num] at hlt
  have hrn := roundAt_tan_tiny64 (onGrid_val hx) h0 hlt
  have hn : Nearest x (Real.tan (val x)) := nearest_of_rn hrn.symm
  have hs := (tn_tiny_side h0 hlt).1
  have hpos : 0 < val x → val x < Real.tan (val x) := fun h => by
    have := pos_of_mul_pos_left hs h.le; linarith only [this]
  have hneg : val x < 0 → Real.tan (val x) < val x := fun h => by
    have := neg_of_mul_pos_left hs h.le; linarith only [this]
  have hne : Real.tan (val x) - val x ≠ 0 := left_ne_zero_of_mul hs.ne'
  refine endsOK_of_near hx h0 hn (by rw [sub_self, abs_zero]; exact abs_pos.2 hne) ?_
  refine signW_of_val hx h0 (fun h => ?_) (fun h => ?_)
  · linarith only [hpos h]
  · linarith only [hneg h]

/-- **`tan_in` in the mode `m`** (axiom `Mathri.TMD.tan_in_tmd`), on a program `hl` of some `q + t` close to
`tan x` from `2^-27`. -/
theorem tanInFnM_spec {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} {wE : Nat} {e B : ℝ} {m : Mode}
    {qt : Binary64 → Binary64 × Binary64}
    (heval : ∀ x, hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = ((qt x).1, (qt x).2, ()))
    (hnear : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wE) (qt x).1 (qt x).2 (Real.tan (val x)) e B)
    (name : String) : TanSpec64In ((tanInFnM hl wE name).runM m) := by
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  have run : ∀ x h l, h = (qt x).1 → l = (qt x).2 →
      (tanInFnM hl wE name).runM m x =
        if (midIR (BitVec.ofNat 64 (996 * 2 ^ 52)) (BitVec.ofNat 64 ((2047 - 996) * 2 ^ 52))).evalP
            (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true then
          endsDD m (ExecFloat.Binary.ofNatBits wE) h l (truncEnds ((accTSCall []).evalP
            (fun w => ExecFloat.Binary.ofNatBits w)
            (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ubDD m
              (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wE) m) h l)))
              (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil))))
        else ((tanRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
          (tanRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) := by
    intro x h l eh el
    subst eh el
    refine inShellIR_cases_ub m rfl (by
        simp only [truncEndsIR, Exp.noRnd, accTSCall_noRnd, Bool.true_and]; rfl) rfl name x
      (heval x) fun d lb => truncEndsIR_eval _ _ ?_
    simp only [Exp.evalP, Env.get]
    exact accTSCall_top _ _ _ _
  have rest : ∀ x, tanRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 then
        ((endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1,
          (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2, ())
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ()) := by
    intro x
    simp only [tanRestIR, nanEndsIR, env3, Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval]
    rw [F64.word64_abs_toNat]
    rfl
  have low : ∀ x, ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52 →
      (tanInFnM hl wE name).runM m x =
        endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) := by
    intro x ht
    rw [run x _ _ rfl rfl, ite_eq_right (by rw [midIR_eval 996 (by norm_num)]; omega), rest,
      ite_eq_left (by omega)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hw := toNatBits_lt64 x
    have hfw := (fin_iff_word64 x).1 hx
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
    · rw [low x ht]; exact (tn_tiny_ends hx ht).2
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [e27] at hlo
    rw [run x _ _ rfl rfl, ite_eq_left ((midIR_eval 996 (by norm_num) x).2 (by omega))]
    have near := hnear hx hlo
    obtain ⟨fu, hu⟩ := near.ub_near
    exact endsDD_enclX m near
      (enclX_trunc (accTSCall_eval _ _ (by rw [Env.word]; exact word_cons_zero _ _)
        (word_cons_zero _ _) hx hlo fu hu))
  · have hf : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    have hw := toNatBits_lt64 x
    rw [run x _ _ rfl rfl, ite_eq_right (by rw [midIR_eval 996 (by norm_num)]; omega), rest, ite_eq_right (by omega)]
    exact ⟨by decide, by decide⟩
  · have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52 := by
      by_contra hc
      have hw := toNatBits_lt64 x
      have hfw := (fin_iff_word64 x).1 hx
      have := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
      rw [h0, abs_zero, e27] at this
      norm_num at this
    rw [low x ht]; exact (tn_tiny_ends hx ht).1 h0

/-- **`tan_in` in every mode without FMA** (axiom `Mathri.TMD.tan_in_tmd`). -/
theorem tanNfIn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (name : String) (m : Mode) :
    TanSpec64In ((tanInFnM (tanNfQTIR T.ws) wTanE name).runM m) :=
  tanInFnM_spec (tanNfQTIR_evalM T.ws m) (tanNf_near hok hcr m) name

/-- A program of `tan` within `2^p` ulp, run outside round-to-nearest as `g` on every finite `x`, `g` within
`2^p` ulp in the directed modes (`Mathri.AltMode64`). -/
theorem tan_alt64_of {f g : Fn1D} {p : ℤ} (hf : TanSpec64 f.run p) (m : Mode) (hm : m.InC)
    (hg : m = .down ∨ m = .up ∨ m = .towardZero → ∀ x, Fin64 x → Fin64 (g.runM m x) ∧
      |val (g.runM m x) - Real.tan (val x)| ≤ 2 ^ p * ulp (Real.tan (val x)) ∧
      (val x = 0 → g.runM m x = x)) :
    TanSpec64 (f.runAlt64 g wAnInf m) p := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key : ∀ x, f.runAlt64 g wAnInf m x = f.run x ∨
      (alt64Cond wAnInf x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wAnInf m x = g.runM m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, rfl⟩
    · exact .inl rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · exact ⟨(hg hd x (anInf_cond hc)).1, (hg hd x (anInf_cond hc)).2.1⟩
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd (anInf_cond hc) hx
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h3 x hx h0
    · exact (hg hd x (anInf_cond hc)).2.2 h0

/-- One ulp is within `2^p`. -/
theorem ulp_le_zpow_mul {p : ℤ} (hp : 0 ≤ p) (y : ℝ) : ulp y ≤ 2 ^ p * ulp y :=
  le_mul_of_one_le_left ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _))
    (one_le_zpow₀ (by norm_num) hp)

/-- A program of `tan` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `tanNfFn` on every
finite `x` (`Mathri.AltMode64`). -/
theorem tanNf_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TanSpec64 f.run p) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (name : String) (m : Mode) (hm : m.InC) :
    TanSpec64 (f.runAlt64 (tanNfFn T.ws name) wAnInf m) p :=
  tan_alt64_of hf m hm fun hd x hx => by
    rw [tanNfFn_runM]
    obtain ⟨g1, g2, g3⟩ := tanNfF_spec hok hcr hd hx
    exact ⟨g1, g2.trans (ulp_le_zpow_mul hp _), g3⟩

end Mathri.Tan
