/-
The binary32 `asind`, `acosd` and `atand` on a program `g` of the binary64 `asin`, `acos` or `atan`:
`RN32(g(x)·RN(180/π))`, with NaN off the domain and `±90` at the infinities of `atand`. With `g`
within one ulp of the radians, the value before the last rounding is within `2^-48` relative, so the
result is faithful (`arcFn_spec`).
-/
module

public import Mathri.Special.ArcDeg.Spec
public import Mathri.Atan.Spec
public import Mathri.F64.Cvt
import Mathri.F64.Err
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.InShellSpec
import Mathri.F32.EFT
import Mathri.Real.PiBounds
import Mathri.Pi.F32.Spec
import Mathri.Sin.F32.CR.Faithful

@[expose] public section

namespace Mathri.Special.ArcDeg

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(180/π)`. -/
def wDeg : Nat := 0x404ca5dc1a63c1f8

/-- The degrees from the program `g` of the radians. -/
def arcMain (g : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  rndF (g (extF x) * ExecFloat.Binary.ofNatBits wDeg)

/-- The first word of `|x|` where the main path no longer applies: that of `+∞` for `atand`, and the
one after `1`. -/
def arcLim : ArcFn → BitVec 32
  | .tan => 0x7f800000#32
  | _ => 0x3f800001#32

/-- The result off the domain: `±90` at `±∞` for `atand`, else NaN. -/
def arcOff : ArcFn → BitVec 32 → Binary32
  | .tan, ux => if ux &&& 0x7fffffff#32 = 0x7f800000#32 then
      ExecFloat.Binary.ofNatBits (0x42b40000#32 ||| (ux &&& 0x80000000#32)).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  | _, _ => ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The whole function. -/
def arcF (fn : ArcFn) (g : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (arcLim fn).toNat then
    arcMain g x
  else arcOff fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- `arcOff`, in the context `[ux, x]`. -/
def arcOffIR : ArcFn → Exp [.u32, .f32] .f32
  | .tan => .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.ofBits (.or (.word 0x42b40000#32) (.and (v# 0) (.word 0x80000000#32))))
      (.ofBits (.word 0x7fc00000#32))
  | _ => .flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))

/-- The program, on the binary64 program `body`, called `name64` in the C. -/
def arcFn (fn : ArcFn) (name64 : String) (body : Exp [.f64] .f64) (name : String) : Fn1 :=
  ⟨name, .let_ "" (.bits (v# 0))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (arcLim fn)))
      (.rnd (.mul64 (.call (ps := [.f64]) name64 .hot body (.tcons (.ext (v# 1)) .tnil)) (.f64 wDeg)))
      (arcOffIR fn))⟩

theorem arcFn_run (fn : ArcFn) (name64 n64 : String) (body : Exp [.f64] .f64) (name : String)
    (x : Binary32) :
    (arcFn fn name64 body name).run x = arcF fn (Fn1D.run ⟨n64, body⟩) x := by
  cases fn <;>
  · unfold arcFn Fn1.run Exp.eval
    simp only [arcOffIR, Exp.evalP, Env.get, decide_eq_true_eq]
    unfold arcF arcMain arcOff
    rfl

/-! ## The error -/

private theorem deg_err : |(8063664102031864 / 2 ^ 47 : ℝ) - 180 / Real.pi| ≤ 1 / 2 ^ 47 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  simp only [Mathri.Real.piLo, Mathri.Real.piHi] at h1 h2
  push_cast at h1 h2
  have hp := Real.pi_pos
  have e : 180 / Real.pi * Real.pi = 180 := by field_simp
  set q := 180 / Real.pi with hq
  have hq0 : 0 < q := by positivity
  rw [abs_le]
  constructor
  · by_contra h
    have h' : 8063664102031864 / 2 ^ 47 + 1 / 2 ^ 47 < q := by linarith only [h]
    have := mul_lt_mul_of_pos_right h' hp
    linarith only [this, e, h1]
  · by_contra h
    have h' : q < 8063664102031864 / 2 ^ 47 - 1 / 2 ^ 47 := by linarith only [h]
    have := mul_lt_mul_of_pos_right h' hp
    linarith only [this, e, h2]

/-- A binary32 of magnitude below `2^-149` is zero. -/
private theorem grid_zero {v : ℝ} (hg : F32.OnGrid v) (h : |v| < 1 / 2 ^ 149) : v = 0 := by
  obtain ⟨n, e, rfl, -, he⟩ := hg
  by_contra h0
  have hn : n ≠ 0 := by rintro rfl; simp at h0
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h2
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)] at h
  have := mul_le_mul h1 h2 (by norm_num) (abs_nonneg _)
  linarith only [this, h]

/-- **The main path is faithful** on radians `y` within an ulp of `θ`, `|θ| ≤ 4`. -/
private theorem main_acc {y : Binary64} (hy : Fin64 y) {θ : ℝ} (hθ : |θ| ≤ 4)
    (he : |val y - θ| ≤ 2 ^ (0 : ℤ) * ulp θ) :
    Close32 0 (rndF (y * ExecFloat.Binary.ofNatBits wDeg)) (θ * (180 / Real.pi)) := by
  obtain ⟨hcf, hcv⟩ := of_decodes (w := wDeg) (q := 8063664102031864 / 2 ^ 47) (by decide +kernel)
  push_cast at hcv
  rw [zpow_zero, one_mul] at he
  have hu : ulp θ ≤ 2 * (1 / 9007199254740992 * |θ| + 1 / 2 ^ 200) := by
    have h := halfUlp_le θ
    rw [u_eq] at h
    have h2 : ulp θ = 2 * Model.halfUlpAt fmt θ := by unfold ulp Model.halfUlpAt; ring
    rw [h2]; linarith only [h, η_le]
  have h0 := abs_nonneg θ
  have hyb : |val y| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val y) θ; linarith only [this, he, hu, hθ]
  have hmb : |val y * (8063664102031864 / 2 ^ 47)| ≤ 300 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8063664102031864 / 2 ^ 47)]
    linarith only [hyb, abs_nonneg (val y)]
  have hmf : Fin64 (y * ExecFloat.Binary.ofNatBits wDeg) := mul_fin hy hcf (by
    rw [hcv]; exact hmb.trans (le_trans (by norm_num) two64_le))
  have hme := weaken_η (roundAt_err (val y * (8063664102031864 / 2 ^ 47)))
  rw [← hcv, ← mul_val hmf, hcv] at hme
  set v := val (y * ExecFloat.Binary.ofNatBits wDeg) with hv
  set q := 180 / Real.pi with hq
  have hdeg := deg_err
  rw [← hq] at hdeg
  have hd := abs_le.1 hdeg
  have hq57 : 57 ≤ q := by linarith only [hd.2]
  have hq58 : q ≤ 58 := by linarith only [hd.1]
  have hR : |θ * q| = |θ| * q := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < q by linarith only [hq57])]
  have hR1 : 57 * |θ| ≤ |θ * q| := by
    rw [hR]; have := mul_le_mul_of_nonneg_left hq57 h0; linarith only [this]
  -- the three errors
  have e1 : |(val y - θ) * (8063664102031864 / 2 ^ 47)| ≤ 58 * |val y - θ| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8063664102031864 / 2 ^ 47)]
    linarith only [abs_nonneg (val y - θ)]
  have e2 : |θ * (8063664102031864 / 2 ^ 47 - q)| ≤ |θ| * (1 / 2 ^ 47) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdeg h0
  have e3 : |val y * (8063664102031864 / 2 ^ 47)| ≤ 58 * (|θ| + |val y - θ|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8063664102031864 / 2 ^ 47)]
    have := abs_sub_abs_le_abs_sub (val y) θ
    linarith only [this, abs_nonneg (val y)]
  have hsum : |v - θ * q| ≤ 1 / 2 ^ 48 * |θ * q| + 1 / 2 ^ 180 := by
    have t1 := abs_add_le (v - val y * (8063664102031864 / 2 ^ 47))
      ((val y - θ) * (8063664102031864 / 2 ^ 47) + θ * (8063664102031864 / 2 ^ 47 - q))
    have t2 := abs_add_le ((val y - θ) * (8063664102031864 / 2 ^ 47)) (θ * (8063664102031864 / 2 ^ 47 - q))
    rw [show v - val y * (8063664102031864 / 2 ^ 47) + ((val y - θ) * (8063664102031864 / 2 ^ 47) +
      θ * (8063664102031864 / 2 ^ 47 - q)) = v - θ * q by ring] at t1
    linarith only [t1, t2, hme, e1, e2, e3, he, hu, hR1, h0]
  have hv2 : |v| ≤ 2 ^ (127 : ℤ) := by
    refine le_trans (b := (2 : ℝ) ^ (10 : ℤ)) ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have := abs_sub_abs_le_abs_sub v (val y * (8063664102031864 / 2 ^ 47))
    norm_num; linarith only [this, hme, hmb]
  obtain ⟨rf, rv⟩ := rnd_spec hmf hv2
  refine ⟨rf, ?_⟩
  rw [zpow_zero, one_mul, rv]
  by_cases hz : θ * q = 0
  · -- a zero: the value rounds to zero
    rw [hz, abs_zero, sub_zero] at hsum
    have hn := F32.round_nearest (g := 0) ⟨0, 0, by simp, by norm_num, by norm_num⟩ v
    rw [zero_sub, abs_neg] at hn
    have ht := abs_sub_abs_le_abs_sub (Model.roundAt F32.fmt v) v
    have h1 := grid_zero (F32.onGrid_roundAt v) (by linarith only [hn, ht, hsum])
    rw [hz, h1, sub_zero, abs_zero]
    exact Mathri.Sin.ulp_nonneg32 _
  · refine F32.faithful (hsum.trans ?_)
    have u1 := Mathri.Pi.ulp_ge_min hz
    have u2 := F32.half_ulp_rel (θ * q)
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at u1
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at u2
    linarith only [u1, u2, abs_nonneg (θ * q)]

/-! ## The branches -/

private theorem word_lt_one {x : Binary32} :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat ↔
      F32.Fin32 x ∧ |F32.val x| ≤ 1 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have e : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
  rw [F32.word_and_abs _ hw, show (0x3f800001#32).toNat = 0x3f800001 from rfl]
  constructor
  · intro h
    have hf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    obtain ⟨c1, c2, -⟩ := F32.word_cmp32 hf (c := 0x3f800000) (by norm_num)
    rw [e] at c1 c2
    refine ⟨hf, ?_⟩
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with g | g
    · exact (c1 g).le
    · exact (c2 (by omega)).le
  · rintro ⟨hf, h⟩
    obtain ⟨-, -, c3⟩ := F32.word_cmp32 hf (c := 0x3f800000) (by norm_num)
    rw [e] at c3
    by_contra g
    exact absurd (c3 (by omega)) (not_lt.2 h)

private theorem word_lt_inf {x : Binary32} :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat ↔
      F32.Fin32 x := by
  refine ⟨fun h => ?_, F32.word_lt_fin⟩
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [F32.word_and_abs _ hw, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at h
  exact (F32.fin_iff_word x).2 (by omega)

/-- A zero goes to itself when `g` keeps the zeros. -/
private theorem main_zero {g : Binary64 → Binary64} (hg : ∀ x : Binary64, Fin64 x → val x = 0 → g x = x)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) : arcMain g x = x := by
  obtain ⟨xf, xv⟩ := ext_spec hx
  unfold arcMain
  rw [hg _ xf (xv.trans h0)]
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31 := by omega
  have ex : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits (2 ^ 31) := by
    rcases this with e | e
    · left; rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
    · right; rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
  rcases ex with rfl | rfl <;> decide +kernel

/-- What `g` must promise. -/
def ArcOK64 : ArcFn → (Binary64 → Binary64) → Prop
  | .sin, g => Atan.AsinSpec64 g 0
  | .cos, g => Atan.AcosSpec64 g 0
  | .tan, g => Atan.AtanSpec64 g 0

/-- **The promise of the binary32 `asind`, `acosd` and `atand`**, on a faithful binary64 program. -/
theorem arcFn_spec {fn : ArcFn} {n64 : String} {body : Exp [.f64] .f64}
    (h : ArcOK64 fn (Fn1D.run ⟨n64, body⟩)) (name64 name : String) :
    ArcDegSpec32 fn (arcFn fn name64 body name).run 0 := by
  have hrun := arcFn_run fn name64 n64 body name
  set g := Fn1D.run ⟨n64, body⟩
  have hnan : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by
    decide +kernel
  cases fn with
  | sin =>
    refine ⟨fun x hx h1 => ?_, fun x hx h0 => ?_, fun x hx => ?_⟩
    · rw [hrun]; unfold arcF; rw [ite_eq_left (show _ < (arcLim .sin).toNat from word_lt_one.2 ⟨hx, h1⟩)]
      obtain ⟨xf, xv⟩ := ext_spec hx
      obtain ⟨yf, ye⟩ := h.1 _ xf (by rw [xv]; exact h1)
      rw [xv] at ye
      refine main_acc yf ?_ ye
      have a := Real.neg_pi_div_two_le_arcsin (F32.val x)
      have b := Real.arcsin_le_pi_div_two (F32.val x)
      rw [abs_le]; constructor <;> linarith only [a, b, Real.pi_lt_four]
    · rw [hrun]; unfold arcF; rw [ite_eq_left (show _ < (arcLim .sin).toNat from word_lt_one.2 ⟨hx, by rw [h0]; simp⟩)]
      exact main_zero h.2.2 hx h0
    · rw [hrun]; unfold arcF; rw [ite_eq_right (show ¬ _ < (arcLim .sin).toNat from fun g => hx (word_lt_one.1 g))]
      exact hnan
  | cos =>
    refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
    · rw [hrun]; unfold arcF; rw [ite_eq_left (show _ < (arcLim .cos).toNat from word_lt_one.2 ⟨hx, h1⟩)]
      obtain ⟨xf, xv⟩ := ext_spec hx
      obtain ⟨yf, ye⟩ := h.1 _ xf (by rw [xv]; exact h1)
      rw [xv] at ye
      refine main_acc yf ?_ ye
      rw [abs_of_nonneg (Real.arccos_nonneg _)]
      linarith only [Real.arccos_le_pi (F32.val x), Real.pi_lt_four]
    · rw [hrun]; unfold arcF; rw [ite_eq_right (show ¬ _ < (arcLim .cos).toNat from fun g => hx (word_lt_one.1 g))]
      exact hnan
  | tan =>
    refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
    · rw [hrun]; unfold arcF; rw [ite_eq_left (show _ < (arcLim .tan).toNat from word_lt_inf.2 hx)]
      obtain ⟨xf, xv⟩ := ext_spec hx
      obtain ⟨yf, ye⟩ := h.1 _ xf
      rw [xv] at ye
      refine main_acc yf ?_ ye
      have a := Real.neg_pi_div_two_lt_arctan (F32.val x)
      have b := Real.arctan_lt_pi_div_two (F32.val x)
      rw [abs_le]; constructor <;> linarith only [a, b, Real.pi_lt_four]
    · rw [hrun]; unfold arcF; rw [ite_eq_left (show _ < (arcLim .tan).toNat from word_lt_inf.2 hx)]
      exact main_zero h.2.2.2.2 hx h0
    · rw [hrun]; unfold arcF
      rw [ite_eq_right (show ¬ _ < (arcLim .tan).toNat from fun g => absurd (word_lt_inf.1 g) (by decide +kernel))]
      decide +kernel
    · rw [hrun]; unfold arcF
      rw [ite_eq_right (show ¬ _ < (arcLim .tan).toNat from fun g => absurd (word_lt_inf.1 g) (by decide +kernel))]
      decide +kernel
    · have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
      have hnf : ¬ F32.Fin32 x := F32.nan_not_fin hx
      rw [hrun]; unfold arcF; rw [ite_eq_right (show ¬ _ < (arcLim .tan).toNat from fun g => hnf (word_lt_inf.1 g))]
      show ExecFloat.Binary.isNaN (if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
          0x7f800000#32 then
        ExecFloat.Binary.ofNatBits (0x42b40000#32 |||
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32)).toNat
        else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true
      have hne : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0x7f800000#32 := by
        intro e
        have e' := congrArg BitVec.toNat e
        rw [F32.word_and_abs _ hw] at e'
        have e2 : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
            ExecFloat.Binary.toNatBits x = 0xff800000 := by
          rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl] at e'; omega
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x] at hx
        rcases e2 with e2 | e2 <;> rw [e2] at hx <;> exact absurd hx (by decide +kernel)
      rw [ite_eq_right hne]
      exact hnan

end Mathri.Special.ArcDeg
