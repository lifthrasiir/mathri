/-
`i0f` and `i1f` in round-to-nearest (`spIR`): the series of `besIR` for `2^-13 ≤ |x|` below the overflow threshold, and
one pass for all other inputs, which are nearly all on a logarithmic scale: `1` or `x/2` for the small ones, `+∞`, `±∞`
or NaN for the large ones, selected and not branched on. `patch0` and `patch1` carry the promise of `besIR` over to a
program that differs from it below the overflow threshold.
-/
module

public import Mathri.Special.BesselI.F32.Spec
public import Mathri.IR.Mode
import Mathri.F32.LastRnd
import Mathri.F32.EFT
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.BesselI

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordAbs32 wordOf inf32 ninf32)

set_option exponentiation.threshold 3000
set_option maxRecDepth 4000

/-! ## The promise, from that of another program -/

theorem patch0 {f g : Binary32 → Binary32} {T : BitVec 32} (hf : I0Spec32 f 0) (hT : T.toNat ≤ 0x7f800000)
    (hs : ∀ x, F32.Fin32 x → (wordOf x &&& 0x7fffffff#32).toNat < T.toNat → i0R (F32.val x) < 2 ^ 128)
    (near : ∀ x, F32.Fin32 x → (wordOf x &&& 0x7fffffff#32).toNat < T.toNat →
      F32.Fin32 (g x) ∧ |F32.val (g x) - i0R (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (i0R (F32.val x)))
    (far : ∀ x, ¬ (wordOf x &&& 0x7fffffff#32).toNat < T.toNat → g x = f x) : I0Spec32 g 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have e1 : (wordOf inf32 &&& 0x7fffffff#32).toNat = 0x7f800000 := by decide
  have e2 : (wordOf ninf32 &&& 0x7fffffff#32).toNat = 0x7f800000 := by decide
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases c : (wordOf x &&& 0x7fffffff#32).toNat < T.toNat
    · exact near x hx c
    · rw [far x c]; exact h1 x hx h
  · rw [far x fun c => absurd (hs x hx c) (not_lt.2 h)]; exact h2 x hx h
  · have hn := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [far x (by omega)]; exact h3 x hx
  · rw [far _ (by omega)]; exact h4
  · rw [far _ (by omega)]; exact h5

theorem patch1 {f g : Binary32 → Binary32} {T : BitVec 32} (hf : I1Spec32 f 0) (hT : T.toNat ≤ 0x7f800000)
    (hs : ∀ x, F32.Fin32 x → (wordOf x &&& 0x7fffffff#32).toNat < T.toNat → |i1R (F32.val x)| < 2 ^ 128)
    (near : ∀ x, F32.Fin32 x → (wordOf x &&& 0x7fffffff#32).toNat < T.toNat →
      F32.Fin32 (g x) ∧ |F32.val (g x) - i1R (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (i1R (F32.val x)))
    (far : ∀ x, ¬ (wordOf x &&& 0x7fffffff#32).toNat < T.toNat → g x = f x)
    (hz : ∀ x, F32.Fin32 x → F32.val x = 0 → g x = x) : I1Spec32 g 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hf
  have e1 : (wordOf inf32 &&& 0x7fffffff#32).toNat = 0x7f800000 := by decide
  have e2 : (wordOf ninf32 &&& 0x7fffffff#32).toNat = 0x7f800000 := by decide
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, hz⟩
  · by_cases c : (wordOf x &&& 0x7fffffff#32).toNat < T.toNat
    · exact near x hx c
    · rw [far x c]; exact h1 x hx h
  · rw [far x fun c => absurd (hs x hx c) (not_lt.2 (h.trans (le_abs_self _)))]; exact h2 x hx h
  · rw [far x fun c => absurd (hs x hx c) (not_lt.2 ((le_neg.1 h).trans (neg_le_abs _)))]; exact h3 x hx h
  · have hn := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [far x (by omega)]; exact h4 x hx
  · rw [far _ (by omega)]; exact h5
  · rw [far _ (by omega)]; exact h6

/-! ## Near 0 -/

/-- The word of `2^-13`. -/
def loW : BitVec 32 := 0x39000000#32

theorem serF_near (ν : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2 ^ 28) :
    bC ν 0 ≤ serF ν t ∧ serF ν t ≤ bC ν 0 * (1 + 1 / 2 ^ 27) := by
  refine ⟨(bC_le_serS ν h0 0 0).trans (serS_le ν h0 0 0), ?_⟩
  have t1 : t < 1 := h1.trans_lt (by norm_num)
  have g := summable_geometric_of_lt_one h0 t1
  have h : serF ν t ≤ bC ν 0 * (1 - t)⁻¹ := by
    rw [← tsum_geometric_of_lt_one h0 t1, ← tsum_mul_left]
    exact (ser_summable ν h0).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (bC_add_le ν k 0) (pow_nonneg h0 k))
      (g.mul_left _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (bC_pos ν 0).le)
  rw [inv_le_comm₀ (by linarith only [t1]) (by norm_num)]
  refine le_trans ?_ (sub_le_sub_left h1 1)
  norm_num

/-- Below `2^-13`. -/
theorem lo_val {x : Binary32} (hx : F32.Fin32 x) (h : (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat) :
    (F32.val x / 2) ^ 2 ≤ 1 / 2 ^ 28 := by
  rw [F32.ax_toNat] at h
  have := (F32.word_cmp32 hx (by decide)).1 h
  have e : wordAbs32 loW.toNat = 1 / 2 ^ 13 := by
    rw [show loW.toNat = 0x39000000 from rfl]; unfold wordAbs32; norm_num
  rw [e] at this
  rw [← sq_abs, abs_div, abs_two]
  refine (pow_le_pow_left₀ (by positivity) (by linarith only [this] : |F32.val x| / 2 ≤ 1 / 2 ^ 14) 2).trans ?_
  norm_num

theorem i0_lo {v : ℝ} (h : (v / 2) ^ 2 ≤ 1 / 2 ^ 28) : 1 ≤ i0R v ∧ i0R v ≤ 1 + 1 / 2 ^ 27 := by
  obtain ⟨a, b⟩ := serF_near 0 (sq_nonneg (v / 2)) h
  have e : bC 0 0 = 1 := by unfold bC bD; norm_num
  rw [e] at a b
  rw [i0R_eq]; exact ⟨a, by linarith only [b]⟩

theorem i1_lo {v : ℝ} (h : (v / 2) ^ 2 ≤ 1 / 2 ^ 28) : |v / 2 - i1R v| ≤ 1 / 2 ^ 27 * |i1R v| := by
  obtain ⟨a, b⟩ := serF_near 1 (sq_nonneg (v / 2)) h
  have e : bC 1 0 = 1 := by unfold bC bD; norm_num
  rw [e] at a b
  rw [i1R_eq]
  generalize serF 1 ((v / 2) ^ 2) = Q at *
  rw [show v / 2 - v / 2 * Q = v / 2 * (1 - Q) by ring, abs_mul, abs_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le, abs_of_nonneg (by linarith only [a] : 0 ≤ Q)]
  constructor <;> linarith only [a, b]

/-- `x/2` in binary32, in the mode `m`. -/
def half32 (m : Mode) (x : Binary32) : Binary32 := ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits 0x3f000000) m

private theorem round_grid (m : Mode) {g : ℝ} (h : F32.OnGrid g) : Model.roundAt F32.fmt g m = g :=
  Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff g).2 h) m

/-- `x/2` is half way between two binary32 at worst, and every mode rounds it to one of the two. -/
theorem half32_err (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (half32 m x) ∧ |F32.val (half32 m x) - F32.val x / 2| ≤ 1 / 2 ^ 150 := by
  obtain ⟨fh, vh⟩ := F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have hb := F32.abs_val_lt x hx
  have hr : |F32.val x * F32.val (ExecFloat.Binary.ofNatBits 0x3f000000)| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [vh, F32.posMax_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h0 := abs_nonneg (F32.val x)
    have h1 : (2 : ℝ) ^ 128 * (1 / 2) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    have h2 : |F32.val x| ≤ 2 ^ 128 := by exact_mod_cast hb.le
    linarith only [h0, h1, h2]
  have key : F32.Fin32 (half32 m x) ∧ F32.val (half32 m x) = Model.roundAt F32.fmt
      (F32.val x * F32.val (ExecFloat.Binary.ofNatBits 0x3f000000)) m := by
    unfold half32 F32.Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_mul]
    exact Model.mul_finite_roundAt F32.fmt_ieee hx fh hr
  refine ⟨key.1, ?_⟩
  rw [key.2, vh, show F32.val x * (1 / 2) = F32.val x / 2 by ring]
  obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
  by_cases h : -148 ≤ e
  · have g : F32.OnGrid (F32.val x / 2) := by
      rw [show F32.val x / 2 = (n : ℝ) * 2 ^ (e - 1) by rw [hv, zpow_sub_one₀ (by norm_num)]; ring]
      exact F32.onGrid_of_int n (e - 1) hn (by omega)
    rw [round_grid m g, sub_self, abs_zero]; positivity
  · obtain rfl : e = -149 := by omega
    have e2 : (1 : ℝ) / 2 ^ 150 = 2 ^ (-149 : ℤ) / 2 := by norm_num
    have hg : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
    have hn' := abs_lt.1 hn
    have g0 := F32.onGrid_of_int (n / 2) (-149) (by rw [abs_lt]; omega) le_rfl
    have g1 := F32.onGrid_of_int ((n + 1) / 2) (-149) (by rw [abs_lt]; omega) le_rfl
    have i0 : (2 * (n / 2 : ℤ) : ℝ) ≤ n ∧ (n : ℝ) ≤ 2 * ((n / 2 : ℤ) : ℝ) + 1 := by
      constructor <;> [exact_mod_cast (by omega : 2 * (n / 2) ≤ n); exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)]
    have i1 : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℤ) : ℝ) ∧ 2 * (((n + 1) / 2 : ℤ) : ℝ) ≤ n + 1 := by
      constructor <;> [exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2)); exact_mod_cast (by omega : 2 * ((n + 1) / 2) ≤ n + 1)]
    have a0 := Model.roundAt_mono F32.fmt (x := ((n / 2 : ℤ) : ℝ) * 2 ^ (-149 : ℤ)) (y := F32.val x / 2) (by
      rw [hv]; have := mul_le_mul_of_nonneg_right i0.1 hg.le; linarith only [this]) m
    have a1 := Model.roundAt_mono F32.fmt (x := F32.val x / 2) (y := (((n + 1) / 2 : ℤ) : ℝ) * 2 ^ (-149 : ℤ)) (by
      rw [hv]; have := mul_le_mul_of_nonneg_right i1.1 hg.le; linarith only [this]) m
    rw [round_grid m g0] at a0
    rw [round_grid m g1] at a1
    have b0 := mul_le_mul_of_nonneg_right i0.2 hg.le
    have b1 := mul_le_mul_of_nonneg_right i1.2 hg.le
    rw [e2, abs_le]
    rw [hv] at a0 a1 ⊢
    constructor <;> linarith only [a0, a1, b0, b1]

/-- `x/2` is within an ulp of `I₁` near 0, in every mode. -/
theorem half_close (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : (F32.val x / 2) ^ 2 ≤ 1 / 2 ^ 28) :
    F32.Fin32 (half32 m x) ∧ |F32.val (half32 m x) - i1R (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (i1R (F32.val x)) := by
  obtain ⟨f, e⟩ := half32_err m hx
  have a := i1_lo h
  have u := F32.ulp_ge (i1R (F32.val x))
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u
  obtain ⟨c, c1, c2, -⟩ := F32.ulp_spec (i1R (F32.val x))
  have u2 : 1 / 2 ^ 149 ≤ F32.ulp (i1R (F32.val x)) := by
    rw [c2, show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) c1
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul]
  have t := abs_sub_le (F32.val (half32 m x)) (F32.val x / 2) (i1R (F32.val x))
  have p := abs_nonneg (i1R (F32.val x))
  norm_num at e a u u2 ⊢
  linarith only [t, e, a, u, u2, p]

/-- `1` is within an ulp of `I₀` there. -/
theorem one_close {v : ℝ} (h : (v / 2) ^ 2 ≤ 1 / 2 ^ 28) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
      |F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) - i0R v| ≤ 2 ^ (0 : ℤ) * F32.ulp (i0R v) := by
  obtain ⟨f, e⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  obtain ⟨a, b⟩ := i0_lo h
  have u := F32.ulp_ge (i0R v)
  rw [abs_of_pos (by linarith only [a]), show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u
  refine ⟨f, ?_⟩
  rw [e, Rat.cast_one, zpow_zero, one_mul, abs_le]
  norm_num at b u ⊢
  constructor <;> linarith only [a, b, u]

/-! ## The program -/

/-- The word past the overflow threshold: `∞`, signed for an odd function, or NaN. -/
def coldW (odd : Bool) (ux ax : BitVec 32) : BitVec 32 :=
  if (0x7f800000#32).toNat < ax.toNat then 0x7fc00000#32
  else if odd then ux &&& 0x80000000#32 ||| 0x7f800000#32 else 0x7f800000#32

/-- `coldW` of the words `ux` and `ax`. -/
def coldWIR (odd : Bool) {Γ : List Ty} (ux ax : Exp Γ .u32) : Exp Γ .u32 :=
  .ite (.ult (.word 0x7f800000#32) ax) (.word 0x7fc00000#32)
    (if odd then .or (.and ux (.word 0x80000000#32)) (.word 0x7f800000#32) else .word 0x7f800000#32)

theorem coldWIR_evalM (m : Mode) (pool : ℕ → Binary32) (odd : Bool) {Γ : List Ty} (ux ax : Exp Γ .u32) (ρ : Env Γ) :
    (coldWIR odd ux ax).evalM m pool ρ = coldW odd (ux.evalM m pool ρ) (ax.evalM m pool ρ) := by
  unfold coldWIR coldW
  by_cases h : (0x7f800000#32).toNat < (ax.evalM m pool ρ : BitVec 32).toNat <;>
  cases odd <;> simp only [h, Exp.evalM, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]

/-- The program. -/
def spIR (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0)) (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 0) (.word loW)) (.word (T - loW)))
    (.note (.rem "the series in t = (x/2)^2") <|
     .let_ "h" (.mul64 (.ext (v# 2)) (.f64 0x3fe0000000000000)) (.let_ "t" (.mul64 (v# 0) (v# 0))
      (if odd then .rnd (.mul64 (v# 1) (polyIR q fm w ws S)) else .rnd (polyIR q fm w ws S))))
    (.note (.rem (if odd then "|x| < 2^-13: x/2; large: +-inf, or NaN" else "|x| < 2^-13: 1; large: +inf, or NaN")) <|
     .let_ "r" (if odd then .mul (v# 2) (.f32 0x3f000000) else .f32 0x3f800000) <|
     .let_ "e" (.ofBits (coldWIR odd (v# 2) (v# 1))) <|
     .ite (.ult (v# 2) (.word loW)) (v# 1) (v# 0))))

/-- The model of `spIR`. -/
def spF (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) (x : Binary32) : Binary32 :=
  let ax := wordOf x &&& 0x7fffffff#32
  if (ax - loW).toNat < (T - loW).toNat then rndF (besY .nearest q fm odd w ws S x)
  else if ax.toNat < loW.toNat then (if odd then half32 .nearest x else ExecFloat.Binary.ofNatBits 0x3f800000)
  else ExecFloat.Binary.ofNatBits (coldW odd (wordOf x) ax).toNat

theorem spIR_run (name : String) (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    (Fn1.mk name (spIR q fm odd T w ws S)).run = spF q fm odd T w ws S := by
  funext x
  have h := fun t X ax ux =>
    polyIR_evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) q fm t X ax ux x w ws S
  simp only [Exp.evalM_nearest] at h
  have hc := fun {Γ : List Ty} (a b : Exp Γ .u32) (ρ : Env Γ) =>
    coldWIR_evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) odd a b ρ
  simp only [Exp.evalM_nearest] at hc
  unfold Fn1.run Exp.eval spIR spF besY halfF
  cases odd <;>
  · simp only [Exp.evalP, Env.get, h, hc, decide_eq_true_eq, ite_true, ite_false, Bool.false_eq_true]
    split_ifs <;> rfl

theorem coldW_far {odd : Bool} (q fm : Bool) {T : BitVec 32} (w : Nat) (ws : List Nat)
    (S : List (BitVec 32 × Nat)) {x : Binary32} (h : ¬ (wordOf x &&& 0x7fffffff#32).toNat < T.toNat) :
    ExecFloat.Binary.ofNatBits (coldW odd (wordOf x) (wordOf x &&& 0x7fffffff#32)).toNat = besF q fm odd T w ws S x := by
  unfold besF coldW infF
  rw [ite_eq_right h]
  have e0 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  by_cases c1 : (0x7f800000#32).toNat < (wordOf x &&& 0x7fffffff#32).toNat
  · rw [ite_eq_left c1, ite_eq_right (by omega), ite_eq_right (fun e => by rw [e] at c1; exact lt_irrefl _ c1)]
  · rw [ite_eq_right c1]
    by_cases c2 : (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat
    · rw [ite_eq_left c2]
    · rw [ite_eq_right c2, ite_eq_left (BitVec.eq_of_toNat_eq (by omega))]

theorem sub_lt {ax T : BitVec 32} (hT : loW.toNat < T.toNat) :
    (ax - loW).toNat < (T - loW).toNat ↔ loW.toNat ≤ ax.toNat ∧ ax.toNat < T.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := ax.isLt; have := T.isLt; have := loW.isLt
  constructor
  · intro h; omega
  · intro h; omega

theorem spF_far (q fm odd : Bool) {T : BitVec 32} (hl : loW.toNat < T.toNat) (w : Nat)
    (ws : List Nat) (S : List (BitVec 32 × Nat)) {x : Binary32} (h : ¬ (wordOf x &&& 0x7fffffff#32).toNat < T.toNat) :
    spF q fm odd T w ws S x = besF q fm odd T w ws S x := by
  unfold spF
  dsimp only
  rw [ite_eq_right fun c => h ((sub_lt hl).1 c).2, ite_eq_right (by omega)]
  exact coldW_far q fm w ws S h

theorem spF_mid (q fm odd : Bool) {T : BitVec 32} (w : Nat) (hl : loW.toNat < T.toNat)
    (ws : List Nat) (S : List (BitVec 32 × Nat)) {x : Binary32} (h : (wordOf x &&& 0x7fffffff#32).toNat < T.toNat)
    (h1 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat) :
    spF q fm odd T w ws S x = besF q fm odd T w ws S x := by
  unfold spF besF
  dsimp only
  rw [ite_eq_left ((sub_lt hl).2 ⟨not_lt.1 h1, h⟩), ite_eq_left h,
    ite_eq_right fun c => h1 (by rw [c.2]; decide)]

section
variable {T : BitVec 32} {w : ℕ} {ws : List ℕ} {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)}
  {e : ℕ} {c : ℕ × ℕ}

theorem small_lt {ν : ℕ} (ok : BesOK e ν T w ws S C c) {x : Binary32} (hx : F32.Fin32 x)
    (h : (wordOf x &&& 0x7fffffff#32).toNat < T.toNat) : |F32.val x| ≤ wordAbs32 (T.toNat - 1) ∧
      |besG ν (F32.val x)| ≤ 2 ^ 128 * (1 - 3 / 2 ^ 24) := by
  rw [F32.ax_toNat] at h
  have hle := F32.word_lt_le32 hx ok.hT.1 h
  refine ⟨hle, ?_⟩
  rw [abs_besG]; exact (ok.small (abs_nonneg _) hle).1

/-- **`i0f` within an ulp.** -/
theorem i0S_spec (name : String) (q fm : Bool) (ok : BesOK e 0 T w ws S C c) (hl : loW.toNat < T.toNat) :
    I0Spec32 (IR.Fn1.mk name (spIR q fm false T w ws S)).run 0 := by
  have hf := i0_spec name q fm ok
  rw [besIR_run] at hf
  rw [spIR_run]
  have hs : ∀ x, F32.Fin32 x → (wordOf x &&& 0x7fffffff#32).toNat < T.toNat → i0R (F32.val x) < 2 ^ 128 :=
    fun x hx h => by rw [i0R_besG]; exact ((le_abs_self _).trans (small_lt ok hx h).2).trans_lt (by norm_num)
  refine patch0 hf ok.hT.2.le hs (fun x hx h => ?_) fun x h => spF_far q fm false hl w ws S h
  by_cases h1 : (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat
  · have e : spF q fm false T w ws S x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
      unfold spF
      dsimp only
      rw [ite_eq_right fun c => absurd ((sub_lt hl).1 c).1 (not_le.2 h1), ite_eq_left h1, ite_eq_right (by decide)]
    rw [e]; exact one_close (lo_val hx h1)
  · rw [spF_mid q fm false w hl ws S h h1]; exact hf.1 x hx (hs x hx h)

/-- **`i1f` within an ulp.** -/
theorem i1S_spec (name : String) (q fm : Bool) (ok : BesOK e 1 T w ws S C c) (hl : loW.toNat < T.toNat) :
    I1Spec32 (IR.Fn1.mk name (spIR q fm true T w ws S)).run 0 := by
  have hf := i1_spec name q fm ok
  rw [besIR_run] at hf
  rw [spIR_run]
  have hs : ∀ x, F32.Fin32 x → (wordOf x &&& 0x7fffffff#32).toNat < T.toNat → |i1R (F32.val x)| < 2 ^ 128 :=
    fun x hx h => by rw [i1R_besG]; exact (small_lt ok hx h).2.trans_lt (by norm_num)
  have lo : ∀ x, (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat → spF q fm true T w ws S x = half32 .nearest x := fun x h1 => by
    unfold spF
    dsimp only
    rw [ite_eq_right fun c => absurd ((sub_lt hl).1 c).1 (not_le.2 h1), ite_eq_left h1, ite_eq_left rfl]
  refine patch1 hf ok.hT.2.le hs (fun x hx h => ?_) (fun x h => spF_far q fm true hl w ws S h) fun x hx h0 => ?_
  · by_cases h1 : (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat
    · rw [lo x h1]; exact half_close .nearest hx (lo_val hx h1)
    · rw [spF_mid q fm true w hl ws S h h1]; exact hf.1 x hx (hs x hx h)
  · have h := F32.word_zero hx h0
    have hb := F32.bits32_lt x
    rw [lo x (by rw [F32.ax_toNat, h]; decide)]
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e
    · rw [show x = ExecFloat.Binary.ofNatBits 0 by rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]]; decide +kernel
    · rw [show x = ExecFloat.Binary.ofNatBits 0x80000000 by rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]]; decide +kernel

end

end Mathri.Special.BesselI
