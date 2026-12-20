/-
The kernel's path of the binary32 `lgamma` (docs/lgamma.md): for `-42.5 ≤ x < 0x1.18522p5`,
`log |y|` with `y` the binary64 kernel of `tgammaf` (`Mathri.Tgamma.kerM`, within
`kerB(x)·|Γ(x)|` of `Γ(x)`) and the logarithm `logM`, every operation rounding in the mode `m`.

`lker_err`: within `9·2^-52·|log |Γ(x)|| + 1.0001·kerB(x) + 16·2^-52` of `log |Γ(x)|`. On this
domain `2^-176 ≤ |Γ(x)| ≤ 2^150` (`abs_gamma_ge`: the reflection and `Γ(44) = 43!`), inside the
logarithm's domain.
-/
module

public import Mathri.Lgamma.F32.Log
public import Mathri.Lgamma.Spec
public import Mathri.Tgamma.F32.Core
import Mathri.Real.GammaBounds
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Asinh FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Tgamma (TgWords PolyOK EndsOK TinyOK kerM kerB)
open Mathri.Real (TMod)

set_option exponentiation.threshold 2000

/-- The word of `|x|`. -/
def axW (x : Binary32) : BitVec 32 :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32

/-- **The kernel's path**: `log |y|`, `y` the kernel of `tgammaf`. -/
noncomputable def lkerM (m : Mode) (W : CPWords) (TW : TgWords) (ax : BitVec 32) (z : Binary64) :
    Binary64 :=
  logM m W (ExecFloat.Binary.abs (kerM m TW ax z))

/-- A relative error `ε ≤ 2^-40` moves the logarithm by at most `ε·(1 + 2^-38)`. -/
theorem log_rel {a a' ε : ℝ} (ha : 0 < a) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 40)
    (h : |a' - a| ≤ ε * a) : 0 < a' ∧ |Real.log a' - Real.log a| ≤ ε * (1 + 1 / 2 ^ 38) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hea : ε * a ≤ 1 / 2 ^ 40 * a := mul_le_mul_of_nonneg_right hε ha.le
  have ha' : 0 < a' := by linarith only [h1, hea, ha]
  refine ⟨ha', ?_⟩
  rw [← Real.log_div ha'.ne' ha.ne']
  have hq : 0 < a' / a := div_pos ha' ha
  have hq1 : a' / a ≤ 1 + ε := by rw [div_le_iff₀ ha]; linarith only [h2]
  have hq0 : 1 - ε ≤ a' / a := by rw [le_div_iff₀ ha]; linarith only [h1]
  have u1 := Real.log_le_sub_one_of_pos hq
  have u2 := Real.one_sub_inv_le_log_of_pos hq
  have h1e : 0 < 1 - ε := by linarith only [hε]
  have hinv : (a' / a)⁻¹ ≤ 1 + ε * (1 + 1 / 2 ^ 38) := by
    refine (inv_anti₀ h1e hq0).trans ?_
    rw [inv_le_iff_one_le_mul₀' h1e]
    have hεε : ε * ε ≤ ε * (1 / 2 ^ 40) := mul_le_mul_of_nonneg_left hε hε0
    have e : (1 - ε) * (1 + ε * (1 + 1 / 2 ^ 38)) =
        1 + ε / 2 ^ 38 - ε * ε * (1 + 1 / 2 ^ 38) := by ring
    rw [e]
    nlinarith
  rw [abs_le]; constructor <;> linarith only [u1, u2, hinv, hq1, hε0]

/-- `43! < 2^176`. -/
private theorem fact43 : ((Nat.factorial 43 : ℕ) : ℝ) ≤ 2 ^ 176 := by
  have : Nat.factorial 43 ≤ 2 ^ 176 := by decide
  exact_mod_cast this

/-- **`|Γ| ≥ 2^-176`** on `[-43, 36)` without the poles. -/
theorem abs_gamma_ge {X : ℝ} (hlo : -43 ≤ X) (hreg : ∀ n : ℕ, X ≠ -(n : ℝ)) :
    1 / 2 ^ 176 ≤ |Real.Gamma X| := by
  have h176 : (1 : ℝ) / 2 ^ 176 ≤ 1 / 2 := by norm_num
  rcases lt_or_ge 0 X with hp | hn
  · rw [abs_of_pos (Real.Gamma_pos_of_pos hp)]
    refine h176.trans ?_
    rcases le_or_gt 1 X with h1 | h1
    · exact Mathri.Real.gamma_ge_half h1
    · have e : Real.Gamma X = Real.Gamma (X + 1) / X :=
        (eq_div_iff hp.ne').2 (by rw [Real.Gamma_add_one hp.ne']; ring)
      rw [e, le_div_iff₀ hp]
      have := Mathri.Real.gamma_ge_half (y := X + 1) (by linarith only [hp])
      have := mul_le_mul_of_nonneg_left h1.le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      linarith
  · have hX0 : X < 0 := lt_of_le_of_ne hn (fun h => hreg 0 (by rw [h]; simp))
    have hg1 : 0 < Real.Gamma (1 - X) := Real.Gamma_pos_of_pos (by linarith only [hX0])
    have hr := Real.Gamma_mul_Gamma_one_sub X
    have hne := Real.Gamma_ne_zero (fun m hm => hreg m hm)
    have hs : Real.sin (Real.pi * X) ≠ 0 := by
      intro h; rw [h, div_zero] at hr
      exact hne (by
        rcases mul_eq_zero.1 hr with h' | h'
        · exact h'
        · exact absurd h' hg1.ne')
    -- `|Γ(X)|·Γ(1 - X) = π/|sin πX| ≥ 1`
    have hge : 1 ≤ |Real.Gamma X| * Real.Gamma (1 - X) := by
      rw [← abs_of_pos hg1, ← abs_mul, hr, abs_div, abs_of_pos Real.pi_pos]
      rw [le_div_iff₀ (abs_pos.2 hs)]
      have := Real.abs_sin_le_one (Real.pi * X)
      have := Real.pi_gt_three
      linarith
    -- `Γ(1 - X) ≤ Γ(44) = 43!`
    have hG44 : Real.Gamma (1 - X) ≤ 2 ^ 176 := by
      have h44 : Real.Gamma 44 = (Nat.factorial 43 : ℝ) := by
        have := Real.Gamma_nat_eq_factorial 43
        push_cast at this; norm_num at this ⊢
      rcases le_or_gt 2 (1 - X) with h2 | h2
      · have := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 h2)
          (Set.mem_Ici.2 (show (2 : ℝ) ≤ 44 by norm_num)) (show 1 - X ≤ 44 by linarith only [hlo])
        rw [h44] at this
        exact this.trans fact43
      · have := Mathri.Real.gamma_le_one (y := 1 - X) (by linarith only [hX0]) h2.le
        exact this.trans (by norm_num)
    have hga := abs_nonneg (Real.Gamma X)
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hG44 hga
    linarith

/-- The kernel of `tgammaf` on the domain, with `|Γ(x)| ≤ 2^150`. -/
private theorem ker_err (m : Mode) {TW : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod}
    (hQ : PolyOK TW cs E) (hT : TinyOK G) (hE : EndsOK cs E) {x : Binary32} (hx : F32.Fin32 x)
    (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) (hlo : -85 / 2 ≤ F32.val x)
    (hhi : F32.val x < 574097 / 16384) :
    Fin64 (kerM m TW (axW x) (extM m x)) ∧
      |val (kerM m TW (axW x) (extM m x)) - Real.Gamma (F32.val x)| ≤
        kerB (F32.val x) * |Real.Gamma (F32.val x)| ∧ |Real.Gamma (F32.val x)| ≤ 2 ^ 150 := by
  have h0 : F32.val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  have ha : (axW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ (F32.bits32_lt x)
  have hS : F32.wordAbs32 Tgamma.wSmall = 1 / 2 ^ 18 := by
    unfold F32.wordAbs32 Tgamma.wSmall; norm_num
  have hc := F32.word_cmp32 hx (c := Tgamma.wSmall) (by unfold Tgamma.wSmall; norm_num)
  rw [hS] at hc
  unfold kerM
  rw [ha, show (BitVec.ofNat 32 Tgamma.wSmall).toNat = Tgamma.wSmall from rfl]
  by_cases hsm : ExecFloat.Binary.toNatBits x % 2 ^ 31 < Tgamma.wSmall
  · rw [ite_eq_left hsm]
    have hX := hc.1 hsm
    obtain ⟨f, e⟩ := Tgamma.tiny_err m hT hx h0 hX
    refine ⟨f, ?_, ?_⟩
    · unfold kerB; rw [ite_eq_left hX]; exact e
    · have h149 := Tgamma.abs_ge_of_ne_zero hx h0
      have hinv : 1 / |F32.val x| ≤ 2 ^ 149 := by
        rw [div_le_iff₀ (abs_pos.2 h0)]
        have := mul_le_mul_of_nonneg_left h149 (show (0 : ℝ) ≤ 2 ^ 149 by positivity)
        rw [mul_one_div_cancel (by positivity)] at this; linarith only [this]
      rcases lt_or_gt_of_ne h0 with hn | hp
      · obtain ⟨g1, g2⟩ := Mathri.Real.gamma_small_neg hn
          (by linarith only [(abs_lt.1 hX).1])
        rw [abs_of_neg hn] at hinv
        have hq : 0 < 1 / -F32.val x := by have := neg_pos.2 hn; positivity
        rw [abs_le]; constructor <;> linarith only [g1, g2, hinv, hq]
      · obtain ⟨g1, g2⟩ := Mathri.Real.gamma_small_pos hp
          (by linarith only [(abs_lt.1 hX).2])
        rw [abs_of_pos hp] at hinv
        have hq : 0 < 1 / F32.val x := by positivity
        rw [abs_le]; constructor <;> linarith only [g1, g2, hinv, hq]
  · rw [ite_eq_right hsm]
    have hX : 1 / 2 ^ 18 ≤ |F32.val x| := by
      rcases (not_lt.1 hsm).eq_or_lt with h | h
      · exact (hc.2.1 h.symm).ge
      · exact (hc.2.2 h).le
    obtain ⟨f, e⟩ := Tgamma.genM_err m TW hQ hx hX hlo (by linarith only [hhi]) hreg
    refine ⟨f, ?_, ?_⟩
    · unfold kerB; rw [ite_eq_right (not_lt.2 hX)]; exact e
    · have := Tgamma.abs_gamma_dom hQ.approx hE hx (lt_of_lt_of_le (by norm_num) hX) hhi hreg
      linarith only [this]

private theorem kerB_le (X : ℝ) : 0 ≤ kerB X ∧ kerB X ≤ 1 / 2 ^ 46 := by
  unfold kerB; split_ifs <;> constructor <;> norm_num

/-- The real-number step: `log v` from `|v - |Γ|| ≤ ε|Γ|`, and the logarithm's error. -/
private theorem lker_real {g k r ε : ℝ} (_hg : 0 < g) (hε0 : 0 ≤ ε) (_hε : ε ≤ 1 / 2 ^ 46)
    (hk : |Real.log k - Real.log g| ≤ ε * (1 + 1 / 2 ^ 38))
    (hr : |r - Real.log k| ≤ (9 * |Real.log k| + 16) / 2 ^ 52) :
    |r - Real.log g| ≤ 9 / 2 ^ 52 * |Real.log g| + (ε * (1 + 1 / 2 ^ 37) + 16 / 2 ^ 52) := by
  have h1 := abs_sub_abs_le_abs_sub (Real.log k) (Real.log g)
  have h2 := abs_sub_le r (Real.log k) (Real.log g)
  have hεs : ε * (1 + 1 / 2 ^ 38) * 9 / 2 ^ 52 ≤ ε * (1 / 2 ^ 38) := by
    have : (0 : ℝ) ≤ ε := hε0
    nlinarith
  have e : ε * (1 + 1 / 2 ^ 37) = ε * (1 + 1 / 2 ^ 38) + ε * (1 / 2 ^ 38) := by ring
  linarith only [h1, h2, hr, hk, hεs, e]

/-- The logarithm of `2^-190 ≤ v ≤ 2^191`, within `logM_err`'s bound, is below `2^8`. -/
private theorem lker_small {v y : ℝ} (h0 : 1 / 2 ^ 190 ≤ v) (h1 : v ≤ 2 ^ 191)
    (e : |y - Real.log v| ≤ (9 * |Real.log v| + 16) / 2 ^ 52) : |y| ≤ 2 ^ 8 := by
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) h0
  have l2 := Real.log_two_lt_d9
  have hu : Real.log v ≤ 191 * Real.log 2 := by
    have := Real.log_le_log hv h1; rwa [Real.log_pow] at this
  have hd : -(190 * Real.log 2) ≤ Real.log v := by
    have := Real.log_le_log (by norm_num) h0
    rw [one_div, Real.log_inv, Real.log_pow] at this; push_cast at this; linarith only [this]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : |Real.log v| ≤ 133 := by
    rw [abs_le]; constructor <;> linarith only [hu, hd, l2, hl2]
  have he : (9 * |Real.log v| + 16) / 2 ^ 52 ≤ 1 := by
    rw [div_le_one (by norm_num)]; linarith only [hb]
  have := abs_sub_abs_le_abs_sub y (Real.log v)
  linarith only [this, e, he, hb]

/-- **The kernel's path**: within `9·2^-52·|l| + kerB(x)·(1 + 2^-37) + 16·2^-52` of
`l = log |Γ(x)|`. -/
theorem lker_err (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {TW : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} (hQ : PolyOK TW cs E) (hT : TinyOK G)
    (hE : EndsOK cs E) {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hlo : -85 / 2 ≤ F32.val x) (hhi : F32.val x < 574097 / 16384) :
    Fin64 (lkerM m W TW (axW x) (extM m x)) ∧
      |val (lkerM m W TW (axW x) (extM m x)) - lgam (F32.val x)| ≤
        9 / 2 ^ 52 * |lgam (F32.val x)| + (kerB (F32.val x) * (1 + 1 / 2 ^ 37) + 16 / 2 ^ 52) ∧
      |val (lkerM m W TW (axW x) (extM m x))| ≤ 2 ^ 8 := by
  obtain ⟨fk, ek, hG⟩ := ker_err m hQ hT hE hx hreg hlo hhi
  set k := kerM m TW (axW x) (extM m x) with hkd
  set g := |Real.Gamma (F32.val x)| with hgd
  set ε := kerB (F32.val x) with hεd
  obtain ⟨hε0, hε⟩ := kerB_le (F32.val x)
  have hg0 : 1 / 2 ^ 176 ≤ g :=
    abs_gamma_ge (by linarith only [hlo]) hreg
  have hgp : 0 < g := lt_of_lt_of_le (by norm_num) hg0
  have fa := abs_fin fk
  have va := val_abs fk
  set v := ExecFloat.Binary.abs k with hvd
  have hvg : |val v - g| ≤ ε * g := by
    rw [va]; exact (abs_abs_sub_abs_le_abs_sub _ _).trans ek
  obtain ⟨hv0, hlv⟩ := log_rel hgp hε0 (hε.trans (by norm_num)) hvg
  obtain ⟨v1, v2⟩ := abs_le.1 hvg
  have hεg : ε * g ≤ 1 / 2 ^ 46 * g := mul_le_mul_of_nonneg_right hε hgp.le
  have hvlo : 1 / 2 ^ 190 ≤ val v := by
    have : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 176 * (1 - 1 / 2 ^ 46) := by norm_num
    have h2 := mul_le_mul_of_nonneg_right hg0 (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 46 by norm_num)
    linarith only [this, h2, v1, hεg]
  have hvhi : val v ≤ 2 ^ 191 := by
    have : (2 : ℝ) ^ 150 * (1 + 1 / 2 ^ 46) ≤ 2 ^ 191 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right hG (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 46 by norm_num)
    linarith only [this, h2, v2, hεg]
  obtain ⟨fr, er⟩ := logM_err m hF hP fa hvlo hvhi
  refine ⟨fr, lker_real hgp hε0 hε hlv er, ?_⟩
  exact lker_small hvlo hvhi er

end Mathri.Lgamma
