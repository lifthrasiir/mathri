/-
`mathri_atanhf_p2_diff`: `atanhf` within 4 ulp in every rounding mode, with FMA and no axiom (docs/asinhf.md),
for the scalar names from `mathri_atanhf_p2` up:

    2^-12 ≤ |x| < 1:  rnd(log(1 + x)/2 - log(1 - x)/2), the kernel of `mathri_atanhf_cr_diff`
    |x| < 2^-12:      x
    |x| ≥ 1, NaN:     `mathri_atanhf_p0`

The kernel is within `2.9·10^-12`, below `2^-26` of the function from `2^-12` up, so a result is off by little
more than one rounding in the caller's mode: there is no bracket test and no test of the mode.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Atanh
public import Mathri.Asinh.F32.CR.LK.Data
public import Mathri.Asinh.F32.P0.Inst
import Mathri.Asinh.HalfReal
import Mathri.F32.CellIn
import Mathri.F32.RoundUlp
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.Real.HypTiny
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh.F32.P2.Diff

open Mathri.IR Mathri.F64 Mathri.Asinh.Tab FloatLib.Floats
open Mathri.Log.LK (Words OK slowIR slowIR_evalM)

/-- `2^-12 ≤ |x| < 1`. -/
def inKer (x : Binary32) : Prop :=
  ((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x06000000#32).toNat

instance (x : Binary32) : Decidable (inKer x) := by unfold inKer; infer_instance

/-- The model. -/
def dF (W : Words) (m : Mode) (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if inKer x then
    let v := add64M m (f64w wOne64) (extM m x)
    let w := sub64M m (f64w wOne64) (extM m x)
    rndM m (add64M m (dfT m W v w) (dfQ m W v w))
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then x
  else f x

/-- The program. -/
def dFn (W : Words) (f : Fn1) (slow name : String) : Fn1 where
  name := name
  body := .let_ "ux" (.bits (v# 0))
    (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32))
        (.word 0x06000000#32)) true)
      (dfKerIR W (.rnd (.add64 (v# 1) (v# 0))))
      (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) true)
        (.note (.rem "|x| < 2^-12: x is within an ulp of artanh x") (.flag .underflow (v# 1) (v# 1)))
        (.note (.rem "|x| >= 1 and NaN") (slowIR slow f (v# 1)))))

theorem dFn_runM (m : Mode) (W : Words) (f : Fn1) (slow name : String) :
    (dFn W f slow name).runM m = dF W m (f.runM m) := by
  funext x
  unfold dFn Fn1.runM dF inKer
  simp only [dfKerIR, Exp.evalM, Env.get, decide_eq_true_eq, argIR_evalM, tabIR_evalM, polyIR_evalM,
    slowIR_evalM]
  rfl

/-- One rounding in any mode of a `K` near `F`, both at least `2^-13`, is within 4 ulp of `F`. -/
private theorem rnd_close (m : Mode) {K : Binary64} {F : ℝ} (hK : Fin64 K) (h : |val K - F| ≤ 29 / 10 ^ 13)
    (hF : 1 / 2 ^ 12 ≤ |F|) (hF' : |F| ≤ 2 ^ 25) :
    F32.Fin32 (rndM m K) ∧ |F32.val (rndM m K) - F| ≤ 2 ^ (2 : ℤ) * F32.ulp F := by
  have a1 := abs_sub_abs_le_abs_sub (val K) F
  have a2 := abs_sub_abs_le_abs_sub F (val K)
  rw [abs_sub_comm] at a2
  obtain ⟨f, e⟩ := F32.rndM_roundAt m hK (by
    rw [F32.posMax_eq]
    refine (show |val K| ≤ 2 ^ 26 by linarith only [a1, h, hF', show (29 : ℝ) / 10 ^ 13 ≤ 1 by norm_num]).trans ?_
    norm_num)
  refine ⟨f, ?_⟩
  have r := F32.roundAt_err_ulp m (val K)
  rw [← e] at r
  have hK1 : 1 / 2 ^ 13 ≤ |val K| := by
    linarith only [a2, h, hF, show (1 : ℝ) / 2 ^ 12 - 29 / 10 ^ 13 ≥ 1 / 2 ^ 13 by norm_num]
  have hKp : 0 < |val K| := lt_of_lt_of_le (by norm_num) hK1
  have hk : F32.ulp (val K) ≤ 2 ^ (-23 : ℤ) * |val K| := by
    obtain ⟨n, n1, n2⟩ := exists_mem_Ico_zpow hKp (show (1 : ℝ) < 2 by norm_num)
    have hn : -126 ≤ n := by
      by_contra hc
      have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (-13 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ (-13 : ℤ) = 1 / 2 ^ 13 by norm_num] at this
      linarith only [this, n2, hK1]
    refine (F32.ulp_le_pow (abs_pos.1 hKp) n2 hn).trans ?_
    rw [show n - 23 = -23 + n by ring, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left n1 (by positivity)
  have g := F32.ulp_ge F
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at g
  rw [show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num] at hk
  have t := abs_sub_le (F32.val (rndM m K)) (val K) F
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  linarith only [t, r, hk, a1, h, g, hF]

/-- **Within 4 ulp in every rounding mode**, where `f` is on the inputs from 1 up. -/
theorem dF_spec (m : Mode) {W : Words} (h : OK (1 / 2) W) {f : Binary32 → Binary32}
    (hf : AtanhSpec32 f 0) : AtanhSpec32 (dF W m f) 2 := by
  have i1 : ∀ x : Binary32, inKer x ↔ 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := fun x => by
    have hn : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    unfold inKer
    rw [BitVec.toNat_sub, F32.ax_toNat, show (0x39800000#32).toNat = 0x39800000 from rfl,
      show (0x06000000#32).toNat = 0x06000000 from rfl]
    omega
  have i2 : ∀ x : Binary32, (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 := fun x => by rw [F32.ax_toNat]; rfl
  have far : ∀ x : Binary32, 0x3f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → dF W m f x = f x :=
    fun x hx => by
      unfold dF
      rw [ite_eq_right (mt (i1 x).1 (by omega)), ite_eq_right (mt (i2 x).1 (by omega))]
  have tiny : ∀ x : Binary32, ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 → dF W m f x = x :=
    fun x hx => by
      unfold dF
      rw [ite_eq_right (mt (i1 x).1 (by omega)), ite_eq_left ((i2 x).2 hx)]
  have wabs : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 ∧ F32.wordAbs32 0x3f800000 = 1 := by
    constructor <;> (unfold F32.wordAbs32; norm_num)
  obtain ⟨-, e1, e2, e3, e4, e5⟩ := hf
  refine ⟨fun x hx hd => ?_, (far _ (by decide)).trans e1, (far _ (by decide)).trans e2, fun x hx => ?_,
    fun x hx => ?_, fun x hx h0 => ?_⟩
  · have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
      by_contra hc
      have := abs_ge_of hx (by norm_num) (not_lt.1 hc)
      rw [wabs.2] at this; linarith only [this, hd]
    have odd : |Real.artanh (F32.val x)| = Real.artanh |F32.val x| := by
      rcases le_or_gt 0 (F32.val x) with hs | hs
      · rw [abs_of_nonneg hs, abs_of_nonneg (Real.artanh_nonneg hs)]
      · have hp := Real.artanh_nonneg (x := -F32.val x) (by linarith only [hs])
        rw [artanh_odd] at hp
        rw [abs_of_neg hs, artanh_odd, abs_of_nonpos (by linarith only [hp])]
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x39800000 with h1 | h1
    · rw [tiny x h1]
      refine ⟨hx, ?_⟩
      have hv := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 h1
      rw [wabs.1] at hv
      by_cases h0 : F32.val x = 0
      · rw [h0, Real.artanh_zero, sub_zero, abs_zero]
        exact mul_nonneg (by positivity) ((mul_nonneg (by positivity) (abs_nonneg 0)).trans (F32.ulp_ge 0))
      have ha := abs_pos.2 h0
      obtain ⟨s1, s2⟩ := Mathri.Real.artanh_tiny ha (by linarith only [hv])
      have e : |F32.val x - Real.artanh (F32.val x)| = Real.artanh |F32.val x| - |F32.val x| := by
        rcases le_or_gt 0 (F32.val x) with hs | hs
        · rw [abs_of_nonneg hs] at s1 ⊢
          rw [abs_of_neg (by linarith only [s1])]; ring
        · rw [abs_of_neg hs, artanh_odd] at s1 ⊢
          rw [abs_of_pos (by linarith only [s1])]; ring
      have h3 : |F32.val x| ^ 3 ≤ |F32.val x| * (1 / 2 ^ 24) := by
        have hq := mul_le_mul hv.le hv.le ha.le (by norm_num)
        have := mul_le_mul_of_nonneg_left hq ha.le
        calc |F32.val x| ^ 3 = |F32.val x| * (|F32.val x| * |F32.val x|) := by ring
          _ ≤ _ := this.trans (le_of_eq (by norm_num))
      have g := F32.ulp_ge (Real.artanh (F32.val x))
      rw [odd, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at g
      rw [e, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
      linarith only [s1, s2, h3, g, ha]
    · obtain ⟨l1, -⟩ : 1 / 2 ^ 12 ≤ |F32.val x| ∧ True :=
        ⟨wabs.1 ▸ abs_ge_of hx (by norm_num) h1, trivial⟩
      have hd' : |F32.val x| ≤ 1 - 1 / 2 ^ 24 := by
        have := abs_le_of_word hx (a := 0x3f7fffff) (by omega) (by omega)
        refine this.trans (le_of_eq ?_)
        unfold F32.wordAbs32; norm_num
      obtain ⟨⟨fv, vv⟩, fw, vw⟩ := one_pm_exact m hx l1 hd.le
      obtain ⟨x1, x2⟩ := abs_le.1 hd'
      have a1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 ^ 24 := by
        rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
      have a2 : (2 : ℝ) < 2 ^ (129 : ℤ) := by norm_num
      have hl := artanh_eq_logs (x := F32.val x) (by linarith only [x1]) (by linarith only [x2])
      obtain ⟨fm, em⟩ := df_mid m h fv (by rw [vv]; exact a1.trans (by linarith only [x1]))
        (by rw [vv]; exact lt_of_le_of_lt (by linarith only [x2]) a2) fw
        (by rw [vw]; exact a1.trans (by linarith only [x2]))
        (by rw [vw]; exact lt_of_le_of_lt (by linarith only [x1]) a2)
      rw [vv, vw, show 1 / 2 * Real.log (1 + F32.val x) - 1 / 2 * Real.log (1 - F32.val x) =
        Real.artanh (F32.val x) by rw [hl]; ring] at em
      have r := rnd_close m fm em (by rw [odd]; exact l1.trans (le_artanh (abs_nonneg _) hd)) ?_
      · unfold dF
        rw [ite_eq_left ((i1 x).2 ⟨h1, h2⟩)]
        exact r
      · have p1 : 1 / 2 ^ 24 ≤ 1 - F32.val x := by linarith only [x2]
        have p2 : 1 / 2 ^ 24 ≤ 1 + F32.val x := by linarith only [x1]
        have b : ∀ {y : ℝ}, 1 / 2 ^ 24 ≤ y → y ≤ 2 → |Real.log y| ≤ 2 ^ 24 := by
          intro y h1 h2
          have hp : 0 < y := lt_of_lt_of_le (by norm_num) h1
          obtain ⟨c1, c2⟩ := Mathri.Real.log_bounds hp
          have c3 : 1 / y ≤ 2 ^ 24 := by
            rw [div_le_iff₀ hp]; linarith only [h1]
          rw [abs_le]; constructor <;> linarith only [c1, c2, c3, h2]
        have q1 := abs_le.1 (b p1 (by linarith only [x1]))
        have q2 := abs_le.1 (b p2 (by linarith only [x2]))
        rw [hl, abs_le]
        constructor <;> linarith only [q1.1, q1.2, q2.1, q2.2]
  · have : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra hc
      have hx' : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
      have := (F32.word_cmp32 hx' (c := 0x3f800000) (by norm_num)).1 (not_le.1 hc)
      rw [wabs.2] at this
      exact hx ⟨hx', this.le⟩
    rw [far x this]; exact e3 x hx
  · have : 0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra hc
      exact F32.nan_not_fin hx ((F32.fin_iff_word x).2 (by omega))
    rw [far x (by omega)]; exact e4 x hx
  · exact tiny x (by rw [F32.word_zero hx h0]; norm_num)

/-- `mathri_atanhf_p2_diff`. -/
def atanhf_p2_diff : CertifiedAtanhf where
  fn := dFn Mathri.Asinh.F32.CR.LK.Data.W P0.Inst.atanhf_p0.fn "atanhf_p2_diff_slow" "mathri_atanhf_p2_diff"
  p := 2
  theorem_ := "Mathri.Asinh.F32.P2.Diff.atanhf_p2_diff"
  sound := by
    have h := dF_spec .nearest Mathri.Asinh.F32.CR.LK.Data.ok (P0.Inst.atanhf_p0_any .nearest)
    rwa [← dFn_runM, show (dFn _ P0.Inst.atanhf_p0.fn _ _).runM .nearest = _ from
      funext (Fn1.runM_nearest _)] at h

/-- **In every rounding mode.** -/
theorem atanhf_p2_diff_any (m : Mode) : AtanhSpec32 (atanhf_p2_diff.fn.runM m) atanhf_p2_diff.p := by
  have h := dF_spec m Mathri.Asinh.F32.CR.LK.Data.ok (P0.Inst.atanhf_p0_any m)
  rwa [← dFn_runM] at h

end Mathri.Asinh.F32.P2.Diff
