/-
`mathri_logcoshf_p0` with FMA (docs/logcosh.md): within an ulp in every rounding mode with no axiom, by one
program for all of them. With `X = |x|` in binary64:

    1/8 ≤ X < 44:   (X - log 2) + log(1 + e^(-2X))               the kernels of expf and of the binary32 logarithms
    otherwise:      a polynomial in X² below 1/8, and X - log 2 from 44 up: both, and a select
    inf, NaN:       inf, NaN

Inputs of every magnitude are nearly all outside `[1/8, 44)`, so there is one branch, predicted for them as for
inputs of ordinary size. The last rounding is to nearest on the word of the result (`rnW`), in every mode: a
directed rounding of a value a little off could be more than an ulp off.
-/
module

public import Mathri.IR.Mode
public import Mathri.F32.Word
public import Mathri.Log.F32.CR.LK.Fn
public import Mathri.Special.Logcosh.F32.P0.TabKer
public import Mathri.Special.Logcosh.F32.P0.TabRnd
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathri.F64.Mode
import Mathri.F64.TwoSum
import Mathri.Special.Gd.F32.P0.Shell
import Mathri.Special.Logcosh.F32.P0.TabReal
import Mathri.Special.Logcosh.F32.P0.TabSmall

@[expose] public section

namespace Mathri.Special.Logcosh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-- `2^-126`, and the word of the first binary32 from `2^-62.5` up, whose result is not subnormal. -/
def w126 : Nat := 0x3810000000000000
def wT : BitVec 32 := 0x203504f4#32

/-- `|x|` in binary64. -/
def absX (m : Mode) (ax : BitVec 32) : Binary64 := extM m (ExecFloat.Binary.ofNatBits ax.toNat)

/-- `-2|x|`: the exponent up by one, and the sign. -/
def neg2 (ax : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits (ax + 0x80800000#32).toNat

/-- The value outside `[1/8, 44)`, with `2^-126` added to a subnormal result. -/
def outM (m : Mode) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x3e000000#32).toNat then
    add64M m (smallM m (absX m ax)) (if ax.toNat < wT.toNat then f64w w126 else f64w 0)
  else farM m (absX m ax)

/-- The program in the mode `m`, on the word of `|x|`. -/
noncomputable def tabF (m : Mode) (ax : BitVec 32) : Binary32 :=
  if (ax - 0x3e000000#32).toNat < (0x04300000#32).toNat then
    ExecFloat.Binary.ofNatBits (rnW (bits64 (midM m (neg2 ax) (absX m ax)))).toNat
  else if ax.toNat < (0x7f800000#32).toNat then
    ExecFloat.Binary.ofNatBits (rnW (bits64 (outM m ax)) -
      (if ax.toNat < wT.toNat then 0x800000#32 else 0#32)).toNat
  else if ax = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- `rnW`. -/
def rnIR {Γ : List Ty} (y : Exp Γ .f64) : Exp Γ .u32 :=
  .note (.rem "Round to float on the bits, to nearest in any rounding mode: half a unit less one") <|
  .note (.rem "plus the odd bit, shift by 29, and the exponent's bias.") <|
  .let_ "b" (.bits64 y)
    (.iadd (.trunc (.shr (.iadd (.iadd (v# 0) (.word 0xfffffff#64)) (.and (.shr (v# 0) 29) (.word 1#64))) 29))
      (.word 0x40000000#32))

theorem rnIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ) :
    (rnIR y).evalM m pool ρ = rnW (bits64 (y.evalM m pool ρ)) := rfl

/-- The kernel of `expf`, on the binary32 in front of the context. -/
def expIR {Γ : List Ty} (a : Exp Γ .f32) (u : Exp Γ .u32) : Exp Γ .f64 :=
  .call (ps := [.f32, .u32]) (params := ["a", "ux"]) "expf_kernel" .hot Mathri.Exp.Tab.kIR
    (.tcons a (.tcons u .tnil))

/-- From `1/8` to 44, in the context `[ax, x]`. -/
def midIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "log cosh x = (|x| - log 2) + log(1 + e^(-2|x|)), e^t by the kernel of expf, and the") <|
  .note (.rem "logarithm by that of logf") <|
  .let_ "e" (expIR (.ofBits (.iadd (v# 0) (.word 0x80800000#32))) (v# 0))
  (.let_ "r" (Mathri.Log.LK.lkKerIR W (.add64 (.f64 wOne) (v# 0)))
    (.ofBits (rnIR (.add64 (v# 0) (.sub64 (.ext (.ofBits (v# 2))) (.f64 wLn2))))))

/-- Elsewhere. -/
def outIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "|x| < 1/8: x^2*(1/2 - x^2/12 + x^4/45 - 17*x^6/2520), and |x| >= 44: |x| - log 2, with no") <|
  .note (.rem "branch between them. A subnormal result is rounded with 2^-126 added to it, and the") <|
  .note (.rem "word less 2^23.") <|
  .let_ "X" (.ext (.ofBits (v# 0)))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  (.let_ "ys" (.mul64 (v# 0) (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 wC3) (.f64 wC2))
      (.fma64 (v# 0) (.f64 wC1) (.f64 wC0))))
  (.let_ "c" (.ite (.ult (v# 3) (.word wT)) (.f64 w126) (.f64 0))
  -- [c, ys, z, X, ax, x]
  (.let_ "yt" (.add64 (v# 1) (v# 0))
  (.let_ "yb" (.sub64 (v# 4) (.f64 wLn2))
  (.let_ "w" (rnIR (.ite (.ult (v# 6) (.word 0x3e000000#32)) (v# 1) (v# 0)))
  (.let_ "d" (.ite (.ult (v# 7) (.word wT)) (.word 0x800000#32) (.word 0#32))
    (.ofBits (.isub (v# 1) (v# 0))))))))))

/-- The program, `[x]`. -/
def tabIR : Exp [.f32] .f32 :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e000000#32)) (.word 0x04300000#32)) true) midIR
    (.ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true) outIR
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32)) (.ofBits (.word 0x7fc00000#32)))))

def tabFn : Fn1 := ⟨"mathri_logcoshf_p0", tabIR⟩

theorem tabFn_runM (m : Mode) (x : Binary32) : tabFn.runM m x = tabF m (wordOf x &&& 0x7fffffff#32) := by
  unfold tabFn Fn1.runM tabIR
  rw [Exp.evalM]
  change Exp.evalM (Γ := [.u32, .f32]) m _ _ (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = _
  generalize wordOf x &&& 0x7fffffff#32 = ax
  have hm : midIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons x .nil)) =
      ExecFloat.Binary.ofNatBits (rnW (bits64 (midM m (neg2 ax) (absX m ax)))).toNat := by
    unfold midIR
    simp only [Exp.evalM, Env.get, Mathri.Log.LK.lkKerIR_evalM, rnIR_evalM]
    rfl
  have ho : outIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons x .nil)) =
      ExecFloat.Binary.ofNatBits (rnW (bits64 (outM m ax)) -
        (if ax.toNat < wT.toNat then 0x800000#32 else 0#32)).toNat := by
    unfold outIR outM
    simp only [Exp.evalM, Env.get, rnIR_evalM, decide_eq_true_eq]
    rfl
  simp only [Exp.evalM, Env.get, hm, ho, decide_eq_true_eq]
  rfl

/-! ## The proof -/

private theorem value {a : ℕ} (h : a < 0x7f800000) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits a : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits a : Binary32) = F32.wordVal a := by
  have f := F32.fin_of_word h
  have b := F32.bits_lt32 a (by omega)
  exact ⟨f, by rw [F32.val_eq_wordVal f (by rw [b]; omega), b]⟩

private theorem neg2_ok {ax : BitVec 32} (h1 : 2 ^ 23 ≤ ax.toNat) (h2 : ax.toNat < 0x7f000000) :
    F32.Fin32 (neg2 ax) ∧ F32.val (neg2 ax) = -(2 * F32.wordVal ax.toNat) := by
  have e : (ax + 0x80800000#32).toNat = ax.toNat + 2 ^ 23 + 2 ^ 31 := by
    rw [BitVec.toNat_add, show (0x80800000#32).toNat = 2 ^ 23 + 2 ^ 31 from rfl]; omega
  obtain ⟨f, v⟩ := value (a := ax.toNat + 2 ^ 23) (by omega)
  have hn : neg2 ax = -(ExecFloat.Binary.ofNatBits (ax.toNat + 2 ^ 23) : Binary32) := by
    unfold neg2
    rw [e, ← F32.ofNatBits_xor_sign, F32.bits_lt32 _ (by omega), F32.toNat_xor_sign (by omega)]
  rw [hn]
  refine ⟨F32.neg_fin f, ?_⟩
  rw [F32.val_neg f, v]
  unfold F32.wordVal F32.wordAbs32
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (ax.toNat + 2 ^ 23) % 2 ^ 23 = ax.toNat % 2 ^ 23 by omega,
    show (ax.toNat + 2 ^ 23) / 2 ^ 23 = ax.toNat / 2 ^ 23 + 1 by omega,
    show ((ax.toNat / 2 ^ 23 + 1 : ℕ) : ℤ) - 150 = ((ax.toNat / 2 ^ 23 : ℕ) : ℤ) - 150 + 1 by push_cast; ring,
    zpow_add_one₀ (by norm_num)]
  ring

private theorem words : F32.wordVal 0x3e000000 = 1 / 8 ∧ F32.wordVal 0x42300000 = 44 ∧
    F32.wordVal 0x203504f4 = 11863284 / 2 ^ 86 ∧ F32.wordVal 0x203504f3 = 11863283 / 2 ^ 86 := by
  unfold F32.wordVal F32.wordAbs32; norm_num

private theorem w126_val : Fin64 (f64w w126) ∧ val (f64w w126) = 2 ^ (-126 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := w126) (q := 1 / 2 ^ 126) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem w0_val : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- **Within an ulp** at every finite `x ≠ 0`. -/
theorem tabF_ok (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.Fin32 (tabF m (wordOf x &&& 0x7fffffff#32)) ∧
      |F32.val (tabF m (wordOf x &&& 0x7fffffff#32)) - logcosh (F32.val x)| ≤ F32.ulp (logcosh (F32.val x)) := by
  have hfin := F32.fin_ax hx
  have hX : Fin64 (absX m (wordOf x &&& 0x7fffffff#32)) ∧
      val (absX m (wordOf x &&& 0x7fffffff#32)) = |F32.val x| := by
    unfold absX
    rw [F32.ax_toNat, ← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits, ← F32.val_abs hx]
    exact extM_spec m (F32.abs_fin hx)
  have hw : F32.wordVal (wordOf x &&& 0x7fffffff#32).toNat = |F32.val x| := by
    rw [F32.ax_toNat, ← F32.val_abs hx, F32.val_eq_wordVal (F32.abs_fin hx)
      (by rw [F32.toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num)), F32.toNatBits_abs32]
  generalize wordOf x &&& 0x7fffffff#32 = ax at hfin hX hw ⊢
  rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  obtain ⟨fX, vX⟩ := hX
  obtain ⟨c1, c2, c3, c4⟩ := words
  have i1 : (ax - 0x3e000000#32).toNat < (0x04300000#32).toNat ↔ 0x3e000000 ≤ ax.toNat ∧ ax.toNat < 0x42300000 := by
    rw [BitVec.toNat_sub, show (0x3e000000#32).toNat = 0x3e000000 from rfl,
      show (0x04300000#32).toNat = 0x04300000 from rfl]
    have := ax.isLt
    omega
  have p126 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 200 := by
    have : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-8 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have hmax45 : (46 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have near : ∀ {y F : ℝ}, 0 ≤ F → |y - F| ≤ 1 / 2 ^ 26 * F → |y - F| ≤ 1 / 2 ^ 25 * |F| := fun h h' => by
    rw [abs_of_nonneg h]
    exact h'.trans (mul_le_mul_of_nonneg_right (by norm_num) h)
  unfold tabF
  by_cases hmid : 0x3e000000 ≤ ax.toNat ∧ ax.toNat < 0x42300000
  · rw [ite_eq_left (i1.2 hmid)]
    have g1 : 1 / 8 ≤ |F32.val x| := by rw [← hw, ← c1]; exact F32.wordVal_le hmid.1
    have g2 : |F32.val x| < 44 := by rw [← hw, ← c2]; exact F32.wordVal_lt hmid.2
    obtain ⟨fa, va⟩ := neg2_ok (ax := ax) (by omega) (by omega)
    rw [hw] at va
    obtain ⟨fy, ey, hF⟩ := mid_ok m fX vX fa va g1 g2
    have hF1 := lc_ge g1
    obtain ⟨y1, y2⟩ := abs_le.1 ey
    exact rnW_ok fy (p126.trans (by linarith only [y1, hF1])) (by linarith only [y2, hF, hmax45])
      (near (by linarith only [hF1]) ey)
  rw [ite_eq_right (mt i1.1 hmid), ite_eq_left (show ax.toNat < (0x7f800000#32).toNat from hfin)]
  unfold outM
  by_cases hs : ax.toNat < 0x3e000000
  swap
  · rw [ite_eq_right (show ¬ ax.toNat < (0x3e000000#32).toNat from hs),
      ite_eq_right (show ¬ ax.toNat < wT.toNat from fun h => hs (lt_trans h (by decide))), BitVec.sub_zero]
    have g1 : 44 ≤ |F32.val x| := by rw [← hw, ← c2]; exact F32.wordVal_le (by omega)
    obtain ⟨fy, ey, k1, k2⟩ := far_ok m fX vX g1 (F32.abs_val_le_max hx)
    exact rnW_ok fy (p126.trans (by linarith only [k1])) (k2.trans (F32.abs_val_le_max hx))
      (near (Real.log_nonneg (Real.one_le_cosh _)) ey)
  rw [ite_eq_left (show ax.toNat < (0x3e000000#32).toNat from hs)]
  have g1 : |F32.val x| ≤ 1 / 8 := by rw [← hw, ← c1]; exact F32.wordVal_le hs.le
  obtain ⟨fs, es⟩ := small_ok m hx fX vX h0 g1
  obtain ⟨l1, l2⟩ := lc_small_bounds g1
  have hz : F32.val x ^ 2 = |F32.val x| ^ 2 := (sq_abs _).symm
  have z0 : 0 < F32.val x ^ 2 := by positivity
  have zs : F32.val x ^ 2 ≤ 1 / 64 := by
    rw [hz]; exact (pow_le_pow_left₀ (abs_nonneg _) g1 2).trans (by norm_num)
  generalize F32.val x ^ 2 = z at es l1 l2 hz z0 zs
  generalize logcosh (F32.val x) = F at es l1 l2
  have l1' : 498 / 1000 * z ≤ F := by
    have := mul_le_mul_of_nonneg_left (show 498 / 1000 ≤ 1 / 2 - z / 11 by linarith only [zs]) z0.le
    linarith only [this, l1]
  generalize smallM m (absX m ax) = s at fs es
  obtain ⟨e1, e2⟩ := abs_le.1 es
  have hη := η_le'
  have bigr : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  by_cases ht : ax.toNat < wT.toNat
  · -- a subnormal result
    rw [ite_eq_left ht, ite_eq_left ht]
    obtain ⟨fc, vc⟩ := w126_val
    have hzt : z ≤ 2 * (1 - 1 / 2 ^ 26) * 2 ^ (-126 : ℤ) := by
      have g2 : |F32.val x| ≤ 11863283 / 2 ^ 86 := by
        rw [← hw, ← c4]; exact F32.wordVal_le (by rw [show wT.toNat = 0x203504f4 from rfl] at ht; omega)
      rw [hz]
      refine (pow_le_pow_left₀ (abs_nonneg _) g2 2).trans ?_
      norm_num
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 ^ (-126 : ℤ) := ⟨_, rfl⟩
    have q0 : 0 < q := hq ▸ zpow_pos (by norm_num) _
    have e125 : (2 : ℝ) ^ (-125 : ℤ) = 2 * q := by
      rw [hq, show (-125 : ℤ) = -126 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    have e150 : (2 : ℝ) ^ (-150 : ℤ) = q / 2 ^ 24 := by
      rw [hq, show (-150 : ℤ) = -126 + -24 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have hη2 : η ≤ q / 2 ^ 60 := hη.trans (by rw [hq]; norm_num)
    rw [← hq] at hzt vc p126
    have sb : 0 ≤ val s ∧ val s + q ≤ 2 * q := by
      constructor <;> linarith only [e1, e2, l1', l2, hzt, z0, q0]
    have hr : |val s + val (f64w w126)| ≤ 2 ^ (1023 : ℤ) := by
      rw [vc, abs_of_nonneg (by linarith only [sb.1, q0])]
      refine le_trans ?_ bigr
      rw [zpow_zero]; linarith only [sb.2, p126]
    obtain ⟨fy, v⟩ := addM_spec m fs fc hr
    obtain ⟨-, ey⟩ := addM_err m fs fc hr
    have hmono := Model.roundAt_mono fmt (show q ≤ val s + val (f64w w126) by rw [vc]; linarith only [sb.1]) m
    have gq : OnGrid q := by rw [← vc]; exact onGrid_val fc
    rw [roundAtM_of_onGrid m gq, ← v] at hmono
    change Fin64 (add64M m s (f64w w126)) at fy
    change |val (add64M m s (f64w w126)) - _| ≤ _ at ey
    change q ≤ val (add64M m s (f64w w126)) at hmono
    rw [vc] at ey
    have ey' : |val (add64M m s (f64w w126)) - (val s + q)| ≤ q / 2 ^ 50 := by
      refine ey.trans ?_
      rw [u_val, abs_of_nonneg (show 0 ≤ val s + q by linarith only [sb.1, q0])]
      linarith only [sb.2, hη2, q0]
    obtain ⟨y1, y2⟩ := abs_le.1 ey'
    refine rnW_tiny fy (by rw [← hq]; exact hmono) (by rw [e125]; linarith only [y2, e2, l2, hzt, z0, q0]) ?_
    rw [← hq, e150, abs_le]
    constructor <;> linarith only [y1, y2, e1, e2, hzt, q0]
  · rw [ite_eq_right ht, ite_eq_right ht, BitVec.sub_zero]
    obtain ⟨fc, vc⟩ := w0_val
    have hzt : 2 * (1 + 1 / 2 ^ 23) * 2 ^ (-126 : ℤ) ≤ z := by
      have g2 : 11863284 / 2 ^ 86 ≤ |F32.val x| := by
        rw [← hw, ← c3]; exact F32.wordVal_le (not_lt.1 ht)
      rw [hz]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) g2 2)
      norm_num
    obtain ⟨fy, ey⟩ := addM_err m fs fc (by
      rw [vc]
      refine le_trans ?_ bigr
      rw [abs_le]; constructor <;> norm_num <;> linarith only [e1, e2, l1', l2, zs, z0])
    change Fin64 (add64M m s (f64w 0)) at fy
    change |val (add64M m s (f64w 0)) - _| ≤ _ at ey
    rw [vc, add_zero] at ey
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 ^ (-126 : ℤ) := ⟨_, rfl⟩
    have q0 : 0 < q := hq ▸ zpow_pos (by norm_num) _
    have hη2 : η ≤ q / 2 ^ 60 := hη.trans (by rw [hq]; norm_num)
    have hq30 : q ≤ 1 / 2 ^ 40 := by
      rw [hq]
      have : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-40 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this.trans (by norm_num)
    rw [← hq] at hzt
    have s0 : 0 ≤ val s ∧ val s ≤ z := by constructor <;> linarith only [e1, e2, l1', l2, z0]
    have ey' : |val (add64M m s (f64w 0)) - val s| ≤ z / 2 ^ 50 := by
      refine ey.trans ?_
      rw [u_val, abs_of_nonneg s0.1]
      linarith only [s0.2, hη2, q0, hzt, z0]
    obtain ⟨y1, y2⟩ := abs_le.1 ey'
    refine rnW_ok fy ?_ (by linarith only [y2, s0.2, zs, hmax45, z0]) ?_
    · rw [← hq]
      rcases le_or_gt z (1 / 2 ^ 30) with hc | hc
      · have := mul_le_mul_of_nonneg_left (show 1 / 2 - 1 / 2 ^ 33 ≤ 1 / 2 - z / 11 by linarith only [hc]) z0.le
        linarith only [this, l1, y1, e1, hzt, q0, z0]
      · linarith only [hc, l1', y1, e1, hq30]
    · rw [abs_of_nonneg (show 0 ≤ F by linarith only [l1', z0]), abs_le]
      constructor <;> linarith only [y1, y2, e1, e2, l1', z0]

private theorem at_zero (m : Mode) :
    tabFn.runM m F32.zero32 = F32.zero32 ∧
    tabFn.runM m (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0 := by
  rw [tabFn_runM, tabFn_runM, show wordOf F32.zero32 &&& 0x7fffffff#32 = 0#32 by decide +kernel,
    show wordOf (ExecFloat.Binary.ofNatBits 0x80000000) &&& 0x7fffffff#32 = 0#32 by decide +kernel]
  have e : tabF m 0#32 = ExecFloat.Binary.ofNatBits 0 := by
    unfold tabF
    rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
    cases m <;> decide +kernel
  exact ⟨e, e⟩

/-- **`logcoshf` within an ulp** in every mode. -/
theorem tabFn_spec (m : Mode) : Spec32 (tabFn.runM m) 0 := by
  obtain ⟨z1, z2⟩ := at_zero m
  have hinf : tabF m 0x7f800000#32 = F32.inf32 := by
    unfold tabF
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, z1, z2⟩
  · rw [zpow_zero, one_mul]
    by_cases h0 : F32.val x = 0
    · have hF : logcosh (F32.val x) = 0 := by rw [h0]; unfold logcosh; simp
      have hz : F32.Fin32 (tabFn.runM m x) ∧ F32.val (tabFn.runM m x) = 0 := by
        obtain ⟨f, v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
        rcases Mathri.Special.Gd.zero_cases hx h0 with e | e <;> rw [e]
        · rw [show (ExecFloat.Binary.ofNatBits 0 : Binary32) = F32.zero32 from rfl, z1]
          exact ⟨f, by unfold F32.zero32; rw [v]; norm_num⟩
        · rw [z2]; exact ⟨f, by rw [v]; norm_num⟩
      refine ⟨hz.1, ?_⟩
      rw [hz.2, hF, sub_zero, abs_zero]
      exact le_trans (by positivity) (F32.ulp_ge 0)
    · rw [tabFn_runM]; exact tabF_ok m hx h0
  · rw [tabFn_runM]
    have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    have hlt := (wordOf x &&& 0x7fffffff#32).isLt
    have hl31 : (wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
      rw [F32.ax_toNat]; exact Nat.mod_lt _ (by norm_num)
    unfold tabF
    rw [ite_eq_right (by
        rw [BitVec.toNat_sub, show (0x3e000000#32).toNat = 0x3e000000 from rfl,
          show (0x04300000#32).toNat = 0x04300000 from rfl]; omega),
      ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (by
        intro c
        have := congrArg BitVec.toNat c
        rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
    decide
  · rw [tabFn_runM, show wordOf F32.inf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide +kernel]; exact hinf
  · rw [tabFn_runM, show wordOf F32.ninf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide +kernel]; exact hinf

end Mathri.Special.Logcosh.Tab
