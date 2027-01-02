/-
`mathri_{sin,cos,tan}df_in` outside round-to-nearest with FMA (`Mathri.TryIn`), right or NaN: as
`Mathri.Special.Deg.F32.IN.AnyMode`, with a shorter kernel below `2^31`. With `a = |x|`,
`n = rint(a·N/180)` and `N = 64` (`128` for `tand`):

    y = a - n·180/N (exact),  r = y/180,  f(πa/180) = f(π(n/N + r))

by the row kernel of `sinpif` (`tanpif`). It is within `2^-45`. From `2^31` on the kernel without FMA.
-/
module

public import Mathri.Special.Deg.F32.IN.AnyMode
public import Mathri.Special.Deg.F32.IN.AnyModeRows
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Rint
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Deg.F32.IN.AnyMode

open Mathri.IR Mathri.IR.Prim Mathri.Pi Mathri.TMD Mathri.F64 Mathri.Sin.Row Mathri.Tan.Row FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Deg
open Mathri.F32 (truncOK)

/-! ## The reduction -/

/-- `n` and `y = a - n·c` at `a = |x|` with `n = rint(a·s)`, then `g`, in the context
`[r, y, n, z, xd, ux, x]`. -/
def redFmaIR {t : Ty} (s c : Nat) (g : Exp [.f64, .f64, .f64, .f64, .f64, .u32, .f32] t) :
    Exp [.u32, .f32] t :=
  .let_ "xd" (.ext (.abs (v# 1)))
  (.let_ "z" (.mul64 (v# 0) (.f64 s))
  (.let_ "n" (.prim rintd (.tcons (v# 0) .tnil))
  (.note (.rem "y = |x| - n*180/N, exact; r = y/180.") <|
  .let_ "y" (.sub64 (v# 2) (.mul64 (v# 0) (.f64 c)))
  (.let_ "r" (.mul64 (v# 0) (.f64 0x3f76c16c16c16c17)) g))))

noncomputable def zM (m : Mode) (s : Nat) (x : Binary32) : Binary64 :=
  mul64M m (extM m (ExecFloat.Binary.abs x)) (f64w s)

noncomputable def yM (m : Mode) (s c : Nat) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.sub (extM m (ExecFloat.Binary.abs x)) (mul64M m (rintdS (zM m s x)) (f64w c)) m

noncomputable def rFM (m : Mode) (s c : Nat) (x : Binary32) : Binary64 :=
  mul64M m (yM m s c x) (f64w 0x3f76c16c16c16c17)

/-- `j` of `tand`: `0` at a pole, where `y = 0` and `n = 64` modulo 128. -/
noncomputable def tanJ (y : Binary64) (k : BitVec 32) : BitVec 32 :=
  let j := k &&& 127#32
  if j = 64#32 then
    if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) <<< 1 = 0#64 then 0#32 else 64#32
  else j

/-- The value at `|x|`, `[ux, x]`. -/
def absFmaIR : PiFn → Exp [.u32, .f32] .f64
  | .sin => redFmaIR 0x3fd6c16c16c16c17 0x4006800000000000
      (.let_ "i8" (.shl (.and (.prim rintw (.tcons (v# 3) .tnil)) (.word 127#32)) 3) ksinIR)
  | .cos => redFmaIR 0x3fd6c16c16c16c17 0x4006800000000000
      (.note (.rem "cos: a quarter turn on, n + 32.") <|
       .let_ "i8" (.shl (.and (.iadd (.prim rintw (.tcons (v# 3) .tnil)) (.word 32#32)) (.word 127#32)) 3)
         ksinIR)
  | .tan => redFmaIR 0x3fe6c16c16c16c17 0x3ff6800000000000
      (.note (.rem "At a pole (y = 0, n = 64) the row of 0: no division by zero.") <|
       .let_ "i4" (.shl (.let_ "j" (.and (.prim rintw (.tcons (v# 3) .tnil)) (.word 127#32))
         (.ite (.eq (v# 0) (.word 64#32))
           (.ite (.eq (.shl (.bits64 (v# 2)) 1) (.word 0#64)) (.word 0#32) (.word 64#32)) (v# 0))) 2)
         ktanIR)

/-- Its model. -/
noncomputable def valFmaF (m : Mode) (fn : PiFn) (x : Binary32) : Binary64 :=
  match fn with
  | .sin => ksinM m ((rintwS (zM m 0x3fd6c16c16c16c17 x) &&& 127#32) <<< 3)
      (rFM m 0x3fd6c16c16c16c17 0x4006800000000000 x)
  | .cos => ksinM m (((rintwS (zM m 0x3fd6c16c16c16c17 x) + 32#32) &&& 127#32) <<< 3)
      (rFM m 0x3fd6c16c16c16c17 0x4006800000000000 x)
  | .tan => ktanM m (tanJ (yM m 0x3fe6c16c16c16c17 0x3ff6800000000000 x)
        (rintwS (zM m 0x3fe6c16c16c16c17 x)) <<< 2)
      (rFM m 0x3fe6c16c16c16c17 0x3ff6800000000000 x)

private theorem absFma_evalM (m : Mode) (fn : PiFn) (ux : BitVec 32) (x : Binary32) :
    (absFmaIR fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      valFmaF m fn x := by
  cases fn with
  | sin => simp only [absFmaIR, redFmaIR, Exp.evalM, Env.get, ksinIR_evalM]; rfl
  | cos => simp only [absFmaIR, redFmaIR, Exp.evalM, Env.get, ksinIR_evalM]; rfl
  | tan =>
    simp only [absFmaIR, redFmaIR, Exp.evalM, Env.get, ktanIR_evalM, decide_eq_true_eq]
    rfl

/-- The kernel with FMA, `[ux, x]`. -/
def kerFma : PiFn → Exp [.u32, .f32] .f64
  | .cos => absFmaIR .cos
  | .sin => .note (.rem "sin is odd.") <| .let_ "v" (absFmaIR .sin) flipIR
  | .tan => .note (.rem "tan is odd.") <| .let_ "v" (absFmaIR .tan) flipIR

/-- Its model. -/
noncomputable def kerFmaF (m : Mode) (fn : PiFn) (x : Binary32) : Binary64 :=
  signF fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (valFmaF m fn x)

private theorem kerFma_evalM (m : Mode) (fn : PiFn) (ux : BitVec 32) (x : Binary32) :
    (kerFma fn).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      kerFmaF m fn x := by
  cases fn <;> simp only [kerFma, kerFmaF, signF, flipIR, Exp.evalM, Env.get, absFma_evalM] <;> rfl

/-! ## The errors of the reduction -/

/-- The reduction: `|x| = K·180/N + y` exactly, `K` modulo 128, and `r` near `y/180`. -/
private theorem red_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h31 : |F32.val x| < 2 ^ 31)
    {s c : Nat} {N : ℝ} (hN : N = 64 ∨ N = 128) {ks : ℤ} (hc : val (f64w c) = ks / 2 ^ 5)
    (fc : Fin64 (f64w c)) (hks : |ks| ≤ 2 ^ 7) (hcN : val (f64w c) = 180 / N) (fs : Fin64 (f64w s))
    (hs : |val (f64w s) - N / 180| ≤ 1 / 2 ^ 53 * (N / 180)) :
    ∃ K : ℤ, ((rintwS (zM m s x)).toNat : ℤ) % 128 = K % 128 ∧ Fin64 (yM m s c x) ∧
      |F32.val x| = K * (180 / N) + val (yM m s c x) ∧
      |val (yM m s c x) / 180| ≤ 1 / (2 * N) + 1 / 2 ^ 20 / N ∧
      Fin64 (rFM m s c x) ∧
      |val (rFM m s c x) - val (yM m s c x) / 180| ≤ 1 / 2 ^ 50 * |val (yM m s c x) / 180| := by
  have fa := F32.abs_fin hx
  unfold rFM yM zM
  set a := ExecFloat.Binary.abs x
  have hav : F32.val a = |F32.val x| := F32.val_abs hx
  rw [← hav] at h31 ⊢
  set v := F32.val a with hv
  have h0 : 0 ≤ v := by rw [hav]; exact abs_nonneg _
  have hg := F32.onGrid_val fa
  obtain ⟨fX, eX⟩ := extM_spec m fa
  rw [← hv] at eX
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 100 → |z| ≤ 2 ^ (1023 : ℤ) := fun z h =>
    h.trans (le_trans (by norm_num : (2 : ℝ) ^ 100 ≤ 2 ^ (100 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hN0 : 0 < N := by rcases hN with h | h <;> rw [h] <;> norm_num
  have hN64 : 64 ≤ N := by rcases hN with h | h <;> rw [h]; norm_num
  have hN128 : N ≤ 128 := by rcases hN with h | h <;> rw [h]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 600 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 600 = 2 * 2 ^ (-601 : ℤ) by norm_num]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num)
  have u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  -- the product `a·N/180`
  have hq0 : 0 ≤ v * (N / 180) := mul_nonneg h0 (by positivity)
  have hq1 : v * (N / 180) ≤ 2 ^ 31 * (128 / 180) :=
    mul_le_mul h31.le (by linarith only [hN128]) (by positivity) (by positivity)
  have hdq : |v * val (f64w s) - v * (N / 180)| ≤ 1 / 2 ^ 53 * (v * (N / 180)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left hs h0).trans_eq (by ring)
  have hp : |v * val (f64w s)| ≤ 2 * (v * (N / 180)) := by
    have := abs_sub_abs_le_abs_sub (v * val (f64w s)) (v * (N / 180))
    rw [abs_of_nonneg hq0] at this
    linarith only [this, hdq, hq0]
  obtain ⟨fz, ez⟩ := mulM_err m fX fs (by
    rw [eX]; exact big _ (le_trans hp (by linarith only [hq1])))
  rw [eX, u2] at ez
  set z := mul64M m (extM m a) (f64w s)
  have hzq : |val z - v * (N / 180)| ≤ 1 / 2 ^ 20 := by
    have t := abs_sub_le (val z) (v * val (f64w s)) (v * (N / 180))
    linarith only [t, ez, hdq, hp, hq1, hη]
  have hz31 : |val z| < 2147483648 := by
    have := abs_sub_abs_le_abs_sub (val z) (v * (N / 180))
    rw [abs_of_nonneg hq0] at this
    linarith only [this, hzq, hq1]
  obtain ⟨K, hK, fn, vn, hk⟩ := rint_spec fz hz31
  have hqK : |v * (N / 180) - K| ≤ 1 / 2 + 1 / 2 ^ 20 := by
    have t := abs_sub_le (v * (N / 180)) (val z) K
    rw [abs_sub_comm (v * (N / 180)) (val z)] at t
    linarith only [t, hzq, hK]
  have hKb : |(K : ℝ)| ≤ 2 ^ 31 := by
    have := abs_sub_abs_le_abs_sub (K : ℝ) (v * (N / 180))
    rw [abs_sub_comm, abs_of_nonneg hq0] at this
    linarith only [this, hqK, hq1]
  have hKZ : |K| ≤ 2 ^ 31 := by exact_mod_cast hKb
  -- the product `K·180/N`, exact
  have eKc : (K : ℝ) * val (f64w c) = ((K * ks : ℤ) : ℝ) * (2 : ℝ) ^ (-5 : ℤ) := by
    rw [hc]; push_cast; norm_num; ring
  have hKks : |K * ks| ≤ 2 ^ 38 := by
    rw [abs_mul]; exact (mul_le_mul hKZ hks (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have gKc : OnGrid ((K : ℝ) * val (f64w c)) := by
    rw [eKc]; exact onGrid_of_int_le _ _ (hKks.trans (by norm_num)) (by norm_num)
  have hKc : |(K : ℝ) * val (f64w c)| ≤ 2 ^ 40 := by
    rw [eKc, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    have h1 : |((K * ks : ℤ) : ℝ)| ≤ 2 ^ 38 := by exact_mod_cast hKks
    have h2 : (2 : ℝ) ^ (-5 : ℤ) ≤ 1 := by norm_num
    exact (mul_le_mul h1 h2 (zpow_pos (by norm_num) _).le (by norm_num)).trans (by norm_num)
  obtain ⟨fp, ep⟩ := mulM_exact m fn fc (by rw [vn]; exact big _ (hKc.trans (by norm_num)))
    (by rw [vn]; exact gKc)
  rw [vn, hcN] at ep
  rw [hcN] at gKc hKc eKc
  have hc0 : (0 : ℝ) < 180 / N := div_pos (by norm_num) hN0
  have eaK : v - K * (180 / N) = 180 / N * (v * (N / 180) - K) := by
    have := hN0.ne'
    field_simp
  have hyb : |v - K * (180 / N)| ≤ 180 / N * (1 / 2 + 1 / 2 ^ 20) := by
    rw [eaK, abs_mul, abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_left hqK hc0.le
  have hc3 : 180 / N ≤ 3 := by rw [div_le_iff₀ hN0]; linarith only [hN64]
  have hy2 : |v - K * (180 / N)| ≤ 2 :=
    hyb.trans ((mul_le_mul_of_nonneg_right hc3 (by positivity)).trans (by norm_num))
  -- the difference, exact
  have gy : OnGrid (v - K * (180 / N)) := by
    by_cases hK0 : K = 0
    · rw [hK0, Int.cast_zero, zero_mul, sub_zero, ← eX]; exact F64.onGrid_val fX
    have hv1 : (2 : ℝ) ^ (-1 : ℤ) ≤ |v| := by
      rw [abs_of_nonneg h0, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
      have h1 : (1 : ℝ) ≤ |(K : ℝ)| := by
        have : 1 ≤ |K| := Int.one_le_abs hK0
        exact_mod_cast this
      have h2 := abs_sub_abs_le_abs_sub (K : ℝ) (v * (N / 180))
      rw [abs_sub_comm, abs_of_nonneg hq0] at h2
      have h3 : v * (N / 180) ≤ v * (128 / 180) :=
        mul_le_mul_of_nonneg_left (by linarith only [hN128]) h0
      linarith only [h1, h2, h3, hqK]
    obtain ⟨n, hn⟩ := F32.exists_int_of_le hg (-1) hv1
    rw [← hv] at hn
    have e : v - K * (180 / N) = ((n - K * ks * 2 ^ 19 : ℤ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
      rw [eKc, hn]; push_cast; norm_num; ring
    have hb : |(n - K * ks * 2 ^ 19 : ℤ)| ≤ 2 ^ 53 := by
      have h1 : |((n - K * ks * 2 ^ 19 : ℤ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ)| ≤ 2 := e ▸ hy2
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
        show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
      have h2 : |((n - K * ks * 2 ^ 19 : ℤ) : ℝ)| ≤ 2 ^ 25 :=
        le_of_mul_le_mul_right (h1.trans_eq (by norm_num : (2 : ℝ) = 2 ^ 25 * (1 / 2 ^ 24)))
          (by positivity)
      have h3 : |(n - K * ks * 2 ^ 19 : ℤ)| ≤ 2 ^ 25 := by exact_mod_cast h2
      exact h3.trans (by norm_num)
    rw [e]
    exact onGrid_of_int_le _ _ hb (by norm_num)
  obtain ⟨fy, ey⟩ := subM_exact m fX fp (by rw [eX, ep]; exact big _ (hy2.trans (by norm_num)))
    (by rw [eX, ep]; exact gy)
  rw [eX, ep] at ey
  set y := ExecFloat.Binary.sub (extM m a) (mul64M m (rintdS z) (f64w c)) m
  have hρ : |val y / 180| ≤ 1 / (2 * N) + 1 / 2 ^ 20 / N := by
    rw [ey, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180), div_le_iff₀ (by norm_num)]
    refine hyb.trans_eq ?_
    have := hN0.ne'
    field_simp
  -- `r`
  obtain ⟨fi, vi⟩ := of_decodes (w := 0x3f76c16c16c16c17) (q := 6405119470038039 / 1152921504606846976)
    (by decide +kernel)
  push_cast at vi
  change val (f64w 0x3f76c16c16c16c17) = _ at vi
  change Fin64 (f64w 0x3f76c16c16c16c17) at fi
  set w := val (f64w 0x3f76c16c16c16c17)
  have hw : |w - 1 / 180| ≤ 1 / 2 ^ 53 * (1 / 180) := by
    rw [vi, abs_le]; constructor <;> norm_num
  refine ⟨K, hk, fy, by rw [ey]; ring, hρ, ?_⟩
  by_cases hy0 : val y = 0
  · obtain ⟨fr, er⟩ := mulM_exact m fy fi (by
      change |val y * w| ≤ _
      rw [hy0, zero_mul, abs_zero]; positivity) (by
      change OnGrid (val y * w)
      rw [hy0, zero_mul]; exact onGrid_zero)
    refine ⟨fr, ?_⟩
    rw [er]
    change |val y * w - val y / 180| ≤ _
    rw [hy0]; norm_num
  have hylo : 1 / 2 ^ 149 ≤ |val y| := by
    obtain ⟨n, e, hne, -, he⟩ := hg
    rw [← hv] at hne
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = e + 149 := ⟨(e + 149).toNat, by omega⟩
    have ev : v = ((n * 2 ^ d : ℤ) : ℝ) / 2 ^ 149 := by
      rw [hne, show e = (d : ℤ) - 149 by omega, zpow_sub₀ (by norm_num), zpow_natCast]
      push_cast; norm_num; ring
    have eq : val y = ((n * 2 ^ d - K * ks * 2 ^ 144 : ℤ) : ℝ) / 2 ^ 149 := by
      rw [ey, eKc, ev]; push_cast; norm_num; ring
    have hne0 : (n * 2 ^ d - K * ks * 2 ^ 144 : ℤ) ≠ 0 := by
      intro c0; rw [eq, c0] at hy0; simp at hy0
    have h1 : (1 : ℝ) ≤ |((n * 2 ^ d - K * ks * 2 ^ 144 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne0
    rw [eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hb : |val y * w| ≤ 2 ^ 100 := by
    rw [abs_mul]
    have hw1 : |w| ≤ 1 := by rw [vi]; norm_num [abs_of_pos]
    have := mul_le_mul (ey ▸ hy2 : |val y| ≤ 2) hw1 (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)
  obtain ⟨fr, er⟩ := mulM_err m fy fi (big _ hb)
  change |val (mul64M m y (f64w 0x3f76c16c16c16c17)) - val y * w| ≤ _ at er
  rw [u2] at er
  refine ⟨fr, ?_⟩
  set ρ := val y / 180 with hρd
  have hρlo : 1 / 2 ^ 157 ≤ |ρ| := by
    rw [hρd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180), le_div_iff₀ (by norm_num)]
    exact le_trans (by norm_num) hylo
  have hd : |val y * w - ρ| ≤ 1 / 2 ^ 53 * |ρ| := by
    have e : val y * w - ρ = val y * (w - 1 / 180) := by rw [hρd]; ring
    have e2 : |ρ| = |val y| * (1 / 180) := by
      rw [hρd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180)]; ring
    rw [e, abs_mul, e2]
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_eq (by ring)
  have hyw : |val y * w| ≤ 2 * |ρ| := by
    have := abs_sub_abs_le_abs_sub (val y * w) ρ
    linarith only [this, hd, abs_nonneg ρ]
  have t := abs_sub_le (val (mul64M m y (f64w 0x3f76c16c16c16c17))) (val y * w) ρ
  linarith only [t, er, hd, hyw, hη, hρlo]

/-! ## The kernel with FMA -/

private theorem zero_word {r : Binary64} (fr : Fin64 r) (h : val r = 0) :
    ExecFloat.Binary.toNatBits r ∈ [0, 2 ^ 63] := by
  have h1 : ExecFloat.Binary.toNatBits r % 2 ^ 63 = 0 := by
    by_contra c
    exact (val_word_sign _ fr).2.2.1 c h
  have := toNatBits_lt64 r
  rw [List.mem_cons, List.mem_singleton]
  omega

private theorem sh_toNat (k : BitVec 32) :
    ((k &&& 127#32) <<< 3).toNat = 8 * (k.toNat % 128) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  omega

/-- The branch with FMA: failing the test at the zeros and poles, within `2^-45` elsewhere. -/
private theorem kerFma_spec (m : Mode) (fn : PiFn) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : fn ≠ .cos → 1 / 2 ^ 113 ≤ |F32.val x|) (h31 : |F32.val x| < 2 ^ 31) :
    (difSpecial fn (F32.val x) →
        truncOK 0x200#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kerFmaF m fn x))) = false) ∧
      (¬ difSpecial fn (F32.val x) → degDom fn (F32.val x) ∧
        (2 : ℝ) ^ (-120 : ℤ) ≤ |degR fn (F32.val x)| ∧
        |degR fn (F32.val x)| ≤ 2 ^ (127 : ℤ) ∧ Fin64 (kerFmaF m fn x) ∧
        |val (kerFmaF m fn x) - degR fn (F32.val x)| ≤ 1 / 2 ^ 45 * |degR fn (F32.val x)|) := by
  have hg : F32.OnGrid |F32.val x| := F32.val_abs hx ▸ F32.onGrid_val (F32.abs_fin hx)
  -- the constants
  have w64 : Fin64 (f64w 0x3fd6c16c16c16c17) ∧
      |val (f64w 0x3fd6c16c16c16c17) - 64 / 180| ≤ 1 / 2 ^ 53 * (64 / 180) := by
    obtain ⟨f, e⟩ := of_decodes (w := 0x3fd6c16c16c16c17) (q := 6405119470038039 / 18014398509481984)
      (by decide +kernel)
    push_cast at e
    exact ⟨f, by change |val (ExecFloat.Binary.ofNatBits 0x3fd6c16c16c16c17 : Binary64) - _| ≤ _
                 rw [e, abs_le]; constructor <;> norm_num⟩
  have w128 : Fin64 (f64w 0x3fe6c16c16c16c17) ∧
      |val (f64w 0x3fe6c16c16c16c17) - 128 / 180| ≤ 1 / 2 ^ 53 * (128 / 180) := by
    obtain ⟨f, e⟩ := of_decodes (w := 0x3fe6c16c16c16c17) (q := 6405119470038039 / 9007199254740992)
      (by decide +kernel)
    push_cast at e
    exact ⟨f, by change |val (ExecFloat.Binary.ofNatBits 0x3fe6c16c16c16c17 : Binary64) - _| ≤ _
                 rw [e, abs_le]; constructor <;> norm_num⟩
  have c64 : Fin64 (f64w 0x4006800000000000) ∧ val (f64w 0x4006800000000000) = ((90 : ℤ) : ℝ) / 2 ^ 5 := by
    obtain ⟨f, e⟩ := of_decodes (w := 0x4006800000000000) (q := 45 / 16) (by decide +kernel)
    push_cast at e
    exact ⟨f, by change val (ExecFloat.Binary.ofNatBits 0x4006800000000000 : Binary64) = _
                 rw [e]; norm_num⟩
  have c128 : Fin64 (f64w 0x3ff6800000000000) ∧ val (f64w 0x3ff6800000000000) = ((45 : ℤ) : ℝ) / 2 ^ 5 := by
    obtain ⟨f, e⟩ := of_decodes (w := 0x3ff6800000000000) (q := 45 / 32) (by decide +kernel)
    push_cast at e
    exact ⟨f, by change val (ExecFloat.Binary.ofNatBits 0x3ff6800000000000 : Binary64) = _
                 rw [e]; norm_num⟩
  have zr := row_zero m
  -- a special point is a multiple of `180/N`, so `y = 0`
  have exact0 : ∀ (N : ℝ), 64 ≤ N → N ≤ 128 → ∀ (K q : ℤ) (y : ℝ), |F32.val x| = q * (180 / N) →
      |F32.val x| = K * (180 / N) + y → |y / 180| ≤ 1 / (2 * N) + 1 / 2 ^ 20 / N → y = 0 ∧ K = q := by
    intro N h64 h128 K q y h1 h2 h3
    have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) h64
    have ey : y = ((q - K : ℤ) : ℝ) * (180 / N) := by push_cast; linarith only [h1, h2]
    have hqK : |((q - K : ℤ) : ℝ)| < 1 := by
      have e : y / 180 = ((q - K : ℤ) : ℝ) * (1 / N) := by rw [ey]; ring
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N),
        show (1 : ℝ) / (2 * N) + 1 / 2 ^ 20 / N = (1 / 2 + 1 / 2 ^ 20) * (1 / N) by ring] at h3
      have := le_of_mul_le_mul_right h3 (by positivity)
      exact this.trans_lt (by norm_num)
    have : |q - K| < 1 := by exact_mod_cast hqK
    have hq : q - K = 0 := Int.abs_lt_one_iff.1 this
    exact ⟨by rw [ey, hq, Int.cast_zero, zero_mul], by omega⟩
  have spec_abs : difSpecial fn (F32.val x) → difSpecial fn |F32.val x| := by
    intro h
    rcases abs_cases (F32.val x) with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; exact h
    · rw [e]; exact difSpecial_neg h
  have lift : ∀ v : Binary64, valFmaF m fn x = v →
      (truncOK 0x200#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) = false →
        truncOK 0x200#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kerFmaF m fn x))) = false) := by
    intro v e h
    unfold kerFmaF
    rw [truncOK_sign, e]; exact h
  have done : ¬ difSpecial fn (F32.val x) → Fin64 (valFmaF m fn x) →
      |val (valFmaF m fn x) - pifR fn (|F32.val x| / 180)| ≤ 1 / 2 ^ 45 * |pifR fn (|F32.val x| / 180)| →
      degDom fn (F32.val x) ∧ (2 : ℝ) ^ (-120 : ℤ) ≤ |degR fn (F32.val x)| ∧
        |degR fn (F32.val x)| ≤ 2 ^ (127 : ℤ) ∧ Fin64 (kerFmaF m fn x) ∧
        |val (kerFmaF m fn x) - degR fn (F32.val x)| ≤ 1 / 2 ^ 45 * |degR fn (F32.val x)| := by
    intro hs fv ev
    have hns : ¬ difSpecial fn |F32.val x| := difSpecial_abs hs
    obtain ⟨⟨y1, y2⟩, -⟩ := f_bounds fn hg (abs_nonneg _) hlo hns
    exact sign_spec fn hx (fun hc c => by
      have := hlo hc
      rw [c, abs_zero] at this
      norm_num at this) fv hs y1 y2 ev
  cases fn with
  | sin =>
    obtain ⟨K, hk, fy, ea, hρ, fr, er⟩ := red_spec m hx h31 (s := 0x3fd6c16c16c16c17) (N := 64) (.inl rfl)
      c64.2 c64.1 (by norm_num) (by rw [c64.2]; norm_num) w64.1 w64.2
    set y := yM m 0x3fd6c16c16c16c17 0x4006800000000000 x
    set r := rFM m 0x3fd6c16c16c16c17 0x4006800000000000 x with hr
    set k := rintwS (zM m 0x3fd6c16c16c16c17 x) with hk0
    have hi := sh_toNat k
    have hj : k.toNat % 128 < 128 := Nat.mod_lt _ (by norm_num)
    have ev : valFmaF m .sin x = ksinM m ((k &&& 127#32) <<< 3) r := rfl
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨n, hn⟩ := spec_abs hs
      obtain ⟨y0, hK⟩ := exact0 64 le_rfl (by norm_num) K (64 * n) (val y)
        (by rw [hn]; push_cast; ring) ea hρ
      rw [y0, zero_div, abs_zero, mul_zero, sub_zero] at er
      have hr0 : val r = 0 := abs_nonpos_iff.1 er
      have hz := List.all_eq_true.1 zr _ (zero_word fr hr0)
      rw [Bool.and_eq_true] at hz
      have hmem : (k &&& 127#32) <<< 3 ∈ [0#32, 512#32] := by
        have : ((k &&& 127#32) <<< 3).toNat = 0 ∨ ((k &&& 127#32) <<< 3).toNat = 512 := by omega
        rcases this with h | h
        · exact List.mem_cons.2 (.inl (BitVec.eq_of_toNat_eq h))
        · exact List.mem_cons.2 (.inr (List.mem_singleton.2 (BitVec.eq_of_toNat_eq h)))
      have := List.all_eq_true.1 hz.1 _ hmem
      rw [ExecFloat.Binary.ofNatBits_toNatBits] at this
      exact lift _ ev (truncOK_zero _ this)
    have hns := difSpecial_abs hs
    obtain ⟨-, hsin, -⟩ := f_bounds .sin hg (abs_nonneg _) hlo hns
    have eF : pifR .sin (|F32.val x| / 180) = Real.sin (Real.pi * (K / 64 + val y / 180)) := by
      change Real.sin (Real.pi * (|F32.val x| / 180)) = _
      congr 1; rw [ea]; ring
    have h := sin_row m (j := k.toNat % 128) hi hj (K := K) (by omega) fr (ρ := val y / 180)
      (hρ.trans (by norm_num)) er (F := pifR .sin (|F32.val x| / 180))
      (by rw [eF, show Real.pi * (K / 64 + val y / 180) = Real.pi * (|F32.val x| / 180) by rw [ea]; ring]
          exact hsin (by decide)) eF
    exact done hs (ev ▸ h.1) (ev ▸ h.2)
  | cos =>
    obtain ⟨K, hk, fy, ea, hρ, fr, er⟩ := red_spec m hx h31 (s := 0x3fd6c16c16c16c17) (N := 64) (.inl rfl)
      c64.2 c64.1 (by norm_num) (by rw [c64.2]; norm_num) w64.1 w64.2
    set y := yM m 0x3fd6c16c16c16c17 0x4006800000000000 x
    set r := rFM m 0x3fd6c16c16c16c17 0x4006800000000000 x with hr
    set k := rintwS (zM m 0x3fd6c16c16c16c17 x) with hk0
    have hi := sh_toNat (k + 32#32)
    have hj : (k + 32#32).toNat % 128 < 128 := Nat.mod_lt _ (by norm_num)
    have hjK : (((k + 32#32).toNat % 128 : ℕ) : ℤ) % 128 = (K + 32) % 128 := by
      rw [BitVec.toNat_add, show (32#32).toNat = 32 from rfl]
      have := k.isLt
      omega
    have ev : valFmaF m .cos x = ksinM m (((k + 32#32) &&& 127#32) <<< 3) r := rfl
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨q, hq⟩ : ∃ q : ℤ, |F32.val x| = (64 * q + 32) * (180 / 64) := by
        obtain ⟨n, hn⟩ := spec_abs hs
        exact ⟨n, by rw [hn]; ring⟩
      obtain ⟨y0, hK⟩ := exact0 64 le_rfl (by norm_num) K (64 * q + 32) (val y)
        (by rw [hq]; push_cast; ring) ea hρ
      rw [y0, zero_div, abs_zero, mul_zero, sub_zero] at er
      have hr0 : val r = 0 := abs_nonpos_iff.1 er
      have hz := List.all_eq_true.1 zr _ (zero_word fr hr0)
      rw [Bool.and_eq_true] at hz
      have hmem : ((k + 32#32) &&& 127#32) <<< 3 ∈ [0#32, 512#32] := by
        have : (((k + 32#32) &&& 127#32) <<< 3).toNat = 0 ∨
            (((k + 32#32) &&& 127#32) <<< 3).toNat = 512 := by omega
        rcases this with h | h
        · exact List.mem_cons.2 (.inl (BitVec.eq_of_toNat_eq h))
        · exact List.mem_cons.2 (.inr (List.mem_singleton.2 (BitVec.eq_of_toNat_eq h)))
      have := List.all_eq_true.1 hz.1 _ hmem
      rw [ExecFloat.Binary.ofNatBits_toNatBits] at this
      exact lift _ ev (truncOK_zero _ this)
    have hns := difSpecial_abs hs
    obtain ⟨-, -, hcos, -⟩ := f_bounds .cos hg (abs_nonneg _) hlo hns
    have eF : pifR .cos (|F32.val x| / 180) =
        Real.sin (Real.pi * (((K + 32 : ℤ) : ℝ) / 64 + val y / 180)) := by
      change Real.cos (Real.pi * (|F32.val x| / 180)) = _
      rw [← Real.sin_add_pi_div_two]
      congr 1; rw [ea]; push_cast; ring
    have h := sin_row m (j := (k + 32#32).toNat % 128) hi hj (K := K + 32) hjK fr (ρ := val y / 180)
      (hρ.trans (by norm_num)) er (F := pifR .cos (|F32.val x| / 180))
      (le_trans (by norm_num) (hcos (by decide))) eF
    exact done hs (ev ▸ h.1) (ev ▸ h.2)
  | tan =>
    obtain ⟨K, hk, fy, ea, hρ, fr, er⟩ := red_spec m hx h31 (s := 0x3fe6c16c16c16c17) (N := 128) (.inr rfl)
      c128.2 c128.1 (by norm_num) (by rw [c128.2]; norm_num) w128.1 w128.2
    set y := yM m 0x3fe6c16c16c16c17 0x3ff6800000000000 x with hy
    set r := rFM m 0x3fe6c16c16c16c17 0x3ff6800000000000 x with hr
    set k := rintwS (zM m 0x3fe6c16c16c16c17 x) with hk0
    have ev : valFmaF m .tan x = ktanM m (tanJ y k <<< 2) r := rfl
    have hj127 : (k &&& 127#32).toNat = k.toNat % 128 := by
      rw [BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have shl2 : ∀ j : BitVec 32, j.toNat < 128 → (j <<< 2).toNat = 4 * j.toNat := fun j h => by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    -- the word of `y` is a zero exactly where `y = 0`
    have yz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) <<< 1 = 0#64 ↔ val y = 0 := by
      have hb := toNatBits_lt64 y
      have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) <<< 1).toNat =
          2 * (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq]
        omega
      constructor
      · intro h
        have h' := congrArg BitVec.toNat h
        rw [e, show (0#64).toNat = 0 from rfl] at h'
        exact (Mathri.F64.zero_of_magword (x := y) (by omega)).2
      · intro h
        apply BitVec.eq_of_toNat_eq
        rw [e, show (0#64).toNat = 0 from rfl]
        have := zero_word fy h
        rw [List.mem_cons, List.mem_singleton] at this
        omega
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨n, hn⟩ := spec_abs hs
      obtain ⟨y0, hK⟩ := exact0 128 (by norm_num) le_rfl K (64 * n) (val y)
        (by rw [hn]; push_cast; ring) ea hρ
      rw [y0, zero_div, abs_zero, mul_zero, sub_zero] at er
      have hr0 : val r = 0 := abs_nonpos_iff.1 er
      have hz := List.all_eq_true.1 zr _ (zero_word fr hr0)
      rw [Bool.and_eq_true] at hz
      have hJ : tanJ y k = 0#32 := by
        have : k.toNat % 128 = 0 ∨ k.toNat % 128 = 64 := by omega
        unfold tanJ
        dsimp only
        rcases this with h | h
        · have e0 : k &&& 127#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [hj127, h]; rfl)
          rw [e0, ite_eq_right (by decide)]
        · have e0 : k &&& 127#32 = 64#32 := BitVec.eq_of_toNat_eq (by rw [hj127, h]; rfl)
          rw [ite_eq_left e0, ite_eq_left (yz.2 y0)]
      have := hz.2
      rw [ExecFloat.Binary.ofNatBits_toNatBits] at this
      refine lift _ ev ?_
      rw [hJ]
      exact truncOK_zero _ this
    have hns := difSpecial_abs hs
    obtain ⟨-, -, hcos, htan⟩ := f_bounds .tan hg (abs_nonneg _) hlo hns
    have hJ : tanJ y k = k &&& 127#32 := by
      unfold tanJ
      dsimp only
      split_ifs with h1 h2
      · exfalso
        have h0 := yz.1 h2
        have hk64 : k.toNat % 128 = 64 := by rw [← hj127, h1]; rfl
        obtain ⟨q, hq⟩ : ∃ q : ℤ, K = 128 * q + 64 := ⟨K / 128, by omega⟩
        exact hns ⟨2 * q + 1, by rw [ea, h0, hq]; push_cast; ring⟩
      · exact h1.symm
      · rfl
    have eK : Real.pi * (|F32.val x| / 180) = Real.pi * (K / 128 + val y / 180) := by rw [ea]; ring
    have h := tan_row m (i4 := tanJ y k <<< 2) (j := k.toNat % 128)
      (by rw [hJ, shl2 _ (by rw [hj127]; omega), hj127]) (Nat.mod_lt _ (by norm_num)) (K := K)
      (by omega) fr (ρ := val y / 180) (hρ.trans (by norm_num)) er
      (F := pifR .tan (|F32.val x| / 180)) (by change Real.tan _ = _; rw [eK])
      (htan rfl) (by rw [← eK]; exact hcos (by decide))
    exact done hs (ev ▸ h.1) (ev ▸ h.2)

/-! ## The program -/

/-- The range of the kernel with FMA. -/
def RF (fn : PiFn) : Mathri.FastM.Range :=
  ⟨if fn = .cos then 0x3c000000 else 0x07000000, 0x4f000000, 0⟩

/-- The range left to the kernel without FMA, from `2^31` on. -/
def RB : Mathri.FastM.Range := ⟨0x4f000000, 0x7f800000, 0⟩

private theorem RF_ok (fn : PiFn) : (RF fn).ok := by
  cases fn <;> simp [Mathri.FastM.Range.ok, RF]

private theorem RB_ok : RB.ok := by unfold Mathri.FastM.Range.ok RB; norm_num

/-- `mathri_{sin,cos,tan}df_in` outside round-to-nearest, with FMA. -/
def anyFnFma (fn : PiFn) : Fn1I :=
  ⟨name fn, .let_ "ux" (.bits (v# 0)) (xcutIR (RF fn) 0x200#32 (kerFma fn) (slowIR fn)
    (xcutIR RB 0x1000#32 (ker fn) (slowIR fn) (els fn)))⟩

private theorem anyFnFma_runM (fn : PiFn) (m : Mode) (x : Binary32) :
    (anyFnFma fn).runM m x = xcutF (RF fn) 0x200#32 (kerFmaF m fn) (exactF m fn)
      (xcutF RB 0x1000#32 (kerF m fn) (exactF m fn) (elsF m fn)) x := by
  have h := xcutIR_evalM m (RF fn) 0x200#32 (kerFma_evalM m fn) x (slow_evalM_any m fn x)
    (xcutIR_evalM m RB 0x1000#32 (ker_evalM m fn) x (slow_evalM_any m fn x) (els_evalM m fn x))
  exact Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h)

theorem anyFnFma_spec (fn : PiFn) (m : Mode) (x : Binary32) : OkAt fn x ((anyFnFma fn).runM m x) := by
  rw [anyFnFma_runM]
  have big : ∀ x : Binary32, OkAt fn x (xcutF RB 0x1000#32 (kerF m fn) (exactF m fn) (elsF m fn) x) := by
    intro x
    refine xcutF_ok RB_ok (by decide) (by decide) (ε := 1 / 2 ^ 42) (by positivity)
      (by rw [show (0x1000#32).toNat = 0x1000 from rfl]; norm_num) (by norm_num) (els_ok m fn)
      (fun x hx _ _ h1 _ => ker_spec m fn hx (fun _ => ?_)) (fun x hx y hy => exactF_ok m fn hx hy) x
    refine le_trans ?_ h1
    unfold F32.wordAbs32 RB; norm_num
  refine xcutF_ok (RF_ok fn) (by decide) (by decide) (ε := 1 / 2 ^ 45) (by positivity)
    (by rw [show (0x200#32).toNat = 0x200 from rfl]; norm_num) (by norm_num) big
    (fun x hx _ _ h1 h2 => kerFma_spec m fn hx (fun hc => ?_) (lt_of_lt_of_le h2 ?_))
    (fun x hx y hy => exactF_ok m fn hx hy) x
  · refine le_trans ?_ h1
    have e : (RF fn).lo = 0x07000000 := by simp [RF, hc]
    rw [e]; unfold F32.wordAbs32; norm_num
  · unfold F32.wordAbs32 RF; norm_num

/-- `mathri_{sin,cos,tan}df_in` with FMA. -/
def tryInFma (fn : PiFn) : TryIn :=
  entry fn (anyFnFma fn) (anyFnFma_spec fn) "Mathri.Special.Deg.F32.IN.AnyMode.anyFnFma_spec"

end Mathri.Special.Deg.F32.IN.AnyMode
