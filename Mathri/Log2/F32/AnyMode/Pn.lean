/-
The table-free binary32 logarithms in any rounding mode `m` (`lm32AnyFn`: `p16` and `p19` of `log2f` and `logf`,
and through `log2f` those of `log10f`): the program of `Mathri.Log2.lm32Fn`, with `x = 1` apart, where
round-down would give `-0`. Within `2^N` ulp (`lm32AnyFn_specM`), where the instance leaves room for roundings of
`2u` in place of `u` (`hb`). `k` and `f = z - 1` are exact in every mode.
-/
module

public import Mathri.Log2.F32.AnyMode.Magic
public import Mathri.Log2.F32.PnKernel
public import Mathri.Log2.Spec
import Mathri.Log2.F32.PnCore
import Mathri.Log2.F32.P1.Core
import Mathri.Log2.F32.P1.Red
import Mathri.F32.ModeErr
import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- Horner's scheme. -/
def lp32HornM (m : IR.Mode) (f : Binary32) : List Nat → Binary32
  | [] => d32 0
  | [c] => d32 c
  | c :: c' :: cs => ExecFloat.Binary.fma f (lp32HornM m f (c' :: cs)) (d32 c) m

/-- The fast path, on a positive normal `x`. -/
def lm32FastM (m : IR.Mode) (P : LP32Words) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let kk := (ix + wAdd32) >>> 23
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let kc := ExecFloat.Binary.mul (lm32KfM m kk) (d32 P.wCH) m
  let f := ExecFloat.Binary.sub z (d32 wOne32) m
  ExecFloat.Binary.fma f (lp32HornM m f P.cs) kc m

/-- The whole function, `+0` at `1`. -/
def lm32FM (m : IR.Mode) (P : LP32Words) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat then
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 then d32 0 else lm32FastM m P x
  else slow x

private theorem hornIR_evalM (m : IR.Mode) {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lp32HornIR cs).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lp32HornM m f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := hornIR_evalM m f ρ (c' :: cs)
    simp only [lp32HornIR, lp32HornM, Exp.evalM, Env.get, ih]

private theorem fastIR_evalM (m : IR.Mode) (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (lm32FastIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = lm32FastM m P x := by
  unfold lm32FastIR
  simp only [Exp.evalM, Env.get, hornIR_evalM]
  unfold lm32FastM lm32KfM
  rfl

/-- The program, around the program `g` of the other inputs. -/
def lm32AnyFn (P : LP32Words) (g : Fn1) (name : String) : Fn1 :=
  ⟨name, .note (.rem "Fast path for positive normal x; the other inputs go to the slow function.") <|
    .ite (.ult (.isub (.bits (v# 0)) (.word wMinN32)) (.word wNormW32))
      (.note (.rem "+0 at x = 1, where round-down would give -0") <|
       .ite (.expect (.eq (.bits (v# 0)) (.word 0x3f800000#32)) false) (.f32 0) (lm32FastIR P)) g.body⟩

/-- **The program in the mode `m` is the model.** -/
theorem lm32AnyFn_runM (m : IR.Mode) (P : LP32Words) (g : Fn1) (name : String) (x : Binary32) :
    (lm32AnyFn P g name).runM m x = lm32FM m P (g.runM m) x := by
  have h1 := fastIR_evalM m P x .nil
  unfold lm32AnyFn Fn1.runM lm32FM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, h1]

/-! ## The steps -/

/-- Horner's scheme within `2^-20` of `P(f)`. -/
private theorem hornM_spec (m : IR.Mode) {f : Binary32} (ff : Fin32 f) (hf : |val f| ≤ 1 / 2) :
    ∀ (ws : List Nat) (qs : List ℚ), ws ≠ [] → lp32Dec ws qs = true →
      Fin32 (lp32HornM m f ws) ∧
        |val (lp32HornM m f ws) - hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 1 / 2 ^ 20 ∧
        |hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 3
  | [], _, h, _ => absurd rfl h
  | [_], [], _, hd => by simp [lp32Dec] at hd
  | [w], q :: qs, _, hd => by
    simp only [lp32Dec, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨hw, hq⟩, hr⟩ := hd
    have hqs : qs = [] := by cases qs <;> simp_all [lp32Dec]
    subst hqs
    obtain ⟨fw, vw⟩ := F32.of_decodes hw
    have hq' : |(q : ℝ)| ≤ 3 / 2 := by
      have h : ((|q| : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
      simpa [Rat.cast_abs] using h
    refine ⟨fw, ?_, ?_⟩
    · simp only [lp32HornM, d32, vw, List.map_cons, List.map_nil, hornR, mul_zero, add_zero,
        sub_self, abs_zero]
      norm_num
    · simp only [List.map_cons, List.map_nil, hornR, mul_zero, add_zero]
      linarith only [hq']
  | _ :: _ :: _, [], _, hd => by simp [lp32Dec] at hd
  | w :: w' :: ws, q :: qs, _, hd => by
    simp only [lp32Dec, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨hw, hq⟩, hr⟩ := hd
    obtain ⟨fp, ep, bp⟩ := hornM_spec m ff hf (w' :: ws) qs (List.cons_ne_nil _ _) hr
    obtain ⟨fw, vw⟩ := F32.of_decodes hw
    have hq' : |(q : ℝ)| ≤ 3 / 2 := by
      have h : ((|q| : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
      simpa [Rat.cast_abs] using h
    set Q := hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)
    set p := lp32HornM m f (w' :: ws)
    have hpb : |val p| ≤ 3 + 1 / 2 ^ 20 := by
      have := abs_sub_abs_le_abs_sub (val p) Q
      linarith only [this, ep, bp]
    have hfp : |val f * val p| ≤ 151 / 100 := by
      rw [abs_mul]
      have := mul_le_mul hf hpb (abs_nonneg _) (by norm_num)
      linarith only [this]
    have hX : |val f * val p + q| ≤ 301 / 100 := by
      have := abs_add_le (val f * val p) q
      linarith only [this, hfp, hq']
    obtain ⟨fr, er, -⟩ := fmaM_step m ff fp fw (by rw [vw]; linarith only [hX])
    rw [vw] at er
    have hfQ : |val f * val p - val f * Q| ≤ 1 / 2 / 2 ^ 20 := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul hf ep (abs_nonneg _) (by norm_num)
      linarith only [this]
    have hfQ' : |val f * Q| ≤ 3 / 2 := by
      rw [abs_mul]
      have := mul_le_mul hf bp (abs_nonneg _) (by norm_num)
      linarith only [this]
    have e2 : hornR ((q :: qs).map (fun q : ℚ => (q : ℝ))) (val f) = q + val f * Q := by
      simp only [List.map_cons, hornR, Q]
    refine ⟨fr, ?_, ?_⟩
    · rw [e2]
      show |val (ExecFloat.Binary.fma f p (d32 w) m) - _| ≤ _
      have := abs_sub_le (val (ExecFloat.Binary.fma f p (d32 w) m)) (val f * val p + q) (q + val f * Q)
      have h2 : |val f * val p + q - (q + val f * Q)| = |val f * val p - val f * Q| := by ring_nf
      have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 100 := by norm_num
      simp only [d32] at this ⊢
      linarith only [this, er, hX, h2, hfQ, hη]
    · rw [e2]
      have := abs_add_le (q : ℝ) (val f * Q)
      linarith only [this, hq', hfQ']

/-- `kc`, the product `k·C` rounded: `0` at `k = 0`, within `2.6u·|k|·λ + 2η` of `k·λ` in general. -/
private theorem kcM (m : IR.Mode) {kf c : Binary32} {k : ℤ} {ch lam : ℝ} (fk : Fin32 kf) (fc : Fin32 c)
    (vk : val kf = k) (vc : val c = ch) (hk : |(k : ℝ)| ≤ 128) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 3 / 2) (hch : |ch - lam| ≤ lam / 2 ^ 25) :
    Fin32 (ExecFloat.Binary.mul kf c m) ∧ (k = 0 → val (ExecFloat.Binary.mul kf c m) = 0) ∧
      |val (ExecFloat.Binary.mul kf c m) - k * lam| ≤
        26 / 10 / 2 ^ 24 * (|(k : ℝ)| * lam) + 2 * (1 / 2 ^ 150) := by
  have hchb : |ch| ≤ lam * (1 + 1 / 2 ^ 25) := by
    have := abs_sub_abs_le_abs_sub ch lam
    rw [abs_of_pos hlam0] at this; linarith only [this, hch]
  have hk0 := abs_nonneg (k : ℝ)
  have e2 : |(k : ℝ) * ch| ≤ |(k : ℝ)| * lam * (1 + 1 / 2 ^ 25) := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hchb hk0
  have hkl : |(k : ℝ)| * lam ≤ 192 := by
    have := mul_le_mul hk hlam1 hlam0.le (by norm_num); linarith only [this]
  have hkl0 : 0 ≤ |(k : ℝ)| * lam := mul_nonneg hk0 hlam0.le
  obtain ⟨f, e, x⟩ := mulM_step m fk fc (by rw [vk, vc]; linarith only [e2, hkl])
  rw [vk, vc] at e x
  refine ⟨f, fun h0 => ?_, ?_⟩
  · rw [h0, Int.cast_zero, zero_mul] at x; exact x onGrid_zero
  · have e1 : |(k : ℝ) * ch - k * lam| ≤ |(k : ℝ)| * lam / 2 ^ 25 := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul_of_nonneg_left hch hk0; linarith only [this]
    have := abs_sub_le (val (ExecFloat.Binary.mul kf c m)) (k * ch) (k * lam)
    linarith only [this, e, e1, e2, hkl0]

/-! ## The bound on real numbers -/

/-- **`k = 0`**: `y` is `f·Ph` rounded, `f ≠ 0`. -/
private theorem zero_realM {f P Ph g y ρ : ℝ} (hf : 1 / 2 ^ 24 ≤ |f|) (hg : 7 / 10 * |f| ≤ |g|)
    (hP : |Ph - P| ≤ 1 / 2 ^ 20) (happ : |f * P - g| ≤ ρ * |g|) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 10)
    (hy : |y - f * Ph| ≤ 2 / 2 ^ 24 * |f * Ph| + 2 * (1 / 2 ^ 150)) :
    |y - g| ≤ (107 / 100 * ρ + 1 / 2 ^ 19) * |g| := by
  have hg0 : 0 ≤ |g| := abs_nonneg g
  have e1 : |f * Ph - f * P| ≤ |f| / 2 ^ 20 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hP (abs_nonneg f)
    linarith only [this]
  have hρg : ρ * |g| ≤ 1 / 10 * |g| := mul_le_mul_of_nonneg_right hρ hg0
  have h5 : 0 ≤ ρ * |g| := mul_nonneg hρ0 hg0
  have a1 := abs_sub_le (f * Ph) (f * P) g
  have a2 := abs_sub_abs_le_abs_sub (f * Ph) g
  have a3 := abs_sub_le y (f * Ph) g
  rw [show (107 / 100 * ρ + 1 / 2 ^ 19) * |g| = 107 / 100 * (ρ * |g|) + 1 / 2 ^ 19 * |g| by ring]
  linarith only [a1, a2, a3, hy, e1, happ, hg, hρg, h5, hg0, hf]

/-- **`k ≠ 0`**: `y` is `f·Ph + kc` rounded. -/
private theorem k_realM {f P Ph g y ρ K Y kc kl lam : ℝ} (hK : lam ≤ K) (hlam : 69 / 100 ≤ lam)
    (hg : |g| ≤ 5131 / 10000 * lam) (hY : Y = kl + g) (hkl : |kl| = K) (hf : |f| ≤ 41 / 100)
    (hP : |Ph - P| ≤ 1 / 2 ^ 20) (happ : |f * P - g| ≤ ρ * |g|) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 10)
    (hkc : |kc - kl| ≤ 26 / 10 / 2 ^ 24 * K + 2 * (1 / 2 ^ 150))
    (hy : |y - (f * Ph + kc)| ≤ 2 / 2 ^ 24 * |f * Ph + kc| + 2 * (1 / 2 ^ 150)) :
    |y - Y| ≤ (107 / 100 * ρ + 1 / 2 ^ 19) * |Y| := by
  have hgK : |g| ≤ 5131 / 10000 * K := by linarith only [hg, hK]
  have hYK : 4869 / 10000 * K ≤ |Y| := by
    have := abs_sub_abs_le_abs_sub kl (-g)
    rw [abs_neg, sub_neg_eq_add, ← hY, hkl] at this
    linarith only [this, hgK]
  have hY0 : 4869 / 10000 * (69 / 100) ≤ |Y| := by linarith only [hYK, hK, hlam]
  have hgY : |g| ≤ 10539 / 10000 * |Y| := by linarith only [hgK, hYK, abs_nonneg Y]
  have e1 : |f * Ph - f * P| ≤ 41 / 100 / 2 ^ 20 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul hf hP (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hρg : ρ * |g| ≤ 10539 / 10000 * (ρ * |Y|) := by
    have := mul_le_mul_of_nonneg_left hgY hρ0; linarith only [this]
  have hρY : ρ * |Y| ≤ 1 / 10 * |Y| := mul_le_mul_of_nonneg_right hρ (abs_nonneg Y)
  have h5 : 0 ≤ ρ * |Y| := mul_nonneg hρ0 (abs_nonneg Y)
  have a0 : f * Ph + kc - Y = (f * Ph - f * P) + (f * P - g) + (kc - kl) := by rw [hY]; ring
  have a1 := abs_add_le ((f * Ph - f * P) + (f * P - g)) (kc - kl)
  have a2 := abs_add_le (f * Ph - f * P) (f * P - g)
  rw [← a0] at a1
  have a3 := abs_sub_abs_le_abs_sub (f * Ph + kc) Y
  have a4 := abs_sub_le y (f * Ph + kc) Y
  rw [show (107 / 100 * ρ + 1 / 2 ^ 19) * |Y| = 107 / 100 * (ρ * |Y|) + 1 / 2 ^ 19 * |Y| by ring]
  linarith only [a1, a2, a3, a4, hy, e1, happ, hρg, hρY, h5, hkc, hYK, hY0]

/-! ## The fast path -/

set_option maxHeartbeats 1000000 in
/-- **The fast path in the mode `m`**: within `2^N` ulp of `log_b x` on every positive normal `x`. -/
private theorem fastM_spec (m : IR.Mode) {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : LP32Inst b2 P ch cs φ N) (hb : 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 19 ≤ 2 ^ N / 2 ^ 24) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    Fin32 (lm32FastM m P x) ∧
      |val (lm32FastM m P x) - Real.log (val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fCH, vCH⟩ := F32.of_decodes hdec.1
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  set L := baseL b2 with hLd
  have hL0 : 0 < L := by linarith only [hL1']
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set lam := Real.log 2 / L with hlamd
  have hlam1 : 69 / 100 ≤ lam := by
    rw [hlamd, le_div_iff₀ hL0]; linarith only [hl2, hL2']
  have hlam2 : lam ≤ 3 / 2 := by
    rw [hlamd, div_le_iff₀ hL0]; linarith only [hl2', hL1']
  have hlam0 : 0 < lam := by linarith only [hlam1]
  -- the reduction
  obtain ⟨-, hxv⟩ := f32_self h1 h2
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, -, hzw, hzx⟩ :=
    lq32_red_word (ExecFloat.Binary.toNatBits x) h1 h2
  rw [← hxv] at hzx
  unfold lm32FastM
  simp only []
  rw [hzw]
  have hoff : wOff32 = 1060339712 := rfl
  obtain ⟨fZ, vZ⟩ := f32_word (a := zw) (by omega) (by omega)
  obtain ⟨hzlo, hzhi⟩ := lp32_zrange (zw := zw) (by omega) (by omega)
  set z := wordAbs32 zw with hzd
  rw [← vZ] at hzlo hzhi
  -- `k`
  obtain ⟨hkf, hkv0⟩ := lm32KfM_spec m hkk hq3
  set k : ℤ := (q : ℤ) - 128 with hkd
  set kf := lm32KfM m ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 23)
  have hkv : val kf = k := by rw [hkv0, hkd]; push_cast; ring
  have hkb : |(k : ℝ)| ≤ 128 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 128 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  obtain ⟨fkc, vkc0, ekc⟩ := kcM m hkf fCH hkv vCH hkb hlam0 hlam2 hI.base
  set kc := ExecFloat.Binary.mul kf (d32 P.wCH) m
  -- `f`
  obtain ⟨f0, v0, hF24⟩ := lp32_f fZ (by linarith only [hzlo]) (by linarith only [hzhi])
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  push_cast at v1
  have hF := subM_step m fZ f1 (by rw [v1, abs_le]; constructor <;> linarith only [hzlo, hzhi])
  rw [v1, ← v0] at hF
  obtain ⟨fF, -, vF⟩ := hF
  replace vF := (vF (onGrid_val f0)).trans v0
  change Fin32 (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits zw) (d32 wOne32) m) at fF
  change val (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits zw) (d32 wOne32) m) = _ at vF
  set f := ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits zw) (d32 wOne32) m
  have hfr : -(153 / 512) ≤ val f ∧ val f ≤ 103 / 256 :=
    ⟨by rw [vF]; linarith only [hzlo], by rw [vF]; linarith only [hzhi]⟩
  have hf41 : |val f| ≤ 41 / 100 := abs_le.2 ⟨by linarith only [hfr.1], by linarith only [hfr.2]⟩
  have hfb : |val f| ≤ 1 / 2 := by linarith only [hf41]
  -- `P(f)`
  obtain ⟨fp, ep, bp⟩ := hornM_spec m fF hfb P.cs cs hI.ne hdec.2
  set p := lp32HornM m f P.cs
  have hφ0 : (0 : ℝ) ≤ φ := by exact_mod_cast hI.phi0
  have hφb : (φ : ℝ) + 1 / 2 ^ 21 ≤ 1 / 10 ∧ (107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 19 : ℝ) ≤
      2 ^ (N : ℤ) / 2 ^ 24 := by
    have hb : ((107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 19 : ℚ) : ℝ) ≤ ((2 ^ N / 2 ^ 24 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hb
    push_cast at hb
    rw [zpow_natCast]
    have h20 : (2 : ℝ) ^ N ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hI.hN
    exact ⟨by linarith only [hb, h20, hφ0], hb⟩
  have happ := lp32Approx hL1' hL2' hφ0 (by linarith only [hφb.1])
    (cs := cs.map (fun q : ℚ => (q : ℝ))) hI.poly (w := val f) hfr
  set ρ : ℝ := φ + 1 / 2 ^ 21
  set g := Real.log (1 + val f) / L with hgd
  -- `log_b x`
  have hz0 : (0 : ℝ) < z := by rw [← vZ]; linarith only [hzlo]
  have hY : Real.log (val x) / L = k * lam + g := by
    rw [← hzx, hgd, hlamd, vF, vZ, add_sub_cancel, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)),
      Real.log_zpow]
    ring
  set Y := Real.log (val x) / L
  -- the result
  have hX : |val f * val p + val kc| ≤ 4096 := by
    have hpb : |val p| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (val p) (hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f))
      linarith only [this, ep, bp]
    have h1 : |val f * val p| ≤ 2 := by
      rw [abs_mul]; have := mul_le_mul hfb hpb (abs_nonneg _) (by norm_num); linarith only [this]
    have h3 : |(k : ℝ) * lam| ≤ 192 := by
      rw [abs_mul, abs_of_pos hlam0]
      have := mul_le_mul hkb hlam2 hlam0.le (by norm_num); linarith only [this]
    have h4 : |(k : ℝ)| * lam = |(k : ℝ) * lam| := by rw [abs_mul, abs_of_pos hlam0]
    rw [h4] at ekc
    have h5 := abs_sub_abs_le_abs_sub (val kc) (k * lam)
    have h6 := abs_add_le (val f * val p) (val kc)
    have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 := by norm_num
    linarith only [h1, h3, h5, h6, ekc, hη]
  obtain ⟨fy, ey, xy⟩ := fmaM_step m fF fp fkc hX
  refine ⟨fy, ?_⟩
  set y := val (ExecFloat.Binary.fma f p kc m)
  have hρ0 : 0 ≤ ρ := by positivity
  suffices h : |y - Y| ≤ (107 / 100 * ρ + 1 / 2 ^ 19) * |Y| by
    have hu := ulp_ge Y
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
    have h3 := mul_le_mul_of_nonneg_right hφb.2 (abs_nonneg Y)
    have h4 := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 ^ (N : ℤ))
    linarith only [h, h3, h4]
  by_cases hk0 : k = 0
  · have hkc0 := vkc0 hk0
    have hYg : Y = g := by rw [hY, hk0, Int.cast_zero, zero_mul, zero_add]
    rw [hYg]
    rw [hkc0, add_zero] at ey xy
    by_cases hz1 : val (ExecFloat.Binary.ofNatBits zw : Binary32) = 1
    · have hf0 : val f = 0 := by rw [vF, hz1, sub_self]
      have hg0 : g = 0 := by rw [hgd, hf0]; simp
      rw [hf0, zero_mul] at xy
      rw [hg0, show y = 0 from xy onGrid_zero, sub_zero, abs_zero, mul_zero]
    · have hf24 := hF24 hz1
      rw [← vF] at hf24
      have hlg := lp32_log_ge hfr.1 hfr.2
      have hg : 7 / 10 * |val f| ≤ |g| := by
        rw [hgd, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
        have := mul_le_mul_of_nonneg_left hL2' (by positivity : (0 : ℝ) ≤ 7 / 10 * |val f|)
        linarith only [hlg, this]
      exact zero_realM hf24 hg ep happ hρ0 hφb.1 ey
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have hlz := lp32_abs_log_le hzlo hzhi
    have hgl : |g| ≤ 5131 / 10000 * lam := by
      rw [hgd, hlamd, vF, add_sub_cancel, abs_div, abs_of_pos hL0, ← mul_div_assoc,
        div_le_div_iff_of_pos_right hL0]
      linarith only [hlz, hl2]
    exact k_realM (le_mul_of_one_le_left hlam0.le hk1) hlam1 hgl hY
      (by rw [abs_mul, abs_of_pos hlam0]) hf41 ep happ hρ0 hφb.1 ekc ey

/-! ## The whole function -/

private theorem cond_words {x : Binary32}
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show wMinN32.toNat = 2 ^ 23 from rfl, show wNormW32.toNat = 0x7f000000 from rfl] at h
  omega

private theorem words_pos {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) : Fin32 x ∧ 0 < val x := by
  obtain ⟨hf, hv⟩ := f32_self h1 h2
  refine ⟨hf, ?_⟩
  rw [hv, wordAbs32]
  exact mul_pos (by positivity) (zpow_pos (by norm_num) _)

/-- **Within `2^N` ulp of `log_b x` in the mode `m`**, around a program `g` faithful in `m`. -/
theorem lm32AnyFn_specM (m : IR.Mode) {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : LP32Inst b2 P ch cs φ N) (hb : 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 19 ≤ 2 ^ N / 2 ^ 24) {g : Fn1}
    (hs : ∀ x : Binary32, Fin32 x → 0 < val x → Fin32 (g.runM m x) ∧
      |val (g.runM m x) - Real.log (val x) / baseL b2| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / baseL b2))
    (he : Log2SpecEnds32 (g.runM m)) (name : String) :
    (∀ x : Binary32, Fin32 x → 0 < val x → Fin32 ((lm32AnyFn P g name).runM m x) ∧
      |val ((lm32AnyFn P g name).runM m x) - Real.log (val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (val x) / baseL b2)) ∧
      Log2SpecEnds32 ((lm32AnyFn P g name).runM m) := by
  rw [show (lm32AnyFn P g name).runM m = lm32FM m P (g.runM m) from
    funext (lm32AnyFn_runM m P g name)]
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ 0 < val x) → lm32FM m P (g.runM m) x = g.runM m x := by
    intro x hx
    unfold lm32FM
    rw [ite_eq_right_iff.2 (fun h => absurd (words_pos (cond_words h).1 (cond_words h).2) hx)]
  obtain ⟨hz, hneg, hnan, hinf, hninf⟩ := he
  refine ⟨fun x hx hpos => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold lm32FM
    split_ifs with hc h1
    · obtain ⟨f, v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      have v1 := (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
      have e : val x = 1 := by
        have hw := congrArg BitVec.toNat h1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt x)] at hw
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hw]
        simpa using v1
      refine ⟨f, ?_⟩
      rw [e, Real.log_one, zero_div, show val (d32 0) = 0 by rw [v]; norm_num, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0))
    · exact fastM_spec m hI hb (cond_words hc).1 (cond_words hc).2
    · obtain ⟨hf, hb⟩ := hs x hx hpos
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans
        (ulp_ge (Real.log (val x) / baseL b2))
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) hu
  · rw [hslow x (fun hc => by linarith only [hc.2, h])]; exact hz x hx h
  · rw [hslow x (fun hc => by linarith only [hc.2, h])]; exact hneg x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- **`log2f_pN` in the mode `m`**. -/
theorem lm32AnyFn_log2 (m : IR.Mode) {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : LP32Inst true P ch cs φ N) (hb : 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 19 ≤ 2 ^ N / 2 ^ 24) {g : Fn1}
    (hs : Log2Spec32 (g.runM m) 0) (name : String) : Log2Spec32 ((lm32AnyFn P g name).runM m) N := by
  have e : ∀ v : ℝ, Real.log v / baseL true = Real.logb 2 v := fun v => by
    rw [baseL_true]; rfl
  obtain ⟨h1, h2⟩ := lm32AnyFn_specM m hI hb (g := g) (fun x hx hp => by rw [e]; exact hs.1 x hx hp) hs.2 name
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log2
