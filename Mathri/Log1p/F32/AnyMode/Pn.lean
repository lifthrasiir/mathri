/-
The fast path of `log1pf_p16` with FMA (`Mathri.Log1p.l1p32Fn`), for `log1pf` and `log2p1f`, and times `1/ln 10` for
`log10p1f`, in any rounding mode `m`, on `0 < |x| < 2^126`: every operation errs by at most twice what it does in
round-to-nearest, for which the bound of a polynomial of degree 2 has room. So the program needs no guard:

* `u = 1 + x`, `f` and the last two operations are rounded in `m`; `k` is exact, and `t = s - 1` up to `k = 24`;
* at `k = 0`, `f = x`; elsewhere `f` is within `2^-22` of `(1 + x)·2^-k - 1`, little against `|log(1 + x)| ≥ 0.33`.

The instances need `1.07·(φ + 2^-21) + 2^-17 ≤ 2^N·2^-24`. `fast1pM_spec`: the kernel; `l1p32Fn_log1pM` and
`l2p1_32Fn_specM`: the programs; `log10p1f`'s is in `Mathri.Log10p1.F32.AnyMode.Pn`.
-/
module

public import Mathri.Log1p.F32.PnSpec
public import Mathri.Log2p1.F32.PnSpec
public import Mathri.Log1p.F32.AnyMode.Cvt
public import Mathri.Log1p.F32.AnyMode.Red
public import Mathri.Log2.F32.AnyMode.Pn
import Mathri.Log1p.F32.PnCore
import Mathri.F32.ModeErr
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (LP32Words baseL d32 wOne32 wAdd32 w128f hornR baseL_bounds lp32HornM wOff32)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The fast path in the mode `m`. -/
def fast1pM (m : IR.Mode) (P : LP32Words) (x : Binary32) : Binary32 :=
  let t := ExecFloat.Binary.sub (sM m x) (d32 wOne32) m
  let kc := ExecFloat.Binary.mul (kf1M m (kkM m x)) (d32 P.wCH) m
  let f := ExecFloat.Binary.fma x (sM m x) t m
  ExecFloat.Binary.fma f (lp32HornM m f P.cs) kc m

theorem l1p32FastIR_evalM (m : IR.Mode) (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (l1p32FastIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = fast1pM m P x := by
  unfold l1p32FastIR l1p32RedIR
  simp only [Exp.evalM, Env.get, Log2.lp32HornIR_evalM]
  rfl

theorem l1p32TIR_evalM (m : IR.Mode) (w : Bool) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (l1p32TIR w).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = decide (l1p32T w x = 1#32) := by
  unfold l1p32TIR l1p32T
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte, l1p32TestIR, l1p32Test, Exp.evalM, Env.get, decide_eq_true_eq]
  · simp only [↓reduceIte, l1p32WTestIR, l1p32WTest, Exp.evalM, Env.get, decide_eq_true_eq]

/-- **The programs in the mode `m` are the models.** -/
theorem l1p32Fn_runM (m : IR.Mode) (P : LP32Words) (g : Fn1) (name : String) :
    (l1p32Fn P g.body name).runM m = l1p32F true (fast1pM m P) (g.runM m) := by
  funext x
  have h1 := l1p32FastIR_evalM m P x .nil
  unfold l1p32Fn Fn1.runM l1p32F
  simp only [Exp.evalM, l1p32TIR_evalM, decide_eq_true_eq, h1]

/-! ## The bound on real numbers -/

/-- **`k = 0`.** -/
private theorem tiny_realM {f P Ph g y ρ : ℝ} (hg : 7 / 10 * |f| ≤ |g|)
    (hP : |Ph - P| ≤ 1 / 2 ^ 20) (happ : |f * P - g| ≤ ρ * |g|) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 10)
    (hy : |y - f * Ph| ≤ 2 / 2 ^ 24 * |f * Ph| + 2 * (1 / 2 ^ 150)) :
    |y - g| ≤ (107 / 100 * ρ + 1 / 2 ^ 19) * |g| + 2 * (1 / 2 ^ 150) := by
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
  linarith only [a1, a2, a3, hy, e1, happ, hg, hρg, h5, hg0]

/-- A relative bound with room for an ulp, in ulps. -/
private theorem ulpM {N : ℕ} {c y Y : ℝ} (hc : 0 ≤ c) (hb : c + 1 / 2 ^ 24 ≤ 2 ^ (N : ℤ) / 2 ^ 24)
    (h : |y - Y| ≤ c * |Y| + 2 * (1 / 2 ^ 150)) : |y - Y| ≤ 2 ^ (N : ℤ) * ulp Y := by
  obtain ⟨e, he, hu, -⟩ := ulp_spec Y
  have hu1 := ulp_ge Y
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu1
  have hu2 : (2 : ℝ) ^ (-149 : ℤ) ≤ ulp Y := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) he
  have hu0 : 0 ≤ ulp Y := le_trans (by positivity) hu2
  rw [show 2 * ((1 : ℝ) / 2 ^ 150) = 2 ^ (-149 : ℤ) by norm_num] at h
  have h1 := mul_le_mul_of_nonneg_left hu1 hc
  have h2 := mul_le_mul_of_nonneg_right hb hu0
  generalize (2 : ℝ) ^ (N : ℤ) = T at *
  generalize (2 : ℝ) ^ (-149 : ℤ) = t at *
  linarith only [h, h1, h2, hu2]

set_option maxHeartbeats 1000000 in
/-- **The fast path in the mode `m`**: within `2^N` ulp of `log_b(1 + x)` on `0 < |x| < 2^126`. -/
theorem fast1pM_spec (m : IR.Mode) {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) (hb : 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 17 ≤ 2 ^ N / 2 ^ 24) {x : Binary32}
    (hx : Fin32 x) (hhi : |val x| < 2 ^ 126) (h1 : -1 < val x) :
    Fin32 (fast1pM m P x) ∧ |val (fast1pM m P x) - Real.log (1 + val x) / baseL b2| ≤
      2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fCH, vCH⟩ := F32.of_decodes hdec.1
  obtain ⟨hφ0, hφ1, -⟩ := l1p32_phi hI
  have hφb : (107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 17 : ℝ) ≤ 2 ^ (N : ℤ) / 2 ^ 24 := by
    have hb : ((107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 17 : ℚ) : ℝ) ≤ ((2 ^ N / 2 ^ 24 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hb
    push_cast at hb
    rw [zpow_natCast]; exact hb
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  set L := baseL b2
  have hL0 : 0 < L := by linarith only [hL1']
  set lam := Real.log 2 / L with hlamd
  have hlam1 : 69 / 100 ≤ lam := by
    rw [hlamd, le_div_iff₀ hL0]; linarith only [Real.log_two_gt_d9, hL2']
  have hlam2 : lam ≤ 3 / 2 := by
    rw [hlamd, div_le_iff₀ hL0]; linarith only [Real.log_two_lt_d9, hL1']
  have hlam0 : 0 < lam := by linarith only [hlam1]
  obtain ⟨q, hkk, hq1, hq2, fS, vS, hM1, hM2⟩ := redM m hx hhi h1
  obtain ⟨hkf, hkv⟩ := kf1M_spec m hkk (by omega)
  obtain ⟨fF, eF, hF0⟩ := fM_spec m hx hq1 hq2 fS vS hM1 hM2
  unfold fast1pM
  simp only []
  have hM : 1 + val x = (1 + val x) * 2 ^ ((128 : ℤ) - q) * 2 ^ ((q : ℤ) - 128) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  set M := (1 + val x) * 2 ^ ((128 : ℤ) - q)
  set k : ℤ := (q : ℤ) - 128 with hkd
  have hkb : |(k : ℝ)| ≤ 128 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 128 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  obtain ⟨fkc, vkc0, ekc⟩ := Log2.kcM m hkf fCH hkv vCH hkb hlam0 hlam2 hI.base
  set kc := ExecFloat.Binary.mul (kf1M m (kkM m x)) (d32 P.wCH) m
  set f := ExecFloat.Binary.fma x (sM m x) (ExecFloat.Binary.sub (sM m x) (d32 wOne32) m) m
  have hfM := abs_le.1 eF
  have hfr : val f ∈ Set.Icc (-(153 / 512) - 1 / 2 ^ 20 : ℝ) (103 / 256 + 1 / 2 ^ 20) :=
    ⟨by linarith only [hfM.1, hM1], by linarith only [hfM.2, hM2]⟩
  have hfb : |val f| ≤ 41 / 100 := by
    rw [abs_le]; constructor <;> linarith only [hfM.1, hfM.2, hM1, hM2]
  obtain ⟨fp, ep, bp⟩ := Log2.hornM_spec m fF (by linarith only [hfb]) P.cs cs hI.ne hdec.2
  set p := lp32HornM m f P.cs
  have happ := l1p32Approx hL1' hL2' hφ0 (by linarith only [hφ1])
    (cs := cs.map (fun q : ℚ => (q : ℝ))) hI.poly (w := val f) hfr
  set ρ : ℝ := φ + 1 / 2 ^ 21
  have hρ0 : 0 ≤ ρ := by positivity
  have hkla : |(k : ℝ) * lam| = |(k : ℝ)| * lam := by rw [abs_mul, abs_of_pos hlam0]
  have hkl : |(k : ℝ)| * lam ≤ 192 := by
    have := mul_le_mul hkb hlam2 hlam0.le (by norm_num); linarith only [this]
  have hX : |val f * val p + val kc| ≤ 4096 := by
    have hpb : |val p| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (val p) (hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f))
      linarith only [this, ep, bp]
    have h1 : |val f * val p| ≤ 2 := by
      rw [abs_mul]; have := mul_le_mul hfb hpb (abs_nonneg _) (by norm_num); linarith only [this]
    have h2 := abs_sub_abs_le_abs_sub (val kc) (k * lam)
    rw [hkla] at h2
    have h3 := abs_add_le (val f * val p) (val kc)
    have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 := by norm_num
    linarith only [h1, h2, h3, ekc, hkl, hη]
  obtain ⟨fy, ey, -⟩ := fmaM_step m fF fp fkc hX
  refine ⟨fy, ?_⟩
  set y := ExecFloat.Binary.fma f p kc m
  have hg : 7 / 10 * |val f| ≤ |Real.log (1 + val f) / L| := by
    rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL2' (by positivity : (0 : ℝ) ≤ 7 / 10 * |val f|)
    have hlg := l1p32_log_ge (w := val f) (by linarith only [hfr.1]) (by linarith only [hfr.2])
    linarith only [hlg, this]
  by_cases hk0 : k = 0
  · rw [vkc0 hk0, add_zero] at ey
    have h := tiny_realM hg ep happ hρ0 hφ1 ey
    rw [hF0 (by omega)] at h
    exact ulpM (by positivity) (by linarith only [hφb]) h
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have hK : lam ≤ |(k : ℝ)| * lam := le_mul_of_one_le_left hlam0.le hk1
    have hlz := l1p32_abs_log_le (z := 1 + val f) (by linarith only [hfr.1]) (by linarith only [hfr.2])
    have hgl : |Real.log (1 + val f) / L| ≤ 5131 / 10000 * lam := by
      rw [abs_div, abs_of_pos hL0, hlamd, ← mul_div_assoc, div_le_div_iff_of_pos_right hL0]
      exact hlz
    have h := Log2.k_realM hK hlam1 hgl rfl hkla hfb ep happ hρ0 hφ1 ekc ey
    have hM0 : 0 < M := by linarith only [hM1]
    have hY : Real.log (1 + val x) / L = k * lam + Real.log M / L := by
      rw [hM, Real.log_mul hM0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow, hlamd]
      ring
    have hlM := l1p32_abs_log_le (z := M) (by linarith only [hM1]) (by linarith only [hM2])
    have hgM : |Real.log M / L| ≤ 5131 / 10000 * lam := by
      rw [abs_div, abs_of_pos hL0, hlamd, ← mul_div_assoc, div_le_div_iff_of_pos_right hL0]
      exact hlM
    have hYb : 4869 / 10000 * (69 / 100) ≤ |Real.log (1 + val x) / L| := by
      rw [hY]
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * lam) (-(Real.log M / L))
      rw [abs_neg, sub_neg_eq_add, hkla] at this
      linarith only [this, hK, hgM, hlam1]
    have hlip := l1p32_log_lip (a := 1 + val f) (b := M)
      (by linarith only [hfM.1, hM1]) (by linarith only [hM1])
    rw [show 1 + val f - M = val f - (M - 1) by ring] at hlip
    have hd : |(k * lam + Real.log (1 + val f) / L) - Real.log (1 + val x) / L| ≤ 1 / 2 ^ 20 := by
      rw [hY, show k * lam + Real.log (1 + val f) / L - (k * lam + Real.log M / L) =
        (Real.log (1 + val f) - Real.log M) / L by ring, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      linarith only [hlip, eF, hL1']
    set Y := Real.log (1 + val x) / L
    set Y' := k * lam + Real.log (1 + val f) / L
    have hY0 := abs_nonneg Y
    have a1 := abs_sub_le (val y) Y' Y
    have a2 := abs_sub_abs_le_abs_sub Y' Y
    have a3 : ρ * |Y'| ≤ ρ * |Y| + 1 / 10 * (1 / 2 ^ 20) := by
      have h3 := mul_le_mul_of_nonneg_left (show |Y'| ≤ |Y| + 1 / 2 ^ 20 by linarith only [a2, hd]) hρ0
      have h4 := mul_le_mul_of_nonneg_right hφ1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 20)
      linarith only [h3, h4]
    refine ulpM (c := 107 / 100 * ρ + 3 / 2 ^ 19) (by positivity) (by linarith only [hφb]) ?_
    rw [show (107 / 100 * ρ + 1 / 2 ^ 19) * |Y'| = 107 / 100 * (ρ * |Y'|) + 1 / 2 ^ 19 * |Y'| by ring] at h
    rw [show (107 / 100 * ρ + 3 / 2 ^ 19) * |Y| = 107 / 100 * (ρ * |Y|) + 3 / 2 ^ 19 * |Y| by ring]
    have hη : (0 : ℝ) ≤ 1 / 2 ^ 150 := by positivity
    linarith only [h, a1, a2, a3, hd, hYb, hη]

/-! ## The programs -/

/-- **`log1pf_pN` with FMA in the mode `m`**, around an `f0` faithful in it. -/
theorem l1p32Fn_log1pM (m : IR.Mode) {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst false P ch cs φ N) (hb : 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 17 ≤ 2 ^ N / 2 ^ 24)
    {f0 : Fn1} (hs : Log1pSpec32 (f0.runM m) 0) (name : String) :
    Log1pSpec32 ((l1p32Fn P f0.body name).runM m) N := by
  rw [l1p32Fn_runM]
  refine l1p32F_spec (fun x hx hd h1 => ?_) hs
  have := fast1pM_spec m hI hb hx hd.2 h1
  rwa [Log2.baseL_false, div_one] at this

/-- **`log2p1f_pN` with FMA in the mode `m`.** -/
theorem l2p1_32Fn_specM (m : IR.Mode) {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst true P ch cs φ N) (hb : 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 17 ≤ 2 ^ N / 2 ^ 24)
    {f0 : Fn1} (hs : Log2p1.Log2p1Spec32 (f0.runM m) 0) (name : String) :
    Log2p1.Log2p1Spec32 ((l1p32Fn P f0.body name).runM m) N := by
  rw [l1p32Fn_runM]
  refine Log2p1.l2p1_32F_spec (fun x hx hd h1 => ?_) hs
  have := fast1pM_spec m hI hb hx hd.2 h1
  rwa [show Real.log (1 + val x) / baseL true = Log2p1.log2p1R (val x) by
    rw [Log2.baseL_true, Log2p1.log2p1R, Real.logb]] at this

end Mathri.Log1p
