/-
The kernel of `log1pmx` for `1/32 ≤ |x| ≤ 2^64`, `x > -1`, in the directed modes, with FMA:

    h + l ≈ log(1 + x)          the kernel of `mathri_log1p_pN` in the caller's mode (`Mathri.Log1p.AnyMode.lpFn`)
    D = h - x,  e ≈ its error   Fast2Sum, the operand that is larger in magnitude first
    D + (e + l)                 ended by `Mathri.F64.fixDD`

`|log(1 + x)| ≤ 70·|log(1 + x) - x|` and `|log(1 + x) - x| ≥ 2^-11.1` there, and `h + l` is within
`5.6·2^-53·v²`, `|v| ≤ 23/4000`, which leaves less than the `2^-54` of the result that the end allows (`farM_spec`).
-/
module

public import Mathri.Log1p.F64.AnyMode.Inst
public import Mathri.Special.Log1pmx.Spec
import Mathri.Log.F64.AnyMode.CrHL
import Mathri.Log1p.F64.AnyMode.Spec
import Mathri.Log1p.Real
import Mathri.F64.ModeDD
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Log1pmx.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log1p.AnyMode FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log1p.F64.AnyMode.Inst (args ok)
open Mathri.Log.F64.CR.FastData (P)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `h`. -/
noncomputable def farH (m : Mode) (x : Binary64) : Binary64 :=
  lcrH m (lcrS m P (lpU m x)) (lcrV m P (lpU m x))

/-- `l`. -/
noncomputable def farL (m : Mode) (x : Binary64) : Binary64 :=
  lcrL m P (lcrV m P (lpU m x)) (lcrS m P (lpU m x)) (lcrV m P (lpU m x)) (lpA (args false) m x)

/-- The error of `D = h - x`. -/
def farE (m : Mode) (x h D : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
    ExecFloat.Binary.sub h (ExecFloat.Binary.add D x m) m
  else ExecFloat.Binary.sub (ExecFloat.Binary.sub h D m) x m

/-- `D` and `e + l`, corrected. -/
noncomputable def farEnd (m : Mode) (x h l : Binary64) : Binary64 :=
  fixDD m (ExecFloat.Binary.sub h x m)
    (ExecFloat.Binary.add (farE m x h (ExecFloat.Binary.sub h x m)) l m)

/-- The kernel. -/
noncomputable def farM (m : Mode) (x : Binary64) : Binary64 := farEnd m x (farH m x) (farL m x)

/-! ## The program -/

/-- The end on `[l, h, x]`. -/
def farEndIR : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "\nD + e = h - x exactly, but for a rounding of e: Fast2Sum, |x| > |h| for x > 0 and |x| < |h| for x < 0.") <|
  .let_ "D" (.sub64 (v# 1) (v# 2))
  -- [D, l, h, x]
  (.let_ "e1" (.sub64 (v# 2) (.add64 (v# 0) (v# 3)))
  (.let_ "e2" (.sub64 (.sub64 (v# 3) (v# 1)) (v# 4))
  -- [e2, e1, D, l, h, x]
  (.let_ "e" (.ite (.ult (.bits64 (v# 5)) (.word 0x8000000000000000#64)) (v# 1) (v# 0))
  -- [e, e2, e1, D, l, h, x]
  (.let_ "D'" (v# 3) (.let_ "t" (.add64 (v# 1) (v# 5)) fixDDIR)))))

/-- `h` and `l` on `[x]`. -/
def farHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "u + c = 1 + x, and log(u + c) = log(u) + c/u up to 2^-100") <|
  .let_ "u" (.add64 (v# 0) (.f64 wOne64))
  -- [u, x]; [c1, u, x]; [c2, c1, u, x]
  (.let_ "c1" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne64)))
  (.let_ "c2" (.sub64 (.f64 wOne64) (.sub64 (v# 1) (v# 2)))
  (.let_ "c" (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.word 0x3ff0000000000000#64)) (v# 1) (v# 0))
  -- [c, c2, c1, u, x]; [d, c, c2, c1, u, x]
  (.let_ "d" (.div64 (v# 0) (v# 3))
  (.let_ "u'" (v# 4)
  (lfFrontIR P
    -- [lo, s, kf, v, iw, kk, uu, ix, u', d, …]
    (.let_ "a" (.add64 (v# 0) (v# 9))
    -- [a, lo, s, kf, v, …]
    (.note (.rem "\nh + l ~ log(1 + x) from s (table, exponent), a (low part), poly in v") <|
     .let_ "h" (.add64 (v# 2) (v# 4))
    -- [h, a, lo, s, kf, v, …]
    (.let_ "l0" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 5)) (v# 1))
    -- [l0, h, a, lo, s, kf, v, …]
    (.let_ "v2" (.mul64 (v# 6) (v# 6))
    -- [v2, l0, h, a, lo, s, kf, v, …]
    (.let_ "l" (.fma64 (v# 0)
        (.fma64 (v# 0)
          (.fma64 (v# 0) (.fma64 (v# 7) (.f64 P.p5) (.f64 P.p4)) (.fma64 (v# 7) (.f64 P.p3) (.f64 P.p2)))
          (.fma64 (v# 7) (.f64 P.p1) (.f64 P.p0)))
        (v# 1))
      (.tcons (v# 3) (.tcons (v# 0) .tnil)))))))))))))

/-- The kernel on `[x]`. -/
def farMIR : Exp [.f64] .f64 :=
  .note (.rem "|x| >= 1/32: h + l ~= log(1 + x), less x.") <|
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"]) farHLIR farEndIR

theorem farMIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    farMIR.evalM m pool (.cons x .nil) = farM m x := by
  unfold farMIR farHLIR farEndIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, lcrFront_evalM, fixDDIR_evalM, decide_eq_true_eq]
  rfl

/-! ## The size of the result -/

/-- **The cancellation** from `1/32` on. -/
theorem far_size {x : ℝ} (h1 : -1 < x) (hx : 1 / 32 ≤ |x|) :
    478 / 1000000 ≤ -log1pmxR x ∧ |Real.log (1 + x)| ≤ 70 * -log1pmxR x ∧
      (0 ≤ x → 0 ≤ Real.log (1 + x)) ∧ (x < 0 → Real.log (1 + x) < 0) := by
  unfold log1pmxR
  have hp : 0 < 1 + x := by linarith only [h1]
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    have hl : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [h0])
    have a := Mathri.Log1p.log1p_ser4 (x := 1 / 32) (by norm_num [abs_le])
    have a' := (abs_le.1 a).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)] at a'
    norm_num at a'
    have b := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0 : ℝ) < 33 / 32))
    rw [Real.log_div hp.ne' (by norm_num)] at b
    rw [abs_of_nonneg hl]
    exact ⟨by linarith only [a', b, hx], by linarith only [a', b, hx], fun _ => hl, fun h => absurd h (not_lt.2 h0)⟩
  · rw [abs_of_neg h0] at hx
    have hs := sum_le_hasSum (Finset.range 2) (fun i _ => by
      have : 0 ≤ -x := by linarith only [h0]
      positivity) (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by
        rw [abs_neg, abs_of_neg h0]; linarith only [h1]))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add] at hs
    norm_num at hs
    have hy : -x / 32 ≤ x ^ 2 := by nlinarith only [hx]
    have k := Real.log_le_sub_one_of_pos hp
    have hl : Real.log (1 + x) < 0 := by linarith only [k, h0]
    rw [abs_of_neg hl]
    exact ⟨by linarith only [hs, hy, hx], by linarith only [hs, hy, h0, hx], fun h => absurd h (not_le.2 h0), fun _ => hl⟩

/-! ## The error -/

/-- **From `1/32` on** in the directed modes: faithful. -/
theorem farM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x)
    (h1 : -1 < val x) (h2 : 1 / 32 ≤ |val x|) (h3 : |val x| ≤ 2 ^ 64) :
    Fin64 (farM m x) ∧ |val (farM m x) - log1pmxR (val x)| ≤ ulp (log1pmxR (val x)) := by
  have Fr : LCRFront 1 (lcrV m P (lpU m x)) (lcrS m P (lpU m x)) (lcrV m P (lpU m x))
      (Mathri.Log1p.AnyMode.lpA (args false) m x) (Real.log (1 + val x)) := by
    have k := lp_big m (ok false) fx h1 (le_trans (by norm_num) h2)
      (h3.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [div_one] at k
    exact k
  have hv := Fr.hv
  have hvM := Fr.hvM
  have hY := Fr.hY
  have ha := Fr.ha
  obtain ⟨fh, fl, rh, c1, c2⟩ := lcrHL_spec m Mathri.Log.F64.CR.FastData.poly Fr
  obtain ⟨s1, s2, s3, s4⟩ := far_size h1 h2
  change Fin64 (farH m x) at fh
  change Fin64 (farL m x) at fl
  change |val (farH m x) - (val (lcrS m P (lpU m x)) + val (lcrV m P (lpU m x)))| ≤ _ at rh
  change |val (farH m x) + val (farL m x) - _| ≤ _ at c1
  change |val (farL m x)| ≤ _ at c2
  change |val (lcrS m P (lpU m x)) + val (lcrV m P (lpU m x)) + val (lpA (args false) m x) +
    lfG 1 (val (lcrV m P (lpU m x))) - _| ≤ _ at hY
  unfold farM farEnd
  set h := farH m x
  set l := farL m x
  set φ := -log1pmxR (val x) with hφ
  set ℓ := Real.log (1 + val x) with hℓ
  have eF : φ = val x - ℓ := by rw [hφ]; unfold log1pmxR; ring
  have hv2 : val (lcrV m P (lpU m x)) * val (lcrV m P (lpU m x)) ≤ 330625 / 10 ^ 10 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hv hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  set t := val (lcrV m P (lpU m x)) * val (lcrV m P (lpU m x))
  have t0 : 0 ≤ t := mul_self_nonneg _
  set st := |val (lcrS m P (lpU m x)) + val (lcrV m P (lpU m x))| with hst
  have st0 : 0 ≤ st := abs_nonneg _
  push_cast at c1 c2
  norm_num at c1 c2
  -- `s + t` against the result
  have a1 := abs_sub_abs_le_abs_sub (val h + val l) ℓ
  have a2 := abs_sub_abs_le_abs_sub (val (lcrS m P (lpU m x)) + val (lcrV m P (lpU m x))) (val h)
  rw [abs_sub_comm] at a2
  rw [← hst] at a2
  have a3 := abs_sub_abs_le_abs_sub (val h) (-val l)
  rw [abs_neg, sub_neg_eq_add] at a3
  have e199 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 := by norm_num
  have hstφ : st ≤ 72 * φ := by
    linarith only [a1, a2, a3, rh, c1, c2, s1, s2, hv2, t0, st0, e199]
  have hlb : |val l| ≤ 18 / 10 ^ 6 + st / 2 ^ 20 := by linarith only [c2, hv2, st0]
  have hlφ : |val l| ≤ φ / 26 := by linarith only [hlb, hstφ, s1]
  have hhl : |val h + val l - ℓ| ≤ 183 / 10 ^ 6 / 2 ^ 53 + st / 2 ^ 69 := by linarith only [c1, hv2, st0]
  obtain ⟨b1, b2⟩ := abs_le.1 hhl
  obtain ⟨l1, l2⟩ := abs_le.1 hlφ
  -- `h - x`
  set δ := val h - val x with hδ
  have hδ1 : |δ + φ| ≤ φ / 25 := by
    rw [hδ, eF, abs_le]
    constructor <;> linarith only [b1, b2, l1, l2, hstφ, s1, eF]
  obtain ⟨d1, d2⟩ := abs_le.1 hδ1
  have hφ1 : φ ≤ 2 ^ 72 := by
    have k1 := abs_sub (val x) ℓ
    have k2 : |ℓ| ≤ 2 ^ 64 + 2 := by
      rcases le_or_gt 0 (val x) with h0 | h0
      · rw [abs_of_nonneg (s3 h0)]
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + val x by linarith only [h1])
        have := (abs_le.1 h3).2
        linarith only [‹ℓ ≤ 1 + val x - 1›, this]
      · have k3 := abs_add_le (val (lcrS m P (lpU m x))) (val (lcrV m P (lpU m x)))
        have k4 := Fr.hsb
        have k5 := Fr.htb
        have k6 : st ≤ 1101 := k3.trans (by
          refine (add_le_add k4 k5).trans (by norm_num))
        have k7 := abs_sub_abs_le_abs_sub ℓ (val h + val l)
        rw [abs_sub_comm] at k7
        have k8 := abs_add_le (val h) (val l)
        have k9 := abs_sub_abs_le_abs_sub (val h) (val (lcrS m P (lpU m x)) + val (lcrV m P (lpU m x)))
        rw [← hst] at k9
        linarith only [k6, k7, k8, k9, hhl, hlb, rh, e199, show (2000 : ℝ) ≤ 2 ^ 64 by norm_num]
    rw [eF]
    linarith only [le_abs_self (val x - ℓ), k1, k2, h3, show (2 : ℝ) ^ 72 = 256 * 2 ^ 64 by norm_num,
      show (1 : ℝ) ≤ 2 ^ 64 by norm_num]
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 100 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have p100 : (2 : ℝ) ^ 100 = 2 ^ 28 * 2 ^ 72 := by norm_num
  have p64 : (2 : ℝ) ^ 72 = 256 * 2 ^ 64 := by norm_num
  have hδb : |δ| ≤ 2 ^ 100 := by
    rw [abs_le]; constructor <;> linarith only [d1, d2, hφ1, s1, p100]
  obtain ⟨fD, vD⟩ := subM_spec m fh fx (big hδb)
  rw [← hδ] at vD
  have rD := lcr_rnd m δ
  rw [← vD, RndM] at rD
  set D := ExecFloat.Binary.sub h x m
  have hδa : |δ| ≤ 104 / 100 * φ := by rw [abs_le]; constructor <;> linarith only [d1, d2, s1]
  have hDδ : |val D - δ| ≤ φ / 2 ^ 51 := by linarith only [rD, hδa, e199, s1]
  obtain ⟨D1, D2⟩ := abs_le.1 hDδ
  -- its error
  have hxh : 2 ^ (-1000 : ℤ) ≤ |val x| := le_trans (by
    rw [show (1 : ℝ) / 32 = 2 ^ (-5 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h2
  have key : Fin64 (farE m x h D) ∧ |val (farE m x h D) - (δ - val D)| ≤ φ / 2 ^ 90 := by
    have last : ∀ {z : ℝ}, z = Model.roundAt fmt (δ - val D) m → |z - (δ - val D)| ≤ φ / 2 ^ 90 := by
      intro z hz
      have := lcr_rnd m (δ - val D)
      rw [← hz, RndM, abs_sub_comm δ] at this
      linarith only [this, hDδ, s1, show (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 120 by norm_num]
    have small : |δ - val D| ≤ 2 ^ 100 := by
      rw [abs_sub_comm]; linarith only [hDδ, hφ1, s1, p100]
    have xb := abs_le.1 h3
    unfold farE
    have sg := val_word_sign x fx
    have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
    rw [hw, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    split_ifs with c
    · have h0 := sg.1 c
      have ℓ0 := s3 h0
      have hb : |val h| ≤ |val x| := by
        rw [abs_of_nonneg h0, abs_le]
        rw [abs_of_nonneg h0] at h2
        constructor <;> linarith only [d1, d2, hδ, s1, ℓ0, eF, h2]
      have g := f2s_first_onGrid m (s := -val x) (t := val h) (onGrid_neg (onGrid_val fx)) (onGrid_val fh)
        (by rwa [abs_neg]) (by rwa [abs_neg])
      rw [show -val x + val h = δ by rw [hδ]; ring, ← vD] at g
      have g' : OnGrid (val D + val x) := by
        have := onGrid_neg g; rwa [show -(-val x - val D) = val D + val x by ring] at this
      obtain ⟨fa, va⟩ := addM_exact m fD fx (big (by
        rw [abs_le]; constructor <;> linarith only [D1, D2, d1, d2, hφ1, s1, xb.1, xb.2, p100, p64])) g'
      have e : val h - val (ExecFloat.Binary.add D x m) = δ - val D := by rw [va, hδ]; ring
      obtain ⟨fb, vb⟩ := subM_spec m fh fa (by rw [e]; exact big small)
      rw [e] at vb
      exact ⟨fb, last vb⟩
    · have h0 : val x < 0 := lt_of_le_of_ne (sg.2.1 (not_lt.1 c)) (fun h => by
        rw [h, abs_zero] at h2; norm_num at h2)
      have hb : |-val x| ≤ |val h| := by
        have : val h < val x := by linarith only [d2, hδ, s1]
        rw [abs_neg, abs_of_neg h0, abs_of_neg (this.trans h0)]; linarith only [this]
      have g := f2s_first_onGrid m (s := val h) (t := -val x) (onGrid_val fh) (onGrid_neg (onGrid_val fx)) hb
        (hxh.trans (by rwa [abs_neg] at hb))
      rw [← sub_eq_add_neg, ← hδ, ← vD] at g
      obtain ⟨fa, va⟩ := subM_exact m fh fD (big (by
        rw [show val h - val D = (δ - val D) + val x by rw [hδ]; ring]
        have := abs_add_le (δ - val D) (val x)
        have k : |δ - val D| ≤ 2 ^ 72 := by rw [abs_sub_comm]; linarith only [hDδ, hφ1, s1]
        linarith only [this, k, h3, p100, p64, show (1 : ℝ) ≤ 2 ^ 64 by norm_num])) g
      have e : val (ExecFloat.Binary.sub h D m) - val x = δ - val D := by rw [va, hδ]; ring
      obtain ⟨fb, vb⟩ := subM_spec m fa fx (by rw [e]; exact big small)
      rw [e] at vb
      exact ⟨fb, last vb⟩
  obtain ⟨fe, he⟩ := key
  set e := farE m x h D
  obtain ⟨e1, e2⟩ := abs_le.1 he
  -- the last sum
  have hel : |val e + val l| ≤ 18 / 10 ^ 6 + φ / 2 ^ 13 := by
    have := abs_add_le (val e) (val l)
    have k : |val e| ≤ φ / 2 ^ 50 := by rw [abs_le]; constructor <;> linarith only [e1, e2, D1, D2, s1]
    linarith only [this, k, hlb, hstφ, s1]
  obtain ⟨fs, vs⟩ := addM_spec m fe fl (big (by linarith only [hel, hφ1, p100, s1]))
  have rs := lcr_rnd m (val e + val l)
  rw [← vs, RndM] at rs
  set E := ExecFloat.Binary.add e l m
  have rs' : |val E - (val e + val l)| ≤ 18 / 10 ^ 6 / 2 ^ 52 + φ / 2 ^ 64 := by
    linarith only [rs, hel, s1, show (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 120 by norm_num]
  obtain ⟨r1, r2⟩ := abs_le.1 rs'
  obtain ⟨q1, q2⟩ := abs_le.1 hel
  have aφ : |log1pmxR (val x)| = φ := by rw [hφ]; exact abs_of_neg (by linarith only [s1, hφ])
  have aD : 9 / 10 * φ ≤ |val D| := by
    refine le_trans ?_ (neg_le_abs _); linarith only [D1, D2, d1, d2, s1]
  have aD2 : |val D| ≤ 2 ^ 100 := by rw [abs_le]; constructor <;> linarith only [D1, D2, d1, d2, hφ1, s1, p100]
  have tiny : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 20 := by
    rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine fixDD_faithful hm fD fs ?_ ?_ ?_ ?_ ?_
  · exact tiny.trans (by linarith only [aD, s1])
  · refine aD2.trans ?_
    rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine le_trans ?_ (div_le_div_of_nonneg_right aD (by norm_num))
    rw [abs_le]; constructor <;> linarith only [r1, r2, q1, q2, s1]
  · rw [aφ]; exact tiny.trans (by linarith only [s1])
  · rw [aφ, abs_le]
    have F : log1pmxR (val x) = ℓ - val x := rfl
    constructor <;> linarith only [r1, r2, e1, e2, b1, b2, hstφ, hδ, F, s1]

end Mathri.Special.Log1pmx.F64.AnyMode
