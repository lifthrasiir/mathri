/-
The `cr` fast paths of the binary64 `log`, `log2` and `log10` in the caller's mode
(`Mathri.Log.lcrFn`) give NaN or the result rounded in the mode, on every finite `x`
(`lcrF_spec`). The front in the mode `m` has the values of the round-to-nearest one
(`Mathri.Log.lfRed_spec`), but for the rounded `lo` and, in base 2 and 10, `t` and `a`.
-/
module

public import Mathri.Log.F64.AnyMode.CrKer
public import Mathri.Log.F64.CR.FastKer
import Mathri.Log.F64.CR.FastSpec
public import Mathri.F64.Directed
import Mathri.Log2.F64.P1.Spec
import Mathri.Log2.F64.Red
import Mathri.F64.ModeOut
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The front in the mode `m` against the round-to-nearest one. -/
theorem lcr_vals (m : Mode) {P : LFWords} {L : ℝ} {x : Binary64} {k : ℤ} {r : ℝ}
    (h : LFRed P L x k r) :
    Fin64 (lcrV m P x) ∧ val (lcrV m P x) = val (lfV P x) ∧
      Fin64 (lcrS m P x) ∧ val (lcrS m P x) = val (lfS P x) ∧
      Fin64 (lcrLo m P x) ∧
      |val (lcrLo m P x) - val (lfLo P x)| ≤ |val (lfS P x)| / 2 ^ 80 + 1 / 2 ^ 197 := by
  have big : ∀ {y : ℝ}, |y| ≤ 2 ^ 13 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fm1, vm1⟩ := of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
  push_cast at vm1
  have hzr : val (lfZ x) * val (l64Tab P.R (lfI x)) + val (d64 wMOne64) = val (lfV P x) := by
    rw [h.vz, h.vR, vm1, h.hX]; ring
  have hv := h.hv
  obtain ⟨fv, vv⟩ := fmaM_val m h.fz h.fR fm1 (by
    rw [hzr]; exact big (hv.trans (by norm_num)))
  rw [hzr, roundAtM_of_onGrid m (onGrid_val h.fv)] at vv
  have hk1 := h.hk1
  have hk2 := h.hk2
  have hkk := h.hk
  obtain ⟨fk, vk⟩ := cvt64M_small m (a := lfK x) (by omega)
  have vk' : val (cvt64M m (lfK x)) = (k : ℝ) + 1024 := by
    rw [vk]; exact_mod_cast h.hk
  obtain ⟨ch, cl, lh, ll, fCH, vCH, fCL, vCL, fLh, vLh, fLl, vLl, -,
    hch0, hch1, hcl, hll, hS, hLo⟩ :=
    h.parts
  have eS : val (cvt64M m (lfK x)) * val (d64 P.wCH) + val (l64Tab P.Lh (lfI x)) =
      val (lfS P x) := by rw [vk', vCH, vLh, hS]
  have hsb := h.hsb
  obtain ⟨fs, vs⟩ := fmaM_val m fk fCH fLh (by
    rw [eS]; exact big (hsb.trans (by norm_num)))
  rw [eS, roundAtM_of_onGrid m (onGrid_val h.fs)] at vs
  set X := ((k : ℝ) + 1024) * cl + ll with hXd
  have eLo : val (cvt64M m (lfK x)) * val (d64 P.wCL) + val (l64Tab P.Ll (lfI x)) = X := by
    rw [vk', vCL, vLl]
  have hK : |(k : ℝ)| ≤ 1024 := by
    rw [abs_le]; constructor
    · exact_mod_cast (show -1024 ≤ k by omega)
    · exact_mod_cast hk2
  have hX : |X| ≤ 1 / 2 ^ 30 := by
    have e : X = k * cl + (ll + 1024 * cl) := by rw [hXd]; ring
    rw [e]
    have := abs_add_le ((k : ℝ) * cl) (ll + 1024 * cl)
    rw [abs_mul] at this
    have := mul_le_mul hK hcl (abs_nonneg _) (by norm_num)
    linarith only [‹|(k : ℝ) * cl + (ll + 1024 * cl)| ≤ |(k : ℝ)| * |cl| + |ll + 1024 * cl|›, this,
      hll]
  obtain ⟨fl, vl⟩ := fmaM_val m fk fCL fLl (by
    rw [eLo]; exact big (hX.trans (by norm_num)))
  rw [eLo] at vl
  refine ⟨fv, vv, fs, vs, fl, ?_⟩
  have hlo : |val (lfLo P x)| ≤ |val (lfS P x)| / 2 ^ 30 := by
    rcases h.hs with ⟨s0, l0, -⟩ | ⟨-, l1, -⟩
    · rw [s0, l0]; simp
    · exact l1
  have r1 : |val (lfLo P x) - X| ≤ |X| / 2 ^ 53 + 1 / 2 ^ 200 := by rw [hLo]; exact rn_err _
  have r2 := lcr_rnd m X
  rw [← vl] at r2
  have hXlo : |X| ≤ |val (lfLo P x)| + |X| / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub X (val (lfLo P x))
    rw [abs_sub_comm] at this
    linarith only [this, r1]
  have := abs_sub_le (val (lcrLo m P x)) X (val (lfLo P x))
  rw [abs_sub_comm X] at this
  have r2' : |val (lcrLo m P x) - X| ≤ |X| / 2 ^ 52 + 1 / 2 ^ 199 := r2
  have hs0 := abs_nonneg (val (lfS P x))
  linarith only [this, r1, r2', hXlo, hlo, hs0]

/-- The sizes of `s`, `v` and `t` against `|s + t|`. -/
private theorem lcr_sizes {s v t : ℝ} (hv : |v| ≤ 23 / 4000) (hts : s = 0 ∨ |t| ≤ 3 / 4 * |s|)
    (h0 : s = 0 → 39 / 100 * |v| ≤ |t| + 1 / 2 ^ 200 ∧ 1 / 2 ^ 53 ≤ |v|)
    (h1 : s ≠ 0 → 32 / 10000 ≤ |s|) :
    1 / 2 ^ 60 ≤ |s + t| ∧ |s| ≤ 4 * |s + t| ∧ |v| ≤ 8 * |s + t| ∧ v * v ≤ |s + t| / 24 := by
  have v0 := abs_nonneg v
  have hvv : v * v = |v| * |v| := (abs_mul_abs_self v).symm
  rcases eq_or_ne s 0 with h | h
  · obtain ⟨a, b⟩ := h0 h
    rw [h, zero_add, abs_zero]
    have hv8 : |v| ≤ 3 * |t| := by linarith only [a, b]
    refine ⟨by linarith only [b, hv8], by positivity, by linarith only [hv8, abs_nonneg t], ?_⟩
    rw [hvv]
    have := mul_le_mul hv hv8 v0 (by norm_num)
    linarith only [this, abs_nonneg t]
  · have ht := hts.resolve_left h
    have hs := h1 h
    have hM : |s| / 4 ≤ |s + t| := by
      have := abs_sub_abs_le_abs_sub s (-t)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, ht]
    refine ⟨by linarith only [hM, hs], by linarith only [hM], by linarith only [hM, hs, hv], ?_⟩
    rw [hvv]
    have := mul_le_mul hv hv v0 (by norm_num)
    linarith only [this, hM, hs]

/-- The front in base `e`, `x ≠ 1`. -/
theorem lcrLn_front (m : Mode) {P : LFWords} (hP : LFAll P 1) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    LCRFront 1 (lcrV m P x) (lcrS m P x) (lcrV m P x) (lcrLo m P x) (Real.log (val x)) ∧
      |val (lcrS m P x) + val (lcrV m P x) + val (lcrLo m P x) + lfG 1 (val (lcrV m P x)) -
        Real.log (val x)| ≤ |val (lcrS m P x) + val (lcrV m P x)| / 2 ^ 70 ∧
      |val (lcrLo m P x)| ≤ |val (lcrS m P x) + val (lcrV m P x)| / 2 ^ 24 := by
  have F := lfLn_front hP hx hn h1
  obtain ⟨⟨_, _, _, _, _, _, hI⟩, -⟩ := hP
  obtain ⟨k, r, h⟩ := lfRed_spec hI hx hn
  obtain ⟨fv, vv, fs, vs, fl, hlo⟩ := lcr_vals m h
  have hv := F.hv
  have hs77 : val (lfS P x) ≠ 0 → 77 / 10000 ≤ |val (lfS P x)| := by
    intro h0
    rcases h.hs with ⟨s0, -⟩ | ⟨s1, -⟩
    · exact absurd s0 h0
    · rwa [mul_one] at s1
  have hts : val (lfS P x) = 0 ∨ |val (lfV P x)| ≤ 3 / 4 * |val (lfS P x)| := by
    rcases eq_or_ne (val (lfS P x)) 0 with h0 | h0
    · exact .inl h0
    · have := hs77 h0; exact .inr (by linarith only [this, hv])
  obtain ⟨m0, m1, -, m3⟩ := lcr_sizes hv hts (fun h0 => by
      refine ⟨by
        have := abs_nonneg (val (lfV P x))
        linarith only [this, show (0 : ℝ) ≤ 1 / 2 ^ 200 by positivity], ?_⟩
      have hM := F.hM0
      rcases h.hs with ⟨-, -, hk, hv0⟩ | ⟨s1, -⟩
      · refine hv0.resolve_left fun hz => h1 ?_
        have hl : Real.log (val x) = 0 := by rw [h.hlog, hk, hz]; simp
        exact Real.eq_one_of_pos_of_log_eq_zero (lt_of_lt_of_le (two_zpow_pos _) hn) hl
      · rw [h0, abs_zero, zero_mul] at s1; norm_num at s1)
    (fun h0 => le_trans (by norm_num) (hs77 h0))
  have hll : |val (lfLo P x)| ≤ |val (lfS P x)| / 2 ^ 30 := by
    rcases h.hs with ⟨s0, l0, -⟩ | ⟨-, l1, -⟩
    · rw [s0, l0]; simp
    · exact l1
  have hM0 := abs_nonneg (val (lfS P x) + val (lfV P x))
  have hlom : |val (lcrLo m P x)| ≤ |val (lfS P x) + val (lfV P x)| / 2 ^ 24 := by
    have := abs_sub_abs_le_abs_sub (val (lcrLo m P x)) (val (lfLo P x))
    linarith only [this, hlo, hll, m1, m0]
  have hY := F.hY
  push_cast at hY
  have key : |val (lcrS m P x) + val (lcrV m P x) + val (lcrLo m P x) + lfG 1 (val (lcrV m P x)) -
      Real.log (val x)| ≤ |val (lcrS m P x) + val (lcrV m P x)| / 2 ^ 70 := by
    rw [vs, vv]
    have e : val (lfS P x) + val (lfV P x) + val (lcrLo m P x) + lfG 1 (val (lfV P x)) -
        Real.log (val x) = (val (lfS P x) + val (lfV P x) + val (lfLo P x) +
          lfG 1 (val (lfV P x)) - Real.log (val x)) + (val (lcrLo m P x) - val (lfLo P x)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [hY, hlo, m0, m1, hM0]
  have keya : |val (lcrLo m P x)| ≤ |val (lcrS m P x) + val (lcrV m P x)| / 2 ^ 24 := by
    rw [vs, vv]; exact hlom
  refine ⟨?_, key, keya⟩
  refine ⟨fv, fs, fv, fl, by rw [vv]; exact hv, by rw [vs]; exact F.hsg, by rw [vs]; exact F.hsb,
    by rw [vv]; exact F.htb, ?_, by rw [vs, vv]; exact F.hM0, by rw [vs, vv]; exact m3,
    keya.trans (by linarith only [abs_nonneg (val (lcrS m P x) + val (lcrV m P x))]),
    key.trans (by linarith only [abs_nonneg (val (lcrS m P x) + val (lcrV m P x))])⟩
  rw [vs, vv]
  exact hts.imp_right fun h => h.trans (by linarith only [abs_nonneg (val (lfS P x))])

set_option maxRecDepth 8000 in
/-- The front in another base, `x ≠ 1`, and what `a` is made of: the exact error of `t` and `v·C0l + lo`. -/
theorem lcrLg_parts (m : Mode) {P : LFWords} {L : ℝ} (hP : LFAll P L) {x : Binary64}
    (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    LCRFront L (lcrV m P x) (lcrS m P x) (lcrT m false P (lcrV m P x))
      (lcrA m false P (lcrV m P x) (lcrLo m P x) (lcrT m false P (lcrV m P x)))
      (Real.log (val x) / L) ∧
      |val (lcrS m P x) + val (lcrT m false P (lcrV m P x)) +
        val (lcrA m false P (lcrV m P x) (lcrLo m P x) (lcrT m false P (lcrV m P x))) +
        lfG L (val (lcrV m P x)) - Real.log (val x) / L| ≤
          |val (lcrS m P x) + val (lcrT m false P (lcrV m P x))| / 2 ^ 70 ∧
      |val (lcrA m false P (lcrV m P x) (lcrLo m P x) (lcrT m false P (lcrV m P x)))| ≤
        |val (lcrS m P x) + val (lcrT m false P (lcrV m P x))| / 2 ^ 24 ∧
      Fin64 (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLo m P x) m) ∧
      |val (lcrV m P x) * val (d64 P.c0h) - val (lcrT m false P (lcrV m P x)) +
        val (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLo m P x) m)| ≤
          |val (lcrS m P x) + val (lcrT m false P (lcrV m P x))| / 2 ^ 25 ∧
      RndM (val (lcrA m false P (lcrV m P x) (lcrLo m P x) (lcrT m false P (lcrV m P x))))
        (val (lcrV m P x) * val (d64 P.c0h) - val (lcrT m false P (lcrV m P x)) +
          val (ExecFloat.Binary.fma (lcrV m P x) (d64 P.c0l) (lcrLo m P x) m))  ∧
      |val (lcrV m P x) * val (d64 P.c0h) - val (lcrT m false P (lcrV m P x))| ≤
        |val (lcrS m P x) + val (lcrT m false P (lcrV m P x))| / 2 ^ 45 := by
  obtain ⟨⟨_, _, _, _, c0h, c0l, hI⟩, -⟩ := hP
  obtain ⟨k, r, h⟩ := lfRed_spec hI hx hn
  obtain ⟨fv, vv, fs, vs, fl, hlo⟩ := lcr_vals m h
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, hcl, hc0, hc1⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨-, d3⟩, d4⟩ := hd
  obtain ⟨fc, vc⟩ := of_decodes d3
  obtain ⟨fcl, vcl⟩ := of_decodes d4
  have hv := h.hv
  simp only [lcrT, lcrA, Bool.false_eq_true, ↓reduceIte]
  set v := lcrV m P x with hvd
  set lo := lcrLo m P x with hlod
  rw [← vv] at hv
  have v0 : val v = 0 ∨ 1 / 2 ^ 60 ≤ |val v| := by rw [vv]; exact h.v0
  have hll : |val (lfLo P x)| ≤ |val (lfS P x)| / 2 ^ 30 := by
    rcases h.hs with ⟨s0, l0, -⟩ | ⟨-, l1, -⟩
    · rw [s0, l0]; simp
    · exact l1
  have hsb := h.hsb
  have hlom : |val lo| ≤ |val (lfS P x)| / 2 ^ 29 + 1 / 2 ^ 197 := by
    have := abs_sub_abs_le_abs_sub (val lo) (val (lfLo P x))
    have := abs_nonneg (val (lfS P x))
    linarith only [‹|val lo| - |val (lfLo P x)| ≤ |val lo - val (lfLo P x)|›, this, hlo, hll]
  -- `t`
  have v00 := abs_nonneg (val v)
  have hcv : |val (d64 P.c0h)| ≤ 3 / 2 := by
    rw [vc, abs_of_nonneg (by linarith only [hc0])]; exact hc1
  have b1 : |val v * val (d64 P.c0h)| ≤ |val v| * (3 / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcv v00
  have b1' : |val v * val (d64 P.c0h)| ≤ 1 := b1.trans (by linarith only [hv])
  obtain ⟨ft, rt⟩ := lcr_mul m fv fc (b1'.trans (by norm_num))
  set t := ExecFloat.Binary.mul v (d64 P.c0h) m with htd
  have bt := rt.abs_le b1'
  have htb : |val t| ≤ 1 := by
    have := (rt.abs_le b1).2; linarith only [this, hv]
  -- the error of the product, exact
  have hex := twoProdM' m fv fc (le_trans b1' (one_le_zpow₀ (by norm_num) (by norm_num))) (by
    rcases v0 with h0 | h0
    · left; rw [h0, zero_mul]
    · right
      refine ⟨h0, ?_⟩
      rw [vc, abs_of_nonneg (by linarith only [hc0])]
      exact le_trans (by norm_num) hc0)
  obtain ⟨-, ftl, vtl⟩ := hex
  set tl := ExecFloat.Binary.fma v (d64 P.c0h) (-t) m with htld
  rw [vc] at rt vtl
  have htl : |val tl| ≤ |val v| / 2 ^ 51 + 1 / 2 ^ 199 := by
    rw [vtl, abs_sub_comm]
    refine le_trans (show |val t - val v * (c0h : ℝ)| ≤ |val v * (c0h : ℝ)| / 2 ^ 52 + 1 / 2 ^ 199
      from rt) ?_
    have := b1; rw [vc] at this
    linarith only [this, v00]
  -- `mm = v·c0l + lo`
  have hcl' : |val v * (c0l : ℝ)| ≤ |val v| / 2 ^ 53 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hcl v00
    linarith only [this]
  have hlo1 : |val lo| ≤ 1 / 2 ^ 17 := by
    linarith only [hlom, hsb]
  have bm : |val v * (c0l : ℝ) + val lo| ≤ |val v| / 2 ^ 53 + |val lo| := by
    have := abs_add_le (val v * (c0l : ℝ)) (val lo); linarith only [this, hcl']
  obtain ⟨fm, rm⟩ := lcr_fma m (A := 1) (B := 1) (C := 1) fv fcl fl
    (hv.trans (by norm_num)) (by rw [vcl]; exact hcl.trans (by norm_num))
    (hlo1.trans (by norm_num)) (by norm_num)
  rw [vcl] at rm
  set mm := ExecFloat.Binary.fma v (d64 P.c0l) lo m with hmmd
  have em := rm.abs_le bm
  have bmm : |val mm| ≤ |val v| / 2 ^ 52 + 2 * |val lo| + 1 / 2 ^ 198 := by
    have := em.2
    have := abs_nonneg (val lo)
    linarith only [‹|val mm| ≤ _›, this, v00]
  have btm : |val tl + val mm| ≤ |val v| / 2 ^ 50 + 2 * |val lo| + 1 / 2 ^ 197 := by
    have := abs_add_le (val tl) (val mm)
    have := abs_nonneg (val lo)
    linarith only [‹|val tl + val mm| ≤ |val tl| + |val mm|›, htl, bmm, v00, this]
  obtain ⟨fa, ra⟩ := lcr_add m ftl fm (by
    exact btm.trans (by linarith only [hv, hlo1, v00]))
  set a := ExecFloat.Binary.add tl mm m with had
  have ea := ra.abs_le btm
  have ba : |val a| ≤ |val v| / 2 ^ 49 + 3 * |val lo| + 1 / 2 ^ 196 := by
    have := abs_nonneg (val lo)
    linarith only [ea.2, this, v00]
  -- the sizes
  have hcL : (c0h : ℝ) * L ≤ 1 + 1 / 2 ^ 51 := by
    have h2 := (abs_le.1 hc).2
    have h3 := mul_le_mul_of_nonneg_right ((neg_le_abs (c0l : ℝ)).trans hcl) hL0.le
    linarith only [h2, h3, hL2]
  have hvc : |val v * (c0h : ℝ)| = |val v| * c0h := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hc0] : (0 : ℝ) ≤ c0h)]
  have rt' : |val t - val v * (c0h : ℝ)| ≤ |val v * (c0h : ℝ)| / 2 ^ 52 + 1 / 2 ^ 199 := rt
  have htup : |val t| ≤ |val v| * c0h * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 199 := by
    have := abs_sub_abs_le_abs_sub (val t) (val v * (c0h : ℝ))
    rw [hvc] at this rt'
    linarith only [this, rt']
  have htlo : |val v| * c0h * (1 - 1 / 2 ^ 52) - 1 / 2 ^ 199 ≤ |val t| := by
    have := abs_sub_abs_le_abs_sub (val v * (c0h : ℝ)) (val t)
    rw [abs_sub_comm (val v * (c0h : ℝ))] at this
    rw [hvc] at this rt'
    linarith only [this, rt']
  have hs77 : val (lfS P x) ≠ 0 → 77 / 10000 ≤ |val (lfS P x)| * L := by
    intro h0
    rcases h.hs with ⟨s0, -⟩ | ⟨s1, -⟩
    · exact absurd s0 h0
    · exact s1
  have hts : val (lfS P x) = 0 ∨ |val t| ≤ 3 / 4 * |val (lfS P x)| := by
    rcases eq_or_ne (val (lfS P x)) 0 with h0 | h0
    · exact .inl h0
    refine .inr (le_of_mul_le_mul_right ?_ hL0)
    have h2 := mul_le_mul_of_nonneg_right htup hL0.le
    have h3 := mul_le_mul_of_nonneg_left hcL v00
    have := hs77 h0
    linarith only [h2, h3, this, hv, v00, hL2]
  obtain ⟨m0, m1, m2, m3⟩ := lcr_sizes hv hts (fun h0 => by
      have hv53 : 1 / 2 ^ 53 ≤ |val v| := by
        rcases h.hs with ⟨-, -, hk, hv0⟩ | ⟨s1, -⟩
        · rw [vv]
          refine hv0.resolve_left fun hz => h1 ?_
          have hl : Real.log (val x) = 0 := by rw [h.hlog, hk, hz]; simp
          exact Real.eq_one_of_pos_of_log_eq_zero (lt_of_lt_of_le (two_zpow_pos _) hn) hl
        · rw [h0, abs_zero, zero_mul] at s1; norm_num at s1
      refine ⟨?_, hv53⟩
      have := mul_le_mul_of_nonneg_left hc0 v00
      have h4 : |val v| * c0h * (1 / 2 ^ 52) ≤ |val v| * (3 / 2) * (1 / 2 ^ 52) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 v00) (by positivity)
      linarith only [this, htlo, h4, hv53])
    (fun h0 => by
      have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val (lfS P x)))
      linarith only [this, hs77 h0])
  have hM0 := abs_nonneg (val (lfS P x) + val t)
  have baM : |val a| ≤ |val (lfS P x) + val t| / 2 ^ 24 := by
    linarith only [ba, hlom, m1, m2, m0]
  have keya : |val a| ≤ |val (lcrS m P x) + val t| / 2 ^ 24 := by rw [vs]; exact baM
  suffices key : |val (lfS P x) + val t + val a + lfG L (val v) - Real.log (val x) / L| ≤
      |val (lfS P x) + val t| / 2 ^ 70 by
    rw [← vs] at key
    have h0 := abs_nonneg (val (lcrS m P x) + val t)
    refine ⟨?_, key, keya, fm, ?_, ?_, ?_⟩
    rotate_left
    · rw [vc, ← vtl, vs]
      have hlo0 := abs_nonneg (val lo)
      linarith only [btm, hlom, m0, m1, m2]
    · rw [vc, ← vtl]; exact ra
    · rw [vc, ← vtl, vs]; linarith only [htl, m0, m2]
    refine ⟨fv, fs, ft, fa, hv, by rw [vs]; exact h.hsg, by rw [vs]; exact h.hsb, htb, ?_,
      by rw [vs]; exact m0, by rw [vs]; exact m3, keya.trans (by linarith only [h0]),
      key.trans (by linarith only [h0])⟩
    rw [vs]
    exact hts.imp_right fun h => h.trans (by linarith only [abs_nonneg (val (lfS P x))])
  have e3 : |(val (lfS P x) + val (lfLo P x)) * L - (k * Real.log 2 - Real.log r)| ≤
      |val (lfS P x)| / 2 ^ 76 := by
    rcases h.hs with ⟨s0, l0, hk, -⟩ | ⟨-, -, e1⟩
    · rw [s0, l0, hk]; simp
    · exact e1
  have e : val (lfS P x) + val t + val a + lfG L (val v) - Real.log (val x) / L =
      (val a - (val tl + val mm)) + (val mm - (val v * c0l + val lo)) +
        (val v * ((c0h : ℝ) + c0l) - val v / L) + (val lo - val (lfLo P x)) +
        ((val (lfS P x) + val (lfLo P x)) * L - (k * Real.log 2 - Real.log r)) / L := by
    rw [vtl, vv, h.hlog, lfG]; field_simp; ring
  have d3 : |val v * ((c0h : ℝ) + c0l) - val v / L| ≤ |val v| / 2 ^ 98 := by
    have e : val v * ((c0h : ℝ) + c0l) - val v / L =
        val v * (((c0h : ℝ) + c0l) * L - 1) / L := by field_simp
    rw [e, abs_div, abs_of_pos hL0, abs_mul, div_le_iff₀ hL0]
    have h2 := mul_le_mul_of_nonneg_left hc v00
    have h3 := mul_le_mul_of_nonneg_left hL1 v00
    linarith only [h2, h3, v00]
  have d5 : |((val (lfS P x) + val (lfLo P x)) * L - (k * Real.log 2 - Real.log r)) / L| ≤
      |val (lfS P x)| / 2 ^ 75 := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg (val (lfS P x)))
    linarith only [this, e3, abs_nonneg (val (lfS P x))]
  rw [e]
  have a1 := abs_add_le ((val a - (val tl + val mm)) + (val mm - (val v * c0l + val lo)) +
    (val v * ((c0h : ℝ) + c0l) - val v / L) + (val lo - val (lfLo P x)))
    (((val (lfS P x) + val (lfLo P x)) * L - (k * Real.log 2 - Real.log r)) / L)
  have a2 := abs_add_le ((val a - (val tl + val mm)) + (val mm - (val v * c0l + val lo)) +
    (val v * ((c0h : ℝ) + c0l) - val v / L)) (val lo - val (lfLo P x))
  have a3 := abs_add_le ((val a - (val tl + val mm)) + (val mm - (val v * c0l + val lo)))
    (val v * ((c0h : ℝ) + c0l) - val v / L)
  have a4 := abs_add_le (val a - (val tl + val mm)) (val mm - (val v * c0l + val lo))
  have hlo0 := abs_nonneg (val lo)
  linarith only [a1, a2, a3, a4, ea.1, em.1, d3, hlo, d5, hlom, m1, m2, m0, hlo0, v00]

/-- The front in another base, `x ≠ 1`. -/
theorem lcrLg_front (m : Mode) {P : LFWords} {L : ℝ} (hP : LFAll P L) {x : Binary64}
    (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    LCRFront L (lcrV m P x) (lcrS m P x) (lcrT m false P (lcrV m P x))
      (lcrA m false P (lcrV m P x) (lcrLo m P x) (lcrT m false P (lcrV m P x)))
      (Real.log (val x) / L) ∧
      |val (lcrS m P x) + val (lcrT m false P (lcrV m P x)) +
        val (lcrA m false P (lcrV m P x) (lcrLo m P x) (lcrT m false P (lcrV m P x))) +
        lfG L (val (lcrV m P x)) - Real.log (val x) / L| ≤
          |val (lcrS m P x) + val (lcrT m false P (lcrV m P x))| / 2 ^ 70 ∧
      |val (lcrA m false P (lcrV m P x) (lcrLo m P x) (lcrT m false P (lcrV m P x)))| ≤
        |val (lcrS m P x) + val (lcrT m false P (lcrV m P x))| / 2 ^ 24 :=
  let h := lcrLg_parts m hP hx hn h1
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- `v²` against `|s + t|`, closer than `LCRFront.hvM`. -/
theorem lcrFront_hvM (m : Mode) {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L)
    (he : e = true → L = 1) {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x ≠ 1) (hM0 : 1 / 2 ^ 60 ≤ |val (lcrS m P x) + val (lcrT m e P (lcrV m P x))|) :
    val (lcrV m P x) * val (lcrV m P x) ≤
      |val (lcrS m P x) + val (lcrT m e P (lcrV m P x))| * L / 44 := by
  have F := lfFront hP he hx hn h1
  obtain ⟨⟨_, _, _, _, c0h, c0l, hI⟩, -⟩ := hP
  obtain ⟨k, r, h⟩ := lfRed_spec hI hx hn
  obtain ⟨fv, vv, fs, vs, -, -⟩ := lcr_vals m h
  obtain ⟨hL1, hL2, -, -, -, -, -, -, -, hc0, hc1⟩ := lfBase_spec hI.base hI.hL
  have hvM := F.hvM
  have hv := F.hv
  rw [← vs, ← vv] at hvM
  rw [← vv] at hv
  have v0 := abs_nonneg (val (lcrV m P x))
  -- the two roundings of `t`
  have ht : |val (lfT e P x) - val (lcrT m e P (lcrV m P x))| ≤
      |val (lcrV m P x)| / 2 ^ 50 + 1 / 2 ^ 198 := by
    cases e
    · have hd := hI.dec
      simp only [Bool.and_eq_true] at hd
      obtain ⟨⟨-, d3⟩, -⟩ := hd
      obtain ⟨fc, vc⟩ := of_decodes d3
      have b1 : |val (lcrV m P x) * (c0h : ℝ)| ≤ |val (lcrV m P x)| * (3 / 2) := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hc0] : (0 : ℝ) ≤ c0h)]
        exact mul_le_mul_of_nonneg_left hc1 v0
      have b2 : |val (lcrV m P x) * (c0h : ℝ)| ≤ 2 ^ 13 :=
        b1.trans (by linarith only [hv])
      obtain ⟨-, r1⟩ := lcr_mul m fv fc (by rw [vc]; exact b2)
      have e2 : val (lfV P x * d64 P.c0h) = Model.roundAt fmt (val (lfV P x) * val (d64 P.c0h)) :=
        mul_val (mul_fin h.fv fc (by
          rw [← vv, vc]
          exact b2.trans (by
            rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
      have r2 := lcr_rnd .nearest (val (lfV P x) * val (d64 P.c0h))
      rw [← vv, vc] at r2 e2
      rw [vc] at r1
      simp only [lfT, lcrT, Bool.false_eq_true, ↓reduceIte]
      rw [e2]
      have a := abs_sub_le (Model.roundAt fmt (val (lcrV m P x) * (c0h : ℝ)))
        (val (lcrV m P x) * (c0h : ℝ)) (val (ExecFloat.Binary.mul (lcrV m P x) (d64 P.c0h) m))
      rw [abs_sub_comm (val (lcrV m P x) * (c0h : ℝ))] at a
      have r1' := (RndM.abs_le r1 b1).1
      have r2' := (RndM.abs_le r2 b1).1
      linarith only [a, r1', r2', v0]
    · simp only [lfT, lcrT, ↓reduceIte]
      rw [vv, sub_self, abs_zero]; positivity
  have hs := abs_sub_abs_le_abs_sub (val (lcrS m P x) + val (lfT e P x))
    (val (lcrS m P x) + val (lcrT m e P (lcrV m P x)))
  rw [add_sub_add_left_eq_sub] at hs
  have hsq : |val (lcrV m P x)| / 2 ^ 40 ≤ val (lcrV m P x) * val (lcrV m P x) + 1 / 2 ^ 80 := by
    have := mul_self_nonneg (|val (lcrV m P x)| - 1 / 2 ^ 40)
    rw [← abs_mul_abs_self (val (lcrV m P x))]
    linarith only [this, v0]
  generalize |val (lcrS m P x) + val (lcrT m e P (lcrV m P x))| = M at *
  generalize |val (lcrS m P x) + val (lfT e P x)| = M' at *
  have hM' : M' ≤ M + (val (lcrV m P x) * val (lcrV m P x) + 1 / 2 ^ 80) / 2 ^ 10 + 1 / 2 ^ 198 := by
    linarith only [hs, ht, hsq]
  have hL0 : 0 ≤ L := by linarith only [hL1]
  have a1 := mul_le_mul_of_nonneg_right hM' hL0
  have a2 := mul_le_mul_of_nonneg_left hL2 (mul_self_nonneg (val (lcrV m P x)))
  have a3 := mul_le_mul_of_nonneg_right hM0 hL0
  linarith only [hvM, a1, a2, a3, hL1, hL2, mul_self_nonneg (val (lcrV m P x))]

/-! ## The whole program -/

/-- The word of `1`. -/
private theorem lcr_one {x : Binary64}
    (h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64) : val x = 1 := by
  have h3 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h3
  rw [Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h3
  obtain ⟨-, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h3]
  simpa using v

/-- **NaN or rounded in the mode**, on every finite `x`; `p2` only for `L = log 2`. -/
theorem lcrF_spec (m : Mode) {e p2 : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L)
    (he : e = true → L = 1) (h2 : p2 = true → L = Real.log 2) {B φ cE q0 q1 q2 q3 q4 q5 : ℚ}
    (hQ : LFPoly P (lfG L) 0 B φ cE q0 q1 q2 q3 q4 q5) {cE2 : Nat}
    (hcE : decodes cE2 (2 * cE / 2 ^ 53) = true)
    (x : Binary64) :
    lcrF m e p2 P cE2 x = altNaN64 ∨ IsRound m (Real.log (val x) / L) (lcrF m e p2 P cE2 x) := by
  unfold lcrF
  dsimp only
  split_ifs with hc h1 h3
  · -- `x = 1`
    right
    rw [lcr_one h1, Real.log_one, zero_div]
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    push_cast at v
    have r0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
    have m0 : (0 : ℝ) ≤ maxR := by
      rw [maxR, posMax_eq]
      norm_num
    unfold IsRound
    rw [r0, abs_zero, ite_eq_left m0]
    refine ⟨f, v, fun _ => ?_⟩
    have s0 : signBit (d64 0) = false := by
      unfold signBit d64
      rw [decide_eq_false_iff_not]
      have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
        decide +kernel
      omega
    rw [s0]; simp
  · -- a power of two
    right
    obtain ⟨hp, hz⟩ := h3
    rw [h2 hp]
    obtain ⟨hx, hn⟩ := lq64_cond hc
    obtain ⟨w1, w2, wv⟩ := l64_word hx hn
    set ix := ExecFloat.Binary.toNatBits x with hix
    have hw := toNatBits_lt64 x
    have hmod : ix % 2 ^ 52 = 0 := by
      have h4 := congrArg BitVec.toNat hz
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at h4
      simpa using h4
    set E := ix / 2 ^ 52 with hE
    have hsh : (BitVec.ofNat 64 ix >>> 52).toNat = E := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        Nat.shiftRight_eq_div_pow]
    have hE1 : 1 ≤ E := by omega
    have hE2 : E ≤ 2046 := by omega
    have hvx : val x = 2 ^ ((E : ℤ) - 1023) := by
      rw [← wv]
      unfold wordAbs
      rw [hmod, ← hE, Nat.add_zero]
      push_cast
      rw [show (4503599627370496 : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      congr 1; ring
    have hL : Real.log (val x) / Real.log 2 = (E : ℝ) - 1023 := by
      rw [hvx, Real.log_zpow, mul_div_assoc, div_self (Real.log_pos (by norm_num)).ne', mul_one]
      push_cast; ring
    have hE3 : E ≠ 1023 := by
      intro h
      apply h1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
      omega
    obtain ⟨fk, vk⟩ := cvt64M_small m (a := BitVec.ofNat 64 ix >>> 52) (by omega)
    rw [hsh] at vk
    obtain ⟨fc, vc⟩ := of_decodes (w := 0x408ff80000000000) (q := 1023) (by decide +kernel)
    push_cast at vc
    have hb : |(E : ℝ) - 1023| ≤ 2 ^ 11 := by
      have a : (E : ℝ) ≤ 2046 := by exact_mod_cast hE2
      have b : (0 : ℝ) ≤ E := Nat.cast_nonneg E
      rw [show (2 : ℝ) ^ 11 = 2048 by norm_num, abs_le]
      constructor <;> linarith only [a, b]
    have hg : OnGrid ((E : ℝ) - 1023) := by
      have := onGrid_int ((E : ℤ) - 1023) (by rw [abs_lt]; constructor <;> omega)
      exact_mod_cast this
    have big : (2 : ℝ) ^ 11 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨fz, vz⟩ := subM_exact m (a := cvt64M m (BitVec.ofNat 64 ix >>> 52))
      (b := d64 0x408ff80000000000) fk fc (by rw [vk, vc]; exact hb.trans big)
      (by rw [vk, vc]; exact hg)
    rw [vk, vc] at vz
    have h1' : 1 ≤ |(E : ℝ) - 1023| := by
      have : (1 : ℤ) ≤ |(E : ℤ) - 1023| := Int.one_le_abs (by omega)
      exact_mod_cast this
    rw [hL]
    refine isRound_mid fz (by rw [vz, roundAtM_of_onGrid m hg]) (le_trans ?_ h1') (hb.trans ?_)
    · exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    · rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · obtain ⟨hx, hn⟩ := lq64_cond hc
    have hx1 : val x ≠ 1 := by
      intro h
      apply h1
      rw [lf_eq_one hx h]
      decide +kernel
    have F : LCRFront L (lcrV m P x) (lcrS m P x) (lcrT m e P (lcrV m P x))
        (lcrA m e P (lcrV m P x) (lcrLo m P x) (lcrT m e P (lcrV m P x)))
        (Real.log (val x) / L) := by
      cases e
      · exact (lcrLg_front m hP hx hn hx1).1
      · have h := he rfl
        subst h
        rw [div_one]
        exact (lcrLn_front m hP hx hn hx1).1
    exact (lcrEnd_spec m hQ F).1 hcE
  · exact .inl rfl

end Mathri.Log
