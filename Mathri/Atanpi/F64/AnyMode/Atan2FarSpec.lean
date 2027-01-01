/-
The far quotients of the binary64 `atan2pi` of the directed modes, first step: the quotient of the two
significands times `1/π` is within an ulp (`a2pSig_spec`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.Atan2RowFn
import Mathri.Atan2.F64.AnyMode.FarSpec
import Mathri.Atan2.F64.AnyMode.NoFma.Quot
import Mathri.Atan2.F64.CR.TinyRound
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan.F64.CoreW
import Mathri.F64.NudgeOut
import Mathri.F64.Scale
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.Atan2.F64.AnyMode Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem ipi : 0.318 ≤ 1 / Real.pi ∧ 1 / Real.pi ≤ 0.3185 := by
  constructor
  · rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_d4]
  · rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_d4]

/-- The double-double of `(n/d)/π` on real numbers. -/
private theorem sig_real {n d q p Ri RK K Kl κ h e1 e2 l : ℝ} (n1 : 1 ≤ n) (n2 : n ≤ 2) (d1 : 1 ≤ d) (d2 : d ≤ 2)
    (bK : |K| ≤ 1 / 3) (bKl : |Kl| ≤ 1 / 2 ^ 54) (hK : |K + Kl - κ| ≤ 1 / 2 ^ 100)
    (eq : |q - n / d| ≤ |n / d| / 2 ^ 52 + 1 / 2 ^ 1000) (eR : |Ri - 1 / d| ≤ |1 / d| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ek : |RK - Ri * K| ≤ |Ri * K| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er : |p - (-q * d + n)| ≤ |-q * d + n| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eh : |h - q * K| ≤ |q * K| / 2 ^ 52 + 1 / 2 ^ 1000) (e1e : |e1 - (q * K + -h)| ≤ |q * K + -h| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e2e : |e2 - (q * Kl + e1)| ≤ |q * Kl + e1| / 2 ^ 52 + 1 / 2 ^ 1000)
    (el : |l - (p * RK + e2)| ≤ |p * RK + e2| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |h + l - κ * (n / d)| ≤ 1 / 2 ^ 95 ∧ |l| ≤ 1 / 2 ^ 48 ∧ |h| ≤ 1 := by
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have d0 : 0 < d := by linarith only [d1]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = n / d := ⟨_, rfl⟩
  have Qd : Q * d = n := by rw [hQ]; field_simp
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have Q2 : Q ≤ 2 := by rw [hQ, div_le_iff₀ d0]; linarith only [n2, d1]
  rw [← hQ, abs_of_nonneg Q0] at eq
  rw [← hQ]
  have i1 : |1 / d| ≤ 1 := by rw [abs_of_pos (by positivity), div_le_one d0]; exact d1
  have dq : |q - Q| ≤ 2.1 / 2 ^ 52 := by linarith only [eq, Q2, t, show (1 : ℝ) / 2 ^ 200 ≤ 0.1 / 2 ^ 52 by norm_num]
  have bq : |q| ≤ 2.1 := by
    have := abs_le_of_sub dq; rw [abs_of_nonneg Q0] at this
    linarith only [this, Q2, show (2.1 : ℝ) / 2 ^ 52 ≤ 0.1 by norm_num]
  have dR : |Ri - 1 / d| ≤ 1.1 / 2 ^ 52 := by linarith only [eR, i1, t, show (1 : ℝ) / 2 ^ 200 ≤ 0.1 / 2 ^ 52 by norm_num]
  have bR : |Ri| ≤ 1.1 := by have := abs_le_of_sub dR; linarith only [this, i1, show (1.1 : ℝ) / 2 ^ 52 ≤ 0.1 by norm_num]
  have bRK0 := pm bR bK
  have dRK : |RK - K / d| ≤ 1 / 2 ^ 52 := by
    rw [show RK - K / d = (RK - Ri * K) + (Ri - 1 / d) * K by ring]
    have h1 := abs_add_le (RK - Ri * K) ((Ri - 1 / d) * K)
    have h2 := pm dR bK
    linarith only [h1, h2, ek, bRK0, t, show (1 : ℝ) / 2 ^ 200 ≤ 0.1 / 2 ^ 52 by norm_num]
  have hw : |-q * d + n| ≤ 4.2 / 2 ^ 52 := by
    rw [← Qd, show -q * d + Q * d = -((q - Q) * d) by ring, abs_neg, abs_mul, abs_of_pos d0]
    have := mul_le_mul dq d2 d0.le (by norm_num); linarith only [this]
  have dp : |p - (-q * d + n)| ≤ 4.3 / 2 ^ 104 := by
    linarith only [er, hw, t, show (1 : ℝ) / 2 ^ 200 ≤ 0.1 / 2 ^ 104 by norm_num]
  have bp : |p| ≤ 4.3 / 2 ^ 52 := by
    have := abs_le_of_sub dp; linarith only [this, hw, show (4.3 : ℝ) / 2 ^ 104 ≤ 0.1 / 2 ^ 52 by norm_num]
  have bKd : |K / d| ≤ 1 / 3 := by
    rw [abs_div, abs_of_pos d0]; exact (div_le_self (abs_nonneg _) d1).trans bK
  have bqK := pm bq bK
  have dh : |q * K + -h| ≤ 0.8 / 2 ^ 52 := by
    rw [show q * K + -h = -(h - q * K) by ring, abs_neg]
    linarith only [eh, bqK, t, show (1 : ℝ) / 2 ^ 200 ≤ 0.1 / 2 ^ 52 by norm_num]
  have bh : |h| ≤ 1 := by
    have := abs_le_of_sub eh; linarith only [this, bqK, t, show (1 : ℝ) / 2 ^ 200 ≤ 0.1 by norm_num, show (0.7 : ℝ) / 2 ^ 52 ≤ 0.1 by norm_num]
  have be1 : |e1| ≤ 0.9 / 2 ^ 52 := by
    have := abs_le_of_sub e1e; linarith only [this, dh, t, show (1 : ℝ) / 2 ^ 200 + 0.8 / 2 ^ 104 ≤ 0.1 / 2 ^ 52 by norm_num]
  have bqKl := pm bq bKl
  have b2 : |q * Kl + e1| ≤ 1.5 / 2 ^ 52 := by have := abs_add_le (q * Kl) e1; linarith only [this, bqKl, be1]
  have be2 : |e2| ≤ 1.6 / 2 ^ 52 := by
    have := abs_le_of_sub e2e; linarith only [this, b2, t, show (1 : ℝ) / 2 ^ 200 + 1.5 / 2 ^ 104 ≤ 0.1 / 2 ^ 52 by norm_num]
  have bRK : |RK| ≤ 0.4 := by
    have := abs_le_of_sub dRK; linarith only [this, bKd, show (1 : ℝ) / 2 ^ 52 ≤ 0.01 by norm_num]
  have bpR := pm bp bRK
  have b3 : |p * RK + e2| ≤ 3.4 / 2 ^ 52 := by have := abs_add_le (p * RK) e2; linarith only [this, bpR, be2]
  refine ⟨?_, by have := abs_le_of_sub el; linarith only [this, b3, t, show (1 : ℝ) / 2 ^ 200 + 3.4 / 2 ^ 104 + 3.4 / 2 ^ 52 ≤ 1 / 2 ^ 48 by norm_num], bh⟩
  have e : h + l - κ * Q = (l - (p * RK + e2)) + (e2 - (q * Kl + e1)) + (e1 - (q * K + -h)) +
      (p - (-q * d + n)) * RK + ((-q * d + n) * (RK - K / d) + (q - Q) * Kl + Q * (K + Kl - κ)) := by
    have : (-q * d + n) * (K / d) = (Q - q) * K := by rw [← Qd]; field_simp; ring
    linear_combination this
  rw [e]
  have k1 := abs_add_le ((l - (p * RK + e2)) + (e2 - (q * Kl + e1)) + (e1 - (q * K + -h)) + (p - (-q * d + n)) * RK)
    ((-q * d + n) * (RK - K / d) + (q - Q) * Kl + Q * (K + Kl - κ))
  have k2 := abs_add4 (l - (p * RK + e2)) (e2 - (q * Kl + e1)) (e1 - (q * K + -h)) ((p - (-q * d + n)) * RK)
  have k3 := abs_add_three ((-q * d + n) * (RK - K / d)) ((q - Q) * Kl) (Q * (K + Kl - κ))
  have k4 := pm dp bRK
  have k5 := pm hw dRK
  have k6 := pm dq bKl
  have k7 := pm (show |Q| ≤ 2 by rwa [abs_of_nonneg Q0]) hK
  have num : (3.4 / 2 ^ 104 + 1.5 / 2 ^ 104 + 0.8 / 2 ^ 104 + 3 / 2 ^ 200 + 4.3 / 2 ^ 104 * 0.4 + 4.2 / 2 ^ 52 * (1 / 2 ^ 52) +
    2.1 / 2 ^ 52 * (1 / 2 ^ 54) + 2 * (1 / 2 ^ 100) : ℝ) ≤ 1 / 2 ^ 95 := by norm_num
  linarith only [k1, k2, k3, k4, k5, k6, k7, el, e2e, e1e, b3, b2, dh, t, num]

/-- **The quotient of two significands over `π`**, faithful for any `v` close to it. -/
theorem a2pSig_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {n d : Binary64}
    (fn : Fin64 n) (fd : Fin64 d) (n1 : 1 ≤ val n) (n2 : val n ≤ 2) (d1 : 1 ≤ val d) (d2 : val d ≤ 2) {v : ℝ}
    (hv : |1 / Real.pi * (val n / val d) - v| ≤ 1 / 2 ^ 90) :
    Fin64 (a2pSig m n d) ∧ |val (a2pSig m n d) - v| ≤ ulp v ∧ 1 / 8 ≤ |v| ∧ |v| ≤ 1 := by
  obtain ⟨fK, fKl, bK, bKl, hK⟩ := ap64_K
  obtain ⟨f1, v1⟩ := wOne64_spec
  have d0 : 0 < val d := by linarith only [d1]
  have bn : |val n| ≤ 2 := by rw [abs_of_nonneg (by linarith only [n1])]; exact n2
  have bd : |val d| ≤ 2 := by rw [abs_of_pos d0]; exact d2
  have bK1 : |val (d64 wIPh)| ≤ 1 := bK.trans (by norm_num)
  have bKl1 : |val (d64 wIPl)| ≤ 1 := bKl.trans (by norm_num)
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) = 2 ^ (1 : ℤ) by norm_num, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have Q0 : 0 < val n / val d := div_pos (by linarith only [n1]) d0
  have Q2 : val n / val d ≤ 2 := by rw [div_le_iff₀ d0]; linarith only [n2, d1]
  have Q1 : 1 / 2 ≤ val n / val d := by rw [le_div_iff₀ d0]; linarith only [n1, d2]
  have bQ : |val n / val d| ≤ 2 := by rw [abs_of_pos Q0]; exact Q2
  have b1 : |val (d64 wOne64) / val d| ≤ 2 := by
    rw [v1, abs_of_pos (by positivity), div_le_iff₀ d0]; linarith only [d1]
  obtain ⟨fq, eq0⟩ := divM_err m fn fd d0.ne' (bQ.trans big)
  have eq := am_weaken eq0
  obtain ⟨fR, eR0⟩ := divM_err m f1 fd d0.ne' (b1.trans big)
  have eR := am_weaken eR0
  rw [v1] at eR b1
  have t : (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
  unfold a2pSig
  dsimp only
  generalize ExecFloat.Binary.div n d m = q at *
  generalize ExecFloat.Binary.div (d64 wOne64) d m = Ri at *
  have bq : |val q| ≤ 3 := by have := abs_le_of_sub eq; linarith only [this, bQ, t]
  have bR : |val Ri| ≤ 3 := by have := abs_le_of_sub eR; linarith only [this, b1, t]
  obtain ⟨fk, ek, bk⟩ := am_mulM m fR fK bR bK1 (by norm_num)
  obtain ⟨fh, eh, bh⟩ := am_mulM m fq fK bq bK1 (by norm_num)
  generalize ExecFloat.Binary.mul Ri (d64 wIPh) m = RK at *
  generalize ExecFloat.Binary.mul q (d64 wIPh) m = h at *
  have bnq : |val (-q)| ≤ 3 := by rw [val_neg fq, abs_neg]; exact bq
  have bnh : |val (-h)| ≤ 7 := by rw [val_neg fh, abs_neg]; exact bh.trans (by norm_num)
  obtain ⟨fp, er, bp⟩ := am_fmaM m (neg_fin fq) fd fn bnq bd bn (by norm_num)
  obtain ⟨fe1, e1, be1⟩ := am_fmaM m fq fK (neg_fin fh) bq bK1 bnh (by norm_num)
  rw [val_neg fq] at er
  rw [val_neg fh] at e1
  generalize ExecFloat.Binary.fma (-q) d n m = p at *
  generalize ExecFloat.Binary.fma q (d64 wIPh) (-h) m = e1v at *
  obtain ⟨fe2, e2, be2⟩ := am_fmaM m fq fKl fe1 bq bKl1 be1 (by norm_num)
  generalize ExecFloat.Binary.fma q (d64 wIPl) e1v m = e2v at *
  obtain ⟨fl, el, -⟩ := am_fmaM m fp fk fe2 bp bk be2 (by norm_num)
  generalize ExecFloat.Binary.fma p RK e2v m = l at *
  obtain ⟨r1, r2, r3⟩ := sig_real n1 n2 d1 d2 bK bKl hK eq eR ek er eh e1 e2 el
  have κQ : 0.159 ≤ 1 / Real.pi * (val n / val d) ∧ 1 / Real.pi * (val n / val d) ≤ 0.637 := by
    have h1 := mul_le_mul ipi.1 Q1 (by norm_num) (by linarith only [ipi.1])
    have h2 := mul_le_mul ipi.2 Q2 Q0.le (by norm_num)
    constructor <;> linarith only [h1, h2]
  have hv' := abs_le.1 hv
  have t90 : (1 : ℝ) / 2 ^ 90 ≤ 0.001 := by norm_num
  have v0 : 0.158 ≤ v := by linarith only [κQ.1, hv'.2, t90]
  have v2 : v ≤ 0.638 := by linarith only [κQ.2, hv'.1, t90]
  have av : |v| = v := abs_of_nonneg (by linarith only [v0])
  have hlv : |val h + val l - v| ≤ |v| / 2 ^ 60 := by
    have := abs_sub_le (val h + val l) (1 / Real.pi * (val n / val d)) v
    rw [av]
    linarith only [this, r1, hv, v0, show (1 : ℝ) / 2 ^ 95 + 1 / 2 ^ 90 ≤ 0.158 / 2 ^ 60 by norm_num]
  have h0 : 0.1 ≤ |val h| := by
    have h1 := abs_sub_abs_le_abs_sub v (v - val h)
    have h2 := abs_add_le (-(val h + val l - v)) (val l)
    rw [sub_sub_cancel] at h1
    rw [abs_neg, show -(val h + val l - v) + val l = v - val h by ring] at h2
    rw [av] at h1 hlv
    linarith only [h1, h2, hlv, r2, v0, v2, show (0.638 : ℝ) / 2 ^ 60 + 1 / 2 ^ 48 ≤ 0.001 by norm_num]
  obtain ⟨g1, g2⟩ := nudgeDD_faithful hm fh fl (v := v) (le_trans (by norm_num) h0)
    (r3.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
    (by rw [av]; linarith only [r2, v0, show (1 : ℝ) / 2 ^ 48 ≤ 0.158 / 2 ^ 10 by norm_num]) hlv
  exact ⟨g1, g2, by rw [av]; linarith only [v0], by rw [av]; linarith only [v2]⟩

end Mathri.Atanpi.F64.AnyMode
