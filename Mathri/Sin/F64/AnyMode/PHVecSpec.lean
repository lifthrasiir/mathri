/-
The Payne–Hanek reduction in binary64 (`Mathri.Sin.phFM`) is right in every rounding mode: the steps down to `h` and
`l` are exact (`phfCore_spec`), the last ones cost `2^-74` relatively (`phfEnd_spec`), and the rows of `phfT` are
checked against `⌊2^1162/π⌋` by evaluation (`phfT_ok`).
-/
module

public import Mathri.Sin.F64.AnyMode.PHVec
public import Mathri.F64.Split
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Sin.F64.AnyMode.Kernel
import Mathri.Sin.F64.Core
import Mathri.F64.Scale
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.NoFma (IsMul onGrid_isMul)

set_option maxRecDepth 20000
set_option exponentiation.threshold 3000

private theorem big80 : (2 : ℝ) ^ 80 * 4 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 80 * 2 ^ (943 : ℤ) by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num]
  exact mul_le_mul_of_nonneg_left (by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by positivity)

/-- Adding and subtracting `1.5·2^(52+k)` in any mode takes an integer multiple of `2^k` out of `v`, exactly. -/
private theorem phf_split (m : Mode) {v C : Binary64} {k q : ℤ} (fv : Fin64 v) (fC : Fin64 C)
    (hC : val C = 3 * 2 ^ 51 * 2 ^ k) (hk1 : -900 ≤ k) (hk2 : k ≤ 0) (hq : IsMul q (val v)) (hqk : q ≤ k)
    (hkq : k ≤ q + 52) (hv : |val v| ≤ 2 ^ 40 * 2 ^ k) :
    Fin64 (ExecFloat.Binary.add v C m) ∧ Fin64 (ExecFloat.Binary.sub (ExecFloat.Binary.add v C m) C m) ∧
      Fin64 (ExecFloat.Binary.sub v (ExecFloat.Binary.sub (ExecFloat.Binary.add v C m) C m) m) ∧
      ∃ n : ℤ, |n| ≤ 2 ^ 41 ∧ val (ExecFloat.Binary.add v C m) = ((3 * 2 ^ 51 + n : ℤ) : ℝ) * 2 ^ k ∧
        val (ExecFloat.Binary.sub (ExecFloat.Binary.add v C m) C m) = n * 2 ^ k ∧
        val (ExecFloat.Binary.sub v (ExecFloat.Binary.sub (ExecFloat.Binary.add v C m) C m) m) = val v - n * 2 ^ k ∧
        |val v - n * 2 ^ k| ≤ 2 ^ k := by
  have hG := two_zpow_pos k
  have hG1 : (2 : ℝ) ^ k ≤ 1 := by
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) hk2
  have hb := big80
  have hv' := abs_le.1 hv
  have e52 : (2 : ℝ) ^ (52 + k) = 2 ^ 52 * 2 ^ k := by rw [zpow_add₀ (by norm_num)]; norm_num
  have e53 : (2 : ℝ) ^ (52 + k + 1) = 2 ^ 53 * 2 ^ k := by
    rw [show 52 + k + 1 = 53 + k by ring, zpow_add₀ (by norm_num)]; norm_num
  have z1 : 2 ^ 52 * 2 ^ k ≤ val v + val C := by rw [hC]; linarith only [hv'.1, hG]
  have z2 : val v + val C < 2 ^ 53 * 2 ^ k := by rw [hC]; linarith only [hv'.2, hG]
  have z0 : |val v + val C| = val v + val C := abs_of_pos (by linarith only [z1, hG])
  obtain ⟨fs, vs⟩ := addM_spec m fv fC (by rw [z0]; linarith only [z2, hb, hG1])
  obtain ⟨hd, N, hN⟩ := round_nearM m (val v + val C) (52 + k) (by omega) (by rw [z0, e52]; exact z1)
    (by rw [z0, e53]; exact z2)
  rw [show 52 + k - 52 = k by ring, ← vs] at hd hN
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = N - 3 * 2 ^ 51 := ⟨_, rfl⟩
  have eN : N = 3 * 2 ^ 51 + n := by omega
  have hd' : |val v - n * 2 ^ k| ≤ 2 ^ k := by
    rw [abs_sub_comm]
    refine le_trans (le_of_eq ?_) hd
    rw [hN, hC, eN]; congr 1; push_cast; ring
  have hnb : |n| ≤ 2 ^ 41 := by
    have h1 := abs_le.1 hd'
    have h2 : |(n : ℝ)| * 2 ^ k ≤ (2 ^ 40 + 1) * 2 ^ k := by
      rw [← abs_of_pos hG, ← abs_mul, abs_of_pos hG, abs_le]
      constructor <;> linarith only [h1.1, h1.2, hv'.1, hv'.2]
    have h3 := le_of_mul_le_mul_right h2 hG
    rw [← Int.cast_abs] at h3
    have h4 : |n| ≤ 2 ^ 40 + 1 := by exact_mod_cast h3
    omega
  have ht : val (ExecFloat.Binary.add v C m) - val C = n * 2 ^ k := by rw [hN, hC, eN]; push_cast; ring
  have bt : |(n : ℝ) * 2 ^ k| ≤ 2 ^ 80 := by
    rw [abs_mul, abs_of_pos hG, ← Int.cast_abs]
    have : ((|n| : ℤ) : ℝ) ≤ 2 ^ 41 := by exact_mod_cast hnb
    have := mul_le_mul this hG1 hG.le (by norm_num)
    linarith only [this]
  obtain ⟨ft, vt⟩ := subM_exact m fs fC (by rw [ht]; linarith only [bt, hb]) (by
    rw [ht]; exact onGrid_of_int n k (by omega) (by omega))
  rw [ht] at vt
  obtain ⟨fd, vd⟩ := subM_exact m fv ft (by rw [vt]; linarith only [hd', hG1, hb]) (by
    rw [vt]
    refine onGrid_isMul (K := q) (by omega) (hq.sub (IsMul.mono ⟨n, rfl⟩ hqk)) hd' ?_
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega))
  rw [vt] at vd
  exact ⟨fs, ft, fd, n, hnb, by rw [hN, eN], vt, vd, hd'⟩

/-- A product with its error, in any mode, between two grid points. -/
private theorem phf_prod (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {E F : ℤ}
    (ha : 1 / 2 ^ 60 ≤ val a) (hb : 1 / 2 ^ 60 ≤ val b) (hE : -900 ≤ E) (hF0 : -900 ≤ F) (hF : F ≤ 80)
    (h1 : 2 ^ E ≤ val a * val b) (h2 : val a * val b ≤ 2 ^ F) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧ Fin64 (ExecFloat.Binary.fma a b (-ExecFloat.Binary.mul a b m) m) ∧
      IsMul (E - 52) (val (ExecFloat.Binary.mul a b m)) ∧ 0 ≤ val (ExecFloat.Binary.mul a b m) ∧
      val (ExecFloat.Binary.mul a b m) ≤ 2 ^ F ∧
      val (ExecFloat.Binary.fma a b (-ExecFloat.Binary.mul a b m) m) =
        val a * val b - val (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.fma a b (-ExecFloat.Binary.mul a b m) m)| ≤
        1 / 4503599627370496 * 2 ^ F + 1 / 2 ^ 200 := by
  have hp := two_zpow_pos E
  have h80 : (2 : ℝ) ^ F ≤ 2 ^ 80 := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hF
  have z0 : |val a * val b| = val a * val b := abs_of_pos (by linarith only [hp, h1])
  have hbig := big80
  obtain ⟨-, vp⟩ := mulM_spec m fa fb (by rw [z0]; linarith only [h2, h80, hbig])
  obtain ⟨fp, fe, ve⟩ := twoProdM' m fa fb (by
      rw [z0]; refine h2.trans (h80.trans ?_)
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    (.inr ⟨ha.trans (le_abs_self _), hb.trans (le_abs_self _)⟩)
  have g : ∀ K : ℤ, -900 ≤ K → OnGrid (2 ^ K) := fun K hK => by
    have := onGrid_of_int 1 K (by norm_num) (by omega); simpa using this
  obtain ⟨b1, b2⟩ := roundAtM_between m (g E hE) (g F hF0) h1 h2
  rw [← vp] at b1 b2
  have b0 : 0 ≤ val (ExecFloat.Binary.mul a b m) := hp.le.trans b1
  refine ⟨fp, fe, exists_int_of_le (onGrid_val fp) E (by rwa [abs_of_nonneg b0]), b0, b2, ve, ?_⟩
  rw [ve, abs_sub_comm, vp]
  have := weakenM (roundAtM_err m (val a * val b))
  rw [z0] at this
  linarith only [this, h2]

private theorem wPh_val : (Fin64 (ExecFloat.Binary.ofNatBits wPh52 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wPh52 : Binary64) = 3 * 2 ^ 51 * 2 ^ (0 : ℤ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wPh1 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wPh1 : Binary64) = 3 * 2 ^ 51 * 2 ^ (-51 : ℤ)) := by
  have h1 := of_decodes (w := wPh52) (q := 6755399441055744) (by decide +kernel)
  have h2 := of_decodes (w := wPh1) (q := 3) (by decide +kernel)
  push_cast at h1 h2
  exact ⟨⟨h1.1, by rw [h1.2]; norm_num⟩, ⟨h2.1, by rw [h2.2]; norm_num⟩⟩

/-- The low bits of the word of `1.5·2^52 + n`. -/
private theorem phf_low {s : Binary64} (fs : Fin64 s) {n : ℤ} (hn : |n| ≤ 2 ^ 41)
    (h : val s = ((3 * 2 ^ 51 + n : ℤ) : ℝ) * 2 ^ (0 : ℤ)) :
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)).setWidth 32).toNat : ℤ) % 256 = n % 256 := by
  have hn := abs_le.1 hn
  have h1 := toNatBits_mod_normal s fs (3 * 2 ^ 51 + n) 0 h (by omega) (by omega) (by norm_num)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- An exact sum. -/
private theorem phf_add (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {K : ℤ} {B : ℝ} (hK : -900 ≤ K)
    (ha : IsMul K (val a)) (hb : IsMul K (val b)) (hB : |val a + val b| ≤ B) (hB' : B < 2 ^ (K + 53))
    (hB1 : B ≤ 2 ^ 80) :
    Fin64 (ExecFloat.Binary.add a b m) ∧ val (ExecFloat.Binary.add a b m) = val a + val b := by
  have hbig := big80
  exact addM_exact m fa fb (by linarith only [hB, hB1, hbig]) (onGrid_isMul (by omega) (ha.add hb) hB hB')

set_option maxHeartbeats 800000 in
/-- **The exact half.** -/
theorem phfCore_spec (m : Mode) {xr c0 c1 c2 c3 : Binary64} (fx : Fin64 xr) (f0 : Fin64 c0) (f1 : Fin64 c1)
    (f2 : Fin64 c2) (f3 : Fin64 c3) (mx : IsMul (-67) (val xr)) (lx : 1 / 2 ^ 15 ≤ val xr) (ux : val xr ≤ 2)
    (m0 : IsMul 23 (val c0)) (l0 : 2 ^ 75 ≤ val c0) (u0 : val c0 ≤ 2 ^ 76)
    (m1 : IsMul (-29) (val c1)) (l1 : 2 ^ 23 ≤ val c1) (u1 : val c1 ≤ 2 ^ 24)
    (l2 : 1 / 2 ^ 29 ≤ val c2) (u2 : val c2 ≤ 1 / 2 ^ 28) (l3 : 0 ≤ val c3) (u3 : val c3 ≤ 1 / 2 ^ 80) :
    ∃ K : ℤ, ((phfCore m xr c0 c1 c2 c3).1.toNat : ℤ) % 256 = K % 256 ∧
      Fin64 (phfCore m xr c0 c1 c2 c3).2.1 ∧ Fin64 (phfCore m xr c0 c1 c2 c3).2.2.1 ∧
      Fin64 (phfCore m xr c0 c1 c2 c3).2.2.2 ∧
      IsMul (-51) (val (phfCore m xr c0 c1 c2 c3).2.1) ∧ IsMul (-97) (val (phfCore m xr c0 c1 c2 c3).2.2.1) ∧
      |val (phfCore m xr c0 c1 c2 c3).2.1| ≤ 1 / 2 + 1 / 2 ^ 16 ∧
      |val (phfCore m xr c0 c1 c2 c3).2.2.1| ≤ 1 / 2 ^ 50 ∧ |val (phfCore m xr c0 c1 c2 c3).2.2.2| ≤ 1 / 2 ^ 77 ∧
      |val xr * (val c0 + val c1 + val c2 + val c3) - K - (val (phfCore m xr c0 c1 c2 c3).2.1 +
        val (phfCore m xr c0 c1 c2 c3).2.2.1 + val (phfCore m xr c0 c1 c2 c3).2.2.2)| ≤ 1 / 2 ^ 129 := by
  have px : 0 ≤ val xr := le_trans (by norm_num) lx
  have lx' : 1 / 2 ^ 60 ≤ val xr := le_trans (by norm_num) lx
  obtain ⟨fp0, fe0, mp0, -, bp0, ve0, be0⟩ := phf_prod m fx f0 (E := 60) (F := 77) lx' (le_trans (by norm_num) l0)
    (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul lx l0 (by norm_num) px)) ((mul_le_mul ux u0 (le_trans (by norm_num) l0)
      (by norm_num)).trans (by norm_num))
  obtain ⟨fp1, fe1, mp1, pp1, bp1, ve1, be1⟩ := phf_prod m fx f1 (E := 8) (F := 25) lx' (le_trans (by norm_num) l1)
    (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul lx l1 (by norm_num) px)) ((mul_le_mul ux u1 (le_trans (by norm_num) l1)
      (by norm_num)).trans (by norm_num))
  obtain ⟨fp2, fe2, mp2, pp2, bp2, ve2, be2⟩ := phf_prod m fx f2 (E := -44) (F := -27) lx' (le_trans (by norm_num) l2)
    (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul lx l2 (by norm_num) px)) ((mul_le_mul ux u2 (le_trans (by norm_num) l2)
      (by norm_num)).trans (by norm_num))
  have b3 : |val xr * val c3| ≤ 1 / 2 ^ 79 := by
    rw [abs_of_nonneg (mul_nonneg px l3)]
    exact (mul_le_mul ux u3 l3 (by norm_num)).trans (by norm_num)
  obtain ⟨fp3, ep3, -⟩ := an_mul m fx f3 b3 (by norm_num)
  have me0 : IsMul (-44) (val (ExecFloat.Binary.fma xr c0 (-ExecFloat.Binary.mul xr c0 m) m)) := by
    rw [ve0]; exact ((mx.mul m0).mono (by norm_num)).sub (mp0.mono (by norm_num))
  have me1 : IsMul (-96) (val (ExecFloat.Binary.fma xr c1 (-ExecFloat.Binary.mul xr c1 m) m)) := by
    rw [ve1]; exact ((mx.mul m1).mono (by norm_num)).sub (mp1.mono (by norm_num))
  norm_num only at be0 be1 be2 bp1 bp2
  unfold phfCore
  dsimp only
  generalize ExecFloat.Binary.mul xr c3 m = p3 at fp3 ep3 ⊢
  generalize ExecFloat.Binary.fma xr c0 (-ExecFloat.Binary.mul xr c0 m) m = e0 at *
  generalize ExecFloat.Binary.fma xr c1 (-ExecFloat.Binary.mul xr c1 m) m = e1 at *
  generalize ExecFloat.Binary.fma xr c2 (-ExecFloat.Binary.mul xr c2 m) m = e2 at *
  generalize ExecFloat.Binary.mul xr c0 m = p0 at *
  generalize ExecFloat.Binary.mul xr c1 m = p1 at *
  generalize ExecFloat.Binary.mul xr c2 m = p2 at *
  obtain ⟨⟨fC, vC⟩, fC1, vC1⟩ := wPh_val
  generalize (ExecFloat.Binary.ofNatBits wPh52 : Binary64) = C at *
  generalize (ExecFloat.Binary.ofNatBits wPh1 : Binary64) = C1 at *
  obtain ⟨fs0, -, fd0, n0, bn0, vs0, -, vd0, bd0⟩ := phf_split m fe0 fC vC (by norm_num) le_rfl me0 (by norm_num)
    (by norm_num) (be0.trans (by norm_num))
  obtain ⟨fs1, -, fd1, n1, bn1, vs1, -, vd1, bd1⟩ := phf_split m fp1 fC vC (by norm_num) le_rfl mp1 (by norm_num)
    (by norm_num) (by rw [abs_of_nonneg pp1]; exact bp1.trans (by norm_num))
  obtain ⟨-, fa1, fl1, k1, bk1, -, va1, vl1, bl1⟩ := phf_split m fe1 fC1 vC1 (by norm_num) (by norm_num) me1
    (by norm_num) (by norm_num) (be1.trans (by norm_num))
  obtain ⟨-, fa2, fl2, k2, bk2, -, va2, vl2, bl2⟩ := phf_split m fp2 fC1 vC1 (by norm_num) (by norm_num) mp2
    (by norm_num) (by norm_num) (by rw [abs_of_nonneg pp2]; exact bp2.trans (by norm_num))
  have i0 := phf_low fs0 bn0 vs0
  have i1 := phf_low fs1 bn1 vs1
  rw [← vd0] at bd0; rw [← vd1] at bd1; rw [← vl1] at bl1; rw [← vl2] at bl2
  have md0 : IsMul (-51) (val (ExecFloat.Binary.sub e0 (ExecFloat.Binary.sub (ExecFloat.Binary.add e0 C m) C m) m)) := by
    rw [vd0]; exact (me0.mono (by norm_num)).sub (IsMul.mono ⟨n0, rfl⟩ (by norm_num))
  have md1 : IsMul (-51) (val (ExecFloat.Binary.sub p1 (ExecFloat.Binary.sub (ExecFloat.Binary.add p1 C m) C m) m)) := by
    rw [vd1]; exact (mp1.mono (by norm_num)).sub (IsMul.mono ⟨n1, rfl⟩ (by norm_num))
  have ml1 : IsMul (-97) (val (ExecFloat.Binary.sub e1 (ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m) m)) := by
    rw [vl1]; exact (me1.mono (by norm_num)).sub (IsMul.mono ⟨k1, rfl⟩ (by norm_num))
  have ml2 : IsMul (-97) (val (ExecFloat.Binary.sub p2 (ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m) m)) := by
    rw [vl2]; exact (mp2.mono (by norm_num)).sub (IsMul.mono ⟨k2, rfl⟩ (by norm_num))
  have ma1 : IsMul (-51) (val (ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m)) := by rw [va1]; exact ⟨k1, rfl⟩
  have ma2 : IsMul (-51) (val (ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m)) := by rw [va2]; exact ⟨k2, rfl⟩
  have ba1 : |val (ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m)| ≤ 1 / 2 ^ 20 := by
    have e : val (ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m) = val e1 -
        val (ExecFloat.Binary.sub e1 (ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m) m) := by
      rw [vl1, va1]; ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add be1 bl1).trans (by norm_num))
  have ba2 : |val (ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m)| ≤ 1 / 2 ^ 20 := by
    have e : val (ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m) = val p2 -
        val (ExecFloat.Binary.sub p2 (ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m) m) := by
      rw [vl2, va2]; ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add ((abs_of_nonneg pp2).trans_le bp2) bl2).trans (by norm_num))
  have id0 : val e0 = n0 + val (ExecFloat.Binary.sub e0 (ExecFloat.Binary.sub (ExecFloat.Binary.add e0 C m) C m) m) := by
    rw [vd0]; norm_num
  have id1 : val p1 = n1 + val (ExecFloat.Binary.sub p1 (ExecFloat.Binary.sub (ExecFloat.Binary.add p1 C m) C m) m) := by
    rw [vd1]; norm_num
  have id2 : val e1 = val (ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m) +
      val (ExecFloat.Binary.sub e1 (ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m) m) := by
    rw [vl1, va1]; ring
  have id3 : val p2 = val (ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m) +
      val (ExecFloat.Binary.sub p2 (ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m) m) := by
    rw [vl2, va2]; ring
  clear vd0 vd1 vl1 vl2 va1 va2 vs0 vs1 vC vC1 bk1 bk2
  generalize ExecFloat.Binary.sub e0 (ExecFloat.Binary.sub (ExecFloat.Binary.add e0 C m) C m) m = d0 at *
  generalize ExecFloat.Binary.sub p1 (ExecFloat.Binary.sub (ExecFloat.Binary.add p1 C m) C m) m = d1 at *
  generalize ExecFloat.Binary.sub e1 (ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m) m = l1 at *
  generalize ExecFloat.Binary.sub p2 (ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m) m = l2 at *
  generalize ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m = a1 at *
  generalize ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m = a2 at *
  generalize ExecFloat.Binary.add e0 C m = s0 at *
  generalize ExecFloat.Binary.add p1 C m = s1 at *
  rw [zpow_zero] at bd0 bd1
  have bdd : |val d0 + val d1| ≤ 2 := (abs_add_le _ _).trans (by linarith only [bd0, bd1])
  have baa : |val a1 + val a2| ≤ 1 / 2 ^ 19 := (abs_add_le _ _).trans (by linarith only [ba1, ba2])
  have bll : |val l1 + val l2| ≤ 1 / 2 ^ 50 := by
    rw [show (2 : ℝ) ^ (-51 : ℤ) = 1 / 2 ^ 51 by norm_num] at bl1 bl2
    exact (abs_add_le _ _).trans (by linarith only [bl1, bl2])
  obtain ⟨fd, vd⟩ := phf_add m fd0 fd1 (K := -51) (by norm_num) md0 md1 bdd (by norm_num) (by norm_num)
  obtain ⟨fa, va⟩ := phf_add m fa1 fa2 (K := -51) (by norm_num) ma1 ma2 baa (by norm_num) (by norm_num)
  obtain ⟨fl, vl⟩ := phf_add m fl1 fl2 (K := -97) (by norm_num) ml1 ml2 bll (by norm_num) (by norm_num)
  have md := md0.add md1; rw [← vd] at md bdd
  have ma := ma1.add ma2; rw [← va] at ma baa
  have bh0 : |val (ExecFloat.Binary.add d0 d1 m) + val (ExecFloat.Binary.add a1 a2 m)| ≤ 3 :=
    (abs_add_le _ _).trans (by linarith only [bdd, baa])
  obtain ⟨fh0, vh0⟩ := phf_add m fd fa (K := -51) (by norm_num) md ma bh0 (by norm_num) (by norm_num)
  have mh0 := md.add ma; rw [← vh0] at mh0 bh0
  rw [vd, va] at vh0
  generalize ExecFloat.Binary.add (ExecFloat.Binary.add d0 d1 m) (ExecFloat.Binary.add a1 a2 m) m = h0 at *
  obtain ⟨fS, vS⟩ := wSh36_val
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  obtain ⟨fs, vs⟩ := addM_spec m fh0 fS (by
    rw [vS]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 103079215104)]; linarith only [bh0, big])
  rw [vS] at vs
  obtain ⟨K, hidx, fk, vk, hKp, -⟩ := near36_spec m fs (bh0.trans (by norm_num)) vs
  generalize ExecFloat.Binary.add h0 (ExecFloat.Binary.ofNatBits wSh36) m = s at *
  rw [abs_sub_comm] at hKp
  have mh : IsMul (-51) (val h0 - K) := mh0.sub (IsMul.mono ⟨K, by rw [zpow_zero, mul_one]⟩ (by norm_num : (-51 : ℤ) ≤ 0))
  obtain ⟨fh, vh⟩ := subM_exact m fh0 fk (by rw [vk]; linarith only [hKp, big]) (by
    rw [vk]; exact onGrid_isMul (by norm_num) mh hKp (by norm_num))
  rw [vk] at vh
  -- the rest
  have bp3 := abs_le_of_sub ep3
  have b23 : |val e2 + val p3| ≤ 1 / 2 ^ 78 + 1 / 2 ^ 100 :=
    (abs_add_le _ _).trans (by linarith only [be2, bp3, b3])
  obtain ⟨fg, eg, -⟩ := an_add m fe2 fp3 b23 (by norm_num)
  obtain ⟨N0, hN0⟩ := mp0
  refine ⟨256 * N0 + n0 + n1 + K, ?_, fh, fl, fg, by rw [vh]; exact mh, by rw [vl]; exact ml1.add ml2,
    by rw [vh]; exact hKp, by rw [vl]; exact bll, ?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_add]
    have h3 : (((near36B s >>> 16).setWidth 32).toNat : ℤ) % 256 = K % 256 := by
      rw [BitVec.toNat_setWidth]; omega
    omega
  · have := abs_le_of_sub eg; linarith only [this, b23]
  · have hN : val p0 = 256 * N0 := by rw [hN0]; norm_num; ring
    have e : val xr * (val c0 + val c1 + val c2 + val c3) - ((256 * N0 + n0 + n1 + K : ℤ) : ℝ) -
        (val (ExecFloat.Binary.sub h0 (near36K m s) m) + val (ExecFloat.Binary.add l1 l2 m) +
          val (ExecFloat.Binary.add e2 p3 m)) =
        -((val (ExecFloat.Binary.add e2 p3 m) - (val e2 + val p3)) + (val p3 - val xr * val c3)) := by
      rw [vh, vl, vh0]; push_cast
      linear_combination -ve0 - ve1 - ve2 + id0 + id1 + id2 + id3 + hN
    rw [e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    linarith only [eg, ep3, b23, b3]

/-! ## The product by `π/128` -/

/-- The last steps, on reals: `S = h + l`. -/
private theorem phfEnd_real {S w0 sv ev lo rh e p f rl P1 P2 : ℝ} (hSb : |S| ≤ 1 / 2 + 1 / 2 ^ 15)
    (hw0 : |w0| ≤ 1 / 2 ^ 77)
    (hP1 : |P1| ≤ 2 / 81) (hP2 : |P2| ≤ 1 / 2 ^ 59)
    (hP : |P1 + P2 - Real.pi / 128| ≤ 1 / 2 ^ 112)
    (hsv : |sv - S| ≤ 1 / 4503599627370496 * |S| + 1 / 2 ^ 200)
    (hev : |ev - (S - sv)| ≤ 1 / 4503599627370496 * |S - sv| + 1 / 2 ^ 200)
    (hlo : |lo - (ev + w0)| ≤ 1 / 4503599627370496 * |ev + w0| + 1 / 2 ^ 200)
    (hrh : |rh - sv * P1| ≤ 1 / 4503599627370496 * |sv * P1| + 1 / 2 ^ 200) (he : e = sv * P1 - rh)
    (hp : |p - lo * P1| ≤ 1 / 4503599627370496 * |lo * P1| + 1 / 2 ^ 200)
    (hf : |f - (sv * P2 + p)| ≤ 1 / 4503599627370496 * |sv * P2 + p| + 1 / 2 ^ 200)
    (hrl : |rl - (e + f)| ≤ 1 / 4503599627370496 * |e + f| + 1 / 2 ^ 200) :
    |rh| ≤ 1 / 80 ∧ |rl| ≤ 1 / 2 ^ 48 * |S| + 1 / 2 ^ 79 ∧
      |rh + rl - (S + w0) * (Real.pi / 128)| ≤ 1 / 2 ^ 74 * |S| + 1 / 2 ^ 130 := by
  have hS0 := abs_nonneg S
  have hE : |S - sv| ≤ 1 / 2 ^ 52 * |S| + 1 / 2 ^ 200 := by rw [abs_sub_comm]; linarith only [hsv]
  have bev := abs_le_of_sub hev
  have tev : |ev + w0| ≤ |ev| + |w0| := abs_add_le _ _
  have hlo' : |lo - (S - sv + w0)| ≤ 1 / 2 ^ 102 * |S| + 1 / 2 ^ 128 := by
    rw [show lo - (S - sv + w0) = (lo - (ev + w0)) + (ev - (S - sv)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hlo, hev, tev, bev, hw0, hE, hS0]
  have hlob : |lo| ≤ 1 / 2 ^ 51 * |S| + 1 / 2 ^ 76 := by
    have h1 := abs_le_of_sub hlo'
    have h2 := abs_add_le (S - sv) w0
    linarith only [h1, h2, hE, hw0, hS0]
  have bsv : |sv| ≤ (1 + 1 / 2 ^ 52) * |S| + 1 / 2 ^ 200 := by have := abs_le_of_sub hsv; linarith only [this]
  have hsv0 := abs_nonneg sv
  have a1 := pm (le_refl |sv|) hP1
  have a2 := pm (le_refl |sv|) hP2
  have a3 := pm hlob hP1
  have brh := abs_le_of_sub hrh
  have be : |e| ≤ 1 / 4503599627370496 * |sv * P1| + 1 / 2 ^ 200 := by rw [he, abs_sub_comm]; exact hrh
  have bp := abs_le_of_sub hp
  have b1 : |sv * P2 + p| ≤ |sv * P2| + |p| := abs_add_le _ _
  have bf := abs_le_of_sub hf
  have b2 : |e + f| ≤ |e| + |f| := abs_add_le _ _
  have brl := abs_le_of_sub hrl
  refine ⟨by linarith only [brh, a1, bsv, hSb], ?_, ?_⟩
  · linarith only [brl, b2, be, bf, b1, bp, a1, a2, a3, bsv, hsv0, hS0]
  · have t1 := pm hlo' hP1
    have t2 : |(S + w0) * (P1 + P2 - Real.pi / 128)| ≤ (|S| + 1 / 2 ^ 77) * (1 / 2 ^ 112) :=
      pm ((abs_add_le _ _).trans (add_le_add le_rfl hw0)) hP
    have t3 : |(S - sv + w0) * P2| ≤ (1 / 2 ^ 52 * |S| + 1 / 2 ^ 200 + 1 / 2 ^ 77) * (1 / 2 ^ 59) :=
      pm ((abs_add_le _ _).trans (add_le_add hE hw0)) hP2
    have id : rh + rl - (S + w0) * (Real.pi / 128) = (rl - (e + f)) + (f - (sv * P2 + p)) + (p - lo * P1) +
        (lo - (S - sv + w0)) * P1 - (S - sv + w0) * P2 + (S + w0) * (P1 + P2 - Real.pi / 128) := by
      rw [he]; ring
    rw [id]
    have k1 := abs_add_le ((rl - (e + f)) + (f - (sv * P2 + p)) + (p - lo * P1) +
        (lo - (S - sv + w0)) * P1 - (S - sv + w0) * P2) ((S + w0) * (P1 + P2 - Real.pi / 128))
    have k2 := abs_sub ((rl - (e + f)) + (f - (sv * P2 + p)) + (p - lo * P1) +
        (lo - (S - sv + w0)) * P1) ((S - sv + w0) * P2)
    have k3 := abs_add4 (rl - (e + f)) (f - (sv * P2 + p)) (p - lo * P1) ((lo - (S - sv + w0)) * P1)
    linarith only [k1, k2, k3, t1, t2, t3, hrl, hf, hp, b2, be, bf, b1, bp, a1, a2, a3, bsv, hS0]

/-- `h - RM(h + l)` is exact. -/
private theorem phf_f2s (m : Mode) {h l : ℝ} (gh : OnGrid h) (gl : OnGrid l) (mh : IsMul (-51) h)
    (ml : IsMul (-97) l) (bl : |l| ≤ 1 / 2 ^ 50) : OnGrid (h - Model.roundAt fmt (h + l) m) := by
  have exact_case : |h + l| ≤ 1 / 2 ^ 49 → OnGrid (h - Model.roundAt fmt (h + l) m) := fun hb => by
    have g : OnGrid (h + l) := onGrid_isMul (by norm_num) ((mh.mono (by norm_num)).add ml) hb (by norm_num)
    rw [roundAtM_of_onGrid m g, show h - (h + l) = -l by ring]
    exact onGrid_neg gl
  rcases mh.ge with h0 | h0
  · exact exact_case (by rw [h0, zero_add]; exact bl.trans (by norm_num))
  by_cases hle : |l| ≤ |h|
  · exact f2s_first_onGrid m gh gl hle (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
  · exact exact_case ((abs_add_le _ _).trans (by linarith only [bl, not_le.1 hle]))

/-- **The rounded half.** -/
private theorem phfEnd_spec (m : Mode) {h l g : Binary64} (fh : Fin64 h) (fl : Fin64 l) (fg : Fin64 g)
    (mh : IsMul (-51) (val h)) (ml : IsMul (-97) (val l)) (bh : |val h| ≤ 1 / 2 + 1 / 2 ^ 16)
    (bl : |val l| ≤ 1 / 2 ^ 50) (bg : |val g| ≤ 1 / 2 ^ 77) :
    Fin64 (phfEnd m h l g).1 ∧ Fin64 (phfEnd m h l g).2 ∧ |val (phfEnd m h l g).1| ≤ 1 / 80 ∧
      |val (phfEnd m h l g).2| ≤ 1 / 2 ^ 48 * |val h + val l| + 1 / 2 ^ 79 ∧
      (val (phfEnd m h l g).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (phfEnd m h l g).1|) ∧
      |val (phfEnd m h l g).1 + val (phfEnd m h l g).2 - (val h + val l + val g) * (Real.pi / 128)| ≤
        1 / 2 ^ 74 * |val h + val l| + 1 / 2 ^ 130 := by
  obtain ⟨⟨hPf, hPv⟩, -⟩ := d1PHF_consts
  obtain ⟨-, ⟨hP2f, hP2v⟩, -⟩ := d1CW_consts
  have one23 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have big : (1000 : ℝ) ≤ 2 ^ 64 := by norm_num
  unfold phfEnd
  dsimp only
  generalize (ExecFloat.Binary.ofNatBits wPCH : Binary64) = P1 at hPf hPv ⊢
  generalize (ExecFloat.Binary.ofNatBits wP2 : Binary64) = P2 at hP2f hP2v ⊢
  have bP1 : |val P1| ≤ 2 / 81 := by rw [hPv]; unfold qP1; push_cast; norm_num [abs_le]
  have bP1' : 1 / 41 ≤ |val P1| := by rw [hPv]; unfold qP1; push_cast; norm_num [abs_of_pos]
  have bP2 : |val P2| ≤ 1 / 2 ^ 59 := by rw [hP2v]; unfold qP2; push_cast; norm_num [abs_le]
  have hP : |val P1 + val P2 - Real.pi / 128| ≤ 1 / 2 ^ 112 := by
    have h := d1_P12
    have e1 : (qP1 : ℝ) = 884279719003555 / 2 ^ 55 := by unfold qP1; push_cast; ring
    rw [hPv, hP2v, e1]
    rw [abs_le] at h ⊢; constructor <;> linarith only [h.1, h.2]
  have mS : IsMul (-97) (val h + val l) := (mh.mono (by norm_num)).add ml
  have bS : |val h + val l| ≤ 1 / 2 + 1 / 2 ^ 15 := (abs_add_le _ _).trans (by linarith only [bh, bl])
  have gd := phf_f2s m (onGrid_val fh) (onGrid_val fl) mh ml bl
  have vsv := (addM_spec m fh fl (by linarith only [bS, one23])).2
  obtain ⟨fsv, esv, bsv⟩ := an_add m fh fl bS (by norm_num)
  rw [← vsv] at gd
  have sv0 : val (ExecFloat.Binary.add h l m) = 0 ∨ (2 : ℝ) ^ (-98 : ℤ) ≤ |val (ExecFloat.Binary.add h l m)| := by
    rcases mS.ge with h0 | h0
    · left; rw [vsv, h0]; exact roundAtM_of_onGrid m onGrid_zero
    · right
      rw [show (2 : ℝ) ^ (-97 : ℤ) = 1 / 2 ^ 97 by norm_num] at h0
      rw [show (2 : ℝ) ^ (-98 : ℤ) = 1 / 2 ^ 98 by norm_num]
      rw [abs_sub_comm] at esv
      have := abs_le_of_sub esv; linarith only [this, h0]
  generalize ExecFloat.Binary.add h l m = sv at *
  have bd : |val h - val sv| ≤ 2 := (abs_sub _ _).trans (by linarith only [bh, bsv])
  obtain ⟨fd, vd⟩ := subM_exact m fh fsv (by linarith only [bd, big, two64_le]) gd
  generalize ExecFloat.Binary.sub h sv m = d at *
  have ed : val d + val l = val h + val l - val sv := by rw [vd]; ring
  obtain ⟨fev, eev, bev⟩ := an_add m fd fl (B := 3) ((abs_add_le _ _).trans (by rw [vd]; linarith only [bd, bl]))
    (by norm_num)
  rw [ed] at eev
  generalize ExecFloat.Binary.add d l m = ev at *
  obtain ⟨flo, elo, blo⟩ := an_add m fev fg (B := 8) ((abs_add_le _ _).trans (by linarith only [bev, bg])) (by norm_num)
  generalize ExecFloat.Binary.add ev g m = lo at *
  have bsp : |val sv * val P1| ≤ 1 := (pm bsv bP1).trans (by norm_num)
  obtain ⟨hrhf, hrhe, hrhb⟩ := an_mul m fsv hPf bsp (by norm_num)
  have hrhv := (mulM_spec m fsv hPf (bsp.trans one23)).2
  have hte : Fin64 (ExecFloat.Binary.fma sv P1 (-ExecFloat.Binary.mul sv P1 m) m) ∧
      val (ExecFloat.Binary.fma sv P1 (-ExecFloat.Binary.mul sv P1 m) m) =
        val sv * val P1 - val (ExecFloat.Binary.mul sv P1 m) := by
    have e : val sv * val P1 + val (-ExecFloat.Binary.mul sv P1 m) =
        val sv * val P1 - val (ExecFloat.Binary.mul sv P1 m) := by rw [val_neg hrhf]; ring
    obtain ⟨f, v⟩ := fmaM_val m fsv hPf (neg_fin hrhf) (by
      rw [e]; refine (abs_sub _ _).trans ?_
      have := hrhb.trans (show _ ≤ (3 : ℝ) by norm_num)
      linarith only [bsp, this, big, two64_le])
    refine ⟨f, ?_⟩
    rw [v, e]
    refine roundAtM_of_onGrid m ?_
    rcases sv0 with h0 | h1
    · rw [hrhv, h0, zero_mul, roundAtM_of_onGrid m onGrid_zero, sub_zero]; exact onGrid_zero
    · have := onGrid_neg (mul_err_onGridM m (onGrid_val fsv) (onGrid_val hPf) (Ea := -98) (Eb := -6)
        h1 (by rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; linarith only [bP1']) (by norm_num))
      rwa [neg_sub, ← hrhv] at this
  obtain ⟨hpf, hpe, hpb⟩ := an_mul m flo hPf (B := 1) ((pm blo bP1).trans (by norm_num)) (by norm_num)
  have hfe : Fin64 (ExecFloat.Binary.fma sv P2 (ExecFloat.Binary.mul lo P1 m) m) ∧
      |val (ExecFloat.Binary.fma sv P2 (ExecFloat.Binary.mul lo P1 m) m) -
        (val sv * val P2 + val (ExecFloat.Binary.mul lo P1 m))| ≤
        1 / 4503599627370496 * |val sv * val P2 + val (ExecFloat.Binary.mul lo P1 m)| + 1 / 2 ^ 200 ∧
      |val (ExecFloat.Binary.fma sv P2 (ExecFloat.Binary.mul lo P1 m) m)| ≤ 10 := by
    have b : |val sv * val P2 + val (ExecFloat.Binary.mul lo P1 m)| ≤ 4 := by
      have h1 := (pm bsv bP2).trans (show _ ≤ (1 : ℝ) by norm_num)
      have h2 := hpb.trans (show _ ≤ (3 : ℝ) by norm_num)
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    obtain ⟨f, v⟩ := fmaM_val m fsv hP2f hpf (by linarith only [b, big, two64_le])
    have h := weakenM (roundAtM_err m (val sv * val P2 + val (ExecFloat.Binary.mul lo P1 m)))
    rw [← v] at h
    exact ⟨f, h, by have := abs_le_of_sub h; linarith only [this, b]⟩
  generalize ExecFloat.Binary.mul sv P1 m = rh at *
  generalize ExecFloat.Binary.fma sv P1 (-rh) m = e at hte ⊢
  generalize ExecFloat.Binary.mul lo P1 m = p at *
  generalize ExecFloat.Binary.fma sv P2 p m = f at hfe ⊢
  obtain ⟨hef, hev⟩ := hte
  obtain ⟨hff, hfe, hfb⟩ := hfe
  have beb : |val e + val f| ≤ 20 := by
    have h1 : |val e| ≤ 4 := by
      rw [hev]; refine (abs_sub _ _).trans ?_
      have := hrhb.trans (show _ ≤ (3 : ℝ) by norm_num); linarith only [this, bsp]
    exact (abs_add_le _ _).trans (by linarith only [h1, hfb])
  obtain ⟨hrlf, hrle, -⟩ := an_add m hef hff beb (by norm_num)
  obtain ⟨A, B, D⟩ := phfEnd_real bS bg bP1 bP2 hP esv eev elo hrhe hev hpe hfe hrle
  refine ⟨hrhf, hrlf, A, B, ?_, D⟩
  rcases sv0 with h0 | h1
  · left; rw [hrhv, h0, zero_mul]; exact roundAtM_of_onGrid m onGrid_zero
  · right
    rw [show (2 : ℝ) ^ (-98 : ℤ) = 1 / 2 ^ 98 by norm_num] at h1
    have a : 1 / 2 ^ 98 * (1 / 41) ≤ |val sv * val P1| := by
      rw [abs_mul]; exact mul_le_mul h1 bP1' (by norm_num) (abs_nonneg _)
    rw [abs_sub_comm] at hrhe
    have := abs_le_of_sub hrhe
    linarith only [this, a, bsp]

/-! ## The table -/

/-- Row `i` of `ws`: four words of the exponents of `phFM`, and their sum against `2^1162/π`. -/
def phfRowOK (ws : List (BitVec 64)) (i : ℕ) : Bool :=
  let W := fun k => (ws.getD (4 * i + k) 0).toNat
  let M := fun k => 2 ^ 52 + W k % 2 ^ 52
  W 0 / 2 ^ 52 == 1098 && W 1 / 2 ^ 52 == 1046 && W 2 / 2 ^ 52 == 994 && W 3 / 2 ^ 52 == 942 &&
    d1Bn * 2 ^ (16 * (i + 64)) / 2 ^ 2030 % 2 ^ 208 == (M 0 * 2 ^ 156 + M 1 * 2 ^ 104 + M 2 * 2 ^ 52 + M 3) % 2 ^ 208

set_option maxRecDepth 100000 in
private theorem phfT_ok : phfT.length = 256 ∧ (List.range 63).all (fun i => phfRowOK phfT (i + 1)) = true := by
  decide +kernel

/-- A normal positive word. -/
private theorem phf_word {W E : ℕ} (h : W / 2 ^ 52 = E) (h1 : 1 ≤ E) (h2 : E ≤ 2046) :
    Fin64 (ExecFloat.Binary.ofNatBits W : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits W : Binary64) = ((2 ^ 52 + W % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
  have t := toNatBits_ofNatBits_lt W (by omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits W : Binary64) := (fin_iff_word64 _).2 (by rw [t]; omega)
  refine ⟨f, ?_⟩
  rw [val_word f (by rw [t]; omega), t, ite_eq_left (by omega), one_mul, wordAbs, show W % 2 ^ 63 = W by omega, h]

/-- The constant of a reduction by `2^(16j - 1008)`, on naturals `D ≡ Z`. -/
private theorem phf_const {j Z : ℕ} (hj : j ≤ 127)
    (h : d1Bn * 2 ^ (16 * j) / 2 ^ 2030 % 2 ^ 208 = Z % 2 ^ 208) :
    ∃ (n : ℤ) (τ : ℝ), 0 ≤ τ ∧ τ ≤ 5 / 2 ^ 133 ∧
      (2 : ℝ) ^ (16 * (j : ℤ) - 1008) * (128 / Real.pi) = Z / 2 ^ 133 + n * 2 ^ 75 + τ := by
  obtain ⟨b1, b2⟩ := d1Bn_bounds
  generalize d1Bn = B at h b1 b2
  have hdm := Nat.div_add_mod (B * 2 ^ (16 * j)) (2 ^ 2030)
  have hr := Nat.mod_lt (B * 2 ^ (16 * j)) (show 2 ^ 2030 > 0 by positivity)
  generalize B * 2 ^ (16 * j) / 2 ^ 2030 = D at h hdm
  generalize hR : B * 2 ^ (16 * j) % 2 ^ 2030 = R at hdm hr
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (D : ℤ) = Z + 2 ^ 208 * n := by
    have h1 : (D : ℤ) % 2 ^ 208 = (Z : ℤ) % 2 ^ 208 := by exact_mod_cast h
    exact ⟨(D : ℤ) / 2 ^ 208 - Z / 2 ^ 208, by
      have h2 := Int.emod_add_mul_ediv (D : ℤ) (2 ^ 208)
      have h3 := Int.emod_add_mul_ediv (Z : ℤ) (2 ^ 208)
      rw [h1] at h2; linear_combination h3 - h2⟩
  have hnR : (D : ℝ) = Z + 2 ^ 208 * n := by exact_mod_cast hn
  have hdmR : (2 : ℝ) ^ 2030 * D + R = B * 2 ^ (16 * j) := by exact_mod_cast hdm
  have hP : (0 : ℝ) < 2 ^ 2030 := by positivity
  have hRb : (R : ℝ) < 2 ^ 2030 := by exact_mod_cast hr
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hJ : (2 : ℝ) ^ (16 * j) ≤ 4 * 2 ^ 2030 := by
    rw [show (4 : ℝ) * 2 ^ 2030 = 2 ^ 2032 by rw [show 2032 = 2 + 2030 from rfl, pow_add]; norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hJ0 : (0 : ℝ) < 2 ^ (16 * j) := by positivity
  generalize hTd : (2 : ℝ) ^ 1162 / Real.pi = T at b1 b2
  have e1 : (2 : ℝ) ^ (16 * (j : ℤ) - 1008) * (128 / Real.pi) = T * 2 ^ (16 * j) / 2 ^ 2030 / 2 ^ 133 := by
    rw [← hTd]
    have : (2 : ℝ) ^ (16 * (j : ℤ) - 1008) * 128 * 2 ^ 2030 * 2 ^ 133 = 2 ^ 1162 * 2 ^ (16 * j) := by
      rw [show (128 : ℝ) = 2 ^ (7 : ℤ) by norm_num, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
        ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; push_cast; ring
    have hpi := Real.pi_pos
    generalize (2 : ℝ) ^ 2030 = Q at hP this
    rw [div_div, eq_div_iff (by positivity)]
    linear_combination this / Real.pi
  have m1 := mul_le_mul_of_nonneg_right b1 hJ0.le
  have m2 := mul_le_mul_of_nonneg_right b2.le hJ0.le
  have u1 : (D : ℝ) ≤ T * 2 ^ (16 * j) / 2 ^ 2030 := by
    rw [le_div_iff₀ hP]; linarith only [m1, hdmR, hR0]
  have u2 : T * 2 ^ (16 * j) / 2 ^ 2030 ≤ D + 5 := by
    rw [div_le_iff₀ hP]; linarith only [m2, hdmR, hRb, hJ]
  generalize T * 2 ^ (16 * j) / 2 ^ 2030 = Y at e1 u1 u2
  refine ⟨n, (Y - D) / 2 ^ 133, div_nonneg (by linarith only [u1]) (by positivity), ?_, ?_⟩
  · gcongr; linarith only [u2]
  · rw [e1, hnR]
    have : (2 : ℝ) ^ 208 = 2 ^ 75 * 2 ^ 133 := by norm_num
    rw [this]; field_simp; ring

/-- The final bounds, on real numbers. -/
private theorem phf_fin {X K V S ε y rl : ℝ} (hred : X * (128 / Real.pi) - K = V + ε) (hε : |ε| ≤ 1 / 2 ^ 128)
    (hV : |V| ≤ 1 / 2 + 1 / 2 ^ 14) (hS : |S| ≤ |V| + 1 / 2 ^ 77)
    (hl : |rl| ≤ 1 / 2 ^ 48 * |S| + 1 / 2 ^ 79) (hy : |y - V * (Real.pi / 128)| ≤ 1 / 2 ^ 74 * |S| + 1 / 2 ^ 130) :
    |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |rl| ≤ 1 / 2 ^ 40 * |X - K * Real.pi / 128| + 1 / 2 ^ 77 ∧
      |y - (X - K * Real.pi / 128)| ≤ 1 / 2 ^ 68 * |X - K * Real.pi / 128| + 1 / 2 ^ 128 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hr : X - K * Real.pi / 128 = (V + ε) * (Real.pi / 128) := by rw [← hred]; field_simp
  have hq : 0 < Real.pi / 128 := by positivity
  have hra : |X - K * Real.pi / 128| = |V + ε| * (Real.pi / 128) := by rw [hr, abs_mul, abs_of_pos hq]
  have hVe : |V + ε| ≤ |V| + |ε| := abs_add_le _ _
  have h3 : |V| ≤ |V + ε| + 1 / 2 ^ 128 := by
    have := abs_sub (V + ε) ε; rw [add_sub_cancel_right] at this; linarith only [this, hε]
  have h4 : |V + ε| * (3 / 128) ≤ |V + ε| * (Real.pi / 128) :=
    mul_le_mul_of_nonneg_left (by linarith only [hpi3]) (abs_nonneg _)
  rw [hra, hr]
  refine ⟨?_, by linarith only [hl, hS, h3, h4, abs_nonneg (V + ε)], ?_⟩
  · have e : Real.pi / 256 * (1 + 1 / 2 ^ 10) = (1 / 2 + 1 / 2 ^ 11) * (Real.pi / 128) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith only [hVe, hV, hε]) hq.le
  · rw [show y - (V + ε) * (Real.pi / 128) = (y - V * (Real.pi / 128)) - ε * (Real.pi / 128) by ring]
    have h1 := abs_sub (y - V * (Real.pi / 128)) (ε * (Real.pi / 128))
    have h2 : |ε * (Real.pi / 128)| ≤ 1 / 2 ^ 128 * (1 / 32) :=
      pm hε (by rw [abs_of_pos hq]; linarith only [hpi4])
    linarith only [h1, h2, h3, h4, hy, hS, abs_nonneg (V + ε)]

private theorem phfX_word (ax : BitVec 64) :
    ((ax &&& 0xffffffffffffff#64) ||| 0x3f00000000000000#64).toNat = ax.toNat % 2 ^ 56 + 63 * 2 ^ 56 := by
  have h : (ax &&& 0xffffffffffffff#64) &&& 0x3f00000000000000#64 = 0#64 := by
    rw [BitVec.and_assoc, show 0xffffffffffffff#64 &&& 0x3f00000000000000#64 = 0#64 from by decide, BitVec.and_zero]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.toNat_add, BitVec.toNat_and,
    show (0xffffffffffffff#64).toNat = 2 ^ 56 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x3f00000000000000#64).toNat = 63 * 2 ^ 56 from rfl]
  omega

/-- `phFM` at a word `ax` of a magnitude from `2^29` up. -/
private theorem phFM_core (m : Mode) {ax : BitVec 64} {e f : ℕ} (he : ax.toNat = e * 2 ^ 52 + f) (hf : f < 2 ^ 52)
    (h1 : 1052 ≤ e) (h2 : e ≤ 2046) :
    ∃ K : ℤ, ((phFM phfT m ax).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (phFM phfT m ax).2.1 ∧
      Fin64 (phFM phfT m ax).2.2 ∧ |val (phFM phfT m ax).2.1| ≤ 1 / 80 ∧
      (val (phFM phfT m ax).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (phFM phfT m ax).2.1|) ∧ ∃ V S ε : ℝ,
        ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 1075) * (128 / Real.pi) - K = V + ε ∧ |ε| ≤ 1 / 2 ^ 128 ∧
        |V| ≤ 1 / 2 + 1 / 2 ^ 14 ∧ |S| ≤ |V| + 1 / 2 ^ 77 ∧
        |val (phFM phfT m ax).2.2| ≤ 1 / 2 ^ 48 * |S| + 1 / 2 ^ 79 ∧
        |val (phFM phfT m ax).2.1 + val (phFM phfT m ax).2.2 - V * (Real.pi / 128)| ≤ 1 / 2 ^ 74 * |S| + 1 / 2 ^ 130 := by
  obtain ⟨hlen, hall⟩ := phfT_ok
  rw [List.all_eq_true] at hall
  have hrow := hall (e / 16 - 65) (List.mem_range.2 (by omega))
  rw [show e / 16 - 65 + 1 = e / 16 - 64 by omega] at hrow
  have idx : ∀ k : ℕ, k < 4 → phfC phfT ax (BitVec.ofNat 32 k) =
      ExecFloat.Binary.ofNatBits (phfT.getD (4 * (e / 16 - 64) + k) 0).toNat := by
    intro k hk
    unfold phfC
    rw [hlen]
    congr 4
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, he]
    omega
  simp only [phfRowOK, Bool.and_eq_true, beq_iff_eq] at hrow
  obtain ⟨⟨⟨⟨r0, r1⟩, r2⟩, r3⟩, rZ⟩ := hrow
  rw [show 16 * (e / 16 - 64 + 64) = 16 * (e / 16) by omega] at rZ
  unfold phFM
  dsimp only
  rw [show (0#32) = BitVec.ofNat 32 0 from rfl, show (1#32) = BitVec.ofNat 32 1 from rfl,
    show (2#32) = BitVec.ofNat 32 2 from rfl, show (3#32) = BitVec.ofNat 32 3 from rfl,
    idx 0 (by norm_num), idx 1 (by norm_num), idx 2 (by norm_num), idx 3 (by norm_num)]
  clear hall idx hlen
  generalize (phfT.getD (4 * (e / 16 - 64) + 0) 0).toNat = W0 at *
  generalize (phfT.getD (4 * (e / 16 - 64) + 1) 0).toNat = W1 at *
  generalize (phfT.getD (4 * (e / 16 - 64) + 2) 0).toNat = W2 at *
  generalize (phfT.getD (4 * (e / 16 - 64) + 3) 0).toNat = W3 at *
  obtain ⟨n, τ, t0, t1, hV⟩ := phf_const (j := e / 16) (by omega) rZ
  obtain ⟨f0, v0⟩ := phf_word r0 (by norm_num) (by norm_num)
  obtain ⟨f1, v1⟩ := phf_word r1 (by norm_num) (by norm_num)
  obtain ⟨f2, v2⟩ := phf_word r2 (by norm_num) (by norm_num)
  obtain ⟨f3, v3⟩ := phf_word r3 (by norm_num) (by norm_num)
  have hX := phfX_word ax
  obtain ⟨fx, vx⟩ := phf_word (W := ((ax &&& 0xffffffffffffff#64) ||| 0x3f00000000000000#64).toNat) (E := 1008 + e % 16)
    (by rw [hX, he]; omega) (by omega) (by omega)
  rw [show ((ax &&& 0xffffffffffffff#64) ||| 0x3f00000000000000#64).toNat % 2 ^ 52 = f by rw [hX, he]; omega] at vx
  change Fin64 (phfX ax) at fx
  change val (phfX ax) = _ at vx
  have q0 := Nat.mod_lt W0 (show 2 ^ 52 > 0 by norm_num)
  have q1 := Nat.mod_lt W1 (show 2 ^ 52 > 0 by norm_num)
  have q2 := Nat.mod_lt W2 (show 2 ^ 52 > 0 by norm_num)
  have q3 := Nat.mod_lt W3 (show 2 ^ 52 > 0 by norm_num)
  generalize W0 % 2 ^ 52 = M0 at *
  generalize W1 % 2 ^ 52 = M1 at *
  generalize W2 % 2 ^ 52 = M2 at *
  generalize W3 % 2 ^ 52 = M3 at *
  generalize (ExecFloat.Binary.ofNatBits W0 : Binary64) = c0 at *
  generalize (ExecFloat.Binary.ofNatBits W1 : Binary64) = c1 at *
  generalize (ExecFloat.Binary.ofNatBits W2 : Binary64) = c2 at *
  generalize (ExecFloat.Binary.ofNatBits W3 : Binary64) = c3 at *
  generalize phfX ax = xr at *
  have hN : ∃ N : ℤ, val xr = N * 2 ^ (-67 : ℤ) :=
    ⟨((2 ^ 52 + f) * 2 ^ (e % 16) : ℕ), by
      rw [vx, show ((1008 + e % 16 : ℕ) : ℤ) - 1075 = ((e % 16 : ℕ) : ℤ) + -67 by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring⟩
  have hE1 : (2 : ℝ) ^ (((1008 + e % 16 : ℕ) : ℤ) - 1075) ≤ 1 / 2 ^ 52 := by
    rw [show (1 : ℝ) / 2 ^ 52 = 2 ^ (-52 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hE2 : (1 : ℝ) / 2 ^ 67 ≤ 2 ^ (((1008 + e % 16 : ℕ) : ℤ) - 1075) := by
    rw [show (1 : ℝ) / 2 ^ 67 = 2 ^ (-67 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hf' : (f : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hf.le
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have lx : 1 / 2 ^ 15 ≤ val xr := by
    rw [vx]
    generalize (2 : ℝ) ^ (((1008 + e % 16 : ℕ) : ℤ) - 1075) = q at hE1 hE2 ⊢
    push_cast
    have := mul_le_mul (show (2 : ℝ) ^ 52 ≤ 2 ^ 52 + f by linarith only [hf0]) hE2 (by norm_num) (by linarith only [hf0])
    linarith only [this]
  have ux : val xr ≤ 2 := by
    rw [vx]
    generalize (2 : ℝ) ^ (((1008 + e % 16 : ℕ) : ℤ) - 1075) = q at hE1 hE2 ⊢
    push_cast
    have := mul_le_mul (show (2 : ℝ) ^ 52 + f ≤ 2 ^ 53 by linarith only [hf']) hE1 (le_trans (by norm_num) hE2) (by norm_num)
    linarith only [this]
  norm_num only at v0 v1 v2 v3
  have q0' : (M0 : ℝ) ≤ 2 ^ 52 := by exact_mod_cast q0.le
  have q1' : (M1 : ℝ) ≤ 2 ^ 52 := by exact_mod_cast q1.le
  have q2' : (M2 : ℝ) ≤ 2 ^ 52 := by exact_mod_cast q2.le
  have q3' : (M3 : ℝ) ≤ 2 ^ 52 := by exact_mod_cast q3.le
  have p0 : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
  have p1 : (0 : ℝ) ≤ M1 := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ M2 := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ M3 := Nat.cast_nonneg _
  push_cast at v0 v1 v2 v3
  obtain ⟨K, hidx, fh, fl, fg, mh, ml, bh, bl, bg, hred⟩ := phfCore_spec m fx f0 f1 f2 f3 hN lx ux
    ⟨(2 ^ 52 + M0 : ℕ), by rw [v0]; push_cast; norm_num⟩ (by rw [v0]; linarith only [p0]) (by rw [v0]; linarith only [q0'])
    ⟨(2 ^ 52 + M1 : ℕ), by rw [v1]; push_cast; norm_num⟩ (by rw [v1]; linarith only [p1]) (by rw [v1]; linarith only [q1'])
    (by rw [v2]; linarith only [p2]) (by rw [v2]; linarith only [q2'])
    (by rw [v3]; linarith only [p3]) (by rw [v3]; linarith only [q3'])
  generalize phfCore m xr c0 c1 c2 c3 = R at *
  obtain ⟨i, h, l, g⟩ := R
  dsimp only at *
  obtain ⟨frh, frl, brh, brl, rh0, hy⟩ := phfEnd_spec m fh fl fg mh ml bh bl bg
  obtain ⟨N, hN⟩ := hN
  refine ⟨K + 256 * (N * n), by rw [hidx]; omega, frh, frl, brh, rh0, val h + val l + val g, val h + val l,
    (val xr * (val c0 + val c1 + val c2 + val c3) - K - (val h + val l + val g)) + val xr * τ, ?_, ?_, ?_, ?_, brl, hy⟩
  · have ex : ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 1075) = val xr * 2 ^ (16 * ((e / 16 : ℕ) : ℤ) - 1008) := by
      rw [vx, mul_assoc, ← zpow_add₀ (by norm_num)]
      congr 2; omega
    have eZ : (((2 ^ 52 + M0) * 2 ^ 156 + (2 ^ 52 + M1) * 2 ^ 104 + (2 ^ 52 + M2) * 2 ^ 52 + (2 ^ 52 + M3) : ℕ) : ℝ) /
        2 ^ 133 = val c0 + val c1 + val c2 + val c3 := by
      rw [v0, v1, v2, v3]; push_cast; ring
    have eN : val xr * (n * 2 ^ 75) = 256 * (N * n) := by rw [hN]; norm_num; ring
    rw [ex, mul_assoc, hV, eZ]
    push_cast
    linear_combination eN
  · refine (abs_add_le _ _).trans ?_
    have : |val xr * τ| ≤ 2 * (5 / 2 ^ 133) :=
      pm (by rw [abs_of_nonneg (le_trans (by norm_num) lx)]; exact ux) (by rw [abs_of_nonneg t0]; exact t1)
    linarith only [this, hred]
  · have := abs_add_three (val h) (val l) (val g); linarith only [this, bh, bl, bg]
  · have := abs_sub (val h + val l + val g) (val g); rw [add_sub_cancel_right] at this; linarith only [this, bg]

/-- The exponent and the significand of `|x| ≥ 2^29`. -/
private theorem le_abs_of_word_exp {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ 29 ≤ |val x|) :
    1052 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 2046 ∧
      |val x| = ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by
  have hf := (fin_iff_word64 x).1 hx
  have h1 : 1052 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 := by
    by_contra h
    have := abs_lt_of_word hx (T := 1052) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1052 : ℕ) - 1023 : ℤ) = 2 ^ 29 by norm_num] at this
    linarith only [this, hlo]
  refine ⟨h1, by omega, ?_⟩
  rw [val_of_word x hx (by omega), abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
  split_ifs <;> simp

/-- **The reduction in any mode**, for `|x| ≥ 2^29`. -/
theorem phFM_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ 29 ≤ |val x|) :
    ∃ K : ℤ, ((phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).1.toNat : ℤ) % 256 =
        K % 256 ∧
      Fin64 (phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.1 ∧
      Fin64 (phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.2 ∧
      |(|val x|) - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.1| ≤ 1 / 80 ∧
      |val (phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.2| ≤
        1 / 2 ^ 40 * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 77 ∧
      (val (phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.1 = 0 ∨
        1 / 2 ^ 200 ≤ |val (phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.1|) ∧
      |val (phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.1 +
          val (phFM phfT m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.2 -
          (|val x| - K * Real.pi / 128)| ≤
        1 / 2 ^ 68 * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 128 := by
  have hE := (le_abs_of_word_exp hx hlo)
  obtain ⟨h1, h2, hv⟩ := hE
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 * 2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 := by
    have := toNatBits_lt64 x
    rw [word64_abs_toNat]; omega
  obtain ⟨K, a1, a2, a3, a4, a5, V, S, ε, b1, b2, b3, b4, b5, b6⟩ :=
    phFM_core m hax (Nat.mod_lt _ (by norm_num)) h1 h2
  rw [← hv] at b1
  obtain ⟨c1, c2, c3⟩ := phf_fin b1 b2 b3 b4 b5 b6
  exact ⟨K, a1, a2, a3, c1, a4, c2, a5, c3⟩

end Mathri.Sin
