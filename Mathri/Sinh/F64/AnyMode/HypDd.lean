/-
`Mathri.Sinh.hdSinh` and `hdCosh` within `9·2^-72·cosh` of `sinh a` and `cosh a` in any rounding mode, for
`2^-8 ≤ a ≤ 40` (`hdSC_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.HypDdFn
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.Real.Exp
import Mathri.Real.Exp2
import Mathri.Sinh.F64.AnyMode.HypDdRed
import Mathri.Sinh.F64.AnyMode.HypDdSum
import Mathri.Sinh.F64.AnyMode.HypSum
import Mathri.Sinh.F64.CR.HypQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

local notation "e₅₂" => (1 / 4503599627370496 : ℝ)

/-- A table entry `t`, `l` for `V`: `t·(1 + l)` is `V` up to `2^-74`. -/
private def Entry (t l : Binary64) (V : ℝ) : Prop :=
  Fin64 t ∧ Fin64 l ∧ 0 < val t ∧ |val l| ≤ 1 / 2 ^ 42 ∧ |val t * (1 + val l) - V| ≤ val t / 2 ^ 73

private theorem entry_of {t l : Binary64} {h lam : ℝ} {n k : ℤ} {j : ℕ} (ft : Fin64 t) (fl : Fin64 l)
    (vt : val t = h * 2 ^ k) (vl : val l = lam) (h1 : 1 ≤ h) (hlam : |lam| ≤ 1 / 2 ^ 42)
    (hT : |h * (1 + lam) - 2 ^ ((j : ℝ) / 512)| ≤ h * (1 + lam) / 2 ^ 74) (hn : n = 512 * k + j) :
    Entry t l (Real.exp (n * (Real.log 2 / 512))) := by
  have hk := two_zpow_pos k
  have e := quickExp (X := n * (Real.log 2 / 512)) (z := 0) (n := n) (by ring) hn
  rw [Real.exp_zero, mul_one] at e
  refine ⟨ft, fl, by rw [vt]; positivity, by rw [vl]; exact hlam, ?_⟩
  rw [vt, vl, e]
  have h2 : |h * (1 + lam) - 2 ^ ((j : ℝ) / 512)| ≤ h / 2 ^ 73 := by
    refine hT.trans ?_
    have := (abs_le.1 hlam).2
    have := mul_le_mul_of_nonneg_left this (by linarith only [h1] : 0 ≤ h)
    norm_num at this ⊢; linarith only [this, h1]
  rw [show h * 2 ^ k * (1 + lam) - 2 ^ k * 2 ^ ((j : ℝ) / 512) = 2 ^ k * (h * (1 + lam) - 2 ^ ((j : ℝ) / 512)) by ring,
    abs_mul, abs_of_pos hk]
  have := mul_le_mul_of_nonneg_left h2 hk.le
  linarith only [this]

/-- `X + Xe = (P + N) + (P·λp + N·λm)`, for `N = σ·tm`. -/
private theorem part (m : Mode) {tp lp tm lm N H tl q : Binary64} {σ A B : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (HP : Entry tp lp A) (HM : Entry tm lm B) (le : val tm ≤ val tp) (h0 : 1 / 4 ≤ val tp) (h1 : val tp ≤ 2 ^ 60)
    (fN : Fin64 N) (vN : val N = σ * val tm) (hH : IsSum m tp N H) (ht : IsSum m (ExecFloat.Binary.sub tp H m) N tl)
    (fq : Fin64 q) (hq : |val q - σ * (val tm * val lm)| ≤ e₅₂ * |val tm * val lm| + 1 / 2 ^ 199) :
    Fin64 (hdT m tp lp H tl q).1 ∧ Fin64 (hdT m tp lp H tl q).2 ∧
      |val (hdT m tp lp H tl q).1 - (val tp + σ * val tm)| ≤ e₅₂ * (1001 / 1000) * (val tp + val tm) ∧
      |val (hdT m tp lp H tl q).2| ≤ (val tp + val tm) / 2 ^ 41 * (999 / 1000) ∧
      |val (hdT m tp lp H tl q).1 + val (hdT m tp lp H tl q).2 - (A + σ * B)| ≤
        (val tp + val tm) / 2 ^ 73 * (1001 / 1000) := by
  obtain ⟨fp, flp, p0, p1, p2⟩ := HP
  obtain ⟨fm, flm, m0, m1, m2⟩ := HM
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  have aN : |val N| = val tm := by rw [vN, s1, abs_of_pos m0]
  have ap : |val tp| = val tp := abs_of_pos p0
  have b60 : (2 : ℝ) ^ 60 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fH, ft, eH, et⟩ := sumTail m fp fN (by rw [ap]; exact h1.trans b60)
    (by rw [aN]; exact (le.trans h1).trans b60)
    (.inr ⟨by rw [aN, ap]; exact le, by rw [ap]; exact le_trans (by norm_num) h0⟩) hH ht
  have bs : |val tp + val N| ≤ val tp + val tm := (abs_add_le _ _).trans (by rw [aN, ap])
  have big : ∀ {a : ℝ}, |a| ≤ val tp → |a| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (h1.trans (by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have l1 : |val tp * val lp| ≤ val tp / 2 ^ 42 := by have := pm ap.le p1; linarith only [this]
  have l2 : |val tm * val lm| ≤ val tm / 2 ^ 42 := by have := pm (abs_of_pos m0).le m1; linarith only [this]
  have bq := abs_le_of_sub hq
  rw [s1] at bq
  have s2 : |val tp * val lp + val q| ≤ (val tp + val tm) / 2 ^ 42 * (10001 / 10000) := by
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at l1 l2 bq ⊢; linarith only [l1, l2, bq, h0, m0]
  obtain ⟨fv, ev⟩ := fmaM_val m fp flp fq (big (by norm_num [-abs_mul] at s2 ⊢; linarith only [s2, le, p0]))
  have ev := weakM (by have := roundAtM_err m (val tp * val lp + val q); rwa [← ev] at this)
  set v := ExecFloat.Binary.fma tp lp q m
  have bv := abs_le_of_sub ev
  have btl := abs_le_of_sub et
  have bd : |val tp + val N - val H| ≤ e₅₂ * (1001 / 1000) * (val tp + val tm) := by
    rw [abs_sub_comm]; norm_num at eH bs ⊢; linarith only [eH, bs, h0, m0]
  have s3 : |val tl + val v| ≤ (val tp + val tm) / 2 ^ 42 * (10020 / 10000) := by
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at btl bd bv s2 bs ⊢; linarith only [btl, bd, bv, s2, bs, h0, m0]
  obtain ⟨fe, ee⟩ := addM_err m ft fv (big (by norm_num at s3 ⊢; linarith only [s3, le, p0]))
  have ee := weakM ee
  unfold hdT
  dsimp only
  have be := abs_le_of_sub ee
  refine ⟨fH, fe, by rw [← vN, abs_sub_comm]; exact bd, ?_, ?_⟩
  · norm_num at be s3 ⊢; linarith only [be, s3, h0, m0]
  · have e : val H + val (ExecFloat.Binary.add tl v m) - (A + σ * B) =
        ((val (ExecFloat.Binary.add tl v m) - (val tl + val v)) + (val tl - (val tp + val N - val H)) +
          (val v - (val tp * val lp + val q))) + ((val q - σ * (val tm * val lm)) +
          ((val tp * (1 + val lp) - A) + σ * (val tm * (1 + val lm) - B))) := by rw [vN]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a1 := abs_add_three (val (ExecFloat.Binary.add tl v m) - (val tl + val v))
      (val tl - (val tp + val N - val H)) (val v - (val tp * val lp + val q))
    have a2 := abs_add_le (val q - σ * (val tm * val lm))
      ((val tp * (1 + val lp) - A) + σ * (val tm * (1 + val lm) - B))
    have a3 := abs_add_le (val tp * (1 + val lp) - A) (σ * (val tm * (1 + val lm) - B))
    rw [s1 (val tm * (1 + val lm) - B)] at a3
    norm_num [-abs_mul] at a1 a2 a3 ee s3 et bs ev s2 hq l2 p2 m2 ⊢
    linarith only [a1, a2, a3, ee, s3, et, bs, ev, s2, hq, l2, p2, m2, h0, m0]

/-- **`sinh a` and `cosh a` as double-doubles**, with the leading term `c` of `cosh` of the table, for the width. -/
theorem hdSC_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    (m : Mode) {a : Binary64} (ha : Fin64 a) (h0 : 1 / 2 ^ 8 ≤ val a) (h1 : val a ≤ 40) :
    ∃ K : ℝ, 1 ≤ K ∧ K ≤ 2 ^ 60 ∧ K ≤ 1002 / 1000 * Real.cosh (val a) ∧ Real.cosh (val a) ≤ 1002 / 1000 * K ∧
      Fin64 (hdK m (hdTab m T a)).1 ∧ |val (hdK m (hdTab m T a)).1 - K| ≤ 1 / 1000 * K ∧
      (Fin64 (hdSinh m T a).1 ∧ Fin64 (hdSinh m T a).2 ∧ |val (hdSinh m T a).1| ≤ 101 / 100 * K ∧
        |val (hdSinh m T a).1 + val (hdSinh m T a).2 - Real.sinh (val a)| ≤ 9 / 2 ^ 72 * K ∧
        |val (hdSinh m T a).2| ≤ 97 / 10 ^ 8 * K) ∧
      Fin64 (hdCosh m T a).1 ∧ Fin64 (hdCosh m T a).2 ∧ |val (hdCosh m T a).1| ≤ 101 / 100 * K ∧
        |val (hdCosh m T a).1 + val (hdCosh m T a).2 - Real.cosh (val a)| ≤ 9 / 2 ^ 72 * K ∧
        |val (hdCosh m T a).2| ≤ 97 / 10 ^ 8 * K := by
  obtain ⟨n, n1, n2, hmod, fg, fd, bg, bd, hgd, hz⟩ := hdRed_spec m ha h0 h1
  have hw := toNatBits_lt64 (hyS m a)
  set w := ExecFloat.Binary.toNatBits (hyS m a) with hwd
  have hu : 0xfffffffffffffc00#64 - BitVec.ofNat 64 w = BitVec.ofNat 64 (2 ^ 65 - 1024 - w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  obtain ⟨k, j, h, lam, i, -, hnk, -, ft, ftr, vt, vtr, t1, -, hlam, hTj⟩ :=
    quickTH_spec hT hs w (n - 512) (by omega) (by omega) (by omega)
  obtain ⟨k', j', h', lam', i', -, hnk', -, ft', ftr', vt', vtr', t1', -, hlam', hTj'⟩ :=
    quickTH_spec hT hs (2 ^ 65 - 1024 - w) (-n - 512) (by omega) (by omega) (by omega)
  have HP := entry_of ft ftr vt vtr t1 hlam hTj hnk
  have HM := entry_of ft' ftr' vt' vtr' t1' hlam' hTj' hnk'
  clear vt vtr t1 hlam hTj hnk vt' vtr' t1' hlam' hTj' hnk' ft ftr ft' ftr'
  rw [← hu] at HM
  have eT : hdTab m T a = ((quickTF T (BitVec.ofNat 64 w), quickTrF T (BitVec.ofNat 64 w)),
    (quickTF T (0xfffffffffffffc00#64 - BitVec.ofNat 64 w), quickTrF T (0xfffffffffffffc00#64 - BitVec.ofNat 64 w))) := rfl
  set p := hdTab m T a
  rw [show quickTF T (BitVec.ofNat 64 w) = p.1.1 by rw [eT], show quickTrF T (BitVec.ofNat 64 w) = p.1.2 by rw [eT]] at HP
  rw [show quickTF T (0xfffffffffffffc00#64 - BitVec.ofNat 64 w) = p.2.1 by rw [eT],
    show quickTrF T (0xfffffffffffffc00#64 - BitVec.ofNat 64 w) = p.2.2 by rw [eT]] at HM
  clear eT hu hmod hwd hw
  -- `u = n·log 2/512`, and its exponentials
  set L := Real.log 2
  have hL1 : 6931 / 10000 < L := by have := Real.log_two_gt_d9; linarith only [this]
  have hL2 : L < 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  set U : ℝ := n * (L / 512) with hU
  have exL : Real.exp (-L) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  have eA : Real.exp (((n - 512 : ℤ) : ℝ) * (L / 512)) = Real.exp U / 2 := by
    rw [show ((n - 512 : ℤ) : ℝ) * (L / 512) = U + -L by rw [hU]; push_cast; ring, Real.exp_add, exL]; ring
  have eB : Real.exp (((-n - 512 : ℤ) : ℝ) * (L / 512)) = Real.exp (-U) / 2 := by
    rw [show ((-n - 512 : ℤ) : ℝ) * (L / 512) = -U + -L by rw [hU]; push_cast; ring, Real.exp_add, exL]; ring
  rw [eA] at HP
  rw [eB] at HM
  clear eA eB
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have n1' : (2 : ℝ) ≤ n := by exact_mod_cast n1
  have U0 : 27 / 10000 ≤ U := by
    have := mul_le_mul n1' (by linarith only [hL1] : 6931 / 10000 / 512 ≤ L / 512) (by norm_num) (by linarith only [n1'])
    rw [hU]; linarith only [this]
  have E1 := Real.add_one_le_exp U
  have E2 := Real.add_one_le_exp (2 * U)
  have E0 := Real.exp_pos (-U)
  have E3 : Real.exp (2 * U) * Real.exp (-U) = Real.exp U := by rw [← Real.exp_add]; congr 1; ring
  have E4 : 10054 / 10000 * Real.exp (-U) ≤ Real.exp U := by
    rw [← E3]; exact mul_le_mul_of_nonneg_right (by linarith only [E2, U0]) E0.le
  have E5 : Real.exp U ≤ 2 ^ 60 := by
    rw [← Real.log_le_log_iff (Real.exp_pos U) (by positivity), Real.log_exp, Real.log_pow]
    push_cast; linarith only [z1, h1, hL1]
  obtain ⟨fp, flp, p0, p1, p2⟩ := HP
  obtain ⟨fm, flm, m0, m1, m2⟩ := HM
  have pe : |val p.1.1 - Real.exp U / 2| ≤ val p.1.1 / 2 ^ 41 := by
    have a := abs_sub (val p.1.1 * (1 + val p.1.2) - Real.exp U / 2) (val p.1.1 * val p.1.2)
    rw [show val p.1.1 * (1 + val p.1.2) - Real.exp U / 2 - val p.1.1 * val p.1.2 = val p.1.1 - Real.exp U / 2 by ring] at a
    have b := pm (abs_of_pos p0).le p1
    norm_num [-abs_mul] at a b p2 ⊢; linarith only [a, b, p2, p0]
  have me : |val p.2.1 - Real.exp (-U) / 2| ≤ val p.2.1 / 2 ^ 41 := by
    have a := abs_sub (val p.2.1 * (1 + val p.2.2) - Real.exp (-U) / 2) (val p.2.1 * val p.2.2)
    rw [show val p.2.1 * (1 + val p.2.2) - Real.exp (-U) / 2 - val p.2.1 * val p.2.2 =
      val p.2.1 - Real.exp (-U) / 2 by ring] at a
    have b := pm (abs_of_pos m0).le m1
    norm_num [-abs_mul] at a b m2 ⊢; linarith only [a, b, m2, m0]
  obtain ⟨pe1, pe2⟩ := abs_le.1 pe
  obtain ⟨me1, me2⟩ := abs_le.1 me
  have p4 : 1 / 4 ≤ val p.1.1 := by norm_num at pe1; linarith only [pe1, E1, U0, p0]
  have mp : val p.2.1 ≤ val p.1.1 := by norm_num at pe1 me2; linarith only [pe1, me2, E4, p0, m0, E0, p4]
  have p60 : val p.1.1 ≤ 2 ^ 60 := by norm_num at pe2 E5 ⊢; linarith only [pe2, E5, p4]
  set K : ℝ := Real.cosh U with hK
  have vK : K = Real.exp U / 2 + Real.exp (-U) / 2 := by rw [hK, Real.cosh_eq]; ring
  have vS : Real.sinh U = Real.exp U / 2 - Real.exp (-U) / 2 := by rw [Real.sinh_eq]; ring
  have K0 : 1 ≤ K := Real.one_le_cosh U
  have PK : val p.1.1 + val p.2.1 ≤ 10001 / 10000 * K := by rw [vK]; norm_num at pe2 me2; linarith only [pe2, me2, p0, m0]
  have hqK := mulM_err m fm flm (by
    have := pm (abs_of_pos m0).le m1
    refine this.trans (le_trans ?_ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (60 : ℤ) ≤ 1023)))
    norm_num at p60 ⊢; linarith only [mp, p60])
  have vn := val_neg fm
  obtain ⟨fc, fce, c1, c2, c3⟩ := part m (σ := 1) (.inl rfl) ⟨fp, flp, p0, p1, p2⟩ ⟨fm, flm, m0, m1, m2⟩ mp p4 p60 fm
    (by rw [one_mul]) (isSum_add fm) (isSum_add fm) hqK.1 (by rw [one_mul]; exact weakM hqK.2)
  obtain ⟨fh, fhe, d1, d2, d3⟩ := part m (σ := -1) (.inr rfl) ⟨fp, flp, p0, p1, p2⟩ ⟨fm, flm, m0, m1, m2⟩ mp p4 p60
    (neg_fin fm) (by rw [vn, neg_one_mul]) (isSum_sub fm) (isSum_sub fm) (neg_fin hqK.1) (by
      rw [val_neg hqK.1, neg_one_mul, ← abs_neg, show ∀ a b : ℝ, -(-a - -b) = a - b from fun a b => by ring]
      exact weakM hqK.2)
  change Fin64 (hdK m p).1 at fc
  change Fin64 (hdK m p).2 at fce
  change |val (hdK m p).1 - _| ≤ _ at c1
  change |val (hdK m p).2| ≤ _ at c2
  change |val (hdK m p).1 + val (hdK m p).2 - _| ≤ _ at c3
  change Fin64 (hdH m p).1 at fh
  change Fin64 (hdH m p).2 at fhe
  change |val (hdH m p).1 - _| ≤ _ at d1
  change |val (hdH m p).2| ≤ _ at d2
  change |val (hdH m p).1 + val (hdH m p).2 - _| ≤ _ at d3
  rw [one_mul, ← vK] at c3
  rw [neg_one_mul, ← sub_eq_add_neg, ← vS] at d3
  rw [one_mul] at c1
  rw [neg_one_mul, ← sub_eq_add_neg] at d1
  obtain ⟨c11, c12⟩ := abs_le.1 c1
  obtain ⟨d11, d12⟩ := abs_le.1 d1
  have cK : |val (hdK m p).1 - K| ≤ 1 / 1000 * K := by
    rw [vK, abs_le]; rw [vK] at PK; norm_num at c11 c12 pe1 pe2 me1 me2 ⊢
    constructor <;> linarith only [c11, c12, pe1, pe2, me1, me2, PK, p0, m0]
  obtain ⟨cK1, cK2⟩ := abs_le.1 cK
  have bc : |val (hdK m p).1| ≤ 1001 / 1000 * K := by rw [abs_le]; constructor <;> linarith only [cK1, cK2, K0]
  have hlo : 2 / 1000 * K ≤ val (hdH m p).1 := by
    rw [vK]; rw [vK] at PK; norm_num at d11 pe1 me2
    linarith only [d11, pe1, me2, PK, p0, m0, E4, E0]
  have h0' : 0 ≤ val (hdH m p).1 := le_trans (by linarith only [K0]) hlo
  have bh : |val (hdH m p).1| ≤ 1001 / 1000 * K := by
    rw [abs_of_nonneg h0', vK]; rw [vK] at PK; norm_num at d12 pe2 me1
    linarith only [d12, pe2, me1, PK, p0, m0, E0]
  have bS : |Real.sinh U| ≤ K := by
    rw [abs_of_nonneg (by rw [vS]; linarith only [E4, E0]), vS, vK]; linarith only [E0]
  have c2' : |val (hdK m p).2| ≤ K / 2 ^ 41 := by norm_num at c2 ⊢; linarith only [c2, PK, K0]
  have d2' : |val (hdH m p).2| ≤ K / 2 ^ 41 := by norm_num at d2 ⊢; linarith only [d2, PK, K0]
  have c3' : |val (hdK m p).1 + val (hdK m p).2 - K| ≤ K / 2 ^ 73 * (1002 / 1000) := by
    norm_num at c3 ⊢; linarith only [c3, PK, K0]
  have d3' : |val (hdH m p).1 + val (hdH m p).2 - Real.sinh U| ≤ K / 2 ^ 73 * (1002 / 1000) := by
    norm_num at d3 ⊢; linarith only [d3, PK, K0]
  -- the reduced argument
  set R : ℝ := val a - U with hR
  obtain ⟨fr, er⟩ := addM_err m fg fd (by
    refine (abs_add_le _ _).trans (le_trans (add_le_add bg bd) ?_)
    exact le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023)))
  have er := weakM er
  have sgd := (abs_add_le _ _).trans (add_le_add bg bd)
  set r := ExecFloat.Binary.add (hdG m a) (hdD m a) m with hr
  have hrR : |val r - R| ≤ 14 / 10 / 2 ^ 62 := by
    rw [show val r - R = (val r - (val (hdG m a) + val (hdD m a))) + (val (hdG m a) + val (hdD m a) - R) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at er sgd hgd ⊢; linarith only [er, sgd, hgd]
  have br : |val r| ≤ 13542 / 10 ^ 7 := by
    have := abs_le_of_sub hrR; norm_num at this hz ⊢; linarith only [this, hz]
  obtain ⟨⟨fC, eC, bC⟩, fS, eS, bSS⟩ := hdCS_spec m fr hz hrR
  have K1 : K ≤ 2 ^ 60 := by rw [vK]; norm_num at E5 ⊢; linarith only [E5, E4, E0]
  have KC : |Real.cosh (val a) - K| ≤ 15 / 10 ^ 4 * K := by
    have e : Real.cosh (val a) - K = K * (Real.cosh R - 1) + Real.sinh U * (R + (Real.sinh R - R)) := by
      rw [show val a = U + R by rw [hR]; ring, Real.cosh_add]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a1 := abs_sub (val (hdC m r)) (val (hdC m r) - (Real.cosh R - 1))
    have a2 := abs_sub (val (hdS m r)) (val (hdS m r) - (Real.sinh R - R))
    rw [sub_sub_cancel] at a1 a2
    have b1 := pm (abs_of_nonneg (zero_le_one.trans K0)).le (a1.trans (add_le_add bC eC))
    have b2 := pm bS ((abs_add_le R (Real.sinh R - R)).trans (add_le_add hz (a2.trans (add_le_add bSS eS))))
    norm_num [-abs_mul] at b1 b2 ⊢; linarith only [b1, b2, K0]
  obtain ⟨KC1, KC2⟩ := abs_le.1 KC
  refine ⟨K, K0, K1, by linarith only [KC1, K0], by linarith only [KC2, K0], fc, cK, ?_, ?_⟩
  · have e : Real.sinh (val a) = Real.sinh U * (1 + (Real.cosh R - 1)) + K * (R + (Real.sinh R - R)) := by
      rw [show val a = U + R by rw [hR]; ring, Real.sinh_add]; ring
    rw [e]
    have := hdSum_spec m (X := hdH m p) (Y := hdK m p) K0 K1 fh fhe fc fce fg fd fr fC fS bh d2' d3' bS bc c2'
      c3' (by rw [abs_of_nonneg h0']; linarith only [hlo, K0]) (by
        rw [abs_of_nonneg h0']; linarith only [bc, hlo, K0]) bg bd hgd hz br hrR eC bC eS bSS
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  · have e : Real.cosh (val a) = K * (1 + (Real.cosh R - 1)) + Real.sinh U * (R + (Real.sinh R - R)) := by
      rw [show val a = U + R by rw [hR]; ring, Real.cosh_add]; ring
    rw [e]
    have c0 : 0 ≤ val (hdK m p).1 := by linarith only [cK1, K0]
    have := hdSum_spec m (X := hdK m p) (Y := hdH m p) K0 K1 fc fce fh fhe fg fd fr fC fS bc c2' c3'
      (abs_of_nonneg (zero_le_one.trans K0)).le bh d2' d3' (by rw [abs_of_nonneg c0]; linarith only [cK1, K0]) (by
        rw [abs_of_nonneg c0]; linarith only [bh, cK1, K0]) bg bd hgd hz br hrR eC bC eS bSS
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩

end Mathri.Sinh
