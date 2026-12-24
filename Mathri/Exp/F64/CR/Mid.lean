/-
Proof of the double-double kernel of the second stage of the correctly rounded binary64 `expm1`,
`sinh`, `cosh` and `tanh` (`Mathri.Exp.midExp`): `H + L` is within `0.6·2^-70·H` of `c·e^x`
(`midExp_spec`), from `pow_cr`'s kernel (`Mathri.Pow.F64.Dd.ddExp_err`), with no axiom. `midTest_spec` is
the rounding test: where it passes, `S + (T - g)` is `RN(Y)` for every `Y` within `g`, less the
roundings of `T ± g`, of `S + T`.
-/
module

public import Mathri.Exp.F64.CR.MidFn
public import Mathri.Exp2.F64.P0.Table
public import Mathri.Pow.F64.CR.DdTable
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.P1.Red
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Pow.F64.CR.DdRed
import Mathri.Real.Exp
import Mathri.Real.Log2
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.Pow.F64.Dd (tabAt ddOpsE1 ddExpOK ddExp_spec ddExp_err tabAt_ofNat)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The argument -/

private theorem wI_spec : Fin64 (d64 wMidI1) ∧ val (d64 wMidI1) = 3248660424278399 / 2251799813685248 ∧
    Fin64 (d64 wMidI2) ∧
    val (d64 wMidI2) = 1651415998432073 / 81129638414606681695789005144064 := by
  have h1 := of_decodes (w := wMidI1) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  have h2 := of_decodes (w := wMidI2) (q := 1651415998432073 / 81129638414606681695789005144064)
    (by decide +kernel)
  push_cast at h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- `1/log 2` to `2^-100`. -/
private theorem inv_ln2 : |(3248660424278399 / 2251799813685248 +
    1651415998432073 / 81129638414606681695789005144064) * Real.log 2 - 1| ≤ 1 / 2 ^ 100 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1
  unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  rw [abs_le]; constructor
  · norm_num at l1 ⊢; linarith only [l1]
  · norm_num at l2 ⊢; linarith only [l2]

/-- `P + Pe` against `x/log 2`, times `log 2`. -/
private theorem midArg_spec {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 27 ≤ |val x|) (h2 : |val x| ≤ 8) :
    Fin64 (midArg x).1 ∧ Fin64 (midArg x).2 ∧ 1 / 2 ^ 27 ≤ |val (midArg x).1| ∧ |val (midArg x).1| ≤ 12 ∧
      |val (midArg x).2| ≤ 1 / 2 ^ 48 ∧
      |(val (midArg x).1 + val (midArg x).2) * Real.log 2 - val x| ≤ 1 / 2 ^ 95 := by
  obtain ⟨f1, v1, f2, v2⟩ := wI_spec
  have b1 : |val (d64 wMidI1)| ≤ 3 / 2 := by rw [v1, abs_of_pos (by norm_num)]; norm_num
  have b2 : |val (d64 wMidI2)| ≤ 1 / 2 ^ 55 := by rw [v2, abs_of_pos (by norm_num)]; norm_num
  unfold midArg
  dsimp only
  obtain ⟨fP, -, -⟩ := rn_mul hx f1 h2 b1 (by norm_num)
  have eP := weaken_η (roundAt_err (val x * val (d64 wMidI1)))
  have gP : OnGrid (val x * val (d64 wMidI1) - Model.roundAt fmt (val x * val (d64 wMidI1))) := by
    have := mul_err_onGrid (onGrid_val hx) (onGrid_val f1) (Ea := -27) (Eb := 0)
      (by norm_num at h1 ⊢; exact h1) (by rw [v1, abs_of_pos] <;> norm_num) (by norm_num)
    have := onGrid_neg this
    rwa [neg_sub] at this
  rw [← mul_val fP] at eP gP
  set P := x * d64 wMidI1
  have hxi : |val x * val (d64 wMidI1)| = |val x| * (3248660424278399 / 2251799813685248) := by
    rw [abs_mul, v1, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2251799813685248)]
  rw [hxi] at eP
  have P1 : 1 / 2 ^ 27 ≤ |val P| := by
    have h := abs_sub_abs_le_abs_sub (val x * val (d64 wMidI1)) (val P)
    rw [hxi, abs_sub_comm] at h
    norm_num at h1 eP ⊢; linarith only [h, eP, h1]
  have P2 : |val P| ≤ 12 := by
    have h := abs_le_of_sub eP
    rw [hxi] at h
    norm_num at h ⊢; linarith only [h, h2]
  have fnP := neg_fin fP
  have vnP := val_neg fP
  have hnP : |val (-P)| ≤ 12 := by rw [vnP, abs_neg]; exact P2
  have eD : |val x * val (d64 wMidI1) + val (-P)| ≤ 1 / 2 ^ 49 := by
    rw [vnP, ← sub_eq_add_neg, abs_sub_comm]
    refine eP.trans ?_; norm_num; linarith only [h2]
  obtain ⟨fD, -, aD⟩ := rn_fma hx f1 fnP h2 b1 hnP (by norm_num)
  have vD : val (ExecFloat.Binary.fma x (d64 wMidI1) (-P)) = val x * val (d64 wMidI1) + val (-P) := by
    rw [fma_val fD]; exact roundAt_of_onGrid (by rw [vnP, ← sub_eq_add_neg]; exact gP)
  set D := ExecFloat.Binary.fma x (d64 wMidI1) (-P)
  rw [← vD] at eD
  obtain ⟨fE, -, -⟩ := rn_fma hx f2 fD h2 b2 eD (by norm_num)
  have hE := (abs_add_le _ _).trans (add_le_add (pm h2 b2) eD)
  have eE := rnd_lt 48 (by norm_num) (hE.trans (by norm_num))
  rw [← fma_val fE] at eE
  set Pe := ExecFloat.Binary.fma x (d64 wMidI2) D
  refine ⟨fP, fE, P1, P2, ?_, ?_⟩
  · have := abs_le_of_sub eE; norm_num at this hE ⊢; linarith only [this, hE]
  · have hl : |Real.log 2| ≤ 1 := by
      rw [abs_of_pos Mathri.Real.log2_pos]; have := Mathri.Real.log2_lt; linarith only [this]
    have m1 := pm eE hl
    have m2 := pm h2 inv_ln2
    have e : (val P + val Pe) * Real.log 2 - val x =
        (val Pe - (val x * val (d64 wMidI2) + val D)) * Real.log 2 +
          val x * ((3248660424278399 / 2251799813685248 +
            1651415998432073 / 81129638414606681695789005144064) * Real.log 2 - 1) := by
      rw [vD, vnP, v1, v2]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    norm_num at m1 m2 ⊢; linarith only [m1, m2]

/-! ## The kernel -/

/-- What the word `c` stands for: `κ = 1` or `1/2`, and its scaling. -/
structure MidC (c : BitVec 64) (κ : ℝ) : Prop where
  pw : ∃ p : ℤ, κ = 2 ^ p ∧ -1 ≤ p ∧ p ≤ 0
  lo : 1 / 2 ≤ κ
  hi : κ ≤ 1
  sc : ∀ k : ℤ, |k| ≤ 20 → Fin64 (ExecFloat.Binary.ofNatBits
    (BitVec.ofInt 64 (k * 2 ^ 52) + c).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (BitVec.ofInt 64 (k * 2 ^ 52) + c).toNat : Binary64) = κ * 2 ^ k

private theorem midC_of {c : BitVec 64} {κ : ℝ} (hp : ∃ p : ℤ, κ = 2 ^ p ∧ -1 ≤ p ∧ p ≤ 0) (h1 : 1 / 2 ≤ κ) (h2 : κ ≤ 1)
    (hc : Fin64 (d64 c.toNat) ∧ val (d64 c.toNat) = κ) : MidC c κ := by
  refine ⟨hp, h1, h2, fun k hk => ?_⟩
  obtain ⟨fc, vc⟩ := hc
  have hk' := abs_le.1 hk
  have b : (2 : ℝ) ^ (-20 : ℤ) ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 ^ (20 : ℤ) :=
    ⟨zpow_le_zpow_right₀ (by norm_num) hk'.1, zpow_le_zpow_right₀ (by norm_num) hk'.2⟩
  have hp := two_zpow_pos k
  have lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-21 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hi : (2 : ℝ) ^ (20 : ℤ) < 2 ^ (1024 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have e21 : (2 : ℝ) ^ (-21 : ℤ) = 1 / 2 * 2 ^ (-20 : ℤ) := by norm_num
  have g1 : 1 / 2 * (2 : ℝ) ^ (-20 : ℤ) ≤ κ * 2 ^ k :=
    mul_le_mul h1 b.1 (two_zpow_pos _).le (by linarith only [h1])
  have g2 : κ * (2 : ℝ) ^ k ≤ 1 * 2 ^ (20 : ℤ) := mul_le_mul h2 b.2 hp.le (by norm_num)
  have h21 : (2 : ℝ) ^ (-21 : ℤ) ≤ 1 / 2 := by norm_num
  rw [← e21] at g1
  have := scale_word fc k (by rw [vc]; exact (lo.trans h21).trans h1) (by rw [vc]; exact lo.trans g1) (by rw [vc]; linarith only [g2, hi])
  have hw : ExecFloat.Binary.toNatBits (d64 c.toNat) = c.toNat := toNatBits_ofNatBits_lt _ c.isLt
  rw [hw, BitVec.ofNat_toNat, BitVec.setWidth_eq, add_comm c] at this
  rw [vc] at this
  exact this

theorem midC_one : MidC wMid1 1 := midC_of ⟨0, by norm_num, by norm_num, le_rfl⟩ (by norm_num) le_rfl (by
  have := of_decodes (w := wMid1.toNat) (q := 1) (by decide +kernel); push_cast at this; exact this)

theorem midC_half : MidC wMidH (1 / 2) := midC_of ⟨-1, by norm_num, le_rfl, by norm_num⟩ le_rfl (by norm_num) (by
  have := of_decodes (w := wMidH.toNat) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this)

private theorem mid_idx {w j : ℕ} (h : ((BitVec.ofNat 64 w).setWidth 32).toNat % 256 = j) :
    ((BitVec.ofNat 64 w) &&& 255#64) <<< 1 = BitVec.ofNat 64 (2 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 255 % 2 ^ 64 = 2 ^ 8 - 1 from rfl, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq]
  omega

/-- From the kernel's bound, scaled by `K = κ·2^k`, to `C = c·e^x`; `L` is the rounded `l·K`. -/
private theorem mid_real {hi l K U C L : ℝ} (hK : 1 / 2 ^ 15 ≤ K) (i1 : 98 / 100 ≤ hi)
    (hl : |l| ≤ 1 / 2 ^ 29) (hU : |hi + l - U| ≤ 1 / 2 ^ 71) (hC : |K * U - C| ≤ 1 / 2 ^ 94 * C)
    (hC0 : 0 < C) (hL : |L - l * K| ≤ 1 / 9007199254740992 * |l * K| + 1 / 2 ^ 200) :
    0 < hi * K ∧ |L| ≤ hi * K / 2 ^ 28 ∧ |hi * K + L - C| ≤ 6 / 10 / 2 ^ 70 * (hi * K) := by
  have hhi : 0 < hi := by linarith only [i1]
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hH := mul_pos hhi hK0
  have KH : K ≤ 100 / 98 * (hi * K) := by
    have := mul_le_mul_of_nonneg_right i1 hK0.le; linarith only [this]
  have m2 : |l * K| ≤ K * (1 / 2 ^ 29) := by
    rw [mul_comm, abs_mul, abs_of_pos hK0]; exact mul_le_mul_of_nonneg_left hl hK0.le
  have hL' : |L - l * K| ≤ K / 2 ^ 80 := by
    refine hL.trans ?_; norm_num at m2 hK ⊢; linarith only [m2, hK]
  refine ⟨hH, ?_, ?_⟩
  · have := abs_le_of_sub hL'
    norm_num at this m2 ⊢; linarith only [this, m2, KH, hK0]
  · have m : |K * (hi + l - U)| ≤ K * (1 / 2 ^ 71) := by
      rw [abs_mul, abs_of_pos hK0]; exact mul_le_mul_of_nonneg_left hU hK0.le
    have e : hi * K + L - C = K * (hi + l - U) + (K * U - C) + (L - l * K) := by ring
    have a := abs_add_le (K * (hi + l - U) + (K * U - C)) (L - l * K)
    have b := abs_add_le (K * (hi + l - U)) (K * U - C)
    rw [← e] at a
    -- `C ≤ 2·H`
    have c1 := (abs_le.1 (b.trans (add_le_add m hC))).1
    have c2 := (abs_le.1 m2).2
    have hC2 : C ≤ 2 * (hi * K) := by
      norm_num at c1 c2 ⊢; linarith only [c1, c2, KH, hC0, hH]
    norm_num at a b m hC hL' ⊢; linarith only [a, b, m, hC, hL', hC2, KH, hH]

/-- `2^X` against `e^x`. -/
private theorem two_pow_near {X x : ℝ} (h : |X * Real.log 2 - x| ≤ 1 / 2 ^ 95) :
    |(2 : ℝ) ^ X - Real.exp x| ≤ 1 / 2 ^ 94 * Real.exp x := by
  have e : (2 : ℝ) ^ X - Real.exp x = Real.exp x * (Real.exp (X * Real.log 2 - x) - 1) := by
    rw [Mathri.Real.two_rpow_eq, mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  have h1 := Real.abs_exp_sub_one_le (x := X * Real.log 2 - x) (h.trans (by norm_num))
  rw [e, abs_mul, abs_of_pos (Real.exp_pos x), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le
  norm_num at h h1 ⊢; linarith only [h, h1]

set_option maxRecDepth 100000 in
/-- **The kernel**: `H + L ≈ c·e^x`. -/
theorem midExp_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {c : BitVec 64} {κ : ℝ} (hc : MidC c κ) {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 27 ≤ |val x|)
    (h2 : |val x| ≤ 8) :
    Fin64 (midExp E c x).1 ∧ Fin64 (midExp E c x).2 ∧ 0 < val (midExp E c x).1 ∧
      val (midExp E c x).1 ≤ 2 ^ 20 ∧
      |val (midExp E c x).2| ≤ val (midExp E c x).1 / 2 ^ 28 ∧
      |val (midExp E c x).1 + val (midExp E c x).2 - κ * Real.exp (val x)| ≤
        6 / 10 / 2 ^ 70 * val (midExp E c x).1 := by
  obtain ⟨fP, fQ, hP0, hP, hQ, hA⟩ := midArg_spec hx h1 h2
  unfold midExp
  dsimp only
  generalize (midArg x).1 = P at *
  generalize (midArg x).2 = Pe at *
  obtain ⟨n, hn1, hn2, fa, va, hna, hmod⟩ := p1_red fP (by linarith only [hP])
  obtain ⟨k, j, hj, hn, hidx, hsc⟩ := p1_bits _ (toNatBits_lt64 (P + d64 wSH44)) n hmod
  obtain ⟨hlen, hT⟩ := p0Tab_spec hE
  obtain ⟨fh, ft, t1, t2, t3, -, -⟩ := hT j hj
  have hτ := ddExp_spec hE' hj
  have ha : |val (P - (P + d64 wSH44 - d64 wSH44))| ≤ 1 / 512 := by rw [va]; exact hna
  have ha0 : val (P - (P + d64 wSH44 - d64 wSH44)) = 0 ∨
      1 / 2 ^ 140 ≤ |val (P - (P + d64 wSH44 - d64 wSH44))| := by
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fP) (-27) (by
      rw [show (2 : ℝ) ^ (-27 : ℤ) = 1 / 2 ^ 27 by norm_num]; exact hP0)
    have e : val (P - (P + d64 wSH44 - d64 wSH44)) = ((m - n * 2 ^ 71 : ℤ) : ℝ) / 2 ^ 79 := by
      rw [va, hm, show (-27 : ℤ) - 52 = -79 by norm_num]; push_cast
      rw [show (2 : ℝ) ^ (-79 : ℤ) = 1 / 2 ^ 79 by norm_num]; ring
    rcases eq_or_ne (m - n * 2 ^ 71) 0 with h5 | h5
    · left; rw [e, h5]; simp
    · right
      have : (1 : ℝ) ≤ |((m - n * 2 ^ 71 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h5
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 79), le_div_iff₀ (by positivity)]
      exact le_trans (by norm_num) this
  -- the scale
  have hk : |k| ≤ 13 := by
    have hnr : |(n : ℝ)| ≤ 3073 := by
      have := abs_sub_abs_le_abs_sub (n / 256 : ℝ) (val P)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), abs_sub_comm] at this
      linarith only [this, hna, hP]
    have : |n| ≤ 3073 := by exact_mod_cast hnr
    rw [abs_le] at this ⊢; omega
  obtain ⟨fs, vs⟩ := hc.sc k (hk.trans (by norm_num))
  have es : midSc (P + d64 wSH44) c =
      ExecFloat.Binary.ofNatBits (BitVec.ofInt 64 (k * 2 ^ 52) + c).toNat := by
    unfold midSc; rw [hsc]
  rw [es]
  generalize (ExecFloat.Binary.ofNatBits (BitVec.ofInt 64 (k * 2 ^ 52) + c).toNat : Binary64) = sc at *
  rw [mid_idx hidx, ← BitVec.ofNat_add, tabAt_ofNat hlen (by omega) (by norm_num),
    tabAt_ofNat hlen (by omega) (by norm_num)]
  generalize P - (P + d64 wSH44 - d64 wSH44) = a at *
  generalize dh : (SL.run ddOpsE1 [tabW E (2 * j + 1), tabW E (2 * j), a, Pe, Pe]).getD 7 (SL.word 0) = hi
  generalize dl : (SL.run ddOpsE1 [tabW E (2 * j + 1), tabW E (2 * j), a, Pe, Pe]).getD 0 (SL.word 0) = l
  obtain ⟨fi, fl, i1, i2, bl, K⟩ := ddExp_err ft fh fa fQ fQ t1 t2 t3 hτ ha ha0
    (hQ.trans (by norm_num)) (hQ.trans (by norm_num)) dh dl
  have k0 := two_zpow_pos k
  have k1 : (2 : ℝ) ^ k ≤ 2 ^ (13 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (abs_le.1 hk).2
  have k2 : (2 : ℝ) ^ (-13 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (abs_le.1 hk).1
  have κ0 : 0 < κ := by linarith only [hc.lo]
  have K0 : 0 < κ * 2 ^ k := mul_pos κ0 k0
  have K1 : κ * (2 : ℝ) ^ k ≤ 1 * 2 ^ (13 : ℤ) := mul_le_mul hc.hi k1 k0.le (by norm_num)
  have K2 : 1 / 2 * (2 : ℝ) ^ (-13 : ℤ) ≤ κ * 2 ^ k :=
    mul_le_mul hc.lo k2 (two_zpow_pos _).le κ0.le
  norm_num at K1 K2
  have sK : |val sc| ≤ 8192 := by rw [vs, abs_of_pos K0]; exact K1
  obtain ⟨fH, -, -⟩ := rn_mul fi fs (A := 4) (by rw [abs_of_nonneg (by linarith only [i1])]; exact i2) sK
    (by norm_num)
  obtain ⟨fL, -, -⟩ := rn_mul fl fs bl sK (by norm_num)
  -- `hi·sc` is exact
  have vH : val (hi * sc) = val hi * (κ * 2 ^ k) := by
    rw [mul_exact fH, vs]
    obtain ⟨p, hp, p1, p2⟩ := hc.pw
    obtain ⟨m, e, hm, hm1, he⟩ := onGrid_val fi
    have he' : -55 ≤ e := by
      by_contra h
      have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-56 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (m : ℝ) ≤ 2 ^ 53 := by exact_mod_cast ((abs_lt.1 hm1).2).le
      have h3 : val hi ≤ 2 ^ 53 * 2 ^ e := by
        rw [hm]; exact mul_le_mul_of_nonneg_right h2 (two_zpow_pos e).le
      norm_num at h1 h3; linarith only [h1, h3, i1]
    rw [vs, hm, hp, mul_assoc, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    have := (abs_le.1 hk).1
    exact ⟨m, e + (p + k), rfl, hm1, by omega⟩
  have eL := weaken_η (roundAt_err (val l * val sc))
  rw [← mul_val fL, vs] at eL
  -- the exponent
  have e2 := two_pow_near hA
  have eU : κ * 2 ^ k * ((2 : ℝ) ^ ((j : ℝ) / 256) * ((2 : ℝ) ^ val a * (2 : ℝ) ^ val Pe)) =
      κ * (2 : ℝ) ^ (val P + val Pe) := by
    have hnr : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    rw [show val P + val Pe = (k : ℝ) + ((j : ℝ) / 256 + (val a + val Pe)) by rw [va, hnr]; ring,
      Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]
    ring
  have hC : |κ * 2 ^ k * ((2 : ℝ) ^ ((j : ℝ) / 256) * ((2 : ℝ) ^ val a * (2 : ℝ) ^ val Pe)) -
      κ * Real.exp (val x)| ≤ 1 / 2 ^ 94 * (κ * Real.exp (val x)) := by
    rw [eU, ← mul_sub, abs_mul, abs_of_pos κ0]
    have := mul_le_mul_of_nonneg_left e2 κ0.le
    linarith only [this]
  obtain ⟨r1, r2, r3⟩ := mid_real (le_trans (by norm_num) K2) i1 bl K hC
    (mul_pos κ0 (Real.exp_pos _)) eL
  rw [vH]
  refine ⟨fH, fL, r1, ?_, r2, r3⟩
  have := mul_le_mul i2 K1 K0.le (by norm_num)
  exact this.trans (by norm_num)

/-! ## The test -/

theorem wMidG_spec : Fin64 (d64 wMidG) ∧ val (d64 wMidG) = 1 / 2 ^ 69 := by
  have := of_decodes (w := wMidG) (q := 1 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- **The rounding test.** -/
theorem midTest_spec {S T g : Binary64} {Y : ℝ} (fS : Fin64 S) (fT : Fin64 T) (fg : Fin64 g)
    (hS : |val S| ≤ 2 ^ 22) (hT : |val T| ≤ 1) (hg : |val g| ≤ 1)
    (h : |val S + val T - Y| + (|val T| + |val g|) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val g)
    (ht : midTest S T g) : Fin64 (S + (T - g)) ∧ val (S + (T - g)) = Model.roundAt fmt Y := by
  obtain ⟨f1, -, a1⟩ := rn_sub fT fg hT hg (by norm_num)
  obtain ⟨f2, -, a2⟩ := rn_add fT fg hT hg (by norm_num)
  have e1 := weaken_η (roundAt_err (val T - val g))
  have e2 := weaken_η (roundAt_err (val T + val g))
  rw [← sub_val f1] at e1
  rw [← add_val f2] at e2
  have s1 := abs_sub (val T) (val g)
  have s2 := abs_add_le (val T) (val g)
  obtain ⟨g1, -, -⟩ := rn_add fS f1 hS a1 (by norm_num)
  obtain ⟨g2, -, -⟩ := rn_add fS f2 hS a2 (by norm_num)
  have hY := abs_le.1 (le_refl |val S + val T - Y|)
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  norm_num at h e1' e2'
  refine ⟨g1, ?_⟩
  rw [add_val g1]
  exact quickSqueeze g2 (fun fa => add_val fa) (add_val g2) ht le_rfl
    (by linarith only [h, e1'.2, e2'.1, s1, s2, hY.1, hY.2]) (by linarith only [h, e1'.2, s1, hY.2])
    (by linarith only [h, e2'.1, s2, hY.1])

end Mathri.Exp
