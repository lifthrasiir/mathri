/-
`Mathri.Log1p.lpF` keeps its promises for every `x` with `|x| < 2^1000`, in every directed mode:
faithful (`lpF_faithful`), or, with the rounding test, NaN or correctly rounded (`lpF_cr`).

The kernel on `u = 1 + x` reuses the front of the logarithm (`Mathri.Log.lcrLn_front`,
`lcrLg_front`): only `a` gains `c/u`, and `log(1 + x) = log u + log(1 + δ)`, `δ = (1 + x - u)/u`.
-/
module

public import Mathri.Log1p.F64.AnyMode.Fn
public import Mathri.Log.F64.AnyMode.CrSpec
public import Mathri.Log.F64.CR.FastLn
public import Mathri.F64.Directed
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p.AnyMode

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the proofs need of the arguments, for the base `b` with `L = log b`. -/
structure LPOK (A : LPArgs) (L : ℝ) : Prop where
  all : LFAll A.P L
  base : A.e = true → L = 1
  /-- the integer arm's limit and constant -/
  int : A.e = false → ∃ T : ℕ, A.wT.toNat = T * 2 ^ 52 ∧ (T = 1 ∨ T = 3 ∧ 21 / 10 ≤ L) ∧
    L ≤ 3 / 4 * 2 ^ (T - 1) ∧ |(A.C.toNat : ℝ) * L - 2 ^ 63| ≤ 2
  /-- the polynomial, narrow enough for the faithful end -/
  poly : ∃ B φ cE q0 q1 q2 q3 q4 q5 : ℚ, LFPoly A.P (lfG L) 0 B φ cE q0 q1 q2 q3 q4 q5 ∧
    (104 / 10 * (B : ℝ) + φ) * L ≤ 7 ∧ (A.cr = true → decodes A.cE (2 * cE / 2 ^ 53) = true)

private theorem big {y : ℝ} (h : |y| ≤ 2 ^ 1023) : |y| ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast _ _]; exact h

private theorem big' {y : ℝ} (h : |y| ≤ 2 ^ 1010) : |y| ≤ 2 ^ (1023 : ℤ) :=
  big (h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-- The constants of the base. -/
theorem lp_consts {P : LFWords} {L : ℝ} (h : LFAll P L) :
    ∃ c0h c0l : ℚ, Fin64 (d64 P.c0h) ∧ val (d64 P.c0h) = c0h ∧ Fin64 (d64 P.c0l) ∧
      val (d64 P.c0l) = c0l ∧ 69 / 100 ≤ L ∧ L ≤ 24 / 10 ∧ 4 / 10 ≤ (c0h : ℝ) ∧
      (c0h : ℝ) ≤ 3 / 2 ∧ |(c0l : ℝ)| ≤ 1 / 2 ^ 53 ∧ |((c0h : ℝ) + c0l) - 1 / L| ≤ 1 / 2 ^ 98 := by
  obtain ⟨⟨_, _, _, _, c0h, c0l, hI⟩, -⟩ := h
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, hcl, hc0, hc1⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨-, d3⟩, d4⟩ := hd
  obtain ⟨fc, vc⟩ := of_decodes d3
  obtain ⟨fcl, vcl⟩ := of_decodes d4
  refine ⟨c0h, c0l, fc, vc, fcl, vcl, hL1, hL2, hc0, hc1, hcl, ?_⟩
  have e : ((c0h : ℝ) + c0l) - 1 / L = (((c0h : ℝ) + c0l) * L - 1) / L := by field_simp
  rw [e, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  linarith only [hc, hL1]

/-! ## The words -/

theorem ax_toNat (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x

theorem abs_lt_of_ax {x : Binary64} (hx : Fin64 x) {T : ℕ} (hT : 1 ≤ T)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < T * 2 ^ 52) :
    |val x| < 2 ^ ((T : ℤ) - 1023) :=
  abs_lt_of_word hx hT (by omega)

theorem le_abs_of_ax {x : Binary64} (hx : Fin64 x) {T : ℕ} (hT : 1 ≤ T) (hT' : T < 2048)
    (h : T * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    2 ^ ((T : ℤ) - 1023) ≤ |val x| :=
  (le_abs_of_word hx hT (by
    have := (fin_iff_word64 x).1 hx
    omega)).1

/-! ## `|x| < 2^-8`: the kernel on `x` -/

theorem lp_small (m : Mode) {A : LPArgs} {L : ℝ} (hA : LPOK A L) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 / 2 ^ 56 ≤ |val x|) (h2 : |val x| ≤ 1 / 2 ^ 8) :
    LCRFront L x (d64 0) (lcrT m A.e A.P x)
      (lcrA m A.e A.P x (d64 0) (lcrT m A.e A.P x)) (Real.log (1 + val x) / L) := by
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v0
  have hv : |val x| ≤ 23 / 4000 := h2.trans (by norm_num)
  have ax := abs_nonneg (val x)
  have hsq : val x * val x ≤ |val x| * (1 / 2 ^ 8) := by
    rw [← abs_mul_abs_self (val x)]; exact mul_le_mul_of_nonneg_left h2 ax
  have hsg : ∃ n : ℤ, val (d64 0) = n * 2 ^ (-42 : ℤ) := ⟨0, by rw [v0]; simp⟩
  have hsb : |val (d64 0)| ≤ 1100 := by rw [v0]; norm_num
  cases he : A.e
  swap
  · have hL := hA.base he
    subst hL
    simp only [lcrT, lcrA, ↓reduceIte, div_one]
    have e : val (d64 0) + val x + val (d64 0) + lfG 1 (val x) - Real.log (1 + val x) = 0 := by
      rw [v0, lfG]; ring
    have h60 : (1 : ℝ) / 2 ^ 60 ≤ |val x| := le_trans (by norm_num) h1
    refine ⟨hx, f0, hx, f0, hv, hsg, hsb, h2.trans (by norm_num), .inl v0, ?_, ?_, ?_, ?_⟩
    · rw [v0, zero_add]; exact h60
    · rw [v0, zero_add]; linarith only [hsq, ax]
    · rw [v0, zero_add, abs_zero]; positivity
    · rw [e, abs_zero]; positivity
  · obtain ⟨c0h, c0l, fc, vc, fcl, vcl, hL1, hL2, hc0, hc1, hcl, hc⟩ := lp_consts hA.all
    have hL0 : 0 < L := by linarith only [hL1]
    simp only [lcrT, lcrA, Bool.false_eq_true, ↓reduceIte]
    have hcv : |val (d64 A.P.c0h)| ≤ 3 / 2 := by
      rw [vc, abs_of_nonneg (by linarith only [hc0])]; exact hc1
    have b1 : |val x * val (d64 A.P.c0h)| ≤ |val x| * (3 / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcv ax
    have b1' : |val x * val (d64 A.P.c0h)| ≤ 1 := b1.trans (by linarith only [h2])
    obtain ⟨ft, rt⟩ := lcr_mul m hx fc (b1'.trans (by norm_num))
    set t := ExecFloat.Binary.mul x (d64 A.P.c0h) m with htd
    have hex := twoProdM' m hx fc (le_trans b1' (one_le_zpow₀ (by norm_num) (by norm_num))) (by
      right
      refine ⟨le_trans (by norm_num) h1, ?_⟩
      rw [vc, abs_of_nonneg (by linarith only [hc0])]
      exact le_trans (by norm_num) hc0)
    obtain ⟨-, ftl, vtl⟩ := hex
    set tl := ExecFloat.Binary.fma x (d64 A.P.c0h) (-t) m with htld
    rw [vc] at rt vtl b1
    have rt' : |val t - val x * (c0h : ℝ)| ≤ |val x * (c0h : ℝ)| / 2 ^ 52 + 1 / 2 ^ 199 := rt
    have htl : |val tl| ≤ |val x| / 2 ^ 51 + 1 / 2 ^ 199 := by
      rw [vtl, abs_sub_comm]; linarith only [rt', b1, ax]
    have hcl' : |val x * (c0l : ℝ)| ≤ |val x| / 2 ^ 53 := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hcl ax
      linarith only [this]
    obtain ⟨fm, rm⟩ := lcr_fma m (A := 1) (B := 1) (C := 1) hx fcl f0
      (h2.trans (by norm_num)) (by rw [vcl]; exact hcl.trans (by norm_num))
      (by rw [v0]; norm_num) (by norm_num)
    rw [vcl, v0, add_zero] at rm
    set mm := ExecFloat.Binary.fma x (d64 A.P.c0l) (d64 0) m with hmmd
    have em := rm.abs_le hcl'
    have bmm : |val mm| ≤ |val x| / 2 ^ 52 + 1 / 2 ^ 199 := by linarith only [em.2, ax]
    have btm : |val tl + val mm| ≤ |val x| / 2 ^ 50 + 1 / 2 ^ 198 := by
      have := abs_add_le (val tl) (val mm)
      linarith only [this, htl, bmm, ax]
    obtain ⟨fa, ra⟩ := lcr_add m ftl fm (by exact btm.trans (by linarith only [h2]))
    set a := ExecFloat.Binary.add tl mm m with had
    have ea := ra.abs_le btm
    have ba : |val a| ≤ |val x| / 2 ^ 49 + 1 / 2 ^ 197 := by linarith only [ea.2, ax]
    have hvc : |val x * (c0h : ℝ)| = |val x| * c0h := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hc0] : (0 : ℝ) ≤ c0h)]
    have htlo : |val x| * (399 / 1000) ≤ |val t| := by
      have h3 := abs_sub_abs_le_abs_sub (val x * (c0h : ℝ)) (val t)
      rw [abs_sub_comm (val x * (c0h : ℝ))] at h3
      rw [hvc] at h3 rt'
      have h4 := mul_le_mul_of_nonneg_left hc0 ax
      have h5 := mul_le_mul_of_nonneg_left hc1 ax
      linarith only [h3, rt', h4, h5, h1]
    have htb : |val t| ≤ 1 := by
      have h3 := abs_sub_abs_le_abs_sub (val t) (val x * (c0h : ℝ))
      linarith only [h3, rt', b1, h2, ax]
    have h58 : 1 / 2 ^ 60 ≤ |val t| := by linarith only [htlo, h1]
    have ez : val (d64 0) + val t = val t := by rw [v0, zero_add]
    refine ⟨hx, f0, ft, fa, hv, hsg, hsb, htb, .inl v0, by rw [ez]; exact h58, ?_, ?_, ?_⟩
    · rw [ez]; linarith only [hsq, htlo, ax]
    · rw [ez]; linarith only [ba, htlo, h1]
    rw [ez]
    have e : val t + val a + lfG L (val x) - Real.log (1 + val x) / L =
        (val a - (val tl + val mm)) + (val mm - val x * c0l) +
          val x * (((c0h : ℝ) + c0l) - 1 / L) := by
      rw [vtl, lfG]; field_simp; ring
    have d3 : |val x * (((c0h : ℝ) + c0l) - 1 / L)| ≤ |val x| / 2 ^ 98 := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hc ax
      linarith only [this]
    rw [e]
    have a1 := abs_add_le ((val a - (val tl + val mm)) + (val mm - val x * c0l))
      (val x * (((c0h : ℝ) + c0l) - 1 / L))
    have a2 := abs_add_le (val a - (val tl + val mm)) (val mm - val x * c0l)
    linarith only [a1, a2, ea.1, em.1, d3, htlo, h1, ax]

/-! ## `u = 1 + x` -/

private theorem onGrid_sterbenz {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h1 : u ≤ 2 * v)
    (h2 : v ≤ 2 * u) : OnGrid (u - v) := by
  rw [← sterbenz hu hv h1 h2]; exact onGrid_roundAt _

/-- What `u` and `c` are. -/
private theorem lp_uc (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (h2 : 1 / 2 ^ 8 ≤ |val x|) (h3 : |val x| ≤ 2 ^ 1000) :
    Fin64 (lpU m x) ∧ 1 / 2 ^ 53 ≤ val (lpU m x) ∧ val (lpU m x) ≤ 2 ^ 1001 ∧ val (lpU m x) ≠ 1 ∧
      |1 + val x - val (lpU m x)| ≤ (1 + val x) / 2 ^ 52 ∧
      Fin64 (lpC m x) ∧ |val (lpC m x) - (1 + val x - val (lpU m x))| ≤
        |1 + val x - val (lpU m x)| / 2 ^ 52 + 1 / 2 ^ 199 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at v1
  have h3' := abs_le.1 h3
  have h1000 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have e1001 : (2 : ℝ) ^ 1001 = 2 * 2 ^ 1000 := by rw [pow_succ]; ring
  have hge : 1 / 2 ^ 53 ≤ 1 + val x := by
    rcases le_or_gt (val x) (-(1 / 2)) with h | h
    · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-1) (by
        rw [abs_of_nonpos (by linarith only [h]), show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
        linarith only [h])
      rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hn
      have : -(2 ^ 53 : ℤ) < n := by
        have h' : -(2 ^ 53 : ℝ) < n := by
          rw [hn] at h1
          linarith only [h1]
        exact_mod_cast h'
      have h' : -(2 ^ 53 : ℝ) + 1 ≤ n := by exact_mod_cast this
      rw [hn]; linarith only [h']
    · linarith only [h]
  have hle : 1 + val x ≤ 2 ^ 1001 := by linarith only [h3'.2, h1000, e1001]
  have hsum : |val x + val (d64 wOne64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1]
    refine big' ?_
    rw [abs_of_nonneg (by linarith only [hge])]
    refine le_trans (by linarith only [hle]) (pow_le_pow_right₀ (by norm_num) (by norm_num :
      1001 ≤ 1010))
  obtain ⟨fu, vu⟩ := addM_spec m hx f1 hsum
  rw [v1, add_comm (val x)] at vu
  change Fin64 (lpU m x) at fu
  change val (lpU m x) = _ at vu
  have g53 : OnGrid ((1 : ℝ) / 2 ^ 53) := by
    have := onGrid_of_int 1 (-53) (by norm_num) (by norm_num)
    rwa [show ((1 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have g1001 : OnGrid ((2 : ℝ) ^ 1001) := by
    have := onGrid_of_int 1 1001 (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul, show (2 : ℝ) ^ (1001 : ℤ) = 2 ^ 1001 from zpow_natCast _ _] at this
  have mono : ∀ {a b : ℝ}, a ≤ b → Model.roundAt fmt a m ≤ Model.roundAt fmt b m :=
    fun h => Model.roundAt_mono fmt h m
  have ulo : 1 / 2 ^ 53 ≤ val (lpU m x) := by
    rw [vu, ← roundAtM_of_onGrid m g53]; exact mono hge
  have uhi : val (lpU m x) ≤ 2 ^ 1001 := by
    rw [vu, ← roundAtM_of_onGrid m g1001]; exact mono hle
  have une : val (lpU m x) ≠ 1 := by
    have g : ∀ n : ℤ, |n| < 2 ^ 53 → OnGrid ((n : ℝ) * 2 ^ (-8 : ℤ)) := fun n hn =>
      onGrid_of_int n (-8) hn (by norm_num)
    rcases le_abs.1 h2 with h | h
    · have gp : OnGrid (1 + 1 / 2 ^ 8 : ℝ) := by
        have := g 257 (by norm_num)
        rwa [show ((257 : ℤ) : ℝ) * 2 ^ (-8 : ℤ) = 1 + 1 / 2 ^ 8 by norm_num] at this
      have : 1 + 1 / 2 ^ 8 ≤ val (lpU m x) := by
        rw [vu, ← roundAtM_of_onGrid m gp]; exact mono (by linarith only [h])
      intro hc; rw [hc] at this; norm_num at this
    · have gp : OnGrid (1 - 1 / 2 ^ 8 : ℝ) := by
        have := g 255 (by norm_num)
        rwa [show ((255 : ℤ) : ℝ) * 2 ^ (-8 : ℤ) = 1 - 1 / 2 ^ 8 by norm_num] at this
      have : val (lpU m x) ≤ 1 - 1 / 2 ^ 8 := by
        rw [vu, ← roundAtM_of_onGrid m gp]; exact mono (by linarith only [h])
      intro hc; rw [hc] at this; norm_num at this
  have herr : |1 + val x - val (lpU m x)| ≤ (1 + val x) / 2 ^ 52 := by
    have hpos : 0 ≤ 1 + val x := le_trans (by positivity) hge
    have := roundAtM_relErr m (z := 1 + val x) (by
      rw [abs_of_nonneg hpos]
      refine le_trans ?_ hge
      rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [← vu, abs_sub_comm, abs_of_nonneg hpos,
      show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at this
    linarith only [this]
  -- `c`
  have hD : |1 + val x - val (lpU m x)| ≤ 2 ^ 1000 := by
    refine herr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ 2 ^ 52 by norm_num)
      (show (0 : ℝ) ≤ 2 ^ 1000 by positivity)
    linarith only [this, h3'.2, h1000]
  have big1000 : ∀ {y : ℝ}, |y| ≤ 2 ^ 1000 → |y| ≤ 2 ^ (1023 : ℤ) := fun h =>
    big' (h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have key : Fin64 (lpC m x) ∧ val (lpC m x) =
      Model.roundAt fmt (1 + val x - val (lpU m x)) m := by
    have gx := onGrid_val hx
    have g1 : OnGrid (1 : ℝ) := by
      have := onGrid_int 1 (by norm_num); rwa [Int.cast_one] at this
    have gu := onGrid_val fu
    unfold lpC
    split
    · rename_i hlt
      rw [ax_toNat] at hlt
      have hx1 : |val x| < 1 := by
        have := abs_lt_of_ax hx (T := 1023) (by norm_num)
          (lt_of_lt_of_le hlt (by decide +kernel))
        simpa using this
      have hx1' := abs_lt.1 hx1
      have gu1 : OnGrid (val (lpU m x) - 1) := by
        rcases le_or_gt (-(1 / 2)) (val x) with h | h
        · have gh : OnGrid (1 / 2 : ℝ) := by
            have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
            rwa [show ((1 : ℤ) : ℝ) * 2 ^ (-1 : ℤ) = 1 / 2 by norm_num] at this
          have g2 : OnGrid (2 : ℝ) := by
            have := onGrid_int 2 (by norm_num); rwa [Int.cast_ofNat] at this
          have l : 1 / 2 ≤ val (lpU m x) := by
            rw [vu, ← roundAtM_of_onGrid m gh]; exact mono (by linarith only [h])
          have r : val (lpU m x) ≤ 2 := by
            rw [vu, ← roundAtM_of_onGrid m g2]; exact mono (by linarith only [hx1'.2])
          exact onGrid_sterbenz gu g1 (by linarith only [r]) (by linarith only [l])
        · have g1x : OnGrid (1 + val x) := by
            have := onGrid_sterbenz g1 (onGrid_neg gx) (by linarith only [h])
              (by linarith only [hx1'.1])
            rwa [sub_neg_eq_add] at this
          rw [vu, roundAtM_of_onGrid m g1x, add_sub_cancel_left]; exact gx
      obtain ⟨fa, va⟩ := subM_exact m fu f1 (by
        rw [v1]
        refine big1000 ?_
        have l := ulo
        have r : val (lpU m x) ≤ 2 := by
          have g2 : OnGrid (2 : ℝ) := by
            have := onGrid_int 2 (by norm_num); rwa [Int.cast_ofNat] at this
          rw [vu, ← roundAtM_of_onGrid m g2]; exact mono (by linarith only [hx1'.2])
        have : (0 : ℝ) ≤ 1 / 2 ^ 53 := by positivity
        rw [abs_le]
        exact ⟨by linarith only [l, this, h1000], by linarith only [r, h1000]⟩)
        (by rw [v1]; exact gu1)
      rw [v1] at va
      have e : val x - (val (lpU m x) - 1) = 1 + val x - val (lpU m x) := by ring
      obtain ⟨fc, vc⟩ := subM_spec m hx fa (by rw [va, e]; exact big1000 hD)
      rw [va, e] at vc
      exact ⟨fc, vc⟩
    · rename_i hlt
      rw [ax_toNat] at hlt
      have hx1 : 1 ≤ val x := by
        have := le_abs_of_ax hx (T := 1023) (by norm_num) (by norm_num)
          (le_trans (by decide +kernel) (not_lt.1 hlt))
        simp only [Nat.cast_ofNat, sub_self, zpow_zero] at this
        rcases le_abs.1 this with h | h
        · exact h
        · linarith only [h, h1]
      have g2x : OnGrid (2 * val x) := by
        obtain ⟨n, e, h, hn, he⟩ := gx
        exact ⟨n, e + 1, by rw [h, zpow_add_one₀ (by norm_num)]; ring, hn, by omega⟩
      have l : val x ≤ val (lpU m x) := by
        rw [vu]
        conv_lhs => rw [← roundAtM_of_onGrid m gx]
        exact mono (by linarith only [])
      have r : val (lpU m x) ≤ 2 * val x := by
        rw [vu, ← roundAtM_of_onGrid m g2x]; exact mono (by linarith only [hx1])
      have gux : OnGrid (val (lpU m x) - val x) :=
        onGrid_sterbenz gu gx r (by linarith only [l, hx1])
      obtain ⟨fa, va⟩ := subM_exact m fu hx (big1000 (by
        rw [abs_of_nonneg (by linarith only [l])]
        linarith only [r, l, h3'.2])) gux
      have e : 1 - (val (lpU m x) - val x) = 1 + val x - val (lpU m x) := by ring
      obtain ⟨fc, vc⟩ := subM_spec m f1 fa (by rw [va, v1, e]; exact big1000 hD)
      rw [va, v1, e] at vc
      exact ⟨fc, vc⟩
  refine ⟨fu, ulo, uhi, une, herr, key.1, ?_⟩
  rw [key.2]
  have := roundAtM_err m (1 + val x - val (lpU m x))
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by
    rw [η, show (1 : ℝ) / 2 ^ 199 = 2 ^ (-199 : ℤ) by norm_num,
      show (2 : ℝ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
        rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at this
  linarith only [this, hη]

/-! ## The kernel on `u` -/

theorem log_near {y : ℝ} (hy : |y| ≤ 1 / 2 ^ 6) :
    |Real.log (1 + y) - y| ≤ 102 / 100 * (y * y) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by
    rw [abs_neg]; exact lt_of_le_of_lt hy (by norm_num)) 1
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, pow_one,
    div_one, sub_neg_eq_add, abs_neg, Nat.reduceAdd, sq_abs] at h
  rw [show -y + Real.log (1 + y) = Real.log (1 + y) - y by ring] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith only [hy])]
  have := mul_le_mul_of_nonneg_left hy (mul_self_nonneg y)
  linarith only [this, mul_self_nonneg y]

/-- `|log(1 + x)| ≥ 1/257` away from zero. -/
theorem log1p_big {x : ℝ} (h1 : -1 < x) (h2 : 1 / 2 ^ 8 ≤ |x|) :
    1 / 257 ≤ |Real.log (1 + x)| := by
  rcases le_abs.1 h2 with h | h
  · have a : (1 : ℝ) / 257 ≤ Real.log (1 + 1 / 2 ^ 8) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by norm_num))
      norm_num
    have b := Real.log_le_log (by norm_num) (show (1 : ℝ) + 1 / 2 ^ 8 ≤ 1 + x by
      linarith only [h])
    exact (a.trans b).trans (le_abs_self _)
  · have a := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith only [h1])
    have b : 1 / 257 ≤ (1 : ℝ) / 2 ^ 8 := by norm_num
    exact le_trans (by linarith only [a, b, h]) (neg_le_abs _)

theorem lp_big (m : Mode) {A : LPArgs} {L : ℝ} (hA : LPOK A L) {x : Binary64}
    (hx : Fin64 x) (h1 : -1 < val x) (h2 : 1 / 2 ^ 8 ≤ |val x|) (h3 : |val x| ≤ 2 ^ 1000) :
    LCRFront L (lcrV m A.P (lpU m x)) (lcrS m A.P (lpU m x))
      (lcrT m A.e A.P (lcrV m A.P (lpU m x))) (lpA A m x) (Real.log (1 + val x) / L) := by
  obtain ⟨fu, ulo, uhi, une, herr, fc, hc⟩ := lp_uc m hx h1 h2 h3
  obtain ⟨c0h, c0l, fch, vch, -, -, hL1, hL2, hc0, hc1, hcl, hcc⟩ := lp_consts hA.all
  have hL0 : 0 < L := by linarith only [hL1]
  have un : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (lpU m x) := by
    refine le_trans ?_ ulo
    rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have u0 : 0 < val (lpU m x) := lt_of_lt_of_le (by positivity) ulo
  -- the front on `u`
  obtain ⟨a0, ha0, F, hY0, ha0b⟩ : ∃ a0, a0 = lcrA m A.e A.P (lcrV m A.P (lpU m x))
        (lcrLo m A.P (lpU m x)) (lcrT m A.e A.P (lcrV m A.P (lpU m x))) ∧
      LCRFront L (lcrV m A.P (lpU m x)) (lcrS m A.P (lpU m x))
        (lcrT m A.e A.P (lcrV m A.P (lpU m x))) a0 (Real.log (val (lpU m x)) / L) ∧
      |val (lcrS m A.P (lpU m x)) + val (lcrT m A.e A.P (lcrV m A.P (lpU m x))) + val a0 +
        lfG L (val (lcrV m A.P (lpU m x))) - Real.log (val (lpU m x)) / L| ≤
          |val (lcrS m A.P (lpU m x)) + val (lcrT m A.e A.P (lcrV m A.P (lpU m x)))| / 2 ^ 70 ∧
      |val a0| ≤
        |val (lcrS m A.P (lpU m x)) + val (lcrT m A.e A.P (lcrV m A.P (lpU m x)))| / 2 ^ 24 := by
    refine ⟨_, rfl, ?_⟩
    cases he : A.e
    · exact lcrLg_front m hA.all fu un une
    · have hL := hA.base he
      subst hL
      simp only [lcrT, lcrA, ↓reduceIte, div_one]
      exact lcrLn_front m hA.all fu un une
  set u := lpU m x with hud
  set v := lcrV m A.P u
  set s := lcrS m A.P u
  set t := lcrT m A.e A.P v
  set st := val s + val t with hst
  -- `δ` and `d`
  set δ := (1 + val x - val u) / val u with hδ
  have hδb : |δ| ≤ 1 / 2 ^ 51 := by
    rw [hδ, abs_div, abs_of_pos u0, div_le_iff₀ u0]
    have := (le_abs_self _).trans herr
    have := abs_le.1 herr
    linarith only [herr, this.2, u0]
  have hcu : |val (lpC m x) / val u - δ| ≤ |δ| / 2 ^ 52 + 1 / 2 ^ 146 := by
    rw [hδ, div_sub_div_same, abs_div, abs_div, abs_of_pos u0, div_le_iff₀ u0]
    refine hc.trans ?_
    have e : (|1 + val x - val u| / val u / 2 ^ 52 + 1 / 2 ^ 146) * val u =
        |1 + val x - val u| / 2 ^ 52 + val u / 2 ^ 146 := by field_simp
    rw [e]
    linarith only [ulo]
  have hcub : |val (lpC m x) / val u| ≤ 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (val (lpC m x) / val u) δ
    linarith only [this, hcu, hδb]
  obtain ⟨fd, rd⟩ := divM_err m fc fu u0.ne' (le_trans hcub (le_trans (by norm_num)
    (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023))))
  set d := ExecFloat.Binary.div (lpC m x) u m with hdd
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by
    rw [η, show (1 : ℝ) / 2 ^ 199 = 2 ^ (-199 : ℤ) by norm_num,
      show (2 : ℝ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
        rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at rd
  have hdδ : |val d - δ| ≤ 1 / 2 ^ 101 := by
    have := abs_sub_le (val d) (val (lpC m x) / val u) δ
    linarith only [this, rd, hcu, hcub, hδb, hη]
  have hdb : |val d| ≤ 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (val d) δ
    linarith only [this, hdδ, hδb]
  -- `D`
  obtain ⟨D, hD, fD, hDδ, hDb⟩ : ∃ D, D = (if A.e then d else
        ExecFloat.Binary.mul d (d64 A.P.c0h) m) ∧ Fin64 D ∧ |val D - δ / L| ≤ 1 / 2 ^ 99 ∧
      |val D| ≤ 1 / 2 ^ 49 := by
    refine ⟨_, rfl, ?_⟩
    cases he : A.e
    swap
    · have hL := hA.base he
      subst hL
      simp only [↓reduceIte, div_one]
      exact ⟨fd, hdδ.trans (by norm_num), hdb.trans (by norm_num)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcv : |val (d64 A.P.c0h)| ≤ 3 / 2 := by
        rw [vch, abs_of_nonneg (by linarith only [hc0])]; exact hc1
      have b1 : |val d * val (d64 A.P.c0h)| ≤ |val d| * (3 / 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcv (abs_nonneg _)
      obtain ⟨ft, rt⟩ := lcr_mul m fd fch (b1.trans (by linarith only [hdb]))
      have et := rt.abs_le b1
      rw [vch] at et
      have hch : |(c0h : ℝ) - 1 / L| ≤ 1 / 2 ^ 52 := by
        have := abs_sub_le (c0h : ℝ) (c0h + c0l) (1 / L)
        rw [show (c0h : ℝ) - (c0h + c0l) = -c0l by ring, abs_neg] at this
        linarith only [this, hcl, hcc]
      have hiL : |1 / L| ≤ 3 / 2 := by
        rw [abs_of_pos (by positivity), div_le_iff₀ hL0]; linarith only [hL1]
      have e2 : val d * (c0h : ℝ) - δ / L =
          val d * ((c0h : ℝ) - 1 / L) + (val d - δ) * (1 / L) := by ring
      have b2 : |val d * (c0h : ℝ) - δ / L| ≤ 1 / 2 ^ 100 := by
        rw [e2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have x1 := mul_le_mul hdb hch (abs_nonneg _) (by norm_num)
        have x2 := mul_le_mul hdδ hiL (abs_nonneg _) (by norm_num)
        linarith only [x1, x2]
      refine ⟨ft, ?_, ?_⟩
      · have := abs_sub_le (val (ExecFloat.Binary.mul d (d64 A.P.c0h) m)) (val d * c0h) (δ / L)
        linarith only [this, et.1, b2, hdb]
      · linarith only [et.2, hdb]
  -- `a`
  have hst0 := abs_nonneg st
  have hA' : lpA A m x = ExecFloat.Binary.add a0 D m := by
    rw [ha0, hD]; rfl
  have hstb : |st| ≤ 1101 := by
    have := abs_add_le (val s) (val t)
    linarith only [this, F.hsb, F.htb]
  have haD : |val a0 + val D| ≤ |st| / 2 ^ 24 + 1 / 2 ^ 49 := by
    have := abs_add_le (val a0) (val D)
    linarith only [this, ha0b, hDb]
  obtain ⟨fa, ra⟩ := lcr_add m F.fa fD (haD.trans (by linarith only [hstb]))
  have ea := ra.abs_le haD
  -- `Y`
  have hlog : Real.log (1 + val x) = Real.log (val u) + Real.log (1 + δ) := by
    have h0 : 0 < 1 + δ := by
      have := abs_le.1 hδb
      linarith only [this.1, show (1 : ℝ) / 2 ^ 51 < 1 by norm_num]
    rw [← Real.log_mul u0.ne' h0.ne']
    congr 1
    rw [hδ]; field_simp; ring
  have hlδ : |(Real.log (1 + δ) - δ) / L| ≤ 1 / 2 ^ 100 := by
    have h := log_near (hδb.trans (by norm_num))
    have h2' : δ * δ ≤ 1 / 2 ^ 51 * (1 / 2 ^ 51) := by
      rw [← abs_mul_abs_self δ]; exact mul_le_mul hδb hδb (abs_nonneg _) (by norm_num)
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    linarith only [h, h2', hL1]
  -- the size of `s + t`
  have hGv : |lfG L (val v)| ≤ |st| / 16 := by
    have hv' := F.hv
    have h := log_near (show |val v| ≤ 1 / 2 ^ 6 from hv'.trans (by norm_num))
    have hvM := F.hvM
    rw [← hst] at hvM
    rw [lfG, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL1 hst0
    linarith only [h, hvM, this, hst0]
  have hY9 : 1 / 2 ^ 11 ≤ |st| := by
    have h9 := log1p_big h1 h2
    have hYL : 1 / 2 ^ 11 * (12 / 10) ≤ |Real.log (1 + val x) / L| := by
      rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
      linarith only [h9, hL2]
    have e : Real.log (1 + val x) / L =
        Real.log (val u) / L + (δ / L + (Real.log (1 + δ) - δ) / L) := by
      rw [hlog]; ring
    have hδL : |δ / L| ≤ 1 / 2 ^ 50 := by
      rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      linarith only [hδb, hL1]
    have hu : |Real.log (val u) / L| ≤ |st| * (11 / 10) := by
      have e2 : Real.log (val u) / L =
          -(st + val a0 + lfG L (val v) - Real.log (val u) / L) +
            (st + val a0 + lfG L (val v)) := by
        ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have t1 := abs_add_le (st + val a0) (lfG L (val v))
      have t2 := abs_add_le st (val a0)
      linarith only [t1, t2, hY0, ha0b, hGv, hst0]
    rw [e] at hYL
    have t1 := abs_add_le (Real.log (val u) / L) (δ / L + (Real.log (1 + δ) - δ) / L)
    have t2 := abs_add_le (δ / L) ((Real.log (1 + δ) - δ) / L)
    linarith only [hYL, t1, t2, hu, hδL, hlδ]
  rw [hA']
  set a := ExecFloat.Binary.add a0 D m with had
  have baa : |val a| ≤ |st| / 2 ^ 22 := by linarith only [ea.2, hY9, hst0]
  have hY : |st + val a + lfG L (val v) - Real.log (1 + val x) / L| ≤
      |st| / 2 ^ 70 + |st| / 2 ^ 75 := by
    have e : st + val a + lfG L (val v) - Real.log (1 + val x) / L =
        (st + val a0 + lfG L (val v) - Real.log (val u) / L) + (val a - (val a0 + val D)) +
          (val D - δ / L) - (Real.log (1 + δ) - δ) / L := by
      rw [hlog]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have t1 := abs_add_le ((st + val a0 + lfG L (val v) - Real.log (val u) / L) +
      (val a - (val a0 + val D))) (val D - δ / L)
    have t2 := abs_add_le (st + val a0 + lfG L (val v) - Real.log (val u) / L)
      (val a - (val a0 + val D))
    linarith only [t1, t2, hY0, ea.1, hDδ, hlδ, hY9, hst0]
  exact ⟨F.fv, F.fs, F.ft, fa, F.hv, F.hsg, F.hsb, F.htb, F.hts, F.hM0, F.hvM, baa, hY⟩

/-! ## The ends of the kernel -/

/-- `v²` against the head of a front, from `v²` against the result. -/
theorem lp_sq {L ℓ : ℝ} (hL1 : 69 / 100 ≤ L) {v s t a : Binary64} (F : LCRFront L v s t a (ℓ / L))
    (h : 72 * (val v * val v) ≤ |ℓ|) : 70 * (val v * val v) ≤ L * |val s + val t| := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hY := F.hY
  have g := log_near (F.hv.trans (by norm_num : (23 : ℝ) / 4000 ≤ 1 / 2 ^ 6))
  have W0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hℓ : |ℓ| = L * |ℓ / L| := by rw [abs_div, abs_of_pos hL0]; field_simp
  have hG : L * |lfG L (val v)| = |Real.log (1 + val v) - val v| := by
    rw [lfG, abs_div, abs_of_pos hL0]; field_simp
  have k : |ℓ / L| ≤ |val s + val t| * (101 / 100) + |lfG L (val v)| := by
    have k1 := abs_sub_abs_le_abs_sub (ℓ / L) (val s + val t + val a + lfG L (val v))
    rw [abs_sub_comm] at k1
    have k2 := abs_add_le (val s + val t + val a) (lfG L (val v))
    have k3 := abs_add_le (val s + val t) (val a)
    linarith only [k1, k2, k3, hY, F.ha, abs_nonneg (val s + val t)]
  have k' := mul_le_mul_of_nonneg_left k hL0.le
  rw [← hℓ, mul_add, hG, ← mul_assoc] at k'
  linarith only [k', g, h, W0]

/-- The end on a front: with the test, or moved against the rounding. -/
theorem lpEnd_spec (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {A : LPArgs}
    {L : ℝ} {B φ cE q0 q1 q2 q3 q4 q5 : ℚ} (hL0 : 0 < L)
    (hQ : LFPoly A.P (lfG L) 0 B φ cE q0 q1 q2 q3 q4 q5)
    (hcE : A.cr = true → decodes A.cE (2 * cE / 2 ^ 53) = true)
    (hB : (104 / 10 * (B : ℝ) + φ) * L ≤ 7) {v s t a : Binary64} {Y : ℝ} (F : LCRFront L v s t a Y)
    (hs : 70 * (val v * val v) ≤ L * |val s + val t|) :
    (A.cr = true → lpEnd A m v s t a = altNaN64 ∨ IsRound m Y (lpEnd A m v s t a)) ∧
      (A.cr = false → Fin64 (lpEnd A m v s t a) ∧ |val (lpEnd A m v s t a) - Y| ≤ ulp Y) := by
  constructor
  · intro h
    simp only [lpEnd, h, ↓reduceIte]
    exact (lcrEnd_spec m hQ F).1 (hcE h)
  · intro h
    simp only [lpEnd, h, Bool.false_eq_true, ↓reduceIte]
    refine lcrBias_spec hm hQ F (le_of_mul_le_mul_right ?_ hL0)
    have := mul_le_mul_of_nonneg_right hB (mul_self_nonneg (val v))
    linarith only [this, hs]

end Mathri.Log1p.AnyMode
