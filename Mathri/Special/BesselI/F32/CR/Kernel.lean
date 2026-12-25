/-
The binary64 that `i0f` and `i1f` round or take the ends of (`Mathri.Special.Sech.zOf` of `Mathri.Special.BesselI.besK`)
lies in the cell of the function on the 25-bit grid (`Mathri.Cbrt.F32.CellOf`) for every finite `x ≠ 0` below
the overflow threshold (`bes_cell`).

* From `2^-12` on the kernel is within the axioms' margin (`besK_err`): `2^-47` below 8, where at most 20
  terms are taken, and `2^-45` from there on. So it is in the cell the axiom gives; a listed input's
  binary64 lies in the cell listed for `|x|` (`RecipOK`, checked) (`near_cell`).
* Below `2^-12`, `1 < I₀ x < 1 + 2^-24`, and `1 + 2^-40` lies there too; `|x|/2 < |I₁ x| < (|x|/2)·(1 + 2^-25)`,
  and so does `(|x|/2)·(1 + 2^-28)`; `|x|/2` is a point of the grid and the next is not nearer than that
  (`half_cell`).
-/
module

public import Mathri.Special.BesselI.F32.CR.TMD
public import Mathri.Special.BesselI.F32.CR.Fn
public import Mathri.Special.BesselI.F32.Spec
public import Mathri.Special.Sech.F32.Kernel
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselI

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64 Mathri.CellPoly
open Mathri.F32 (g25 wordAbs32 wordOf)
open Mathri.Cbrt.F32 (CellOf)
open Mathri.TMD (BesCell besMargin)
open Mathri.Special.Sech (RecipOK zOf zOf_out neg_iff_word' const_cell g25_c2)

set_option exponentiation.threshold 2000

/-- **The kernel within `μ·|F x|`** of a value whose cell the axiom gives, or the listed binary64. -/
theorem near_cell {F : ℝ → ℝ} {odd : Bool} {K : Sech.Ker} {X near : List (ℕ × ℕ)} {μ : ℝ}
    (hμ : 0 < μ ∧ μ ≤ 1 / 2 ^ 45) (ok : RecipOK odd K X near)
    (hF : ∀ v, v ≠ 0 → |F v| = F |v| ∧ (F v < 0 ↔ (odd = true ∧ v < 0)))
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hc : match near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
      | some n => g25 n < F |F32.val x| ∧ F |F32.val x| < g25 (n + 1)
      | none => ∃ n : ℕ, g25 n < F |F32.val x| - μ * F |F32.val x| ∧
          F |F32.val x| + μ * F |F32.val x| < g25 (n + 1))
    (hpos : 0 < F |F32.val x|) (hmax : F |F32.val x| ≤ 2 ^ 128 * (1 - 3 / 2 ^ 24))
    {y : Binary64} (fy : Fin64 y) (hy : |val y - F (F32.val x)| ≤ μ * |F (F32.val x)|) :
    CellOf (F (F32.val x)) (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y) := by
  have hw := F32.bits32_lt x
  obtain ⟨hFa, hFs⟩ := hF _ h0
  rw [← hFa] at hc
  rw [← hFa] at hpos hmax
  set T := F (F32.val x)
  set wa := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hwad
  unfold zOf
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := F32.cpLook_some' hL
    have hp := List.all_eq_true.1 ok.exc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hp32, -⟩, -⟩, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hp1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw] at this
      exact this.symm
    rw [← hpx, ← hwad] at hpc
    cases hl' : near.lookup wa with
    | none => rw [hl'] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl'] at hpc hc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      rw [← hp2]
      refine ⟨zf, ?_, ?_, zmax, n, z1, z2, hc.1, hc.2⟩
      · intro hz; rw [hz, abs_zero] at z1; exact absurd z1 (not_lt.2 (g25_nonneg n))
      · rw [zs, hFs, neg_iff_word' hx h0]; simp
  | none =>
    simp only
    have hnone := F32.cpLook_none' hL
    have hcov : near.lookup wa = none := by
      cases hl' : near.lookup wa with
      | none => rfl
      | some v =>
        exfalso
        have := List.all_eq_true.1 ok.cover _ (mem_of_lookup hl')
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at this
        by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
        · obtain ⟨p, hp, hp1⟩ := this.1
          exact hnone p hp (by rw [hp1, hwad, Nat.mod_eq_of_lt hs])
        · obtain ⟨p, hp, hp1⟩ := this.2
          exact hnone p hp (by rw [hp1, hwad]; congr 1; omega)
    rw [hcov] at hc
    obtain ⟨n, h1, h2⟩ := hc
    have a1 := abs_sub_abs_le_abs_sub T (val y)
    rw [abs_sub_comm] at a1
    have a2 := abs_sub_abs_le_abs_sub (val y) T
    have hsm : 0 < μ * |T| := mul_pos hμ.1 hpos
    have hsm' : μ * |T| < |T| := mul_lt_of_lt_one_left hpos (hμ.2.trans_lt (by norm_num))
    have hyp : 0 < |val y| := by linarith only [a1, hy, hsm']
    refine ⟨fy, abs_pos.1 hyp, ?_, ?_, n, by linarith only [a1, hy, h1],
      by linarith only [a2, hy, h2], by linarith only [h1, hsm], by linarith only [h2, hsm]⟩
    · obtain ⟨e1, e2⟩ := abs_le.1 hy
      constructor
      · intro h; by_contra h'; push Not at h'
        rw [abs_of_nonneg h'] at e1 hsm'; linarith only [e1, hsm', h]
      · intro h; rw [abs_of_neg h] at e2 hsm'; linarith only [e2, hsm']
    · rw [F32.maxR, F32.posMax_eq]
      have hs2 : μ * |T| ≤ 1 / 2 ^ 45 * |T| := mul_le_mul_of_nonneg_right hμ.2 hpos.le
      norm_num at hmax hs2 ⊢
      linarith only [a2, hy, hs2, hmax]

/-! ## Tiny inputs -/

/-- `|x|/2` is a point of the 25-bit grid, and the next one is at least `2^-25` of it away. -/
theorem half_cell {x : Binary32} (hx : F32.Fin32 x) :
    ∃ n : ℕ, g25 n = |F32.val x| / 2 ∧ |F32.val x| / 2 * (1 + 1 / 2 ^ 25) ≤ g25 (n + 1) := by
  have hw := F32.bits32_lt x
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 24
  · have hv : |F32.val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) := by
      by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
      · rw [F32.val_of_word_sub x (by omega), abs_mul, abs_mul]
        have e : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
          split_ifs <;> simp
        rw [e, one_mul, Nat.abs_cast, abs_of_pos (zpow_pos (by norm_num) _)]
        congr 2; omega
      · rw [F32.abs_val_word hx (by omega)]
        generalize ExecFloat.Binary.toNatBits x % 2 ^ 31 = w at *
        unfold F32.wordAbs32
        rw [show w / 2 ^ 23 = 1 by omega, show 2 ^ 23 + w % 2 ^ 23 = w by omega]
        norm_num
    rw [hv]
    generalize ExecFloat.Binary.toNatBits x % 2 ^ 31 = w at *
    have e : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ (-149 : ℤ) / 2 := by norm_num
    have hz : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
    have h2 : g25 (w + 1) = ((w : ℝ) + 1) * 2 ^ (-150 : ℤ) := by
      unfold F32.g25
      split_ifs with h
      · push_cast; ring
      · have : w + 1 = 2 ^ 24 := by omega
        have h3 : (w : ℝ) + 1 = 2 ^ 24 := by exact_mod_cast this
        rw [this, h3]; norm_num
    refine ⟨w, ?_, ?_⟩
    · unfold F32.g25; rw [ite_eq_left hs, e]; ring
    · rw [h2, e]
      have hw' : (w : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hs.le
      have := mul_le_mul_of_nonneg_right hw' hz.le
      generalize (2 : ℝ) ^ (-149 : ℤ) = z at this hz ⊢
      linarith only [this, hz]
  · rw [F32.abs_val_word hx (by omega)]
    have hwl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    generalize ExecFloat.Binary.toNatBits x % 2 ^ 31 = w at *
    have hE : ((w / 2 ^ 23 : ℕ) : ℤ) = ((w / 2 ^ 23 - 1 : ℕ) : ℤ) + 1 := by omega
    have hz : (0 : ℝ) < 2 ^ (((w / 2 ^ 23 - 1 : ℕ) : ℤ) - 151) := by positivity
    have ez : (2 : ℝ) ^ (((w / 2 ^ 23 : ℕ) : ℤ) - 150) =
        4 * 2 ^ (((w / 2 ^ 23 - 1 : ℕ) : ℤ) - 151) := by
      rw [hE, show ((w / 2 ^ 23 - 1 : ℕ) : ℤ) + 1 - 150 = 2 + (((w / 2 ^ 23 - 1 : ℕ) : ℤ) - 151) by ring,
        zpow_add₀ (by norm_num)]; norm_num
    refine ⟨2 * w - 2 ^ 24, ?_, ?_⟩
    · unfold F32.g25 F32.wordAbs32
      rw [ite_eq_right (by omega), show (2 * w - 2 ^ 24) / 2 ^ 24 = w / 2 ^ 23 - 1 by omega,
        show (2 * w - 2 ^ 24) % 2 ^ 24 = 2 * (w % 2 ^ 23) by omega, ez]
      push_cast; ring
    · unfold F32.g25 F32.wordAbs32
      rw [ite_eq_right (by omega), show (2 * w - 2 ^ 24 + 1) / 2 ^ 24 = w / 2 ^ 23 - 1 by omega,
        show (2 * w - 2 ^ 24 + 1) % 2 ^ 24 = 2 * (w % 2 ^ 23) + 1 by omega, ez]
      have hf : ((w % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 23 := by
        exact_mod_cast (Nat.mod_lt w (by norm_num : 0 < 2 ^ 23)).le
      push_cast at hf ⊢
      have := mul_le_mul_of_nonneg_right hf hz.le
      linarith only [this, hz]

/-- A series value for a tiny argument. -/
theorem serF_tiny {ν : ℕ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2 ^ 26) (hb : bC ν 0 = 1) :
    1 < serF ν t ∧ serF ν t < 1 + 1 / 2 ^ 25 := by
  constructor
  · have h := serS_le ν h0.le 0 1
    rw [serS, serS, hb] at h
    have := mul_pos (bC_pos ν (0 + 1)) h0
    linarith only [h, this]
  · have e := (ser_summable ν h0.le).tsum_eq_zero_add
    have e2 : ∑' k : ℕ, bC ν (k + 1) * t ^ (k + 1) ≤ t * serF ν t := by
      unfold serF
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 1).2 (ser_summable ν h0.le))
        ((ser_summable ν h0.le).mul_left _)
      have := mul_le_mul_of_nonneg_right (bC_anti ν k) (pow_nonneg h0.le (k + 1))
      rw [pow_succ] at this ⊢; linarith only [this]
    rw [hb, pow_zero, mul_one] at e
    have hF := serF_pos ν h0.le
    have h2 : t * serF ν t ≤ 1 / 2 ^ 26 * serF ν t := mul_le_mul_of_nonneg_right h1.le hF.le
    change serF ν t = _ at e
    linarith only [e, e2, h2]

/-- `|x| < 2^-12`: `I₀`. -/
theorem tiny0 {x : Binary32} (h0 : F32.val x ≠ 0) (h : |F32.val x| < 1 / 2 ^ 12) :
    CellOf (besG 0 (F32.val x)) (f64w 0x3ff0000000001000) := by
  have h2 : (F32.val x / 2) ^ 2 < 1 / 2 ^ 26 := by
    rw [← sq_abs, abs_div, abs_two]
    have := pow_lt_pow_left₀ (by linarith only [h] : |F32.val x| / 2 < 1 / 2 ^ 13) (by positivity)
      (n := 2) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  obtain ⟨t1, t2⟩ := serF_tiny (ν := 0) (by positivity) h2 (by unfold bC bD; norm_num)
  obtain ⟨g1, g2⟩ := g25_c2
  have e : |((1 + 1 / 2 ^ 40 : ℚ) : ℝ)| = 1 + 1 / 2 ^ 40 := by
    push_cast; rw [abs_of_pos (by norm_num)]
  have eG : besG 0 (F32.val x) = serF 0 ((F32.val x / 2) ^ 2) := by rw [besG, pow_zero, one_mul]
  rw [eG]
  have ha := abs_of_pos (lt_trans one_pos t1)
  exact const_cell (q := 1 + 1 / 2 ^ 40) (by decide +kernel) (127 * 2 ^ 24) (by norm_num)
    ⟨fun h => by norm_num at h, fun h => absurd h (not_lt.2 (by linarith only [t1]))⟩ (by rw [e]; norm_num)
    (by rw [g1, e]; norm_num) (by rw [g2, e]; norm_num) (by rw [g1, ha]; exact t1)
    (by rw [g2, ha]; linarith only [t2])

/-- `|x| < 2^-12`: `I₁`. -/
theorem tiny1 {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) (h : |F32.val x| < 1 / 2 ^ 12) :
    CellOf (besG 1 (F32.val x)) (halfF x * f64w 0x3ff0000001000000) := by
  have h2 : (F32.val x / 2) ^ 2 < 1 / 2 ^ 26 := by
    rw [← sq_abs, abs_div, abs_two]
    have := pow_lt_pow_left₀ (by linarith only [h] : |F32.val x| / 2 < 1 / 2 ^ 13) (by positivity)
      (n := 2) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  obtain ⟨t1, t2⟩ := serF_tiny (ν := 1) (by positivity) h2 (by unfold bC bD; norm_num)
  obtain ⟨n, g1, g2⟩ := half_cell hx
  obtain ⟨fh, vh⟩ := half_exact hx
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x3ff0000001000000) (q := 1 + 1 / 2 ^ 28) (by decide +kernel)
  change Fin64 (f64w 0x3ff0000001000000) at fc
  change val (f64w 0x3ff0000001000000) = _ at vc
  push_cast at vc
  have hv := abs_val_ge hx h0
  rw [besG, pow_one]
  rw [show |F32.val x| / 2 = |F32.val x / 2| by rw [abs_div, abs_two]] at g1 g2
  have hv' : (2 : ℝ) ^ (-150 : ℤ) ≤ |F32.val x / 2| := by
    rw [abs_div, abs_two]
    have : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ (-149 : ℤ) / 2 := by norm_num
    rw [this]; exact div_le_div_of_nonneg_right hv (by norm_num)
  have h1' : |F32.val x / 2| ≤ 1 := by
    rw [abs_div, abs_two]; norm_num at h ⊢; linarith only [h]
  generalize serF 1 ((F32.val x / 2) ^ 2) = Q at *
  have hsg : ∀ q : ℝ, 0 < q → (F32.val x / 2 * q < 0 ↔ F32.val x / 2 < 0) := fun q hq =>
    ⟨fun h' => by by_contra hc; exact absurd h' (not_lt.2 (mul_nonneg (not_lt.1 hc) hq.le)),
      fun h' => mul_neg_of_neg_of_pos h' hq⟩
  generalize F32.val x / 2 = H at *
  have hH : 0 < |H| := lt_of_lt_of_le (by positivity) hv'
  have hc0 : (0 : ℝ) < 1 + 1 / 2 ^ 28 := by norm_num
  have fy : Fin64 (halfF x * f64w 0x3ff0000001000000) := by
    refine mul_fin fh fc ?_
    rw [vh, vc, abs_mul, abs_of_pos hc0]
    refine le_trans (mul_le_mul h1' (by norm_num : (1 : ℝ) + 1 / 2 ^ 28 ≤ 2) hc0.le (by norm_num)) ?_
    exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (1 : ℤ) ≤ _)
  have r := roundAt_err (H * (1 + 1 / 2 ^ 28))
  have hη : η ≤ 1 / 2 ^ 60 * |H| := by
    have k2 : η ≤ (2 : ℝ) ^ (-210 : ℤ) := by
      unfold η; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have k3 : (2 : ℝ) ^ (-210 : ℤ) = 1 / 2 ^ 60 * 2 ^ (-150 : ℤ) := by norm_num
    rw [k3] at k2
    exact k2.trans (mul_le_mul_of_nonneg_left hv' (by norm_num))
  rw [u_eq, abs_mul, abs_of_pos hc0, ← vh, ← vc, ← mul_val fy, vh, vc] at r
  set y := val (halfF x * f64w 0x3ff0000001000000) with hy
  have hHc : |H * (1 + 1 / 2 ^ 28)| = |H| * (1 + 1 / 2 ^ 28) := by rw [abs_mul, abs_of_pos hc0]
  have a1 := abs_sub_abs_le_abs_sub y (H * (1 + 1 / 2 ^ 28))
  have a2 := abs_sub_abs_le_abs_sub (H * (1 + 1 / 2 ^ 28)) y
  rw [abs_sub_comm _ y] at a2
  rw [hHc] at a1 a2
  have y1 : |H| < |y| := by linarith only [a2, r, hη, hH]
  have y2 : |y| < |H| * (1 + 1 / 2 ^ 25) := by linarith only [a1, r, hη, hH]
  have hG : |H * Q| = |H| * Q := by rw [abs_mul, abs_of_pos (lt_trans one_pos t1)]
  refine ⟨fy, abs_pos.1 (hH.trans y1), ?_, ?_, n, by rw [g1]; exact y1, y2.trans_le g2, ?_, ?_⟩
  · rw [hsg Q (lt_trans one_pos t1)]
    obtain ⟨r1, r2⟩ := abs_le.1 r
    constructor
    · intro h'; by_contra hc
      rw [abs_of_nonneg (not_lt.1 hc)] at r1 hη hH; linarith only [r1, hη, hH, h']
    · intro h'
      rw [abs_of_neg h'] at r2 hη hH; linarith only [r2, hη, hH]
  · rw [F32.maxR, F32.posMax_eq]
    refine (y2.le.trans (mul_le_mul_of_nonneg_right h1' (by norm_num))).trans ?_
    norm_num
  · rw [g1, hG]; exact lt_mul_of_one_lt_right hH t1
  · rw [hG]; exact (mul_lt_mul_of_pos_left t2 hH).trans_le g2

/-! ## The kernels -/

/-- The checks of the kernel of a correctly rounded program: as `BesOK`, with 20 terms or fewer in the
rows `S1` up to `|x| < 8`. -/
structure BesCROK (ν : ℕ) (T : BitVec 32) (w : ℕ) (ws : List ℕ) (S1 S2 : List (BitVec 32 × ℕ))
    (C1 C : List (ℕ × ℕ)) (c : ℕ × ℕ) : Prop where
  all : BesOK 50 ν 2039 T w ws (S1 ++ S2) C c
  low : rowsOK 50 ν 503 ws.length S1 C1 = true
  mem : ∃ r ∈ S1, r.1 = 0x41000000#32

/-- **The kernel is within the axioms' margin** from `2^-12` on. -/
theorem besK_err (fm odd : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S1 S2 : List (BitVec 32 × ℕ)} {C1 C : List (ℕ × ℕ)} {c : ℕ × ℕ}
    (ok : BesCROK odd.toNat T w ws S1 S2 C1 C c) {x : Binary32} (hx : F32.Fin32 x)
    (h : |F32.val x| ≤ wordAbs32 (T.toNat - 1)) (h0 : F32.val x ≠ 0) :
    Fin64 (besY fm odd w ws (S1 ++ S2) x) ∧
      |val (besY fm odd w ws (S1 ++ S2) x) - besG odd.toNat (F32.val x)| ≤
        besMargin |F32.val x| * |besG odd.toNat (F32.val x)| := by
  unfold besMargin
  split_ifs with h8
  · obtain ⟨hs, -⟩ := ok.all.small (abs_nonneg _) h
    rw [← abs_besG] at hs
    obtain ⟨ft, vt⟩ := sq_exact hx
    have hF := ok.all.F_le h
    rw [← vt] at hF
    obtain ⟨r, hr, hr8⟩ := ok.mem
    have hw8 : wordAbs32 0x41000000 = 8 := by unfold F32.wordAbs32; norm_num
    have hax : (wordOf x &&& 0x7fffffff#32).toNat < r.1.toNat := by
      rw [hr8, F32.ax_toNat]
      by_contra hc
      obtain ⟨-, k2, k3⟩ := F32.word_cmp32 hx (c := 0x41000000) (by norm_num)
      rw [hw8] at k2 k3
      rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h' | h'
      · exact absurd (k3 h') (not_lt.2 h8.le)
      · exact absurd (k2 h'.symm) h8.ne
    have key := seg_err fm hx ft vt hF ok.all.words ok.all.hlen S2 S1 C1 ok.low ⟨r, hr, hax⟩
    rw [vt] at key
    have := besY_of odd (by norm_num) hx (hs.trans (by norm_num)) (fun _ => h0) key.1 key.2
    refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    norm_num
  · have := besY_spec fm odd ok.all hx h fun _ => h0
    refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    norm_num

/-- **What the programs round is in the cell of the function**, below the overflow threshold. -/
theorem bes_cell (fm odd : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S1 S2 : List (BitVec 32 × ℕ)} {C1 C : List (ℕ × ℕ)} {c : ℕ × ℕ}
    (ok : BesCROK odd.toNat T w ws S1 S2 C1 C c) {K : Sech.Ker} (hK : K.lo = 0x39800000#32)
    {X near : List (ℕ × ℕ)} (okX : RecipOK odd K X near) {hi : ℝ} (hhi : hi = wordAbs32 T.toNat)
    (hax : BesCell (besG odd.toNat) hi near) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hT : ExecFloat.Binary.toNatBits x % 2 ^ 31 < T.toNat) :
    CellOf (besG odd.toNat (F32.val x)) (zOf X (wordOf x) (besK fm odd w ws (S1 ++ S2) x)) := by
  have hw12 : wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
  obtain ⟨k1, k2, k3⟩ := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  rw [hw12] at k1 k2 k3
  have e12 : (0x39800000#32).toNat = 0x39800000 := rfl
  unfold besK
  rw [F32.ax_toNat, e12]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left h1, zOf_out okX x (.inl (by rw [hK, e12]; exact h1))]
    cases odd with
    | true => exact tiny1 hx h0 (k1 h1)
    | false => exact tiny0 h0 (k1 h1)
  · rw [ite_eq_right h1]
    have hle := F32.word_lt_le32 hx ok.all.hT.1 hT
    have hlt := (F32.word_cmp32 hx ok.all.hT.1.le).1 hT
    have hge : 1 / 2 ^ 12 ≤ |F32.val x| := by
      rcases Nat.lt_or_eq_of_le (not_lt.1 h1) with h' | h'
      · exact (k3 h').le
      · exact (k2 h'.symm).ge
    obtain ⟨fy, ey⟩ := besK_err fm odd ok hx hle h0
    have hc := hax (ExecFloat.Binary.abs x) (F32.abs_fin hx) (by rw [F32.val_abs hx]; exact hge)
      (by rw [F32.val_abs hx, hhi]; exact hlt)
    rw [F32.val_abs hx, F32.toNatBits_abs32] at hc
    have hpos : 0 < besG odd.toNat |F32.val x| :=
      mul_pos (pow_pos (by have := abs_pos.2 h0; positivity) _) (serF_pos _ (sq_nonneg _))
    refine near_cell (F := besG odd.toNat) (K := K) ?_ okX (fun v hv => ⟨abs_besG _ v, ?_⟩) hx h0 hc hpos
      (ok.all.small (abs_nonneg _) hle).1 fy ey
    · unfold besMargin; split_ifs <;> norm_num
    · have hF := serF_pos odd.toNat (sq_nonneg (v / 2))
      unfold besG
      cases odd with
      | false =>
        rw [Bool.toNat_false] at hF ⊢
        rw [pow_zero, one_mul]; simp [not_lt.2 hF.le]
      | true =>
        rw [Bool.toNat_true] at hF ⊢
        rw [pow_one]
        constructor
        · intro h'; refine ⟨rfl, ?_⟩
          by_contra hc'
          exact absurd h' (not_lt.2 (mul_nonneg (by linarith only [not_lt.1 hc']) hF.le))
        · rintro ⟨-, h'⟩; exact mul_neg_of_neg_of_pos (by linarith only [h']) hF

end Mathri.Special.BesselI
