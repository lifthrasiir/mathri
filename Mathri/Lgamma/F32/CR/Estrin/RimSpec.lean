/-
`mathri_lgammaf_cr` with FMA, the ends of `Mathri.Lgamma.lgRimFn` (docs/lgamma.md): from the axiom
`Mathri.TMD.lgammaf_cell` and the checks of the cells, in the rounding modes of C,

* `|x| < 2^-18`: `c₁·x + c₂·x²` is within `33/2^53` of `log |x·Γ(x)|`, as the polynomial of the cell around 0
  is (`rimRowOK` bounds its other terms), so the value is within that cell's bound of `log |Γ(x)|`;
* `2^23 ≤ x < 2^121`: `rimS_spec`;
* `x ≤ -2^23`, and the listed inputs: the value of the program of every mode, `Mathri.Lgamma.lgCRF`.
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.RimFn
public import Mathri.Lgamma.F32.CR.Estrin.NoFma.Spec
import Mathri.Lgamma.F32.CR.Estrin.RimStir
import Mathri.Lgamma.F32.Ends
import Mathri.Lgamma.F32.StirTail
import Mathri.F32.CellNeg
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Ops
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.F32.Decode
import Mathri.F32.Directed
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh Mathri.Erf Mathri.Real FloatLib.Floats
open Mathri.Tgamma (TgWords cellQ cellR row16 Reg nzero32)
open Mathri.TMD (lgB LgammafCell)

set_option exponentiation.threshold 2000

/-- The check of `c₁` and `c₂` against the cell around 0. -/
def rimRowOK (T : List (BitVec 64)) : Bool :=
  decide (pabs (padd ((row16 T 12 (BitVec.ofNat 32 19)).map dq) (psmul (-1) [0, dq wRc1, dq wRc2])) (1 / 2 ^ 18) ≤
    6 / 2 ^ 53)

private theorem rc1_spec : Fin64 (f64w wRc1) ∧ val (f64w wRc1) = (dq wRc1 : ℚ) :=
  of_decodes (decodes_dq (by decide +kernel))
private theorem rc2_spec : Fin64 (f64w wRc2) ∧ val (f64w wRc2) = (dq wRc2 : ℚ) :=
  of_decodes (decodes_dq (by decide +kernel))
private theorem rc1_abs : |(dq wRc1 : ℚ)| ≤ 1 := by decide +kernel
private theorem rc2_abs : |(dq wRc2 : ℚ)| ≤ 1 := by decide +kernel

/-- The two terms near 0. -/
private theorem rimL_err (m : Mode) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 2 ^ 18) :
    Fin64 (rimL m z) ∧ |val (rimL m z)| ≤ 1 / 2 ^ 16 ∧
      |val (rimL m z) - (dq wRc1 * val z + dq wRc2 * val z ^ 2)| ≤ 1 / 2 ^ 53 := by
  have h2u : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have h2η : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have big : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨f1, v1⟩ := rc1_spec
  obtain ⟨f2, v2⟩ := rc2_spec
  have c1 : |((dq wRc1 : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast rc1_abs
  have c2 : |((dq wRc2 : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast rc2_abs
  generalize ((dq wRc1 : ℚ) : ℝ) = C1 at v1 c1 ⊢
  generalize ((dq wRc2 : ℚ) : ℝ) = C2 at v2 c2 ⊢
  set t := val z with ht
  have q1 : |val (f64w wRc2) * t| ≤ 1 / 2 ^ 18 := by
    rw [v2, abs_mul]
    exact (mul_le_mul c2 hz (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨g1, e1⟩ := mulM_err m f2 fz (q1.trans ((by norm_num : (1 : ℝ) / 2 ^ 18 ≤ 4).trans big))
  rw [h2u] at e1
  set a := mul64M m (f64w wRc2) z with had
  replace e1 : |val a - val (f64w wRc2) * t| ≤ 1 / 2 ^ 52 * |val (f64w wRc2) * t| + 2 * η := e1
  have e1' : |val a - C2 * t| ≤ 1 / 2 ^ 69 := by
    rw [← v2]
    have h3 := mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h4 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 18) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 69 := by norm_num
    linarith only [e1, h3, h4, h2η]
  rw [v2] at q1
  have q2 : |val (f64w wRc1) + val a| ≤ 2 := by
    rw [v1]
    have h3 := abs_sub_abs_le_abs_sub (val a) (C2 * t)
    have h4 := abs_add_le C1 (val a)
    have h5 : (1 : ℝ) / 2 ^ 69 + 1 / 2 ^ 18 ≤ 1 := by norm_num
    linarith only [h3, h4, h5, c1, q1, e1']
  obtain ⟨g2, e2⟩ := addM_err m f1 g1 (q2.trans ((by norm_num : (2 : ℝ) ≤ 4).trans big))
  rw [h2u] at e2
  set b := add64M m (f64w wRc1) a with hbd
  replace e2 : |val b - (val (f64w wRc1) + val a)| ≤ 1 / 2 ^ 52 * |val (f64w wRc1) + val a| + 2 * η := e2
  have e2' : |val b - (C1 + C2 * t)| ≤ 1 / 2 ^ 50 := by
    rw [v1] at e2 q2
    have h3 := mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h4 : (1 : ℝ) / 2 ^ 52 * 2 + 1 / 2 ^ 1000 + 1 / 2 ^ 69 ≤ 1 / 2 ^ 50 := by norm_num
    have h5 := abs_sub_le (val b) (C1 + val a) (C1 + C2 * t)
    have h6 : C1 + val a - (C1 + C2 * t) = val a - C2 * t := by ring
    rw [h6] at h5
    linarith only [e2, h3, h4, h5, h2η, e1']
  have q3 : |val b| ≤ 3 := by
    have h3 := abs_sub_abs_le_abs_sub (val b) (C1 + C2 * t)
    have h4 := abs_add_le C1 (C2 * t)
    have h5 : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 18 ≤ 1 := by norm_num
    linarith only [h3, h4, h5, e2', c1, q1]
  have q4 : |t * val b| ≤ 3 / 2 ^ 18 := by
    rw [abs_mul]; exact (mul_le_mul hz q3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g3, e3⟩ := mulM_err m fz g2 (q4.trans ((by norm_num : (3 : ℝ) / 2 ^ 18 ≤ 4).trans big))
  rw [h2u] at e3
  replace e3 : |val (rimL m z) - t * val b| ≤ 1 / 2 ^ 52 * |t * val b| + 2 * η := e3
  have h3 := mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  refine ⟨g3, ?_, ?_⟩
  · have h4 := abs_sub_abs_le_abs_sub (val (rimL m z)) (t * val b)
    have h5 : (1 : ℝ) / 2 ^ 52 * (3 / 2 ^ 18) + 1 / 2 ^ 1000 + 3 / 2 ^ 18 ≤ 1 / 2 ^ 16 := by norm_num
    linarith only [h4, h5, e3, h3, h2η, q4]
  · have h4 := abs_sub_le (val (rimL m z)) (t * val b) (C1 * t + C2 * t ^ 2)
    have h6 : t * val b - (C1 * t + C2 * t ^ 2) = t * (val b - (C1 + C2 * t)) := by ring
    have h7 : |t * (val b - (C1 + C2 * t))| ≤ 1 / 2 ^ 18 * (1 / 2 ^ 50) := by
      rw [abs_mul]; exact mul_le_mul hz e2' (abs_nonneg _) (by norm_num)
    have h5 : (1 : ℝ) / 2 ^ 52 * (3 / 2 ^ 18) + 1 / 2 ^ 1000 + 1 / 2 ^ 18 * (1 / 2 ^ 50) ≤ 1 / 2 ^ 53 := by norm_num
    rw [h6] at h4
    exact h4.trans ((add_le_add (e3.trans (add_le_add h3 h2η)) h7).trans h5)

/-- **Near 0**: the two terms against `log |x·Γ(x)|`. -/
private theorem rimL_spec (m : Mode) {T U : List (BitVec 64)} {Q : List ℕ} {W : TMod} {X : List (ℕ × ℕ)}
    {near : List (ℕ × ℕ × Bool)} (h : LgmOK T U Q W X near) (hT : rimRowOK T = true) {z : Binary64}
    (fz : Fin64 z) (hz : |val z| ≤ 1 / 2 ^ 18) (h0 : val z ≠ 0) :
    Fin64 (rimL m z) ∧ |val (rimL m z)| ≤ 1 / 2 ^ 16 ∧
      |val (rimL m z) - Real.log (|Real.Gamma (val z) * val z|)| ≤ 33 / 2 ^ 53 := by
  obtain ⟨f, l1, e1⟩ := rimL_err m fz hz
  refine ⟨f, l1, ?_⟩
  obtain ⟨C, hC⟩ := h.cells 19 (by norm_num)
  have hz16 : |val z| ≤ 1 / 16 := hz.trans (by norm_num)
  have q0 : cellQ 19 = 0 := by decide
  obtain ⟨-, -, e2⟩ := lcellOK_spec h.tm hC (by norm_num) fz hz16 (x := val z) (by push_cast; ring)
    (by rw [q0, Int.cast_zero, sub_zero]; exact hz16.trans (by norm_num)) (by rw [q0, Int.cast_zero, sub_zero]; exact h0)
  rw [q0, show cellR 0 (val z) = Real.Gamma (val z) * val z by
    unfold cellR; rw [ite_eq_left le_rfl, Int.cast_zero, sub_zero]] at e2
  simp only [lcellOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfin, hl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hTo⟩, -⟩, he⟩ := hC
  obtain ⟨h1, h2⟩ := abs_le.1 hz16
  obtain ⟨-, -, -, ne⟩ := Tr.spec fz (a := -1 / 16) (b := 1 / 16) (by push_cast; linarith only [h1])
    (by push_cast; exact h2) (getD_dq hfin) est12 hTo
  rw [est12_real _ (by simpa using hl)] at ne
  have he' := (Rat.cast_le (K := ℝ)).2 he
  push_cast at he'
  have hT' := of_decide_eq_true hT
  have hp := abs_pv_le (r := 1 / 2 ^ 18) (s := val z) (by push_cast; exact hz)
    (padd ((row16 T 12 (BitVec.ofNat 32 19)).map dq) (psmul (-1) [0, dq wRc1, dq wRc2]))
  have hT'' := (Rat.cast_le (K := ℝ)).2 hT'
  push_cast at hT''
  rw [pv_padd, pv_psmul] at hp
  have e3 : pv [0, dq wRc1, dq wRc2] (val z) = dq wRc1 * val z + dq wRc2 * val z ^ 2 := by
    simp only [pv_cons, pv_nil]; push_cast; ring
  rw [e3] at hp
  have hp' := hp.trans hT''
  set V := val (est12.flt z (row16 T 12 (BitVec.ofNat 32 19)))
  set R := pv ((row16 T 12 (BitVec.ofNat 32 19)).map dq) (val z)
  set lR := Real.log |Real.Gamma (val z) * val z|
  set p2 := (dq wRc1 : ℝ) * val z + dq wRc2 * val z ^ 2
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨b1, b2⟩ := abs_le.1 e2
  obtain ⟨c1, c2⟩ := abs_le.1 (ne.trans he')
  obtain ⟨d1, d2⟩ := abs_le.1 hp'
  push_cast at d1 d2
  have t : (1 : ℝ) / 2 ^ 53 + 17 / 2 ^ 53 + 1 / 2 ^ 50 + 6 / 2 ^ 53 ≤ 33 / 2 ^ 53 := by norm_num
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, c1, c2, d1, d2, t]

/-- **Near 0**: the value. -/
private theorem near_spec (m : Mode) {T U : List (BitVec 64)} {Q : List ℕ} {W : TMod} {X : List (ℕ × ℕ)}
    {near : List (ℕ × ℕ × Bool)} (h : LgmOK T U Q W X near) (hT : rimRowOK T = true) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : 0x00800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x36800000) :
    let y := lgmOut m U Q (rimA (rimU x)) (rimL m (extM m x))
    Fin64 y ∧ |val y| ≤ 2 ^ 20 ∧ |val y - lgam (F32.val x)| ≤ lgB (F32.val x) (lgam (F32.val x)) := by
  intro y
  have c2 := (F32.word_cmp32 hx (c := 0x36800000) (by norm_num)).1 h2
  rw [show F32.wordAbs32 0x36800000 = 1 / 2 ^ 18 by unfold F32.wordAbs32; norm_num] at c2
  have c1 : 1 / 2 ^ 126 ≤ |F32.val x| := by
    have c := F32.word_cmp32 hx (c := 0x00800000) (by norm_num)
    rw [show F32.wordAbs32 0x00800000 = 1 / 2 ^ 126 by unfold F32.wordAbs32; norm_num] at c
    rcases h1.eq_or_lt with e | e
    · exact (c.2.1 e.symm).ge
    · exact (c.2.2 e).le
  have h0 : F32.val x ≠ 0 := fun e => by
    rw [e, abs_zero] at c1; exact absurd c1 (not_le.2 (by positivity))
  obtain ⟨fz, vz⟩ := extM_spec m hx
  obtain ⟨Lf, L1, Le⟩ := rimL_spec m h hT fz (by rw [vz]; exact c2.le) (by rw [vz]; exact h0)
  rw [vz] at Le
  set L := rimL m (extM m x) with hLd
  have hv := F32.val_abs hx
  have hw : rimA (rimU x) = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.toNatBits_abs, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  obtain ⟨yf, oe⟩ := lgmOut_spec m h.log h.logM (F32.abs_fin hx) (by rw [hv]; exact c1)
    (by rw [hv]; exact c2.le.trans (by norm_num)) Lf (L1.trans (by norm_num))
  rw [← hw, hv] at oe
  rw [← hw] at yf
  have hreg : Reg (F32.val x) := fun n hn => by
    rw [hn, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at c2
    have hn1 : (n : ℝ) < 1 := c2.trans (by norm_num)
    have : n = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hn1)
    rw [this] at hn; exact h0 (by rw [hn]; simp)
  have hl : lgam (F32.val x) = Real.log |Real.Gamma (F32.val x) * F32.val x| - Real.log |F32.val x| := by
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 (_root_.Real.Gamma_ne_zero hreg)) (abs_ne_zero.2 h0)]
    unfold lgam; ring
  have lv1 : -88 ≤ Real.log |F32.val x| := by
    have h1 := Real.log_le_log (by positivity) c1
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    linarith only [h1, Real.log_two_lt_d9]
  have lv2 : Real.log |F32.val x| ≤ -12 := by
    have h1 := Real.log_le_log (abs_pos.2 h0) c2.le
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    linarith only [h1, Real.log_two_gt_d9]
  have hB : lgB (F32.val x) (lgam (F32.val x)) = (9 * |lgam (F32.val x)| + 21) / 2 ^ 52 := by
    obtain ⟨x1, x2⟩ := abs_lt.1 c2
    have t18 : (1 : ℝ) / 2 ^ 18 ≤ 1 := by norm_num
    unfold lgB
    rw [ite_eq_right (not_le.2 (by linarith only [x2, t18])), ite_eq_right (not_lt.2 (by linarith only [x1, t18])),
      ite_eq_left c2]
  rw [hB]
  change Fin64 y ∧ _
  set l := lgam (F32.val x)
  set lv := Real.log |F32.val x|
  set lR := Real.log |Real.Gamma (F32.val x) * F32.val x|
  have ho : |val y - (val L - lv)| ≤ (11 * |lv| + 5 * |val L| + 8) / 2 ^ 53 := oe
  rw [abs_of_nonpos (show lv ≤ 0 by linarith only [lv2])] at ho
  have hL5 : 5 * |val L| ≤ 1 := by have : (5 : ℝ) * (1 / 2 ^ 16) ≤ 1 := by norm_num
                                   linarith only [this, L1]
  have ho' : |val y - (val L - lv)| ≤ (11 * -lv + 9) / 2 ^ 53 :=
    ho.trans (div_le_div_of_nonneg_right (by linarith only [hL5]) (by norm_num))
  obtain ⟨a1, a2⟩ := abs_le.1 ho'
  obtain ⟨b1, b2⟩ := abs_le.1 Le
  obtain ⟨d1, d2⟩ := abs_le.1 (L1.trans (by norm_num : (1 : ℝ) / 2 ^ 16 ≤ 1 / 100))
  have hlp : 11 ≤ l := by
    have : (33 : ℝ) / 2 ^ 53 ≤ 1 / 100 := by norm_num
    linarith only [hl, b1, b2, d1, d2, lv2, this]
  rw [abs_of_nonneg (by linarith only [hlp] : (0 : ℝ) ≤ l)]
  refine ⟨yf, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [a1, a2, d1, d2, lv1, lv2]
  · have hlvl : -lv ≤ l + 1 / 50 := by
      have : (33 : ℝ) / 2 ^ 53 ≤ 1 / 100 := by norm_num
      linarith only [hl, b1, b2, d1, d2, this]
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, hl, hlvl, hlp]

/-! ## The far end -/

/-- `x·2^-j` on the words. -/
private theorem shift_spec {x : Binary32} (hx : F32.Fin32 x) {j : ℕ} (h1 : (j + 1) * 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    let v : Binary32 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x - j * 2 ^ 23)
    ExecFloat.Binary.toNatBits v = ExecFloat.Binary.toNatBits x - j * 2 ^ 23 ∧ F32.Fin32 v ∧
      F32.val v = F32.val x / 2 ^ j := by
  intro v
  set n := ExecFloat.Binary.toNatBits x with hn
  have e : ExecFloat.Binary.toNatBits v = n - j * 2 ^ 23 := F32.toNatBits_ofNatBits32 _ (by omega)
  have fv : F32.Fin32 v := (F32.fin_iff_word v).2 (by rw [e]; omega)
  refine ⟨e, fv, ?_⟩
  rw [F32.val_of_word v fv (by rw [e]; omega), F32.val_of_word x hx (by rw [← hn]; omega), e, ← hn,
    ite_eq_right (by omega), ite_eq_right (by omega), one_mul, one_mul,
    show (n - j * 2 ^ 23) % 2 ^ 23 = n % 2 ^ 23 by omega]
  obtain ⟨k, hk⟩ : ∃ k, n / 2 ^ 23 % 256 = k + j := ⟨n / 2 ^ 23 % 256 - j, by omega⟩
  rw [show (n - j * 2 ^ 23) / 2 ^ 23 % 256 = k by omega, hk,
    show (((k + j : ℕ) : ℤ) - 150) = ((k : ℤ) - 150) + (j : ℤ) by push_cast; ring,
    zpow_add₀ (by norm_num), zpow_natCast]
  field_simp

private theorem ln_words : (Fin64 (f64w wLn64) ∧ |val (f64w wLn64) - 64 * Real.log 2| ≤ 8 / 2 ^ 52) ∧
    Fin64 (f64w wLn128) ∧ |val (f64w wLn128) - 128 * Real.log 2| ≤ 16 / 2 ^ 52 := by
  obtain ⟨h1, h2⟩ := ln2_mem
  unfold ln2Lo at h1
  unfold ln2Hi at h2
  push_cast at h1 h2
  obtain ⟨f, v⟩ := of_decodes (w := wLn64) (q := 64 * (6243314768165359 / 9007199254740992)) (by decide +kernel)
  obtain ⟨f', v'⟩ := of_decodes (w := wLn128) (q := 128 * (6243314768165359 / 9007199254740992)) (by decide +kernel)
  refine ⟨⟨f, ?_⟩, f', ?_⟩
  · unfold f64w; rw [v]; push_cast
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  · unfold f64w; rw [v']; push_cast
    rw [abs_le]; constructor <;> linarith only [h1, h2]

private theorem half_val : Fin64 (f64w wHalf64) ∧ val (f64w wHalf64) = 1 / 2 := by
  obtain ⟨f, e⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [e]; norm_num⟩

/-- `x - 1/2` is exact below `2^52`. -/
private theorem half_sub (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : 2 ^ 23 ≤ F32.val x)
    (h1 : F32.val x ≤ 2 ^ 121) :
    (F32.val x < 2 ^ 52 → val (sub64M m (extM m x) (f64w wHalf64)) = F32.val x - 1 / 2) ∧
      |val (sub64M m (extM m x) (f64w wHalf64)) - (F32.val x - 1 / 2)| ≤ 11 / 10 / 2 ^ 52 * (F32.val x - 1 / 2) := by
  obtain ⟨fz, vz⟩ := extM_spec m hx
  obtain ⟨fh, vh⟩ := half_val
  have hg := F32.onGrid_val hx
  have hx0 : 0 < F32.val x := by linarith only [h0]
  obtain ⟨n, hn⟩ := F32.exists_int_of_le hg (23 : ℤ) (by rw [abs_of_pos hx0]; exact_mod_cast h0)
  rw [show (23 : ℤ) - 23 = 0 by norm_num, zpow_zero, mul_one] at hn
  have hmax : |val (extM m x) - val (f64w wHalf64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vz, vh, abs_of_nonneg (by linarith only [h0])]
    exact (by linarith only [h1] : _ ≤ (2 : ℝ) ^ 121).trans (by norm_num)
  have hex : F32.val x < 2 ^ 52 → val (sub64M m (extM m x) (f64w wHalf64)) = F32.val x - 1 / 2 := fun h => by
    have e : val (extM m x) - val (f64w wHalf64) = ((2 * n - 1 : ℤ) : ℝ) * 2 ^ (-1 : ℤ) := by
      rw [vz, vh, hn]; push_cast; rw [zpow_neg_one]; ring
    have hb : |2 * n - 1| < 2 ^ 53 := by
      rw [hn] at h h0
      have a1 : n < 2 ^ 52 := by exact_mod_cast h
      have a2 : 2 ^ 23 ≤ n := by exact_mod_cast h0
      rw [abs_lt]; constructor <;> omega
    have := (subM_exact m fz fh hmax (by rw [e]; exact onGrid_of_int _ _ hb (by norm_num))).2
    rw [vz, vh] at this; exact this
  refine ⟨hex, ?_⟩
  by_cases h : F32.val x < 2 ^ 52
  · rw [hex h, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (by linarith only [h0])
  · obtain ⟨-, e⟩ := subM_err m fz fh hmax
    have h2u : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
    have h2η : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
    rw [vz, vh, h2u, abs_of_nonneg (by linarith only [h0] : (0 : ℝ) ≤ F32.val x - 1 / 2)] at e
    exact e.trans (by linarith only [h2η, h0])

/-- **The far end**: the value, for the shift `j` and the constant `c`. -/
private theorem far_core (m : Mode) {U : List (BitVec 64)} {Q : List ℕ} (hU : LgOK U Q) (hQ : lgQMOK Q = true)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : 2 ^ 23 ≤ F32.val x) (h1 : F32.val x ≤ 2 ^ 121) {j : ℕ}
    (hj : j ≤ 128) (hw : (j + 1) * 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (hw2 : ExecFloat.Binary.toNatBits x < 0x7f800000) (hxj : F32.val x ≤ 2 ^ j) {c : Binary64} {q : ℝ}
    (hq : q ≤ 16) (fc : Fin64 c) (hc : |val c - j * Real.log 2| ≤ q / 2 ^ 52)
    (hr : ∀ s : ℝ, (s = 0 ∨ s = 11 / 10 ∧ 2 ^ 52 ≤ F32.val x) →
      11 / 2 * (j * Real.log 2 - Real.log (F32.val x)) + 4 + q + 2 * Real.log (F32.val x) + 1 / 100 +
        s * (Real.log (F32.val x) - 1) ≤ 1345 / 100 * (Real.log (F32.val x) - 1)) :
    let y := rimS m (extM m x) c
      (lgmOut m U Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x - j * 2 ^ 23)) (f64w 0))
    Fin64 y ∧ |val y| ≤ 2 ^ 121 * 100 ∧
      |val y - Real.log (Real.Gamma (F32.val x))| ≤ 16 / 2 ^ 52 * Real.log (Real.Gamma (F32.val x)) := by
  intro y
  obtain ⟨fz, vz⟩ := extM_spec m hx
  have hx0 : 0 < F32.val x := by linarith only [h0]
  obtain ⟨e, fv, vv⟩ := shift_spec hx hw hw2
  set v : Binary32 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x - j * 2 ^ 23)
  have v2 : F32.val v ≤ 1 := by rw [vv, div_le_one (by positivity)]; exact hxj
  have v1 : 1 / 2 ^ 126 ≤ F32.val v := by
    rw [vv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h3 : (2 : ℝ) ^ j ≤ 2 ^ 128 := pow_le_pow_right₀ one_le_two hj
    have h4 : (2 : ℝ) ^ 128 ≤ 2 ^ 23 * 2 ^ 126 := by norm_num
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right h0 (by positivity)))
  obtain ⟨f0, e0⟩ : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
    obtain ⟨a, b⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨a, by unfold f64w; rw [b]; norm_num⟩
  obtain ⟨Mf, Me⟩ := lgmOut_spec m hU hQ fv v1 v2 f0 (by rw [e0]; norm_num)
  rw [e] at Mf Me
  have lv : Real.log (F32.val v) = -(j * Real.log 2 - Real.log (F32.val x)) := by
    rw [vv, Real.log_div hx0.ne' (by positivity), Real.log_pow]; ring
  have hK : 0 ≤ j * Real.log 2 - Real.log (F32.val x) := by
    have := Real.log_nonpos (le_trans (by positivity) v1) v2
    linarith only [this, lv]
  rw [lv, e0, abs_zero, abs_neg, abs_of_nonneg hK, zero_sub, neg_neg] at Me
  have hK1 : (j : ℝ) * Real.log 2 ≤ 89 := by
    have h3 : (j : ℝ) ≤ 128 := by exact_mod_cast hj
    have h4 := mul_le_mul h3 Real.log_two_lt_d9.le (Real.log_nonneg one_le_two) (by norm_num)
    exact h4.trans (by norm_num)
  have Me' : |val (lgmOut m U Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x - j * 2 ^ 23)) (f64w 0)) -
      (j * Real.log 2 - Real.log (val (extM m x)))| ≤
      (11 / 2 * (j * Real.log 2 - Real.log (val (extM m x))) + 4) / 2 ^ 52 := by
    rw [vz]; exact Me.trans (le_of_eq (by ring))
  obtain ⟨hx1, hx2⟩ := half_sub m hx h0 h1
  have fin : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → (s = 0 ∨ s = 11 / 10 ∧ 2 ^ 52 ≤ F32.val x) →
      |val (sub64M m (extM m x) (f64w wHalf64)) - (F32.val x - 1 / 2)| ≤ s / 2 ^ 52 * (F32.val x - 1 / 2) →
      Fin64 y ∧ |val y| ≤ 2 ^ 121 * 100 ∧
        |val y - Real.log (Real.Gamma (F32.val x))| ≤ 16 / 2 ^ 52 * Real.log (Real.Gamma (F32.val x)) :=
    fun s s0 s1 hs hh => by
      obtain ⟨a, b, d⟩ := rimS_spec m fz fc Mf (by rw [vz]; exact h0) (by rw [vz]; exact h1)
        (by rw [vz]; exact hK) hK1 hq s0 s1 hc Me' (by rw [vz]; exact hh) (by rw [vz]; exact hr s hs)
      rw [vz] at b
      exact ⟨a, d, b⟩
  by_cases h : F32.val x < 2 ^ 52
  · exact fin 0 le_rfl (by norm_num) (.inl rfl) (by rw [hx1 h, sub_self, abs_zero, zero_div, zero_mul])
  · exact fin (11 / 10) (by norm_num) (by norm_num) (.inr ⟨rfl, not_lt.1 h⟩) hx2

/-- The words `2^23`, `2^64` and `2^121`. -/
private theorem far_words {x : Binary32} (hx : F32.Fin32 x) (h1 : 0x4b000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7c000000) :
    2 ^ 23 ≤ F32.val x ∧ F32.val x < 2 ^ 121 ∧ (ExecFloat.Binary.toNatBits x < 0x5f800000 → F32.val x ≤ 2 ^ 64) ∧
      (0x5f800000 ≤ ExecFloat.Binary.toNatBits x → 2 ^ 64 ≤ F32.val x) := by
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x := by omega
  have h3 : 0 ≤ F32.val x := (F32.val_word_sign x hx).1 (by omega)
  have c1 := F32.word_cmp32 hx (c := 0x4b000000) (by norm_num)
  have c2 := F32.word_cmp32 hx (c := 0x7c000000) (by norm_num)
  have c3 := F32.word_cmp32 hx (c := 0x5f800000) (by norm_num)
  rw [hm, abs_of_nonneg h3] at c1 c2 c3
  rw [show F32.wordAbs32 0x4b000000 = 2 ^ 23 by unfold F32.wordAbs32; norm_num] at c1
  rw [show F32.wordAbs32 0x7c000000 = 2 ^ 121 by unfold F32.wordAbs32; norm_num] at c2
  rw [show F32.wordAbs32 0x5f800000 = 2 ^ 64 by unfold F32.wordAbs32; norm_num] at c3
  refine ⟨?_, c2.1 h2, fun h => (c3.1 h).le, fun h => ?_⟩
  · rcases h1.eq_or_lt with e | e
    · exact (c1.2.1 e.symm).ge
    · exact (c1.2.2 e).le
  · rcases h.eq_or_lt with e | e
    · exact (c3.2.1 e.symm).ge
    · exact (c3.2.2 e).le

/-- **The far end**: the value. -/
private theorem far_spec (m : Mode) {U : List (BitVec 64)} {Q : List ℕ} (hU : LgOK U Q) (hQ : lgQMOK Q = true)
    {x : Binary32} (hx : F32.Fin32 x) (h1 : 0x4b000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7c000000) :
    Fin64 (rimV m U Q (rimU x) (extM m x)) ∧ |val (rimV m U Q (rimU x) (extM m x))| ≤ 2 ^ 121 * 100 ∧
      |val (rimV m U Q (rimU x) (extM m x)) - Real.log (Real.Gamma (F32.val x))| ≤
        16 / 2 ^ 52 * Real.log (Real.Gamma (F32.val x)) := by
  have hb := F32.bits32_lt x
  obtain ⟨x1, x2, x3, x4⟩ := far_words hx h1 h2
  have hx0 : 0 < F32.val x := by linarith only [x1]
  have e : (rimA (rimU x)).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.word_abs_toNat _ hb
  have eu : (rimU x).toNat = ExecFloat.Binary.toNatBits x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have c1 : (0x36800000#32 : BitVec 32).toNat = 0x36800000 := rfl
  have c2 : (0xb6800000#32 : BitVec 32).toNat = 0xb6800000 := rfl
  have c3 : (0x5f800000#32 : BitVec 32).toNat = 0x5f800000 := rfl
  have ht : ¬ (rimA (rimU x)).toNat < (0x36800000#32 : BitVec 32).toNat := by rw [e, c1]; omega
  have hpl : (rimU x).toNat < (0xb6800000#32 : BitVec 32).toNat := by rw [eu, c2]; omega
  obtain ⟨⟨f1, w1⟩, f2, w2⟩ := ln_words
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have lg : ∀ k : ℕ, (2 : ℝ) ^ k ≤ F32.val x → k * Real.log 2 ≤ Real.log (F32.val x) := fun k hk => by
    have := Real.log_le_log (by positivity) hk
    rwa [Real.log_pow] at this
  have a1 := lg 23 x1
  push_cast at a1
  unfold rimV; dsimp only
  rw [ite_eq_left hpl, ite_eq_right ht, ite_eq_right ht, ite_eq_right ht]
  by_cases h : ExecFloat.Binary.toNatBits x < 0x5f800000
  · have hs : (rimU x).toNat < (0x5f800000#32 : BitVec 32).toNat := by rw [eu, c3]; exact h
    have hw : rimU x - 0x20000000#32 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x - 64 * 2 ^ 23) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, eu, show (0x20000000#32 : BitVec 32).toNat = 0x20000000 from rfl, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_left hs, ite_eq_left hs, hw]
    refine far_core m hU hQ hx x1 x2.le (j := 64) (by norm_num) (by omega) (by omega) (x3 h) (q := 8) (by norm_num) f1
      (by exact_mod_cast w1) fun s hs => ?_
    push_cast
    rcases hs with rfl | ⟨rfl, h52⟩
    · linarith only [a1, l1, l2]
    · have a2 := lg 52 h52
      push_cast at a2
      linarith only [a2, l1, l2]
  · have hs : ¬ (rimU x).toNat < (0x5f800000#32 : BitVec 32).toNat := by rw [eu, c3]; exact h
    have hw : rimU x - 0x40000000#32 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x - 128 * 2 ^ 23) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, eu, show (0x40000000#32 : BitVec 32).toNat = 0x40000000 from rfl, BitVec.toNat_ofNat]
      omega
    have a2 := lg 64 (x4 (not_lt.1 h))
    push_cast at a2
    rw [ite_eq_right hs, ite_eq_right hs, hw]
    refine far_core m hU hQ hx x1 x2.le (j := 128) (by norm_num) (by omega) (by omega)
      (x2.le.trans (by norm_num)) (q := 16) (by norm_num) f2 (by exact_mod_cast w2) fun s hs => ?_
    push_cast
    rcases hs with rfl | ⟨rfl, -⟩
    · linarith only [a2, l1, l2]
    · linarith only [a2, l1, l2]

/-! ## The program -/

/-- A value within the axiom's margin rounds correctly, as do the listed inputs. -/
private theorem round_of {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)} (hcov : lgCover near X = true)
    (hex : lgExcOK X near = true) (hax : LgammafCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hq : F32.val x < 0x1895f1c * 2 ^ 97) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) (h1 : F32.val x ≠ 1)
    (h2 : F32.val x ≠ 2) {y : Binary64} (yf : Fin64 y) (ym : |val y| ≤ 2 ^ 121 * 100)
    (ye : |val y - lgam (F32.val x)| ≤ lgB (F32.val x) (lgam (F32.val x))) :
    F32.IsRound m (lgam (F32.val x)) (cpExc m X (rimU x) (rndM m y)) := by
  have hw := F32.bits32_lt x
  have hc := hax x hx hq hreg h1 h2
  set l := lgam (F32.val x)
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hc
    obtain ⟨n, c1, c2⟩ := hc
    rw [cpExc_unlisted hex m hl]
    obtain ⟨y1, y2, y0, ys⟩ := cell_of_close c1 c2 ye
    exact F32.isRound_of_cell_signed m n yf y0 ys (ym.trans (by rw [F32.maxR, F32.posMax_eq]; norm_num)) y1 y2
      (by linarith only [c1, lgB_nonneg (F32.val x) l]) (by linarith only [c2, lgB_nonneg (F32.val x) l])
  | some v =>
    obtain ⟨n, s⟩ := v
    rw [hl] at hc
    obtain ⟨c1, c2, cs⟩ := hc
    have hcv := List.all_eq_true.1 hcov (ExecFloat.Binary.toNatBits x)
      (List.mem_map_of_mem (f := Prod.fst) (lookup_mem hl))
    simp only [List.contains_iff_mem, List.mem_map] at hcv
    obtain ⟨q, hqX, hq1⟩ := hcv
    rcases cpExc_cases m X (rimU x) (rndM m y) with ⟨_, hnone⟩ | ⟨p, hpE, hpu, hres⟩
    · exact absurd (congrArg (BitVec.ofNat 32) hq1.symm) (hnone q hqX)
    · rw [hres]
      have hp := List.all_eq_true.1 hex p hpE
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨⟨hp32, -⟩, hpc⟩ := hp
      have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
        have := congrArg BitVec.toNat hpu
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32] at this
      rw [← hpx, hl] at hpc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      have hz0 : val (f64w p.2) ≠ 0 := by
        intro hz; rw [hz, abs_zero] at z1
        exact absurd z1 (not_lt.2 (g25_nonneg n))
      exact F32.isRound_of_cell_signed m n zf hz0 (zs.trans cs.symm) zmax z1 z2 c1 c2

private theorem inv_zero : ∀ m : Mode, rndM m (div64M m (f64w wLOne) (f64w 0)) = F32.inf32 := by
  intro m; cases m <;> decide +kernel

/-- What the ends give: the value of `lgCRF`, or a correct rounding. -/
private theorem rim_cases (m : Mode) {T U : List (BitVec 64)} {Q : List ℕ} {W : TMod} {X : List (ℕ × ℕ)}
    {near : List (ℕ × ℕ × Bool)} (h : LgmOK T U Q W X near) (hT : rimRowOK T = true) (hax : LgammafCell near)
    (W' : CPWords) (TW : TgWords) {x : Binary32} (h2 : rimEnd (rimU x)) :
    cpExc m X (rimU x) (rndM m (rimV m U Q (rimU x) (extM m x))) = lgCRF m W' TW X x ∨
      F32.Fin32 x ∧ (∀ n : ℕ, F32.val x ≠ -(n : ℝ)) ∧ F32.val x ≠ 1 ∧ F32.val x ≠ 2 ∧
        F32.IsRound m (lgam (F32.val x)) (cpExc m X (rimU x) (rndM m (rimV m U Q (rimU x) (extM m x)))) := by
  have hb := F32.bits32_lt x
  have e : (rimA (rimU x)).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.word_abs_toNat _ hb
  have eu : (rimU x).toNat = ExecFloat.Binary.toNatBits x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have c1 : (0x36800000#32 : BitVec 32).toNat = 0x36800000 := rfl
  have c3 : (0x80000000#32 : BitVec 32).toNat = 0x80000000 := rfl
  have c5 : (0x14800000#32 : BitVec 32).toNat = 0x14800000 := rfl
  have c6 : (0x00800000#32 : BitVec 32).toNat = 0x00800000 := rfl
  have c7 : (0x7f000000#32 : BitVec 32).toNat = 0x7f000000 := rfl
  have c8 : (0x7b800000#32 : BitVec 32).toNat = 0x7b800000 := rfl
  have c9 : (0xb6800000#32 : BitVec 32).toNat = 0xb6800000 := rfl
  unfold rimEnd rimK at h2
  have k1 : ¬ (rimA (rimU x) - 0x36800000#32).toNat < (0x14800000#32 : BitVec 32).toNat := fun a => by
    rw [ite_eq_left a] at h2
    by_cases s : (rimU x).toNat < (0x80000000#32 : BitVec 32).toNat
    · rw [ite_eq_left s] at h2; exact absurd h2 (by decide)
    · rw [ite_eq_right s] at h2; exact absurd h2 (by decide)
  rw [ite_eq_right k1, BitVec.toNat_sub, c6, e] at h2
  rw [BitVec.toNat_sub, c1, c5, e] at k1
  have hw : 0x00800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∧
      (ExecFloat.Binary.toNatBits x < 0x80000000 → ExecFloat.Binary.toNatBits x < 0x7c000000) := by
    by_cases s : (rimU x).toNat < (0x80000000#32 : BitVec 32).toNat
    · rw [ite_eq_left s, c8] at h2; omega
    · rw [ite_eq_right s, c7] at h2; rw [eu, c3] at s; omega
  obtain ⟨w1, w2, w3⟩ := hw
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  by_cases hn : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x36800000
  · -- near zero
    right
    have h0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
    have c := (F32.word_cmp32 hx (c := 0x36800000) (by norm_num)).1 hn
    rw [show F32.wordAbs32 0x36800000 = 1 / 2 ^ 18 by unfold F32.wordAbs32; norm_num] at c
    have hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ) := fun n hv => by
      rw [hv, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at c
      have hn1 : (n : ℝ) < 1 := c.trans (by norm_num)
      have : n = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hn1)
      rw [this] at hv; exact h0 (by rw [hv]; simp)
    have n1 : F32.val x ≠ 1 := fun h => by rw [h] at c; norm_num at c
    have n2 : F32.val x ≠ 2 := fun h => by rw [h] at c; norm_num at c
    have ht : (rimA (rimU x)).toNat < (0x36800000#32 : BitVec 32).toNat := by rw [e, c1]; exact hn
    have hpl : (rimU x).toNat < (0xb6800000#32 : BitVec 32).toNat := by rw [eu, c9]; omega
    have hv : rimV m U Q (rimU x) (extM m x) = lgmOut m U Q (rimA (rimU x)) (rimL m (extM m x)) := by
      unfold rimV; dsimp only
      rw [ite_eq_left hpl, ite_eq_left ht, ite_eq_left ht, ite_eq_left ht]
    obtain ⟨y1, y2, y3⟩ := near_spec m h hT hx w1 hn
    refine ⟨hx, hreg, n1, n2, round_of h.cover h.excOK hax m hx ?_ hreg n1 n2 (by rw [hv]; exact y1)
      (by rw [hv]; exact y2.trans (by norm_num)) (by rw [hv]; exact y3)⟩
    exact ((abs_lt.1 c).2).trans (by norm_num)
  by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
  · -- Stirling's series
    right
    obtain ⟨x1, x2, -, -⟩ := far_words hx (by omega) (w3 hp)
    obtain ⟨y1, y2, y3⟩ := far_spec m h.log h.logM hx (by omega) (w3 hp)
    have hx0 : 0 < F32.val x := by linarith only [x1]
    have hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ) := fun n hv => by
      have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [h4, hv, hx0]
    have n1 : F32.val x ≠ 1 := fun h => by rw [h] at x1; norm_num at x1
    have n2 : F32.val x ≠ 2 := fun h => by rw [h] at x1; norm_num at x1
    have hl : lgam (F32.val x) = Real.log (Real.Gamma (F32.val x)) := by
      unfold lgam; rw [abs_of_pos (_root_.Real.Gamma_pos_of_pos hx0)]
    have hl0 : 0 ≤ Real.log (Real.Gamma (F32.val x)) := by
      have := (abs_nonneg _).trans y3
      exact nonneg_of_mul_nonneg_right this (by norm_num)
    refine ⟨hx, hreg, n1, n2, round_of h.cover h.excOK hax m hx (x2.trans (by norm_num)) hreg n1 n2 y1 y2 ?_⟩
    rw [hl]
    unfold lgB
    rw [ite_eq_left (le_trans (by norm_num) x1), abs_of_nonneg hl0]
    exact y3
  -- the negative integers
  left
  have h0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hlow : (2 : ℝ) ^ (23 : ℤ) ≤ |F32.val x| := by
    have c := F32.word_cmp32 hx (c := 0x4b000000) (by norm_num)
    rw [show F32.wordAbs32 0x4b000000 = 2 ^ (23 : ℤ) by unfold F32.wordAbs32; norm_num] at c
    rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x4b000000 ∨
      0x4b000000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
    · exact (c.2.1 h).ge
    · exact (c.2.2 h).le
  obtain ⟨n, hn'⟩ := F32.exists_int_of_le (F32.onGrid_val hx) _ hlow
  rw [show (23 : ℤ) - 23 = 0 by norm_num, zpow_zero, mul_one] at hn'
  have hneg : F32.val x < 0 := lt_of_le_of_ne ((F32.val_word_sign x hx).2.1 (by omega)) h0
  have hnn : n < 0 := by rw [hn'] at hneg; exact_mod_cast hneg
  have hv : F32.val x = -((n.natAbs : ℕ) : ℝ) := by
    rw [hn', show ((n.natAbs : ℕ) : ℝ) = ((n.natAbs : ℤ) : ℝ) from (Int.cast_natCast _).symm,
      Int.ofNat_natAbs_of_nonpos hnn.le]
    push_cast; ring
  have hpl : ¬ (rimU x).toNat < (0xb6800000#32 : BitVec 32).toNat := by rw [eu, c9]; omega
  unfold lgCRF; dsimp only
  congr 1
  rw [endsF_pole hx (by omega : 0 < n.natAbs) hv]
  have hr : rimV m U Q (rimU x) (extM m x) = div64M m (f64w wLOne) (f64w 0) := by
    unfold rimV; dsimp only
    rw [ite_eq_right (c := (rimU x).toNat < (0xb6800000#32 : BitVec 32).toNat) hpl, ite_eq_right hpl]
  rw [hr]; exact inv_zero m

/-- **The program** rounds correctly in every mode in which `p` and `lgCRFn` do. -/
theorem lgRimFn_spec {m : Mode} {T U : List (BitVec 64)} {Q : List ℕ} {W : TMod} {X : List (ℕ × ℕ)}
    {near : List (ℕ × ℕ × Bool)} (h : LgmOK T U Q W X near) (hT : rimRowOK T = true) (hax : LgammafCell near)
    {H : ExHash2} {K : List (BitVec 32)} {V : List (BitVec 64)} (hH : H.ok X K V = true) {W' : CPWords}
    {TW : TgWords} {p : Fn1} {nm : String} (hp : LgammaSpec32RM m (p.runM m))
    (hg : LgammaSpec32RM m ((lgCRFn W' TW H K V nm).runM m)) (main slow name : String) :
    LgammaSpec32RM m ((lgRimFn U Q H K V p (lgCRFn W' TW H K V nm) main slow name).runM m) := by
  set F := (lgRimFn U Q H K V p (lgCRFn W' TW H K V nm) main slow name).runM m with hF
  have cs : ∀ x : Binary32, F x = p.runM m x ∨ F x = (lgCRFn W' TW H K V nm).runM m x ∨
      F32.Fin32 x ∧ (∀ n : ℕ, F32.val x ≠ -(n : ℝ)) ∧ F32.val x ≠ 1 ∧ F32.val x ≠ 2 ∧
        F32.IsRound m (lgam (F32.val x)) (F x) := fun x => by
    rw [hF, lgRimFn_runM hH]
    split_ifs with h1 h2
    · exact .inl rfl
    · rcases rim_cases m h hT hax W' TW h2 with e | e
      · exact .inr (.inl (by rw [e, lgCRFn_runM m W' TW hH]))
      · exact .inr (.inr e)
    · exact .inr (.inl rfl)
  have pick : ∀ (P : Binary32 → Prop) (x : Binary32),
      ¬ (F32.Fin32 x ∧ (∀ n : ℕ, F32.val x ≠ -(n : ℝ)) ∧ F32.val x ≠ 1 ∧ F32.val x ≠ 2) →
      P (p.runM m x) → P ((lgCRFn W' TW H K V nm).runM m x) → P (F x) := fun P x hx a b => by
    rcases cs x with e | e | e
    · rw [e]; exact a
    · rw [e]; exact b
    · exact absurd ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩ hx
  have v0 : F32.val F32.zero32 = -((0 : ℕ) : ℝ) := by
    have := (F32.of_decodes (w := 0) (q := 0) (by decide +kernel)).2
    exact this.trans (by norm_num)
  have vn : F32.val nzero32 = -((0 : ℕ) : ℝ) := by
    have := (F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)).2
    exact this.trans (by norm_num)
  have v1 : F32.val one32 = 1 := by
    have := (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
    exact this.trans (by norm_num)
  have v2 : F32.val two32 = 2 := by
    have := (F32.of_decodes (w := 0x40000000) (q := 2) (by decide +kernel)).2
    exact this.trans (by norm_num)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg
  refine ⟨fun x hx hr => ?_, fun x hx => pick (fun y => ExecFloat.Binary.isNaN y = true) x
      (fun h => F32.nan_not_fin hx h.1) (p2 x hx) (g2 x hx),
    pick (· = F32.inf32) _ (fun h => h.2.1 0 v0) p3 g3, pick (· = F32.inf32) _ (fun h => h.2.1 0 vn) p4 g4,
    pick (· = F32.inf32) _ (fun h => absurd h.1 (by decide)) p5 g5,
    pick (· = F32.inf32) _ (fun h => absurd h.1 (by decide)) p6 g6,
    pick (· = F32.zero32) _ (fun h => h.2.2.1 v1) p7 g7, pick (· = F32.zero32) _ (fun h => h.2.2.2 v2) p8 g8,
    fun x hx n hn hv => pick (· = F32.inf32) x (fun h => h.2.1 n hv) (p9 x hx n hn hv) (g9 x hx n hn hv)⟩
  rcases cs x with e | e | e
  · rw [e]; exact p1 x hx hr
  · rw [e]; exact g1 x hx hr
  · exact e.2.2.2.2

/-- A function that gives on every input what one of two correct ones gives is correct. -/
theorem lgammaSpec32RM_pick {m : Mode} {F p g : Binary32 → Binary32} (hp : LgammaSpec32RM m p)
    (hg : LgammaSpec32RM m g) (h : ∀ x, F x = p x ∨ F x = g x) : LgammaSpec32RM m F := by
  have pick : ∀ (P : Binary32 → Prop) (x : Binary32), P (p x) → P (g x) → P (F x) := fun P x a b => by
    rcases h x with e | e
    · rw [e]; exact a
    · rw [e]; exact b
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg
  exact ⟨fun x hx hr => pick (F32.IsRound m (lgam (F32.val x))) x (p1 x hx hr) (g1 x hx hr),
    fun x hx => pick (fun y => ExecFloat.Binary.isNaN y = true) x (p2 x hx) (g2 x hx),
    pick (· = F32.inf32) _ p3 g3, pick (· = F32.inf32) _ p4 g4, pick (· = F32.inf32) _ p5 g5,
    pick (· = F32.inf32) _ p6 g6, pick (· = F32.zero32) _ p7 g7, pick (· = F32.zero32) _ p8 g8,
    fun x hx n hn hv => pick (· = F32.inf32) x (p9 x hx n hn hv) (g9 x hx n hn hv)⟩

end Mathri.Lgamma
