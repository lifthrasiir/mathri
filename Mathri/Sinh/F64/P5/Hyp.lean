/-
Proof of `mathri_sinh_p5` and `mathri_cosh_p5` (`Mathri.Sinh.F64.P5.HypFn`), with no axiom. With
`D = (2^(n/512) + 2^(-n/512))/2`, about `cosh x`, in units of `2^-53`:

* the two table entries, each to nearest, cost `D`; the sum `a` of the two `|a|`;
* the products with `r`, below `2^-10.5`, cost `D/50`;
* `cosh r ≈ 1 + C2·r²` costs `13.6·|a|`, and the last rounding `|y|`.

For `sinh` from `17/256` up, `D ≤ 15.2·|sinh x|`: less than 32 units in all.
-/
module

public import Mathri.Sinh.F64.P5.HypFn
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The unit of the errors. -/
local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

/-! ## The polynomials -/

/-- The value of `C2`. -/
private noncomputable def c2 : ℝ := 536870929 / 1073741824
private noncomputable def c3 : ℝ := 6004799503160661 / 36028797018963968

private theorem h5_consts : (Fin64 (d64 wH5C2) ∧ val (d64 wH5C2) = c2) ∧
    (Fin64 (d64 wH5C3) ∧ val (d64 wH5C3) = c3) ∧
    Fin64 (d64 wQSHb) ∧ val (d64 wQSHb) = 6755399441055744 + ((-512 : ℤ) : ℝ) := by
  have h2 := of_decodes (w := wH5C2) (q := 536870929 / 2 ^ 30) (by decide +kernel)
  have h3 := of_decodes (w := wH5C3) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  have h4 := of_decodes (w := wQSHb) (q := 6755399441055232) (by decide +kernel)
  refine ⟨⟨h2.1, by rw [h2.2]; unfold c2; norm_num⟩, ⟨h3.1, by rw [h3.2]; unfold c3; norm_num⟩, h4.1,
    by rw [h4.2]; norm_num⟩

private theorem h5_poly {z : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8) :
    |1 + z * z * c2 - Real.cosh z| ≤ 1360 / 100 * e₅₃ ∧
      |z + z * z * z * c3 - Real.sinh z| ≤ 12 / 1000 * e₅₃ := by
  have b1 := Real.exp_bound (x := z) (hz.trans (by norm_num)) (n := 8) (by norm_num)
  have b2 := Real.exp_bound (x := -z) (by rw [abs_neg]; exact hz.trans (by norm_num)) (n := 8)
    (by norm_num)
  rw [abs_neg] at b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b1 b2
  have h8 : |z| ^ 8 ≤ (67691 / 10 ^ 8) ^ 8 := pow_le_pow_left₀ (abs_nonneg z) hz 8
  have hw0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hw1 : z ^ 2 ≤ (67691 / 10 ^ 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  obtain ⟨p1, p2⟩ := abs_le.1 b1
  obtain ⟨q1, q2⟩ := abs_le.1 b2
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor
  · -- `t²/24 - (c2 - 1/2)·t`, `t = z²`
    have k1 : 0 ≤ (z ^ 2 - 38 / 10 ^ 8 / 2) ^ 2 := sq_nonneg _
    have k2 : 0 ≤ z ^ 2 * ((67691 / 10 ^ 8) ^ 2 - z ^ 2) := mul_nonneg hw0 (by linarith only [hw1])
    have k3 : z ^ 6 ≤ (67691 / 10 ^ 8) ^ 6 := by
      rw [show z ^ 6 = (z ^ 2) ^ 3 by ring, show ((67691 : ℝ) / 10 ^ 8) ^ 6 = ((67691 / 10 ^ 8) ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ hw0 hw1 3
    have k4 : 0 ≤ z ^ 6 := by positivity
    unfold c2
    rw [abs_le]; push_cast at p1 p2 q1 q2; norm_num at p1 p2 q1 q2 k1 k2 k3 h8 hw1 ⊢
    constructor <;> linarith only [p1, p2, q1, q2, k1, k2, k3, k4, h8, hw0, hw1]
  · have k5 : |z| ^ 5 ≤ (67691 / 10 ^ 8) ^ 5 := pow_le_pow_left₀ (abs_nonneg z) hz 5
    have k7 : |z| ^ 7 ≤ (67691 / 10 ^ 8) ^ 7 := pow_le_pow_left₀ (abs_nonneg z) hz 7
    have k3 : |z| ^ 3 ≤ (67691 / 10 ^ 8) ^ 3 := pow_le_pow_left₀ (abs_nonneg z) hz 3
    rw [← abs_pow] at k3 k5 k7
    obtain ⟨a1, a2⟩ := abs_le.1 k3
    obtain ⟨a3, a4⟩ := abs_le.1 k5
    obtain ⟨a5, a6⟩ := abs_le.1 k7
    unfold c3
    rw [abs_le]; push_cast at p1 p2 q1 q2; norm_num at p1 p2 q1 q2 a1 a2 a3 a4 a5 a6 h8 ⊢
    constructor <;> linarith only [p1, p2, q1, q2, a1, a2, a3, a4, a5, a6, h8]

/-! ## The evaluation -/

/-- One rounding, relative to a scale `D ≥ 1`. -/
private theorem rnd_D {x v D κ : ℝ} (hD : 1 / 2 ≤ D) (h : |x - v| ≤ e₅₃ * |v| + 1 / 2 ^ 200)
    (hv : |v| ≤ κ * D) : |x - v| ≤ (κ + 1 / 2 ^ 100) * e₅₃ * D := by
  norm_num [-abs_mul] at h ⊢; linarith only [h, hv, hD]

/-- **`fma(r, fma(r, fma(b·r, c3, a·c2), b), a)`** against `A·cosh z + B·sinh z`. -/
private theorem h5Y_spec {r a b : Binary64} {z A B D Ea : ℝ} (fr : Fin64 r) (fa : Fin64 a) (fb : Fin64 b)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrz : |val r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) (hD1 : 1 / 2 ≤ D)
    (hD2 : D ≤ 2 ^ 57) (hA : |A| ≤ D) (hB : |B| ≤ D) (ea : |val a - A| ≤ Ea) (hEa : Ea ≤ 3 * e₅₃ * D)
    (eb : |val b - B| ≤ 3 * e₅₃ * D) :
    Fin64 (h5Y r a b) ∧ |val (h5Y r a b) - (A * Real.cosh z + B * Real.sinh z)| ≤
      Ea + 1360 / 100 * e₅₃ * |A| + 3 / 100 * e₅₃ * D +
        e₅₃ * |A * Real.cosh z + B * Real.sinh z| := by
  obtain ⟨⟨f2, v2⟩, ⟨f3, v3⟩, -, -⟩ := h5_consts
  have hD0 : 0 < D := by linarith only [hD1]
  have hr : |val r| ≤ 6770 / 10 ^ 7 := by
    have := abs_le_of_sub hrz; norm_num [-abs_mul] at this ⊢; linarith only [this, hz]
  have k2 : |c2| ≤ 6 / 10 := by unfold c2; norm_num [abs_le]
  have k3 : |c3| ≤ 2 / 10 := by unfold c3; norm_num [abs_le]
  have k2' : |val (d64 wH5C2)| ≤ 6 / 10 := by rw [v2]; exact k2
  have k3' : |val (d64 wH5C3)| ≤ 2 / 10 := by rw [v3]; exact k3
  have ha : |val a| ≤ 1001 / 1000 * D := by
    have := abs_le_of_sub ea; norm_num [-abs_mul] at hEa; linarith only [this, hA, hEa, hD0]
  have hb : |val b| ≤ 1001 / 1000 * D := by
    have := abs_le_of_sub eb; norm_num [-abs_mul] at this; linarith only [this, hB, hD0]
  have ha' : |val a| ≤ 2 ^ 58 := ha.trans (by norm_num [-abs_mul] at hD2 ⊢; linarith only [hD2])
  have hb' : |val b| ≤ 2 ^ 58 := hb.trans (by norm_num [-abs_mul] at hD2 ⊢; linarith only [hD2])
  -- the operations
  obtain ⟨fm, em, am⟩ := rn_mul fb fr hb' hr (by norm_num)
  obtain ⟨fp, ep, ap⟩ := rn_mul fa f2 ha' k2' (by norm_num)
  obtain ⟨ft, et, at'⟩ := rn_fma fm f3 fp am k3' ap (by norm_num)
  obtain ⟨fq, eq, aq⟩ := rn_fma fr ft fb hr at' hb' (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_fma fr fq fa hr aq ha' (by norm_num)
  unfold h5Y
  rw [v2] at ep
  rw [v3] at et
  set m := b * r
  set p := a * d64 wH5C2
  set t := ExecFloat.Binary.fma m (d64 wH5C3) p
  set q := ExecFloat.Binary.fma r t b
  set y := ExecFloat.Binary.fma r q a
  have br : |val b * val r| ≤ 1 / 1000 * D := by
    have := pm hb hr; norm_num [-abs_mul] at this ⊢; linarith only [this, hD0]
  have ac : |val a * c2| ≤ 602 / 1000 * D := by
    have := pm ha k2; norm_num [-abs_mul] at this ⊢; linarith only [this, hD0]
  have em' := rnd_D hD1 (weaken_η em) br
  have ep' := rnd_D hD1 (weaken_η ep) ac
  have hm : |val m| ≤ 2 / 1000 * D := by
    have := abs_le_of_sub em'; norm_num [-abs_mul] at this ⊢; linarith only [this, br, hD0]
  have hp : |val p| ≤ 603 / 1000 * D := by
    have := abs_le_of_sub ep'; norm_num [-abs_mul] at this ⊢; linarith only [this, ac, hD0]
  have hmp : |val m * c3 + val p| ≤ 604 / 1000 * D := by
    have := (abs_add_le (val m * c3) (val p)).trans (add_le_add (pm hm k3) hp)
    norm_num [-abs_mul] at this ⊢; linarith only [this, hD0]
  have et' := rnd_D hD1 (weaken_η et) hmp
  have ht : |val t| ≤ 605 / 1000 * D := by
    have := abs_le_of_sub et'; norm_num [-abs_mul] at this ⊢; linarith only [this, hmp, hD0]
  have hrt : |val r * val t| ≤ 1 / 1000 * D := by
    have := pm hr ht; norm_num [-abs_mul] at this ⊢; linarith only [this, hD0]
  have hrb : |val r * val t + val b| ≤ 1002 / 1000 * D :=
    (abs_add_le _ _).trans (by linarith only [hrt, hb])
  have eq' := rnd_D hD1 (weaken_η eq) hrb
  -- against the exact values
  have hz2 : |z * c3| ≤ 1 / 1000 := (pm hz k3).trans (by norm_num)
  -- `t`
  have e1 : |val t - (B * z * c3 + A * c2)| ≤ 5 * e₅₃ * D := by
    have s : val t - (B * z * c3 + A * c2) = (val t - (val m * c3 + val p)) +
        (val m - val b * val r) * c3 + (val p - val a * c2) +
        ((val b - B) * (val r * c3) + B * ((val r - z) * c3) + (val a - A) * c2) := by ring
    have a1 := pm em' k3
    have a2 := pm eb (pm hr k3)
    have a3 := pm hB (pm hrz k3)
    have a4 := pm (ea.trans hEa) k2
    have b1 := abs_add_le (val t - (val m * c3 + val p)) ((val m - val b * val r) * c3)
    have b2 := abs_add_le ((val t - (val m * c3 + val p)) + (val m - val b * val r) * c3)
      (val p - val a * c2)
    have b3 := abs_add_le ((val t - (val m * c3 + val p)) + (val m - val b * val r) * c3 +
      (val p - val a * c2)) ((val b - B) * (val r * c3) + B * ((val r - z) * c3) + (val a - A) * c2)
    have b4 := abs_add_le ((val b - B) * (val r * c3) + B * ((val r - z) * c3)) ((val a - A) * c2)
    have b5 := abs_add_le ((val b - B) * (val r * c3)) (B * ((val r - z) * c3))
    rw [s]
    norm_num [-abs_mul] at a1 a2 a3 a4 et' ep' ⊢
    linarith only [a1, a2, a3, a4, b1, b2, b3, b4, b5, et', ep', hD0]
  -- `q`
  have hG : |B * z * c3 + A * c2| ≤ 605 / 1000 * D := by
    have := (abs_add_le (B * (z * c3)) (A * c2)).trans (add_le_add (pm hB hz2) (pm hA k2))
    rw [mul_assoc]; norm_num [-abs_mul] at this ⊢; linarith only [this, hD0]
  have e2 : |val q - (z * (B * z * c3 + A * c2) + B)| ≤ 5 * e₅₃ * D := by
    have s : val q - (z * (B * z * c3 + A * c2) + B) = (val q - (val r * val t + val b)) +
        val r * (val t - (B * z * c3 + A * c2)) + (val r - z) * (B * z * c3 + A * c2) +
        (val b - B) := by ring
    have a1 := pm hr e1
    have a2 := pm hrz hG
    have b1 := abs_add_le (val q - (val r * val t + val b)) (val r * (val t - (B * z * c3 + A * c2)))
    have b2 := abs_add_le ((val q - (val r * val t + val b)) +
      val r * (val t - (B * z * c3 + A * c2))) ((val r - z) * (B * z * c3 + A * c2))
    have b3 := abs_add_le ((val q - (val r * val t + val b)) +
      val r * (val t - (B * z * c3 + A * c2)) + (val r - z) * (B * z * c3 + A * c2)) (val b - B)
    rw [s]
    norm_num [-abs_mul] at a1 a2 eq' eb ⊢
    linarith only [a1, a2, b1, b2, b3, eq', eb, hD0]
  have hQ : |z * (B * z * c3 + A * c2) + B| ≤ 1002 / 1000 * D := by
    have := (abs_add_le (z * (B * z * c3 + A * c2)) B).trans (add_le_add (pm hz hG) hB)
    norm_num [-abs_mul] at this ⊢; linarith only [this, hD0]
  -- the sum before its rounding
  obtain ⟨P1, P2⟩ := h5_poly hz
  set Y := A * Real.cosh z + B * Real.sinh z
  have e3 : |val r * val q + val a - Y| ≤ Ea + 1360 / 100 * e₅₃ * |A| + 25 / 1000 * e₅₃ * D := by
    have s : val r * val q + val a - Y = (val a - A) + A * (1 + z * z * c2 - Real.cosh z) +
        (B * (z + z * z * z * c3 - Real.sinh z) + val r * (val q - (z * (B * z * c3 + A * c2) + B)) +
        (val r - z) * (z * (B * z * c3 + A * c2) + B)) := by ring
    have a1 := pm (le_refl |A|) P1
    have a2 := pm hB P2
    have a3 := pm hr e2
    have a4 := pm hrz hQ
    have b1 := abs_add_le ((val a - A) + A * (1 + z * z * c2 - Real.cosh z))
      (B * (z + z * z * z * c3 - Real.sinh z) + val r * (val q - (z * (B * z * c3 + A * c2) + B)) +
        (val r - z) * (z * (B * z * c3 + A * c2) + B))
    have b2 := abs_add_le (val a - A) (A * (1 + z * z * c2 - Real.cosh z))
    have b3 := abs_add_le (B * (z + z * z * z * c3 - Real.sinh z) +
      val r * (val q - (z * (B * z * c3 + A * c2) + B))) ((val r - z) * (z * (B * z * c3 + A * c2) + B))
    have b4 := abs_add_le (B * (z + z * z * z * c3 - Real.sinh z))
      (val r * (val q - (z * (B * z * c3 + A * c2) + B)))
    rw [s]
    norm_num [-abs_mul] at a1 a2 a3 a4 ⊢
    linarith only [a1, a2, a3, a4, b1, b2, b3, b4, ea, hD0]
  refine ⟨fy, ?_⟩
  have ey' := weaken_η ey
  have h1 := abs_add_le (val y - (val r * val q + val a)) (val r * val q + val a - Y)
  rw [show val y - (val r * val q + val a) + (val r * val q + val a - Y) = val y - Y by ring] at h1
  have h2 := abs_le_of_sub e3
  norm_num [-abs_mul] at ey' e3 h2 hEa ⊢
  linarith only [ey', e3, h1, h2, hA, hEa, hD1]

/-! ## The table -/

/-- What an entry gives: `t` within half a unit of `e^X/e^z`. -/
private theorem h5_entry {t : Binary64} {X z h lam : ℝ} {n k : ℤ} {j : ℕ} (vt : val t = h * 2 ^ k)
    (h1 : 1 ≤ h) (hlam : |lam| ≤ 1 / 2 ^ 53)
    (hT : |h * (1 + lam) - (2 : ℝ) ^ ((j : ℝ) / 512)| ≤ h * (1 + lam) / 2 ^ 74)
    (hzX : z = X - n * (Real.log 2 / 512)) (hn : n = 512 * k + j) :
    ∃ G : ℝ, 0 < G ∧ Real.exp X = G * Real.exp z ∧ |val t - G| ≤ (1 + 1 / 2 ^ 18) * e₅₃ * G := by
  have hk := two_zpow_pos k
  set A : ℝ := (2 : ℝ) ^ ((j : ℝ) / 512)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨2 ^ k * A, mul_pos hk hA, quickExp hzX hn, ?_⟩
  obtain ⟨l1, l2⟩ := abs_le.1 hlam
  have m1 := mul_le_mul_of_nonneg_left l1 (by linarith only [h1] : 0 ≤ h)
  have m2 := mul_le_mul_of_nonneg_left l2 (by linarith only [h1] : 0 ≤ h)
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  have hd : |h - A| ≤ (1 + 1 / 2 ^ 18) * e₅₃ * A := by
    rw [abs_le]; norm_num at m1 m2 t1 t2 ⊢
    constructor <;> linarith only [m1, m2, t1, t2, h1]
  rw [vt, show h * 2 ^ k - 2 ^ k * A = 2 ^ k * (h - A) by ring, abs_mul, abs_of_pos hk]
  have := mul_le_mul_of_nonneg_left hd hk.le
  linarith only [this]

/-- **The kernel**: the entries `tp`, `tm` near `P`, `M` with `e^x/2 = P·e^z`, `e^-x/2 = M·e^-z`. -/
private theorem h5_red {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| ≤ 40) :
    ∃ z P M : ℝ, |z| ≤ 67691 / 10 ^ 8 ∧ Fin64 (h5R x) ∧ |val (h5R x) - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97 ∧
      0 < P ∧ 0 < M ∧ Fin64 (h5P T x) ∧ Fin64 (h5M T x) ∧
      |val (h5P T x) - P| ≤ (1 + 1 / 2 ^ 18) * e₅₃ * P ∧
      |val (h5M T x) - M| ≤ (1 + 1 / 2 ^ 18) * e₅₃ * M ∧
      Real.exp (val x) / 2 = P * Real.exp z ∧ Real.exp (-val x) / 2 = M * Real.exp (-z) := by
  obtain ⟨-, -, fS, vS⟩ := h5_consts
  obtain ⟨n, -, fr, hrz, hz, hmod⟩ := quickERed (b := -512) hx (hxa.trans (by norm_num)) fS vS
    (by norm_num)
  obtain ⟨n1, n2⟩ := abs_le.1 (quickN (N := 29547) hxa hz (by norm_num))
  have hw := toNatBits_lt64 (ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb))
  unfold h5R h5P h5M h5S
  set w := ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb))
  have hu : 0xfffffffffffffc00#64 - BitVec.ofNat 64 w = BitVec.ofNat 64 (2 ^ 65 - 1024 - w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  obtain ⟨k, j, h, lam, -, hnk, -, -, ft, -, vt, -, h1, -, hlam, hTj⟩ :=
    quickT_spec hT w (n - 512) (by omega) (by omega) (by omega)
  obtain ⟨k', j', h', lam', -, hnk', -, -, ft', -, vt', -, h1', -, hlam', hTj'⟩ :=
    quickT_spec hT (2 ^ 65 - 1024 - w) (-n - 512) (by omega) (by omega) (by omega)
  rw [hu]
  obtain ⟨P, hP, eP, dP⟩ := h5_entry (X := val x - Real.log 2) vt h1 hlam hTj
    (z := val x - n * (Real.log 2 / 512)) (by push_cast; ring) hnk
  obtain ⟨M, hM, eM, dM⟩ := h5_entry (X := -val x - Real.log 2) vt' h1' hlam' hTj'
    (z := -(val x - n * (Real.log 2 / 512))) (by push_cast; ring) hnk'
  rw [Real.exp_sub, Real.exp_log (by norm_num)] at eP eM
  exact ⟨_, P, M, hz, fr, hrz, hP, hM, ft, ft', dP, dM, eP, eM⟩

/-- `cosh x` and `sinh x` from the parts, and the scale `D = P + M`. -/
private theorem h5_parts {X z P M : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8) (hP : 0 < P) (hM : 0 < M)
    (eP : Real.exp X / 2 = P * Real.exp z) (eM : Real.exp (-X) / 2 = M * Real.exp (-z)) :
    Real.cosh X = (P + M) * Real.cosh z + (P - M) * Real.sinh z ∧
      Real.sinh X = (P - M) * Real.cosh z + (P + M) * Real.sinh z ∧
      P + M ≤ 1001 / 1000 * Real.cosh X ∧ 1 / 2 ≤ P + M ∧
      |P - M| ≤ |Real.sinh X| + 7 / 10000 * (P + M) := by
  have e1 := Real.cosh_eq z
  have e2 := Real.sinh_eq z
  have c : Real.cosh X = (P + M) * Real.cosh z + (P - M) * Real.sinh z := by
    rw [Real.cosh_eq, add_div, eP, eM, e1, e2]; ring
  have s : Real.sinh X = (P - M) * Real.cosh z + (P + M) * Real.sinh z := by
    rw [Real.sinh_eq, sub_div, eP, eM, e1, e2]; ring
  have hs : |Real.sinh z| ≤ 69 / 100000 := by
    have h := (h5_poly hz).2
    have k3 : |c3| ≤ 2 / 10 := by unfold c3; norm_num [abs_le]
    have h2 := pm (pm (pm hz hz) hz) k3
    have h3 := abs_sub_abs_le_abs_sub (Real.sinh z) (z + z * z * z * c3)
    rw [abs_sub_comm] at h3
    have h4 := abs_add_le z (z * z * z * c3)
    norm_num [-abs_mul] at h h2 ⊢; linarith only [h, h2, h3, h4, hz]
  have hc : 1 ≤ Real.cosh z := Real.one_le_cosh z
  have hD : 0 < P + M := by linarith only [hP, hM]
  have hd : |P - M| ≤ P + M := by rw [abs_le]; constructor <;> linarith only [hP, hM]
  have m1 := pm hd hs
  have m2 := mul_le_mul_of_nonneg_left hc hD.le
  have m3 := (abs_le.1 m1).1
  have hge : (P + M) * (99931 / 100000) ≤ Real.cosh X := by rw [c]; linarith only [m2, m3]
  refine ⟨c, s, by linarith only [hge, hD], ?_, ?_⟩
  · -- `P·M = 1/4`
    have hPM : P * M = 1 / 4 := by
      have h : Real.exp X / 2 * (Real.exp (-X) / 2) = P * M := by
        rw [eP, eM]
        have : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination P * M * this
      have h2 : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith only [h, h2]
    by_contra hc2
    rw [not_le] at hc2
    have h3 := sq_nonneg (P - M)
    have h4 : (P + M) ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hc2 hD.le (by norm_num)
    linarith only [h3, h4, hPM, show (P + M) ^ 2 = (P - M) ^ 2 + 4 * (P * M) by ring]
  · have m4 := pm (abs_of_pos hD).le hs
    have h1 : |P - M| ≤ |(P - M) * Real.cosh z| := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hc] : 0 ≤ Real.cosh z)]
      have := mul_le_mul_of_nonneg_left hc (abs_nonneg (P - M)); linarith only [this]
    have h2 := abs_sub (Real.sinh X) ((P + M) * Real.sinh z)
    rw [show Real.sinh X - (P + M) * Real.sinh z = (P - M) * Real.cosh z by rw [s]; ring] at h2
    linarith only [h1, h2, m4, hD]

/-- The two sums of the entries. -/
private theorem h5_sums {tp tm : Binary64} {P M : ℝ} (fp : Fin64 tp) (fm : Fin64 tm) (hP : 0 < P)
    (hM : 0 < M) (hD : P + M ≤ 2 ^ 57) (hD1 : 1 / 2 ≤ P + M)
    (dP : |val tp - P| ≤ (1 + 1 / 2 ^ 18) * e₅₃ * P) (dM : |val tm - M| ≤ (1 + 1 / 2 ^ 18) * e₅₃ * M) :
    (Fin64 (tp + tm) ∧ |val (tp + tm) - (P + M)| ≤ 21 / 10 * e₅₃ * (P + M)) ∧
      Fin64 (tp - tm) ∧
        |val (tp - tm) - (P - M)| ≤ 10001 / 10000 * e₅₃ * (P + M) + e₅₃ * |P - M| := by
  have ap : |val tp| ≤ 2 ^ 58 := by
    have := abs_le_of_sub dP
    rw [abs_of_pos hP] at this; norm_num at this hD ⊢; linarith only [this, hD, hP, hM]
  have am : |val tm| ≤ 2 ^ 58 := by
    have := abs_le_of_sub dM
    rw [abs_of_pos hM] at this; norm_num at this hD ⊢; linarith only [this, hD, hP, hM]
  obtain ⟨f1, e1, -⟩ := rn_add fp fm ap am (by norm_num)
  obtain ⟨f2, e2, -⟩ := rn_sub fp fm ap am (by norm_num)
  have e1' := weaken_η e1
  have e2' := weaken_η e2
  have s1 := abs_add_le (val tp - P) (val tm - M)
  rw [show val tp - P + (val tm - M) = val tp + val tm - (P + M) by ring] at s1
  have s2 := abs_sub (val tp - P) (val tm - M)
  rw [show val tp - P - (val tm - M) = val tp - val tm - (P - M) by ring] at s2
  have t1 := abs_le_of_sub s1
  have t2 := abs_le_of_sub s2
  rw [abs_of_pos (by linarith only [hP, hM] : 0 < P + M)] at t1
  have u1 := abs_add_le (val (tp + tm) - (val tp + val tm)) (val tp + val tm - (P + M))
  have u2 := abs_add_le (val (tp - tm) - (val tp - val tm)) (val tp - val tm - (P - M))
  rw [sub_add_sub_cancel] at u1 u2
  refine ⟨⟨f1, ?_⟩, f2, ?_⟩
  · norm_num at dP dM e1' ⊢; linarith only [dP, dM, e1', s1, t1, u1, hP, hM, hD1]
  · norm_num at dP dM e2' ⊢; linarith only [dP, dM, e2', s2, t2, u2, hP, hM, hD1]

/-- `cosh X ≤ 2^56.8` for `|X| ≤ 40`. -/
private theorem h5_cosh_le {X : ℝ} (h : |X| ≤ 40) : 1001 / 1000 * Real.cosh X ≤ 2 ^ 57 := by
  have h1 : Real.cosh X ≤ Real.cosh 40 :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 40)])
  have h2 : Real.exp 40 ≤ (2718281829 / 1000000000) ^ 40 := by
    rw [show (40 : ℝ) = (40 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; linarith only [this]) 40
  have h3 : Real.exp (-40) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  rw [Real.cosh_eq 40] at h1
  norm_num at h2 ⊢; linarith only [h1, h2, h3]

private theorem to_ulp {y Y : ℝ} (h : |y - Y| ≤ 32 * e₅₃ * |Y|) : |y - Y| ≤ 2 ^ (5 : ℤ) * ulp Y := by
  have := ulp_ge Y
  rw [zpow_neg] at this
  norm_num at this h ⊢; linarith only [this, h]

/-- **`cosh`** on the fast path. -/
theorem h5Cosh_rel {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| ≤ 40) :
    Fin64 (h5Cosh T x) ∧ |val (h5Cosh T x) - Real.cosh (val x)| ≤ 18 * e₅₃ * Real.cosh (val x) := by
  obtain ⟨z, P, M, hz, fr, hrz, hP, hM, fp, fm, dP, dM, eP, eM⟩ := h5_red hT hx hxa
  obtain ⟨c, -, hD, hD1, -⟩ := h5_parts hz hP hM eP eM
  have hD2 := hD.trans (h5_cosh_le hxa)
  obtain ⟨⟨f1, e1⟩, f2, e2⟩ := h5_sums fp fm hP hM hD2 hD1 dP dM
  have hd : |P - M| ≤ P + M := by rw [abs_le]; constructor <;> linarith only [hP, hM]
  have hD0 : 0 < P + M := by linarith only [hD1]
  obtain ⟨fy, ey⟩ := h5Y_spec fr f1 f2 hz hrz hD1 hD2 (abs_of_pos hD0).le hd e1
    (by norm_num; linarith only [hD0]) (e2.trans (by norm_num; linarith only [hd, hD0]))
  rw [← c, abs_of_pos hD0] at ey
  rw [abs_of_pos (Real.cosh_pos _)] at ey
  refine ⟨fy, ey.trans ?_⟩
  norm_num; linarith only [hD, hD0]

/-- **`cosh`** on the fast path, with the clamp of the tiny arguments. -/
theorem h5Cosh_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| ≤ 40) :
    Fin64 (h5Cosh T (coshArg x)) ∧ |val (h5Cosh T (coshArg x)) - Real.cosh (val x)| ≤
      2 ^ (5 : ℤ) * ulp (Real.cosh (val x)) := by
  obtain ⟨fa, a0, a1, c1, c2⟩ := coshArg_spec hx hxa (by norm_num)
  obtain ⟨f, e⟩ := h5Cosh_rel hT fa (by rw [abs_of_nonneg a0]; exact a1)
  refine ⟨f, to_ulp ?_⟩
  have t := abs_add_le (val (h5Cosh T (coshArg x)) - Real.cosh (val (coshArg x)))
    (Real.cosh (val (coshArg x)) - Real.cosh (val x))
  rw [sub_add_sub_cancel, abs_of_nonneg (a := Real.cosh (val (coshArg x)) - Real.cosh (val x))
    (by linarith only [c1])] at t
  have hc := Real.one_le_cosh (val x)
  rw [abs_of_nonneg (a := Real.cosh (val x)) (by linarith only [hc])]
  norm_num at e c2 ⊢; linarith only [t, e, c2, hc]

/-- **`sinh`** on the fast path. -/
theorem h5Sinh_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64}
    (hx : Fin64 x) (hxl : 17 / 256 ≤ |val x|) (hxa : |val x| ≤ 40) :
    Fin64 (h5Sinh T x) ∧ |val (h5Sinh T x) - Real.sinh (val x)| ≤ 2 ^ (5 : ℤ) * ulp (Real.sinh (val x)) := by
  obtain ⟨z, P, M, hz, fr, hrz, hP, hM, fp, fm, dP, dM, eP, eM⟩ := h5_red hT hx hxa
  obtain ⟨-, s, hD, hD1, hA⟩ := h5_parts hz hP hM eP eM
  have hD2 := hD.trans (h5_cosh_le hxa)
  obtain ⟨⟨f1, e1⟩, f2, e2⟩ := h5_sums fp fm hP hM hD2 hD1 dP dM
  have hd : |P - M| ≤ P + M := by rw [abs_le]; constructor <;> linarith only [hP, hM]
  have hD0 : 0 < P + M := by linarith only [hD1]
  obtain ⟨fy, ey⟩ := h5Y_spec fr f2 f1 hz hrz hD1 hD2 hd (abs_of_pos hD0).le e2
    (by norm_num; linarith only [hd, hD0]) (e1.trans (by norm_num; linarith only [hD0]))
  rw [← s] at ey
  -- the scale against `sinh x`
  have hcs : Real.cosh (val x) ≤ 151 / 10 * |Real.sinh (val x)| := by
    have h1 : |val x| ≤ |Real.sinh (val x)| := by
      rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)
    have h2 : Real.cosh (val x) ^ 2 = |Real.sinh (val x)| ^ 2 + 1 := by rw [sq_abs, Real.cosh_sq]
    have h3 : (17 / 256 : ℝ) ^ 2 ≤ |Real.sinh (val x)| ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (hxl.trans h1) 2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [h2, mul_pow]; norm_num at h3 ⊢; linarith only [h3]
  refine ⟨fy, to_ulp (ey.trans ?_)⟩
  norm_num; linarith only [hD, hD0, hA, hcs, abs_nonneg (Real.sinh (val x))]

/-! ## The whole functions -/

private theorem wordAbs_h5 : wordAbs wH5LoS.toNat = 17 / 256 ∧
    wordAbs wQuickLoC.toNat = 1 / 2 ^ 26 ∧ wordAbs wH5Hi.toNat = 40 := by
  change wordAbs 0x3fb1000000000000 = 17 / 256 ∧ wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 ∧
    wordAbs 0x4044000000000000 = 40
  unfold wordAbs; norm_num

private theorem h5_big {X : ℝ} (h : (2 : ℝ) ^ 1024 ≤ Real.cosh X) : 40 ≤ |X| := by
  by_contra hc
  have h1 := h5_cosh_le (not_le.1 hc).le
  have h5 : (2 : ℝ) ^ 58 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  norm_num at h5 h1; linarith only [h, h1, h5]

/-- **`sinh_p5` is within 32 ulp**, given a slow path that is. -/
theorem sinhP5Fn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1D}
    (hS : SinhSpec64 slow.run 0) (slowName name : String) :
    SinhSpec64 (sinhP5Fn T slow slowName name).run 5 := by
  rw [funext (sinhP5Fn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hlo, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, -, wH⟩ := wordAbs_h5
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 17 / 256 ∨ 40 ≤ |val x|) →
      quickShellF wH5LoS wH5Hi (h5Sinh T) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h => ?_⟩
  · rcases quickShell_ge (lo := wH5LoS) (by decide) (by decide) (by decide) wL wH
      (h5Sinh T) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact h5Sinh_spec hT hx hxl hxa.le
    · rw [he]
      obtain ⟨f, e⟩ := hcr x hx hb
      refine ⟨f, e.trans ?_⟩
      have := (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) * |Real.sinh (val x)|).trans (ulp_ge _)
      norm_num; linarith only [this]
  · rw [hslow x (fun _ => .inr (h5_big (h.trans (Real.sinh_lt_cosh _).le)))]; exact hhi x hx h
  · rw [hslow x (fun _ => .inr (by
      have h' : (2 : ℝ) ^ 1024 ≤ Real.sinh (-val x) := by rw [Real.sinh_neg]; linarith only [h]
      have := h5_big (h'.trans (Real.sinh_lt_cosh _).le)
      rwa [abs_neg] at this))]
    exact hlo x hx h
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

private theorem h5Shell_ge {α : Type} (fast slow : Binary64 → α) (x : Binary64) :
    Fin64 x ∧ |val x| < 40 ∧ h5ShellF fast slow x = fast x ∨ h5ShellF fast slow x = slow x := by
  unfold h5ShellF
  split_ifs with hw
  · rw [sp64_absW] at hw
    have e : wH5Hi.toNat = 0x4044000000000000 := rfl
    have hx : Fin64 x := fin_of_magword (by omega)
    have := (word_cmp hx (c := wH5Hi.toNat) (by rw [e]; norm_num)).1 hw
    rw [wordAbs_h5.2.2] at this
    exact .inl ⟨hx, this, rfl⟩
  · exact .inr rfl

/-- **`cosh_p5` is within 32 ulp**, given a slow path that is. -/
theorem coshP5Fn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1D}
    (hS : CoshSpec64 slow.run 2) (slowName name : String) :
    CoshSpec64 (coshP5Fn T slow slowName name).run 5 := by
  rw [funext (coshP5Fn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 40 ≤ |val x|) →
      h5ShellF (fun x => h5Cosh T (coshArg x)) slow.run x = slow.run x := fun x hx =>
    (h5Shell_ge _ _ x).resolve_left fun h => absurd (hx h.1) (not_le.2 h.2.1)
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases h5Shell_ge (fun x => h5Cosh T (coshArg x)) slow.run x with ⟨-, hxa, he⟩ | he
    · rw [he]; exact h5Cosh_spec hT hx hxa.le
    · rw [he]
      obtain ⟨f, e⟩ := hcr x hx hb
      refine ⟨f, e.trans ?_⟩
      have := (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) * |Real.cosh (val x)|).trans (ulp_ge _)
      norm_num; linarith only [this]
  · rw [hslow x (fun _ => h5_big h)]; exact hhi x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Sinh
