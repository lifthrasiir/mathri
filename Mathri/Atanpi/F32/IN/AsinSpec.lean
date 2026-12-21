/-
`mathri_asinpif_in` encloses `asinpi x = arcsin(x)/π` strictly in every rounding mode
(`aspInFn_spec`), under the axiom of `mathri_asinpif_cr` (`Mathri.TMD.asinpif_cell`) and the checks
of its instance (`Mathri.Atanpi.ASPOK`, `oddExcOKS`, `oddHardOKS`), with no other axiom:

* `4·2^-149 ≤ |x| < 1`: the signed kernel of `mathri_asinpif_cr`, or the binary64 listed for the
  word of `x`, lies strictly inside the cell of `asinpi|x| ≥ 2^-149` with the sign of `x`
  (`odd_main_in`): its ends are those of `asinpi x`;
* `|x| = k·2^-149`, `k = 1, 2, 3`: `0 < asinpi|x| < 2^-149`, so `[+0, 2^-149]` or `[-2^-149, -0]`;
* `±1`: `[±1/2, ±1/2]`; `±0` and NaN, `±∞`, `|x| > 1` as `AsinpiSpec32In` has them.
-/
module

public import Mathri.Atanpi.F32.IN.AsinFn
public import Mathri.Atanpi.F32.IN.Odd
public import Mathri.Atanpi.F32.CR.AsinSpec
import Mathri.Atanpi.F32.IN.Shell
import Mathri.Real.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.EndsX
import Mathri.F32.InMin
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.F32 (endsW wordOf)

set_option exponentiation.threshold 2000

/-! ## The values -/

/-- `asinpi a ≥ 2^-149` from `4·2^-149 ≤ a ≤ 1`. -/
theorem asp_ge149 {a : ℝ} (h : 4 * (2 : ℝ) ^ (-149 : ℤ) ≤ a) (h1 : a ≤ 1) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ asinpiR a := by
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have hpi := pi_lt_d2
  generalize (2 : ℝ) ^ (-149 : ℤ) = t at *
  have h0 : 0 < a := by linarith only [h, hp]
  have hs : a ≤ arcsin a := by
    have := sin_le (arcsin_nonneg.2 h0.le)
    rwa [sin_arcsin (by linarith only [h0]) h1] at this
  unfold asinpiR
  rw [le_div_iff₀ pi_pos]
  have := mul_le_mul_of_nonneg_left hpi.le hp.le
  linarith only [this, h, hs, hp]

/-- `asinpi a < 2^-149` for `0 < a ≤ 3·2^-149`. -/
theorem asp_lt149 {a : ℝ} (h0 : 0 < a) (h : a ≤ 3 * (2 : ℝ) ^ (-149 : ℤ)) :
    asinpiR a < (2 : ℝ) ^ (-149 : ℤ) := by
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have ht : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 100 := by norm_num
  generalize (2 : ℝ) ^ (-149 : ℤ) = t at *
  have ha1 : a < 1 / 4096 := by
    linarith only [h, ht, (by norm_num : (3 : ℝ) / 2 ^ 100 < 1 / 4096)]
  have t' := (Mathri.Real.arcsin_tiny h0 ha1).2
  have ha3 : a ≤ 1 / 2 ^ 100 * 3 := by linarith only [h, ht]
  have a2 : a * a ≤ 1 / 2 ^ 90 := by
    have : a * a ≤ (1 / 2 ^ 100 * 3) * (1 / 2 ^ 100 * 3) := mul_le_mul ha3 ha3 h0.le (by norm_num)
    linarith only [this, (by norm_num : ((1 : ℝ) / 2 ^ 100 * 3) * (1 / 2 ^ 100 * 3) ≤ 1 / 2 ^ 90)]
  have a3 : a ^ 3 / 2 ≤ a * (1 / 2 ^ 91) := by
    have : a * (a * a) ≤ a * (1 / 2 ^ 90) := mul_le_mul_of_nonneg_left a2 h0.le
    have e : a ^ 3 = a * (a * a) := by ring
    linarith only [this, e]
  have hpi := pi_gt_d2
  have h3 := mul_lt_mul_of_pos_left hpi hp
  unfold asinpiR
  rw [div_lt_iff₀ pi_pos]
  have c : a * (1 + 1 / 2 ^ 91) ≤ 3 * t * (1 + 1 / 2 ^ 91) :=
    mul_le_mul_of_nonneg_right h (by norm_num)
  have c2 : 3 * t * (1 + 1 / 2 ^ 91) < t * 3.14 := by
    have : (3 : ℝ) * (1 + 1 / 2 ^ 91) < 3.14 := by norm_num
    nlinarith only [this, hp]
  linarith only [t', a3, c, c2, h3]

/-! ## The words -/

/-- The conditions of `aspInF` on the word `w` of `|x|`. -/
private theorem aspIn_conds (x : Binary32) :
    ((((wordOf x &&& 0x7fffffff#32) - 4#32).toNat < (0x3f7ffffc#32).toNat) ↔
      4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) ∧
    ((((wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (3#32).toNat) ↔
      1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 3) ∧
    ((wordOf x &&& 0x7fffffff#32) = 0#32 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0) ∧
    ((wordOf x &&& 0x7fffffff#32) = 0x3f800000#32 ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) := by
  refine ⟨(ax_sub_lt x 4#32 0x3f7ffffc#32 (by decide)).trans ?_,
    (ax_sub_lt x 1#32 3#32 (by decide)).trans ?_, ax_eq x 0#32, ax_eq x 0x3f800000#32⟩
  · rw [show (4#32).toNat = 4 from rfl, show (0x3f7ffffc#32).toNat = 0x3f7ffffc from rfl]
  · rw [show (1#32).toNat = 1 from rfl, show (3#32).toNat = 3 from rfl]
    omega

/-! ## The kernel path -/

/-- **`4·2^-149 ≤ |x| < 1`**: the ends of the signed kernel, or of the listed binary64, enclose
`asinpi x` strictly. -/
theorem aspIn_main {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ASPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AsinpifCell near)
    (hexc : oddExcOKS [] E near 0x3f800000 = true) (hok : oddHardOKS near E hard = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.EnclX (F32.cpTail2FM m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (aspKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
      (F32.cpTail2FM m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (aspKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2.1
      (asinpiR (F32.val x)) := by
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hu32 := F32.bits32_lt x
  obtain ⟨fr, hV0, er⟩ := aspAbs_acc m h.inst h.poly hx (by omega) hw1
  have hV1 : asinpiR |F32.val x| ≤ 1 / 2 := by
    have := asinpiR_le_half |F32.val x|; rwa [abs_of_pos hV0] at this
  have hA1 : |F32.val x| ≤ 1 := ((arc_abs_bounds hx).2.1 hw1).le
  have hF : (2 : ℝ) ^ (-149 : ℤ) ≤ asinpiR |F32.val x| := by
    refine asp_ge149 ?_ hA1
    have := F32.abs_ge_word hx (k := 4) (by norm_num) hw0
    norm_num at this ⊢
    exact this
  unfold aspKerM
  rw [odd_mask hu32]
  exact odd_main_in m hu32 (by omega) (by simp) (asp_sign hx hx0) (asinpiR_abs _) hV0
    (by linarith only [hV1]) hF (by norm_num : (10 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 48) (by norm_num) fr er
    (asp_ax hax hx (by omega) hw1) hexc h.cover hok
    (fun ys hp => by
      have hev := List.all_eq_true.1 (h.hardEval m) _ hp
      simpa only [decide_eq_true_eq] using hev)

/-! ## `mathri_asinpif_in` -/

/-- **`mathri_asinpif_in` in every mode**: the strict enclosure of `asinpi x`, from the checks of
`mathri_asinpif_cr`, its axiom, and the open-cell versions of its checks. -/
theorem aspInFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {X E near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ASPOK W c2 c4 c6 d X near hard)
    (hax : Mathri.TMD.AsinpifCell near)
    (hexc : oddExcOKS [] E near 0x3f800000 = true) (hok : oddHardOKS near E hard = true)
    {H : ExHash} (hH : cpHashOK H E = true) (name : String) (m : Mode) :
    AsinpiSpec32In ((aspInFn W E H name).runM m) := by
  have hrun := aspInFn_runM m W hH name
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hrun]
    obtain ⟨c1, c2, c3, c4⟩ := aspIn_conds x
    have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000 := by
      by_contra hc
      have := (arc_abs_bounds hx).2.2.2 (by omega)
      linarith only [this, h1]
    unfold aspInF
    dsimp only
    by_cases ha : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · rw [ite_eq_left (c1.2 ha)]
      exact aspIn_main h hax hexc hok m hx ha.1 ha.2
    · rw [ite_eq_right (fun e => ha (c1.1 e))]
      by_cases hs : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 3
      · rw [ite_eq_left (c2.2 hs)]
        exact inTiny_enclX asinpiR_neg (fun a h0 h3 => ⟨by
          unfold asinpiR; exact div_pos (arcsin_pos.2 h0) pi_pos, asp_lt149 h0 h3⟩) hx hs.1 hs.2
      · rw [ite_eq_right (fun e => hs (c2.1 e))]
        by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
        · rw [ite_eq_left (c3.2 hz)]
          have h0 : F32.val x = 0 := (F32.val_word_sign x hx).2.2.2 hz
          have := F32.enclX_self hx
          rw [h0] at this ⊢
          rw [show asinpiR 0 = 0 by simp [asinpiR]]
          exact this
        · rw [ite_eq_right (fun e => hz (c3.1 e))]
          have he : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by omega
          rw [ite_eq_left (c4.2 he)]
          obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
          obtain ⟨f2, v2⟩ := F32.of_decodes (w := 0xbf000000) (q := -(1 / 2)) (by decide +kernel)
          exact inPm_enclX (F := asinpiR) (a := 0x3f000000#32) (b := 0xbf000000#32) (q := 1 / 2)
            (q' := -(1 / 2))
            asinpiR_one (by rw [asinpiR_neg, asinpiR_one]) ⟨f1, by
              show F32.val (ExecFloat.Binary.ofNatBits 0x3f000000) = _
              rw [v1]; norm_num⟩
            ⟨f2, by
              show F32.val (ExecFloat.Binary.ofNatBits 0xbf000000) = _
              rw [v2]; norm_num⟩ he
  · rw [hrun]
    have hbig := asp_big hx
    obtain ⟨c1, c2, c3, c4⟩ := aspIn_conds x
    unfold aspInF
    dsimp only
    rw [ite_eq_right (fun e => by have := (c1.1 e).2; omega),
      ite_eq_right (fun e => by have := c2.1 e; omega),
      ite_eq_right (fun e => by have := c3.1 e; omega),
      ite_eq_right (fun e => by have := c4.1 e; omega)]
    decide
  · rw [hrun]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 :=
      by_contra fun h' => (F32.val_word_sign x hx).2.2.1 h' h0
    obtain ⟨c1, c2, c3, c4⟩ := aspIn_conds x
    unfold aspInF
    dsimp only
    rw [ite_eq_right (fun e => by have := (c1.1 e).1; omega),
      ite_eq_right (fun e => by have := c2.1 e; omega), ite_eq_left (c3.2 hz)]

end Mathri.Atanpi
