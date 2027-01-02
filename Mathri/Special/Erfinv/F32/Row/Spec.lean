/-
The binary32 programs of `erf⁻¹`, `erfc⁻¹` and `Φ⁻¹` on the table (`erfF`, `erfcF`, `ndtrF`): within `2^-39`
relatively in every rounding mode, so that a value off the ties lies in the cell of the result (`fnZ_cell`).
-/
module

public import Mathri.Special.Erfinv.F32.Row.Ker
public import Mathri.Special.Ndtri.F64.P3.Gen
import Mathri.Special.Erfinv.F32.Row.Log
import Mathri.Log.F32.Spec
import Mathri.F32.ModeErr
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F32.Dual
import Mathri.F32.Decode
import Mathri.F64.Err
import Mathri.Special.Erfinv.F64.Tail

@[expose] public section

namespace Mathri.Special.Erfinv.F32.Row

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000

variable {T : List (BitVec 64)}

/-- The word of a positive `x` against a normal one `w` of value `v`. -/
theorem word_lt {x : Binary32} (fx : F32.Fin32 x) (h : 0 < F32.val x) {w : ℕ} {v : ℝ}
    (hw : 2 ^ 23 ≤ w) (hv : F32.wordAbs32 w = v) : ExecFloat.Binary.toNatBits x < w ↔ F32.val x < v := by
  obtain ⟨a, b, c⟩ := F32.word_cmp32 fx hw
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra k; linarith only [(F32.val_word_sign x fx).2.1 (by omega), h]
  rw [Nat.mod_eq_of_lt hp, abs_of_pos h, hv] at a b c
  refine ⟨a, fun k => ?_⟩
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) w with l | l | l
  · exact l
  · linarith only [b l, k]
  · linarith only [c l, k]

private theorem logb_two (k : ℤ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]

/-- `-ln v` by the kernel's logarithm. -/
theorem log_near (m : Mode) {v : Binary32} (fv : F32.Fin32 v) (h0 : 0 < F32.val v)
    (h1 : F32.val v < 1 / 2 ^ 24) :
    161 / 10 ≤ -Real.log (F32.val v) ∧ -Real.log (F32.val v) ≤ 110 ∧
      Fin64 (mul64M m (d64 0xbfe62e42fefa39ef) (lg2 m v)) ∧
      |val (mul64M m (d64 0xbfe62e42fefa39ef) (lg2 m v)) - -Real.log (F32.val v)| ≤
          9 / 2 ^ 53 * -Real.log (F32.val v) := by
  obtain ⟨fc, vc⟩ := of_decodes (w := 0xbfe62e42fefa39ef) (q := -(6243314768165359 / 9007199254740992)) (by decide +kernel)
  obtain ⟨-, vl⟩ := of_decodes (w := Log.wLn2) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  have hl := (Log.ln2w_spec).2
  rw [vl] at hl
  obtain ⟨fg, eg⟩ := lg2_spec m fv h0 h1
  have hη := η_le
  have l1 : (6931 / 10000 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have l2 : Real.log 2 ≤ 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have hl0 : 0 < Real.log 2 := by linarith only [l1]
  obtain ⟨L, hL⟩ : ∃ L, L = -Real.logb 2 (F32.val v) := ⟨_, rfl⟩
  have hSL : -Real.log (F32.val v) = Real.log 2 * L := by
    rw [hL, Real.logb]; field_simp
  have hL0 : 24 ≤ L := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) h0 h1.le
    rw [show (1 : ℝ) / 2 ^ 24 = 2 ^ (-24 : ℤ) by norm_num, logb_two] at h
    push_cast at h; linarith only [h, hL]
  have hL1 : L ≤ 149 := by
    have hm := F32.min_le_abs_val fv h0.ne'
    rw [abs_of_pos h0] at hm
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hm
    rw [logb_two] at h
    push_cast at h; linarith only [h, hL]
  rw [hSL]
  have eg' : |val (lg2 m v) - -L| ≤ 4 / 2 ^ 53 * L + 16 / 2 ^ 200 := by
    rw [hL, neg_neg]
    refine eg.trans ?_
    rw [show |Real.logb 2 (F32.val v)| = L by rw [hL, abs_of_nonpos (by linarith only [hL, hL0])], u_eq, ← hL]
    linarith only [hη]
  have hS0 : 6931 / 10000 * L ≤ Real.log 2 * L := mul_le_mul_of_nonneg_right l1 (by linarith only [hL0])
  have hS1 : Real.log 2 * L ≤ 6932 / 10000 * L := mul_le_mul_of_nonneg_right l2 (by linarith only [hL0])
  have hg : |val (lg2 m v)| ≤ 150 := by
    have := abs_sub_abs_le_abs_sub (val (lg2 m v)) (-L)
    rw [abs_neg, abs_of_nonneg (a := L) (by linarith only [hL0])] at this
    linarith only [this, eg', hL1]
  obtain ⟨fm, em, -⟩ := rm_mul m fc fg (A := 1) (B := 150)
    (by rw [vc]; push_cast; rw [abs_le]; constructor <;> norm_num) hg (by norm_num)
  change Fin64 (mul64M m (d64 0xbfe62e42fefa39ef) (lg2 m v)) at fm
  change |val (mul64M m (d64 0xbfe62e42fefa39ef) (lg2 m v)) - val (d64 0xbfe62e42fefa39ef) * val (lg2 m v)| ≤
    2 * u * |val (d64 0xbfe62e42fefa39ef) * val (lg2 m v)| + 2 * η at em
  set P := val (ExecFloat.Binary.ofNatBits 0xbfe62e42fefa39ef : Binary64) * val (lg2 m v) with hP
  have hd : |P - Real.log 2 * L| ≤ 1 / 2 ^ 54 * L + 4 / 2 ^ 53 * (Real.log 2 * L) + 1 / 2 ^ 90 := by
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 6243314768165359 / 9007199254740992 := ⟨_, rfl⟩
    have hvc : val (ExecFloat.Binary.ofNatBits 0xbfe62e42fefa39ef : Binary64) = -c := by
      refine vc.trans ?_; rw [hc]; push_cast; ring
    have hlc : |c - Real.log 2| ≤ 1 / 2 ^ 54 := by
      refine le_of_eq_of_le ?_ hl; rw [hc]; push_cast; ring_nf
    have e : P - Real.log 2 * L = (c - Real.log 2) * L - c * (val (lg2 m v) - -L) := by rw [hP, hvc]; ring
    have hc1 : |c| ≤ Real.log 2 + 1 / 2 ^ 54 := by
      have := abs_sub_abs_le_abs_sub c (Real.log 2)
      rw [abs_of_pos (a := Real.log 2) hl0] at this; linarith only [this, hlc]
    have a1 : |(c - Real.log 2) * L| ≤ 1 / 2 ^ 54 * L := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hL0] : 0 ≤ L)]
      exact mul_le_mul_of_nonneg_right hlc (by linarith only [hL0])
    have a2 : |c * (val (lg2 m v) - -L)| ≤ (Real.log 2 + 1 / 2 ^ 54) * (4 / 2 ^ 53 * L + 16 / 2 ^ 200) := by
      rw [abs_mul]; exact mul_le_mul hc1 eg' (abs_nonneg _) (by linarith only [hl0])
    rw [e]
    have a3 := abs_sub ((c - Real.log 2) * L) (c * (val (lg2 m v) - -L))
    have a4 : (Real.log 2 + 1 / 2 ^ 54) * (4 / 2 ^ 53 * L + 16 / 2 ^ 200) =
        4 / 2 ^ 53 * (Real.log 2 * L) + Real.log 2 * (16 / 2 ^ 200) + 1 / 2 ^ 54 *
            (4 / 2 ^ 53 * L + 16 / 2 ^ 200) := by
      ring
    linarith only [a1, a2, a3, a4, l2, hL1]
  refine ⟨by linarith only [hS0, hL0], by linarith only [hS1, hL1], fm, ?_⟩
  have b1 : |P| ≤ Real.log 2 * L + 1 / 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub P (Real.log 2 * L)
    rw [abs_of_nonneg (by linarith only [hS0, hL0] : 0 ≤ Real.log 2 * L)] at this
    linarith only [this, hd, hS1, hL1]
  have b2 := abs_sub_le (val (mul64M m (d64 0xbfe62e42fefa39ef) (lg2 m v))) P (Real.log 2 * L)
  have b3 : |val (mul64M m (d64 0xbfe62e42fefa39ef) (lg2 m v)) - P| ≤
      2 / 9007199254740992 * |P| + 2 / 2 ^ 200 := by
    rw [u_eq] at em
    linarith only [em, hη]
  linarith only [b1, b2, b3, hd, hS0, hL0]

/-- `k - v` is exact for `1/2 ≤ v` within `1` of `k`, in every mode. -/
private theorem sub_ok (m : Mode) {w k : ℕ} (hw : decodes w k = true) {v : Binary32} (fv : F32.Fin32 v)
    (h0 : 1 / 2 ≤ |F32.val v|) (h1 : |(k : ℝ) - F32.val v| ≤ 1) :
    Fin64 (sub64M m (f64w w) (extM m v)) ∧ val (sub64M m (f64w w) (extM m v)) = k - F32.val v := by
  obtain ⟨fk, vk⟩ := of_decodes hw
  obtain ⟨fe, ve⟩ := ext_spec fv
  rw [Rat.cast_natCast] at vk
  have hg : OnGrid (val (f64w w) - val (extF v)) := by
    rw [vk, ve]
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val fv) (-1) (by norm_num; exact h0)
    have e : (k : ℝ) - F32.val v = ((k * 2 ^ 24 - n : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
      rw [hn]; push_cast; norm_num; ring
    refine ⟨_, _, e, ?_, by norm_num⟩
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-24 : ℤ)), ← Int.cast_abs] at h1
    have : ((|k * 2 ^ 24 - n| : ℤ) : ℝ) < 2 ^ 53 := by
      have e2 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
      rw [e2, mul_one_div, div_le_one (by positivity)] at h1
      exact h1.trans_lt (by norm_num)
    exact_mod_cast this
  obtain ⟨f, e⟩ := subM_exact m fk fe (by
    rw [vk, ve]; exact h1.trans (one_le_zpow₀ (by norm_num) (by norm_num))) hg
  rw [extM_eq m fv]
  exact ⟨f, e.trans (by rw [vk, ve])⟩

/-- `1 - v` beyond `1/2` stays there. -/
private theorem one_sub_gt (md : Mode) {v : Binary32} (fv : F32.Fin32 v) (h0 : 0 < F32.val v)
    (h1 : F32.val v < 1 / 2) : Fin64 (sub64M md (f64w wOne64) (extM md v)) ∧
      1 / 2 < val (sub64M md (f64w wOne64) (extM md v)) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  obtain ⟨fe, ve⟩ := ext_spec fv
  rw [Rat.cast_one] at v1
  rw [extM_eq md fv]
  obtain ⟨fd, ed⟩ := subM_spec md f1 fe (by
    rw [v1, ve, abs_of_pos (by linarith only [h1])]
    exact (by linarith only [h0] : _ ≤ (1 : ℝ)).trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  refine ⟨fd, ?_⟩
  have hv : F32.val v ≤ 1 / 2 - 1 / 2 ^ 25 := by
    rcases le_total (1 / 4) (F32.val v) with h | h
    · obtain ⟨m, hm⟩ := F32.exists_int_of_le (F32.onGrid_val fv) (-2) (by
        rw [abs_of_pos h0]; norm_num; exact h)
      have e : F32.val v = (m : ℝ) / 2 ^ 25 := by rw [hm]; norm_num; ring
      have : (m : ℝ) < 2 ^ 24 := by rw [e] at h1; linarith only [h1]
      have : m < 2 ^ 24 := by exact_mod_cast this
      have : (m : ℝ) ≤ 2 ^ 24 - 1 := by exact_mod_cast (by omega : m ≤ 2 ^ 24 - 1)
      rw [e]; linarith only [this]
    · linarith only [h]
  have g : OnGrid (1 / 2 + 1 / 2 ^ 25 : ℝ) := ⟨2 ^ 24 + 1, -25, by norm_num, by norm_num, by norm_num⟩
  have : 1 / 2 + 1 / 2 ^ 25 ≤ val (ExecFloat.Binary.sub (f64w wOne64) (extF v) md) := by
    rw [ed, ← roundAtM_of_onGrid md g, v1, ve]
    exact Model.roundAt_mono fmt (by linarith only [hv]) md
  exact lt_of_lt_of_le (by norm_num) this

/-- **`erfc⁻¹`.** -/
theorem erfcF_spec (hT : Rows T) (md : Mode) (nf : Bool) {v : Binary32} (fv : F32.Fin32 v)
    (h0 : 0 < F32.val v)
    (h2 : F32.val v < 2) (hz : F32.val v ≠ 1) :
    Fin64 (erfcF md nf T v) ∧
      |val (erfcF md nf T v) - erfcInv (F32.val v)| ≤ (1 / 2 ^ 40 + 1 / 2 ^ 50) * |erfcInv (F32.val v)| := by
  obtain ⟨fe, ve⟩ := ext_spec fv
  have hb := erfcInv_abs_le fe (by rw [ve]; exact h0) (by rw [ve]; exact h2)
  rw [ve] at hb
  have xm : extM md v = extF v := extM_eq md fv
  have w1 : ExecFloat.Binary.toNatBits v < 0x33800000 ↔ F32.val v < 1 / 2 ^ 24 :=
    word_lt fv h0 (by norm_num) (by unfold F32.wordAbs32; norm_num)
  have w2 : ExecFloat.Binary.toNatBits v < 0x3f800000 ↔ F32.val v < 1 :=
    word_lt fv h0 (by norm_num) (by unfold F32.wordAbs32; norm_num)
  have hge := erfInv_ge (t := 1 - F32.val v) (by rw [abs_lt]; constructor <;> linarith only [h0, h2])
  change _ ≤ |erfcInv (F32.val v)| at hge
  rcases le_or_gt |1 - F32.val v| (1 / 2) with hc | hc
  · -- near one
    have hv : 1 / 2 ≤ F32.val v := by linarith only [(abs_le.1 hc).2]
    obtain ⟨fz, vz⟩ := sub_ok md (w := wOne64) (k := 1) (by decide +kernel) fv
      (by rw [abs_of_pos h0]; exact hv) (by push_cast; linarith only [hc])
    rw [Nat.cast_one] at vz
    have := sub_int_ge fv (by rw [abs_of_pos h0]; exact hv) 1 (by push_cast; exact sub_ne_zero.2 (Ne.symm hz))
    push_cast at this
    have h := ker_cen hT md nf (if ExecFloat.Binary.toNatBits v < 0x33800000 then
        mul64M md (d64 0xbfe62e42fefa39ef) (lg2 md v)
      else if ExecFloat.Binary.toNatBits v < 0x3f800000 then extM md v
      else sub64M md (f64w 0x4000000000000000) (extM md v))
      fz (by rw [vz]; exact hc) (by rw [vz]; exact le_trans (by norm_num) this)
    rw [vz] at h
    exact h
  · rcases le_or_gt 1 (F32.val v) with h1 | h1
    · -- the upper tail
      have hv : 3 / 2 < F32.val v := by
        rw [abs_of_nonpos (by linarith only [h1])] at hc; linarith only [hc]
      have hva : |F32.val v| = F32.val v := abs_of_pos h0
      obtain ⟨fz, vz⟩ := sub_ok md (w := wOne64) (k := 1) (by decide +kernel) fv
        (by rw [hva]; linarith only [hv]) (by push_cast; rw [abs_le]; constructor <;> linarith only [hv, h2])
      obtain ⟨fq, vq⟩ := sub_ok md (w := 0x4000000000000000) (k := 2) (by decide +kernel) fv
        (by rw [hva]; linarith only [hv]) (by push_cast; rw [abs_le]; constructor <;> linarith only [hv, h2])
      push_cast at vz vq
      have h24 := sub_int_ge fv (by rw [hva]; linarith only [hv]) 2 (by push_cast; linarith only [h2])
      push_cast at h24
      rw [abs_of_pos (by linarith only [h2])] at h24
      have hE : erfcInv (F32.val v) = -erfcInv (2 - F32.val v) := by
        rw [← erfcInv_two_sub (by linarith only [h2]) (by linarith only [h0]), sub_sub_cancel]
      have hpos : 0 < erfcInv (2 - F32.val v) := by
        unfold erfcInv
        rw [erfInv_pos_iff (by rw [abs_lt]; constructor <;> linarith only [h0, h2])]; linarith only [h1, hv]
      rw [hE, abs_neg, abs_of_pos hpos] at hb hge ⊢
      rw [abs_of_neg (by linarith only [hv])] at hge
      have h := ker_u hT md nf fz (by rw [vz, abs_of_neg (by linarith only [hv])]; linarith only [hv]) fq
        (by rw [vq]; exact h24) (by rw [vq]; linarith only [hv]) (by rw [vq]; linarith only [hge, hv])
        (by rw [vq]; linarith only [hb])
      rw [vq, vz, ite_eq_left (by linarith only [hv]), neg_one_mul] at h
      unfold erfcF
      simp only [ite_eq_right (fun k => absurd (w1.1 k) (by linarith only [hv])),
        ite_eq_right (fun k => absurd (w2.1 k) (by linarith only [hv]))]
      exact h
    · have hv : F32.val v < 1 / 2 := by
        rw [abs_of_pos (by linarith only [h1])] at hc; linarith only [hc]
      obtain ⟨fz, vz⟩ := one_sub_gt md fv h0 hv
      have hz1 : 1 / 2 < |val (sub64M md (f64w wOne64) (extM md v))| := vz.trans_le (le_abs_self _)
      have hpos : 0 < erfcInv (F32.val v) := by
        unfold erfcInv
        rw [erfInv_pos_iff (by rw [abs_lt]; constructor <;> linarith only [h0, h2])]; linarith only [h1]
      rw [abs_of_pos hpos] at hb hge ⊢
      rw [abs_of_pos (by linarith only [h1])] at hge
      have hl : 1 / 2 ^ 200 ≤ erfcInv (F32.val v) := by linarith only [hge, hv]
      have hh : erfcInv (F32.val v) ≤ 2 ^ 20 := by linarith only [hb]
      unfold erfcF
      by_cases hs : F32.val v < 1 / 2 ^ 24
      · obtain ⟨s0, s1, fq, eq⟩ := log_near md fv h0 hs
        have he : Real.exp (- -Real.log (F32.val v)) = F32.val v := by rw [neg_neg, Real.exp_log h0]
        have h := ker_s hT md nf fz hz1 fq eq s0 s1 (by rw [he]; exact hl) (by rw [he]; exact hh)
        rw [he, ite_eq_right (by linarith only [vz]), one_mul] at h
        simp only [ite_eq_left (w1.2 hs)]
        exact h
      · rw [← xm] at fe ve
        have h := ker_u hT md nf fz hz1 fe (by rw [ve]; exact not_lt.1 hs) (by rw [ve]; exact hv)
          (by rw [ve]; exact hl) (by rw [ve]; exact hh)
        rw [ve, ite_eq_right (by linarith only [vz]), one_mul] at h
        simp only [ite_eq_right (fun k => hs (w1.1 k)), ite_eq_left (w2.2 h1)]
        exact h

/-- **`erf⁻¹`.** -/
theorem erfF_spec (hT : Rows T) (md : Mode) (nf : Bool) {x : Binary32} (fx : F32.Fin32 x)
    (h0 : 1 / 2 ^ 130 ≤ |F32.val x|)
    (h1 : |F32.val x| < 1) :
    Fin64 (erfF md nf T x) ∧
      |val (erfF md nf T x) - erfInv (F32.val x)| ≤ (1 / 2 ^ 40 + 1 / 2 ^ 50) * |erfInv (F32.val x)| := by
  obtain ⟨fe, ve⟩ := ext_spec fx
  rw [← extM_eq md fx] at fe ve
  rcases le_or_gt |F32.val x| (1 / 2) with hc | hc
  · have h := ker_cen hT md nf (sub64M md (f64w wOne64)
        (extM md (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31))))
      fe (by rw [ve]; exact hc) (by rw [ve]; exact h0)
    rw [ve] at h
    exact h
  · have ha : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31) : Binary32) = ExecFloat.Binary.abs x := by
      rw [← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits]
    have fa := F32.abs_fin fx
    have va := F32.val_abs fx
    have hav : |F32.val (ExecFloat.Binary.abs x)| = |F32.val x| := by rw [va, abs_abs]
    obtain ⟨fq, vq⟩ := sub_ok md (w := wOne64) (k := 1) (by decide +kernel) fa (by rw [hav]; exact hc.le)
      (by rw [va]; push_cast; rw [abs_le]; constructor <;> linarith only [hc, h1])
    have h24 := sub_int_ge fa (by rw [hav]; exact hc.le) 1 (by rw [va]; push_cast; linarith only [h1])
    rw [va] at vq h24
    push_cast at vq h24
    rw [abs_of_pos (by linarith only [h1])] at h24
    have hb := erfInv_abs_le fe (by rw [ve]; exact h1)
    have hge := erfInv_ge h1
    rw [ve] at hb
    have hE : erfInv (F32.val x) = (if F32.val x < 0 then -1 else 1) * erfcInv (1 - |F32.val x|) := by
      unfold erfcInv
      rw [sub_sub_cancel]
      split_ifs with hn
      · rw [abs_of_neg hn, erfInv_neg h1]; ring
      · rw [abs_of_nonneg (not_lt.1 hn), one_mul]
    have hpos : 0 < erfcInv (1 - |F32.val x|) := by
      unfold erfcInv
      rw [sub_sub_cancel, erfInv_pos_iff (by rw [abs_abs]; exact h1)]; linarith only [hc]
    have hA : |erfInv (F32.val x)| = erfcInv (1 - |F32.val x|) := by
      rw [hE, abs_mul, abs_of_pos hpos]; split_ifs <;> simp
    rw [hA] at hb hge ⊢
    have h := ker_u hT md nf fe (by rw [ve]; exact hc) fq (by rw [vq]; exact h24)
        (by rw [vq]; linarith only [hc])
      (by rw [vq]; linarith only [hge, hc]) (by rw [vq]; linarith only [hb])
    rw [vq, ve, ← hE] at h
    unfold erfF
    rw [ha]
    exact h

/-- **`Φ⁻¹`.** -/
theorem ndtrF_spec (hT : Rows T) (md : Mode) (nf : Bool) {x : Binary32} (fx : F32.Fin32 x)
    (h0 : 0 < F32.val x)
    (h1 : F32.val x < 1) (hz : F32.val x ≠ 1 / 2) :
    Fin64 (ndtrF md nf T x) ∧
      |val (ndtrF md nf T x) - ndtri (F32.val x)| ≤ (1 / 2 ^ 40 + 1 / 2 ^ 49) * |ndtri (F32.val x)| := by
  obtain ⟨f2, -, h2x⟩ := F32.addM_big md fx fx (by
    rw [abs_of_pos (by linarith only [h0])]
    refine (by linarith only [h1] : _ ≤ (2 : ℝ) ^ (1 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have v2 : F32.val (ExecFloat.Binary.add x x md) = 2 * F32.val x := by
    rw [two_mul]
    apply h2x
    obtain ⟨m, e, hme, hm, he⟩ := F32.onGrid_val fx
    exact ⟨m, e + 1, by rw [hme, zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩
  unfold ndtrF
  generalize ExecFloat.Binary.add x x md = y at f2 v2 ⊢
  obtain ⟨fe, ee⟩ := erfcF_spec hT md nf f2 (by rw [v2]; linarith only [h0]) (by rw [v2]; linarith only [h1])
    (by rw [v2]; intro k; exact hz (by linarith only [k]))
  rw [v2] at ee
  obtain ⟨fw, vw⟩ := of_decodes (w := 0xbff6a09e667f3bcd) (q := -6369051672525773 / 4503599627370496) (by decide +kernel)
  have r1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have r2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs : |-√2| = √2 := by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hw := Ndtri.F64.P3.Gen.mr2_err
  rw [← vw, neg_one_mul, u_eq] at hw
  obtain ⟨g1, k1⟩ := ext_spec f2
  have hb := erfcInv_abs_le g1 (by rw [k1, v2]; linarith only [h0]) (by rw [k1, v2]; linarith only [h1])
  rw [k1, v2] at hb
  have hge := erfInv_ge (t := 1 - 2 * F32.val x) (by rw [abs_lt]; constructor <;> linarith only [h0, h1])
  change _ ≤ |erfcInv (2 * F32.val x)| at hge
  have h24 : 1 / 2 ^ 24 ≤ |1 - 2 * F32.val x| := by
    rcases le_total (1 / 2) (2 * F32.val x) with h | h
    · have := sub_int_ge f2 (by rw [v2, abs_of_pos (by linarith only [h0])]; exact h) 1
        (by rw [v2]; push_cast; intro k; exact hz (by linarith only [k]))
      rw [v2] at this; push_cast at this; exact this
    · rw [abs_of_pos (by linarith only [h])]; linarith only [h]
  have hp : |-√2 * erfcInv (2 * F32.val x)| = √2 * |erfcInv (2 * F32.val x)| := by rw [abs_mul, hs]
  have p1 := mul_le_mul_of_nonneg_right r1 (abs_nonneg (erfcInv (2 * F32.val x)))
  have p2 := mul_le_mul_of_nonneg_right r2 (abs_nonneg (erfcInv (2 * F32.val x)))
  have h := mul_near md fw fe (C := -√2) (A := erfcInv (2 * F32.val x)) (ε := 1 / 2 ^ 40 + 1 / 2 ^ 50)
    (hw.trans (by rw [hs]; linarith only [r1])) ee (by positivity) (by norm_num)
    (by rw [hp]; linarith only [p1, hge, h24]) (by rw [hp]; linarith only [p2, hb])
  rw [Ndtri.F64.P3.Gen.ndtri_eq_low h0 h1]
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  congr 1; norm_num

/-- **The binary64 that the programs round lies in the cell of the result.** -/
theorem fnZ_cell {d : ℕ → Bool} {y s : Binary32 → Binary64} {x : Binary32} {F : ℝ}
    (hy : d (ExecFloat.Binary.toNatBits x) = true → Fin64 (y x) ∧ |val (y x) - F| ≤ (1 / 2 ^ 40 + 1 / 2 ^ 49) * |F|)
    (h0 : (2 : ℝ) ^ (-125 : ℤ) ≤ |F| ∨ d (ExecFloat.Binary.toNatBits x) = false) (h1 : |F| ≤ 100)
    (hs : InCell (s x) F) : InCell (fnZ d y s x) F := by
  unfold fnZ
  split_ifs with hd ht
  · exact hs
  · obtain ⟨fy, ey⟩ := hy hd
    refine inCell_of_tie fy (Bool.eq_false_iff.2 ht) (ey.trans ?_) (h0.resolve_right (by rw [hd]; simp)) h1
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · exact hs

end Mathri.Special.Erfinv.F32.Row
