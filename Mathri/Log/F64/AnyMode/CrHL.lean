/-
The kernel of the logarithm's `cr` fast path in any rounding mode as a double-double (`lcrHL_spec`): `h + l` against
the value, for a program that goes on with it instead of ending on `Mathri.Log.lcrEnd`. `lcrPre_spec` is what comes
before the last operation of `l`.
-/
module

public import Mathri.Log.F64.AnyMode.CrKer
import Mathri.Log.F64.AnyMode.CrErr
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem big13 : (2 : ℝ) ^ 13 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The quintic of `Mathri.Log.lcrL`. -/
noncomputable def lcrQ (m : Mode) (P : LFWords) (v v2 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma v2
    (ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4) m)
      (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2) m) m)
    (ExecFloat.Binary.fma v (d64 P.p1) (d64 P.p0) m) m

/-- The error of `h = s + t`. -/
noncomputable def lcrD (m : Mode) (s t : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.sub s (lcrH m s t) m) t m

theorem lcrL_eq (m : Mode) (P : LFWords) (v s t a : Binary64) :
    lcrL m P v s t a = ExecFloat.Binary.fma (ExecFloat.Binary.mul v v m) (lcrQ m P v (ExecFloat.Binary.mul v v m))
      (ExecFloat.Binary.add (lcrD m s t) a m) m := rfl

set_option maxRecDepth 8000 in
/-- **The parts of the kernel**, with what `Mathri.Log.lf_sumM` asks of them. -/
theorem lcrPre_spec (m : Mode) {P : LFWords} {L : ℝ} {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5)
    {v s t a : Binary64} {Y : ℝ} (F : LCRFront L v s t a Y) :
    (0 ≤ (B : ℝ) ∧ (B : ℝ) ≤ 3 / 4) ∧
      (Fin64 (lcrH m s t) ∧ RndM (val (lcrH m s t)) (val s + val t)) ∧
      (Fin64 (lcrD m s t) ∧ RndM (val (lcrD m s t)) (val s + val t - val (lcrH m s t))) ∧
      (Fin64 (ExecFloat.Binary.mul v v m) ∧ RndM (val (ExecFloat.Binary.mul v v m)) (val v * val v)) ∧
      (Fin64 (lcrQ m P v (ExecFloat.Binary.mul v v m)) ∧
        |val (lcrQ m P v (ExecFloat.Binary.mul v v m))| ≤ 102 / 100 * (B : ℝ)) ∧
      ∃ Q : ℝ, |val (lcrQ m P v (ExecFloat.Binary.mul v v m)) - Q| ≤ 41 / 10 * (B : ℝ) / 2 ^ 53 ∧
        |val v * val v * Q - lfG L (val v)| ≤ φ / 2 ^ 53 * (val v * val v) := by
  obtain ⟨fv, fs, ft, fa, hv, hsg, hsb, htb, hts, hM0, hvM, ha, hY⟩ := F
  -- the constants
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := hd
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, -⟩, hc1⟩, hc⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace b0 := cast b0; replace b1 := cast b1
  replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  replace hφ := cast hφ; replace hc1 := cast hc1; replace hc := cast hc
  push_cast at hB0 hB1 b0 b1 b2 b3 b4 b5 hφ hc1 hc
  have b34 : ∀ {x : ℝ}, |x| ≤ B → |x| ≤ 1 := fun h => by linarith only [h, hB1]
  -- `h` and `e1`
  set st := val s + val t with hst
  have hst1 : |st| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  obtain ⟨fh, rh⟩ := lcr_add m fs ft (hst1.trans (by norm_num))
  have hh1 := (rh.abs_le (le_refl |val s + val t|)).2
  have hH : |val (ExecFloat.Binary.add s t m)| ≤ 1102 := by
    rw [← hst] at hh1; linarith only [hh1, hst1]
  have hg : OnGrid (val s - val (ExecFloat.Binary.add s t m)) := by
    rw [(addM_spec m fs ft (hst1.trans (by norm_num))).2]
    rcases eq_or_ne (val s) 0 with h0 | h0
    · rw [h0, zero_add, roundAtM_of_onGrid m (onGrid_val ft), zero_sub]
      exact onGrid_neg (onGrid_val ft)
    · have hts' := hts.resolve_left h0
      refine f2s_first_onGrid m (onGrid_val fs) (onGrid_val ft) hts' ?_
      obtain ⟨n, hn⟩ := hsg
      have hn0 : n ≠ 0 := by
        intro h; rw [h, Int.cast_zero, zero_mul] at hn; exact h0 hn
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h2 : (2 : ℝ) ^ (-42 : ℤ) ≤ |val s| := by
        rw [hn, abs_mul, abs_of_pos (two_zpow_pos _)]
        exact le_mul_of_one_le_left (two_zpow_pos _).le h1
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h2
  set h := ExecFloat.Binary.add s t m with hhd
  obtain ⟨fd, vd⟩ := subM_exact m fs fh (by
    have := abs_sub (val s) (val h)
    exact le_trans (show |val s - val h| ≤ 2 ^ 13 by linarith only [this, hsb, hH]) big13) hg
  have hd1 : val (ExecFloat.Binary.sub s h m) + val t = st - val h := by rw [vd, hst]; ring
  have hsmall : |st - val h| ≤ 1 := by
    have h1 := (rh.abs_le (le_refl |val s + val t|)).1
    rw [← hst] at h1
    rw [abs_sub_comm]; linarith only [h1, hst1]
  obtain ⟨fe1, re1⟩ := lcr_add m fd ft (by rw [hd1]; exact hsmall.trans (by norm_num))
  rw [hd1] at re1
  set e1 := ExecFloat.Binary.add (ExecFloat.Binary.sub s h m) t m with he1d
  have be1 : |val e1| ≤ 2 := by
    have := (re1.abs_le hsmall).2; linarith only [this]
  have ba : |val a| ≤ 1 := by linarith only [ha, hst1]
  obtain ⟨fl0, rl0⟩ := lcr_add m fe1 fa (by
    have := abs_add_le (val e1) (val a)
    exact le_trans this (by linarith only [be1, ba]))
  set l0 := ExecFloat.Binary.add e1 a m with hl0d
  have bl0 : |val l0| ≤ 4 := by
    have := (rl0.abs_le (X := 3) (by
      have := abs_add_le (val e1) (val a); linarith only [this, be1, ba])).2
    linarith only [this]
  -- `v²`
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hv1 : |val v| ≤ 1 := hv.trans (by norm_num)
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lcr_mul m fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  set v2 := ExecFloat.Binary.mul v v m with hv2d
  have hv2 : |val v2| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  -- the quintic
  have ge : ∀ {x : Binary64} {q : ℚ}, val x = q → |(q : ℝ)| ≤ B → |val x| ≤ 1 :=
    fun h1 h2 => by rw [h1]; exact b34 h2
  obtain ⟨g1, r1⟩ := lcr_fma m fv f5 f4 hv1 (ge w5 b5) (ge w4 b4) (by norm_num)
  obtain ⟨g2, r2⟩ := lcr_fma m fv f3 f2 hv1 (ge w3 b3) (ge w2 b2) (by norm_num)
  obtain ⟨g4, r4⟩ := lcr_fma m fv f1 f0 hv1 (ge w1 b1) (ge w0 b0) (by norm_num)
  rw [w5, w4] at r1; rw [w3, w2] at r2; rw [w1, w0] at r4
  set t1 := ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4) m with ht1d
  set t2 := ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2) m with ht2d
  set t4 := ExecFloat.Binary.fma v (d64 P.p1) (d64 P.p0) m with ht4d
  have small : ∀ {x : Binary64} {p q : ℝ}, RndM (val x) (val v * p + q) → |p| ≤ B → |q| ≤ B →
      |val x| ≤ 2 := by
    intro x p q r hp hq
    have h1 : |val v * p + q| ≤ 1 * B + B := by
      have := abs_add_le (val v * p) q
      rw [abs_mul] at this
      have := mul_le_mul hv1 hp (abs_nonneg _) zero_le_one
      linarith only [‹|val v * p + q| ≤ |val v| * |p| + |q|›, this, hq]
    have := (r.abs_le h1).2
    linarith only [this, hB1]
  have bt1 := small r1 b5 b4
  have bt2 := small r2 b3 b2
  have bt4 := small r4 b1 b0
  obtain ⟨g3, r3⟩ := lcr_fma m fv2 g1 g2 hv2 bt1 bt2 (by norm_num)
  set t3 := ExecFloat.Binary.fma v2 t1 t2 m with ht3d
  have bt3 : |val t3| ≤ 8 := by
    have h1 : |val v2 * val t1 + val t2| ≤ 1 * 2 + 2 := by
      have := abs_add_le (val v2 * val t1) (val t2)
      rw [abs_mul] at this
      have := mul_le_mul hv2 bt1 (abs_nonneg _) zero_le_one
      linarith only [‹|val v2 * val t1 + val t2| ≤ |val v2| * |val t1| + |val t2|›, this, bt2]
    have := (r3.abs_le h1).2
    linarith only [this]
  obtain ⟨g5, r5⟩ := lcr_fma m fv2 g3 g4 hv2 bt3 bt4 (by norm_num)
  set q := ExecFloat.Binary.fma v2 t3 t4 m with hqd
  obtain ⟨hqQ, hq, -⟩ := lf_quintM hB0 hB1 hv' b0 b1 b2 b3 b4 b5 rv2 r1 r2 r3 r4 r5
  have hq1 : |val q| ≤ 1 := hq.trans (by linarith only [hB1])
  have hG := hP.poly (val v) hv
  exact ⟨⟨le_trans (by norm_num) hB0, hB1⟩, ⟨fh, rh⟩, ⟨fe1, re1⟩, ⟨fv2, rv2⟩, ⟨g5, hq⟩, _, hqQ, hG⟩

/-- **The kernel**: `h` near `s + t`, and `h + l` near `Y`. -/
theorem lcrHL_spec (m : Mode) {P : LFWords} {L : ℝ} {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5)
    {v s t a : Binary64} {Y : ℝ} (F : LCRFront L v s t a Y) :
    Fin64 (lcrH m s t) ∧ Fin64 (lcrL m P v s t a) ∧
      |val (lcrH m s t) - (val s + val t)| ≤ |val s + val t| / 2 ^ 52 + 1 / 2 ^ 199 ∧
      |val (lcrH m s t) + val (lcrL m P v s t a) - Y| ≤
        (83 / 10 * (B : ℝ) + φ) / 2 ^ 53 * (val v * val v) + (1 / 2 ^ 70 + 1 / 2 ^ 72) * |val s + val t| ∧
      |val (lcrL m P v s t a)| ≤ 103 / 100 * (B : ℝ) * (val v * val v) + |val s + val t| / 2 ^ 20 := by
  obtain ⟨⟨hB0, hB1⟩, ⟨fh, rh⟩, ⟨fe1, re1⟩, ⟨fv2, rv2⟩, ⟨fq, hq⟩, Q, hqQ, hG⟩ := lcrPre_spec m hP F
  have W0 : 0 ≤ val v * val v := mul_self_nonneg _
  have W1 : val v * val v ≤ 1 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul F.hv F.hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans ((add_le_add F.hsb F.htb).trans (by norm_num))
  have e199 : (1 : ℝ) / 2 ^ 199 ≤ 1 := by norm_num
  have be1 : |val (lcrD m s t)| ≤ 2 := by
    have h1 : |val s + val t - val (lcrH m s t)| ≤ 1 := by
      rw [abs_sub_comm]
      refine (show _ ≤ |val s + val t| / 2 ^ 52 + 1 / 2 ^ 199 from rh).trans ?_
      have : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 := by norm_num
      linarith only [hst, this]
    have := (re1.abs_le h1).2; linarith only [this]
  have ba : |val a| ≤ 1 := F.ha.trans (by linarith only [hst])
  have b3 : |val (lcrD m s t) + val a| ≤ 3 := (abs_add_le _ _).trans (by linarith only [be1, ba])
  obtain ⟨fl0, rl0⟩ := lcr_add m fe1 F.fa (b3.trans (by norm_num))
  have bl0 : |val (ExecFloat.Binary.add (lcrD m s t) a m)| ≤ 4 := by
    have := (rl0.abs_le b3).2; linarith only [this]
  have bv2 : |val (ExecFloat.Binary.mul v v m)| ≤ 2 := by
    have := (rv2.abs_le (X := 1) (by rwa [abs_of_nonneg W0])).2; linarith only [this]
  obtain ⟨fl, rl⟩ := lcr_fma m fv2 fq fl0 bv2 (hq.trans (by linarith only [hB1] : _ ≤ (1 : ℝ))) bl0 (by norm_num)
  obtain ⟨c1, c2⟩ := lf_sumM (M := |val s + val t|) hB0 hB1 W0 rfl F.hM0 rv2 hqQ hq hG rh re1 F.ha F.hY rl0 rl
  rw [lcrL_eq]
  exact ⟨fh, fl, rh, c1, c2⟩

end Mathri.Log
