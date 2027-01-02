/-
What the programs of the caller's mode for `mathri_log1pexpf_in`, `mathri_logitf_in` and
`mathri_log1mexpf_in` (`Mathri.TryIn`) share:

* `log X` for `X ≥ 1 + 2^-30` in every rounding mode, within `2^-45` relatively (`LogRel`): with
  FMA the double-word kernel of `log2_p0` times `log 2` (`logFma`), without FMA the binary64
  `log` of every mode (`logNoFma`);
* the operations of binary64 in every mode (`add_errM`, …), from which
  `Mathri.Special.Logistic.F32.IN.Log1pM` builds `log(1 + t)`;
* the ends cut out of a binary64 value (`cut_at`).
-/
module

public import Mathri.Special.Logistic.F64.Kernel
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.Log.F64.AnyMode.NoFma.Inst
public import Mathri.Special.F32.CutTry
public import Mathri.Special.Logistic.F32.Log
public import Mathri.IR.Mode64
import Mathri.Log2.F64.AnyMode.Kernel
import Mathri.Log2.F64.Inst
import Mathri.Special.F32.LogNear
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The operations -/

/-- A rounding in the mode `m`: within `2^-52` relatively, and `2^-1000`. -/
theorem round_errM (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h := roundAtM_err m z
  have e : 2 * u * |z| = |z| / 2 ^ 52 := by rw [show u = 1 / 2 ^ 53 by norm_num [u]]; ring
  have t : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  exact h.trans (e ▸ add_le_add le_rfl t)

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 1010) : |z| ≤ 2 ^ (1023 : ℤ) := by
  rw [two_1023]; exact h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

section
variable (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
include ha hb

theorem add_errM (h : |val a + val b| ≤ 2 ^ 1010) : Fin64 (ExecFloat.Binary.add a b m) ∧
    |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤
      |val a + val b| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, e⟩ := addM_spec m ha hb (big h)
  exact ⟨f, by rw [e]; exact round_errM m _⟩

theorem sub_errM (h : |val a - val b| ≤ 2 ^ 1010) : Fin64 (ExecFloat.Binary.sub a b m) ∧
    |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤
      |val a - val b| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, e⟩ := subM_spec m ha hb (big h)
  exact ⟨f, by rw [e]; exact round_errM m _⟩

theorem mul_errM (h : |val a * val b| ≤ 2 ^ 1010) : Fin64 (ExecFloat.Binary.mul a b m) ∧
    |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤
      |val a * val b| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, e⟩ := mulM_spec m ha hb (big h)
  exact ⟨f, by rw [e]; exact round_errM m _⟩

theorem div_errM (hb0 : val b ≠ 0) (h : |val a / val b| ≤ 2 ^ 1010) :
    Fin64 (ExecFloat.Binary.div a b m) ∧
    |val (ExecFloat.Binary.div a b m) - val a / val b| ≤
      |val a / val b| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, e⟩ := divM_spec m ha hb hb0 (big h)
  exact ⟨f, by rw [e]; exact round_errM m _⟩

end

/-- An operation's error from `2^-900` on is relative. -/
theorem rel_of_errM {v z : ℝ} (h : |v - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000) (hz : 1 / 2 ^ 900 ≤ z) :
    |v - z| ≤ 1 / 2 ^ 51 * z := by
  have z0 : 0 ≤ z := le_trans (by positivity) hz
  rw [abs_of_nonneg z0] at h
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 / 2 ^ 52 := by
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have := div_le_div_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 2 ^ 52)
  have e : (1 : ℝ) / 2 ^ 51 * z = z / 2 ^ 52 + z / 2 ^ 52 := by ring
  linarith only [h, t, this, e]

/-- Relative errors compose. -/
theorem rel_trans {w v A d e : ℝ} (he : 0 ≤ e) (h1 : |v - A| ≤ d * A) (h2 : |w - v| ≤ e * v) :
    |w - A| ≤ (d + e + d * e) * A := by
  have := (abs_le.1 h1).2
  have k : e * v ≤ e * (A + d * A) := mul_le_mul_of_nonneg_left (by linarith only [this]) he
  have t := abs_sub_le w v A
  linarith only [t, h1, h2, k]

/-! ## `log` -/

/-- `L` is `log` within `2^-45`, relatively, on `[1 + 2^-30, 2^201]` in the mode `m`. -/
def LogRel (L : Fn1D) (m : Mode) : Prop :=
  ∀ z : Binary64, Fin64 z → 1 + 1 / 2 ^ 30 ≤ val z → val z ≤ 2 ^ 201 →
    Fin64 (L.runM m z) ∧ |val (L.runM m z) - Real.log (val z)| ≤ 1 / 2 ^ 45 * Real.log (val z)

theorem log_low {z : ℝ} (h : 1 + 1 / 2 ^ 30 ≤ z) : 1 / 2 ^ 31 ≤ Real.log z := by
  have h1 : Real.log (1 + 1 / 2 ^ 30) ≤ Real.log z := Real.log_le_log (by positivity) h
  have h2 := log1p_ge (a := 1 / 2 ^ 30) (by positivity) (by norm_num)
  exact le_trans (le_trans (by norm_num) h2) h1

/-- `log 2`. -/
def wLn2M : Nat := 0x3fe62e42fefa39ef

/-- `log x` of a normal `x`: `log2`'s double-word kernel in the caller's mode, times `log 2`. -/
def logFma : Fn1D :=
  ⟨"logisticf_log_any",
    .let_ "a" (.f64 Mathri.Log2.w1024)
      (.let_ "x" (v# 1)
        (.unpack (names := ["h", "l"]) (l64pKerIR Mathri.Log2.F64.Data.W)
          (.mul64 (.add64 (v# 1) (v# 0)) (.f64 wLn2M))))⟩

/-- The kernel of `logFma`. -/
private noncomputable def kerHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  l2mKerB m (l2mBody m Mathri.Log2.F64.Data.W) Mathri.Log2.F64.Data.W x (d64 Mathri.Log2.w1024)

private theorem logFma_runM (m : Mode) (x : Binary64) :
    logFma.runM m x = ExecFloat.Binary.mul
      (ExecFloat.Binary.add (kerHL m x).1 (kerHL m x).2 m) (d64 wLn2M) m := by
  unfold logFma Fn1D.runM kerHL
  simp only [Exp.evalM, l64pKerIR_evalM, Env.pushT, List.reverseAux, Env.get]

theorem logFma_rel (m : Mode) : LogRel logFma m := by
  intro z fz z1 z2
  have hI := Mathri.Log2.F64.Inst.inst
  have hz1 : (1 : ℝ) ≤ val z := le_trans (le_add_of_nonneg_right (by positivity)) z1
  obtain ⟨fa, va⟩ := Mathri.F64.of_decodes (w := Mathri.Log2.w1024) (q := 1024) (by decide +kernel)
  have hA : val (d64 Mathri.Log2.w1024) = ((1024 : ℤ) : ℝ) := by
    change val (d64 Mathri.Log2.w1024) = _ at va
    rw [va]; norm_num
  obtain ⟨g1, g2, e1, -, -⟩ := Mathri.Log2.l2mKerB_spec m (by norm_num) (by norm_num)
    (Mathri.Log2.l2mBody_ok m hI Mathri.Log2.F64.Inst.pinst) hI.tab
    Mathri.Log2.F64.AnyMode.Inst.lhOK fz
    (le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) hz1) fa hA (Or.inl rfl)
  rw [logFma_runM]
  unfold kerHL
  set h := (l2mKerB m (l2mBody m Mathri.Log2.F64.Data.W) Mathri.Log2.F64.Data.W z
    (d64 Mathri.Log2.w1024)).1
  set l := (l2mKerB m (l2mBody m Mathri.Log2.F64.Data.W) Mathri.Log2.F64.Data.W z
    (d64 Mathri.Log2.w1024)).2
  have hy : Real.logb 2 (val z) + 1024 - ((1024 : ℤ) : ℝ) = Real.log (val z) / Real.log 2 := by
    unfold Real.logb; push_cast; ring
  rw [hy] at e1
  clear_value h l
  set G := Real.log (val z) with hG
  have Gl : 1 / 2 ^ 31 ≤ G := log_low z1
  have Gu : G ≤ 201 := by
    have h2 : G ≤ Real.log (2 ^ 201) := Real.log_le_log (lt_of_lt_of_le one_pos hz1) z2
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    push_cast at h2
    linarith only [h2, this]
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have K0 : 0 < Real.log 2 := by linarith only [l2a]
  set Y := G / Real.log 2 with hY
  have YK : Y * Real.log 2 = G := div_mul_cancel₀ _ K0.ne'
  have Yl : 1 / 2 ^ 31 ≤ Y := by
    rw [hY, le_div_iff₀ K0]
    have := mul_le_mul_of_nonneg_left (l2b.le.trans (by norm_num : (0.6931471808 : ℝ) ≤ 1))
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 31)
    linarith only [this, Gl]
  have Yu : Y ≤ 300 := by
    rw [hY, div_le_iff₀ K0]; linarith only [Gu, l2a]
  have Y0 : 0 ≤ Y := le_trans (by positivity) Yl
  have e1' : |val h + val l - Y| ≤ 1 / 2 ^ 54 * Y := by
    rw [abs_of_nonneg Y0] at e1
    exact e1.trans (mul_le_mul_of_nonneg_right (by norm_num) Y0)
  obtain ⟨a1, a2⟩ := abs_le.1 e1'
  have k54 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1 / 4) Y0
  have Su : val h + val l ≤ 2 ^ 10 := by
    have : (2 : ℝ) ^ 10 = 1024 := by norm_num
    linarith only [a2, k54, Yu, this]
  have Sl : Y / 2 ≤ val h + val l := by linarith only [a1, k54, Y0]
  have Sl' : 1 / 2 ^ 900 ≤ val h + val l := by
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 31 / 2 := by
      rw [div_div, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [this, Sl, Yl]
  have S0 : 0 ≤ val h + val l := le_trans (by positivity) Sl'
  obtain ⟨fs, es⟩ := add_errM m g1 g2 (by
    rw [abs_of_nonneg S0]
    exact Su.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have es' := rel_of_errM es Sl'
  set s := ExecFloat.Binary.add h l m
  have rs : |val s - Y| ≤ 1 / 2 ^ 50 * Y :=
    (rel_trans (by positivity) e1' es').trans (mul_le_mul_of_nonneg_right (by norm_num) Y0)
  obtain ⟨fc, vc⟩ := Mathri.F64.of_decodes (w := wLn2M)
    (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  obtain ⟨m1, m2⟩ := Mathri.Real.ln2_mem
  have hc : |val (d64 wLn2M) - Real.log 2| ≤ 1 / 2 ^ 52 := by
    have e : val (d64 wLn2M) = ((6243314768165359 / 9007199254740992 : ℚ) : ℝ) := vc
    rw [e, abs_le]
    unfold Mathri.Real.ln2Lo at m1
    unfold Mathri.Real.ln2Hi at m2
    push_cast at m1 m2 ⊢
    constructor <;> linarith only [m1, m2]
  set C := d64 wLn2M
  have hc' : |val C - Real.log 2| ≤ 1 / 2 ^ 51 * Real.log 2 := by
    refine hc.trans ?_
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
      linarith only [l2a]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
    refine le_trans (le_of_eq ?_) this
    norm_num
  obtain ⟨c1, c2⟩ := abs_le.1 hc'
  obtain ⟨s1, s2⟩ := abs_le.1 rs
  have C0 : 0 ≤ val C := by linarith only [c1, K0]
  have k50 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 1 / 4) Y0
  have sl : Y / 2 ≤ val s := by linarith only [s1, k50, Y0]
  have su : val s ≤ 2 ^ 10 := by
    have : (2 : ℝ) ^ 10 = 1024 := by norm_num
    linarith only [s2, k50, Yu, this]
  have s0 : 0 ≤ val s := le_trans (by positivity) sl
  have Cl : 1 / 2 ≤ val C := by
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100) K0.le
    linarith only [c1, k, l2a]
  have Cu : val C ≤ 1 := by
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100) K0.le
    linarith only [c2, k, l2b]
  have P0 : 1 / 2 ^ 900 ≤ val s * val C := by
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 31 / 2 * (1 / 2) := by
      rw [div_div, div_mul_div_comm, one_mul, ← pow_succ, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (mul_le_mul (le_trans (by linarith only [Yl]) sl) Cl (by norm_num) s0)
  have P1 : 0 ≤ val s * val C := mul_nonneg s0 C0
  obtain ⟨fp, ep⟩ := mul_errM m fs fc (by
    rw [abs_of_nonneg P1]
    exact (mul_le_mul su Cu C0 (by positivity)).trans (by
      rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have ep' := rel_of_errM ep P0
  refine ⟨fp, ?_⟩
  -- `s·C` against `Y·log 2 = G`
  have q1 : |val s * val C - Y * val C| ≤ 1 / 2 ^ 50 * (Y * val C) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg C0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right rs C0
  have q2 : |Y * val C - G| ≤ 1 / 2 ^ 51 * G := by
    rw [← YK, ← mul_sub, abs_mul, abs_of_nonneg Y0]
    have := mul_le_mul_of_nonneg_left hc' Y0
    linarith only [this]
  have t1 := rel_trans (by positivity) q2 q1
  have t2 := rel_trans (by positivity) t1 ep'
  refine t2.trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)
  exact le_trans (by positivity) Gl

/-- `log` without FMA: the binary64 `log` of every mode. -/
def logNoFma : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "logisticf_log_nofma_any"

theorem logNoFma_rel (m : Mode) : LogRel logNoFma m := by
  intro z fz z1 _
  obtain ⟨f, e⟩ := Mathri.Special.F32.log_any_norm "logisticf_log_nofma_any" m z fz
    (le_trans (by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (le_trans (le_add_of_nonneg_right (by positivity)) z1))
  have l := log_low z1
  have l0 : 0 ≤ Real.log (val z) := le_trans (by positivity) l
  have hu := ulp_rel (z := Real.log (val z)) (by
    rw [abs_of_nonneg l0]
    exact le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 31 ≤ 1000))) l)
  rw [abs_of_nonneg l0] at hu
  refine ⟨f, e.trans ?_⟩
  have k := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 ^ 4)
  have c : (2 : ℝ) ^ 4 * (1 / 2 ^ 52 * Real.log (val z)) = (2 ^ 4 / 2 ^ 52) * Real.log (val z) := by
    ring
  exact k.trans (c.le.trans (mul_le_mul_of_nonneg_right (by norm_num) l0))

/-! ## The ends -/

/-- **The ends cut out of `K`**, within `ε·|Y|` of `Y`: right, or NaN. -/
theorem cut_at {T : BitVec 32} (T0 : 0 < T.toNat) (hT : T.toNat < 2 ^ 27) {K : Binary64} {Y ε : ℝ}
    (ε0 : 0 ≤ ε) (hε : ε * 2 ^ 53 * (1 + 1 / 2 ^ 10) ≤ T.toNat) (hε1 : ε ≤ 1 / 2 ^ 11)
    (y1 : (2 : ℝ) ^ (-120 : ℤ) ≤ |Y|) (y2 : |Y| ≤ 2 ^ (127 : ℤ)) (f : Fin64 K)
    (e : |val K - Y| ≤ ε * |Y|) :
    ExecFloat.Binary.isNaN (F32.truncF T K F32.nanEnds).1 = true ∨
      F32.EnclX (F32.truncF T K F32.nanEnds).1 (F32.truncF T K F32.nanEnds).2 Y := by
  have hR : ({ lo := 0x3f800000, hi := 0x3f800001 } : Mathri.FastM.Range).ok := by
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  have h := F32.cutF_spec hR T0 hT (K := fun _ => K) (els := fun _ => F32.nanEnds)
    (D := fun _ => True) (f := fun _ => Y) ε0 hε hε1 (fun x => F32.nanOr_nan _ _ x)
    (fun x _ _ _ _ _ => ⟨trivial, y1, y2, f, e⟩) (ExecFloat.Binary.ofNatBits 0x3f800000)
  have c : F32.cutF { lo := 0x3f800000, hi := 0x3f800001 } T (fun _ => K) (fun _ => F32.nanEnds)
      (ExecFloat.Binary.ofNatBits 0x3f800000) = F32.truncF T K F32.nanEnds := by
    unfold F32.cutF
    rw [ite_eq_left]
    rw [F32.bits_lt32 _ (by norm_num)]
    unfold Mathri.FastM.Range.mag
    decide
  rw [c] at h
  exact h.imp_right fun h => h.2.2

end Mathri.Special.Logistic
