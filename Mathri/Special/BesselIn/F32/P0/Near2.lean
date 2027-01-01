/-
The binary32 `i2f` (`i2IR`), in any rounding mode: with `t = (x/2)²`

    2^-13 ≤ |x| < 2     t·P(t), seven terms of the power series of `I₂`
    2 ≤ |x| < 96        the kernel of `Mathri.Special.BesselIn.F32.kerIR` times `e^|x|`
    otherwise           `x²/8` below `2^-13`, `+∞` or NaN above, selected and not branched on

The series needs no table and no exponential. In round-to-nearest the conversion to binary32 ends; for the caller's mode
(`md`) the factor of `Mathri.Special.F32.dirIR` is multiplied in before.
-/
module

public import Mathri.Special.BesselIn.F32.Spec
public import Mathri.Special.BesselI.F32.P0.Any
public import Mathri.Special.BesselI.F32.Far
import Mathri.Exp2.F64.AnyMode.Data
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F64.Exact
import Mathri.F64.Ops

@[expose] public section

set_option exponentiation.threshold 3000
set_option maxRecDepth 4000

namespace Mathri.Special.BesselIn.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.RiemannZeta (fls est pvF absF est_spec abs_pvF_le)
open Mathri.Special.BesselI Mathri.Special.BesselI.F32
open Mathri.Special.BesselI.F32.P0.Any (halfM absW absW_spec exactM)
open Mathri.Special.F32
open Mathri.F32 (wordOf)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-! ## The series -/

/-- `1/(k!·(k+2)!)`, `k ≤ 6`. -/
def W2 : List ℕ := [0x3fe0000000000000, 0x3fc5555555555555, 0x3f95555555555555, 0x3f56c16c16c16c17, 0x3f0e573ac901e574,
  0x3ebbbd779334ef0b, 0x3e627e4fb7789f5c]

theorem i2_besG (v : ℝ) : iR 2 v = (v / 2) ^ 2 * serF 2 ((v / 2) ^ 2) := by
  unfold iR serF
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold bC bD
  rw [pow_add, pow_mul]; push_cast; ring

/-- The words against the coefficients. -/
private theorem words_ser {t : ℝ} (t0 : 0 ≤ t) : ∀ (ws : List ℕ) (w j : ℕ), BesselI.wordsOK 2 j (w :: ws) = true →
    (∀ c ∈ fls (w :: ws), Fin64 c) ∧ |pvF (fls (w :: ws)) t - serS 2 t j ws.length| ≤ 1 / 2 ^ 53 * serS 2 t j ws.length
  | [], w, j, h => by
    obtain ⟨⟨f, e, -⟩, -⟩ := wordsOK_head h
    refine ⟨by simpa [fls] using f, ?_⟩
    simpa [fls, pvF, serS] using e
  | v :: ws, w, j, h => by
    obtain ⟨⟨f, e, -⟩, h'⟩ := wordsOK_head h
    obtain ⟨g, i⟩ := words_ser t0 ws v (j + 1) h'
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact f
      · exact g c hc
    · rw [List.length_cons, serS]
      change |val (f64w w) + t * pvF (fls (v :: ws)) t - _| ≤ _
      have i' := mul_le_mul_of_nonneg_left i t0
      rw [← abs_of_nonneg t0, ← abs_mul, abs_of_nonneg t0] at i'
      have := abs_add_le (val (f64w w) - bC 2 j) (t * (pvF (fls (v :: ws)) t - serS 2 t (j + 1) ws.length))
      rw [show val (f64w w) + t * pvF (fls (v :: ws)) t - (serS 2 t (j + 1) ws.length * t + bC 2 j) =
        val (f64w w) - bC 2 j + t * (pvF (fls (v :: ws)) t - serS 2 t (j + 1) ws.length) by ring]
      linarith only [this, i', e]

private theorem abs_W2 : absF (fls W2) ≤ 1 := by
  have d : ∀ {w : ℕ} {q : ℚ}, decodes w q = true → |val (ExecFloat.Binary.ofNatBits w : Binary64)| = |(q : ℝ)| := fun h => by
    rw [(of_decodes h).2]
  simp only [W2, fls, List.map_cons, List.map_nil, absF, List.foldr_cons, List.foldr_nil]
  rw [d (q := 1 / 2 ^ 1) (by decide +kernel), d (q := 6004799503160661 / 2 ^ 55) (by decide +kernel),
    d (q := 6004799503160661 / 2 ^ 58) (by decide +kernel), d (q := 6405119470038039 / 2 ^ 62) (by decide +kernel),
    d (q := 2135039823346013 / 2 ^ 65) (by decide +kernel), d (q := 7808145639665419 / 2 ^ 72) (by decide +kernel),
    d (q := 1301357606610903 / 2 ^ 75) (by decide +kernel)]
  norm_num

/-- **The series**, for `t ≤ 1`. -/
theorem ser2_spec (m : Mode) (fma : Bool) {t : Binary64} (ft : Fin64 t) (t0 : 0 ≤ val t) (t1 : val t ≤ 1) :
    Rl (farPM m fma W2 t) (serF 2 (val t)) (1 / 2 ^ 27) ∧ 1 / 2 ≤ serF 2 (val t) ∧ serF 2 (val t) ≤ 2 := by
  have ht : |val t| ≤ 1 := by rwa [abs_of_nonneg t0]
  obtain ⟨w1, w2⟩ := words_ser t0 _ _ 0 (show BesselI.wordsOK 2 0 W2 = true by decide +kernel)
  obtain ⟨f, e⟩ := est_spec m fma ht 3 (by norm_num) (pw3M_ok m ft ht ht (by rw [sub_self, abs_zero]; positivity)) (fls W2) w1
    (by simp [fls, W2]) (abs_W2.trans (by norm_num))
  have l := abs_W2
  have tl := ser_tail (e := 28) (ν := 2) (T := 1) (m := 0) (n := 6) (by decide +kernel) t0 (by simpa using t1)
  have sl := serS_le 2 t0 0 6
  have s0 : 1 / 2 ≤ serF 2 (val t) := by
    refine le_trans (le_of_eq ?_) ((bC_le_serS 2 t0 0 0).trans (serS_le 2 t0 0 0))
    unfold bC bD; norm_num
  change |val (farPM m fma W2 t) - pvF (fls W2) (val t)| ≤ _ at e
  change |pvF (fls W2) (val t) - serS 2 (val t) 0 6| ≤ 1 / 2 ^ 53 * serS 2 (val t) 0 6 at w2
  have e1 : |val (farPM m fma W2 t) - pvF (fls W2) (val t)| ≤ 1 / 2 ^ 44 := by
    refine e.trans ?_
    have : (4 : ℝ) ^ 3 * (1 / 2 ^ 998) ≤ 1 / 2 ^ 46 := by norm_num
    push_cast; linarith only [l, this]
  refine ⟨⟨f, ?_⟩, s0, ?_⟩
  · have a1 := abs_sub_le (val (farPM m fma W2 t)) (pvF (fls W2) (val t)) (serF 2 (val t))
    have a2 := abs_sub_le (pvF (fls W2) (val t)) (serS 2 (val t) 0 6) (serF 2 (val t))
    rw [abs_sub_comm (serS 2 (val t) 0 6), abs_of_nonneg (by linarith only [sl] : 0 ≤ serF 2 (val t) - serS 2 (val t) 0 6)] at a2
    norm_num at a1 a2 e1 w2 tl ⊢
    linarith only [a1, a2, e1, w2, tl, sl, s0]
  · have p := abs_pvF_le ht (fls W2)
    have q := (abs_le.1 w2).1
    have r := (abs_le.1 (p.trans l)).2
    norm_num at q tl; linarith only [q, tl, r, sl, s0]

/-! ## The kernel -/

/-- `|x| < 2^128`, by the kernel, in any mode. -/
theorem ker_at (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 2) {x : Binary32} (hx : F32.Fin32 x)
    (h2 : n = 2 → F32.val x ≠ 0) :
    let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
    let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
    Fin64 a ∧ val a = |F32.val x| ∧ Rl (kerM m fma n a ax) (lapN n |F32.val x|) (1 / 2 ^ 27 + 1 / 2 ^ 35) ∧
      1 / 2 ^ 400 ≤ lapN n |F32.val x| ∧ lapN n |F32.val x| ≤ 2 ^ 32 := by
  intro ax a
  have e : (ExecFloat.Binary.ofNatBits ax.toNat : Binary32) = ExecFloat.Binary.abs x := by
    rw [show ax.toNat = ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) from (F32.toNatBits_abs x).symm,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have ea : a = extF (ExecFloat.Binary.ofNatBits ax.toNat) := extM_eq m (by rw [e]; exact F32.abs_fin hx)
  obtain ⟨fa, va, hg, -, kinf, hc⟩ := abs_word hx
  change Fin64 (extF (ExecFloat.Binary.ofNatBits ax.toNat)) at fa
  change val (extF (ExecFloat.Binary.ofNatBits ax.toNat)) = |F32.val x| at va
  change F32.OnGrid (val (extF (ExecFloat.Binary.ofNatBits ax.toNat))) at hg
  change val (extF (ExecFloat.Binary.ofNatBits ax.toNat)) < 2 ^ 128 at kinf
  change ∀ c : ℕ, 2 ^ 23 ≤ c → (ax.toNat < c → val (extF (ExecFloat.Binary.ofNatBits ax.toNat)) < F32.wordAbs32 c) ∧
    (¬ ax.toNat < c → F32.wordAbs32 c ≤ val (extF (ExecFloat.Binary.ofNatBits ax.toNat))) at hc
  rw [← ea] at fa va hg kinf hc
  have k31 := hc (0x41f80000#32).toNat le_31
  rw [w31] at k31
  have := ker_specM m fma hn fa hg (by rw [va]; exact abs_nonneg _) kinf.le (fun h => by rw [va]; exact least hx (h2 h))
    k31.1 k31.2
  rw [va] at this
  exact ⟨fa, va, this⟩

/-! ## The program -/

/-- The program. -/
def i2IR (md fm : Bool) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .let_ "a" (.ext (.ofBits (v# 0))) <|
  .ite (.ult (.isub (v# 1) (.word loW)) (.word (0x42c00000#32 - loW)))
    (.ite (.ult (v# 1) (.word 0x40000000#32))
      (.note (.rem "|x| < 2: t*P(t) with t = (x/2)^2, the power series") <|
       .let_ "h" (.mul64 (v# 0) (.f64 0x3fe0000000000000)) <| .let_ "t" (.mul64 (v# 0) (v# 0)) <|
       .rnd (.mul64 (mdIR md (v# 0)) (farPIR fm W2)))
      (.let_ "y" (.let_ "v" (mdIR md (kerIR fm 2)) (.mul64 (v# 0) (.let_ "ae" (v# 1) (Mathri.Exp.expEIR T512))))
        (if md then topDIR else .rnd (v# 0))))
    (.note (.rem "|x| < 2^-13: x^2/8; large: +inf, or NaN") <|
     .let_ "r" (.rnd (.mul64 (.mul64 (v# 0) (v# 0)) (mdIR md (.f64 0x3fc0000000000000)))) <|
     .let_ "e" (.ofBits (coldWIR false (v# 3) (v# 2))) <|
     .ite (.ult (v# 3) (.word loW)) (v# 1) (v# 0))

/-- The series in the mode `m`, `h = |x|/2`. -/
def nearM (m : Mode) (md fm : Bool) (h : Binary64) : Binary64 :=
  mul64M m (mdM m md (mul64M m h h)) (farPM m fm W2 (mul64M m h h))

/-- `x²/8`, for `a = |x|`. -/
def tinyM (m : Mode) (md : Bool) (a : Binary64) : Binary64 :=
  mul64M m (mul64M m a a) (mdM m md (ExecFloat.Binary.ofNatBits 0x3fc0000000000000))

/-- The program in the mode `m`. -/
noncomputable def i2F (m : Mode) (md fm : Bool) (x : Binary32) : Binary32 :=
  let ax := wordOf x &&& 0x7fffffff#32
  if (ax - loW).toNat < (0x42c00000#32 - loW).toNat then
    if ax.toNat < (0x40000000#32).toNat then rndM m (nearM m md fm (halfM m (absW x)))
    else
      let y := mul64M m (mdM m md (kerM m fm 2 (extM m (absW x)) ax)) (Mathri.Exp.expE T512 m (extM m (absW x)))
      if md then topDM m y else rndM m y
  else if ax.toNat < loW.toNat then rndM m (tinyM m md (extM m (absW x)))
  else ExecFloat.Binary.ofNatBits (coldW false (wordOf x) ax).toNat

theorem i2IR_runM (m : Mode) (name : String) (md fm : Bool) : (Fn1.mk name (i2IR md fm)).runM m = i2F m md fm := by
  funext x
  unfold i2IR Fn1.runM i2F nearM tinyM halfM P0.Any.absW
  cases md <;>
  · simp only [Exp.evalM, Env.get, mdIR_evalM, kerIR_evalM, Mathri.Exp.expEIR_evalM, farPIR_evalM, topDIR_evalM, coldWIR_evalM,
      decide_eq_true_eq, Bool.false_eq_true, ite_true, ite_false]
    split_ifs <;> rfl

/-! ## The error -/

private theorem w2 : F32.wordAbs32 (0x40000000#32).toNat = 2 := by
  rw [show (0x40000000#32).toNat = 0x40000000 from rfl]; unfold F32.wordAbs32; norm_num

private theorem close_big {m : Mode} {md : Bool} (hm : md = true ∨ m = .nearest) {y : Binary64} {v : ℝ}
    (h : Rl y (v * mdR m md) (1 / 2 ^ 26)) (v0 : 0 ≤ v) : Pow.Close32 (if md then topDM m y else rndM m y) v 0 := by
  cases md with
  | true =>
    simp only [mdR, ite_true] at h ⊢
    exact close_top (h.mono (mul_nonneg v0 (by linarith only [(dir_pos m).1])) (by norm_num)) v0
  | false =>
    obtain rfl : m = .nearest := by simpa using hm
    simp only [mdR, Bool.false_eq_true, ite_false, mul_one] at h ⊢
    exact h.rnd v0 le_rfl

theorem i2F_zero (m : Mode) (md fm : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    i2F m md fm x = ExecFloat.Binary.ofNatBits 0 := by
  have e : i2F m md fm x = rndM m (tinyM m md (extM m (absW x))) := by
    have h := F32.word_zero hx h0
    have a : (wordOf x &&& 0x7fffffff#32).toNat = 0 := by rw [F32.ax_toNat, h]
    unfold i2F
    dsimp only
    rw [ite_eq_right fun c => by rw [BitVec.toNat_sub, a] at c; revert c; decide, ite_eq_left (by rw [a]; decide)]
  rw [e]
  rcases zeros hx h0 with rfl | rfl <;> cases md <;> cases m <;> decide +kernel

/-- **`i2f` within an ulp.** -/
theorem i2F_near (m : Mode) (md fm : Bool) (hm : md = true ∨ m = .nearest) : Near32 (iR 2) (i2F m md fm) 0 := fun x hx => by
  by_cases h0 : F32.val x = 0
  · rw [i2F_zero m md fm hx h0, h0, i2_besG, zero_div, zero_pow two_ne_zero, zero_mul]
    obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    left
    refine ⟨zf, ?_⟩
    rw [zv, Rat.cast_zero, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (by positivity) (F32.ulp_ge _))
  obtain ⟨fb, vb, wb⟩ := absW_spec hx
  obtain ⟨fa, va⟩ := extM_spec m fb
  rw [vb] at va
  obtain ⟨-, -, -, hax, hm2, hc⟩ := abs_word hx
  obtain ⟨fa0, va0, -, -, -, -⟩ := abs_word hx
  rw [va0] at hm2 hc
  have a0 : 0 < |F32.val x| := abs_pos.2 h0
  have al := least hx h0
  have h96 := hc (0x42c00000#32).toNat le_96
  have h2 := hc (0x40000000#32).toNat (by decide +kernel)
  rw [w96] at h96
  rw [w2] at h2
  obtain ⟨m0, m1⟩ := mdR_pos m md
  have sub := sub_lt (ax := wordOf x &&& 0x7fffffff#32) (T := 0x42c00000#32) (by decide)
  have ev : iR 2 (F32.val x) = (|F32.val x| / 2) ^ 2 * serF 2 ((|F32.val x| / 2) ^ 2) := by
    rw [i2_besG, show (|F32.val x| / 2) ^ 2 = (F32.val x / 2) ^ 2 by rw [div_pow, sq_abs, ← div_pow]]
  unfold i2F
  dsimp only
  by_cases c1 : ((wordOf x &&& 0x7fffffff#32) - loW).toNat < (0x42c00000#32 - loW).toNat
  · obtain ⟨-, c3⟩ := sub.1 c1
    rw [ite_eq_left c1]
    by_cases c2 : (wordOf x &&& 0x7fffffff#32).toNat < (0x40000000#32).toNat
    · -- the series
      rw [ite_eq_left c2]
      have x2 := h2.1 c2
      obtain ⟨-, ft, vt⟩ := exactM m fb
      rw [vb] at vt
      have t1 : (|F32.val x| / 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [x2])
      have t0 : 1 / 2 ^ 300 ≤ (|F32.val x| / 2) ^ 2 := by
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (by linarith only [al] : 1 / 2 ^ 149 / 2 ≤ |F32.val x| / 2) 2)
        norm_num
      have tp : 0 < (|F32.val x| / 2) ^ 2 := by positivity
      obtain ⟨p, p0, p1⟩ := ser2_spec m fm ft (by rw [vt]; exact tp.le) (by rw [vt]; exact t1)
      have t := md_rl m md (Rl.exact ft) le_rfl (by norm_num) (by rw [vt]; exact le_trans (by norm_num) t0)
        (by rw [vt]; exact t1.trans (by norm_num))
      rw [vt] at p p0 p1 t
      rw [zero_add] at t
      have tm : 0 < (|F32.val x| / 2) ^ 2 * mdR m md := mul_pos tp (by linarith only [m0])
      have sp : 0 < serF 2 ((|F32.val x| / 2) ^ 2) := by linarith only [p0]
      have q := t.mulM m p (by positivity) (by positivity) (by norm_num) (by norm_num) tm sp
        (le_trans (by norm_num) (mul_le_mul (mul_le_mul t0 m0 (by norm_num) tp.le) p0 (by norm_num) tm.le))
        ((mul_le_mul (mul_le_mul t1 m1 (by linarith only [m0]) (by norm_num)) p1 sp.le (by norm_num)).trans (by norm_num))
      rw [show (|F32.val x| / 2) ^ 2 * mdR m md * serF 2 ((|F32.val x| / 2) ^ 2) = iR 2 (F32.val x) * mdR m md by
        rw [ev]; ring] at q
      have v0 : 0 ≤ iR 2 (F32.val x) := by rw [ev]; positivity
      refine close_md hm (q.mono (mul_nonneg v0 (by linarith only [m0])) (by norm_num)) v0 ?_
      rw [ev]; exact (mul_le_mul t1 p1 sp.le (by norm_num)).trans (by norm_num)
    · -- the kernel and the exponential
      rw [ite_eq_right c2]
      obtain ⟨-, -, k, k1, k2⟩ := ker_at m fm (n := 2) le_rfl hx (fun _ => h0)
      have h9 := h96.1 c3
      obtain ⟨fe, ee, -⟩ := Mathri.Exp.expE_spec Mathri.Exp2.F64.AnyMode.Data.tab512OK m fa
        (by rw [va, abs_abs]; linarith only [h9])
      rw [va] at ee
      have e0 : 1 ≤ Real.exp |F32.val x| := Real.one_le_exp a0.le
      have e1 : Real.exp |F32.val x| ≤ 2 ^ 192 := by
        have a1 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 96
        rw [← Real.exp_nat_mul, mul_one] at a1
        refine (Real.exp_le_exp.2 h9.le).trans (le_trans (le_of_eq (by norm_num)) (a1.trans ?_))
        norm_num
      have F0 : 0 < lapN 2 |F32.val x| := lt_of_lt_of_le (by positivity) k1
      have t := md_rl m md k (by positivity) (by norm_num) (le_trans (by norm_num) k1) (k2.trans (by norm_num))
      have tm : 0 < lapN 2 |F32.val x| * mdR m md := mul_pos F0 (by linarith only [m0])
      have q := t.mulM m (show Rl _ _ (5 / 2 ^ 54) from ⟨fe, ee⟩) (by positivity) (by positivity) (by norm_num) (by norm_num)
        tm (Real.exp_pos _)
        (le_trans (by norm_num) (mul_le_mul (mul_le_mul k1 m0 (by norm_num) F0.le) e0 (by norm_num) tm.le))
        ((mul_le_mul (mul_le_mul k2 m1 (by linarith only [m0]) (by norm_num)) e1 (Real.exp_pos _).le (by norm_num)).trans
          (by norm_num))
      rw [show lapN 2 |F32.val x| * mdR m md * Real.exp |F32.val x| = iR 2 (F32.val x) * mdR m md by rw [i2R_eq]; ring] at q
      have v0 : 0 ≤ iR 2 (F32.val x) := by rw [i2R_eq]; exact (mul_pos F0 (Real.exp_pos _)).le
      exact close_big hm (q.mono (mul_nonneg v0 (by linarith only [m0])) (by norm_num)) v0
  · rw [ite_eq_right c1]
    by_cases c2 : (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat
    · -- `x²/8`
      rw [ite_eq_left c2]
      have lo := lo_val hx c2
      rw [show (F32.val x / 2) ^ 2 = (|F32.val x| / 2) ^ 2 by rw [div_pow, div_pow, sq_abs]] at lo
      obtain ⟨s0, s1⟩ := serF_near 2 (sq_nonneg (|F32.val x| / 2)) lo
      rw [show bC 2 0 = 1 / 2 by unfold bC bD; norm_num] at s0 s1
      have x1 : |F32.val x| ≤ 1 := by
        by_contra hx1
        have := pow_le_pow_left₀ (by norm_num) (by linarith only [not_le.1 hx1] : 1 / 2 ≤ |F32.val x| / 2) 2
        have := this.trans lo
        norm_num at this
      have A : Rl (mul64M m (extM m (absW x)) (extM m (absW x))) (|F32.val x| * |F32.val x|) (1 / 2 ^ 38) := by
        have ra := Rl.exact fa
        rw [va] at ra
        have := ra.mulM m ra le_rfl le_rfl (by norm_num) (by norm_num) a0 a0
          (le_trans (by norm_num) (mul_le_mul al al (by positivity) a0.le))
          ((mul_le_mul x1 x1 a0.le (by norm_num)).trans (by norm_num))
        rwa [add_zero, zero_add] at this
      obtain ⟨f8, v8⟩ := of_decodes (w := 0x3fc0000000000000) (q := 1 / 8) (by decide +kernel)
      push_cast at v8
      set Q := serF 2 ((|F32.val x| / 2) ^ 2)
      have E : Rl (ExecFloat.Binary.ofNatBits 0x3fc0000000000000) (Q / 4) (1 / 2 ^ 27) := ⟨f8, by
        rw [v8, abs_le]; norm_num at s1 ⊢; constructor <;> linarith only [s0, s1]⟩
      have B := md_rl m md E (by positivity) (by norm_num) (le_trans (by norm_num) (by linarith only [s0] : 1 / 8 ≤ Q / 4))
        ((by norm_num at s1; linarith only [s1] : Q / 4 ≤ 1).trans (by norm_num))
      have q4 : Q / 4 ≤ 1 := by norm_num at s1; linarith only [s1]
      have q3 : 1 / 8 ≤ Q / 4 := by linarith only [s0]
      have bp : 0 < Q / 4 * mdR m md := mul_pos (by linarith only [q3]) (by linarith only [m0])
      have q := A.mulM m B (by positivity) (by positivity) (by norm_num) (by norm_num) (mul_pos a0 a0) bp
        (le_trans (by norm_num) (mul_le_mul (mul_le_mul al al (by positivity) a0.le)
          (mul_le_mul q3 m0 (by norm_num) (by linarith only [q3])) (by norm_num) (mul_pos a0 a0).le))
        ((mul_le_mul (mul_le_mul x1 x1 a0.le (by norm_num)) (mul_le_mul q4 m1 (by linarith only [m0]) (by norm_num)) bp.le
          (by norm_num)).trans (by norm_num))
      rw [show |F32.val x| * |F32.val x| * (Q / 4 * mdR m md) = iR 2 (F32.val x) * mdR m md by rw [ev]; ring] at q
      have v0 : 0 ≤ iR 2 (F32.val x) := by rw [ev]; exact mul_nonneg (sq_nonneg _) (by linarith only [s0])
      refine close_md hm (q.mono (mul_nonneg v0 (by linarith only [m0])) (by norm_num)) v0 ?_
      rw [ev]
      exact (mul_le_mul lo (by linarith only [q4] : Q ≤ 4) (by linarith only [s0]) (by norm_num)).trans (by norm_num)
    · -- past the largest finite value
      rw [ite_eq_right c2]
      have hg : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x42c00000#32).toNat := fun h => c1 (sub.2 ⟨not_lt.1 c2, h⟩)
      have b := i2_big fa0 (by rw [va0]; exact h96.2 hg) (by rw [va0]; exact hm2.le)
      rw [va0, ← i2R_eq] at b
      have b0 := lt_of_lt_of_le (by positivity) b
      right
      refine ⟨?_, ?_⟩
      · unfold coldW
        rw [ite_eq_right (not_lt.2 hax.le), Pow.infOf32, ite_eq_right (not_lt.2 b0.le)]
        rfl
      · rw [Pow.max32, abs_of_pos b0]
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (0 : ℤ)) (le_trans (by positivity) (F32.ulp_ge (iR 2 (F32.val x))))
        have h104 : (0 : ℝ) < 2 ^ 104 := by positivity
        exact (sub_lt_self _ h104).trans_le (b.trans (le_add_of_nonneg_right this))

theorem i2F_ends (m : Mode) (md fm : Bool) : Ends32 (i2F m md fm) F32.inf32 F32.inf32 := by
  have far : ∀ x, 0x7f800000 ≤ (wordOf x &&& 0x7fffffff#32).toNat → i2F m md fm x =
      ExecFloat.Binary.ofNatBits (coldW false (wordOf x) (wordOf x &&& 0x7fffffff#32)).toNat := fun x h => by
    unfold i2F
    dsimp only
    rw [ite_eq_right fun c => absurd ((sub_lt (by decide)).1 c).2 (not_lt.2 (le_trans (by decide) h)),
      ite_eq_right (not_lt.2 (le_trans (by decide) h))]
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    rw [far x (by omega), coldW, ite_eq_left (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega)]
    decide
  · rw [far _ (by decide +kernel)]; decide +kernel
  · rw [far _ (by decide +kernel)]; decide +kernel

/-- **`i2f`** in any mode, with the factor of the mode or in round-to-nearest. -/
theorem i2F_spec (m : Mode) (name : String) (md fm : Bool) (hm : md = true ∨ m = .nearest) :
    I2Spec32 ((Fn1.mk name (i2IR md fm)).runM m) 0 := by
  rw [i2IR_runM]; exact ⟨i2F_near m md fm hm, i2F_ends m md fm⟩

/-- **`i2f`** in round-to-nearest. -/
theorem i2N_spec (name : String) (fm : Bool) : I2Spec32 (Fn1.mk name (i2IR false fm)).run 0 := by
  rw [← (funext (Fn1.mk name (i2IR false fm)).runM_nearest : (Fn1.mk name (i2IR false fm)).runM .nearest = _)]
  exact i2F_spec .nearest name false fm (.inr rfl)

end Mathri.Special.BesselIn.F32
