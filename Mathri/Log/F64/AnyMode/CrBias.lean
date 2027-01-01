/-
A faithful end of the kernel of the logarithm's `cr` fast path in the directed modes that is one addition after the
polynomial (`lcrBias`), where `Mathri.F64.fixDD` takes four in a row. A directed rounding of `h + l`, a little off `Y`, may
end an ulp and a bit from `Y`; not if `h + l` is first moved against the direction of the rounding by more than its
error, and by less than an ulp in all. With `D = h - RM(h + 2^-75·h)`, which is 0 where the mode rounds `h` toward zero and
minus an ulp of it where it rounds it away,

    3/8·D + 3·2^-57·h           `3/16·2^-53·|h|` to `9/16·2^-53·|h|`, upward in round-down, downward in round-up

has that sign in every directed mode. It is added to the low part before the polynomial is, on which it does not wait.
-/
module

public import Mathri.Log.F64.AnyMode.CrHL
public import Mathri.F64.Directed
import Mathri.Log.F64.AnyMode.CrErr
import Mathri.F64.ModeDD
import Mathri.F64.ModeFix
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics FloatLib.Floats.Formats.Flocq

set_option exponentiation.threshold 2000

/-- The words of `2^-75`, `3/8`, `3·2^-57`. -/
def wBiasG : Nat := 0x3b40000000000000
def wBiasQ : Nat := 0x3fd8000000000000
def wBiasC : Nat := 0x3c78000000000000

/-- The low part, moved. -/
noncomputable def biasLo (m : Mode) (s t a : Binary64) : Binary64 :=
  ExecFloat.Binary.fma
    (ExecFloat.Binary.sub (lcrH m s t) (ExecFloat.Binary.fma (lcrH m s t) (d64 wBiasG) (lcrH m s t) m) m) (d64 wBiasQ)
    (ExecFloat.Binary.add (lcrD m s t) (ExecFloat.Binary.fma (lcrH m s t) (d64 wBiasC) a m) m) m

/-- The end: `h + (v²·Q(v) + biasLo)`. -/
noncomputable def lcrBias (m : Mode) (P : LFWords) (v s t a : Binary64) : Binary64 :=
  ExecFloat.Binary.add (lcrH m s t)
    (ExecFloat.Binary.fma (ExecFloat.Binary.mul v v m) (lcrQ m P v (ExecFloat.Binary.mul v v m)) (biasLo m s t a) m) m

/-- The end on `[a, t, s, v]`. -/
def lcrBiasIR (P : LFWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  -- [h, a, t, s, v]
  (.note (.rem "A directed rounding of h + l ends within an ulp of the log if h + l is first moved against its") <|
   .note (.rem "direction by more than its error: by 3/8*D + 3*2^-57*h, D = 0 or an ulp of h, by the mode.") <|
   .let_ "D" (.sub64 (v# 0) (.fma64 (v# 0) (.f64 wBiasG) (v# 0)))
  -- [D, h, a, t, s, v]
  (.let_ "l0" (.fma64 (v# 0) (.f64 wBiasQ)
      (.add64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3)) (.fma64 (v# 1) (.f64 wBiasC) (v# 2))))
  -- [l0, D, h, a, t, s, v]
  (.let_ "v2" (.mul64 (v# 6) (v# 6))
  -- [v2, l0, D, h, a, t, s, v]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 7) (.f64 P.p5) (.f64 P.p4)) (.fma64 (v# 7) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 7) (.f64 P.p1) (.f64 P.p0)))
      (v# 1))
    (.add64 (v# 4) (v# 0))))))

theorem lcrBiasIR_evalM (P : LFWords) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (v s t a : Binary64) (ρ : Env Γ) :
    (lcrBiasIR P).evalM m pool (.cons a (.cons t (.cons s (.cons v ρ)))) = lcrBias m P v s t a := by
  simp only [lcrBiasIR, Exp.evalM, Env.get]
  rfl

/-! ## The direction -/

/-- `S` is on the side of `Y` from which the mode's rounding crosses it or stops short of it. -/
def Side (m : Mode) (S Y : ℝ) : Prop :=
  (m = .down → Y ≤ S) ∧ (m = .up → S ≤ Y) ∧ (m = .towardZero → (0 < Y → Y ≤ S) ∧ (Y < 0 → S ≤ Y))

private theorem err_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z

private theorem side_round {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {S Y : ℝ} (hY : Y ≠ 0)
    (h : Side m S Y) (hd : |S - Y| ≤ ulp Y) : |Model.roundAt fmt S m - Y| ≤ ulp Y := by
  obtain ⟨e1, e2⟩ := abs_le.1 (err_ulp m Y)
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have u0 : 0 ≤ ulp Y := (abs_nonneg _).trans hd
  have dn : Y ≤ S → Model.roundAt fmt S m ≤ S → |Model.roundAt fmt S m - Y| ≤ ulp Y := fun a b => by
    have := Model.roundAt_mono fmt a m
    rw [abs_le]; constructor <;> linarith only [this, b, e1, d2]
  have up : S ≤ Y → S ≤ Model.roundAt fmt S m → |Model.roundAt fmt S m - Y| ≤ ulp Y := fun a b => by
    have := Model.roundAt_mono fmt a m
    rw [abs_le]; constructor <;> linarith only [this, b, e2, d1]
  obtain ⟨h1, h2, h3⟩ := h
  rcases hm with rfl | rfl | rfl
  · exact dn (h1 rfl) (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) S).2.1
  · exact up (h2 rfl) (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) S).2.1
  · rcases lt_or_gt_of_ne hY with k | k
    · have := (h3 rfl).2 k
      exact up this ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) S).2 (this.trans k.le)).2.1
    · have := (h3 rfl).1 k
      exact dn this ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) S).1 (k.le.trans this)).2.1

/-- Two grid points are at least `2^-53` of the smaller apart. -/
private theorem grid_gap {h g : ℝ} (hh : OnGrid h) (hg : OnGrid g) (h0 : h ≠ 0) (hle : |h| ≤ |g|) (hne : g ≠ h) :
    |h| / 2 ^ 53 ≤ |g - h| := by
  obtain ⟨E, h1, h2⟩ := exists_binade h0
  obtain ⟨n, hn⟩ := exists_int_of_le hh E h1
  obtain ⟨k, hk⟩ := exists_int_of_le hg E (h1.trans hle)
  have hp := two_zpow_pos (E - 52)
  have k1 : (1 : ℝ) ≤ |((k - n : ℤ) : ℝ)| := by
    have : k - n ≠ 0 := by
      intro c; exact hne (by rw [hn, hk, show k = n by omega])
    exact_mod_cast Int.one_le_abs this
  have e : g - h = ((k - n : ℤ) : ℝ) * 2 ^ (E - 52) := by rw [hn, hk]; push_cast; ring
  rw [e, abs_mul, abs_of_pos hp, div_le_iff₀ (by positivity)]
  have e2 : (2 : ℝ) ^ (E + 1) = 2 ^ (E - 52) * 2 ^ 53 := by
    rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  rw [e2] at h2
  have := mul_le_mul_of_nonneg_right k1 (mul_pos hp (by positivity : (0 : ℝ) < 2 ^ 53)).le
  rw [mul_assoc]
  linarith only [h2, this]

/-- **The shift**: its sign and size. -/
private theorem shift {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h g : ℝ} (hh : OnGrid h)
    (h0 : 1 / 2 ^ 61 ≤ |h|) (hg : g = Model.roundAt fmt (h * (1 / 2 ^ 75) + h) m) :
    |h - g| ≤ |h| / 2 ^ 51 ∧
    |(h - g) * (3 / 8) + h * (3 / 2 ^ 57)| ≤ 73 / 128 / 2 ^ 53 * |h| ∧
      (m = .down → 3 / 16 / 2 ^ 53 * |h| ≤ (h - g) * (3 / 8) + h * (3 / 2 ^ 57)) ∧
      (m = .up → (h - g) * (3 / 8) + h * (3 / 2 ^ 57) ≤ -(3 / 16 / 2 ^ 53 * |h|)) ∧
      (m = .towardZero → (0 < h → 3 / 16 / 2 ^ 53 * |h| ≤ (h - g) * (3 / 8) + h * (3 / 2 ^ 57)) ∧
        (h < 0 → (h - g) * (3 / 8) + h * (3 / 2 ^ 57) ≤ -(3 / 16 / 2 ^ 53 * |h|))) := by
  have gg : OnGrid g := by rw [hg]; exact onGrid_roundAtM m _
  have hz : |h * (1 / 2 ^ 75) + h| = |h| * (1 + 1 / 2 ^ 75) := by
    rw [show h * (1 / 2 ^ 75) + h = h * (1 + 1 / 2 ^ 75) by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / 2 ^ 75)]
  have r := roundAtM_relErr m (z := h * (1 / 2 ^ 75) + h) (by
    rw [hz]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 61 := by
      rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (this.trans h0).trans (le_mul_of_one_le_right (abs_nonneg _) (by norm_num)))
  rw [← hg, show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num, hz] at r
  obtain ⟨r1, r2⟩ := abs_le.1 r
  norm_num at r1 r2
  have pos : 0 < |h| := lt_of_lt_of_le (by positivity) h0
  have mono : ∀ {a b : ℝ}, a ≤ b → Model.roundAt fmt a m ≤ Model.roundAt fmt b m := fun h => Model.roundAt_mono fmt h m
  have fix := roundAtM_of_onGrid m hh
  have dn : m = .down → g ≤ h * (1 / 2 ^ 75) + h := by
    rintro rfl; rw [hg]; exact (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) _).2.1
  have up : m = .up → h * (1 / 2 ^ 75) + h ≤ g := by
    rintro rfl; rw [hg]; exact (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) _).2.1
  have z1 : m = .towardZero → 0 ≤ h * (1 / 2 ^ 75) + h → g ≤ h * (1 / 2 ^ 75) + h := by
    rintro rfl k; rw [hg]; exact ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) _).1 k).2.1
  have z2 : m = .towardZero → h * (1 / 2 ^ 75) + h ≤ 0 → h * (1 / 2 ^ 75) + h ≤ g := by
    rintro rfl k; rw [hg]; exact ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) _).2 k).2.1
  have hne : h ≠ 0 := by intro c; rw [c, abs_zero] at pos; exact lt_irrefl _ pos
  rcases lt_or_gt_of_ne hne with hs | hs
  · rw [abs_of_neg hs] at r1 r2 pos ⊢
    have le : g ≤ h := by
      have := mono (show h * (1 / 2 ^ 75) + h ≤ h by linarith only [hs]); rwa [fix, ← hg] at this
    have far : g ≠ h → -h / 2 ^ 53 ≤ h - g := fun c => by
      have := grid_gap hh gg hne (by rw [abs_of_neg hs, abs_of_nonpos (le.trans hs.le)]; linarith only [le]) c
      rwa [abs_of_neg hs, abs_sub_comm, abs_of_nonneg (by linarith only [le])] at this
    -- rounded away
    have away : g ≤ h * (1 / 2 ^ 75) + h → 3 / 16 / 2 ^ 53 * -h ≤ (h - g) * (3 / 8) + h * (3 / 2 ^ 57) := fun k => by
      have := far (by rintro rfl; linarith only [k, hs])
      linarith only [this]
    have near : h * (1 / 2 ^ 75) + h ≤ g → (h - g) * (3 / 8) + h * (3 / 2 ^ 57) ≤ -(3 / 16 / 2 ^ 53 * -h) := fun k => by
      have e : g = h := by
        by_contra c
        have := far c
        linarith only [this, k, hs]
      rw [e]; linarith only [hs]
    refine ⟨?_, ?_, fun c => away (dn c), fun c => near (up c), fun c => ⟨fun d => absurd d hs.not_gt, fun _ => near (z2 c (by linarith only [hs]))⟩⟩
    · rw [abs_of_nonneg (by linarith only [le])]; linarith only [r1, hs]
    · rw [abs_le]; constructor <;> linarith only [le, r1, hs]
  · rw [abs_of_pos hs] at r1 r2 pos ⊢
    have le : h ≤ g := by
      have := mono (show h ≤ h * (1 / 2 ^ 75) + h by linarith only [hs]); rwa [fix, ← hg] at this
    have far : g ≠ h → h / 2 ^ 53 ≤ g - h := fun c => by
      have := grid_gap hh gg hne (by rw [abs_of_pos hs, abs_of_pos (hs.trans_le le)]; exact le) c
      rwa [abs_of_pos hs, abs_of_nonneg (by linarith only [le])] at this
    have away : h * (1 / 2 ^ 75) + h ≤ g → (h - g) * (3 / 8) + h * (3 / 2 ^ 57) ≤ -(3 / 16 / 2 ^ 53 * h) := fun k => by
      have := far (by rintro rfl; linarith only [k, hs])
      linarith only [this]
    have near : g ≤ h * (1 / 2 ^ 75) + h → 3 / 16 / 2 ^ 53 * h ≤ (h - g) * (3 / 8) + h * (3 / 2 ^ 57) := fun k => by
      have e : g = h := by
        by_contra c
        have := far c
        linarith only [this, k, hs]
      rw [e]; linarith only [hs]
    refine ⟨?_, ?_, fun c => near (dn c), fun c => away (up c), fun c => ⟨fun _ => near (z1 c (by linarith only [hs])), fun d => absurd d hs.not_gt⟩⟩
    · rw [abs_sub_comm, abs_of_nonneg (by linarith only [le])]; linarith only [r2, hs]
    · rw [abs_le]; constructor <;> linarith only [le, r2, hs]

/-! ## The end -/

private theorem small_rnd {z Z M : ℝ} (r : RndM z Z) (hM : 1 / 2 ^ 60 ≤ M) (hZ : |Z| ≤ M / 2 ^ 20) :
    |z - Z| ≤ M / 2 ^ 71 := by
  refine (show |z - Z| ≤ |Z| / 2 ^ 52 + 1 / 2 ^ 199 from r).trans ?_
  have : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 / 2 ^ 100 := by norm_num
  linarith only [hZ, hM, this]

/-- **The end is faithful** in the directed modes, where `v²` is small against the result. -/
theorem lcrBias_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {P : LFWords} {L : ℝ}
    {B φ cE p0 p1 p2 p3 p4 p5 : ℚ} (hP : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5)
    {v s t a : Binary64} {Y : ℝ} (F : LCRFront L v s t a Y)
    (hW : (104 / 10 * (B : ℝ) + φ) * (val v * val v) ≤ |val s + val t| / 10) :
    Fin64 (lcrBias m P v s t a) ∧ |val (lcrBias m P v s t a) - Y| ≤ ulp Y := by
  obtain ⟨⟨hB0, hB1⟩, ⟨fh, rh⟩, ⟨fe, re⟩, ⟨fv2, rv2⟩, ⟨fq, hq⟩, Q, hqQ, hG⟩ := lcrPre_spec m hP F
  have hφ : 0 ≤ (φ : ℝ) := by
    have hb := hP.bnd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact_mod_cast hb.1.1.1.1.1.1.1.1.1.2
  obtain ⟨gg, wg⟩ := of_decodes (w := wBiasG) (q := 1 / 2 ^ 75) (by decide +kernel)
  obtain ⟨gq, wq⟩ := of_decodes (w := wBiasQ) (q := 3 / 8) (by decide +kernel)
  obtain ⟨gc, wc⟩ := of_decodes (w := wBiasC) (q := 3 / 2 ^ 57) (by decide +kernel)
  have hM0 := F.hM0
  have ha := F.ha
  have W0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans ((add_le_add F.hsb F.htb).trans (by norm_num))
  obtain ⟨c1, c2⟩ := lf_sumM (M := |val s + val t|) (l0 := val (lcrD m s t) + val a)
    (l := val (ExecFloat.Binary.mul v v m) * val (lcrQ m P v (ExecFloat.Binary.mul v v m)) + (val (lcrD m s t) + val a))
    hB0 hB1 W0 rfl hM0 rv2 hqQ hq hG rh re ha F.hY (by rw [RndM, sub_self, abs_zero]; positivity)
    (by rw [RndM, sub_self, abs_zero]; positivity)
  have rh' : |val (lcrH m s t) - (val s + val t)| ≤ |val s + val t| / 2 ^ 51 := by
    refine (show _ ≤ |val s + val t| / 2 ^ 52 + 1 / 2 ^ 199 from rh).trans ?_
    have : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 / 2 ^ 52 := by norm_num
    linarith only [hM0, this]
  have re' : |val (lcrD m s t)| ≤ |val s + val t| / 2 ^ 50 := by
    have h1 : |val s + val t - val (lcrH m s t)| ≤ |val s + val t| / 2 ^ 51 := by rw [abs_sub_comm]; exact rh'
    have := (re.abs_le h1).2
    have k : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 / 2 ^ 60 := by norm_num
    linarith only [hM0, this, k]
  unfold lcrBias biasLo
  set h := lcrH m s t
  set e := lcrD m s t
  set v2 := ExecFloat.Binary.mul v v m
  set q := lcrQ m P v v2
  set M := |val s + val t| with hM
  set W := val v * val v
  have BW : 0 ≤ (B : ℝ) * W := mul_nonneg hB0 W0
  have φW : 0 ≤ (φ : ℝ) * W := mul_nonneg hφ W0
  -- `h`
  have h1 := abs_sub_abs_le_abs_sub (val s + val t) (val h)
  rw [abs_sub_comm, ← hM] at h1
  have h2 := abs_sub_abs_le_abs_sub (val h) (val s + val t)
  rw [← hM] at h2
  have hh1 : 99 / 100 * M ≤ |val h| := by linarith only [h1, rh', hM0]
  have hh2 : |val h| ≤ 101 / 100 * M := by linarith only [h2, rh', hM0]
  have ahm : |val h * (1 / 2 ^ 75)| = |val h| / 2 ^ 75 := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 75)]; ring
  have ahc : |val h * (3 / 2 ^ 57)| = |val h| * (3 / 2 ^ 57) := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / 2 ^ 57)]
  have wg' : val (d64 wBiasG) = 1 / 2 ^ 75 := wg.trans (by push_cast; norm_num)
  have wq' : val (d64 wBiasQ) = 3 / 8 := wq.trans (by push_cast; norm_num)
  have wc' : val (d64 wBiasC) = 3 / 2 ^ 57 := wc.trans (by push_cast; norm_num)
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 13 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fg, vg⟩ := fmaM_val m fh gg fh (big (by
    rw [wg']; refine (abs_add_le _ _).trans ?_
    rw [ahm]; linarith only [hh2, hst]))
  rw [wg'] at vg
  set g := ExecFloat.Binary.fma h (d64 wBiasG) h m
  obtain ⟨t0, t1, t2, t3, t4⟩ := shift hm (onGrid_val fh) (le_trans (by linarith only [hM0]) hh1) vg
  -- the moved low part
  obtain ⟨fD, rD⟩ : Fin64 (ExecFloat.Binary.sub h g m) ∧ RndM (val (ExecFloat.Binary.sub h g m)) (val h - val g) := by
    obtain ⟨f, w⟩ := subM_spec m fh fg (big (t0.trans (by linarith only [hh2, hst])))
    exact ⟨f, by rw [w]; exact lcr_rnd m _⟩
  have dD := small_rnd rD hM0 (t0.trans (by linarith only [hh2, hM0]))
  set D := ExecFloat.Binary.sub h g m
  have bD : |val D| ≤ M / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (val D) (val h - val g); linarith only [this, dD, t0, hh2, hM0]
  have b1 : |val h * val (d64 wBiasC) + val a| ≤ M / 2 ^ 21 := by
    rw [wc']; refine (abs_add_le _ _).trans ?_
    rw [ahc]; linarith only [hh2, ha, hM0]
  obtain ⟨f1, r1⟩ : Fin64 (ExecFloat.Binary.fma h (d64 wBiasC) a m) ∧
      RndM (val (ExecFloat.Binary.fma h (d64 wBiasC) a m)) (val h * val (d64 wBiasC) + val a) := by
    obtain ⟨f, w⟩ := fmaM_val m fh gc F.fa (big (b1.trans (by linarith only [hst])))
    exact ⟨f, by rw [w]; exact lcr_rnd m _⟩
  have d1 := small_rnd r1 hM0 (b1.trans (by linarith only [hM0]))
  set a1 := ExecFloat.Binary.fma h (d64 wBiasC) a m
  have b2 : |val e + val a1| ≤ M / 2 ^ 20 := by
    have k1 := abs_add_le (val e) (val a1)
    have k2 := abs_sub_abs_le_abs_sub (val a1) (val h * val (d64 wBiasC) + val a)
    linarith only [k1, k2, d1, b1, re', hM0]
  obtain ⟨f2, r2⟩ := lcr_add m fe f1 (b2.trans (by linarith only [hst]))
  have d2 := small_rnd r2 hM0 b2
  have b2' : |val e + val a1| ≤ M / 2 ^ 21 + M / 2 ^ 49 := by
    have k1 := abs_add_le (val e) (val a1)
    have k2 := abs_sub_abs_le_abs_sub (val a1) (val h * val (d64 wBiasC) + val a)
    linarith only [k1, k2, d1, b1, re', hM0]
  set e2 := ExecFloat.Binary.add e a1 m
  have b3 : |val D * val (d64 wBiasQ) + val e2| ≤ M / 2 ^ 20 := by
    have k1 := abs_add_le (val D * val (d64 wBiasQ)) (val e2)
    have k2 := abs_sub_abs_le_abs_sub (val e2) (val e + val a1)
    rw [abs_mul, wq', abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)] at k1
    rw [wq']
    linarith only [k1, k2, d2, b2', bD, hM0]
  obtain ⟨f3, r3⟩ : Fin64 (ExecFloat.Binary.fma D (d64 wBiasQ) e2 m) ∧
      RndM (val (ExecFloat.Binary.fma D (d64 wBiasQ) e2 m)) (val D * val (d64 wBiasQ) + val e2) := by
    obtain ⟨f, w⟩ := fmaM_val m fD gq f2 (big (b3.trans (by linarith only [hst])))
    exact ⟨f, by rw [w]; exact lcr_rnd m _⟩
  have d3 := small_rnd r3 hM0 b3
  set l0 := ExecFloat.Binary.fma D (d64 wBiasQ) e2 m
  have bl0 : |val l0| ≤ M / 2 ^ 19 := by
    have := abs_sub_abs_le_abs_sub (val l0) (val D * val (d64 wBiasQ) + val e2); linarith only [this, d3, b3, hM0]
  -- `l`
  have k0 : |val v2 * val q| ≤ 103 / 100 * B * W + M / 2 ^ 19 := by
    have k1 := abs_sub_abs_le_abs_sub (val v2 * val q) (-(val e + val a))
    rw [abs_neg, sub_neg_eq_add] at k1
    have k2 := abs_add_le (val e) (val a)
    linarith only [k1, k2, c2, re', ha, hM0]
  have bl : |val v2 * val q + val l0| ≤ 103 / 100 * B * W + M / 2 ^ 18 := by
    have := abs_add_le (val v2 * val q) (val l0); linarith only [this, k0, bl0]
  have sm : 103 / 100 * B * W ≤ M / 100 := by linarith only [hW, φW, BW]
  obtain ⟨f4, r4⟩ : Fin64 (ExecFloat.Binary.fma v2 q l0 m) ∧
      RndM (val (ExecFloat.Binary.fma v2 q l0 m)) (val v2 * val q + val l0) := by
    obtain ⟨f, w⟩ := fmaM_val m fv2 fq f3 (big (bl.trans (by linarith only [hst, sm])))
    exact ⟨f, by rw [w]; exact lcr_rnd m _⟩
  have d4 : |val (ExecFloat.Binary.fma v2 q l0 m) - (val v2 * val q + val l0)| ≤ 103 / 100 * B * W / 2 ^ 52 + M / 2 ^ 69 := by
    refine (show _ ≤ |val v2 * val q + val l0| / 2 ^ 52 + 1 / 2 ^ 199 from r4).trans ?_
    have : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 / 2 ^ 100 := by norm_num
    linarith only [bl, hM0, this]
  set l := ExecFloat.Binary.fma v2 q l0 m
  -- the sum: `Y`, the shift and an error below its size
  set δ := (val h - val g) * (3 / 8) + val h * (3 / 2 ^ 57) with hδ
  have hr : |val h + val l - Y - δ| ≤ 12 / 100 / 2 ^ 53 * |val h| := by
    have x1 : |val D * (3 / 8) - (val h - val g) * (3 / 8)| ≤ M / 2 ^ 71 := by
      rw [← sub_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]; linarith only [dD, hM0]
    rw [wq'] at d3
    rw [wc'] at d1
    have e : val h + val l - Y - δ = (val l - (val v2 * val q + val l0)) + (val l0 - (val D * (3 / 8) + val e2)) +
        (val e2 - (val e + val a1)) + (val a1 - (val h * (3 / 2 ^ 57) + val a)) +
        (val D * (3 / 8) - (val h - val g) * (3 / 8)) + (val h + (val v2 * val q + (val e + val a)) - Y) := by
      rw [hδ]; ring
    obtain ⟨p1, p2⟩ := abs_le.1 d4
    obtain ⟨q1, q2⟩ := abs_le.1 d3
    obtain ⟨s1, s2⟩ := abs_le.1 d2
    obtain ⟨u1, u2⟩ := abs_le.1 d1
    obtain ⟨w1, w2⟩ := abs_le.1 x1
    obtain ⟨y1, y2⟩ := abs_le.1 c1
    rw [e, abs_le]
    constructor <;> linarith only [p1, p2, q1, q2, s1, s2, u1, u2, w1, w2, y1, y2, hW, hh1, hM0, BW, φW]
  have hhY : |val h - Y| ≤ |val h| / 50 := by
    have k1 := abs_sub_abs_le_abs_sub (val h - Y) (-(val v2 * val q + (val e + val a)))
    rw [abs_neg, show val h - Y - -(val v2 * val q + (val e + val a)) = val h + (val v2 * val q + (val e + val a)) - Y by ring] at k1
    linarith only [k1, c1, c2, sm, hW, hh1, hM0, BW, φW]
  have hp : 0 < |val h| := lt_of_lt_of_le (by linarith only [hM0, show (0 : ℝ) < 1 / 2 ^ 60 by positivity]) hh1
  have aY : 98 / 100 * |val h| ≤ |Y| := by
    have := abs_sub_abs_le_abs_sub (val h) Y; linarith only [this, hhY]
  have Yne : Y ≠ 0 := by intro c; rw [c, abs_zero] at aY; linarith only [aY, hp]
  obtain ⟨z1, z2⟩ := abs_le.1 hr
  obtain ⟨o1, o2⟩ := abs_le.1 hhY
  have hS : |val h + val l| ≤ 2 ^ 13 := by
    have k1 := abs_sub_abs_le_abs_sub (val h + val l) (Y + δ)
    have k2 := abs_add_le Y δ
    have k3 := abs_sub_abs_le_abs_sub Y (val h)
    rw [abs_sub_comm] at k3
    rw [show val h + val l - (Y + δ) = val h + val l - Y - δ by ring] at k1
    linarith only [k1, k2, k3, hr, t1, hhY, hh2, hst]
  obtain ⟨f5, v5⟩ := addM_spec m fh f4 (big hS)
  refine ⟨f5, ?_⟩
  rw [v5]
  refine side_round hm Yne ⟨fun c => ?_, fun c => ?_, fun c => ⟨fun p => ?_, fun p => ?_⟩⟩ ?_
  · linarith only [t2 c, z1, hp]
  · linarith only [t3 c, z2, hp]
  · have k : 0 < val h := by
      by_contra k
      rw [abs_of_nonpos (not_lt.1 k)] at o1 o2 hp
      linarith only [o1, p, hp]
    linarith only [(t4 c).1 k, z1, hp]
  · have k : val h < 0 := by
      by_contra k
      rw [abs_of_nonneg (not_lt.1 k)] at o1 o2 hp
      linarith only [o2, p, hp]
    linarith only [(t4 c).2 k, z2, hp]
  · have hu := ulp_ge Y
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    have k := abs_add_le (val h + val l - Y - δ) δ
    rw [sub_add_cancel] at k
    linarith only [k, hr, t1, hu, aY, hp]

end Mathri.Log
