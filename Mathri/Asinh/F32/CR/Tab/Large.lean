/-
`arsinh` and `arcosh` from 8 up by one kernel (docs/asinhf.md), in any rounding mode: with `X = |x|` in binary64,

    t = ±1/X²,  k = log 2 + t·P(t)        arsinh, arcosh X = log X + log 2 + C(t), `LargeReal.lean`
    r = (T(X) + k) + p(X)                  the kernel `LK` of the binary32 logarithms at X

so that `r ≤ f(x) ≤ r + 2^-38` (`lg_spec`). Both ends are rounded, as for the logarithms.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Diff
public import Mathri.Log.F32.CR.LK.Data
public import Mathri.Asinh.F32.CR.Tab.LargeReal
import Mathri.F64.ModeDiv
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Log.F32.CR.LK.OnePlus
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (Words OK lkTM lkPM lkHiM lkHiM_spec tabAt rowIx sigF wBr rnd_le)

/-- `1/4, -3/32, 5/96, -35/1024, 63/2560, -77/4096` and `log 2`, rounded to nearest. -/
def wC1 : Nat := 0x3fd0000000000000
def wC2 : Nat := 0xbfb8000000000000
def wC3 : Nat := 0x3faaaaaaaaaaaaab
def wC4 : Nat := 0xbfa1800000000000
def wC5 : Nat := 0x3f99333333333333
def wC6 : Nat := 0xbf93400000000000
def wLn2 : Nat := 0x3fe62e42fefa39ef
def wMone : Nat := 0xbff0000000000000

section
variable (m : Mode)

/-- `±1/X²`. -/
def tauM (neg : Bool) (X : Binary64) : Binary64 :=
  div64M m (f64w (if neg then wMone else wOne64)) (mul64M m X X)

/-- `log 2 + t·P(t)`, by Estrin's scheme. -/
def corrM (t : Binary64) : Binary64 :=
  let t2 := mul64M m t t
  fma64M m t (fma64M m t2 (fma64M m t2 (fma64M m t (f64w wC6) (f64w wC5)) (fma64M m t (f64w wC4) (f64w wC3)))
    (fma64M m t (f64w wC2) (f64w wC1))) (f64w wLn2)

/-- `log X` and a correction `k`. -/
def lgK (W : Words) (k X : Binary64) : Binary64 :=
  add64M m (add64M m (lkTM m W (bits64 X)) k) (lkPM m W (dfW m W (bits64 X)))

/-- The kernel. -/
def lgM (W : Words) (neg : Bool) (X : Binary64) : Binary64 := lgK m W (corrM m (tauM m neg X)) X

/-- The kernel from `2^22` up, where the correction is `log 2`. -/
def lhM (W : Words) (X : Binary64) : Binary64 := lgK m W (f64w wLn2) X

end

/-- One fused step on `|t| ≤ 1/32`: `a·t + c` of an `a` near `A` and a `c` near `C`. -/
private theorem step (m : Mode) {t a c : Binary64} {A C e e' : ℝ} (ft : Fin64 t) (fa : Fin64 a) (fc : Fin64 c)
    (ht : |val t| ≤ 1 / 32) (hA : |A| ≤ 1) (hC : |C| ≤ 1) (ha : |val a - A| ≤ e)
    (hc : |val c - C| ≤ e') (he : e ≤ 1) (he' : e' ≤ 1) :
    Fin64 (fma64M m t a c) ∧
      |val (fma64M m t a c) - (val t * A + C)| ≤ e / 32 + e' + 1 / 2 ^ 50 := by
  have a1 : |val a| ≤ 2 := (abs_le_of_sub ha).trans (by linarith only [hA, he])
  have c1 : |val c| ≤ 2 := (abs_le_of_sub hc).trans (by linarith only [hC, he'])
  obtain ⟨f, r, -⟩ := rm_fma m ft fa fc ht a1 c1 (by norm_num)
  have hz : |val t * val a + val c| ≤ 3 :=
    ((abs_add_le _ _).trans (add_le_add (pm ht a1) c1)).trans (by norm_num)
  have r' := rnd_le r hz
  refine ⟨f, ?_⟩
  have e1 := pm ht ha
  have e2 : val (fma64M m t a c) - (val t * A + C) = (val (fma64M m t a c) - (val t * val a + val c)) +
      (val t * (val a - A) + (val c - C)) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ((add_le_add r' ((abs_add_le _ _).trans (add_le_add e1 hc))).trans ?_)
  linarith only [show (3 : ℝ) / 2 ^ 52 + 1 / 2 ^ 190 ≤ 1 / 2 ^ 50 by norm_num]

private theorem c_near {w : Nat} {q : ℚ} (q' : ℝ) (h : decodes w q = true)
    (h' : |((q : ℚ) : ℝ) - q'| ≤ 1 / 2 ^ 51) :
    Fin64 (f64w w) ∧ |val (f64w w) - q'| ≤ 1 / 2 ^ 51 := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [v]; exact h'⟩

private theorem ln2_word : Fin64 (f64w wLn2) ∧ |val (f64w wLn2) - Real.log 2| ≤ 1 / 2 ^ 51 := by
  refine c_near (q := 6243314768165359 / 9007199254740992) _ (by decide +kernel) ?_
  obtain ⟨a, b⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at a
  unfold Mathri.Real.ln2Hi at b
  push_cast at a b ⊢
  rw [abs_le]; constructor <;> linarith only [a, b]

/-- The linear factors are below 1. -/
private theorem lin_le {t a b : ℝ} (ht : |t| ≤ 1 / 32) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    |t * a + b| ≤ 3 / 4 :=
  ((abs_add_le _ _).trans (add_le_add (pm ht ha) hb)).trans (by norm_num)

/-- **The correction**, for `|t| ≤ 1/32`. -/
theorem corrM_spec (m : Mode) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 32) :
    Fin64 (corrM m t) ∧ |val (corrM m t) - (Real.log 2 + corrP (val t))| ≤ 1 / 2 ^ 47 := by
  obtain ⟨f1, e1⟩ := c_near (w := wC1) (q := 1 / 4) (1 / 4) (by decide +kernel) (by norm_num)
  obtain ⟨f2, e2⟩ := c_near (w := wC2) (q := -3 / 32) (-3 / 32) (by decide +kernel) (by norm_num)
  obtain ⟨f3, e3⟩ := c_near (w := wC3) (q := 7505999378950827 / 144115188075855872) (5 / 96)
    (by decide +kernel) (by norm_num [abs_le])
  obtain ⟨f4, e4⟩ := c_near (w := wC4) (q := -35 / 1024) (-35 / 1024) (by decide +kernel) (by norm_num)
  obtain ⟨f5, e5⟩ := c_near (w := wC5) (q := 7093169413108531 / 288230376151711744) (63 / 2560)
    (by decide +kernel) (by norm_num [abs_le])
  obtain ⟨f6, e6⟩ := c_near (w := wC6) (q := -77 / 4096) (-77 / 4096) (by decide +kernel) (by norm_num)
  obtain ⟨fl, el⟩ := ln2_word
  have k1 : (1 : ℝ) / 2 ^ 51 ≤ 1 := by norm_num
  have ln1 : |Real.log 2| ≤ 1 := by
    obtain ⟨a, b⟩ := Mathri.Real.log_bounds (show (0 : ℝ) < 2 by norm_num)
    rw [abs_le]; constructor <;> linarith only [a, b]
  -- `t²`
  obtain ⟨g, r, -⟩ := rm_mul m ft ft ht ht (by norm_num)
  have r' := rnd_le r (pm ht ht)
  set T := val t
  set t2 := mul64M m t t with ht2
  change |val t2 - T * T| ≤ _ at r'
  have r2 : |val t2 - T * T| ≤ 1 / 2 ^ 60 := r'.trans (by norm_num)
  have b2 : |val t2| ≤ 1 / 32 := (abs_le_of_sub r2).trans (by
    have := pm ht ht; linarith only [this, show (1 : ℝ) / 32 * (1 / 32) + 1 / 2 ^ 60 ≤ 1 / 32 by norm_num])
  have A3 : |T * (-77 / 4096) + 63 / 2560| ≤ 3 / 4 := lin_le ht (by norm_num [abs_le]) (by norm_num [abs_le])
  have A2 : |T * (-35 / 1024) + 5 / 96| ≤ 3 / 4 := lin_le ht (by norm_num [abs_le]) (by norm_num [abs_le])
  have A1 : |T * (-3 / 32) + 1 / 4| ≤ 3 / 4 := lin_le ht (by norm_num [abs_le]) (by norm_num [abs_le])
  obtain ⟨g3, s3⟩ := step m ft f6 f5 ht (by norm_num [abs_le]) (by norm_num [abs_le]) e6 e5 k1 k1
  obtain ⟨g2, s2⟩ := step m ft f4 f3 ht (by norm_num [abs_le]) (by norm_num [abs_le]) e4 e3 k1 k1
  obtain ⟨g1, s1⟩ := step m ft f2 f1 ht (by norm_num [abs_le]) (by norm_num [abs_le]) e2 e1 k1 k1
  obtain ⟨g4, s4⟩ := step m g g3 g2 b2 (A3.trans (by norm_num)) (A2.trans (by norm_num)) s3 s2
    (by norm_num) (by norm_num)
  have A4 : |val t2 * (T * (-77 / 4096) + 63 / 2560) + (T * (-35 / 1024) + 5 / 96)| ≤ 1 :=
    ((abs_add_le _ _).trans (add_le_add (pm b2 A3) A2)).trans (by norm_num)
  obtain ⟨g5, s5⟩ := step m g g4 g1 b2 A4 (A1.trans (by norm_num)) s4 s1 (by norm_num) (by norm_num)
  have A5 : |val t2 * (val t2 * (T * (-77 / 4096) + 63 / 2560) + (T * (-35 / 1024) + 5 / 96)) +
      (T * (-3 / 32) + 1 / 4)| ≤ 1 :=
    ((abs_add_le _ _).trans (add_le_add (pm b2 A4) A1)).trans (by norm_num)
  obtain ⟨g6, s6⟩ := step m ft g5 fl ht A5 ln1 s5 el (by norm_num) k1
  refine ⟨g6, ?_⟩
  -- `t2` for `t²` in the exact polynomial
  have q : Real.log 2 + corrP T - (T * (val t2 * (val t2 * (T * (-77 / 4096) + 63 / 2560) +
      (T * (-35 / 1024) + 5 / 96)) + (T * (-3 / 32) + 1 / 4)) + Real.log 2) =
      -(T * ((val t2 - T * T) * ((val t2 * (T * (-77 / 4096) + 63 / 2560) + (T * (-35 / 1024) + 5 / 96)) +
        T * T * (T * (-77 / 4096) + 63 / 2560)))) := by
    unfold corrP; ring
  have q' : |T * ((val t2 - T * T) * ((val t2 * (T * (-77 / 4096) + 63 / 2560) + (T * (-35 / 1024) + 5 / 96)) +
        T * T * (T * (-77 / 4096) + 63 / 2560)))| ≤ 1 / 2 ^ 60 := by
    have := pm ht (pm r2 ((abs_add_le _ _).trans (add_le_add A4 (pm (pm ht ht) A3))))
    exact this.trans (by norm_num)
  rw [← abs_neg, ← q, abs_sub_comm] at q'
  change |val (corrM m t) - _| ≤ _ at s6
  refine (abs_sub_le _ _ _).trans ((add_le_add s6 q').trans ?_)
  norm_num

/-- `±1/X²`, for `8 ≤ X < 2^128` with a square in binary64. -/
theorem tauM_spec (m : Mode) (neg : Bool) {x : Binary32} {X : Binary64} (fX : Fin64 X)
    (hx : F32.Fin32 x) (hX : val X = F32.val x) (h8 : 8 ≤ val X) :
    Fin64 (tauM m neg X) ∧ |val (tauM m neg X)| ≤ 1 / 32 ∧
      |val (tauM m neg X) - (if neg then -(1 / (val X * val X)) else 1 / (val X * val X))| ≤ 1 / 2 ^ 57 := by
  have hlt := F32.abs_val_lt x hx
  rw [← hX] at hlt
  have p0 : 0 < val X := by linarith only [h8]
  have hsq : 64 ≤ val X * val X := by
    have := mul_le_mul h8 h8 (by norm_num) p0.le; linarith only [this]
  -- the square is exact
  obtain ⟨fs, vs⟩ : Fin64 (mul64M m X X) ∧ val (mul64M m X X) = val X * val X := by
    refine mulM_exact m fX fX ?_ ?_
    · have h1 : |val X| ≤ 2 ^ (128 : ℤ) := hlt.le
      refine (pm h1 h1).trans ?_
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · obtain ⟨M, e, hMe, hM, he⟩ := F32.onGrid_val hx
      rw [hX, hMe]
      refine ⟨M * M, e + e, ?_, ?_, by omega⟩
      · push_cast; rw [zpow_add₀ (by norm_num)]; ring
      · rw [abs_mul]
        calc |M| * |M| ≤ (2 ^ 24) * (2 ^ 24) :=
              mul_le_mul (by omega) (by omega) (abs_nonneg _) (by norm_num)
          _ < 2 ^ 53 := by norm_num
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wMone) (q := -1) (by decide +kernel)
  have hn : Fin64 (f64w (if neg then wMone else wOne64)) ∧
      val (f64w (if neg then wMone else wOne64)) = if neg then -1 else 1 := by
    cases neg
    · simp only [Bool.false_eq_true, ite_false]; exact ⟨f1, by rw [v1]; norm_num⟩
    · simp only [ite_true]; exact ⟨f2, by rw [v2]; norm_num⟩
  have hz : val (f64w (if neg then wMone else wOne64)) / val (mul64M m X X) =
      if neg then -(1 / (val X * val X)) else 1 / (val X * val X) := by
    rw [hn.2, vs]; cases neg
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true]; ring
  have hi : 1 / (val X * val X) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hsq
  have hi0 : 0 < 1 / (val X * val X) := by positivity
  have hb : |if neg then -(1 / (val X * val X)) else 1 / (val X * val X)| ≤ 1 / 64 := by
    cases neg
    · simp only [Bool.false_eq_true, ite_false]; rw [abs_of_pos hi0]; exact hi
    · simp only [ite_true]; rw [abs_neg, abs_of_pos hi0]; exact hi
  obtain ⟨f, e⟩ := divM_err m hn.1 fs (by rw [vs]; exact (by positivity : 0 < val X * val X).ne') (by
    rw [hz]; refine hb.trans ?_
    have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [zpow_zero] at this; exact (by norm_num : (1 : ℝ) / 64 ≤ 1).trans this)
  rw [hz] at e
  have e' := (rnd_le e hb).trans (show (1 : ℝ) / 64 / 2 ^ 52 + 1 / 2 ^ 190 ≤ 1 / 2 ^ 57 by norm_num)
  exact ⟨f, (abs_le_of_sub e').trans (by linarith only [hb, show (1 : ℝ) / 64 + 1 / 2 ^ 57 ≤ 1 / 32 by norm_num]), e'⟩

/-- The polynomial does not stretch. -/
private theorem corrP_lip {a b : ℝ} (ha : |a| ≤ 1 / 32) (hb : |b| ≤ 1 / 32) :
    |corrP a - corrP b| ≤ |a - b| := by
  have e : corrP a - corrP b = (a - b) * (1 / 4 - 3 / 32 * (a + b) + 5 / 96 * (a * a + a * b + b * b) -
      35 / 1024 * (a * (a * a + a * b + b * b) + b * (b * b)) +
      63 / 2560 * (a * (a * (a * a + a * b + b * b) + b * (b * b)) + b * (b * (b * b))) -
      77 / 4096 * (a * (a * (a * (a * a + a * b + b * b) + b * (b * b)) + b * (b * (b * b))) +
        b * (b * (b * (b * b))))) := by unfold corrP; ring
  rw [e, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have q2 : |a * a + a * b + b * b| ≤ 3 / 1024 :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (pm ha ha) (pm ha hb)))
      (pm hb hb))).trans (by norm_num)
  have b2 := pm hb hb
  have q3 := (abs_add_le _ _).trans (add_le_add (pm ha q2) (pm hb b2))
  have q4 := (abs_add_le _ _).trans (add_le_add (pm ha q3) (pm hb (pm hb b2)))
  have q5 := (abs_add_le _ _).trans (add_le_add (pm ha q4) (pm hb (pm hb (pm hb b2))))
  rw [abs_le] at ha hb q2 q3 q4 q5 ⊢
  norm_num at q3 q4 q5
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2]

private theorem ln1 : |Real.log 2| ≤ 1 := by
  obtain ⟨a, b⟩ := Mathri.Real.log_bounds (show (0 : ℝ) < 2 by norm_num)
  rw [abs_le]; constructor <;> linarith only [a, b]

/-- **`log X` with a correction** `k` near `K`: `r ≤ log X + K ≤ r + 2^-38`, with room for a rounding. -/
theorem lgK_spec (m : Mode) {W : Words} (h : OK 1 W) {x : Binary32} {k X : Binary64} {K : ℝ}
    (fX : Fin64 X) (hx : F32.Fin32 x) (hX : val X = F32.val x) (h8 : 8 ≤ val X) (fk : Fin64 k)
    (hk : |val k - K| ≤ 1 / 2 ^ 43) (hK : |K| ≤ 3 / 2) :
    Fin64 (lgK m W k X) ∧ |val (lgK m W k X)| ≤ 180 ∧
      val (lgK m W k X) + 1 / 2 ^ 42 ≤ Real.log (val X) + K ∧
      Real.log (val X) + K ≤ val (lgK m W k X) + 1 / 2 ^ 38 - 1 / 2 ^ 42 := by
  have hlt := F32.abs_val_lt x hx
  rw [← hX] at hlt
  have h2 : val X < (2 : ℝ) ^ (129 : ℤ) :=
    ((le_abs_self _).trans_lt hlt).trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val X := by
    have : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans ((by norm_num : (2 : ℝ) ^ (3 : ℤ) = 8).le.trans h8)
  obtain ⟨fT, bT, fp, bp, e⟩ := lk_parts m h fX h1 h2
  have bc : |val k| ≤ 2 := (abs_le_of_sub hk).trans (by
    linarith only [hK, show (1 : ℝ) / 2 ^ 43 ≤ 1 / 2 by norm_num])
  obtain ⟨f1, r1, -⟩ := rm_add m fT fk bT bc (by norm_num)
  have z1 := (abs_add_le _ _).trans (add_le_add bT bc)
  have r1' : |val (add64M m (lkTM m W (bits64 X)) k) - (val (lkTM m W (bits64 X)) + val k)| ≤ 4 / 10 ^ 14 :=
    (rnd_le r1 z1).trans (by norm_num)
  have b1 : |val (add64M m (lkTM m W (bits64 X)) k)| ≤ 173 :=
    (abs_le_of_sub r1').trans (by linarith only [z1])
  obtain ⟨f2, r2, -⟩ := rm_add m f1 fp b1 bp (by norm_num)
  have z2 := (abs_add_le _ _).trans (add_le_add b1 bp)
  have r2' : |val (lgK m W k X) - (val (add64M m (lkTM m W (bits64 X)) k) +
      val (lkPM m W (dfW m W (bits64 X))))| ≤ 4 / 10 ^ 14 := (rnd_le r2 z2).trans (by norm_num)
  refine ⟨f2, (abs_le_of_sub r2').trans (by linarith only [z2]), ?_, ?_⟩ <;>
  · rw [one_mul] at e
    rw [abs_le] at e hk r1' r2'
    linarith only [e.1, e.2, hk.1, hk.2, r1'.1, r1'.2, r2'.1, r2'.2,
      show (131 : ℝ) / 10 ^ 14 + 1 / 2 ^ 43 + 2 * (4 / 10 ^ 14) + 1 / 2 ^ 42 ≤ 1 / 2 ^ 39 by norm_num,
      show (1 : ℝ) / 2 ^ 38 = 2 * (1 / 2 ^ 39) by norm_num]

/-- **The two ends** `r` and `r + 2^-38`. -/
theorem lgK_ends (m : Mode) {W : Words} (h : OK 1 W) {x : Binary32} {k X : Binary64} {K g : ℝ}
    (fX : Fin64 X) (hx : F32.Fin32 x) (hX : val X = F32.val x) (h8 : 8 ≤ val X) (fk : Fin64 k)
    (hk : |val k - K| ≤ 1 / 2 ^ 43) (hK : |K| ≤ 3 / 2) (hg : g = Real.log (val X) + K) (hg1 : 1 ≤ g) :
    Fin64 (lgK m W k X) ∧ Fin64 (lkHiM m (lgK m W k X)) ∧ val (lgK m W k X) ≤ g ∧
      g ≤ val (lkHiM m (lgK m W k X)) ∧ 1 / 2 ≤ val (lgK m W k X) ∧
      val (lkHiM m (lgK m W k X)) ≤ 200 := by
  obtain ⟨f, b, lo, hi⟩ := lgK_spec m h fX hx hX h8 fk hk hK
  rw [← hg] at lo hi
  obtain ⟨fh, eh⟩ := lkHiM_spec m f b
  obtain ⟨e1, e2⟩ := abs_le.1 eh
  obtain ⟨b1, b2⟩ := abs_le.1 b
  have k' : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 42 := by norm_num
  have k0 : (0 : ℝ) < 1 / 2 ^ 42 := by norm_num
  have k2 : (1 : ℝ) / 2 ^ 38 ≤ 1 / 2 := by norm_num
  exact ⟨f, fh, by linarith only [lo, k0], by linarith only [hi, e1, k'], by linarith only [hi, hg1, k2, k0],
    by linarith only [e2, b2, k2, k', show (1 : ℝ) / 2 ^ 42 ≤ 1 by norm_num]⟩

/-- The ends of `lgM`. -/
theorem lg_ends (m : Mode) {W : Words} (h : OK 1 W) (neg : Bool) {x : Binary32} {X : Binary64}
    (fX : Fin64 X) (hx : F32.Fin32 x) (hX : val X = F32.val x) (h8 : 8 ≤ val X) {g : ℝ}
    (hg : g = Real.log (val X) + (Real.log 2 +
      corrR (if neg then -(1 / (val X * val X)) else 1 / (val X * val X)))) (hg1 : 1 ≤ g) :
    Fin64 (lgM m W neg X) ∧ Fin64 (lkHiM m (lgM m W neg X)) ∧ val (lgM m W neg X) ≤ g ∧
      g ≤ val (lkHiM m (lgM m W neg X)) ∧ 1 / 2 ≤ val (lgM m W neg X) ∧
      val (lkHiM m (lgM m W neg X)) ≤ 200 := by
  have p0 : 0 < val X := by linarith only [h8]
  obtain ⟨ft, bt, et⟩ := tauM_spec m neg fX hx hX h8
  obtain ⟨fc, ec⟩ := corrM_spec m ft bt
  set τ := if neg then -(1 / (val X * val X)) else 1 / (val X * val X)
  have bτ : |τ| ≤ 1 / 64 := by
    have hsq : 64 ≤ val X * val X := by
      have := mul_le_mul h8 h8 (by norm_num) p0.le; linarith only [this]
    have hi : 1 / (val X * val X) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hsq
    have hi0 : 0 < 1 / (val X * val X) := by positivity
    simp only [τ]
    split_ifs
    · rw [abs_neg, abs_of_pos hi0]; exact hi
    · rw [abs_of_pos hi0]; exact hi
  have k1 := corr_near bτ
  have k2 := (corrP_lip bt (bτ.trans (by norm_num))).trans et
  have k3 : |corrP τ| ≤ 1 / 64 := by
    have := corrP_lip (bτ.trans (by norm_num)) (show |(0 : ℝ)| ≤ 1 / 32 by norm_num)
    rw [show corrP 0 = 0 by unfold corrP; ring, sub_zero, sub_zero] at this
    exact this.trans bτ
  refine lgK_ends m h fX hx hX h8 fc ?_ ?_ hg hg1
  · rw [abs_le] at ec k1 k2 ⊢
    constructor <;> linarith only [ec.1, ec.2, k1.1, k1.2, k2.1, k2.2,
      show (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 44 + 1 / 2 ^ 57 ≤ 1 / 2 ^ 43 by norm_num]
  · have l := ln1
    rw [abs_le] at k1 k3 l ⊢
    constructor <;> linarith only [k1.1, k1.2, k3.1, k3.2, l.1, l.2, show (1 : ℝ) / 2 ^ 44 ≤ 1 / 4 by norm_num]

/-- The ends of `lhM`, `X ≥ 2^22`. -/
theorem lh_ends (m : Mode) {W : Words} (h : OK 1 W) {x : Binary32} {X : Binary64}
    (fX : Fin64 X) (hx : F32.Fin32 x) (hX : val X = F32.val x) (h22 : 2 ^ 22 ≤ val X) {g : ℝ}
    (hg : g = Real.log (val X) + (Real.log 2 + corrR (1 / (val X * val X)))) (hg1 : 1 ≤ g) :
    Fin64 (lhM m W X) ∧ Fin64 (lkHiM m (lhM m W X)) ∧ val (lhM m W X) ≤ g ∧
      g ≤ val (lkHiM m (lhM m W X)) ∧ 1 / 2 ≤ val (lhM m W X) ∧ val (lkHiM m (lhM m W X)) ≤ 200 := by
  have p0 : 0 < val X := by linarith only [h22]
  obtain ⟨fl, el⟩ := ln2_word
  have hsq : (2 : ℝ) ^ 44 ≤ val X * val X := by
    have := mul_le_mul h22 h22 (by norm_num) p0.le
    exact (by norm_num : (2 : ℝ) ^ 44 = 2 ^ 22 * 2 ^ 22).le.trans this
  have hi : 1 / (val X * val X) ≤ 1 / 2 ^ 44 := one_div_le_one_div_of_le (by norm_num) hsq
  have hi0 : 0 < 1 / (val X * val X) := by positivity
  obtain ⟨c0, c1⟩ := corrR_le hi0.le
  have l := ln1
  refine lgK_ends m h fX hx hX (by linarith only [h22]) fl (K := Real.log 2 + corrR (1 / (val X * val X)))
    ?_ ?_ hg hg1
  · rw [abs_le] at el ⊢
    constructor <;> linarith only [el.1, el.2, c0, c1, hi,
      show (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 44 ≤ 1 / 2 ^ 43 by norm_num]
  · rw [abs_le] at l ⊢
    constructor <;> linarith only [l.1, l.2, c0, c1, hi, show (1 : ℝ) / 2 ^ 44 ≤ 1 / 4 by norm_num]

/-! ## The program -/

/-- The kernel at `X`, in the context of `X`. -/
def lgIR (W : Words) (neg : Bool) {Γ : List Ty} (X : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "log X + log 2 + C(t), t = +-1/X^2, C(t) = log((1 + sqrt(1 + t))/2) by its Taylor") <|
  .note (.rem "polynomial, and log X by the kernel of the logarithms: X = 2^e * z, z in [1, 2),") <|
  .note (.rem "2j picks the table row of z's top 8 fraction bits") <|
  .let_ "X" X
  (.let_ "t" (.div64 (.f64 (if neg then wMone else wOne64)) (.mul64 (v# 0) (v# 0)))
  (.let_ "t2" (.mul64 (v# 0) (v# 0))
  (.let_ "k" (.fma64 (v# 1)
      (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 1) (.f64 wC6) (.f64 wC5)) (.fma64 (v# 1) (.f64 wC4) (.f64 wC3)))
        (.fma64 (v# 1) (.f64 wC2) (.f64 wC1))) (.f64 wLn2))
  (.let_ "iv" (.bits64 (v# 3))
  (.let_ "ix" (.and (.trunc (.shr (v# 0) 43)) (.word 510#32))
  (.note (.rem "w = z * P[j] - 1, a small argument near 0") <|
   .let_ "w" (argIR W (v# 1) (v# 0))
   -- [w, ix, iv, k, t2, t, X]
   (.add64 (.add64 (tabIR W (v# 2) (v# 1)) (v# 3)) (polyIR W (v# 0)))))))))

theorem lgIR_evalM (m : Mode) (W : Words) (neg : Bool) {Γ : List Ty} (X : Exp Γ .f64) (ρ : Env Γ) :
    (lgIR W neg X).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lgM m W neg (X.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [lgIR, Exp.evalM, Env.get, argIR_evalM, tabIR_evalM, polyIR_evalM]
  rfl

/-- The kernel from `2^22` up, on the word `iv` of `X`. -/
def lhIR (W : Words) {Γ : List Ty} (iv : Exp Γ .u64) : Exp Γ .f64 :=
  .note (.rem "log X + log 2, by the kernel of the logarithms: X = 2^e * z, z in [1, 2), 2j picks") <|
  .note (.rem "the table row of z's top 8 fraction bits; w = z * P[j] - 1, a small argument near 0") <|
  .let_ "iv" iv
  (.let_ "ix" (.and (.trunc (.shr (v# 0) 43)) (.word 510#32))
  (.let_ "w" (argIR W (v# 1) (v# 0))
   -- [w, ix, iv]
   (.add64 (.add64 (tabIR W (v# 2) (v# 1)) (.f64 wLn2)) (polyIR W (v# 0)))))

theorem lhIR_evalM (m : Mode) (W : Words) {Γ : List Ty} (iv : Exp Γ .u64) (ρ : Env Γ) :
    (lhIR W iv).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lhM m W (ExecFloat.Binary.ofNatBits (iv.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ).toNat) := by
  have e : ∀ w : BitVec 64, bits64 (ExecFloat.Binary.ofNatBits w.toNat) = w := fun w => by
    apply BitVec.eq_of_toNat_eq; rw [sp64_bits, toNatBits_ofNatBits64 _ w.isLt]
  unfold lhM lgK dfW
  rw [e]
  simp only [lhIR, Exp.evalM, Env.get, argIR_evalM, tabIR_evalM, polyIR_evalM]
  rfl

end Mathri.Asinh.Tab
