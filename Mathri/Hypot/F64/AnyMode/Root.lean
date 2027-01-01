/-
The faithful `hypot` of the directed modes with FMA, without a division: with `a >= b` the larger and smaller of
`|x|`, `|y|`,

* `a` alone when its word is at least `28·2^52` above that of `b`;
* otherwise the root of `a² + b²` by the ending of `Mathri.F64.ModeRoot` (`rtKer`), on `a`, `b` themselves for
  `a` in `[2^-400, 2^500)`, and scaled into the kernel's range for the rest of `[2^-962, 2^1022)`.

The remaining inputs return NaN to request the fallback.
-/
module

public import Mathri.Hypot.F64.AnyMode.Fn
public import Mathri.Hypot.F64.Fn
public import Mathri.F64.ModeRoot
public import Mathri.Hypot.F64.AnyMode.Spec
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The root of `A² + B²`, for `A >= B` in the kernel's range. -/
noncomputable def rtKer (m : Mode) (A B : Binary64) : Binary64 :=
  let p := ExecFloat.Binary.mul A A m
  let pe := ExecFloat.Binary.fma A A (-p) m
  let q := ExecFloat.Binary.mul B B m
  let qe := ExecFloat.Binary.fma B B (-q) m
  let s := ExecFloat.Binary.add p q m
  let se := ExecFloat.Binary.sub q (ExecFloat.Binary.sub s p m) m
  rootFix m s (ExecFloat.Binary.add se (ExecFloat.Binary.add pe qe m) m)

/-- Three errors of one sign, added with a rounding each. -/
private theorem sum_rel {σ a b c a' w t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 ≤ σ * a) (hb : 0 ≤ σ * b)
    (hc : 0 ≤ σ * c) (ea : |a' - a| ≤ 1 / 2 ^ 52 * |a|) (ew : |w - (b + c)| ≤ 1 / 2 ^ 52 * |b + c|)
    (et : |t - (a' + w)| ≤ 1 / 2 ^ 52 * |a' + w|) :
    |t - (a + b + c)| ≤ 1 / 2 ^ 40 * |a + b + c| := by
  have e1 : |b + c| ≤ |a + b + c| ∧ |a| ≤ |a + b + c| := by
    rcases hσ with rfl | rfl
    · rw [abs_of_nonneg (show 0 ≤ b + c by linarith only [hb, hc]), abs_of_nonneg (show 0 ≤ a by linarith only [ha]),
        abs_of_nonneg (show 0 ≤ a + b + c by linarith only [ha, hb, hc])]
      constructor <;> linarith only [ha, hb, hc]
    · rw [abs_of_nonpos (show b + c ≤ 0 by linarith only [hb, hc]), abs_of_nonpos (show a ≤ 0 by linarith only [ha]),
        abs_of_nonpos (show a + b + c ≤ 0 by linarith only [ha, hb, hc])]
      constructor <;> linarith only [ha, hb, hc]
  have e2 : t - (a + b + c) = (t - (a' + w)) + ((a' - a) + (w - (b + c))) := by ring
  have e3 := abs_add_le (t - (a' + w)) ((a' - a) + (w - (b + c)))
  have e4 := abs_add_le (a' - a) (w - (b + c))
  have e5 : |a' + w| ≤ |a + b + c| + (|a' - a| + |w - (b + c)|) := by
    have : a' + w = (a + b + c) + ((a' - a) + (w - (b + c))) := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith only [e4])
  rw [e2]
  linarith only [e1.1, e1.2, e3, e4, e5, ea, ew, et, abs_nonneg (a + b + c)]

/-- **The kernel in a directed mode**: within an ulp of `√(A² + B²)`. -/
theorem rtKer_spec {m : Mode} (hm : Directed m) {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (ha0 : 1 / 2 ^ 400 ≤ val A) (ha1 : val A ≤ 2 ^ 500) (hb0 : val A / 2 ^ 29 ≤ val B)
    (hb1 : val B ≤ val A) :
    let v := Real.sqrt (val A ^ 2 + val B ^ 2)
    Fin64 (rtKer m A B) ∧ |val (rtKer m A B) - v| ≤ ulp v ∧ |val (rtKer m A B) - v| ≤ 1 / 2 ^ 40 * v := by
  set a := val A with haA
  set b := val B with hbB
  have ga : OnGrid a := onGrid_val fA
  have gb : OnGrid b := onGrid_val fB
  have e400 : (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) := by rw [zpow_neg, one_div]; norm_num
  rw [e400] at ha0
  have a0 : 0 < a := (two_zpow_pos _).trans_le ha0
  have b429 : (2 : ℝ) ^ (-429 : ℤ) ≤ b := by
    refine le_trans ?_ hb0
    rw [le_div_iff₀ (by positivity), show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact ha0
  have b0 : 0 < b := (two_zpow_pos _).trans_le b429
  have hbb : b * b ≤ a * a := mul_le_mul hb1 hb1 b0.le a0.le
  have big : 16 * (2 : ℝ) ^ (1010 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have haT : 1024 * (a * a) ≤ (2 : ℝ) ^ (1010 : ℤ) := by
    have h1 := mul_le_mul ha1 ha1 a0.le (by positivity)
    rw [← pow_add] at h1
    rw [show (2 : ℝ) ^ (1010 : ℤ) = 1024 * 2 ^ (500 + 500) by
      rw [show (1010 : ℤ) = 10 + 1000 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have aa0 := mul_pos a0 a0
  have bb0 := mul_pos b0 b0
  have g800 : OnGrid ((2 : ℝ) ^ (-800 : ℤ)) := by simpa using onGrid_of_int 1 (-800) (by norm_num) (by norm_num)
  have aa8 : (2 : ℝ) ^ (-800 : ℤ) ≤ a * a := by
    have := mul_le_mul ha0 ha0 (two_zpow_pos _).le a0.le
    rwa [← zpow_add₀ (by norm_num)] at this
  have n8 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-800 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  generalize hT : (2 : ℝ) ^ (1010 : ℤ) = T at big haT
  -- the squares
  have twoprod : ∀ {X : Binary64}, Fin64 X → (2 : ℝ) ^ (-429 : ℤ) ≤ val X → val X * val X ≤ a * a →
      Fin64 (ExecFloat.Binary.mul X X m) ∧
        Fin64 (ExecFloat.Binary.fma X X (-ExecFloat.Binary.mul X X m) m) ∧
        val (ExecFloat.Binary.fma X X (-ExecFloat.Binary.mul X X m) m) =
          val X * val X - val (ExecFloat.Binary.mul X X m) ∧
        val (ExecFloat.Binary.mul X X m) = Model.roundAt fmt (val X * val X) m ∧
        |val (ExecFloat.Binary.mul X X m) - val X * val X| ≤ 1 / 2 ^ 52 * (val X * val X) := by
    intro X fX hX hXS
    have X0 : 0 < val X := (two_zpow_pos _).trans_le hX
    have XX := mul_pos X0 X0
    obtain ⟨fp, vp⟩ := mulM_spec m fX fX (by rw [abs_of_pos XX]; linarith only [hXS, haT, big, aa0])
    have hX' : (2 : ℝ) ^ (-429 : ℤ) ≤ |val X| := by rwa [abs_of_pos X0]
    have gr := mul_err_onGridM m (onGrid_val fX) (onGrid_val fX) hX' hX' (by norm_num)
    rw [← vp] at gr
    have gr' := onGrid_neg gr
    rw [neg_sub] at gr'
    have ep := relM m (z := val X * val X) (.inr (by
      rw [abs_of_pos XX]
      have := mul_le_mul hX hX (two_zpow_pos _).le X0.le
      rw [← zpow_add₀ (by norm_num)] at this
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) this))
    rw [← vp, abs_of_pos XX] at ep
    obtain ⟨fe, ve⟩ := fmaM_val m fX fX (neg_fin fp) (by
      rw [val_neg fp, ← sub_eq_add_neg, abs_sub_comm]
      linarith only [ep, hXS, haT, big, aa0])
    rw [val_neg fp, ← sub_eq_add_neg, roundAtM_of_onGrid m gr'] at ve
    exact ⟨fp, fe, ve, vp, ep⟩
  obtain ⟨fp, fpe, vpe, vp, ep⟩ := twoprod fA
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-429 : ℤ) ≤ -400)).trans ha0) le_rfl
  obtain ⟨fq, fqe, vqe, vq, eq'⟩ := twoprod fB b429 hbb
  have sp := side_round hm aa0.le
  have sq' := side_round hm bb0.le
  rw [← haA] at vpe vp ep
  rw [← hbB] at vqe vq eq'
  rw [← vp] at sp
  rw [← vq] at sq'
  unfold rtKer
  dsimp only
  set p := ExecFloat.Binary.mul A A m with hpd
  set pe := ExecFloat.Binary.fma A A (-p) m with hped
  set q := ExecFloat.Binary.mul B B m with hqd
  set qe := ExecFloat.Binary.fma B B (-q) m with hqed
  clear_value p q pe qe
  obtain ⟨p1, p2⟩ := abs_le.1 ep
  obtain ⟨q1, q2⟩ := abs_le.1 eq'
  have hqp : val q ≤ val p := by rw [vp, vq]; exact Model.roundAt_mono fmt hbb m
  have q0 : 0 ≤ val q := by linarith only [q1, bb0]
  have p0 : 0 < val p := by linarith only [p1, aa0]
  have p8 : (2 : ℝ) ^ (-800 : ℤ) ≤ val p := by
    have := Model.roundAt_mono fmt aa8 m
    rwa [roundAtM_of_onGrid m g800, ← vp] at this
  -- their sum
  have pq0 : 0 < val p + val q := add_pos_of_pos_of_nonneg p0 q0
  obtain ⟨fs, vs⟩ := addM_spec m fp fq (by
    rw [abs_of_pos pq0]; linarith only [p2, hqp, haT, big, aa0])
  have es := relM_add m (onGrid_val fp) (onGrid_val fq)
  have ss := side_round hm pq0.le
  have gsp := onGrid_neg (f2s_first_onGrid m (onGrid_val fp) (onGrid_val fq)
    (by rw [abs_of_pos p0, abs_of_nonneg q0]; exact hqp) (by rw [abs_of_pos p0]; exact n8.trans p8))
  have s8 : (2 : ℝ) ^ (-800 : ℤ) ≤ val (ExecFloat.Binary.add p q m) := by
    have := Model.roundAt_mono fmt (show (2 : ℝ) ^ (-800 : ℤ) ≤ val p + val q by linarith only [p8, q0]) m
    rwa [roundAtM_of_onGrid m g800, ← vs] at this
  rw [neg_sub] at gsp
  rw [← vs] at es ss gsp
  rw [abs_of_pos pq0] at es
  set s := ExecFloat.Binary.add p q m with hsd
  clear_value s
  obtain ⟨s1, s2⟩ := abs_le.1 es
  obtain ⟨fsp, vsp⟩ := subM_spec m fs fp (by
    rw [abs_le]; constructor <;> linarith only [s1, s2, p1, p2, q0, hqp, haT, big, aa0])
  rw [roundAtM_of_onGrid m gsp] at vsp
  set sp' := ExecFloat.Binary.sub s p m
  clear_value sp'
  have eq1 : val q - val sp' = val p + val q - val s := by rw [vsp]; ring
  obtain ⟨fse, vse⟩ := subM_spec m fq fsp (by
    rw [eq1, abs_le]; constructor <;> linarith only [s1, s2, p1, p2, q0, hqp, haT, big, aa0])
  have ese := relM_sub m (onGrid_val fq) (onGrid_val fsp)
  rw [← vse, eq1] at ese
  set se := ExecFloat.Binary.sub q sp' m
  clear_value se
  obtain ⟨fw, vw⟩ := addM_spec m fpe fqe (by
    rw [vpe, vqe, abs_le]; constructor <;> linarith only [p1, p2, q1, q2, hbb, haT, big, aa0])
  have ew := relM_add m (onGrid_val fpe) (onGrid_val fqe)
  rw [← vw, vpe, vqe] at ew
  set w := ExecFloat.Binary.add pe qe m
  clear_value w
  have c1 : |val p + val q - val s| ≤ 1 / 2 ^ 50 * (a * a) := by
    rw [abs_sub_comm]; linarith only [es, p2, hqp, aa0]
  have c2 : |a * a - val p + (b * b - val q)| ≤ 1 / 2 ^ 50 * (a * a) := by
    rw [abs_le]; constructor <;> linarith only [p1, p2, q1, q2, hbb, aa0]
  have bse : |val se| ≤ a * a := by
    have := abs_sub_abs_le_abs_sub (val se) (val p + val q - val s)
    linarith only [this, ese, c1, aa0]
  have bw : |val w| ≤ a * a := by
    have := abs_sub_abs_le_abs_sub (val w) (a * a - val p + (b * b - val q))
    linarith only [this, ew, c2, aa0]
  obtain ⟨ft, vt⟩ := addM_spec m fse fw ((abs_add_le _ _).trans (by linarith only [bse, bw, haT, big, aa0]))
  have et := relM_add m (onGrid_val fse) (onGrid_val fw)
  rw [← vt] at et
  have sgn : ∀ {x y : ℝ}, 0 ≤ side m * (x - y) → 0 ≤ -side m * (y - x) := fun h => by linarith only [h]
  have hE := sum_rel (σ := -side m) (by rcases side_cases m with e | e <;> rw [e] <;> norm_num)
    (sgn ss) (sgn sp) (sgn sq') ese ew et
  have eS : val p + val q - val s + (a * a - val p) + (b * b - val q) = a ^ 2 + b ^ 2 - val s := by ring
  rw [eS] at hE
  refine rootFix_spec hm fs ft s8 ?_ ?_ ?_ hE
  · rw [hT]; linarith only [s2, p2, hqp, haT, aa0]
  · have : side m * (val s - (a ^ 2 + b ^ 2)) = side m * (val s - (val p + val q)) + side m * (val p - a * a) +
      side m * (val q - b * b) := by ring
    rw [this]; exact add_nonneg (add_nonneg ss sp) sq'
  · rw [abs_le]; constructor <;> linarith only [s1, s2, p1, p2, q1, q2, aa0, bb0, hbb]

/-! ## The function -/

/-- Separated magnitudes `wa >= wb`, with `wa` below `K`: the sign bit of one word. -/
def farW (K wa wb : BitVec 64) : BitVec 64 := (0x01bfffffffffffff#64 - (wa - wb)) &&& (wa - K)

theorem farW_iff {K wa wb : BitVec 64} (hK : K.toNat < 2 ^ 63) (ha : wa.toNat < 2 ^ 63) (h : wb.toNat ≤ wa.toNat) :
    (0x7fffffffffffffff#64).toNat < (farW K wa wb).toNat ↔
      (0x01bfffffffffffff#64).toNat < (wa - wb).toNat ∧ wa.toNat < K.toNat := by
  have msb : ∀ t : BitVec 64, t.msb = true ↔ 2 ^ 63 ≤ t.toNat := fun t => by
    rw [BitVec.msb_eq_decide, decide_eq_true_eq]
  have top : ∀ t : BitVec 64, (0x7fffffffffffffff#64).toNat < t.toNat ↔ t.msb = true := fun t => by
    rw [msb]; exact Nat.lt_iff_add_one_le
  rw [top]
  unfold farW
  rw [BitVec.msb_and, Bool.and_eq_true, msb, msb, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub,
    show (0x01bfffffffffffff#64).toNat = 28 * 2 ^ 52 - 1 from rfl]
  omega

theorem anW_lt (x : Binary64) : (anW x).toNat < 2 ^ 63 := by
  rw [anW_toNat]; exact Nat.mod_lt _ (by norm_num)

theorem anHi_lt (x y : Binary64) : (anHi x y).toNat < 2 ^ 63 ∧ (anLo x y).toNat ≤ (anHi x y).toNat := by
  have hx := anW_lt x
  have hy := anW_lt y
  unfold anHi anLo
  split_ifs <;> omega

/-- What is left when the far case does not apply. -/
theorem not_far {K : BitVec 64} (hK : K.toNat < 2 ^ 63) {x y : Binary64} (hw : (anHi x y).toNat < K.toNat)
    (h : ¬ (0x7fffffffffffffff#64).toNat < (farW K (anHi x y) (anLo x y)).toNat) :
    ¬ (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat := fun g =>
  h ((farW_iff hK (anHi_lt x y).1 (anHi_lt x y).2).2 ⟨g, hw⟩)

/-- The words in the kernel's range, and those to scale into it. -/
theorem range_words {w : BitVec 64} :
    ((w - 0x26f0000000000000#64).toNat < (0x3840000000000000#64).toNat ↔
      623 * 2 ^ 52 ≤ w.toNat ∧ w.toNat < 1523 * 2 ^ 52) ∧
    ((w - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat ↔
      61 * 2 ^ 52 ≤ w.toNat ∧ w.toNat < 2045 * 2 ^ 52) := by
  have := w.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, show (0x26f0000000000000#64).toNat = 623 * 2 ^ 52 from rfl,
    show (0x3840000000000000#64).toNat = 900 * 2 ^ 52 from rfl,
    show (0x03d0000000000000#64).toNat = 61 * 2 ^ 52 from rfl,
    show (0x7c00000000000000#64).toNat = 1984 * 2 ^ 52 from rfl]
  constructor <;> omega

/-- The faithful function, or NaN. -/
noncomputable def rtF (m : Mode) (x y : Binary64) : Binary64 :=
  let wa := anHi x y
  let wb := anLo x y
  let a := if decide (absW x < absW y) = true then absW y else absW x
  let b := if decide (absW x < absW y) = true then absW x else absW y
  if (0x7fffffffffffffff#64).toNat < (farW 0x7ff0000000000000#64 wa wb).toNat then a
  else if (wa - 0x26f0000000000000#64).toNat < (0x3840000000000000#64).toNat then
    rtKer m a b
  else if (wa - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then
    ExecFloat.Binary.mul (rtKer m (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wa.toNat) (anK wa) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wb.toNat) (anK wa) m)) (anKi wa) m
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The larger and the smaller of the magnitudes, compared as values, are those of the words. -/
theorem sel_words {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) :
    (if decide (absW x < absW y) = true then absW y else absW x) = ExecFloat.Binary.ofNatBits (anHi x y).toNat ∧
      (if decide (absW x < absW y) = true then absW x else absW y) =
        ExecFloat.Binary.ofNatBits (anLo x y).toNat := by
  have ex : absW x = ExecFloat.Binary.ofNatBits (anW x).toNat := rfl
  have ey : absW y = ExecFloat.Binary.ofNatBits (anW y).toNat := rfl
  have bd : ∀ {z : Binary64}, Fin64 z → (anW z).toNat < 2047 * 2 ^ 52 := fun {z} fz => by
    rw [anW_toNat]
    have := (fin_iff_word64 z).1 fz
    have := toNatBits_lt64 z
    omega
  obtain ⟨gx, vx, -⟩ := word_val (bd fx)
  obtain ⟨gy, vy, -⟩ := word_val (bd fy)
  have key : absW x < absW y ↔ (anW x).toNat < (anW y).toNat := by
    rw [ex, ey, lt_iff gx gy, vx, vy]
    exact ⟨fun h => by by_contra c; exact absurd h (not_lt.2 (wordVal_le (not_lt.1 c))), wordVal_lt⟩
  unfold anHi anLo
  simp only [decide_eq_true_eq, key]
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Two operands of like size, `a` in the kernel's range as it is. -/
theorem mid_bounds {x y : Binary64}
    (h2 : (anHi x y - 0x26f0000000000000#64).toNat < (0x3840000000000000#64).toNat)
    (h1 : ¬ (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat) :
    let A := wordVal (anHi x y).toNat
    let B := wordVal (anLo x y).toNat
    (anLo x y).toNat ≤ (anHi x y).toNat ∧ Fin64 x ∧ Fin64 y ∧ Hypot.norm (val x) (val y) ^ 2 = A ^ 2 + B ^ 2 ∧
      1 / 2 ^ 400 ≤ A ∧ A ≤ 2 ^ 500 ∧ A ≤ Hypot.norm (val x) (val y) ∧
      Hypot.norm (val x) (val y) ≤ 3 / 2 * A ∧ A / 2 ^ 29 ≤ B := by
  rw [BitVec.toNat_sub, show (0x26f0000000000000#64).toNat = 623 * 2 ^ 52 from rfl,
    show (0x3840000000000000#64).toNat = 900 * 2 ^ 52 from rfl] at h2
  have h3 : (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat := by
    rw [BitVec.toNat_sub, show (0x03d0000000000000#64).toNat = 61 * 2 ^ 52 from rfl,
      show (0x7c00000000000000#64).toNat = 1984 * 2 ^ 52 from rfl]
    have := (anHi x y).isLt
    omega
  obtain ⟨b1, b2, b3, fx, fy, -⟩ := words h3
  obtain ⟨-, -, N2, -, AN, NA, hAB⟩ := near_bounds h3 h1
  obtain ⟨n, -, -, -, vk, -, -, s1, s2⟩ := scale_spec b1 b2
  have hk : anK (anHi x y) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
    unfold anK
    rw [show (0x5f30000000000000#64).toNat = 1523 * 2 ^ 52 from rfl,
      show (0x26f0000000000000#64).toNat = 623 * 2 ^ 52 from rfl, ite_eq_left (by omega), ite_eq_right (by omega)]
  have n0 : (2 : ℝ) ^ n = 1 := by
    rw [← vk, hk, (of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)).2]; norm_num
  rw [n0, mul_one] at s1 s2
  exact ⟨b3, fx, fy, N2, s1, s2, AN, NA, hAB⟩

theorem rtF_spec {m : Mode} (hm : Directed m) (x y : Binary64) : PointOK 0 x y (rtF m x y) := by
  unfold rtF
  dsimp only
  have hK : (0x7ff0000000000000#64 : BitVec 64).toNat < 2 ^ 63 := by decide
  by_cases h0 : (0x7fffffffffffffff#64).toNat < (farW 0x7ff0000000000000#64 (anHi x y) (anLo x y)).toNat
  · rw [ite_eq_left h0]
    obtain ⟨h1, hf⟩ := (farW_iff hK (anHi_lt x y).1 (anHi_lt x y).2).1 h0
    obtain ⟨-, fx, fy, -⟩ := finite_words (x := x) (y := y) (by
      rw [show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl] at hf; exact hf)
    rw [(sel_words fx fy).1]; exact pointFar_spec le_rfl h1
  rw [ite_eq_right h0]
  have nf : ∀ {n : ℕ}, (anHi x y).toNat < n * 2 ^ 52 → n ≤ 2047 →
      ¬ (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat := fun h hn =>
    not_far hK (h.trans_le ((Nat.mul_le_mul_right _ hn).trans (le_of_eq rfl))) h0
  by_cases h2 : (anHi x y - 0x26f0000000000000#64).toNat < (0x3840000000000000#64).toNat
  · rw [ite_eq_left h2]
    have h1 := nf (range_words.1.1 h2).2 (by norm_num)
    obtain ⟨b3, fx, fy, N2, A400, A500, AN, -, hAB⟩ := mid_bounds h2 h1
    have A0 : 0 < wordVal (anHi x y).toNat := lt_of_lt_of_le (by positivity) A400
    obtain ⟨e1, e2⟩ := sel_words fx fy
    rw [e1, e2]
    have w := (anHi x y).isLt
    have b2 : (anHi x y).toNat < 2047 * 2 ^ 52 := by
      rw [BitVec.toNat_sub, show (0x26f0000000000000#64).toNat = 623 * 2 ^ 52 from rfl,
        show (0x3840000000000000#64).toNat = 900 * 2 ^ 52 from rfl] at h2
      omega
    obtain ⟨fa, va, -⟩ := word_val (w := anHi x y) b2
    obtain ⟨fb, vb, -⟩ := word_val (w := anLo x y) (by omega)
    obtain ⟨fr, er, -⟩ := rtKer_spec hm fa fb (by rwa [va]) (by rwa [va]) (by rw [va, vb]; exact hAB)
      (by rw [va, vb]; exact wordVal_le b3)
    have N0 : 0 ≤ Hypot.norm (val x) (val y) := Real.sqrt_nonneg _
    rw [va, vb, ← N2, Real.sqrt_sq N0] at er
    exact .inr (.inr ⟨fx, fy, A0.trans_le AN, fr, by rw [zpow_zero, one_mul]; exact er⟩)
  rw [ite_eq_right h2]
  by_cases h3 : (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat
  · rw [ite_eq_left h3]
    have h1 := nf (range_words.2.1 h3).2 (by norm_num)
    obtain ⟨fx, fy, N0, N1, n, fA, fB, fki, vki, a1, a2, a3, a4, eN, s1, -⟩ := near_args m x y h3 h1
    obtain ⟨fr, er, er'⟩ := rtKer_spec hm fA fB a1 a2 a3 a4
    rw [eN] at er er'
    set N := Hypot.norm (val x) (val y)
    have Np : 0 < N := (two_zpow_pos _).trans_le N0
    have pn := two_zpow_pos n
    have pn' := two_zpow_pos (-n)
    have un := unscale (m := m) fr fki vki N0 N1 s1 er'
    refine .inr (.inr ⟨fx, fy, Np, un.1, ?_⟩)
    have eP : N * 2 ^ n * 2 ^ (-n) = N := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
    have hu : ulp (N * 2 ^ n) = ulp N * 2 ^ n := by
      refine ulp_mul_two_zpow n (by
        rw [abs_of_pos Np]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) N0) ?_
      rw [abs_of_pos (mul_pos Np pn)]
      refine le_trans ?_ s1
      rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg, one_div]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hu' : ulp (N * 2 ^ n) * 2 ^ (-n) = ulp N := by
      rw [hu, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
    have h := mul_le_mul_of_nonneg_right er pn'.le
    rw [hu', ← abs_of_pos pn', ← abs_mul, sub_mul, eP] at h
    rw [un.2, zpow_zero, one_mul]
    exact h
  · rw [ite_eq_right h3]; exact .inl sp64_isNaN_nan

/-! ## The program -/

/-- `rtKer`, on `[B, A]`. -/
def rtKerIR : Exp [.f64, .f64] .f64 :=
  .note (.rem "sqrt(A^2 + B^2) in a directed mode, within an ulp. p + pe = A^2 and q + qe = B^2 exactly, \
      s + se ~ p + q.") <|
    .let_ "p" (.mul64 (v# 1) (v# 1))
  (.let_ "pe" (.fma64 (v# 2) (v# 2) (.neg64 (v# 0)))
  (.let_ "q" (.mul64 (v# 2) (v# 2))
  (.let_ "qe" (.fma64 (v# 3) (v# 3) (.neg64 (v# 0)))
  (.let_ "s" (.add64 (v# 3) (v# 1))
  (.let_ "se" (.sub64 (v# 2) (.sub64 (v# 0) (v# 4)))
  (.let_ "E" (.add64 (v# 0) (.add64 (v# 4) (v# 2)))
    (rootFixIR (.succ (.succ .zero)) .zero)))))))

theorem rtKerIR_evalM (m : Mode) (pool : Nat → Binary32) (A B : Binary64) :
    rtKerIR.evalM m pool (.cons B (.cons A .nil)) = rtKer m A B := by
  simp only [rtKerIR, Exp.evalM, Env.get, rootFixIR_evalM, rtKer]

/-- A kernel `ker` by a call. -/
def rtCall (name : String) (ker : Exp [.f64, .f64] .f64) {Γ : List Ty} (A B : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["A", "B"]) name .hot ker (.tcons A (.tcons B .tnil))

/-- The program around the kernel `ker`, with the result `far` for separated magnitudes below the word `K`, on `[y, x]`. -/
def rtShellIR (K : BitVec 64) (far : Exp [.f64, .f64, .bool, .f64, .f64, .u64, .u64, .u64, .u64, .f64, .f64] .f64)
    (name : String) (ker : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "In the caller's rounding mode. wa >= wb are the words of |x|, |y|.") <|
    .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "wa" (.ite (.ult (v# 1) (v# 0)) (v# 0) (v# 1))
  (.let_ "wb" (.ite (.ult (v# 2) (v# 1)) (v# 2) (v# 1))
  (.let_ "ax" (.ofBits64 (v# 3))
  (.let_ "ay" (.ofBits64 (v# 3))
  (.let_ "swap" (.lt64 (v# 1) (v# 0))
  (.let_ "a" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "b" (.ite (v# 1) (v# 3) (v# 2))
    (.note (.rem "\nSeparated magnitudes.") <|
     .ite (.expect (.ult (.word 0x7fffffffffffffff#64)
          (.and (.isub (.word 0x01bfffffffffffff#64) (.isub (v# 6) (v# 5))) (.isub (v# 6) (.word K)))) false) far
      (.ite (.expect (.ult (.isub (v# 6) (.word 0x26f0000000000000#64)) (.word 0x3840000000000000#64)) true)
        (.note (.rem "a in [2^-400, 2^500): the squares are exact with their errors.") <|
          rtCall name ker (v# 1) (v# 0))
        (.ite (.ult (.isub (v# 6) (.word 0x03d0000000000000#64)) (.word 0x7c00000000000000#64))
          (.note (.rem "Scale a into that range.") <|
            .let_ "k" (.ite (.ult (v# 6) (.word 0x5f30000000000000#64))
              (.ite (.ult (v# 6) (.word 0x26f0000000000000#64)) (.f64 0x6570000000000000)
                (.f64 0x3ff0000000000000)) (.f64 0x1a70000000000000))
          (.let_ "ki" (.ite (.ult (v# 7) (.word 0x5f30000000000000#64))
              (.ite (.ult (v# 7) (.word 0x26f0000000000000#64)) (.f64 0x1a70000000000000)
                (.f64 0x3ff0000000000000)) (.f64 0x6570000000000000))
            (.mul64 (rtCall name ker (.mul64 (.ofBits64 (v# 8)) (v# 1)) (.mul64 (.ofBits64 (v# 7)) (v# 1)))
              (v# 0))))
          (.ofBits64 (.word 0x7ff8000000000000#64)))))))))))))

/-- The function of `rtShellIR`: `F` for separated magnitudes, and the kernel `K`. -/
noncomputable def rtShell (m : Mode) (W : BitVec 64) (F K : Binary64 → Binary64 → Binary64) (x y : Binary64) : Binary64 :=
  let wa := anHi x y
  let wb := anLo x y
  let a := if decide (absW x < absW y) = true then absW y else absW x
  let b := if decide (absW x < absW y) = true then absW x else absW y
  if (0x7fffffffffffffff#64).toNat < (farW W wa wb).toNat then F a b
  else if (wa - 0x26f0000000000000#64).toNat < (0x3840000000000000#64).toNat then K a b
  else if (wa - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then
    ExecFloat.Binary.mul (K (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wa.toNat) (anK wa) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wb.toNat) (anK wa) m)) (anKi wa) m
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

theorem rtShellIR_evalM {m : Mode} {pool : Nat → Binary32} {W : BitVec 64}
    {F K : Binary64 → Binary64 → Binary64}
    {far : Exp [.f64, .f64, .bool, .f64, .f64, .u64, .u64, .u64, .u64, .f64, .f64] .f64} {name : String}
    {ker : Exp [.f64, .f64] .f64}
    (hk : ∀ A B, ker.evalM m pool (.cons B (.cons A .nil)) = K A B)
    (hf : ∀ (a b : Binary64) (c : Bool) (ax ay : Binary64) (wa wb wx wy : BitVec 64) (x y : Binary64),
      far.evalM m pool (.cons b (.cons a (.cons c (.cons ay (.cons ax (.cons wb (.cons wa (.cons wy
        (.cons wx (.cons y (.cons x .nil))))))))))) = F a b) (x y : Binary64) :
    (rtShellIR W far name ker).evalM m pool (.cons y (.cons x .nil)) = rtShell m W F K x y := by
  obtain rfl : K = fun A B => ker.evalM m pool (.cons B (.cons A .nil)) := by funext A B; exact (hk A B).symm
  unfold rtShell rtShellIR rtCall
  simp only [Exp.evalM, Env.get, Env.pushT, hf, farW, anHi, anLo, anW, anK, anKi, absW, wAbs, decide_eq_true_eq]
  rfl

/-- The faithful program. -/
def rtFn : Fn2D := ⟨"mathri_hypot_p0_any",
  rtShellIR 0x7ff0000000000000#64 (.note (.rem "a alone is faithful.") (v# 1)) "hypot_any_root" rtKerIR⟩

theorem rtFn_runM (m : Mode) (x y : Binary64) : rtFn.runM m x y = rtF m x y :=
  rtShellIR_evalM (F := fun a _ => a) (K := rtKer m) (rtKerIR_evalM m _) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) x y

end Mathri.Hypot.F64.AnyMode
