/-
The quotient `(h + l)/D` of a double-double by a binary64 with FMA in any rounding mode `m`, faithful in the
directed modes (`qxF`, `qx_faithful`):

    ri = 1/D;  q = h·ri;  t = (fma(-q, D, h) + l)·ri;  q + t (`Mathri.F64.fixDD`)

The division needs `D` alone, so it runs beside what computes `h` and `l`.
-/
module

public import Mathri.F64.ModeOut
public import Mathri.F64.ModeDiv
public import Mathri.IR.Mode64
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-- `1/D`. -/
noncomputable def qxR (m : Mode) (D : Binary64) : Binary64 :=
  ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) D m

/-- The head. -/
noncomputable def qxQ (m : Mode) (h D : Binary64) : Binary64 := ExecFloat.Binary.mul h (qxR m D) m

/-- The tail. -/
noncomputable def qxT (m : Mode) (h l D : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.add (ExecFloat.Binary.fma (-(qxQ m h D)) D h m) l m) (qxR m D) m

/-- The quotient. -/
noncomputable def qxF (m : Mode) (h l D : Binary64) : Binary64 := fixDD m (qxQ m h D) (qxT m h l D)

/-- `qxF`, in the context `[D, l, h, …]`. -/
def qxIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "(h + l)/D as q + t: q = h/D through ri = 1/D, and t the remainder h - q*D + l over D.") <|
  .let_ "ri" (.div64 (.f64 0x3ff0000000000000) (v# 0))
  (.let_ "q" (.mul64 (v# 3) (v# 0))
  (.let_ "t" (.mul64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 2) (v# 4)) (v# 3)) (v# 1)) fixDDIR))

theorem qxIR_evalM {Γ : List Ty} (m : Mode) (h l D : Binary64) (ρ : Env Γ) :
    qxIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons D (.cons l (.cons h ρ))) = qxF m h l D := by
  simp only [qxIR, Exp.evalM, Env.get, fixDDIR_evalM]
  rfl

/-- The errors, times `D`: `c = ri·D - 1`. -/
private theorem qx_real {h l D ri q a b t E : ℝ} (hD : 0 < |D|) (hl : |l| ≤ 1 / 3000 * |h|)
    (hE : E ≤ 1 / 2 ^ 200 * |h|) (hED : E * |D| ≤ 1 / 2 ^ 200 * |h|)
    (hri : |ri * D - 1| ≤ 1 / 2 ^ 52) (hq : |q - h * ri| ≤ 1 / 2 ^ 52 * |h * ri| + E)
    (ha : |a - (h - q * D)| ≤ 1 / 2 ^ 52 * |h - q * D| + E) (hb : |b - (a + l)| ≤ 1 / 2 ^ 52 * |a + l| + E)
    (ht : |t - b * ri| ≤ 1 / 2 ^ 52 * |b * ri| + E) :
    |(q + t) * D - (h + l)| ≤ 1 / 2 ^ 61 * |h| ∧ |t * D| ≤ 1 / 2000 * |h| ∧ |q * D - h| ≤ 1 / 2 ^ 50 * |h| := by
  have h0 := abs_nonneg h
  have l0 := abs_nonneg l
  have riD : |ri * D| ≤ 1 + 1 / 2 ^ 52 := by
    have := abs_le_of_sub hri; rwa [abs_one] at this
  have k1 : |h * ri * D| ≤ (1 + 1 / 2 ^ 52) * |h| := by
    rw [mul_assoc, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right riD h0
  have k2 : |(q - h * ri) * D| ≤ 1 / 2 ^ 52 * ((1 + 1 / 2 ^ 52) * |h|) + 1 / 2 ^ 200 * |h| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hq hD.le
    rw [add_mul, mul_assoc, ← abs_mul (h * ri)] at this
    linarith only [this, k1, hED]
  have k3 : |h * (ri * D - 1)| ≤ 1 / 2 ^ 52 * |h| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hri h0
  have qD : |q * D - h| ≤ 1 / 2 ^ 50 * |h| := by
    rw [show q * D - h = (q - h * ri) * D + h * (ri * D - 1) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [k2, k3, h0]
  have qD' : |h - q * D| ≤ 1 / 2 ^ 50 * |h| := by rw [abs_sub_comm]; exact qD
  have a1 : |a - (h - q * D)| ≤ 1 / 2 ^ 101 * |h| := by linarith only [ha, qD', hE, h0]
  have a2 : |a| ≤ 1 / 2 ^ 49 * |h| := by have := abs_le_of_sub a1; linarith only [this, qD', h0]
  have b1 : |a + l| ≤ 1 / 2 ^ 49 * |h| + |l| := (abs_add_le _ _).trans (by linarith only [a2])
  have b2 : |b - (a + l)| ≤ 1 / 2 ^ 52 * |l| + 1 / 2 ^ 100 * |h| := by linarith only [hb, b1, hE, h0]
  have b3 : |b| ≤ (1 + 1 / 2 ^ 52) * |l| + 1 / 2 ^ 48 * |h| := by
    have := abs_le_of_sub b2; linarith only [this, b1, h0]
  have t1 : |b * ri * D| ≤ (1 + 1 / 2 ^ 52) * |b| := by
    rw [mul_assoc, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right riD (abs_nonneg b)
  have t2 : |(t - b * ri) * D| ≤ 1 / 2 ^ 52 * ((1 + 1 / 2 ^ 52) * |b|) + 1 / 2 ^ 200 * |h| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right ht hD.le
    rw [add_mul, mul_assoc, ← abs_mul (b * ri)] at this
    linarith only [this, t1, hED]
  have t3 : |b * (ri * D - 1)| ≤ 1 / 2 ^ 52 * |b| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hri (abs_nonneg b)
  have t4 : |t * D - b| ≤ 1 / 2 ^ 50 * |b| + 1 / 2 ^ 200 * |h| := by
    rw [show t * D - b = (t - b * ri) * D + b * (ri * D - 1) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [t2, t3, abs_nonneg b]
  refine ⟨?_, ?_, qD⟩
  · rw [show (q + t) * D - (h + l) = (t * D - b) + (b - (a + l)) + (a - (h - q * D)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [t4, b2, a1, b3, hl, h0]
  · have := abs_le_of_sub t4; linarith only [this, b3, hl, h0]

/-- **The quotient is faithful in the directed modes.** -/
theorem qx_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l D : Binary64}
    (fh : Fin64 h) (fl : Fin64 l) (fD : Fin64 D) (h0 : (2 : ℝ) ^ (-100 : ℤ) ≤ |val h|)
    (h1 : |val h| ≤ 2 ^ (100 : ℤ)) (D0 : (2 : ℝ) ^ (-390 : ℤ) ≤ |val D|) (D1 : |val D| ≤ 2 ^ (390 : ℤ))
    (hl : |val l| ≤ 1 / 3000 * |val h|) {v : ℝ}
    (he : |val h + val l - v * val D| ≤ 1 / 2 ^ 56 * |v * val D|) :
    Fin64 (qxF m h l D) ∧ |val (qxF m h l D) - v| ≤ ulp v := by
  have pw : ∀ {a b : ℤ}, a ≤ b → (2 : ℝ) ^ a ≤ 2 ^ b := fun h => zpow_le_zpow_right₀ (by norm_num) h
  have pm' : ∀ a b : ℤ, (2 : ℝ) ^ a * 2 ^ b = 2 ^ (a + b) := fun a b => (zpow_add₀ (by norm_num) a b).symm
  have ah : 0 < |val h| := (two_zpow_pos _).trans_le h0
  have aD : 0 < |val D| := (two_zpow_pos _).trans_le D0
  have hD : val D ≠ 0 := abs_pos.1 aD
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have rnd : ∀ v : ℝ, |Model.roundAt fmt v m - v| ≤ 1 / 2 ^ 52 * |v| + 2 * η := fun v => by
    have := roundAtM_err m v; rwa [hu] at this
  have n0 : 0 ≤ 2 * η := by positivity [η]
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by
    unfold η; rw [← zpow_one_add₀ (by norm_num)]; norm_num
  have E1 : 2 * η ≤ 1 / 2 ^ 200 * |val h| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity))
    rw [hη, show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num, pm']; exact pw (by norm_num)
  have E2 : 2 * η * |val D| ≤ 1 / 2 ^ 200 * |val h| := by
    refine (mul_le_mul_of_nonneg_left D1 n0).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity)))
    rw [hη, pm', show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num, pm']; exact pw (by norm_num)
  -- `ri`
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at v1
  have i1 : |1 / val D| ≤ 2 ^ (390 : ℤ) := by
    rw [abs_div, abs_one, div_le_iff₀ aD]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left D0 (two_zpow_pos 390).le)
    rw [pm']; norm_num
  have i0 : (2 : ℝ) ^ (-390 : ℤ) ≤ |1 / val D| := by
    rw [abs_div, abs_one, le_div_iff₀ aD]
    refine (mul_le_mul_of_nonneg_left D1 (two_zpow_pos (-390)).le).trans (le_of_eq ?_)
    rw [pm']; norm_num
  obtain ⟨fr, er⟩ := divM_relErr m f1 fD hD (by rw [v1]; exact (pw (by norm_num)).trans i0)
    (by rw [v1]; exact i1.trans (pw (by norm_num)))
  rw [v1, hu] at er
  change Fin64 (qxR m D) at fr
  change |val (qxR m D) - _| ≤ _ at er
  have riD : |val (qxR m D) * val D - 1| ≤ 1 / 2 ^ 52 := by
    have e : val (qxR m D) * val D - 1 = (val (qxR m D) - 1 / val D) * val D := by
      rw [sub_mul, div_mul_cancel₀ 1 hD]
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_right er aD.le).trans (le_of_eq ?_)
    rw [mul_assoc, ← abs_mul, div_mul_cancel₀ 1 hD, abs_one, mul_one]
  have br : |val (qxR m D)| ≤ 2 ^ (391 : ℤ) := by
    have := abs_le_of_sub er
    rw [show (391 : ℤ) = 390 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    linarith only [this, i1, two_zpow_pos 390]
  -- coarse sizes, for finiteness
  have tiny : 2 * η ≤ 1 / 2 := by
    rw [hη, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]; exact pw (by norm_num)
  have hadd : ∀ {x y : ℝ} {n : ℤ}, |x| ≤ 2 ^ n → |y| ≤ 2 ^ n → |x + y| ≤ 2 ^ (n + 1) := fun hx hy => by
    rw [zpow_add_one₀ (by norm_num)]; exact (abs_add_le _ _).trans (by linarith only [hx, hy])
  have hmul : ∀ {x y : ℝ} {a b : ℤ}, |x| ≤ 2 ^ a → |y| ≤ 2 ^ b → |x * y| ≤ 2 ^ (a + b) := fun hx hy =>
    (pm hx hy).trans (le_of_eq (pm' _ _))
  have hrnd : ∀ {x r : ℝ} {n : ℤ}, 0 ≤ n → |x| ≤ 2 ^ n → |r - x| ≤ 1 / 2 ^ 52 * |x| + 2 * η →
      |r| ≤ 2 ^ (n + 1) := fun hn hx hr => by
    have a := abs_le_of_sub hr
    have b := one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    rw [zpow_add_one₀ (by norm_num)]; linarith only [a, b, hx, tiny]
  have up : ∀ {x : ℝ} {a b : ℤ}, a ≤ b → |x| ≤ 2 ^ a → |x| ≤ 2 ^ b := fun h hx => hx.trans (pw h)
  -- `q`, `a`, `b`, `t`
  have q0 := hmul h1 br
  obtain ⟨fq, vq⟩ := mulM_spec m fh fr (up (by norm_num) q0)
  have eq := rnd (val h * val (qxR m D))
  rw [← vq] at eq
  have bq := hrnd (by norm_num) q0 eq
  change Fin64 (qxQ m h D) at fq
  change |val (qxQ m h D) - _| ≤ _ at eq
  change |val (qxQ m h D)| ≤ _ at bq
  have ea : val (-(qxQ m h D)) * val D + val h = val h - val (qxQ m h D) * val D := by
    rw [val_neg fq]; ring
  have ba : |val (-(qxQ m h D)) * val D + val h| ≤ 2 ^ (883 : ℤ) := by
    have bq' : |val (-(qxQ m h D))| ≤ 2 ^ (492 : ℤ) := by
      rw [val_neg fq, abs_neg]; exact up (by norm_num) bq
    exact hadd (n := 882) (hmul bq' D1) (up (by norm_num) h1)
  obtain ⟨fa, va⟩ := fmaM_val m (neg_fin fq) fD fh (up (by norm_num) ba)
  have ea' := rnd (val (-(qxQ m h D)) * val D + val h)
  rw [← va] at ea'
  have bA := hrnd (by norm_num) ba ea'
  rw [ea] at ea'
  have l1 : |val l| ≤ 2 ^ (884 : ℤ) :=
    (by linarith only [hl, ah] : |val l| ≤ |val h|).trans (up (by norm_num) h1)
  have bb := hadd bA l1
  obtain ⟨fb, vb⟩ := addM_spec m fa fl (up (by norm_num) bb)
  have eb := rnd (val (ExecFloat.Binary.fma (-(qxQ m h D)) D h m) + val l)
  rw [← vb] at eb
  have bB := hrnd (by norm_num) bb eb
  have bt' : |val (ExecFloat.Binary.add (ExecFloat.Binary.fma (-(qxQ m h D)) D h m) l m) * val (qxR m D)| ≤
      2 ^ (1023 : ℤ) := by
    -- `a + l` is small: at most `|h|`
    have qD : |val (qxQ m h D) * val D - val h| ≤ 1 / 2 ^ 50 * |val h| :=
      (qx_real (b := val (ExecFloat.Binary.add (ExecFloat.Binary.fma (-(qxQ m h D)) D h m) l m))
        (t := val (ExecFloat.Binary.add (ExecFloat.Binary.fma (-(qxQ m h D)) D h m) l m) * val (qxR m D))
        aD hl E1 E2 riD eq ea' eb (by rw [sub_self, abs_zero]; positivity)).2.2
    have h2 : |val (ExecFloat.Binary.add (ExecFloat.Binary.fma (-(qxQ m h D)) D h m) l m)| ≤ |val h| := by
      have k1 := abs_le_of_sub eb
      have k2 := abs_le_of_sub ea'
      have k3 := abs_add_le (val (ExecFloat.Binary.fma (-(qxQ m h D)) D h m)) (val l)
      rw [abs_sub_comm] at qD
      linarith only [k1, k2, k3, qD, hl, E1, ah]
    exact up (by norm_num) (hmul (h2.trans h1) br)
  obtain ⟨ft, vt⟩ := mulM_spec m fb fr bt'
  have et := rnd (val (ExecFloat.Binary.add (ExecFloat.Binary.fma (-(qxQ m h D)) D h m) l m) * val (qxR m D))
  rw [← vt] at et
  obtain ⟨k1, k2, k3⟩ := qx_real aD hl E1 E2 riD eq ea' eb et
  change Fin64 (qxT m h l D) at ft
  change |(val (qxQ m h D) + val (qxT m h l D)) * val D - _| ≤ _ at k1
  change |val (qxT m h l D) * val D| ≤ _ at k2
  -- the faithful sum
  have qlo : 999 / 1000 * |val h| ≤ |val (qxQ m h D) * val D| := by
    have := abs_sub_abs_le_abs_sub (val h) (val (qxQ m h D) * val D)
    rw [abs_sub_comm] at this; linarith only [this, k3, ah]
  have vD : |val h| ≤ 1001 / 1000 * |v * val D| := by
    have a := abs_sub_abs_le_abs_sub (val h + val l) (v * val D)
    have b := abs_sub (val h + val l) (val l)
    rw [add_sub_cancel_right] at b
    linarith only [a, b, he, hl, abs_nonneg (v * val D)]
  have vlo : (2 : ℝ) ^ (-491 : ℤ) ≤ |v| := by
    have a : (2 : ℝ) ^ (-101 : ℤ) ≤ |v| * 2 ^ (390 : ℤ) := by
      have b := mul_le_mul_of_nonneg_left D1 (abs_nonneg v)
      have c : 2 * (2 : ℝ) ^ (-101 : ℤ) = 2 ^ (-100 : ℤ) := by rw [← zpow_one_add₀ (by norm_num)]; norm_num
      rw [abs_mul] at vD
      linarith only [h0, vD, b, c, two_zpow_pos (-101), mul_nonneg (abs_nonneg v) (abs_nonneg (val D))]
    have b := mul_le_mul_of_nonneg_right a (two_zpow_pos (-390)).le
    rw [mul_assoc, pm', pm'] at b
    norm_num at b ⊢; exact b
  refine fixDD_faithful hm fq ft ?_ (up (by norm_num) bq) ?_ ((pw (by norm_num)).trans vlo) ?_
  · have a : (2 : ℝ) ^ (-101 : ℤ) ≤ |val (qxQ m h D)| * 2 ^ (390 : ℤ) := by
      have b := mul_le_mul_of_nonneg_left D1 (abs_nonneg (val (qxQ m h D)))
      have c : 2 * (2 : ℝ) ^ (-101 : ℤ) = 2 ^ (-100 : ℤ) := by rw [← zpow_one_add₀ (by norm_num)]; norm_num
      rw [abs_mul] at qlo
      linarith only [h0, qlo, b, c, ah]
    have b := mul_le_mul_of_nonneg_right a (two_zpow_pos (-390)).le
    rw [mul_assoc, pm', pm'] at b
    refine (pw (show (-1000 : ℤ) ≤ -101 + -390 by norm_num)).trans (b.trans (le_of_eq ?_))
    norm_num
  · refine le_of_mul_le_mul_right ?_ aD
    rw [div_mul_eq_mul_div, ← abs_mul, ← abs_mul]; linarith only [k2, qlo, ah]
  · refine le_of_mul_le_mul_right ?_ aD
    rw [← abs_mul, mul_assoc, ← abs_mul, sub_mul]
    have a := abs_sub_le ((val (qxQ m h D) + val (qxT m h l D)) * val D) (val h + val l) (v * val D)
    linarith only [a, k1, he, vD, abs_nonneg (v * val D)]

end Mathri.Special.F64
