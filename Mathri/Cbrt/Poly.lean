/-
The polynomial of `cbrtf` and `cbrt` in any rounding mode: `cbPolyM m t` is within `2^-50` of `Data.poly t`
for `|t| ≤ 300/65536` (`polyM_err`), through `mulE` and `addE`, which carry an error bound and a
magnitude bound through one operation.
-/
module

public import Mathri.Cbrt.Kernel
public import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Cbrt

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

section
variable (m : Mode) {a b : Binary64} {A B ea eb MA MB : ℝ}

/-- One product: an error and a magnitude bound in, an error bound out. -/
theorem mulE (fa : Fin64 a) (fb : Fin64 b) (ha : |val a - A| ≤ ea) (hb : |val b - B| ≤ eb)
    (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hs : (MA + ea) * (MB + eb) ≤ 2 ^ 64) :
    Fin64 (mul64M m a b) ∧ |val (mul64M m a b) - A * B| ≤
      MA * eb + MB * ea + ea * eb + 2 * u * ((MA + ea) * (MB + eb)) + 2 * η := by
  have ea0 : 0 ≤ ea := (abs_nonneg _).trans ha
  have eb0 : 0 ≤ eb := (abs_nonneg _).trans hb
  have hMA : 0 ≤ MA := (abs_nonneg _).trans hA
  have hMB : 0 ≤ MB := (abs_nonneg _).trans hB
  have ha' : |val a| ≤ MA + ea := by
    have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, ha, hA]
  have hb' : |val b| ≤ MB + eb := by
    have := abs_sub_abs_le_abs_sub (val b) B; linarith only [this, hb, hB]
  obtain ⟨f, e, -⟩ := rm_mul m fa fb ha' hb' hs
  refine ⟨f, ?_⟩
  have hp : |val a * val b| ≤ (MA + ea) * (MB + eb) := by
    rw [abs_mul]; exact mul_le_mul ha' hb' (abs_nonneg _) (by linarith only [hMA, ea0])
  have hd : |val a * val b - A * B| ≤ MA * eb + MB * ea + ea * eb := by
    have e1 : val a * val b - A * B = A * (val b - B) + B * (val a - A) + (val a - A) * (val b - B) := by
      ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul hA hb (abs_nonneg _) hMA
    · rw [abs_mul]; exact mul_le_mul hB ha (abs_nonneg _) hMB
    · rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ea0
  have h2 : 2 * u * |val a * val b| ≤ 2 * u * ((MA + ea) * (MB + eb)) :=
    mul_le_mul_of_nonneg_left hp (by norm_num)
  calc |val (mul64M m a b) - A * B|
      ≤ |val (mul64M m a b) - val a * val b| + |val a * val b - A * B| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [e, hd, h2]

/-- One sum: an error and a magnitude bound in, an error bound out. -/
theorem addE (fa : Fin64 a) (fb : Fin64 b) (ha : |val a - A| ≤ ea) (hb : |val b - B| ≤ eb)
    (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hs : MA + ea + (MB + eb) ≤ 2 ^ 64) :
    Fin64 (add64M m a b) ∧ |val (add64M m a b) - (A + B)| ≤
      ea + eb + 2 * u * (MA + ea + (MB + eb)) + 2 * η := by
  have ha' : |val a| ≤ MA + ea := by
    have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, ha, hA]
  have hb' : |val b| ≤ MB + eb := by
    have := abs_sub_abs_le_abs_sub (val b) B; linarith only [this, hb, hB]
  obtain ⟨f, e, -⟩ := rm_add m fa fb ha' hb' hs
  refine ⟨f, ?_⟩
  have hp : |val a + val b| ≤ MA + ea + (MB + eb) := (abs_add_le _ _).trans (add_le_add ha' hb')
  have hd : |val a + val b - (A + B)| ≤ ea + eb := by
    rw [show val a + val b - (A + B) = (val a - A) + (val b - B) by ring]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  have h2 : 2 * u * |val a + val b| ≤ 2 * u * (MA + ea + (MB + eb)) :=
    mul_le_mul_of_nonneg_left hp (by norm_num)
  calc |val (add64M m a b) - (A + B)|
      ≤ |val (add64M m a b) - (val a + val b)| + |val a + val b - (A + B)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [e, hd, h2]

end

/-- A word that decodes to `q`. -/
private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) :
    Fin64 (f64w w) ∧ |val (f64w w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ |(q : ℝ)| := by
  obtain ⟨f, v⟩ := cbQ_spec h
  exact ⟨f, by rw [v, sub_self, abs_zero], le_rfl⟩

private theorem abs_q (q : ℚ) (B : ℚ) (h : |q| ≤ B) : |(q : ℝ)| ≤ (B : ℝ) := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

/-- **The polynomial in any mode.** -/
theorem polyM_err (m : Mode) {t : Binary64} (ft : Fin64 t) (htb : |val t| ≤ 300 / 65536) :
    Fin64 (cbPolyM m t) ∧ |val (cbPolyM m t) - Data.poly (val t)| ≤ 1 / 2 ^ 50 := by
  obtain ⟨f1, e1, -⟩ := coef Data.c1_q
  obtain ⟨f2, e2, -⟩ := coef Data.c2_q
  obtain ⟨f3, e3, -⟩ := coef Data.c3_q
  obtain ⟨f4, e4, -⟩ := coef Data.c4_q
  obtain ⟨f5, e5, -⟩ := coef Data.c5_q
  have b1 := abs_q Data.qC1 (1 / 3 + 1 / 2 ^ 40) (by unfold Data.qC1; norm_num [abs_le])
  have b2 := abs_q Data.qC2 (1 / 9) (by unfold Data.qC2; norm_num [abs_le])
  have b3 := abs_q Data.qC3 (62 / 1000) (by unfold Data.qC3; norm_num [abs_le])
  have b4 := abs_q Data.qC4 (42 / 1000) (by unfold Data.qC4; norm_num [abs_le])
  have b5 := abs_q Data.qC5 (31 / 1000) (by unfold Data.qC5; norm_num [abs_le])
  push_cast at b1 b2 b3 b4 b5
  obtain ⟨fo, vo⟩ := wOne64_spec
  have eo : |val (f64w wOne64) - 1| ≤ 0 := by rw [vo, sub_self, abs_zero]
  have et : |val t - val t| ≤ 0 := by rw [sub_self, abs_zero]
  have u0 : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have h0 : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  set T := val t
  -- t2 = t·t
  obtain ⟨ft2, et2⟩ := mulE m ft ft et et htb htb (by norm_num)
  rw [u0] at et2
  replace et2 : |val (mul64M m t t) - T * T| ≤ 1 / 2 ^ 67 := et2.trans (by linarith only [h0])
  have ht2 : |T * T| ≤ 21 / 1000000 := by
    rw [abs_mul]; nlinarith only [htb, abs_nonneg T]
  -- s1 = 1 + c1·t
  obtain ⟨fa1, ea1⟩ := mulE m f1 ft e1 et b1 htb (by norm_num)
  rw [u0] at ea1
  replace ea1 : |val (mul64M m (f64w Data.wC1) t) - Data.qC1 * T| ≤ 1 / 2 ^ 61 :=
    ea1.trans (by linarith only [h0])
  have ha1 : |(Data.qC1 : ℝ) * T| ≤ 16 / 10000 := by
    rw [abs_mul]
    have : ((1 : ℝ) / 3 + 1 / 2 ^ 40) * (300 / 65536) ≤ 16 / 10000 := by norm_num
    nlinarith only [b1, htb, abs_nonneg T, abs_nonneg (Data.qC1 : ℝ), this]
  have hone : |(1 : ℝ)| ≤ 1 := by norm_num
  obtain ⟨fs1, es1⟩ := addE m fo fa1 eo ea1 hone ha1 (by norm_num)
  rw [u0] at es1
  replace es1 : |val (add64M m (f64w wOne64) (mul64M m (f64w Data.wC1) t)) - (1 + Data.qC1 * T)|
      ≤ 10040 / 10000 / 2 ^ 52 := es1.trans (by linarith only [h0])
  have hs1 : |1 + (Data.qC1 : ℝ) * T| ≤ 10016 / 10000 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith only [ha1])
  -- s2 = s1 + c2·t2
  obtain ⟨fa2, ea2⟩ := mulE m f2 ft2 e2 et2 b2 ht2 (by norm_num)
  rw [u0] at ea2
  replace ea2 : |val (mul64M m (f64w Data.wC2) (mul64M m t t)) - Data.qC2 * (T * T)| ≤ 1 / 2 ^ 69 :=
    ea2.trans (by linarith only [h0])
  have ha2 : |(Data.qC2 : ℝ) * (T * T)| ≤ 3 / 1000000 := by
    rw [abs_mul]
    nlinarith only [b2, ht2, abs_nonneg (T * T), abs_nonneg (Data.qC2 : ℝ)]
  obtain ⟨fs2, es2⟩ := addE m fs1 fa2 es1 ea2 hs1 ha2 (by norm_num)
  rw [u0] at es2
  replace es2 := es2.trans (show _ ≤ 20060 / 10000 / 2 ^ 52 by linarith only [h0])
  have hs2 : |1 + (Data.qC1 : ℝ) * T + Data.qC2 * (T * T)| ≤ 10017 / 10000 :=
    (abs_add_le _ _).trans (by linarith only [hs1, ha2])
  -- t3 = t2·t
  obtain ⟨ft3, et3⟩ := mulE m ft2 ft et2 et ht2 htb (by norm_num)
  rw [u0] at et3
  replace et3 : |val (mul64M m (mul64M m t t) t) - T * T * T| ≤ 1 / 2 ^ 74 :=
    et3.trans (by linarith only [h0])
  have ht3 : |T * T * T| ≤ 1 / 10000000 := by
    rw [abs_mul]; nlinarith only [ht2, htb, abs_nonneg T, abs_nonneg (T * T)]
  -- b4 = (c3 + c4·t) + c5·t2
  obtain ⟨fb1, eb1⟩ := mulE m f4 ft e4 et b4 htb (by norm_num)
  rw [u0] at eb1
  replace eb1 : |val (mul64M m (f64w Data.wC4) t) - Data.qC4 * T| ≤ 1 / 2 ^ 64 :=
    eb1.trans (by linarith only [h0])
  have hb1 : |(Data.qC4 : ℝ) * T| ≤ 2 / 10000 := by
    rw [abs_mul]; nlinarith only [b4, htb, abs_nonneg T, abs_nonneg (Data.qC4 : ℝ)]
  obtain ⟨fb2, eb2⟩ := addE m f3 fb1 e3 eb1 b3 hb1 (by norm_num)
  rw [u0] at eb2
  replace eb2 := eb2.trans (show _ ≤ 1 / 2 ^ 55 by linarith only [h0])
  have hb2 : |(Data.qC3 : ℝ) + Data.qC4 * T| ≤ 623 / 10000 :=
    (abs_add_le _ _).trans (by linarith only [b3, hb1])
  obtain ⟨fb3, eb3⟩ := mulE m f5 ft2 e5 et2 b5 ht2 (by norm_num)
  rw [u0] at eb3
  replace eb3 : |val (mul64M m (f64w Data.wC5) (mul64M m t t)) - Data.qC5 * (T * T)| ≤ 1 / 2 ^ 71 :=
    eb3.trans (by linarith only [h0])
  have hb3 : |(Data.qC5 : ℝ) * (T * T)| ≤ 1 / 1000000 := by
    rw [abs_mul]; nlinarith only [b5, ht2, abs_nonneg (T * T), abs_nonneg (Data.qC5 : ℝ)]
  obtain ⟨fb4, eb4⟩ := addE m fb2 fb3 eb2 eb3 hb2 hb3 (by norm_num)
  rw [u0] at eb4
  replace eb4 := eb4.trans (show _ ≤ 1 / 2 ^ 54 by linarith only [h0])
  have hb4 : |(Data.qC3 : ℝ) + Data.qC4 * T + Data.qC5 * (T * T)| ≤ 624 / 10000 :=
    (abs_add_le _ _).trans (by linarith only [hb2, hb3])
  -- h = t3·b4, Q = s2 + h
  obtain ⟨fh, eh⟩ := mulE m ft3 fb4 et3 eb4 ht3 hb4 (by norm_num)
  rw [u0] at eh
  replace eh := eh.trans (show _ ≤ 1 / 2 ^ 76 by linarith only [h0])
  have hh : |T * T * T * ((Data.qC3 : ℝ) + Data.qC4 * T + Data.qC5 * (T * T))| ≤ 1 / 100000000 := by
    rw [abs_mul]; nlinarith only [ht3, hb4, abs_nonneg (T * T * T),
      abs_nonneg ((Data.qC3 : ℝ) + Data.qC4 * T + Data.qC5 * (T * T))]
  obtain ⟨fQ, eQ⟩ := addE m fs2 fh es2 eh hs2 hh (by norm_num)
  rw [u0] at eQ
  refine ⟨fQ, ?_⟩
  have hp : Data.poly T = 1 + (Data.qC1 : ℝ) * T + Data.qC2 * (T * T) +
      T * T * T * ((Data.qC3 : ℝ) + Data.qC4 * T + Data.qC5 * (T * T)) := by
    unfold Data.poly; ring
  rw [hp]
  exact eQ.trans (by linarith only [h0])

end Mathri.Cbrt
