/-
Relative errors of positive binary64 values in every rounding mode, in units of `2^-51` (`ApM`), and with them
the sums of the binary32 `trigamma` (`sumM`, `asyM`: `sumF` and `asyF` in a mode): `asy_ap`, `sum_ap`.
-/
module

public import Mathri.Special.Trigamma.F32.P0.Fn
public import Mathri.Special.Trigamma.Spec
public import Mathri.Special.Trigamma.Real
public import Mathri.F64.Mode
public import Mathri.F64.ModeDiv

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Trigamma

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## Errors in a mode -/

/-- `a` is finite and within `k·2^-51·A` of `A > 0`, and `A` is far from the ends of the range. -/
structure ApM (k : ℕ) (a : Binary64) (A : ℝ) : Prop where
  fin : Fin64 a
  lo : 1 / 2 ^ 600 ≤ A
  hi : A ≤ 2 ^ 600
  err : |val a - A| ≤ k / 2 ^ 51 * A

variable {k j : ℕ} {a b : Binary64} {A B : ℝ}

theorem ApM.pos (h : ApM k a A) : 0 < A := lt_of_lt_of_le (by positivity) h.lo

theorem ApM.mono (h : ApM k a A) (hk : k ≤ j) : ApM j a A :=
  ⟨h.fin, h.lo, h.hi, h.err.trans (by
    have : (k : ℝ) ≤ j := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) h.pos.le)⟩

theorem apm_exact (f : Fin64 a) (hv : val a = A) (lo : 1 / 2 ^ 600 ≤ A) (hi : A ≤ 2 ^ 600) :
    ApM 0 a A := ⟨f, lo, hi, by rw [hv]; simp⟩

theorem apm_const {w : ℕ} {q : ℚ} (h : decodes w q = true) (hA : |(q : ℝ) - A| ≤ 1 / 2 ^ 51 * A)
    (lo : 1 / 2 ^ 600 ≤ A) (hi : A ≤ 2 ^ 600) : ApM 1 (ExecFloat.Binary.ofNatBits w) A := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, lo, hi, by rw [v]; simpa using hA⟩

/-- One rounding. -/
private theorem rnd_ap (m : Mode) {z R n : ℝ} (hm : n ≤ 4096) (hz : |z - R| ≤ n / 2 ^ 51 * R)
    (lo : 1 / 2 ^ 600 ≤ R) : |Model.roundAt fmt z m - R| ≤ (n + 1) / 2 ^ 51 * R := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) lo
  have h := roundAtM_err m z
  have hη : η ≤ 1 / 2 ^ 60 * R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [show (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 600) = 2 ^ (-660 : ℤ) by
      rw [one_div_mul_one_div, ← pow_add, zpow_neg, one_div]; rfl]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hz2 : |z| ≤ 5 / 4 * R := by
    have h1 := abs_sub_abs_le_abs_sub z R
    rw [abs_of_pos hR] at h1
    have h2 : n / 2 ^ 51 * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right (by linarith only [hm]) hR.le
    linarith only [h1, h2, hz]
  rw [show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num] at h
  have h3 := abs_add_le (Model.roundAt fmt z m - z) (z - R)
  rw [show Model.roundAt fmt z m - z + (z - R) = Model.roundAt fmt z m - R by ring] at h3
  have e : (n + 1) / 2 ^ 51 * R = n / 2 ^ 51 * R + 1 / 2 ^ 51 * R := by ring
  rw [e]
  linarith only [h, h3, hη, hz2, hz, hR]

private theorem fin_bd {z R n : ℝ} (hm : n ≤ 4096) (hz : |z - R| ≤ n / 2 ^ 51 * R)
    (lo : 1 / 2 ^ 600 ≤ R) (hi : R ≤ 2 ^ 600) : |z| ≤ 2 ^ (1023 : ℤ) := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) lo
  have h1 := abs_sub_abs_le_abs_sub z R
  rw [abs_of_pos hR] at h1
  have h2 : n / 2 ^ 51 * R ≤ 1 * R := mul_le_mul_of_nonneg_right (by linarith only [hm]) hR.le
  have h3 : |z| ≤ 2 ^ 601 := by rw [pow_succ]; linarith only [h1, h2, hz, hi]
  refine h3.trans ?_
  rw [show (2 : ℝ) ^ 601 = 2 ^ (601 : ℤ) from rfl]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem ApM.add (m : Mode) (h : ApM k a A) (h' : ApM k b B) (hk : k ≤ 1000) (hi : A + B ≤ 2 ^ 600) :
    ApM (k + 1) (add64M m a b) (A + B) := by
  have hk' : (k : ℝ) ≤ 4096 := by exact_mod_cast hk.trans (by norm_num)
  have lo : 1 / 2 ^ 600 ≤ A + B := by linarith only [h.lo, h'.pos]
  have hz : |val a + val b - (A + B)| ≤ (k : ℝ) / 2 ^ 51 * (A + B) := by
    have := abs_add_le (val a - A) (val b - B)
    rw [show val a - A + (val b - B) = val a + val b - (A + B) by ring] at this
    linarith only [this, h.err, h'.err]
  obtain ⟨f, v⟩ := addM_spec m h.fin h'.fin (fin_bd hk' hz lo hi)
  exact ⟨f, lo, hi, by
    change |val (ExecFloat.Binary.add a b m) - _| ≤ _
    rw [v]; push_cast; exact rnd_ap m hk' hz lo⟩

theorem ApM.mul (m : Mode) (h : ApM k a A) (h' : ApM j b B) (hk : k ≤ 1000) (hj : j ≤ 1000)
    (lo : 1 / 2 ^ 600 ≤ A * B) (hi : A * B ≤ 2 ^ 600) : ApM (k + j + 2) (mul64M m a b) (A * B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hj' : (j : ℝ) ≤ 1000 := by exact_mod_cast hj
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hA := h.pos
  have hB := h'.pos
  have hz : |val a * val b - A * B| ≤ ((k : ℝ) + j + 1) / 2 ^ 51 * (A * B) := by
    have e : val a * val b - A * B = (val a - A) * (val b - B) + (val a - A) * B + A * (val b - B) := by
      ring
    have t1 : |(val a - A) * (val b - B)| ≤ (k / 2 ^ 51 * A) * (j / 2 ^ 51 * B) := by
      rw [abs_mul]; exact mul_le_mul h.err h'.err (abs_nonneg _) (by positivity)
    have t2 : |(val a - A) * B| ≤ k / 2 ^ 51 * A * B := by
      rw [abs_mul, abs_of_pos hB]; exact mul_le_mul_of_nonneg_right h.err hB.le
    have t3 : |A * (val b - B)| ≤ A * (j / 2 ^ 51 * B) := by
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left h'.err hA.le
    have t4 : ((k : ℝ) / 2 ^ 51 * A) * (j / 2 ^ 51 * B) ≤ 1 / 2 ^ 51 * (A * B) := by
      have hkj : (k : ℝ) * j ≤ 1000 * 1000 := mul_le_mul hk' hj' hj0 (by norm_num)
      have : (k : ℝ) / 2 ^ 51 * (j / 2 ^ 51) ≤ 1 / 2 ^ 51 := by
        have e2 : (k : ℝ) / 2 ^ 51 * (j / 2 ^ 51) = k * j / 2 ^ 102 := by ring
        rw [e2]; linarith only [hkj]
      have := mul_le_mul_of_nonneg_right this (mul_pos hA hB).le
      linarith only [this]
    rw [e]
    have a1 := abs_add_le ((val a - A) * (val b - B) + (val a - A) * B) (A * (val b - B))
    have a2 := abs_add_le ((val a - A) * (val b - B)) ((val a - A) * B)
    have e3 : ((k : ℝ) + j + 1) / 2 ^ 51 * (A * B) =
      k / 2 ^ 51 * A * B + A * (j / 2 ^ 51 * B) + 1 / 2 ^ 51 * (A * B) := by ring
    rw [e3]
    linarith only [a1, a2, t1, t2, t3, t4]
  have hm : (k : ℝ) + j + 1 ≤ 4096 := by linarith only [hk', hj']
  obtain ⟨f, v⟩ := mulM_spec m h.fin h'.fin (fin_bd hm hz lo hi)
  refine ⟨f, lo, hi, ?_⟩
  change |val (ExecFloat.Binary.mul a b m) - _| ≤ _
  rw [v]
  have := rnd_ap m hm hz lo
  push_cast
  rwa [show (k : ℝ) + j + 2 = k + j + 1 + 1 by ring]

/-- A difference with `B ≤ A/2`. -/
theorem ApM.sub (m : Mode) (h : ApM k a A) (h' : ApM k b B) (hk : k ≤ 1000) (hB : 2 * B ≤ A) :
    ApM (3 * k + 1) (sub64M m a b) (A - B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have lo : 1 / 2 ^ 600 ≤ A - B := by linarith only [h'.lo, hB]
  have hi : A - B ≤ 2 ^ 600 := by linarith only [h.hi, h'.pos]
  have hz : |val a - val b - (A - B)| ≤ (3 * (k : ℝ)) / 2 ^ 51 * (A - B) := by
    have := abs_sub (val a - A) (val b - B)
    rw [show val a - A - (val b - B) = val a - val b - (A - B) by ring] at this
    have h2 : (k : ℝ) / 2 ^ 51 * (A + B) ≤ k / 2 ^ 51 * (3 * (A - B)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hB]) (by positivity)
    have e : 3 * (k : ℝ) / 2 ^ 51 * (A - B) = k / 2 ^ 51 * (3 * (A - B)) := by ring
    rw [e]
    linarith only [this, h.err, h'.err, h2]
  have hm : 3 * (k : ℝ) ≤ 4096 := by linarith only [hk']
  obtain ⟨f, v⟩ := subM_spec m h.fin h'.fin (fin_bd hm hz lo hi)
  exact ⟨f, lo, hi, by
    change |val (ExecFloat.Binary.sub a b m) - _| ≤ _
    rw [v]; push_cast; exact rnd_ap m hm hz lo⟩

/-- A reciprocal. -/
theorem ApM.inv (m : Mode) (h : ApM k b B) (hk : k ≤ 1000) (h1 : Fin64 a) (v1 : val a = 1) :
    ApM (k + 2) (div64M m a b) (1 / B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hB := h.pos
  have lo : 1 / 2 ^ 600 ≤ 1 / B := one_div_le_one_div_of_le hB h.hi
  have hi : 1 / B ≤ 2 ^ 600 := by
    rw [div_le_iff₀ hB]
    have := mul_le_mul_of_nonneg_left h.lo (by positivity : (0 : ℝ) ≤ 2 ^ 600)
    rwa [mul_one_div_cancel (by positivity)] at this
  obtain ⟨e1, e2⟩ := abs_le.1 h.err
  have hs : (k : ℝ) / 2 ^ 51 ≤ 1000 / 2 ^ 51 := by linarith only [hk']
  have hs2 := mul_le_mul_of_nonneg_right hs hB.le
  have hb : (1 - 1000 / 2 ^ 51) * B ≤ val b := by linarith only [e1, hs2]
  have hb0 : 0 < val b := lt_of_lt_of_le (mul_pos (by norm_num) hB) hb
  have hz : |val a / val b - 1 / B| ≤ ((k : ℝ) + 1) / 2 ^ 51 * (1 / B) := by
    have e : val a / val b - 1 / B = (B - val b) / val b * (1 / B) := by rw [v1]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / B), abs_div, abs_of_pos hb0]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hb0, abs_sub_comm]
    have h3 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 ^ 51)
    refine h.err.trans (le_trans ?_ h3)
    have e3 : ((k : ℝ) + 1) / 2 ^ 51 * ((1 - 1000 / 2 ^ 51) * B) =
        k / 2 ^ 51 * B + (1 - (k + 1) * 1000 / 2 ^ 51) / 2 ^ 51 * B := by ring
    rw [e3]
    have : 0 ≤ (1 - ((k : ℝ) + 1) * 1000 / 2 ^ 51) / 2 ^ 51 * B :=
      mul_nonneg (by linarith only [hk']) hB.le
    linarith only [this]
  have hm : (k : ℝ) + 1 ≤ 4096 := by linarith only [hk']
  obtain ⟨f, v⟩ := divM_spec m h1 h.fin hb0.ne' (fin_bd hm hz lo hi)
  refine ⟨f, lo, hi, ?_⟩
  change |val (ExecFloat.Binary.div a b m) - _| ≤ _
  rw [v]
  have := rnd_ap m hm hz lo
  push_cast
  rwa [show (k : ℝ) + 2 = k + 1 + 1 by ring]

/-- A quotient. -/
theorem ApM.div (m : Mode) (h : ApM k a A) (h' : ApM j b B) (hk : k ≤ 1000) (hj : j ≤ 1000)
    (lo : 1 / 2 ^ 600 ≤ A / B) (hi : A / B ≤ 2 ^ 600) :
    ApM (k + j + 3) (div64M m a b) (A / B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hj' : (j : ℝ) ≤ 1000 := by exact_mod_cast hj
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hA := h.pos
  have hB := h'.pos
  have hq : 0 < A / B := div_pos hA hB
  obtain ⟨e1, e2⟩ := abs_le.1 h'.err
  have hs2 := mul_le_mul_of_nonneg_right (show (j : ℝ) / 2 ^ 51 ≤ 1000 / 2 ^ 51 by linarith only [hj']) hB.le
  have hb : (1 - 1000 / 2 ^ 51) * B ≤ val b := by linarith only [e1, hs2]
  have hb0 : 0 < val b := lt_of_lt_of_le (mul_pos (by norm_num) hB) hb
  have hz : |val a / val b - A / B| ≤ ((k : ℝ) + j + 2) / 2 ^ 51 * (A / B) := by
    have e : val a / val b - A / B = ((val a - A) - A / B * (val b - B)) / val b := by field_simp; ring
    rw [e, abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
    have t1 := abs_sub (val a - A) (A / B * (val b - B))
    rw [abs_mul, abs_of_pos hq] at t1
    have t2 := mul_le_mul_of_nonneg_left h'.err hq.le
    have t3 : A / B * (j / 2 ^ 51 * B) = j / 2 ^ 51 * A := by field_simp
    have t4 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((k : ℝ) + j + 2) / 2 ^ 51 * (A / B))
    have t5 : ((k : ℝ) + j + 2) / 2 ^ 51 * (A / B) * ((1 - 1000 / 2 ^ 51) * B) =
        (k / 2 ^ 51 + j / 2 ^ 51 + (2 - (k + j + 2) * 1000 / 2 ^ 51) / 2 ^ 51) * A := by field_simp; ring
    have t6 : 0 ≤ (2 - ((k : ℝ) + j + 2) * 1000 / 2 ^ 51) / 2 ^ 51 * A :=
      mul_nonneg (by linarith only [hk', hj']) hA.le
    rw [t3] at t2
    rw [t5] at t4
    linarith only [t1, t2, t4, t6, h.err]
  have hm : (k : ℝ) + j + 2 ≤ 4096 := by linarith only [hk', hj']
  obtain ⟨f, v⟩ := divM_spec m h.fin h'.fin hb0.ne' (fin_bd hm hz lo hi)
  refine ⟨f, lo, hi, ?_⟩
  change |val (ExecFloat.Binary.div a b m) - _| ≤ _
  rw [v]
  have := rnd_ap m hm hz lo
  push_cast
  rwa [show (k : ℝ) + j + 3 = k + j + 2 + 1 by ring]

/-! ## The model in a mode -/

section
variable (m : Mode)

/-- `polF` in the mode `m`. -/
def polM (w q : Binary64) : Binary64 :=
  add64M m (add64M m w (mul64M m q (c64 k2))) (mul64M m (mul64M m w q)
    (sub64M m (c64 k6) (mul64M m q (sub64M m (c64 k30) (mul64M m q (c64 k42))))))

def asyM (z : Binary64) : Binary64 :=
  polM m (div64M m (c64 k1) z) (mul64M m (div64M m (c64 k1) z) (div64M m (c64 k1) z))

/-- `quoF` in the mode `m`. -/
def quoM (t a b : Binary64) (c₁ c₂ c₃ : Nat) : Binary64 :=
  div64M m (add64M m (mul64M m (add64M m (mul64M m t (c64 (kc 0))) (c64 c₁)) (mul64M m t t))
      (add64M m (mul64M m t (c64 c₂)) (c64 c₃)))
    (mul64M m (mul64M m a b) (mul64M m a b))

/-- `eightF` in the mode `m`. -/
def eightM (t : Binary64) : Binary64 :=
  add64M m (quoM m t t (add64M m t (c64 (kc 8))) (kc 1) (kc 2) (kc 3))
    (quoM m t (add64M m t (c64 (kc 9))) (add64M m t (c64 (kc 10))) (kc 4) (kc 5) (kc 6))

/-- `sumF` in the mode `m`. -/
def sumM (x : Binary64) : Binary64 :=
  add64M m (eightM m (mul64M m x (add64M m x (c64 (kc 7))))) (asyM m (add64M m x (c64 k8)))

end

private theorem one64 : Fin64 (c64 k1) ∧ val (c64 k1) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := k1) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem small600 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 300 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem big600 : (2 : ℝ) ^ 300 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- **The series**, for `z` between `8` and `2^129`. -/
theorem asy_ap (m : Mode) {z : Binary64} {Z : ℝ} (h : ApM 2 z Z) (h8 : 8 ≤ Z) (hi : Z ≤ 2 ^ 129) :
    ApM 177 (asyM m z) (G Z) := by
  obtain ⟨f1, v1⟩ := one64
  have hZ : 0 < Z := h.pos
  have hw := (h.inv m (by norm_num) f1 v1).mono (show _ ≤ 4 by norm_num)
  have w1 : 1 / Z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
  have w0 : 1 / 2 ^ 129 ≤ 1 / Z := one_div_le_one_div_of_le hZ hi
  have eG : G Z = (1 / Z + 1 / Z * (1 / Z) * (1 / 2)) + 1 / Z * (1 / Z * (1 / Z)) * (1 / 6 - 1 / Z * (1 / Z) *
      (1 / 30 - 1 / Z * (1 / Z) * (1 / 42))) := by
    unfold G; field_simp; ring
  rw [eG]
  unfold asyM polM
  generalize 1 / Z = W at hw w1 w0 ⊢
  generalize div64M m (c64 k1) z = w at hw ⊢
  have hW : 0 < W := hw.pos
  have s6 := small600
  have b6 := big600
  have q1 : W * W ≤ 1 / 64 := by
    have := mul_le_mul w1 w1 hW.le (by norm_num); linarith only [this]
  have q0 : 1 / 2 ^ 258 ≤ W * W := by
    have := mul_le_mul w0 w0 (by positivity) hW.le
    rwa [one_div_mul_one_div, ← pow_add] at this
  have b300 : (2 : ℝ) ≤ 2 ^ 300 := by norm_num
  have hq := (hw.mul m hw (by norm_num) (by norm_num)
    (by linarith only [s6, q0, show (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 by norm_num])
    (by linarith only [b6, q1, b300])).mono (show _ ≤ 10 by norm_num)
  generalize W * W = Q at hq q1 q0 ⊢
  generalize mul64M m w w = q at hq ⊢
  have hQ : 0 < Q := hq.pos
  have lo0 : ∀ {r : ℝ}, 1 / 1000 ≤ r → 1 / 2 ^ 600 ≤ r := fun h =>
    s6.trans (le_trans (by norm_num) h)
  have hi0 : ∀ {r : ℝ}, r ≤ 2 → r ≤ 2 ^ 600 := fun h => h.trans (b300.trans b6)
  have c42 : ApM 1 (c64 k42) (1 / 42) := apm_const (q := 6862628003612184 / 2 ^ 58)
    (by decide +kernel) (by push_cast; rw [abs_le]; constructor <;> norm_num)
    (lo0 (by norm_num)) (hi0 (by norm_num))
  have c30 : ApM 1 (c64 k30) (1 / 30) := apm_const (q := 4803839602528529 / 2 ^ 57)
    (by decide +kernel) (by push_cast; rw [abs_le]; constructor <;> norm_num)
    (lo0 (by norm_num)) (hi0 (by norm_num))
  have c6 : ApM 1 (c64 k6) (1 / 6) := apm_const (q := 6004799503160661 / 2 ^ 55)
    (by decide +kernel) (by push_cast; rw [abs_le]; constructor <;> norm_num)
    (lo0 (by norm_num)) (hi0 (by norm_num))
  have c2 : ApM 1 (c64 k2) (1 / 2) := apm_const (q := 1 / 2)
    (by decide +kernel) (by push_cast; norm_num) (lo0 (by norm_num)) (hi0 (by norm_num))
  have t : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 * (1 / 42) := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 * (1 / 40) := by norm_num
  -- `Q/42 ≤ 1/2688`
  have a1 := hq.mul m c42 (by norm_num) (by norm_num) (by linarith only [q0, s6, t])
    (hi0 (by linarith only [q1]))
  have a2 := (c30.mono (show 1 ≤ 13 by norm_num)).sub m (a1.mono (by norm_num)) (by norm_num)
    (by linarith only [q1])
  have b2 : 1 / 40 ≤ 1 / 30 - Q * (1 / 42) ∧ 1 / 30 - Q * (1 / 42) ≤ 1 / 30 :=
    ⟨by linarith only [q1], by linarith only [hQ]⟩
  generalize 1 / 30 - Q * (1 / 42) = B at a2 b2 ⊢
  generalize sub64M m (c64 k30) (mul64M m q (c64 k42)) = b at a2 ⊢
  have m1 : 1 / 2 ^ 258 * (1 / 40) ≤ Q * B := mul_le_mul q0 b2.1 (by norm_num) hQ.le
  have m2 : Q * B ≤ 1 / 64 * (1 / 30) := mul_le_mul q1 b2.2 (by linarith only [b2.1]) (by norm_num)
  have a3 := hq.mul m a2 (by norm_num) (by norm_num) (by linarith only [m1, s6, t2])
    (hi0 (by linarith only [m2]))
  have a4 := (c6.mono (show 1 ≤ 52 by norm_num)).sub m (a3.mono (by norm_num)) (by norm_num)
    (by linarith only [m2])
  have b4 : 1 / 8 ≤ 1 / 6 - Q * B ∧ 1 / 6 - Q * B ≤ 1 / 6 := by
    have : 0 < Q * B := lt_of_lt_of_le (by positivity) m1
    exact ⟨by linarith only [m2], by linarith only [this]⟩
  generalize 1 / 6 - Q * B = C at a4 b4 ⊢
  generalize sub64M m (c64 k6) (mul64M m q b) = c at a4 ⊢
  have s400 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 400 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have n1 : 1 / 2 ^ 129 * (1 / 2 ^ 258) ≤ W * Q := mul_le_mul w0 q0 (by positivity) hW.le
  have n2 : W * Q ≤ 1 / 8 * (1 / 64) := mul_le_mul w1 q1 hQ.le (by norm_num)
  have a5 := hw.mul m hq (by norm_num) (by norm_num)
    (by linarith only [n1, s400, show (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 129 * (1 / 2 ^ 258) by norm_num])
    (hi0 (by linarith only [n2]))
  have hP : 0 < W * Q := a5.pos
  generalize W * Q = P at a5 n1 n2 hP ⊢
  generalize mul64M m w q = p at a5 ⊢
  have p1 : 1 / 2 ^ 129 * (1 / 2 ^ 258) * (1 / 8) ≤ P * C := mul_le_mul n1 b4.1 (by norm_num) hP.le
  have p2 : P * C ≤ 1 / 8 * (1 / 64) * (1 / 6) := mul_le_mul n2 b4.2 (by linarith only [b4.1]) (by norm_num)
  have a6 := a5.mul m a4 (by norm_num) (by norm_num)
    (by linarith only [p1, s400, show (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 129 * (1 / 2 ^ 258) * (1 / 8) by norm_num])
    (hi0 (by linarith only [p2]))
  have a7 := hq.mul m c2 (by norm_num) (by norm_num)
    (by linarith only [q0, s6, show (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 * (1 / 2) by norm_num]) (hi0 (by linarith only [q1]))
  have a8 := (hw.mono (show _ ≤ 13 by norm_num)).add m (a7.mono (by norm_num)) (by norm_num)
    (hi0 (by linarith only [q1, w1]))
  exact ((a8.mono (show _ ≤ 176 by norm_num)).add m (a6.mono (by norm_num)) (by norm_num)
    (hi0 (by linarith only [q1, w1, p2]))).mono (by norm_num)

/-! ## The sum below `8` -/

/-- A natural constant. -/
private theorem nat_ap {w n : ℕ} (hw : decodes w n = true) (h0 : 1 ≤ n) (hn : n ≤ 2 ^ 20) :
    ApM 0 (c64 w) n := by
  obtain ⟨f, v⟩ := of_decodes hw
  have b6 := big600
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have h2 : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
  refine apm_exact f (by rw [v]; norm_num) ?_ ?_
  · exact small600.trans (le_trans (by norm_num) h1)
  · linarith only [h2, b6, show (2 : ℝ) ^ 20 ≤ 2 ^ 300 by norm_num]

/-- The eight terms two by two. -/
private theorem eight {X : ℝ} (hX : 0 < X) :
    ((X * (X + 7) * 4 + 110) * (X * (X + 7) * (X * (X + 7))) + (X * (X + 7) * 660 + 1764)) /
        (X * (X + 7) * (X * (X + 7) + 6) * (X * (X + 7) * (X * (X + 7) + 6))) +
      ((X * (X + 7) * 4 + 142) * (X * (X + 7) * (X * (X + 7))) + (X * (X + 7) * 1684 + 6676)) /
        ((X * (X + 7) + 10) * (X * (X + 7) + 12) * ((X * (X + 7) + 10) * (X * (X + 7) + 12))) =
    1 / X ^ 2 + 1 / (X + 1) ^ 2 + 1 / (X + 2) ^ 2 + 1 / (X + 3) ^ 2 + 1 / (X + 4) ^ 2 + 1 / (X + 5) ^ 2 +
      1 / (X + 6) ^ 2 + 1 / (X + 7) ^ 2 := by
  have e1 : X * (X + 7) + 6 = (X + 1) * (X + 6) := by ring
  have e2 : X * (X + 7) + 10 = (X + 2) * (X + 5) := by ring
  have e3 : X * (X + 7) + 12 = (X + 3) * (X + 4) := by ring
  rw [e1, e2, e3]
  have h1 : ((X * (X + 7) * 4 + 110) * (X * (X + 7) * (X * (X + 7))) + (X * (X + 7) * 660 + 1764)) /
        (X * (X + 7) * ((X + 1) * (X + 6)) * (X * (X + 7) * ((X + 1) * (X + 6)))) =
      1 / X ^ 2 + 1 / (X + 1) ^ 2 + 1 / (X + 6) ^ 2 + 1 / (X + 7) ^ 2 := by field_simp; ring
  have h2 : ((X * (X + 7) * 4 + 142) * (X * (X + 7) * (X * (X + 7))) + (X * (X + 7) * 1684 + 6676)) /
        ((X + 2) * (X + 5) * ((X + 3) * (X + 4)) * ((X + 2) * (X + 5) * ((X + 3) * (X + 4)))) =
      1 / (X + 2) ^ 2 + 1 / (X + 3) ^ 2 + 1 / (X + 4) ^ 2 + 1 / (X + 5) ^ 2 := by field_simp; ring
  rw [h1, h2]; ring

/-- A quotient `M(t)/d²`, and its bounds. -/
private theorem quo_ap (m : Mode) {t a b : Binary64} {T D A B : ℝ} (ht : ApM 3 t T) (t0 : 1 / 2 ^ 62 ≤ T) (t1 : T ≤ 120)
    (ha : ApM 4 a A) (hb : ApM 4 b B) (hD : A * B = D) (d0 : 1 / 2 ^ 62 ≤ D) (d1 : D ≤ 2 ^ 20)
    {w₁ w₂ w₃ c₁ c₂ c₃ : ℕ} (h1 : ApM 0 (c64 w₁) c₁) (h2 : ApM 0 (c64 w₂) c₂) (h3 : ApM 0 (c64 w₃) c₃)
    (i1 : c₁ ≤ 2 ^ 20) (i2 : c₂ ≤ 2 ^ 20) (i3 : c₃ ≤ 2 ^ 20) (j3 : 1 ≤ c₃) :
    ApM 42 (quoM m t a b w₁ w₂ w₃) (((T * 4 + c₁) * (T * T) + (T * c₂ + c₃)) / (D * D)) ∧
      ((T * 4 + c₁) * (T * T) + (T * c₂ + c₃)) / (D * D) ≤ 2 ^ 200 := by
  have s6 := small600
  have b6 := big600
  have hT := ht.pos
  have i1 : (c₁ : ℝ) ≤ 2 ^ 20 := by exact_mod_cast i1
  have i2 : (c₂ : ℝ) ≤ 2 ^ 20 := by exact_mod_cast i2
  have i3 : (c₃ : ℝ) ≤ 2 ^ 20 := by exact_mod_cast i3
  have j3 : (1 : ℝ) ≤ c₃ := by exact_mod_cast j3
  have hc1 := h1.pos
  have hc2 := h2.pos
  have lo : ∀ {r : ℝ}, 1 / 2 ^ 300 ≤ r → 1 / 2 ^ 600 ≤ r := fun h => s6.trans h
  have hi : ∀ {r : ℝ}, r ≤ 2 ^ 300 → r ≤ 2 ^ 600 := fun h => h.trans b6
  have h4 : ApM 0 (c64 (kc 0)) 4 := by
    have := nat_ap (w := kc 0) (n := 4) (by decide +kernel) (by norm_num) (by norm_num)
    exact_mod_cast this
  have e1 := ht.mul m h4 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) (mul_le_mul_of_nonneg_right t0 (by norm_num))))
    (hi (le_trans (mul_le_mul_of_nonneg_right t1 (by norm_num)) (by norm_num)))
  have e2 := e1.add m (h1.mono (by norm_num)) (by norm_num) (hi (by
    linarith only [t1, i1, show (2 : ℝ) ^ 20 + 480 ≤ 2 ^ 300 by norm_num]))
  have q0 : 1 / 2 ^ 62 * (1 / 2 ^ 62) ≤ T * T := mul_le_mul t0 t0 (by positivity) hT.le
  have q1 : T * T ≤ 120 * 120 := mul_le_mul t1 t1 hT.le (by norm_num)
  have e3 := ht.mul m ht (by norm_num) (by norm_num) (lo (le_trans (by norm_num) q0)) (hi (q1.trans (by norm_num)))
  have l2 : 1 / 2 ^ 60 ≤ T * 4 + c₁ := by linarith only [t0, hc1]
  have u2 : T * 4 + c₁ ≤ 2 ^ 21 := by linarith only [t1, i1]
  have e4 := e2.mul m e3 (by norm_num) (by norm_num)
    (lo (le_trans (by norm_num) (mul_le_mul l2 q0 (by positivity) e2.pos.le)))
    (hi ((mul_le_mul u2 q1 e3.pos.le (by positivity)).trans (by norm_num)))
  have u4 := mul_le_mul u2 q1 e3.pos.le (by positivity)
  have hc2' : 1 / 2 ^ 600 ≤ T * (c₂ : ℝ) := by
    have := h2.lo
    refine le_trans ?_ (mul_le_mul t0 (show (1 : ℝ) ≤ c₂ from by
      exact_mod_cast (Nat.cast_pos.1 hc2 : 0 < c₂)) (by norm_num) hT.le)
    exact lo (by norm_num)
  have u5 : T * (c₂ : ℝ) ≤ 120 * 2 ^ 20 := mul_le_mul t1 i2 hc2.le (by norm_num)
  have e5 := ht.mul m h2 (by norm_num) (by norm_num) hc2' (hi (u5.trans (by norm_num)))
  have e6 := e5.add m (h3.mono (by norm_num)) (by norm_num) (hi (by
    linarith only [u5, i3, show (120 : ℝ) * 2 ^ 20 + 2 ^ 20 ≤ 2 ^ 300 by norm_num]))
  have hn : (T * 4 + c₁) * (T * T) + (T * c₂ + c₃) ≤ 2 ^ 40 := by
    linarith only [u4, u5, i3, show (2 : ℝ) ^ 21 * (120 * 120) + (120 * 2 ^ 20 + 2 ^ 20) ≤ 2 ^ 40 by norm_num]
  have e7 := e4.add m (e6.mono (by norm_num)) (by norm_num) (hi (hn.trans (by norm_num)))
  have hn1 : 1 ≤ (T * 4 + c₁) * (T * T) + (T * c₂ + c₃) := by linarith only [e4.pos, e5.pos, j3]
  have e8 := ha.mul m hb (by norm_num) (by norm_num) (by rw [hD]; exact lo (le_trans (by norm_num) d0))
    (by rw [hD]; exact hi (d1.trans (by norm_num)))
  rw [hD] at e8
  have hD0 := e8.pos
  have r0 : 1 / 2 ^ 62 * (1 / 2 ^ 62) ≤ D * D := mul_le_mul d0 d0 (by positivity) hD0.le
  have r1 : D * D ≤ 2 ^ 20 * 2 ^ 20 := mul_le_mul d1 d1 hD0.le (by norm_num)
  have e9 := e8.mul m e8 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) r0)) (hi (r1.trans (by norm_num)))
  have hq : ((T * 4 + c₁) * (T * T) + (T * c₂ + c₃)) / (D * D) ≤ 2 ^ 200 := by
    rw [div_le_iff₀ e9.pos]
    exact hn.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left r0 (by positivity : (0 : ℝ) ≤ 2 ^ 200)))
  refine ⟨(e7.div m e9 (by norm_num) (by norm_num) (lo ?_) (hi (hq.trans (by norm_num)))).mono (by norm_num), hq⟩
  rw [le_div_iff₀ e9.pos]
  exact le_trans (mul_le_mul_of_nonneg_left r1 (by positivity)) (le_trans (by norm_num) hn1)

/-- **The sum below `8`** and the bound of its truncation. -/
theorem sum_ap (m : Mode) {x : Binary64} {X : ℝ} (hx : ApM 0 x X) (h8 : X ≤ 8) (hlo : 1 / 2 ^ 64 ≤ X) :
    ∃ Y, ApM 185 (sumM m x) Y ∧ psi1 X ≤ Y ∧ Y ≤ psi1 X + 1 / 2 ^ 28 * psi1 X := by
  have hX := hx.pos
  have b6 := big600
  have s6 := small600
  have lo : ∀ {r : ℝ}, 1 / 2 ^ 300 ≤ r → 1 / 2 ^ 600 ≤ r := fun h => s6.trans h
  have hi : ∀ {r : ℝ}, r ≤ 2 ^ 300 → r ≤ 2 ^ 600 := fun h => h.trans b6
  have sh : ∀ {k w n : ℕ} {t : Binary64} {T : ℝ}, ApM k t T → k ≤ 1000 → T ≤ 120 → ApM 0 (c64 w) (n : ℝ) → n ≤ 2 ^ 20 →
      ApM (k + 1) (add64M m t (c64 w)) (T + n) := by
    intro k w n t T h hk hT hw hn
    have hn : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
    exact h.add m (hw.mono (Nat.zero_le _)) hk (hi (by
      linarith only [hT, hn, show (2 : ℝ) ^ 20 + 120 ≤ 2 ^ 300 by norm_num]))
  have hz := sh (w := k8) (n := 8) hx (by norm_num) (by linarith only [h8])
    (nat_ap (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num)
  have hL := psi1_large (z := X + (8 : ℕ)) (by push_cast; linarith only [hX])
  have a0 := asy_ap m (hz.mono (by norm_num)) (by push_cast; linarith only [hX])
    (by push_cast; linarith only [h8, show (16 : ℝ) ≤ 2 ^ 129 by norm_num])
  have h7 := sh (w := kc 7) (n := 7) hx (by norm_num) (by linarith only [h8])
    (nat_ap (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num)
  have t0 : 1 / 2 ^ 62 ≤ X * (X + (7 : ℕ)) := by
    have := mul_le_mul hlo (show 7 ≤ X + (7 : ℕ) by push_cast; linarith only [hX]) (by norm_num) hX.le
    exact le_trans (by norm_num) this
  have t1 : X * (X + (7 : ℕ)) ≤ 120 := by
    have := mul_le_mul h8 (show X + (7 : ℕ) ≤ 15 by push_cast; linarith only [h8]) h7.pos.le (by norm_num)
    linarith only [this]
  have ht := (hx.mul m h7 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) t0))
    (hi (t1.trans (by norm_num)))).mono (show _ ≤ 3 by norm_num)
  have hT0 := ht.pos
  have eT : X * (X + (7 : ℕ)) = X * (X + 7) := by push_cast; rfl
  have c : ∀ i, ∀ n : ℕ, decodes (kc i) n = true → 1 ≤ n → n ≤ 2 ^ 20 → ApM 0 (c64 (kc i)) n := fun _ _ => nat_ap
  have q1 := quo_ap m ht t0 t1 (ht.mono (by norm_num))
    (sh ht (by norm_num) t1 (c 8 6 (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num)) rfl
    (by have := mul_le_mul t0 (show (1 : ℝ) ≤ X * (X + (7 : ℕ)) + (6 : ℕ) by push_cast; push_cast at hT0; linarith only [hT0])
          (by norm_num) hT0.le
        linarith only [this])
    (by have := mul_le_mul t1 (show X * (X + (7 : ℕ)) + (6 : ℕ) ≤ 126 by push_cast; push_cast at t1; linarith only [t1])
          (by positivity) (by norm_num)
        exact this.trans (by norm_num))
    (c 1 110 (by decide +kernel) (by norm_num) (by norm_num)) (c 2 660 (by decide +kernel) (by norm_num) (by norm_num))
    (c 3 1764 (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q2 := quo_ap m ht t0 t1
    (sh ht (by norm_num) t1 (c 9 10 (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num))
    (sh ht (by norm_num) t1 (c 10 12 (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num)) rfl
    (by have := mul_le_mul (show (1 : ℝ) ≤ X * (X + (7 : ℕ)) + (10 : ℕ) by push_cast; push_cast at hT0; linarith only [hT0])
          (show (1 : ℝ) ≤ X * (X + (7 : ℕ)) + (12 : ℕ) by push_cast; push_cast at hT0; linarith only [hT0])
          (by norm_num) (by positivity)
        exact le_trans (by norm_num) this)
    (by have := mul_le_mul (show X * (X + (7 : ℕ)) + (10 : ℕ) ≤ 130 by push_cast; push_cast at t1; linarith only [t1])
          (show X * (X + (7 : ℕ)) + (12 : ℕ) ≤ 132 by push_cast; push_cast at t1; linarith only [t1])
          (by positivity) (by norm_num)
        exact this.trans (by norm_num))
    (c 4 142 (by decide +kernel) (by norm_num) (by norm_num)) (c 5 1684 (by decide +kernel) (by norm_num) (by norm_num))
    (c 6 6676 (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 := q1.1.add m q2.1 (by norm_num) (hi ((add_le_add q1.2 q2.2).trans (by norm_num)))
  have s2 := (s1.mono (show _ ≤ 184 by norm_num)).add m (a0.mono (by norm_num)) (by norm_num) (hi
    ((add_le_add (add_le_add q1.2 q2.2) hL.2.2.2).trans (by norm_num)))
  refine ⟨_, s2, ?_⟩
  have e8 := eight hX
  rw [eT]
  push_cast
  rw [e8]
  -- the recurrence, eight times
  have r0 := psi1_step hX
  have r1 := psi1_step (x := X + 1) (by linarith only [hX])
  have r2 := psi1_step (x := X + 2) (by linarith only [hX])
  have r3 := psi1_step (x := X + 3) (by linarith only [hX])
  have r4 := psi1_step (x := X + 4) (by linarith only [hX])
  have r5 := psi1_step (x := X + 5) (by linarith only [hX])
  have r6 := psi1_step (x := X + 6) (by linarith only [hX])
  have r7 := psi1_step (x := X + 7) (by linarith only [hX])
  rw [show X + 1 + 1 = X + 2 by ring] at r1
  rw [show X + 2 + 1 = X + 3 by ring] at r2
  rw [show X + 3 + 1 = X + 4 by ring] at r3
  rw [show X + 4 + 1 = X + 5 by ring] at r4
  rw [show X + 5 + 1 = X + 6 by ring] at r5
  rw [show X + 6 + 1 = X + 7 by ring] at r6
  rw [show X + 7 + 1 = X + 8 by ring] at r7
  have p : ∀ {y : ℝ}, 0 ≤ 1 / y ^ 2 := fun {y} => by positivity
  have g0 := p (y := X)
  have g1 := p (y := X + 1)
  have g2 := p (y := X + 2)
  have g3 := p (y := X + 3)
  have g4 := p (y := X + 4)
  have g5 := p (y := X + 5)
  have g6 := p (y := X + 6)
  have g7 := p (y := X + 7)
  push_cast at hL ⊢
  obtain ⟨l1, l2, l3, -⟩ := hL
  have hle : psi1 (X + 8) ≤ psi1 X := by
    linarith only [r0, r1, r2, r3, r4, r5, r6, r7, g0, g1, g2, g3, g4, g5, g6, g7]
  have h28 : 1 / 2 ^ 28 * (1 / (X + 8)) ≤ 1 / 2 ^ 28 * psi1 X :=
    mul_le_mul_of_nonneg_left (l1.trans hle) (by positivity)
  exact ⟨by linarith only [r0, r1, r2, r3, r4, r5, r6, r7, l2],
    by linarith only [r0, r1, r2, r3, r4, r5, r6, r7, l3, h28]⟩

end Mathri.Special.Trigamma
