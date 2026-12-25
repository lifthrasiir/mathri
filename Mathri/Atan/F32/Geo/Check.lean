/-
The accuracy of one row of the binary32 programs on `x·S(x²)` (`Mathri.Atan.Geo32.ker`), by
computation: the polynomial against the function by `Mathri.Atan.Geo.apxB`, the rounding errors of
the coefficients' part by `Mathri.Atan.P1.Ab`, those of the products with `x` by hand (`mq_err`),
relatively to `|x|`.

`rowOK` checks a row for `atanf` and `asinf` relatively to `x·c_0`, `rowOKc` and `rowOKl` for the two
forms of `acosf`, relatively to `arccos x`.
-/
module

public import Mathri.Atan.Geo.Poly
public import Mathri.Atan.F32.P1.Ana
public import Mathri.Atan.F32.Geo.Fn
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Atan.Geo32

open Mathri.F32 Mathri.Poly Mathri.ArcGeo Mathri.Atan.Geo Mathri.Atan.P1 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## Words as integers -/

/-- `2^Z` times the number of the word `w`. -/
def num (Z w : ℕ) : ℤ :=
  let n := (2 ^ 23 + w % 2 ^ 23) * 2 ^ (w / 2 ^ 23 % 256 + Z - 150)
  if w < 2 ^ 31 then .ofNat n else -.ofNat n

/-- What `num` needs: a normal number that is a multiple of `2^-Z`. -/
def numOK (Z w : ℕ) : Bool :=
  decide (w < 2 ^ 32) && decide (0 < w / 2 ^ 23 % 256) && decide (150 ≤ w / 2 ^ 23 % 256 + Z) &&
    decide (w / 2 ^ 23 % 256 < 255)

theorem num_val {Z w : ℕ} (h : numOK Z w = true) :
    Fin32 (word w) ∧ val (word w) = (num Z w : ℝ) / 2 ^ Z := by
  simp only [numOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := h
  obtain ⟨f, v⟩ := val32_ofNatBits_normal (decide (2 ^ 31 ≤ w)) (w / 2 ^ 23 % 256) (w % 2 ^ 23)
    h0 h3 (Nat.mod_lt _ (by norm_num))
  have e : (if decide (2 ^ 31 ≤ w) = true then 2 ^ 31 else 0) + w / 2 ^ 23 % 256 * 2 ^ 23 +
      w % 2 ^ 23 = w := by
    by_cases hs : 2 ^ 31 ≤ w
    · rw [ite_eq_left (by simpa using hs)]; omega
    · rw [ite_eq_right (by simpa using hs)]; omega
  rw [e] at f v
  refine ⟨f, ?_⟩
  have hp : (2 : ℝ) ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) * 2 ^ Z =
      2 ^ (w / 2 ^ 23 % 256 + Z - 150) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1; omega
  rw [eq_div_iff (by positivity)]
  unfold word num
  rw [v, mul_assoc, hp]
  generalize w / 2 ^ 23 % 256 + Z - 150 = q
  dsimp only
  have hc : ∀ n : ℕ, ((Int.ofNat n : ℤ) : ℝ) = n := fun n => by
    rw [Int.ofNat_eq_natCast]; exact Int.cast_natCast n
  by_cases hs : w < 2 ^ 31
  · rw [ite_eq_left hs, ite_eq_right (by simpa using hs), hc, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]; ring
  · rw [ite_eq_right hs, ite_eq_left (by simpa using hs), Int.cast_neg, hc, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]; ring

/-- The number of a coefficient. -/
def qn (c : ℕ) : ℚ := num 256 c / 2 ^ 256

theorem qn_val {c : ℕ} (h : numOK 256 c = true) : Fin32 (word c) ∧ val (word c) = (qn c : ℝ) := by
  obtain ⟨h1, h2⟩ := num_val h
  exact ⟨h1, by rw [h2]; unfold qn; push_cast; rfl⟩

/-! ## The polynomial -/

/-- `t`, `|x² - w| ≤ T`; and a coefficient. -/
def avT (T : ℚ) : Ab := ⟨-T, T, T / 2 ^ 24 + 1 / 2 ^ 150, none⟩
def avC (c : ℚ) : Ab := ⟨c, c, 0, none⟩

/-- The bounds of `polyF`. -/
def polyAb (T : ℚ) : List ℚ → Option Ab
  | [c1, c2, c3, c4] => (fmaAb (avT T) (avC c2) (avC c1)).bind fun l =>
      (fmaAb (avT T) (avC c4) (avC c3)).bind fun h => (mulAb (avT T) (avT T)).bind fun s => fmaAb s h l
  | [c1, c2, c3] => (fmaAb (avT T) (avC c2) (avC c1)).bind fun l =>
      (mulAb (avT T) (avT T)).bind fun s => fmaAb s (avC c3) l
  | [c1, c2] => fmaAb (avT T) (avC c2) (avC c1)
  | _ => none

theorem avC_ok {c : ℕ} (h : numOK 256 c = true) : (avC (qn c)).ok (word c) (val (word c)) := by
  obtain ⟨f, v⟩ := qn_val h
  exact ⟨f, v.ge, v.le, by simp [avC], fun _ h => by simp [avC] at h⟩

theorem polyAb_ok {T : ℚ} {cs : List ℕ} {Q : Ab} (h : polyAb T (cs.map qn) = some Q)
    (hc : ∀ c ∈ cs, numOK 256 c = true) {t : Binary32} {τ : ℝ} (ft : Fin32 t) (hτ : |τ| ≤ T)
    (ht : |val t - τ| ≤ u * |τ| + η) :
    Q.ok (polyF (cs.map word) t) (pv (cs.map fun c => val (word c)) τ) := by
  have T0 : (avT T).ok t τ := by
    refine ⟨ft, ?_, (abs_le.1 hτ).2, ?_, fun _ h => by simp [avT] at h⟩
    · simp only [avT]; push_cast; exact (abs_le.1 hτ).1
    · refine ht.trans ?_
      simp only [avT]; push_cast
      rw [show u = 1 / 2 ^ 24 by norm_num [u], show η = 1 / 2 ^ 150 by norm_num [η]]
      linarith only [mul_le_mul_of_nonneg_left hτ (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24)]
  match cs, h with
  | [c1, c2, c3, c4], h =>
    simp only [List.map_cons, List.map_nil, polyAb, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, hh, hhe, s, hs, h⟩ := h
    have a1 := fmaAb_ok hl T0 (avC_ok (hc c2 (by simp))) (avC_ok (hc c1 (by simp)))
    have a3 := fmaAb_ok hhe T0 (avC_ok (hc c4 (by simp))) (avC_ok (hc c3 (by simp)))
    have a2 := fmaAb_ok h (mulAb_ok hs T0 T0) a3 a1
    have e : τ * τ * (τ * val (word c4) + val (word c3)) + (τ * val (word c2) + val (word c1)) =
        pv ([c1, c2, c3, c4].map fun c => val (word c)) τ := by
      simp only [List.map_cons, List.map_nil, pv]; ring
    rw [← e]; exact a2
  | [c1, c2, c3], h =>
    simp only [List.map_cons, List.map_nil, polyAb, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, s, hs, h⟩ := h
    have a1 := fmaAb_ok hl T0 (avC_ok (hc c2 (by simp))) (avC_ok (hc c1 (by simp)))
    have a2 := fmaAb_ok h (mulAb_ok hs T0 T0) (avC_ok (hc c3 (by simp))) a1
    have e : τ * τ * val (word c3) + (τ * val (word c2) + val (word c1)) =
        pv ([c1, c2, c3].map fun c => val (word c)) τ := by simp only [List.map_cons, List.map_nil, pv]; ring
    rw [← e]; exact a2
  | [c1, c2], h =>
    have a1 := fmaAb_ok h T0 (avC_ok (hc c2 (by simp))) (avC_ok (hc c1 (by simp)))
    have e : τ * val (word c2) + val (word c1) =
        pv ([c1, c2].map fun c => val (word c)) τ := by simp only [List.map_cons, List.map_nil, pv]; ring
    rw [← e]; exact a1
  | [], h => simp [polyAb] at h
  | [_], h => simp [polyAb] at h
  | _ :: _ :: _ :: _ :: _ :: _, h => simp [polyAb] at h

/-! ## The products with `x` -/

/-- The bound of `|RN(x·t) - x·τ|/|x|`. -/
def eM (T : ℚ) : ℚ := (T / 2 ^ 24 + 1 / 2 ^ 150) + (T + (T / 2 ^ 24 + 1 / 2 ^ 150)) / 2 ^ 24

/-- The bound of `|RN(x·t)·q - x·τ·Q|/|x|`, `|Q| ≤ M`, `|q - Q| ≤ e`. -/
def eQ (T M e : ℚ) : ℚ := eM T * (M + e) + T * e

/-- `RN(x·t)·q`, `|x| ≤ 256`. -/
theorem mq_err {T M e : ℚ} {x t : Binary32} (fx : Fin32 x) (hx : |val x| ≤ 256) (ft : Fin32 t)
    {τ Q q : ℝ} (hT : (T : ℝ) ≤ 2048) (hτ : |τ| ≤ T) (ht : |val t - τ| ≤ u * |τ| + η) (hQ : |Q| ≤ M)
    (hq : |q - Q| ≤ e) (hM : (M : ℝ) + e ≤ 64) :
    Fin32 (x * t) ∧ |val (x * t) * q - val x * τ * Q| ≤ |val x| * eQ T M e + 1 / 2 ^ 144 := by
  have hu : u = 1 / 2 ^ 24 := by norm_num [u]
  have hη : η = 1 / 2 ^ 150 := by norm_num [η]
  rw [hu, hη] at ht
  have hT0 : (0 : ℝ) ≤ T := (abs_nonneg _).trans hτ
  have hM0 : (0 : ℝ) ≤ M := (abs_nonneg _).trans hQ
  have he0 : (0 : ℝ) ≤ e := (abs_nonneg _).trans hq
  have hX := abs_nonneg (val x)
  have h1 : |val t - τ| ≤ T / 2 ^ 24 + 1 / 2 ^ 150 := by linarith only [ht, hτ]
  have h2 : |val t| ≤ T + (T / 2 ^ 24 + 1 / 2 ^ 150) := by
    have := abs_add_le (val t - τ) τ
    rw [sub_add_cancel] at this
    linarith only [this, h1, hτ]
  have hp : |val x * val t| ≤ |val x| * (T + (T / 2 ^ 24 + 1 / 2 ^ 150)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 hX
  have fm : Fin32 (x * t) := mul_fin fx ft (by
    have h3 : |val x| * (T + (T / 2 ^ 24 + 1 / 2 ^ 150) : ℝ) ≤ 256 * 4096 :=
      mul_le_mul hx (by linarith only [hT, hT0]) (by positivity) (by norm_num)
    have h4 : (256 * 4096 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    exact hp.trans (h3.trans h4))
  refine ⟨fm, ?_⟩
  have h3 := mul_err fm
  rw [hu, hη] at h3
  have h4 : |val (x * t) - val x * τ| ≤ |val x| * eM T + 1 / 2 ^ 150 := by
    have a := abs_sub_le (val (x * t)) (val x * val t) (val x * τ)
    have b : |val x * val t - val x * τ| ≤ |val x| * (T / 2 ^ 24 + 1 / 2 ^ 150) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left h1 hX
    unfold eM; push_cast
    linarith only [a, b, h3, hp]
  have h5 : |q| ≤ M + e := by
    have := abs_add_le (q - Q) Q
    rw [sub_add_cancel] at this
    linarith only [this, hq, hQ]
  have e1 : val (x * t) * q - val x * τ * Q = (val (x * t) - val x * τ) * q + val x * τ * (q - Q) := by
    ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have heM : (0 : ℝ) ≤ eM T := by unfold eM; push_cast; positivity
  have k1 := mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
  have k2 := mul_le_mul (mul_le_mul_of_nonneg_left hτ hX) hq (abs_nonneg _) (by positivity)
  unfold eQ; push_cast
  have k3 : (1 / 2 ^ 150 : ℝ) * (M + e) ≤ 1 / 2 ^ 144 := by
    linarith only [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 150)]
  linarith only [k1, k2, k3]

/-! ## The rows -/

/-- What every check of a row asks of its words, and `w`. -/
def wsOK (A : Anch) (w : ℕ) (cs : List ℕ) : Bool :=
  decide (A.S ≤ 64) && numOK 64 w && decide (|num 64 w| ≤ 2 ^ 80) && cs.all (numOK 256)

/-- The bounds of the reduced argument and of the polynomial of a row. -/
def rowT (A : Anch) (p w : ℕ) : ℚ := tM A p (num 64 w) / 2 ^ 256
def rowB (A : Anch) (p w : ℕ) (cs : List ℕ) : ℚ :=
  apxB A p (num 64 w) (cs.map (num 256)) / 2 ^ 256 + 1 / 2 ^ 65

/-- What the words of a row give: `Σ c_k·t^k` against the function. -/
theorem ws_spec {A : Anch} (hA : ∀ p < A.N, A.ok p = true) (hN : A.N ≤ 256) {p : ℕ} (hp : p < A.N)
    {w : ℕ} {cs : List ℕ} (h : wsOK A w cs = true) {x : ℝ} (hW : A.In p (x ^ 2)) :
    (Fin32 (word w) ∧ |val (word w)| ≤ 65536) ∧ (∀ c ∈ cs, numOK 256 c = true) ∧
    |x ^ 2 - val (word w)| ≤ rowT A p w ∧
    |x * pv (cs.map fun c => val (word c)) (x ^ 2 - val (word w)) - F A.asn x| ≤
      rowB A p w cs * |x| := by
  simp only [wsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hS, hw⟩, hwb⟩, hcs⟩ := h
  obtain ⟨fw, vw⟩ := num_val hw
  have hv : ∀ c ∈ cs, numOK 256 c = true := fun c hc => List.all_eq_true.1 hcs c hc
  obtain ⟨a1, a2⟩ := apx_spec hA hN hp (m := num 64 w) (cs := cs.map (num 256)) hS hW
  refine ⟨⟨fw, ?_⟩, hv, ?_, ?_⟩
  · rw [vw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
    have : |(num 64 w : ℝ)| ≤ 2 ^ 80 := by exact_mod_cast hwb
    norm_num at this ⊢; exact this
  · rw [vw]; unfold rowT; push_cast; rwa [le_div_iff₀ (by positivity)]
  · rw [vw]
    rw [List.map_map] at a2
    rw [List.map_congr_left fun c hc => (num_val (hv c hc)).2]
    refine a2.trans (le_of_eq ?_)
    unfold rowB; push_cast; rfl

/-- The words of a row pass: all errors of `x·c_0 + L` within `x·c_0/D`. -/
def rowOK (A : Anch) (D : ℕ) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && match polyAb (rowT A p w) (cs.map qn) with
      | some Q =>
        let T := rowT A p w
        let E := eQ T Q.mag Q.e
        decide (0 < qn c0) && decide (qn c0 ≤ 2) && decide (T ≤ 2048) && decide (Q.mag + Q.e ≤ 64) &&
          decide ((T * Q.mag + E + (T * Q.mag + E) / 2 ^ 24 + 1 / 2 ^ 100) * 8 ≤ qn c0) &&
          decide ((E + (T * Q.mag + E) / 2 ^ 24 + 1 / 2 ^ 100 + rowB A p w (c0 :: cs)) * D ≤ qn c0)
      | none => false
  | _ => false

/-- **A row that passes**: `x·c_0 + L` is close to the function. -/
theorem rowOK_spec {A : Anch} (hA : ∀ p < A.N, A.ok p = true) (hN : A.N ≤ 256) {D p : ℕ}
    (hp : p < A.N) {w c0 : ℕ} {cs : List ℕ} (hD : 0 < D)
    (h : rowOK A D p (w :: c0 :: cs) = true) {x t : Binary32} (fx : Fin32 x) (ft : Fin32 t)
    (hx1 : |val x| ≤ 256) (hx0 : 1 / 2 ^ 20 ≤ |val x|) (hW : A.In p (val x ^ 2))
    (ht : |val t - (val x ^ 2 - val (word w))| ≤ u * |val x ^ 2 - val (word w)| + η) :
    let L := x * t * polyF (cs.map word) t
    Fin32 (word c0) ∧ Fin32 L ∧ 0 < val (word c0) ∧ val (word c0) ≤ 2 ∧
      |val L| ≤ 1 / 8 * (val (word c0) * |val x|) ∧
      |val x * val (word c0) + val L - F A.asn (val x)| ≤ 1 / D * (val (word c0) * |val x|) := by
  intro L
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨hws, h⟩ := h
  split at h
  case h_2 => exact absurd h (by simp)
  rename_i Q hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h2⟩, hT⟩, hM⟩, h8⟩, hE⟩ := h
  obtain ⟨-, hv, a1, a2⟩ := ws_spec hA hN hp hws hW
  obtain ⟨fc, vc⟩ := qn_val (hv c0 (by simp))
  set τ := val x ^ 2 - val (word w)
  rw [List.map_cons, pv] at a2
  have hQo := polyAb_ok hQ (fun c hc => hv c (by simp [hc])) ft a1 ht
  set P := pv (cs.map fun c => val (word c)) τ
  set qv := polyF (cs.map word) t
  generalize rowB A p w (c0 :: cs) = B at a2 hE
  generalize rowT A p w = T at *
  have hMg := Ab.abs_le hQo
  have hqe := hQo.2.2.2.1
  generalize Q.mag = M at *
  generalize Q.e = e at *
  have hT' : (T : ℝ) ≤ 2048 := by exact_mod_cast hT
  have hM' : (M : ℝ) + e ≤ 64 := by exact_mod_cast hM
  obtain ⟨fm, k⟩ := mq_err fx hx1 ft hT' a1 ht hMg hqe hM'
  generalize eQ T M e = E at *
  have h8' : ((T : ℝ) * M + E + (T * M + E) / 2 ^ 24 + 1 / 2 ^ 100) * 8 ≤ qn c0 := by
    have := (Rat.cast_le (K := ℝ)).2 h8; push_cast at this; exact this
  have hE' : ((E : ℝ) + (T * M + E) / 2 ^ 24 + 1 / 2 ^ 100 + B) * D ≤ qn c0 := by
    have := (Rat.cast_le (K := ℝ)).2 hE; push_cast at this; exact this
  have hc0 : (0 : ℝ) < qn c0 := by exact_mod_cast h0
  have hc2 : (qn c0 : ℝ) ≤ 2 := by exact_mod_cast h2
  rw [vc] at a2 ⊢
  generalize (qn c0 : ℝ) = c at *
  have hX := abs_nonneg (val x)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have i1 : |val x * τ * P| ≤ |val x| * (T * M) := by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul a1 hMg (abs_nonneg _) ((abs_nonneg _).trans a1)) hX
  have i2 : |val (x * t) * val qv| ≤ |val x| * (T * M + E) + 1 / 2 ^ 144 := by
    have := abs_add_le (val (x * t) * val qv - val x * τ * P) (val x * τ * P)
    rw [sub_add_cancel] at this
    linarith only [this, k, i1]
  have j8 := mul_le_mul_of_nonneg_left h8' hX
  have jE := mul_le_mul_of_nonneg_left hE' hX
  have hTM : 0 ≤ (T : ℝ) * M := mul_nonneg ((abs_nonneg _).trans a1) ((abs_nonneg _).trans hMg)
  have jc : |val x| * c ≤ 512 :=
    (mul_le_mul hx1 hc2 hc0.le (by norm_num)).trans (by norm_num)
  have hE0 : 0 ≤ |val x| * E + 1 / 2 ^ 144 := (abs_nonneg _).trans k
  have hTM0 := mul_nonneg hX hTM
  have fL : Fin32 L := mul_fin fm hQo.1 (by
    have h4 : (512 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [i2, j8, jc, h4, hE0, hTM0, hX])
  have l1 := mul_err fL
  rw [show u = 1 / 2 ^ 24 by norm_num [u], show η = 1 / 2 ^ 150 by norm_num [η]] at l1
  have l2 : |val L - val x * τ * P| ≤ |val x| * (E + (T * M + E) / 2 ^ 24 + 1 / 2 ^ 100) := by
    have := abs_sub_le (val L) (val (x * t) * val qv) (val x * τ * P)
    linarith only [this, l1, k, i2, hx0]
  refine ⟨fc, fL, hc0, hc2, ?_, ?_⟩
  · have := abs_add_le (val L - val x * τ * P) (val x * τ * P)
    rw [sub_add_cancel] at this
    linarith only [this, l2, i1, j8]
  · have e5 : val x * c + val L - F A.asn (val x) =
        (val L - val x * τ * P) + (val x * (c + τ * P) - F A.asn (val x)) := by ring
    rw [e5]
    refine (abs_add_le _ _).trans ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hD']
    have := mul_le_mul_of_nonneg_right (add_le_add l2 a2) hD'.le
    linarith only [this, jE]

end Mathri.Atan.Geo32
