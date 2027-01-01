/-
The correction `fixR` (`Mathri.F64.ModeFix`) against the real it corrects, on `[0.52, 0.95]`: `fixR m V` is within
half a step of `V`, up to `2^-70`, in round-down, round-up and round-toward-zero. So a double-double that is off by
less than half an ulp of its value there ends faithful (`fixDD_half`); `fixDD_faithful`, for every magnitude, allows
half of the smallest ulp relative to the value, which near `1/2` is half as much.
-/
module

public import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Split

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics Mathri.NoFma
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem grid53 {x : ℝ} (hx : OnGrid x) (h : 1 / 2 ≤ x) : ∃ n : ℤ, x = n * (1 / 2 ^ 53) := by
  obtain ⟨n, hn⟩ := isMul_half hx (by rw [abs_of_nonneg (by linarith only [h])]; exact h)
  exact ⟨n, by rw [hn]; norm_num⟩

private theorem step53 {n : ℤ} (h0 : 1 / 2 ≤ (n : ℝ) * (1 / 2 ^ 53)) (h1 : (n : ℝ) * (1 / 2 ^ 53) ≤ 99 / 100) :
    OnGrid ((n : ℝ) * (1 / 2 ^ 53) + 1 / 2 ^ 53) ∧
      (1 / 2 < (n : ℝ) * (1 / 2 ^ 53) - 1 / 2 ^ 53 → OnGrid ((n : ℝ) * (1 / 2 ^ 53) - 1 / 2 ^ 53)) := by
  have a0 : (0 : ℝ) < n := by
    by_contra h; push Not at h; linarith only [h0, h]
  have a1 : (n : ℝ) < 2 ^ 53 - 2 := by linarith only [h1]
  have b0 : 0 < n := by exact_mod_cast a0
  have b1 : n < 2 ^ 53 - 2 := by exact_mod_cast a1
  have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  constructor
  · have := onGrid_of_int (n + 1) (-53) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    rw [e] at this; convert this using 1; push_cast; ring
  · intro _
    have := onGrid_of_int (n - 1) (-53) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    rw [e] at this; convert this using 1; push_cast; ring

private theorem int_between {n k : ℤ} (h : (k : ℝ) * (1 / 2 ^ 53) < n * (1 / 2 ^ 53) + 2 * (1 / 2 ^ 53))
    (h' : (n : ℝ) * (1 / 2 ^ 53) ≤ k * (1 / 2 ^ 53)) : k = n ∨ k = n + 1 := by
  have a : (k : ℝ) < n + 2 := by linarith only [h]
  have b : (n : ℝ) ≤ k := by linarith only [h']
  have a' : k < n + 2 := by exact_mod_cast a
  have b' : n ≤ k := by exact_mod_cast b
  omega

private theorem small_err (m : Mode) {d : ℝ} (h : |d| ≤ 1 / 2 ^ 53) :
    |Model.roundAt fmt d m - d| ≤ 1 / 2 ^ 80 := by
  have := roundAtM_err m d
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by unfold η; norm_num
  have k := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  rw [hu] at this
  refine this.trans ((add_le_add k hη).trans (by norm_num))

/-- Toward the smaller magnitude. -/
private theorem half_down {m : Mode} (hm : ∀ z : ℝ, 0 ≤ z → Model.roundAt fmt z m ≤ z) {V : ℝ}
    (h0 : 52 / 100 ≤ V) (h1 : V ≤ 95 / 100) : |fixR m V - V| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 70 := by
  unfold fixR
  have gh : OnGrid (1 / 2 : ℝ) := by
    have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have y1 := hm V (by linarith only [h0])
  have y0 : 1 / 2 ≤ Model.roundAt fmt V m := by
    have := Model.roundAt_mono fmt (show (1 / 2 : ℝ) ≤ V by linarith only [h0]) m
    rwa [roundAtM_of_onGrid m gh] at this
  obtain ⟨n, hn⟩ := grid53 (onGrid_roundAtM m V) y0
  rw [hn] at y0 y1 ⊢
  have gs := (step53 y0 (by linarith only [y1, h1])).1
  have y2 : V < n * (1 / 2 ^ 53) + 1 / 2 ^ 53 := by
    by_contra h; push Not at h
    have := Model.roundAt_mono fmt h m
    rw [roundAtM_of_onGrid m gs, hn] at this
    linarith only [this]
  set Y : ℝ := n * (1 / 2 ^ 53) with hY
  have d0 : 0 ≤ V - Y := by linarith only [y1]
  have er := small_err m (d := V - Y) (by rw [abs_of_nonneg d0]; linarith only [y2])
  have r1 := hm _ d0
  have r0 : 0 ≤ Model.roundAt fmt (V - Y) m := by
    have := Model.roundAt_mono fmt d0 m; rwa [roundAtM_of_onGrid m onGrid_zero] at this
  set r := Model.roundAt fmt (V - Y) m
  have er' := (abs_le.1 er).1
  have z1 := hm (Y + 2 * r) (by linarith only [y0, r0])
  have gY : OnGrid Y := by rw [← hn]; exact onGrid_roundAtM m V
  have z0 : Y ≤ Model.roundAt fmt (Y + 2 * r) m := by
    have := Model.roundAt_mono fmt (show Y ≤ Y + 2 * r by linarith only [r0]) m
    rwa [roundAtM_of_onGrid m gY] at this
  obtain ⟨k, hk⟩ := grid53 (onGrid_roundAtM m (Y + 2 * r)) (y0.trans z0)
  have hup : 1 / 2 ^ 53 ≤ 2 * r → Y + 1 / 2 ^ 53 ≤ Model.roundAt fmt (Y + 2 * r) m := fun h => by
    have := Model.roundAt_mono fmt (show Y + 1 / 2 ^ 53 ≤ Y + 2 * r by linarith only [h]) m
    rwa [roundAtM_of_onGrid m gs] at this
  rw [hk] at z0 z1 hup ⊢
  rcases int_between (n := n) (k := k) (by rw [← hY]; linarith only [z1, r1, y2]) (by rw [← hY]; exact z0) with h | h
  · rw [h, ← hY] at hup ⊢
    have : 2 * r < 1 / 2 ^ 53 := by
      by_contra h'; push Not at h'; have := hup h'; norm_num at this
    rw [abs_le]; constructor <;> linarith only [this, er', d0]
  · have e : (k : ℝ) * (1 / 2 ^ 53) = Y + 1 / 2 ^ 53 := by rw [h, hY]; push_cast; ring
    rw [e] at z1 ⊢
    rw [abs_le]; constructor <;> linarith only [z1, r1, y2]

/-- Up. -/
private theorem half_up {m : Mode} (hm : ∀ z : ℝ, z ≤ Model.roundAt fmt z m) {V : ℝ}
    (h0 : 52 / 100 ≤ V) (h1 : V ≤ 95 / 100) : |fixR m V - V| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 70 := by
  unfold fixR
  have gh : OnGrid (1 / 2 : ℝ) := by
    have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have y1 := hm V
  obtain ⟨n, hn⟩ := grid53 (onGrid_roundAtM m V) (by linarith only [y1, h0])
  have yb := (abs_le.1 (roundAtM_err m V)).2
  rw [abs_of_nonneg (by linarith only [h0] : (0 : ℝ) ≤ V), u, hn] at yb
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by unfold η; norm_num
  have y3 : (n : ℝ) * (1 / 2 ^ 53) ≤ 99 / 100 := by
    norm_num at yb hη ⊢; linarith only [yb, hη, h1]
  rw [hn] at y1 ⊢
  have gs := (step53 (by linarith only [y1, h0]) y3).2 (by linarith only [y1, h0])
  have y2 : n * (1 / 2 ^ 53) - 1 / 2 ^ 53 < V := by
    by_contra h; push Not at h
    have := Model.roundAt_mono fmt h m
    rw [roundAtM_of_onGrid m gs, hn] at this
    linarith only [this]
  set Y : ℝ := n * (1 / 2 ^ 53) with hY
  have d0 : V - Y ≤ 0 := by linarith only [y1]
  have er := small_err m (d := V - Y) (by rw [abs_of_nonpos d0]; linarith only [y2])
  have r1 := hm (V - Y)
  have r0 : Model.roundAt fmt (V - Y) m ≤ 0 := by
    have := Model.roundAt_mono fmt d0 m; rwa [roundAtM_of_onGrid m onGrid_zero] at this
  set r := Model.roundAt fmt (V - Y) m
  have er' := (abs_le.1 er).2
  have z1 := hm (Y + 2 * r)
  have gY : OnGrid Y := by rw [← hn]; exact onGrid_roundAtM m V
  have z0 : Model.roundAt fmt (Y + 2 * r) m ≤ Y := by
    have := Model.roundAt_mono fmt (show Y + 2 * r ≤ Y by linarith only [r0]) m
    rwa [roundAtM_of_onGrid m gY] at this
  obtain ⟨k, hk⟩ := grid53 (onGrid_roundAtM m (Y + 2 * r)) (by linarith only [z1, r1, y2, y1, h0])
  have hup : 2 * r ≤ -(1 / 2 ^ 53) → Model.roundAt fmt (Y + 2 * r) m ≤ Y - 1 / 2 ^ 53 := fun h => by
    have := Model.roundAt_mono fmt (show Y + 2 * r ≤ Y - 1 / 2 ^ 53 by linarith only [h]) m
    rwa [roundAtM_of_onGrid m gs] at this
  rw [hk] at z0 z1 hup ⊢
  rcases int_between (n := k) (k := n) (by rw [← hY]; linarith only [z1, r1, y2]) (by rw [← hY]; exact z0) with h | h
  · rw [← h, ← hY] at hup ⊢
    have : -(1 / 2 ^ 53) < 2 * r := by
      by_contra h'; push Not at h'; have := hup h'; norm_num at this
    rw [abs_le]; constructor <;> linarith only [this, er', d0]
  · have e : (k : ℝ) * (1 / 2 ^ 53) = Y - 1 / 2 ^ 53 := by rw [hY, h]; push_cast; ring
    rw [e] at z1 ⊢
    rw [abs_le]; constructor <;> linarith only [z1, r1, y2]

/-- **The correction is half a step off at most**, on `[0.52, 0.95]`. -/
theorem fixR_half {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {V : ℝ}
    (h0 : 52 / 100 ≤ V) (h1 : V ≤ 95 / 100) : |fixR m V - V| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 70 := by
  have rd : ∀ z : ℝ, Model.roundAt fmt z .down ≤ z := fun z =>
    (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1
  have ru : ∀ z : ℝ, z ≤ Model.roundAt fmt z .up := fun z =>
    (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1
  have rz : ∀ z : ℝ, 0 ≤ z → Model.roundAt fmt z .towardZero ≤ z := fun z hz =>
    ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1 hz).2.1
  rcases hm with rfl | rfl | rfl
  · exact half_down (fun z _ => rd z) h0 h1
  · exact half_up ru h0 h1
  · exact half_down rz h0 h1

/-- **A double-double within `B < 2^-54` of a value of `[0.53, 0.94]`** ends faithful. -/
theorem fixDD_half {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l : Binary64}
    (fh : Fin64 h) (fl : Fin64 l) (hl : |val l| ≤ |val h| / 4) {v : ℝ}
    (v0 : 523 / 1000 ≤ v) (v1 : v ≤ 94 / 100)
    (hV : |val h + val l - v| ≤ 1 / 2 ^ 54 - 1 / 2 ^ 70) :
    Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - v| ≤ ulp v := by
  have b := abs_le.1 hV
  have a1 : |val h + val l| ≤ 5 / 4 * |val h| := (abs_add_le _ _).trans (by linarith only [hl])
  have a2 : |val h| ≤ |val h + val l| + |val l| := by
    have := abs_sub (val h + val l) (val l); rwa [add_sub_cancel_right] at this
  have a3 : |val h + val l| = val h + val l := abs_of_nonneg (by linarith only [b.1, v0])
  rw [a3] at a1 a2
  have c0 : 2 / 5 ≤ |val h| := by linarith only [a1, b.1, v0]
  have c1 : |val h| ≤ 2 := by linarith only [a2, hl, b.2, v1]
  obtain ⟨f, e⟩ := fixDD_val m fh fl (le_trans (by norm_num) c0) (c1.trans (by norm_num)) hl
  have r := fixR_half hm (V := val h + val l) (by linarith only [b.1, v0]) (by linarith only [b.2, v1])
  have hu := ulp_ge_pow (v := v) (E := -1) (by
    rw [abs_of_pos (by linarith only [v0])]; norm_num; linarith only [v0])
  rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hu
  refine ⟨f, le_trans ?_ hu⟩
  rw [e]
  have := abs_sub_le (fixR m (val h + val l)) (val h + val l) v
  linarith only [this, r, hV]

end Mathri.F64
