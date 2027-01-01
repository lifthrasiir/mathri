/-
The rounding error of the sum `S(b)` of the fast binary32 `digamma` (`Mathri.Special.Digamma.F32.P0.Ker`) in every rounding mode (`sM_spec`),
all of whose operations are on positive values.
-/
module

public import Mathri.Special.Digamma.F32.P0.KerReal
import Mathri.Special.Digamma.F32.P0.KerLn
import Mathri.Special.Trigamma.F32.P0.Ap
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.Lgamma.F32.Log
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Digamma.F32.Fast

open Mathri.IR Mathri.F64 Mathri.Asinh Mathri.Special.Digamma FloatLib.Floats
open Mathri.Special.Trigamma (ApM)

set_option exponentiation.threshold 2000

/-! ## The sum of the shift -/

private theorem natM {w n : ℕ} (hw : decodes w n = true) (h0 : 1 ≤ n) (hn : n ≤ 2 ^ 20) : ApM 0 (d64 w) n := by
  obtain ⟨f, v⟩ := of_decodes hw
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have h2 : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
  have b1 : (2 : ℝ) ^ 20 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b2 : (1 : ℝ) / 2 ^ 600 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  exact Trigamma.apm_exact f (by rw [v]; norm_num) (b2.trans h1) (h2.trans b1)

theorem sM_spec (m : Mode) {c : Binary64} (fc : Fin64 c) (h0 : 1 / 2 ^ 27 ≤ val c) (h1 : val c ≤ 2 ^ 40) :
    Fin64 (sM m c) ∧ |val (sM m c) - sR (val c)| ≤ 45 / 2 ^ 51 * sR (val c) := by
  have b6 : (2 : ℝ) ^ 400 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have s6 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 400 := one_div_le_one_div_of_le (by positivity) b6
  have lo : ∀ {r : ℝ}, 1 / 2 ^ 400 ≤ r → 1 / 2 ^ 600 ≤ r := fun h => s6.trans h
  have hi : ∀ {r : ℝ}, r ≤ 2 ^ 400 → r ≤ 2 ^ 600 := fun h => h.trans b6
  have hc : ApM 0 c (val c) := Trigamma.apm_exact fc rfl (lo (le_trans (by norm_num) h0)) (hi (h1.trans (by norm_num)))
  have n4 := natM (w := w4) (n := 4) (by decide +kernel) (by norm_num) (by norm_num)
  have n6 := natM (w := w6) (n := 6) (by decide +kernel) (by norm_num) (by norm_num)
  have n7 := natM (w := w7) (n := 7) (by decide +kernel) (by norm_num) (by norm_num)
  have n10 := natM (w := w10) (n := 10) (by decide +kernel) (by norm_num) (by norm_num)
  have n12 := natM (w := w12) (n := 12) (by decide +kernel) (by norm_num) (by norm_num)
  have n84 := natM (w := w84) (n := 84) (by decide +kernel) (by norm_num) (by norm_num)
  have n504 := natM (w := w504) (n := 504) (by decide +kernel) (by norm_num) (by norm_num)
  have n720 := natM (w := w720) (n := 720) (by decide +kernel) (by norm_num) (by norm_num)
  push_cast at n4 n6 n7 n10 n12 n84 n504 n720
  unfold sM sR
  dsimp only
  have h7 := hc.add m n7 (by norm_num) (hi (by linarith only [h1, show (2 : ℝ) ^ 40 + 7 ≤ 2 ^ 400 by norm_num]))
  generalize hC : val c = C at *
  have C0 := hc.pos
  have l7 : 7 ≤ C + 7 := by linarith only [C0]
  have u7 : C + 7 ≤ 2 ^ 41 := by linarith only [h1, show (2 : ℝ) ^ 40 + 7 ≤ 2 ^ 41 by norm_num]
  generalize C + 7 = C7 at *
  generalize add64M m c (d64 w7) = c7 at *
  have t0 : 1 / 2 ^ 27 * 7 ≤ C * C7 := mul_le_mul h0 l7 (by norm_num) C0.le
  have t1 : C * C7 ≤ 2 ^ 40 * 2 ^ 41 := mul_le_mul h1 u7 (by linarith only [l7]) (by positivity)
  have ht := hc.mul m h7 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) t0)) (hi (t1.trans (by norm_num)))
  have hs := (hc.mono (Nat.zero_le 1)).add m h7 (by norm_num) (hi (by
    linarith only [h1, u7, show (2 : ℝ) ^ 40 + 2 ^ 41 ≤ 2 ^ 400 by norm_num]))
  have us : C + C7 ≤ 2 ^ 42 := by linarith only [h1, u7, show (2 : ℝ) ^ 40 + 2 ^ 41 ≤ 2 ^ 42 by norm_num]
  have ls : 7 ≤ C + C7 := by linarith only [C0, l7]
  generalize C + C7 = Cs at *
  generalize add64M m c c7 = cs at *
  generalize C * C7 = T at *
  generalize mul64M m c c7 = t at *
  replace ht := ht.mono (show 0 + (0 + 1) + 2 ≤ 3 by norm_num)
  replace hs := hs.mono (show 1 + 1 ≤ 2 by norm_num)
  have T0 := ht.pos
  have t1' : T ≤ 2 ^ 81 := t1.trans (by norm_num)
  have t0' : 1 / 2 ^ 25 ≤ T := le_trans (by norm_num) t0
  clear t0 t1 hc h7
  have ad : ∀ {k w : ℕ} {a : Binary64} {A N : ℝ}, ApM k a A → ApM 0 (d64 w) N → k ≤ 1000 → A ≤ 2 ^ 300 → N ≤ 2 ^ 20 →
      ApM (k + 1) (add64M m a (d64 w)) (A + N) := fun h h' hk hA hN =>
    h.add m (h'.mono (Nat.zero_le _)) hk (hi (by linarith only [hA, hN, show (2 : ℝ) ^ 300 + 2 ^ 20 ≤ 2 ^ 400 by norm_num]))
  have big : (2 : ℝ) ^ 81 ≤ 2 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have a1 := ht.mul m n4 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) (mul_le_mul_of_nonneg_right t0' (by norm_num))))
    (hi ((mul_le_mul_of_nonneg_right t1' (by norm_num)).trans (by norm_num)))
  have a2 := ad a1 n84 (by norm_num) ((mul_le_mul_of_nonneg_right t1' (by norm_num)).trans (by norm_num)) (by norm_num)
  have q0 : 1 / 2 ^ 25 * (1 / 2 ^ 25) ≤ T * T := mul_le_mul t0' t0' (by positivity) T0.le
  have q1 : T * T ≤ 2 ^ 81 * 2 ^ 81 := mul_le_mul t1' t1' T0.le (by positivity)
  have a3 := ht.mul m ht (by norm_num) (by norm_num) (lo (le_trans (by norm_num) q0)) (hi (q1.trans (by norm_num)))
  have l2 : 84 ≤ T * 4 + 84 := by linarith only [T0]
  have u2 : T * 4 + 84 ≤ 2 ^ 84 := by linarith only [t1', show (2 : ℝ) ^ 81 * 4 + 84 ≤ 2 ^ 84 by norm_num]
  have l4 := mul_le_mul l2 q0 (by positivity) a2.pos.le
  have u4 := mul_le_mul u2 q1 a3.pos.le (by positivity)
  have a4 := a2.mul m a3 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) l4)) (hi (u4.trans (by norm_num)))
  have a5 := ht.mul m n504 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) (mul_le_mul_of_nonneg_right t0' (by norm_num))))
    (hi ((mul_le_mul_of_nonneg_right t1' (by norm_num)).trans (by norm_num)))
  have u5 : T * 504 ≤ 2 ^ 90 := by linarith only [t1', show (2 : ℝ) ^ 81 * 504 ≤ 2 ^ 90 by norm_num]
  have a6 := ad a5 n720 (by norm_num) (u5.trans (by norm_num)) (by norm_num)
  have u7' : (T * 4 + 84) * (T * T) + (T * 504 + 720) ≤ 2 ^ 250 := by
    linarith only [u4, u5, show (2 : ℝ) ^ 84 * (2 ^ 81 * 2 ^ 81) + (2 ^ 90 + 720) ≤ 2 ^ 250 by norm_num]
  have l7' : 720 ≤ (T * 4 + 84) * (T * T) + (T * 504 + 720) := by linarith only [a4.pos, a5.pos]
  have a7 := a4.add m (a6.mono (by norm_num)) (by norm_num) (hi (u7'.trans (by norm_num)))
  have l8 := mul_le_mul ls l7' (by norm_num) hs.pos.le
  have u8 := mul_le_mul us u7' a7.pos.le (by positivity)
  have a8 := hs.mul m a7 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) l8)) (hi (u8.trans (by norm_num)))
  have d1 := ad ht n6 (by norm_num) (t1'.trans big) (by norm_num)
  have d2 := ad ht n10 (by norm_num) (t1'.trans big) (by norm_num)
  have d3 := ad ht n12 (by norm_num) (t1'.trans big) (by norm_num)
  have g : ∀ {N : ℝ}, 1 ≤ N → N ≤ 12 → 1 ≤ T + N ∧ T + N ≤ 2 ^ 82 := fun h h' =>
    ⟨by linarith only [T0, h], by linarith only [t1', h', show (2 : ℝ) ^ 81 + 12 ≤ 2 ^ 82 by norm_num]⟩
  have g6 := g (N := 6) (by norm_num) (by norm_num)
  have g10 := g (N := 10) (by norm_num) (by norm_num)
  have g12 := g (N := 12) (by norm_num) (by norm_num)
  have l9 := mul_le_mul t0' g6.1 (by norm_num) T0.le
  have u9 := mul_le_mul t1' g6.2 d1.pos.le (by positivity)
  have d4 := ht.mul m d1 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) l9)) (hi (u9.trans (by norm_num)))
  have l10 := mul_le_mul g10.1 g12.1 (by norm_num) d2.pos.le
  have u10 := mul_le_mul g10.2 g12.2 d3.pos.le (by positivity)
  have d5 := d2.mul m d3 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) l10)) (hi (u10.trans (by norm_num)))
  have l11 := mul_le_mul l9 l10 (by norm_num) d4.pos.le
  have u11 := mul_le_mul u9 u10 d5.pos.le (by positivity)
  have d6 := d4.mul m d5 (by norm_num) (by norm_num) (lo (le_trans (by norm_num) l11)) (hi (u11.trans (by norm_num)))
  have r := a8.div m d6 (by norm_num) (by norm_num)
    (lo (by
      rw [le_div_iff₀ d6.pos]
      exact (mul_le_mul_of_nonneg_left u11 (by positivity)).trans (le_trans (by norm_num) l8)))
    (hi (by
      rw [div_le_iff₀ d6.pos]
      exact u8.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left l11 (by positivity : (0 : ℝ) ≤ 2 ^ 400)))))
  replace r := r.mono (show _ ≤ 45 by norm_num)
  refine ⟨r.fin, ?_⟩
  have := r.err
  push_cast at this
  exact this

end Mathri.Special.Digamma.F32.Fast
