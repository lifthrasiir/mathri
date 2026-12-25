/-
`a·b + c` in binary64, in any rounding mode, with one rounding (an FMA) or with two (a product and a sum,
`nf`): what the arms of `log1pf`, `log2p1f` and `log10p1f` (`Mathri.Log1p.F32.CR.LK.Arms`) are written in, so
that one proof covers the programs with FMA and without. Their brackets, `2^-38` and relative `2^-41`, leave
room for the second rounding (`rm_lpMa`).
-/
module

public import Mathri.IR.Mode
public import Mathri.F64.Mode
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `a·b + c`. -/
def lpMaM (nf : Bool) (m : Mode) (a b c : Binary64) : Binary64 :=
  if nf then add64M m (mul64M m a b) c else fma64M m a b c

def lpMaIR (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then .add64 (.mul64 a b) c else .fma64 a b c

theorem lpMaIR_evalM (nf : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a b c : Exp Γ .f64)
    (ρ : Env Γ) : (lpMaIR nf a b c).evalM m pool ρ =
      lpMaM nf m (a.evalM m pool ρ) (b.evalM m pool ρ) (c.evalM m pool ρ) := by
  cases nf <;> rfl

/-- **The error**, of both. -/
theorem rm_lpMa (nf : Bool) (m : Mode) {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b)
    (hc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hAB : A * B + C ≤ 2 ^ 60) :
    Fin64 (lpMaM nf m a b c) ∧ |val (lpMaM nf m a b c) - (val a * val b + val c)| ≤
      (|val a * val b + val c| + 101 / 100 * |val a * val b|) / 2 ^ 52 + 5 * η := by
  have hC0 := (abs_nonneg _).trans hC
  have hη : 0 ≤ η := (zpow_pos (by norm_num) _).le
  have p0 := abs_nonneg (val a * val b)
  cases nf
  · obtain ⟨f, e, -⟩ := rm_fma m ha hb hc hA hB hC (by linarith only [hAB])
    refine ⟨f, le_trans e ?_⟩
    rw [u_val]; linarith only [p0, hη]
  · obtain ⟨f1, e1, b1⟩ := rm_mul m ha hb hA hB (by linarith only [hAB, hC0])
    obtain ⟨f2, e2, -⟩ := rm_add m f1 hc b1 hC (by linarith only [hAB, hC0])
    refine ⟨f2, ?_⟩
    rw [u_val] at e1 e2
    have t1 := abs_add_le (val (mul64M m a b) - val a * val b) (val a * val b + val c)
    rw [show val (mul64M m a b) - val a * val b + (val a * val b + val c) = val (mul64M m a b) + val c by
      ring] at t1
    have t2 := abs_add_le (val (add64M m (mul64M m a b) c) - (val (mul64M m a b) + val c))
      (val (mul64M m a b) - val a * val b)
    rw [show val (add64M m (mul64M m a b) c) - (val (mul64M m a b) + val c) +
      (val (mul64M m a b) - val a * val b) = val (add64M m (mul64M m a b) c) - (val a * val b + val c) by
        ring] at t2
    show |val (add64M m (mul64M m a b) c) - _| ≤ _
    have e1' : |val (mul64M m a b) - val a * val b| ≤ 2 * (1 / 2 ^ 53) * |val a * val b| + 2 * η := e1
    have e2' : |val (add64M m (mul64M m a b) c) - (val (mul64M m a b) + val c)| ≤
      2 * (1 / 2 ^ 53) * |val (mul64M m a b) + val c| + 2 * η := e2
    linarith only [t1, t2, e1', e2', p0, hη]

end Mathri.Log.LK
