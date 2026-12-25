/-
`r = z·R - 1` of the reduction `Mathri.Pow.F64.Dd.ddIn`, with FMA or without (`rOf`), and its program: exact both ways
(`rOf_val`), as `R` has 9 bits after the point (`Mathri.Pow.F64.spR`).
-/
module

public import Mathri.Pow.F64.Ma
public import Mathri.Pow.F64.CR.DdRed
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `r = z·R - 1`, exact with FMA or without. -/
def rOf (nf : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 := spR nf (zOf x) (rowOf T x) (d64 wM1)

theorem rOf_val (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {x : Binary64} (fx : Fin64 x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) : Fin64 (rOf nf T x) ∧ val (rOf nf T x) = val (ddIn T x).1 := by
  obtain ⟨fz, fR, z1, z2, hw, hg, N, vR, hN⟩ := ddIn_z hT fx h
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have az : |val (zOf x)| = val (zOf x) := abs_of_pos (by linarith only [z1])
  have e : (ddIn T x).1 = ExecFloat.Binary.fma (zOf x) (rowOf T x) (d64 wM1) := rfl
  have er : val (zOf x) * val (rowOf T x) + val (d64 wM1) = val (zOf x) * val (rowOf T x) - 1 := by rw [fM.2]; ring
  rw [← er] at hg
  obtain ⟨f, v⟩ := spR_val nf fz fR fM.1 (by rw [az]; exact le_trans (by norm_num) z1)
    (by rw [az]; linarith only [z2]) vR hN (C := -1) (by rw [fM.2]; norm_num)
    (.inr ⟨by norm_num, by rw [az]; linarith only [z1]⟩) hg
  have f2 := fma_fin fz fR fM.1 (by rw [er]; exact hw.trans (by norm_num))
  exact ⟨f, by rw [e, fma_exact f2 hg]; exact v⟩

/-- `ddIn_spec` with `rOf`. -/
theorem ddIn_specR (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {x : Binary64} (hx : Fin64 x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) : In (val x) (rOf nf T x) (ddIn T x).2.1 (ddIn T x).2.2 := by
  obtain ⟨f, v⟩ := rOf_val nf hT hx h
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := ddIn_spec hT hx h
  rw [← v] at h4 h5 h6
  exact ⟨f, h2, h3, h4, h5, h6⟩

/-- The program for `r` on `[i, u, ix, …]`. -/
def rIR (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u64 :: .u64 :: .u64 :: Γ) .f64 := match nf with
  | false => .fma64 (.ofBits64 (.iadd (.isub (v# 2) (.shl (.shr (v# 1) 52) 52)) (.word 0x4000000000000000#64)))
      (.ofBits64 (.table "" T (.trunc (v# 0)))) (.f64 wM1)
  | true => .let_ "z" (.ofBits64 (.iadd (.isub (v# 2) (.shl (.shr (v# 1) 52) 52)) (.word 0x4000000000000000#64)))
    (.let_ "R" (.ofBits64 (.table "" T (.trunc (v# 1)))) (spRIR true (.succ .zero) .zero (.f64 wM1)))

end Mathri.Pow.F64.Dd
