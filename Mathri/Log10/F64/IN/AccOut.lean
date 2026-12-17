/-
The accurate path of the binary64 `log10_in`, as `log_in`'s (`Mathri.Log.F64.IN.AccOut`): `cr`'s
`T' = ⌊|S1 - S2|·C/2^256⌋` (`Mathri.Log10.lgT`), truncated toward zero by `log2_in`'s output
(`Mathri.Log2.l64OutTZ`): its word `c` has `log10 x - c` of the sign of `c`, and its ends enclose
`log10 x` under `Mathri.TMD.log10_in_tmd` (`lgAccIn_encl`), off the powers of ten. At
`Mathri.TMD.log10InHardX` it gives `Mathri.TMD.log10InHardLo`, the binary64 just below `log10 x`.
-/
module

public import Mathri.Log10.F64.CR.Acc
public import Mathri.Log2.F64.IN.AccOut
public import Mathri.Log10.F64.IN.TMD
import Mathri.F64.Ends

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- The accurate path of `log10_in` without the exception. -/
def lgAccInM (D : L64AccData) (W : ℕ) : ℕ :=
  l64OutTZ (lgT (l64AccKer D W).1 (l64AccKer D W).2) (decide ((l64AccKer D W).1 < (l64AccKer D W).2))

/-- **The accurate path of `log10_in`**: the truncated word from the word `W`. -/
def lgAccIn (D : L64AccData) (W : ℕ) : ℕ :=
  if W = Mathri.TMD.log10InHardX then Mathri.TMD.log10InHardLo else lgAccInM D W

set_option maxRecDepth 8000 in
/-- The exception: `[lo, hi]` around `log10 x`, `lo` and `hi` adjacent. -/
private theorem hard_encl {v : ℝ} (h1 : val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardLo : Binary64) < v)
    (h2 : v < val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardHi : Binary64)) :
    Mathri.TMD.log10InHardLo < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardLo : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardLo)
          (BitVec.ofNat 64 Mathri.TMD.log10InHardLo)).1
        (endsSF (ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardLo)
          (BitVec.ofNat 64 Mathri.TMD.log10InHardLo)).2 v := by
  simp only [Mathri.TMD.log10InHardLo, Mathri.TMD.log10InHardHi] at h1 h2 ⊢
  set c : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff75f49c6ad3bad with hcd
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x3ff75f49c6ad3bad) (q := 6578694934838189 / 2 ^ 52)
    (by decide +kernel)
  have hb : ExecFloat.Binary.toNatBits c = 0x3ff75f49c6ad3bad :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)
  have c0 : 0 < val c := by rw [vc]; norm_num
  refine ⟨by decide, fc, ?_⟩
  have se : SignW (BitVec.ofNat 64 0x3ff75f49c6ad3bad) (v - val c) := by
    rw [← hb]
    exact signW_of_val fc c0.ne' (fun _ => by linarith only [h1]) (fun h => by linarith only [h, c0])
  refine ends_encl_gapS fc c0.ne' se fun z hz => ⟨fun hcz => ?_, fun hzc => by linarith only [hzc, h1]⟩
  obtain ⟨-, hn⟩ := next_spec fc c0
  obtain ⟨-, hle⟩ := hn z hz hcz
  rw [hb, show 0x3ff75f49c6ad3bad + 1 = 0x3ff75f49c6ad3bae by norm_num] at hle
  linarith only [hle, h2]

set_option maxRecDepth 8000 in
/-- No binary64 lies strictly between the adjacent `log10InHardLo` and `log10InHardHi`. -/
theorem hard_ne {v : ℝ} (h1 : val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardLo : Binary64) < v)
    (h2 : v < val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardHi : Binary64)) :
    ∀ z : Binary64, Fin64 z → val z ≠ v := by
  simp only [Mathri.TMD.log10InHardLo, Mathri.TMD.log10InHardHi] at h1 h2
  intro z hz e
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x3ff75f49c6ad3bad) (q := 6578694934838189 / 2 ^ 52)
    (by decide +kernel)
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3ff75f49c6ad3bad : Binary64) =
      0x3ff75f49c6ad3bad := ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)
  have c0 : 0 < val (ExecFloat.Binary.ofNatBits 0x3ff75f49c6ad3bad : Binary64) := by rw [vc]; norm_num
  obtain ⟨-, hn⟩ := next_spec fc c0
  obtain ⟨-, hle⟩ := hn z hz (by rw [e]; exact h1)
  rw [hb, show 0x3ff75f49c6ad3bad + 1 = 0x3ff75f49c6ad3bae by norm_num] at hle
  linarith only [hle, h2, e]

set_option maxRecDepth 8000 in
/-- **The accurate path of `log10_in` encloses `log10 x`** (axiom `Mathri.TMD.log10_in_tmd`), on
every finite `x > 0` but the powers of ten. -/
theorem lgAccIn_encl {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (htmd : Mathri.TMD.Log10InTMD) {x : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) (h1 : ExecFloat.Binary.toNatBits x ∉ Mathri.Log10.log10Pow) :
    lgAccIn D (l64AccW x) < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (lgAccIn D (l64AccW x)) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (lgAccIn D (l64AccW x)))
          (BitVec.ofNat 64 (lgAccIn D (l64AccW x)))).1
        (endsSF (ExecFloat.Binary.ofNatBits (lgAccIn D (l64AccW x)))
          (BitVec.ofNat 64 (lgAccIn D (l64AccW x)))).2 (Real.logb 10 (val x)) := by
  obtain ⟨htmd, hh1, hh2⟩ := htmd
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x hx).2.1 (by omega); linarith
  by_cases hh : l64AccW x = Mathri.TMD.log10InHardX
  · -- the exception: `x` was not scaled, and `x'` is `x`
    unfold lgAccIn; rw [ite_eq_left hh]
    obtain ⟨sc, hsc, hW, hy⟩ := l64AccW_eq hx hpos
    obtain ⟨-, hlo, -, -⟩ := l64Pre_spec hx hpos hw63
    have hs0 : sc = 0 := by
      rw [hW] at hh; unfold Mathri.TMD.log10InHardX at hh; omega
    subst hs0
    rw [hW, zero_mul, add_zero] at hh
    have hx' : (l64Pre x).1 = ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardX := by
      rw [← hh, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [hx'] at hy hlo
    have hv : val x = val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardX : Binary64) := by
      have hp : (0 : ℝ) < val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10InHardX : Binary64) :=
        lt_of_lt_of_le (by positivity) hlo
      rw [Nat.cast_zero, mul_zero, sub_zero] at hy
      exact Real.logb_injOn_pos (by norm_num) hpos hp hy
    rw [hv]
    exact hard_encl hh1 hh2
  have hne : ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10InHardX := by
    intro h; apply hh
    have hm : wMinN.toNat = 2 ^ 52 := rfl
    unfold l64AccW l64Pre
    rw [h, hm, BitVec.toNat_ofNat, ite_eq_right (by unfold Mathri.TMD.log10InHardX; norm_num)]
    simp only [BitVec.or_zero, BitVec.toNat_ofNat]
    rw [h]; unfold Mathri.TMD.log10InHardX; norm_num
  unfold lgAccIn lgAccInM; rw [ite_eq_right hh]
  have hax := htmd x hx hpos h1 hne
  unfold Mathri.TMD.log10B at hax
  have hY0 := logb2_ge64 hx hpos
  have hYb := (abs_logb2_le64 hx hpos).trans (show (1074 : ℝ) ≤ 1075 by norm_num)
  obtain ⟨-, hE⟩ := l64AccKer_err hI hD hx hpos
  obtain ⟨hl1, hl0⟩ := lg_bounds hYb hY0
  rw [Mathri.Log10.logb10_eq] at hax ⊢
  have hYl : 1 / 2 ^ 55 ≤ |Real.logb 2 (val x) * Real.logb 10 2| := by
    rcases hl0 with h0 | h
    · exfalso
      obtain ⟨f0, v0⟩ := Mathri.F64.zero64_spec
      have := hax _ f0
      rw [v0, h0] at this
      norm_num at this
    · exact h
  exact l64OutTZ_encl hl1 hYl (lgT_err hYb (hY0.imp id (le_trans (by norm_num))) hE) hax

end Mathri.Log10
