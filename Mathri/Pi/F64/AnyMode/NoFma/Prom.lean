/-
The promises of binary64 `sinpi`, `cospi` and `tanpi` for the FMA-free programs of every rounding
mode: a `_pN` outside round-to-nearest on every finite `x` (`Mathri.AltMode64`).
-/
module

public import Mathri.Pi.F64.AnyMode.NoFma.Spec
public import Mathri.Promise.Alt64
public import Mathri.Sin.F64.AnyMode.NoFma.Spec

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem pnf_key {f g : Fn1D} {F : Mode → Binary64 → Binary64} {m : Mode} (hm : m.InC)
    (hg : ∀ x, g.runM m x = F m x) (x : Binary64) :
    f.runAlt64 g wAnInf m x = f.run x ∨
      (alt64Cond wAnInf x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 g wAnInf m x = F m x) := by
  unfold Fn1D.runAlt64
  split_ifs with h
  · exact .inr ⟨h.2, hm.resolve_left h.1, hg x⟩
  · exact .inl rfl

theorem pnf_acc {p : ℤ} (hp : 0 ≤ p) {y : Binary64} {v : ℝ}
    (h : Fin64 y ∧ |val y - v| ≤ ulp v) : Acc64 (some p) y v := by
  refine ⟨h.1, h.2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
  exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)

/-- A program of `sinpi` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as
`sinpiNfFn`. -/
theorem sinpiNf_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : SinPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (name : String) (m : Mode) (hm : m.InC) :
    SinPiSpec64 (f.runAlt64 (sinpiNfFn T.ws name) wAnInf m) (some p) := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key := pnf_key (f := f) (g := sinpiNfFn T.ws name) (F := sinpiNfF T.ws) hm
    (sinpiNfFn_runM T.ws name m)
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hn
    · exact pnf_acc hp ((sinpiNfF_spec hok hcr hd hx).1 hn)
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h2 x hx n hn
    · exact (sinpiNfF_spec hok hcr hd hx).2 n hn
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd (anInf_cond hc) hx

/-- A program of `cospi` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as
`cospiNfFn`. -/
theorem cospiNf_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : CosPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (name : String) (m : Mode) (hm : m.InC) :
    CosPiSpec64 (f.runAlt64 (cospiNfFn T.ws name) wAnInf m) (some p) := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key := pnf_key (f := f) (g := cospiNfFn T.ws name) (F := cospiNfF T.ws) hm
    (cospiNfFn_runM T.ws name m)
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hn
    · exact pnf_acc hp ((cospiNfF_spec hok hcr hd hx).1 hn)
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h2 x hx n hn
    · exact (cospiNfF_spec hok hcr hd hx).2 n hn
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd (anInf_cond hc) hx

/-- A program of `tanpi` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as
`tanpiNfFn`. -/
theorem tanpiNf_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TanPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (name : String) (m : Mode) (hm : m.InC) :
    TanPiSpec64 (f.runAlt64 (tanpiNfFn T.ws name) wAnInf m) (some p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have key := pnf_key (f := f) (g := tanpiNfFn T.ws name) (F := tanpiNfF T.ws) hm
    (tanpiNfFn_runM T.ws name m)
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hn
    · exact pnf_acc hp ((tanpiNfF_spec hok hcr hd hx).1 hn)
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h2 x hx n hn
    · exact (tanpiNfF_spec hok hcr hd hx).2.1 n hn
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h3 x hx n hn
    · exact (tanpiNfF_spec hok hcr hd hx).2.2 n hn
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h4 x hx
    · exact absurd (anInf_cond hc) hx

end Mathri.Pi
