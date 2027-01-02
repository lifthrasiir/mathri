/-
The second kernel (`Mathri.Sin.F64.AnyMode.MidFn`) without FMA, on the FMA-free reduction.
-/
module

public import Mathri.Sin.F64.AnyMode.MidFn
public import Mathri.Sin.F64.AnyMode.NoFma.Red
import Mathri.Sin.F64.AnyMode.NoFma.Spec
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `h + l` close to `sin(x + off·π/128)`, without FMA. -/
noncomputable def midNfHL (ws : List (BitVec 64)) (m : Mode) (off : BitVec 32) (x : Binary64) : Binary64 × Binary64 :=
  midOf ws m false off (nfRedM m x)

private theorem midNfHL_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (off : BitVec 32) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) {s : ℝ}
    (hs : s = Real.sin (val x + (off.toNat : ℤ) * Real.pi / 128)) (hs1 : 1 / 2 ^ 61 ≤ |s|) :
    NearDD (ExecFloat.Binary.ofNatBits wMidE) (midNfHL T.ws m off x).1 (midNfHL T.ws m off x).2 s
      (108 / 2 ^ 69) (70 / 2 ^ 69) := by
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfRedM_ok m hx hlo
  have hX : s = Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128)) := by
    rw [hs]; congr 1; push_cast; ring
  have hge := qk_sin_ge (K + off.toNat) hr
  rw [← hX] at hge
  have hi : (((nfRedM m x).1 + off).toNat : ℤ) % 256 = (K + off.toNat) % 256 := by rw [BitVec.toNat_add]; omega
  have h0 := abs_nonneg (val x - K * Real.pi / 128)
  obtain ⟨g1, g2, g3, g4⟩ := midKer_near hok hcr m false hi frh frl hX hr hh hrh0
    (by linarith only [hred, hge, hs1]) (by linarith only [hl, hge, hs1]) (by linarith only [hl, h0]) hs1
  exact midNear (by rw [hs]; exact Real.abs_sin_le_one _) hs1 g1 g2 g3 g4

/-- **The sine.** -/
theorem midNfSin_near {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wMidE) (midNfHL T.ws m 0#32 x).1 (midNfHL T.ws m 0#32 x).2 (Real.sin (val x))
      (108 / 2 ^ 69) (70 / 2 ^ 69) :=
  midNfHL_near hok hcr m 0#32 hx hlo (by simp) (sin_low_all hx hlo)

/-- **The cosine**, a quarter turn on. -/
theorem midNfCos_near {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wMidE) (midNfHL T.ws m 64#32 x).1 (midNfHL T.ws m 64#32 x).2 (Real.cos (val x))
      (108 / 2 ^ 69) (70 / 2 ^ 69) := by
  refine midNfHL_near hok hcr m 64#32 hx hlo ?_ (Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
  rw [show val x + ((64#32).toNat : ℤ) * Real.pi / 128 = val x + Real.pi / 2 by
    rw [show (64#32).toNat = 64 from rfl]; push_cast; ring, Real.sin_add_pi_div_two]

end Mathri.Sin
