/-
The sine and cosine with FMA as double-doubles in any rounding mode, for every finite `|x| ≥ 2^-27`:
`anWHL m off x = (h, l)` within `336·2^-69` of `sin(x + off·π/128)`, relatively, from the wide reduction
(`Mathri.Sin.wRedM`) and the kernel of `Mathri.Sin.F64.AnyMode.Kernel` (`anWSin_near`). `anWHLIR` is the program.
-/
module

public import Mathri.Sin.F64.AnyMode.WideRed
public import Mathri.F64.ModeEnds
public import Mathri.Sin.F64.AnyMode.NoFma.In
import Mathri.Sin.F64.CR.Quick
import Mathri.Sin.F64.Core
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `(h, l)` close to `sin(x + off·π/128)`. -/
noncomputable def anWHL (vec : Bool) (ws : List (BitVec 64)) (m : Mode) (off : BitVec 32) (x : Binary64) : Binary64 × Binary64 :=
  anKer ws m true ((wRedM vec m x).1 + off) (wRedM vec m x).2.1 (wRedM vec m x).2.2

/-- `anWHL`, in the context `[ax, ux, x]`. -/
def anWHLIR (vec : Bool) (ws : List (BitVec 64)) (off : BitVec 32) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
    (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) (wRedName vec) .hot (wRedIR vec)
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "trig64_any_wide_kernel" .hot
      (anKerIR ws true) (.tcons (.iadd (v# 2) (.word off)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

theorem anWHLIR_evalM (vec : Bool) (ws : List (BitVec 64)) (off : BitVec 32) (m : Mode) (x : Binary64) :
    (anWHLIR vec ws off).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((anWHL vec ws m off x).1, (anWHL vec ws m off x).2, ()) := by
  have h := wRedIR_evalM vec m x
  simp only [anWHLIR, env3, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  simp only [anKerIR_evalM, anWHL]

private theorem wAnE_val : Fin64 (ExecFloat.Binary.ofNatBits wAnE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wAnE : Binary64) = 384 / 2 ^ 69 := by
  have := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- **`h + l` in any mode**, against `sin(x + off·π/128)`, for a value that is not small beside `x` below
`2^29`. -/
theorem anWHL_near (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (off : BitVec 32)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hs1 : 1 / 2 ^ 61 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)|)
    (hs2 : |val x| < 2 ^ 29 → |val x| ≤ 2 ^ 84 * |Real.sin (val x + off.toNat * Real.pi / 128)|) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) (anWHL vec T.ws m off x).1 (anWHL vec T.ws m off x).2
      (Real.sin (val x + off.toNat * Real.pi / 128)) (384 / 2 ^ 69) (336 / 2 ^ 69) := by
  obtain ⟨K, hidx, frh, frl, hr, hh, hrh0, hρ1, hrel⟩ := wRedM_ok vec m hx hlo
  have hX : Real.sin (val x + off.toNat * Real.pi / 128) =
      Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128)) := by
    congr 1; push_cast; ring
  have hge := qk_sin_ge (K + off.toNat) hr
  rw [← hX] at hge
  have hb := Real.abs_sin_le_one (val x + off.toNat * Real.pi / 128)
  have le70 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61 := by norm_num
  obtain ⟨hR, hL⟩ := hrel _ hge (le70.trans hs1) hs2 (fun _ => hs1)
  have hi : ((((wRedM vec m x).1 + off).toNat : ℕ) : ℤ) % 256 = (K + off.toNat) % 256 := by
    rw [BitVec.toNat_add]; omega
  obtain ⟨g1, g2, g3, g4⟩ := anKer_near hok hcr m true hi frh frl hX hr hh hrh0 hρ1 hR hL (le70.trans hs1)
  obtain ⟨fE, vE⟩ := wAnE_val
  refine ⟨g1, g2, fE, vE, by norm_num, by norm_num, by norm_num, g3, g4, le_trans ?_ hs1, hb.trans ?_⟩
  · rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact one_le_zpow₀ (by norm_num) (by norm_num)

end Mathri.Sin
