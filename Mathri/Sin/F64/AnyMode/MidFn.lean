/-
The program of the second kernel (`Mathri.Sin.F64.AnyMode.Mid`): a cold function of `x` and a quarter turn or none, which
reduces once more and returns `h + l` (`midHLIR`). With FMA `h + l` is within `70·2^-69` of `sin(x + off·π/128)` on every
finite `|x| ≥ 2^-27` (`midHL_near`); without, in `Mathri.Sin.F64.AnyMode.NoFma.Mid`.
-/
module

public import Mathri.Sin.F64.AnyMode.Mid
public import Mathri.Sin.F64.AnyMode.Full
public import Mathri.Sin.F64.AnyMode.SinCos
import Mathri.Sin.F64.AnyMode.FullSpec
import Mathri.Sin.F64.RelLower
import Mathri.Cos.F64.AnyMode.FullSpec
import Mathri.Cos.F64.Lower
import Mathri.Cos.F64.AnyMode.Spec
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The width of its rounding test, `108·2^-69 = 1.6875·2^-63`. -/
def wMidE : Nat := 0x3c0b000000000000

theorem wMidE_val : Fin64 (ExecFloat.Binary.ofNatBits wMidE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wMidE : Binary64) = 108 / 2 ^ 69 := by
  have := of_decodes (w := wMidE) (q := 108 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-! ## The programs -/

/-- The kernel `midKer` at the row `ix`, on `[rl, rh, …]`. -/
def midKerIR {Γ : List Ty} (ws : List (BitVec 64)) (f : Bool) (ix : Exp (.f64 :: .f64 :: Γ) .u32) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "The table row i mod 256 holds sin and cos of i*pi/128 as sh + sl and ch + cl.") <|
    .let_ "j" (.shl ix 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  -- [cl, ch, sl, sh, j, rl, rh]
  (.note (.rem "\nrh^2 = z + ze exactly; t = (rh + rl)^2 - z, and rl*(1 - z/2), the part of the sine linear in rl.") <|
    .let_ "z" (.mul64 (v# 6) (v# 6))
  (.let_ "ze" (peIR f (v# 7) (v# 7) (v# 0))
  (.let_ "nz" (.mul64 (.f64 wNH) (v# 1))
  (.let_ "l1" (maIR f (v# 0) (v# 8) (v# 8))
  (.let_ "t" (maIR f (v# 10) (.add64 (v# 9) (v# 9)) (v# 2))
  -- [t, l1, nz, ze, z, cl, ch, sl, sh, j, rl, rh]
  (.note (.rem "\nPolynomials: v ~ sin rh - rh + rl*(1 - z/2) and q ~ cos rh - 1 + z/2.") <|
    .let_ "r3" (.mul64 (v# 11) (v# 4))
  (.let_ "v" (maIR f (v# 0) (maIR f (v# 5) (maIR f (v# 5) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 2))
  (.let_ "q" (.mul64 (.mul64 (v# 6) (v# 6)) (maIR f (v# 6) (.f64 wqC6) (.f64 wqC4)))
  -- [q, v, r3, t, l1, nz, ze, z, cl, ch, sl, sh, j, rl, rh]
  (.note (.rem "\ns0 = sh + ch*rh and the parts lost: that of the sum, of ch*rh (exact), and those of sl and cl.") <|
    .let_ "p" (.mul64 (v# 9) (v# 14))
  (.let_ "pe" (peIR f (v# 10) (v# 15) (v# 0))
  (.let_ "s0" (.add64 (v# 13) (v# 1))
  (.let_ "a" (.add64 (.add64 (.add64 (.sub64 (v# 14) (v# 0)) (v# 2)) (maIR f (v# 8) (v# 13) (v# 13))) (maIR f (v# 11) (v# 17) (v# 1)))
  -- [a, s0, pe, p, q, v, r3, t, l1, nz, ze, z, cl, ch, sl, sh, j, rl, rh]
  (.note (.rem "\nh = s0 + w, w + we = -sh*z/2 exactly, and the parts lost here.") <|
    .let_ "hs" (.mul64 (.f64 wNH) (v# 15))
  (.let_ "w" (.mul64 (v# 0) (v# 12))
  (.let_ "we" (peIR f (v# 1) (v# 13) (v# 0))
  (.let_ "h" (.add64 (v# 4) (v# 1))
  (.let_ "b" (.add64 (.add64 (.sub64 (v# 5) (v# 0)) (v# 2)) (maIR f (v# 3) (v# 11) (v# 1)))
    -- [b, h, we, w, hs, a, s0, pe, p, q, v, r3, t, l1, nz, ze, z, cl, ch, sl, sh, j, rl, rh]
    (.tcons (v# 1) (.tcons (maIR f (v# 18) (v# 10) (maIR f (v# 20) (v# 9) (.add64 (v# 5) (v# 0)))) .tnil)))))))))))))))))))))))

theorem midKerIR_evalM {Γ : List Ty} (ws : List (BitVec 64)) (f : Bool) (ix : Exp (.f64 :: .f64 :: Γ) .u32) (m : Mode)
    (pool : Nat → Binary32) (rh rl : Binary64) (ρ : Env Γ) {i : BitVec 32}
    (hi : ix.evalM m pool (.cons rl (.cons rh ρ)) = i) :
    (midKerIR ws f ix).evalM m pool (.cons rl (.cons rh ρ)) =
      ((midKer ws m f i rh rl).1, (midKer ws m f i rh rl).2, ()) := by
  simp only [midKerIR, Exp.evalM, maIR_evalM, peIR_evalM, Env.get, hi, midKer, midRow, ahWord, anPoly]

/-- `h + l` after the reduction `R` of `x`. -/
def midOf (ws : List (BitVec 64)) (m : Mode) (f : Bool) (off : BitVec 32) (R : BitVec 32 × Binary64 × Binary64) :
    Binary64 × Binary64 := midKer ws m f (R.1 + off) R.2.1 R.2.2

/-- The call, on `x` and `off`; `red` the reduction, named `rname`. -/
def midHLIR {Γ : List Ty} (ws : List (BitVec 64)) (f : Bool) (name rname : String)
    (red : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64])) (off : BitVec 32) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .u32]) (params := ["x", "off"]) name .cold
    (.note (.rem "In any rounding mode: h + l ~ sin(x + off*pi/128) within 2^-62.8 of it, for what the rounding test of a\n\
        shorter kernel did not decide.") <|
      .let_ "ux" (.bits64 (v# 1))
      (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
      (.unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
        (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) rname .hot red
          (.tcons (v# 3) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
        (midKerIR ws f (.iadd (v# 2) (v# 5))))))
    (.tcons x (.tcons (.word off) .tnil))

theorem midHLIR_evalM {Γ : List Ty} (ws : List (BitVec 64)) (f : Bool) (name rname : String)
    {red : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64])} (off : BitVec 32) (x : Exp Γ .f64) (m : Mode)
    (pool : Nat → Binary32) (ρ : Env Γ) {X : Binary64} (hX : x.evalM m pool ρ = X) {R : BitVec 32 × Binary64 × Binary64}
    (hR : red.evalM m pool (env3 X) = (R.1, R.2.1, R.2.2, ())) :
    (midHLIR ws f name rname red off x).evalM m pool ρ = ((midOf ws m f off R).1, (midOf ws m f off R).2, ()) := by
  unfold env3 at hR
  unfold midHLIR
  simp only [Exp.evalM, Env.pushT, List.reverseAux, Env.get, hX]
  erw [hR]
  exact midKerIR_evalM ws f _ m pool _ _ _ rfl

/-! ## With FMA -/

/-- `h + l` close to `sin(x + off·π/128)`. -/
noncomputable def midHL (ws : List (BitVec 64)) (m : Mode) (off : BitVec 32) (x : Binary64) : Binary64 × Binary64 :=
  midOf ws m true off (ahRed m x)

/-- From the kernel's error to what the rounding test needs. -/
theorem midNear {h l : Binary64} {s : ℝ} (hb : |s| ≤ 1) (hs1 : 1 / 2 ^ 61 ≤ |s|) (fh : Fin64 h) (fl : Fin64 l)
    (e : |val h + val l - s| ≤ 70 / 2 ^ 69 * |s|) (bl : |val l| ≤ 1 / 4000 * |s|) :
    NearDD (ExecFloat.Binary.ofNatBits wMidE) h l s (108 / 2 ^ 69) (70 / 2 ^ 69) := by
  obtain ⟨fE, vE⟩ := wMidE_val
  refine ⟨fh, fl, fE, vE, by norm_num, by norm_num, by norm_num, e, bl, le_trans ?_ hs1, hb.trans ?_⟩
  · rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact one_le_zpow₀ (by norm_num) (by norm_num)

private theorem midHL_near {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (m : Mode) (off : BitVec 32) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) {s : ℝ}
    (hs : s = Real.sin (val x + (off.toNat : ℤ) * Real.pi / 128)) (hs1 : 1 / 2 ^ 61 ≤ |s|)
    (hs2 : |val x| < 2 ^ 29 → |val x| ≤ 2 ^ 84 * |s|) :
    NearDD (ExecFloat.Binary.ofNatBits wMidE) (midHL T.ws m off x).1 (midHL T.ws m off x).2 s (108 / 2 ^ 69) (70 / 2 ^ 69) := by
  obtain ⟨K, r, hidx, frh, frl, hX, hr, hh, hrh0, hred, hL, hLr⟩ := ah_red (m := m) hx hlo off.toNat hs hs1 hs2
  have hi : (((ahRed m x).1 + off).toNat : ℤ) % 256 = (K + off.toNat) % 256 := by rw [BitVec.toNat_add]; omega
  obtain ⟨g1, g2, g3, g4⟩ := midKer_near hok hcr m true hi frh frl hX hr hh hrh0 hred hL
    (hLr.trans (by linarith only [abs_nonneg r])) hs1
  exact midNear (by rw [hs]; exact Real.abs_sin_le_one _) hs1 g1 g2 g3 g4

/-- **The sine.** -/
theorem midSin_near {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wMidE) (midHL T.ws m 0#32 x).1 (midHL T.ws m 0#32 x).2 (Real.sin (val x))
      (108 / 2 ^ 69) (70 / 2 ^ 69) :=
  midHL_near hok hcr m 0#32 hx hlo (by simp) (sin_low_all hx hlo) fun h => (sin_low_rel (onGrid_val hx) hlo h).2

/-- **The cosine**, a quarter turn on. -/
theorem midCos_near {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wMidE) (midHL T.ws m 64#32 x).1 (midHL T.ws m 64#32 x).2 (Real.cos (val x))
      (108 / 2 ^ 69) (70 / 2 ^ 69) := by
  refine midHL_near hok hcr m 64#32 hx hlo ?_ (Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
    fun h => (Cos.cos_low_rel (onGrid_val hx) h).2
  rw [show val x + ((64#32).toNat : ℤ) * Real.pi / 128 = val x + Real.pi / 2 by
    rw [show (64#32).toNat = 64 from rfl]; push_cast; ring, Real.sin_add_pi_div_two]

end Mathri.Sin
