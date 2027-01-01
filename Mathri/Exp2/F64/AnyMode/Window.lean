/-
The FMA programs keep their directed kernels in the central range. They share
the two shortcuts of the FMA-free wide programs. When neither applies the
original program runs in round-to-nearest.
-/
module

public import Mathri.Promise.Window64
public import Mathri.Exp2.F64.AnyMode.NoFma.Inst
public import Mathri.Exp.F64.AnyMode.NoFma.Inst
public import Mathri.Exp10.F64.AnyMode.NoFma.Inst
public import Mathri.Exp.F64.AnyMode.Deg4
public import Mathri.Exp2.F64.AnyMode.Bias
public import Mathri.Exp2.F64.AnyMode.Deg4Inst
public import Mathri.Exp10.F64.AnyMode.Deg4
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2.Window

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- Use word immediates for the flag operands in the scalar helper. -/
def endValues : Exp [.f64] .f64 :=
  let top : Exp [.f64] .u64 := .shr (.bits64 (v# 0)) 52
  let ov : Exp [.f64] .bool := .ult (.isub top (.word 0x40a#64)) (.word 0x3f5#64)
  let uf : Exp [.f64] .bool := .ult (.word 0xc09#64) top
  .flag .overflow (.ofBits64 (.ite ov (.word 0x7fe0000000000000#64) (.word 0#64))) <|
  .flag .underflow (.ofBits64 (.ite uf (.word 1#64) (.word 0#64))) <|
  .ofBits64 (.ite (.ult (.and top (.word 2047#64)) (.word 967#64)) (.word 0x3ff0000000000000#64)
    (.ite posE (.word 0x7ff0000000000000#64) (.word 0#64)))

/-- Test the exponent field. Values with field 967 through 1033 and
nonfinite inputs need the full program when the fast path misses. -/
def quickE : Exp [.f64] .bool :=
  let e : Exp [.f64] .u64 := .and (.shr (.bits64 (v# 0)) 52) (.word 2047#64)
  .eq (.or (.ite (.ult (.isub e (.word 967#64)) (.word 67#64)) (.word 1#32) (.word 0#32))
    (.ite (.ult e (.word 2047#64)) (.word 0#32) (.word 1#32))) (.word 0#32)

private theorem top_eq (x : Binary64) :
    ((bits64 x >>> 52) &&& 2047#64).toNat = ExecFloat.Binary.toNatBits x % 2^63 / 2^52 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, word64_toNat, Nat.shiftRight_eq_div_pow,
    show (2047#64).toNat = 2^11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem quickE_ok (m : Mode) (pool : ℕ → Binary32) (x : Binary64)
    (B : BitVec 64) (hB : 0x3c70000000000000 < B.toNat ∧ B.toNat < 0x40a0000000000000)
    (h : quickE.evalM m pool (.cons x .nil) = true) :
    (quickCond B.toNat 0x40a0000000000000).evalM m pool (.cons x .nil) = true := by
  unfold quickE at h
  simp only [Exp.evalM, Env.get, decide_eq_true_eq] at h
  rw [BitVec.toNat_sub, top_eq, show (967#64).toNat = 967 from rfl,
    show (67#64).toNat = 67 from rfl, show (2047#64).toNat = 2047 from rfl] at h
  have hn : (BitVec.ofNat 64 B.toNat).toNat = B.toNat := by simp
  have hd : (BitVec.ofNat 64 (0x40a0000000000000 - B.toNat)).toNat =
      0x40a0000000000000 - B.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv : 0x40a0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2^63 ∧
      ExecFloat.Binary.toNatBits x % 2^63 < 0x7ff0000000000000 ∨
      ExecFloat.Binary.toNatBits x % 2^63 < 0x3c70000000000000 := by
    split at h <;> split at h <;> first | contradiction | omega
  have h1 : ¬(axE.evalM m pool (.cons x .nil) - BitVec.ofNat 64 B.toNat).toNat <
      (BitVec.ofNat 64 (0x40a0000000000000 - B.toNat)).toNat := by
    rw [BitVec.toNat_sub, axE_toNat, hn, hd]
    omega
  have h2 : (axE.evalM m pool (.cons x .nil)).toNat < (0x7ff0000000000000#64).toNat := by
    rw [axE_toNat, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
    omega
  unfold quickCond
  simp only [Exp.evalM, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem endValues_eq (m : Mode) (pool : ℕ → Binary32) (x : Binary64) :
    endValues.evalM m pool (.cons x .nil) = wideEndIR.evalM m pool (.cons x .nil) := by
  unfold endValues wideEndIR smallE axE posE
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rw [top_eq, word64_abs_toNat, show (967#64).toNat = 967 from rfl,
    show (0x3c70000000000000#64).toNat = 0x3c70000000000000 from rfl]
  split_ifs <;> first | rfl | omega

/-- Outside the fast path, return NaN on the inputs that need the full program. -/
def ends : Fn1D :=
  ⟨"mathri_exp_window_ends", .ite quickE
    endValues (.ofBits64 (.word (.ofNat 64 wNaN64)))⟩

/-- Each result comes from one of three proved programs, even if the FMA
kernel covers a wider interval than the FMA-free one (as for exp10). -/
theorem choose (f g : Fn1D) (hi lo b B : BitVec 64) (fast : Exp [.f64] .f64)
    (acc : Exp (.u64 :: MainCtx) .f64) (intExact : Bool) (name : String)
    (hB : 0x3c70000000000000 < B.toNat ∧ B.toNat < 0x40a0000000000000) (hb : B.toNat ≤ b.toNat)
    (m : Mode) (x : Binary64) :
    let r := f.runWindow64 g ends wTiny64 b m x
    r = f.run x ∨ r = f.runAlt64 g b m x ∨
      r = f.runAlt64 (wideFn hi lo B fast acc intExact name) wEvery64 m x := by
  dsimp only
  by_cases hm : m = .nearest
  · exact Or.inl (ite_eq_left hm)
  by_cases h : alt64Cond b x ∧ ¬alt64Cond wTiny64 x
  · right; left
    unfold Fn1D.runWindow64 Fn1D.runAlt64
    rw [ite_eq_right hm, ite_eq_left h, ite_eq_left ⟨hm, h.1⟩]
  have hn : ¬(alt64Cond B x ∧ ¬alt64Cond wTiny64 x) :=
    fun t => h ⟨lt_of_lt_of_le t.1 hb, t.2⟩
  let pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w
  have hc : ¬ (wideRange B.toNat).evalM m pool (.cons x .nil) = true := by
    rw [wideRange_iff _ _ _ hB.1 (hB.2.trans (by decide))]
    unfold alt64Cond at hn
    rw [word64_abs_toNat, show wTiny64.toNat = 0x3c70000000000000 from rfl] at hn
    omega
  have he : alt64Cond wEvery64 x := by
    unfold alt64Cond
    rw [word64_abs_toNat, show wEvery64.toNat = 0xffffffffffffffff from rfl]
    omega
  unfold Fn1D.runWindow64
  rw [ite_eq_right hm, ite_eq_right h]
  split
  · exact Or.inl rfl
  · rename_i hok
    right; right
    unfold Fn1D.runAlt64
    rw [ite_eq_left ⟨hm, he⟩]
    by_cases he' : quickE.evalM m pool (.cons x .nil) = true
    · have hq := quickE_ok m pool x B hB he'
      unfold wideFn ends Fn1D.runM
      simp only [Exp.evalM, hc, he', hq, pool, Bool.false_eq_true, ↓reduceIte]
      exact endValues_eq m pool x
    · exfalso
      apply hok
      unfold ends Fn1D.runM
      simp only [Exp.evalM, he', pool, Bool.false_eq_true, ↓reduceIte]
      decide +kernel

/-- All clauses of these promises are pointwise. -/
private def Spec (dom hi lo : Binary64 → Prop) (good : Binary64 → Binary64 → Prop)
    (f : Binary64 → Binary64) : Prop :=
  (∀ x, Fin64 x → dom x → good x (f x)) ∧
  (∀ x, Fin64 x → hi x → f x = inf64) ∧
  (∀ x, Fin64 x → lo x → f x = zero64) ∧
  (∀ x, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f ninf64 = zero64

private theorem combine {dom hi lo : Binary64 → Prop} {good : Binary64 → Binary64 → Prop}
    {f g h r : Binary64 → Binary64}
    (hf : Spec dom hi lo good f) (hg : Spec dom hi lo good g) (hh : Spec dom hi lo good h)
    (hr : ∀ x, r x = f x ∨ r x = g x ∨ r x = h x) : Spec dom hi lo good r := by
  have pick (x : Binary64) (p : Binary64 → Prop) (a : p (f x)) (b : p (g x)) (c : p (h x)) : p (r x) := by
    rcases hr x with e | e | e <;> rw [e] <;> assumption
  obtain ⟨a, b, c, d, e, k⟩ := hf
  obtain ⟨a', b', c', d', e', k'⟩ := hg
  obtain ⟨a'', b'', c'', d'', e'', k''⟩ := hh
  exact ⟨fun x u v => pick x (good x) (a x u v) (a' x u v) (a'' x u v),
    fun x u v => pick x (· = inf64) (b x u v) (b' x u v) (b'' x u v),
    fun x u v => pick x (· = zero64) (c x u v) (c' x u v) (c'' x u v),
    fun x u => pick x (fun y => ExecFloat.Binary.isNaN y = true) (d x u) (d' x u) (d'' x u),
    pick inf64 (· = inf64) e e' e'', pick ninf64 (· = zero64) k k' k''⟩

open Mathri.Exp2 in
/-- `c` with `g` in the window in the directed modes, within the same bound there. -/
def exp2WindowP (c : CertifiedExp2) (hp : 0 ≤ c.p) (g : Mathri.IR.Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x → |val x| < 1000 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (2 : ℝ) ^ val x| ≤ 2 ^ c.p * ulp ((2 : ℝ) ^ val x))
    (name : String) : Window64 where
  entry := altExp2P c g hg name
  lo := wTiny64
  bounds := by change wTiny64.toNat < wAny.toNat ∧ wAny.toNat < 2^63; decide
  ends := ends
  theorem_ := "Mathri.Exp2.Window.exp2Window"
  anyMode m hm := by
    change Exp2Spec64 (c.fn.runWindow64 g ends
      wTiny64 wAny m) c.p
    refine combine (dom := fun x => val x < 1024)
      (hi := fun x => 1024 ≤ val x) (lo := fun x => val x ≤ -1075)
      (good := fun x y => Fin64 y ∧ |val y - (2 : ℝ) ^ val x| ≤ 2 ^ c.p * ulp ((2 : ℝ) ^ val x))
      (f := c.fn.run) (g := c.fn.runAlt64 g wAny m)
      (h := c.fn.runAlt64 (Mathri.Exp2.F64.AnyMode.NoFma.Inst.wide name) wEvery64 m)
      c.sound (exp2_alt64_specP c.sound hg m hm)
      (exp2_alt64_wide hp c.sound (Mathri.Exp2.F64.AnyMode.NoFma.Inst.wide_spec name) m hm) ?_
    exact choose c.fn g wHi64 wLo64 wAny wAny
      (anynFastIR Exp2.F64.Data.W Exp2.F64.AnyMode.Data.T512)
      (accCall Exp2.F64.Data.D _) true name (by decide) (by decide) m

open Mathri.Exp2 in
/-- `exp2WindowP` with the faithful program of every mode. -/
def exp2Window (c : CertifiedExp2) (hp : 0 ≤ c.p) (name : String) : Window64 :=
  exp2WindowP c hp (Mathri.Exp2.F64.AnyMode.Inst.any name) (fun m hm x hx h =>
    (Mathri.Exp2.F64.AnyMode.Inst.any_spec name m hm x hx h).imp_right fun e => e.trans (ulp_le_two_pow hp _)) name

open Mathri.Exp in
/-- `c` with `g` in the window in the directed modes, within the same bound there. -/
def expWindowP (c : CertifiedExp) (hp : 0 ≤ c.p) (g : Mathri.IR.Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x → |val x| < 690 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.exp (val x)| ≤ 2 ^ c.p * ulp (Real.exp (val x)))
    (name : String) : Window64 where
  entry := altExpP c g hg name
  lo := wTiny64
  bounds := by change wTiny64.toNat < wExpAny.toNat ∧ wExpAny.toNat < 2^63; decide
  ends := ends
  theorem_ := "Mathri.Exp2.Window.expWindow"
  anyMode m hm := by
    change ExpSpec64 (c.fn.runWindow64 g ends
      wTiny64 wExpAny m) c.p
    refine combine (dom := fun x => val x < 1024 * Real.log 2)
      (hi := fun x => 1024 * Real.log 2 ≤ val x) (lo := fun x => val x ≤ -1075 * Real.log 2)
      (good := fun x y => Fin64 y ∧ |val y - Real.exp (val x)| ≤ 2 ^ c.p * ulp (Real.exp (val x)))
      (f := c.fn.run) (g := c.fn.runAlt64 g wExpAny m)
      (h := c.fn.runAlt64 (Mathri.Exp.F64.AnyMode.NoFma.Inst.wide name) wEvery64 m)
      c.sound (exp_alt64_specP c.sound hg m hm)
      (exp_alt64_wide hp c.sound (Mathri.Exp.F64.AnyMode.NoFma.Inst.wide_spec name) m hm) ?_
    exact choose c.fn g wHiE64 wLoE64 wExpAny wExpAny
      (expnAnyIR Exp2.F64.AnyMode.Data.T512)
      (accCallE Mathri.Exp.F64.Inst.I Mathri.Exp2.F64.Data.D _) false name (by decide) (by decide) m

open Mathri.Exp in
/-- `expWindowP` with the faithful program of every mode. -/
def expWindow (c : CertifiedExp) (hp : 0 ≤ c.p) (name : String) : Window64 :=
  expWindowP c hp (Mathri.Exp.F64.AnyMode.Inst.any name) (fun m hm x hx h =>
    (Mathri.Exp.F64.AnyMode.Inst.any_spec name m hm x hx h).imp_right fun e => e.trans (ulp_le_two_pow hp _)) name

open Mathri.Exp10 in
/-- `c` with `g` in the window in the directed modes, within the same bound there. -/
def exp10WindowP (c : CertifiedExp10) (hp : 0 ≤ c.p) (g : Mathri.IR.Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x → |val x| < 300 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (10 : ℝ) ^ val x| ≤ 2 ^ c.p * ulp ((10 : ℝ) ^ val x))
    (name : String) : Window64 where
  entry := altExp10P c g hg name
  lo := wTiny64
  bounds := by change wTiny64.toNat < wExp10Any.toNat ∧ wExp10Any.toNat < 2^63; decide
  ends := ends
  theorem_ := "Mathri.Exp2.Window.exp10Window"
  anyMode m hm := by
    change Exp10Spec64 (c.fn.runWindow64 g ends
      wTiny64 wExp10Any m) c.p
    refine combine (dom := fun x => val x * Real.log 10 < 1024 * Real.log 2)
      (hi := fun x => 1024 * Real.log 2 ≤ val x * Real.log 10) (lo := fun x => val x * Real.log 10 ≤ -1075 * Real.log 2)
      (good := fun x y => Fin64 y ∧ |val y - (10 : ℝ) ^ val x| ≤ 2 ^ c.p * ulp ((10 : ℝ) ^ val x))
      (f := c.fn.run) (g := c.fn.runAlt64 g wExp10Any m)
      (h := c.fn.runAlt64 (Mathri.Exp10.F64.AnyMode.NoFma.Inst.wide name) wEvery64 m)
      c.sound (exp10_alt64_specP c.sound hg m hm)
      (exp10_alt64_wide hp c.sound (Mathri.Exp10.F64.AnyMode.NoFma.Inst.wide_spec name) m hm) ?_
    exact choose c.fn g wHiT64 wLoT64 wExp10Any Mathri.Exp10.F64.AnyMode.NoFma.Inst.wWide
      (e10nAnyIR Exp2.F64.AnyMode.Data.T512)
      (accCallE10 Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D _) false name (by decide) (by decide) m

open Mathri.Exp10 in
/-- `exp10WindowP` with the faithful program of every mode. -/
def exp10Window (c : CertifiedExp10) (hp : 0 ≤ c.p) (name : String) : Window64 :=
  exp10WindowP c hp (Mathri.Exp10.F64.AnyMode.Inst.any name) (fun m hm x hx h =>
    (Mathri.Exp10.F64.AnyMode.Inst.any_spec name m hm x hx h).imp_right fun e => e.trans (ulp_le_two_pow hp _)) name

/-- What `p4` promises is within the bound of `p30`. -/
theorem four_le (v : ℝ) : (2 : ℝ) ^ (4 : ℤ) * ulp v ≤ 2 ^ (30 : ℤ) * ulp v :=
  mul_le_mul_of_nonneg_right (by norm_num) (le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _))

/-- The FMA point programs of the three exponential families. -/
def entries : List Window64 :=
  [expWindow Mathri.Exp.F64.QuickInst.p0 (by decide) "mathri_exp_p0_any",
    expWindowP Mathri.Exp.F64.QuickInst.p1 (by decide) (Mathri.Exp2.Bias.expP1 "mathri_exp_p1_any")
      (fun m _ _ hx h => Mathri.Exp2.Bias.expP1_spec _ m hx h) "mathri_exp_p1_any",
    expWindowP Mathri.Exp.F64.QuickInst.p4 (by decide) (Mathri.Exp.F64.AnyMode.Deg4.deg4 "mathri_exp_p4_any")
      (fun m _ _ hx h => Mathri.Exp.F64.AnyMode.Deg4.deg4_spec _ m hx (h.trans (by norm_num))) "mathri_exp_p4_any",
    expWindowP Mathri.Exp.F64.QuickInst.p30 (by decide) (Mathri.Exp.F64.AnyMode.Deg4.deg4 "mathri_exp_p30_any")
      (fun m _ _ hx h => (Mathri.Exp.F64.AnyMode.Deg4.deg4_spec _ m hx (h.trans (by norm_num))).imp_right fun e => e.trans (four_le _)) "mathri_exp_p30_any",
    expWindowP Mathri.Exp.F64.QuickInst.p49 (by decide) (Mathri.Exp2.Deg4.schFn Mathri.Exp.wSchAE "mathri_exp_p49_any")
      (fun m _ _ hx h => Mathri.Exp.F64.AnyMode.Deg4.sch_spec _ m hx (h.trans (by norm_num))) "mathri_exp_p49_any",
    exp2Window Mathri.Exp2.F64.QuickInst.p0 (by decide) "mathri_exp2_p0_any",
    exp2WindowP Mathri.Exp2.F64.QuickInst.p1 (by decide) (Mathri.Exp2.Bias.exp2P1 "mathri_exp2_p1_any")
      (fun m _ _ hx h => Mathri.Exp2.Bias.exp2P1_spec _ m hx h) "mathri_exp2_p1_any",
    exp2WindowP Mathri.Exp2.F64.QuickInst.p4 (by decide) (Mathri.Exp2.F64.AnyMode.Deg4Inst.deg4 "mathri_exp2_p4_any")
      (fun m _ _ hx h => Mathri.Exp2.F64.AnyMode.Deg4Inst.deg4_spec _ m hx (h.trans (by norm_num))) "mathri_exp2_p4_any",
    exp2WindowP Mathri.Exp2.F64.QuickInst.p30 (by decide) (Mathri.Exp2.F64.AnyMode.Deg4Inst.deg4 "mathri_exp2_p30_any")
      (fun m _ _ hx h => (Mathri.Exp2.F64.AnyMode.Deg4Inst.deg4_spec _ m hx (h.trans (by norm_num))).imp_right fun e => e.trans (four_le _)) "mathri_exp2_p30_any",
    exp2WindowP Mathri.Exp2.F64.QuickInst.p49 (by decide) (Mathri.Exp2.Deg4.schFn Mathri.Exp2.wSchA2 "mathri_exp2_p49_any")
      (fun m _ _ hx h => Mathri.Exp2.F64.AnyMode.Deg4Inst.sch_spec _ m hx (h.trans (by norm_num))) "mathri_exp2_p49_any",
    exp10Window Mathri.Exp10.F64.QuickInst.p0 (by decide) "mathri_exp10_p0_any",
    exp10WindowP Mathri.Exp10.F64.QuickInst.p1 (by decide) (Mathri.Exp2.Bias.exp10P1 "mathri_exp10_p1_any")
      (fun m _ _ hx h => Mathri.Exp2.Bias.exp10P1_spec _ m hx h) "mathri_exp10_p1_any",
    exp10WindowP Mathri.Exp10.F64.QuickInst.p4 (by decide) (Mathri.Exp10.F64.AnyMode.Deg4.deg4 "mathri_exp10_p4_any")
      (fun m _ _ hx h => Mathri.Exp10.F64.AnyMode.Deg4.deg4_spec _ m hx (h.trans (by norm_num))) "mathri_exp10_p4_any",
    exp10WindowP Mathri.Exp10.F64.QuickInst.p30 (by decide) (Mathri.Exp10.F64.AnyMode.Deg4.deg4 "mathri_exp10_p30_any")
      (fun m _ _ hx h => (Mathri.Exp10.F64.AnyMode.Deg4.deg4_spec _ m hx (h.trans (by norm_num))).imp_right fun e => e.trans (four_le _)) "mathri_exp10_p30_any",
    exp10WindowP Mathri.Exp10.F64.QuickInst.p49 (by decide) (Mathri.Exp2.Deg4.schFn Mathri.Exp10.wSchAT "mathri_exp10_p49_any")
      (fun m _ _ hx h => Mathri.Exp10.F64.AnyMode.Deg4.sch_spec _ m hx (h.trans (by norm_num))) "mathri_exp10_p49_any"]

end Mathri.Exp2.Window
