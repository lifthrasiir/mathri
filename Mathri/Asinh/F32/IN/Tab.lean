/-
The interval versions of `asinhf`, `acoshf` and `atanhf` with FMA (docs/asinhf.md): the kernels of the fast
paths of the correctly rounded functions (`Mathri.Asinh.F32.CR.Tab`) with the neighbour test of
`Mathri.F32.Nbr`, in round-to-nearest:

    asinhf:  2^-4 ≤ |x| < 8:       y = the cells' kernel        within 25·2^-42 of arsinh x, relatively
             2^-12 ≤ |x| < 2^-4:   y = Taylor's polynomial      2^-39
    acoshf:  1 < x < 8:            y = the cells' kernel        30·2^-40
    atanhf:  2^-5 ≤ |x| < 1:       y = the kernel LK + 2^-39    2^-34 + 2^-36
             2^-12 ≤ |x| < 2^-5:   y = Taylor's polynomial      2^-44

    w = 2^i·(1 - δ);  lo = (float)(y - w),  hi = (float)(y + w)      2^i half a binary32 unit of y's binade
    [lo, hi] if they are adjacent in one binade, else slow(x)

with `δ` from `2^-12` to `2^-9`, the share of the inputs that go on to `slow`: a whole interval version
proved in every mode, called cold, which also takes the other inputs and the other modes. The fast paths need
no axiom.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Acosh
public import Mathri.Asinh.F32.CR.Tab.Atanh
public import Mathri.F32.NbrIR
public import Mathri.F32.DualIn
public import Mathri.IR.Cold
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.Log.F32.CR.LK.Err

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (Words OK lkKerM lkKerIR lkKerIR_evalM lkKerM_spec)
open Mathri.F32 (nbrSel32 nbrF32 nbrF32IR nbrF32IR_eval nbrOK32 EnclX nbrSel32_enclX dualInFn dualInFn_spec)

/-! ## The parts -/

/-- `24·2^52 + D`, for `D = 2^41`, `2^43` and `2^44 + 2^41`. -/
def wNbrAs : BitVec 64 := 0x0180020000000000#64
def wNbrAc : BitVec 64 := 0x0180080000000000#64
def wNbrAt : BitVec 64 := 0x0180120000000000#64

/-- `2^-39`. -/
def wAt39 : Nat := 0x3d80000000000000

/-- The kernel `k` with the neighbour test where `c`, else `els`. -/
def nbrArmIR {Γ : List Ty} (K : BitVec 64) (c : Exp Γ .bool) (k : Exp Γ .f64)
    (slow : Exp (.f32 :: .f32 :: .f64 :: .f64 :: Γ) (.tup [.f32, .f32])) (els : Exp Γ (.tup [.f32, .f32])) :
    Exp Γ (.tup [.f32, .f32]) := .ite c (.let_ k (nbrF32IR K .zero slow)) els

/-- What it computes. -/
def nbrArm (K : BitVec 64) (c : Bool) (y : Binary64) (z e : Binary32 × Binary32) : Binary32 × Binary32 :=
  if c = true then nbrSel32 (nbrF32 K y) z else e

private theorem evalP_eq (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) :
    e.evalP pool ρ = e.evalM .nearest pool ρ := by
  induction e with
  | _ => simp_all only [Exp.evalM, Exp.evalP] <;> rfl

private theorem nbrArmIR_eval {Γ : List Ty} (K : BitVec 64) {c : Exp Γ .bool} {k : Exp Γ .f64}
    {slow : Exp (.f32 :: .f32 :: .f64 :: .f64 :: Γ) (.tup [.f32, .f32])} {els : Exp Γ (.tup [.f32, .f32])}
    {ρ : Env Γ} {b : Bool} {y : Binary64} {z e : Binary32 × Binary32}
    (hc : c.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = b)
    (hk : k.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = y)
    (hz : ∀ a b c d, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d ρ)))) = (z.1, z.2, ()))
    (he : els.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = (e.1, e.2, ())) :
    (nbrArmIR K c k slow els).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrArm K b y z e).1, (nbrArm K b y z e).2, ()) := by
  unfold nbrArmIR nbrArm
  rw [Exp.evalP, Exp.evalP, hc, evalP_eq _ k, hk, he,
    nbrF32IR_eval K .zero (.cons y ρ) (fun a b c => hz a b c y)]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, Env.get]

private theorem run_of {f : Fn1I} {x : Binary32} {r : Binary32 × Binary32}
    (h : f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (r.1, r.2, ())) :
    f.run x = r := by
  unfold Fn1I.run Exp.eval
  dsimp only
  rw [h]

/-- The ends enclose, for a `y` with `|Y/y - 1|` small enough, as `slow`'s. -/
private theorem nbrArm_enclX {K : BitVec 64} {D : ℕ} (hK : K.toNat = 24 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {c : Bool} {y : Binary64} {z e : Binary32 × Binary32} {Y ε : ℝ}
    (h : c = true → Fin64 y ∧ 1 / 2 ^ 20 ≤ |val y| ∧ |val y| ≤ 200 ∧ |val y - Y| ≤ ε * |val y|)
    (hε : ε + 1 / 2 ^ 52 ≤ (D : ℝ) / 2 ^ 78) (hz : EnclX z.1 z.2 Y) (he : EnclX e.1 e.2 Y) :
    EnclX (nbrArm K c y z e).1 (nbrArm K c y z e).2 Y := by
  unfold nbrArm
  split_ifs with hc
  · obtain ⟨f, h1, h2, h3⟩ := h hc
    refine nbrSel32_enclX (fun hn => F32.nbr_enclX32 hK hD0 hD f ?_ ?_ h3 hε hn) hz
    · refine le_trans ?_ h1
      rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · refine h2.trans ?_
      have : (2 : ℝ) ^ (8 : ℤ) ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact le_trans (by norm_num) (this.trans (by linarith only [two_zpow_pos 126]))
  · exact he

/-- The small arguments' kernel, from its quotient. -/
private theorem small_ok {F r e : ℝ} (r0 : 1 / 2 ^ 13 ≤ |r|) (h : |F / r - 1| ≤ e - 1 / 2 ^ 50) :
    |r - F| ≤ e * |r| := by
  have hr : 0 < |r| := lt_of_lt_of_le (by norm_num) r0
  have hr0 : r ≠ 0 := abs_pos.1 hr
  rw [div_sub_one hr0, abs_div, div_le_iff₀ hr, abs_sub_comm] at h
  linarith only [h, hr]

/-- The words of a range of `|x|` are those of finite numbers, not zero. -/
private theorem range_ne {x : Binary32} {a b : ℕ} (ha : 2 ^ 23 ≤ a) (hb : a + b ≤ 0x7f800000)
    (h : ((F32.wordOf x &&& 0x7fffffff#32) - BitVec.ofNat 32 a).toNat < b) :
    F32.Fin32 x ∧ F32.val x ≠ 0 := by
  have e : a % 2 ^ 32 = a := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, F32.ax_toNat, BitVec.toNat_ofNat, e] at h
  have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  exact ⟨hx, (F32.val_word_sign x hx).2.2.1 (by omega)⟩

private theorem nbrArm_false {K : BitVec 64} {c : Bool} {y : Binary64} {z e : Binary32 × Binary32}
    (h : ¬ c = true) : nbrArm K c y z e = e := ite_eq_right h

/-! ## `asinhf` -/

/-- The ends of `asinhf` in round-to-nearest, around `f`. -/
def asInF (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  let ax := F32.wordOf x &&& 0x7fffffff#32
  nbrArm wNbrAs (decide ((ax - 0x3d800000#32).toNat < (0x03800000#32).toNat))
    (asKerM .nearest W ax (extM .nearest x)) (f x)
    (nbrArm wNbrAs (decide ((ax - 0x39800000#32).toNat < (0x04000000#32).toNat))
      (oddM .nearest 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7
        (extM .nearest x)) (f x) (f x))

/-- The program in round-to-nearest, with the table `W` and the slow program `g`. -/
def asInRnFn (W : List (BitVec 64)) (g : Fn1I) (cold name : String) : Fn1I where
  name := name
  body := .let_ (.bits (v# 0))
    (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (nbrArmIR wNbrAs (.expect (.ult (.isub (v# 0) (.word 0x3d800000#32)) (.word 0x03800000#32)) true)
      (asKerIR W) (g.cold cold (v# 6))
      (nbrArmIR wNbrAs (.ult (.isub (v# 0) (.word 0x39800000#32)) (.word 0x04000000#32))
        (oddIR 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7 (v# 2))
        (g.cold cold (v# 6)) (g.cold cold (v# 2)))))

theorem asInRnFn_run (W : List (BitVec 64)) (g : Fn1I) (cold name : String) (x : Binary32) :
    (asInRnFn W g cold name).run x = asInF W g.run x := by
  refine run_of ?_
  unfold asInRnFn asInF
  rw [Exp.evalP, Exp.evalP]
  exact nbrArmIR_eval wNbrAs rfl (asKerIR_evalM .nearest W _ _ x) (fun _ _ _ _ => Fn1I.cold_eval g cold _ _)
    (nbrArmIR_eval wNbrAs rfl (by simp only [oddIR, Exp.evalM, Env.get]; rfl)
      (fun _ _ _ _ => Fn1I.cold_eval g cold _ _) (Fn1I.cold_eval g cold _ _))

/-- **The ends of `asinhf`**, from a slow program that encloses strictly. -/
theorem asInF_spec {W : List (BitVec 64)} {t0 : List ℤ} {ts : List (List ℤ)} (hW : asTabOK W t0 ts = true)
    {f : Binary32 → Binary32 × Binary32} {x : Binary32} (hx : F32.Fin32 x)
    (hf : EnclX (f x).1 (f x).2 (Real.arsinh (F32.val x))) :
    EnclX (asInF W f x).1 (asInF W f x).2 (Real.arsinh (F32.val x)) := by
  unfold asInF
  refine nbrArm_enclX (D := 2 ^ 41) (ε := 25 / 2 ^ 42) (by decide) (by norm_num) (by norm_num) (fun hc => ?_)
    (by norm_num) hf
    (nbrArm_enclX (D := 2 ^ 41) (ε := 1 / 2 ^ 39) (by decide) (by norm_num) (by norm_num) (fun hc => ?_)
      (by norm_num) hf hf)
  · obtain ⟨y1, y4, fr, g, σ, hσ, hxσ, vr, g1, g2⟩ := asKerM_spec .nearest hW hx (of_decide_eq_true hc)
    set r := asKerM .nearest W (F32.wordOf x &&& 0x7fffffff#32) (extM .nearest x)
    set y := Real.arsinh |F32.val x|
    have gp : 1 / 128 ≤ g := by linarith only [g2, y1]
    have g0 : 0 < g := by linarith only [gp]
    have hy : Real.arsinh (F32.val x) = σ * y := by
      rcases hσ with rfl | rfl
      · rw [one_mul] at hxσ ⊢; exact congrArg Real.arsinh hxσ
      · rw [neg_one_mul] at hxσ ⊢
        rw [show F32.val x = -|F32.val x| from hxσ, Real.arsinh_neg]
    have aσ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have ar : |val r| = g := by rw [vr, abs_mul, aσ, one_mul, abs_of_pos g0]
    refine ⟨fr, by rw [ar]; exact le_trans (by norm_num) gp, by rw [ar]; linarith only [g1, y4, y1], ?_⟩
    rw [ar, hy, vr, ← mul_sub, abs_mul, aσ, one_mul, abs_le]
    constructor <;> linarith only [g1, g2, y1]
  · obtain ⟨lx, ux, hF, hP⟩ := as_small hx (of_decide_eq_true hc)
    obtain ⟨fr, r1, r2, hv⟩ := oddM_near .nearest (q1 := -1 / 6) (q2 := 3 / 40) (q3 := -5 / 112) (q4 := 35 / 1152)
      (c1 := 0xbfc5555555555555) (c2 := 0x3fb3333333333333) (c3 := 0xbfa6db6db6db6db7)
      (c4 := 0x3f9f1c71c71c71c7)
      (e := 1 / 2 ^ 39) (F := Real.arsinh) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by norm_num) hx lx ux hF hP
    have := small_ok r1 hv
    push_cast at this
    exact ⟨fr, le_trans (by norm_num) r1, r2.trans (by norm_num), this⟩

/-- On the zeros, the infinities and NaN the ends are `f`'s. -/
theorem asInF_else (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ F32.val x ≠ 0)) : asInF W f x = f x := by
  refine (nbrArm_false fun hc => h ?_).trans (nbrArm_false fun hc => h ?_)
  · exact range_ne (a := 0x3d800000) (b := 0x03800000) (by norm_num) (by norm_num) (of_decide_eq_true hc)
  · exact range_ne (a := 0x39800000) (b := 0x04000000) (by norm_num) (by norm_num) (of_decide_eq_true hc)

/-! ## `acoshf` -/

/-- The ends of `acoshf` in round-to-nearest, around `f`. -/
def acInF (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  nbrArm wNbrAc (acTest (F32.wordOf x)) (acKerM .nearest W (F32.wordOf x) (extM .nearest x)) (f x) (f x)

/-- The program in round-to-nearest, with the table `W` and the slow program `g`. -/
def acInRnFn (W : List (BitVec 64)) (g : Fn1I) (cold name : String) : Fn1I where
  name := name
  body := .let_ (.bits (v# 0))
    (nbrArmIR wNbrAc (.expect (.ult (.isub (.isub (v# 0) (.word 0x3f800000#32)) (.word 1#32))
        (.word 0x017fffff#32)) true)
      (acKerIR W) (g.cold cold (v# 5)) (g.cold cold (v# 1)))

theorem acInRnFn_run (W : List (BitVec 64)) (g : Fn1I) (cold name : String) (x : Binary32) :
    (acInRnFn W g cold name).run x = acInF W g.run x := by
  refine run_of ?_
  unfold acInRnFn acInF
  rw [Exp.evalP]
  exact nbrArmIR_eval wNbrAc rfl (acKerIR_evalM .nearest W _ x) (fun _ _ _ _ => Fn1I.cold_eval g cold _ _)
    (Fn1I.cold_eval g cold _ _)

/-- **The ends of `acoshf`**, from a slow program that encloses strictly. -/
theorem acInF_spec {W : List (BitVec 64)} {ts : List (List ℤ)} (hW : acTabOK W ts = true)
    {f : Binary32 → Binary32 × Binary32} {x : Binary32}
    (hf : EnclX (f x).1 (f x).2 (Real.arcosh (F32.val x))) :
    EnclX (acInF W f x).1 (acInF W f x).2 (Real.arcosh (F32.val x)) := by
  unfold acInF
  refine nbrArm_enclX (D := 2 ^ 43) (ε := 30 / 2 ^ 40) (by decide) (by norm_num) (by norm_num) (fun hc => ?_)
    (by norm_num) hf hf
  obtain ⟨a1, a2, fr, r1, r2⟩ := acKerM_spec .nearest hW hc
  set r := acKerM .nearest W (F32.wordOf x) (extM .nearest x)
  have r0 : 1 / 2 ^ 15 ≤ val r := by linarith only [r2, a1]
  have ar : |val r| = val r := abs_of_pos (lt_of_lt_of_le (by norm_num) r0)
  refine ⟨fr, by rw [ar]; exact le_trans (by norm_num) r0, by rw [ar]; linarith only [r1, a1, a2], ?_⟩
  rw [ar, abs_le]
  constructor <;> linarith only [r1, r2, a1]

/-- Off `(1, 8)` the ends are `f`'s. -/
theorem acInF_else (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ 1 < F32.val x)) : acInF W f x = f x :=
  nbrArm_false fun ht => h <| by
    unfold acTest at ht
    obtain ⟨hx, x1, -⟩ := cellC_spec .nearest (of_decide_eq_true ht)
    exact ⟨hx, x1⟩

/-! ## `atanhf` -/

/-- The kernel `LK` and half its bracket. -/
def atInKer (W : Words) (x : Binary32) : Binary64 :=
  add64M .nearest (lkKerM .nearest W (atArg .nearest x)) (f64w wAt39)

/-- The ends of `atanhf` in round-to-nearest, around `f`. -/
def atInF (W : Words) (f : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  nbrArm wNbrAt (atTest x) (atInKer W x) (f x)
    (nbrArm wNbrAs (decide (((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x03800000#32).toNat))
      (oddM .nearest 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c
        (extM .nearest x)) (f x) (f x))

/-- The program in round-to-nearest, with the words `W` of the kernel and the slow program `g`. -/
def atInRnFn (W : Words) (g : Fn1I) (cold name : String) : Fn1I where
  name := name
  body := .let_ (.bits (v# 0))
    (nbrArmIR wNbrAt (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3d000000#32))
        (.word 0x02800000#32)) true)
      (.add64 (lkKerIR W (.let_ (.ext (v# 1))
        (.div64 (.add64 (.f64 wOne64) (v# 0)) (.sub64 (.f64 wOne64) (v# 0))))) (.f64 wAt39))
      (g.cold cold (v# 5))
      (nbrArmIR wNbrAs (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32))
          (.word 0x03800000#32))
        (oddIR 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c (v# 1))
        (g.cold cold (v# 5)) (g.cold cold (v# 1))))

theorem atInRnFn_run (W : Words) (g : Fn1I) (cold name : String) (x : Binary32) :
    (atInRnFn W g cold name).run x = atInF W g.run x := by
  refine run_of ?_
  unfold atInRnFn atInF
  rw [Exp.evalP]
  exact nbrArmIR_eval wNbrAt rfl (by rw [Exp.evalM, lkKerIR_evalM]; rfl)
    (fun _ _ _ _ => Fn1I.cold_eval g cold _ _)
    (nbrArmIR_eval wNbrAs rfl (by simp only [oddIR, Exp.evalM, Env.get]; rfl)
      (fun _ _ _ _ => Fn1I.cold_eval g cold _ _) (Fn1I.cold_eval g cold _ _))

/-- **The ends of `atanhf`**, from a slow program that encloses strictly. -/
theorem atInF_spec {W : Words} (h : OK (1 / 2) W) {f : Binary32 → Binary32 × Binary32} {x : Binary32}
    (hx : F32.Fin32 x) (hf : EnclX (f x).1 (f x).2 (Real.artanh (F32.val x))) :
    EnclX (atInF W f x).1 (atInF W f x).2 (Real.artanh (F32.val x)) := by
  unfold atInF
  refine nbrArm_enclX (D := 2 ^ 44 + 2 ^ 41) (ε := 1 / 2 ^ 34 + 1 / 2 ^ 38) (by decide) (by norm_num) (by norm_num)
    (fun hc => ?_) (by norm_num) hf
    (nbrArm_enclX (D := 2 ^ 41) (ε := 1 / 2 ^ 44) (by decide) (by norm_num) (by norm_num) (fun hc => ?_)
      (by norm_num) hf hf)
  · obtain ⟨-, h1, -⟩ := atTest_spec hc
    obtain ⟨fv, v1, v2, hv⟩ := atArg_spec .nearest hx h1
    have a1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 ^ 27 := by
      rw [show (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have a2 : (2 : ℝ) ^ 27 < 2 ^ (129 : ℤ) := by norm_num
    obtain ⟨fr, hb, k1, k2⟩ := lkKerM_spec .nearest h fv (a1.trans v1) (v2.trans_lt a2)
    have hY := atTest_ge hc
    unfold atInKer
    set r := lkKerM .nearest W (atArg .nearest x)
    set Y := Real.artanh (F32.val x)
    obtain ⟨fc, vc⟩ := of_decodes (w := wAt39) (q := 1 / 2 ^ 39) (by decide +kernel)
    push_cast at vc
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    obtain ⟨fs, vs⟩ := add_ok fr fc (by rw [vc, abs_le]; constructor <;> linarith only [b1, b2])
    have e := rn_err (val r + val (f64w wAt39))
    have hs : |val r + val (f64w wAt39)| ≤ 181 := by
      rw [vc, abs_le]; constructor <;> linarith only [b1, b2]
    rw [← vs, vc] at e
    rw [vc] at hs
    obtain ⟨e1, e2⟩ := abs_le.1 e
    obtain ⟨w1, w2⟩ := abs_le.1 hv
    have e3 : |val (r + f64w wAt39) - Y| ≤ 1 / 2 ^ 39 := by
      rw [abs_le]; constructor <;> linarith only [e1, e2, w1, w2, k1, k2, hs]
    have e4 : 1 / 2 ^ 5 * (1 - 1 / 2 ^ 20) ≤ |val (r + f64w wAt39)| := by
      have := abs_sub_abs_le_abs_sub Y (val (r + f64w wAt39))
      rw [abs_sub_comm] at this; linarith only [this, e3, hY]
    refine ⟨fs, le_trans (by norm_num) e4, ?_, ?_⟩
    · show |val (r + f64w wAt39)| ≤ 200
      have := abs_sub_abs_le_abs_sub (val (r + f64w wAt39)) (val r + 1 / 2 ^ 39)
      linarith only [this, e, hs]
    · show |val (r + f64w wAt39) - Y| ≤ (1 / 2 ^ 34 + 1 / 2 ^ 38) * |val (r + f64w wAt39)|
      linarith only [e3, e4]
  · obtain ⟨lx, ux, hF, hP⟩ := at_small hx (of_decide_eq_true hc)
    obtain ⟨fr, r1, r2, hv⟩ := oddM_near .nearest (q1 := 1 / 3) (q2 := 1 / 5) (q3 := 1 / 7) (q4 := 1 / 9)
      (c1 := 0x3fd5555555555555) (c2 := 0x3fc999999999999a) (c3 := 0x3fc2492492492492)
      (c4 := 0x3fbc71c71c71c71c)
      (e := 1 / 2 ^ 44) (F := Real.artanh) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by norm_num) hx lx ux hF hP
    have := small_ok r1 hv
    push_cast at this
    exact ⟨fr, le_trans (by norm_num) r1, r2.trans (by norm_num), this⟩

/-- On the zeros and for `|x| ≥ 1`, infinities and NaN the ends are `f`'s. -/
theorem atInF_else (W : Words) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ |F32.val x| < 1 ∧ F32.val x ≠ 0)) : atInF W f x = f x := by
  refine (nbrArm_false fun hc => h ?_).trans (nbrArm_false fun hc => h ?_)
  swap
  · obtain ⟨hx, h0⟩ := range_ne (a := 0x39800000) (b := 0x03800000) (by norm_num) (by norm_num)
      (of_decide_eq_true hc)
    exact ⟨hx, (at_small hx (of_decide_eq_true hc)).2.1.trans_lt (by norm_num), h0⟩
  · obtain ⟨a, b, c⟩ := atTest_spec hc
    exact ⟨a, b.trans_lt (by norm_num), c⟩

end Mathri.Asinh.Tab
