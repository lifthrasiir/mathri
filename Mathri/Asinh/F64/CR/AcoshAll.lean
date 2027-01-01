/-
The binary64 correctly rounded `acosh` with a fast path (`acoshFastFn`), and its correctness from that of its
slow path (`acoshFastFn_spec`): for every finite `x > 1`, `log` of the argument of
`Mathri.Asinh.F64.CR.AcoshFastX` below `2^50`, and of `2^2·(x/2)` from there on, as `2x` may overflow
(`Mathri.Log.F64.CR.FastDDOff`).
-/
module

public import Mathri.Asinh.F64.CR.AcoshFastXFn
public import Mathri.Log.F64.CR.FastDDOff
public import Mathri.Asinh.F64.Shell
import Mathri.Asinh.F64.AcoshCore
import Mathri.F64.Bits
import Mathri.F64.Ovf
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem abs_le_1024 {a : Binary64} (fa : Fin64 a) : |val a| ≤ 2 ^ (1024 : ℤ) := by
  refine (abs_val_le_max fa).trans ?_
  rw [posMax_eq, show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 53 * 2 ^ (971 : ℤ) by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num]
  exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le

private theorem lt_p50 {a : Binary64} (fa : Fin64 a) (h : a < d64 wP50) : val a ≤ 2 ^ (1022 : ℤ) := by
  obtain ⟨f50, v50⟩ := of_decodes (w := wP50) (q := 2 ^ 50) (by decide +kernel)
  push_cast at v50
  have h50 := (lt_iff fa f50).1 h
  rw [v50] at h50
  refine h50.le.trans ?_
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-! ## The shape -/

/-- The context of what follows the kernel: `[e, l, v2, h, a, t, s, v, d, lo, s, kf, v, iw, kk, u, ix, X, T, b, x]`. -/
abbrev FsCtxB : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64,
  .u64, .u64, .u64, .u64, .f64, .f64, .u64, .f64]

/-- `(b, T, X)` on `[a, …]`, `M` the tuple `(T, X)` below `2^50`. -/
def fsArgBIR {Γ : List Ty} (M : Exp (.f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: Γ) (.tup [.u64, .f64, .f64]) :=
  .ite (.expect (.lt64 (v# 0) (.f64 wP50)) true)
    (.unpack (names := ["T", "X"]) M (.tcons (.word 0#64) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.note (.rem "2a may overflow: a/2, and 2 more in the exponent") <|
     .tcons (.word 2#64) (.tcons (.f64 wZero64) (.tcons (.mul64 (v# 0) (.f64 wHalfP1)) .tnil)))

/-- `(X, T, b)`, `M` the pair `(X, T)` below `2^50`. -/
def fsArgB (M : Binary64 → Binary64 × Binary64) (a : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  if a < d64 wP50 then ((M a).1, (M a).2, 0#64) else (a * d64 wHalfP1, d64 wZero64, 2#64)

theorem fsArgBIR_eval {Γ : List Ty} {M : Exp (.f64 :: Γ) (.tup [.f64, .f64])}
    {N : Binary64 → Binary64 × Binary64} (a : Binary64) (ρ : Env Γ) (pool : Nat → Binary32)
    (hM : M.evalP pool (.cons a ρ) = ((N a).2, (N a).1, ())) :
    (fsArgBIR M).evalP pool (.cons a ρ) =
      ((fsArgB N a).2.2, (fsArgB N a).2.1, (fsArgB N a).1, ()) := by
  unfold fsArgBIR fsArgB
  by_cases hc : a < d64 wP50
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, hc, ↓reduceIte, hM]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, hc, ↓reduceIte]

/-- The program: `dom` the test on `x`, `arg` the tuple `(b, T, X)`, `fin` what follows the kernel. -/
def fsFnB (dom : Exp [.f64] .bool) (arg : Exp [.f64] (.tup [.u64, .f64, .f64])) (fin : Exp FsCtxB .f64)
    (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .ite (.expect dom true) (.unpack (names := ["b", "T", "X"]) arg (lfDDbIR fsP (g.cold cold
    (v# 20)) fin))
    (g.cold cold (v# 0))⟩

theorem fsFnB_run {dom : Exp [.f64] .bool} {arg : Exp [.f64] (.tup [.u64, .f64, .f64])}
    {fin : Exp FsCtxB .f64} {D : Bool} {A : Binary64 × Binary64 × BitVec 64} {f : Binary64 → Binary64}
    (x : Binary64) (g : Fn1D) (cold name : String)
    (hd : dom.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = D)
    (ha : arg.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (A.2.2, A.2.1, A.1, ()))
    (hf : ∀ e l v2 h a t s v d lo s' kf v' iw kk u ix X T b, fin.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons e (.cons l (.cons v2 (.cons h (.cons a (.cons t (.cons s (.cons v (.cons d (.cons lo
      (.cons s' (.cons kf (.cons v' (.cons iw (.cons kk (.cons u (.cons ix (.cons X (.cons T (.cons b
      (.cons x .nil))))))))))))))))))))) = f (h + l)) :
    (fsFnB dom arg fin g cold name).run x =
      if D = true then lfDDb fsP A.1 A.2.1 A.2.2 f (g.run x) else g.run x := by
  have hc := Fn1D.cold_eval g cold (v# 0) (.cons x .nil)
  have hk := lfDDbIR_eval fsP (Γ := [.f64]) (slow := g.cold cold (v# 20)) (fin := fin) (w := g.run x) (f := f)
    A.1 A.2.1 A.2.2 (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [Fn1D.cold_eval]; simp only [Exp.evalP, Env.get])
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hu : (Exp.unpack (names := ["b", "T", "X"]) arg (lfDDbIR fsP (g.cold cold (v# 20)) fin)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = lfDDb fsP A.1 A.2.1 A.2.2 f (g.run x) := by
    simp only [Exp.evalP, ha]; exact hk
  unfold fsFnB Fn1D.run Exp.eval
  rw [Exp.evalP, Exp.evalP, hd, hc, hu]
  simp only [Exp.evalP, Env.get]
  rfl

/-- `log(2a)` for `log(a + q)`, `q = √(a² ± 1)`, from `2^50` on. -/
private theorem big_log {a q : ℝ} (h50 : 2 ^ 50 ≤ a) (hq0 : 0 ≤ q) (hq : |q * q - a * a| ≤ 1) :
    34 ≤ Real.log (a + q) ∧ |Real.log (a / 2) + 2 * Real.log 2 - Real.log (a + q)| ≤ 1 / 2 ^ 99 := by
  have hA0 : 0 < a := lt_of_lt_of_le (by norm_num) h50
  have hs : 2 ^ 50 ≤ q + a := by linarith only [hq0, h50]
  have h3 : |q - a| * (q + a) ≤ 1 := by
    rw [← abs_of_nonneg (by linarith only [hq0, hA0] : 0 ≤ q + a), ← abs_mul]
    rw [show (q - a) * (q + a) = q * q - a * a by ring]; exact hq
  have h4 := mul_le_mul_of_nonneg_left hs (abs_nonneg (q - a))
  have h6 : |q - a| ≤ 1 / 2 ^ 50 := by linarith only [h3, h4]
  obtain ⟨d1, d2⟩ := abs_le.1 h6
  have hS : 0 < a + q := by linarith only [hs]
  have l1 := Real.log_two_gt_d9
  constructor
  · have h7 := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 50 ≤ a + q by linarith only [hs])
    rw [Real.log_pow] at h7; push_cast at h7; linarith only [h7, l1]
  · rw [show Real.log (a / 2) + 2 * Real.log 2 = Real.log (2 * a) by
      rw [Real.log_div hA0.ne' (by norm_num), Real.log_mul (by norm_num) hA0.ne']; ring,
      ← Real.log_div (by positivity) hS.ne']
    obtain ⟨lo, hi⟩ := Mathri.Real.log_bounds (div_pos (by positivity : 0 < 2 * a) hS)
    have e1 : 2 * a / (a + q) ≤ 1 + 1 / 2 ^ 99 := by
      rw [div_le_iff₀ hS]; linarith only [d1, hs]
    have e2 : 1 / (2 * a / (a + q)) ≤ 1 + 1 / 2 ^ 99 := by
      rw [one_div_div, div_le_iff₀ (by positivity)]; linarith only [d2, h50]
    rw [abs_le]; constructor <;> linarith only [lo, hi, e1, e2]

/-- The whole result, from the kernel's and the slow path's, for `log(a + q)`, `q = √(a² ± 1)`. -/
theorem fsDDb_of {M : Binary64 → Binary64 × Binary64} {a slow : Binary64} {f : Binary64 → Binary64} {q R : ℝ}
    (fa : Fin64 a) (hM : a < d64 wP50 → FsArg (M a).1 (M a).2 (val a + q)) (hq0 : 0 ≤ q)
    (hq : |q * q - val a * val a| ≤ 1) (hZ0 : 0 < val a + q) (hY : 1 / 2 ^ 27 ≤ |Real.log (val a + q)|)
    (hf : ∀ y : Binary64, Fin64 y → val y = Model.roundAt fmt (Real.log (val a + q)) →
      Fin64 (f y) ∧ val (f y) = Model.roundAt fmt R)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt R) :
    Fin64 (lfDDb fsP (fsArgB M a).1 (fsArgB M a).2.1 (fsArgB M a).2.2 f slow) ∧
      val (lfDDb fsP (fsArgB M a).1 (fsArgB M a).2.1 (fsArgB M a).2.2 f slow) = Model.roundAt fmt R := by
  unfold fsArgB
  by_cases hc : a < d64 wP50
  · simp only [hc, ↓reduceIte, lfDDb_zero]
    exact fsDD_of (hM hc) hZ0 hY hf hs
  · simp only [hc, ↓reduceIte]
    obtain ⟨f50, v50⟩ := of_decodes (w := wP50) (q := 2 ^ 50) (by decide +kernel)
    push_cast at v50
    have h50 : 2 ^ 50 ≤ val a := by
      by_contra h; push Not at h; exact hc ((lt_iff fa f50).2 (by rw [v50]; exact h))
    have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h50
    have h1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val a| := by
      rw [abs_of_pos ha0]
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1021 : ℤ) ≤ 0)
      rw [zpow_zero] at this; linarith only [this, h50]
    obtain ⟨fX, vX⟩ := half_exact64 fa h1
    obtain ⟨fT, vT⟩ := sp64_zero64
    obtain ⟨b1, b2⟩ := big_log h50 hq0 hq
    have hmax : val a ≤ 2 ^ (1024 : ℤ) := (le_abs_self _).trans (abs_le_1024 fa)
    have e2 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (1023 : ℤ) * 2 := by
      rw [← zpow_add_one₀ (by norm_num)]; norm_num
    unfold lfDDb lfEndF
    split_ifs with hx
    · exact hs
    · obtain ⟨k1, k2⟩ := lfDDb_four Mathri.Log.F64.CR.FastDDData.tab3 Mathri.Log.F64.CR.FastDDData.poly3
        le_rfl fX fT vT (by rw [vX]; linarith only [h50]) (by rw [vX]; linarith only [hmax, e2]) hY
        (by rw [vX, abs_of_nonneg (by linarith only [b1] : 0 ≤ Real.log (val a + q))]
            linarith only [b1, b2]) hx
      exact hf _ k1 k2

/-! ## `acosh` -/

/-- `1 < x < ∞`, by the word. -/
def acAllIR : Exp [.f64] .bool :=
  .ult (.isub (.bits64 (v# 0)) (.word 0x3ff0000000000001#64)) (.word 0x3fffffffffffffff#64)

/-- `h + l`. -/
def acFinBIR : Exp FsCtxB .f64 := .add64 (v# 3) (v# 1)

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def acoshFastFn (g : Fn1D) (cold name : String) : Fn1D := fsFnB acAllIR (fsArgBIR acXMIR) acFinBIR g cold name

/-- The test on the word of `x`. -/
def acAll (x : Binary64) : Bool :=
  decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 0x3ff0000000000001#64).toNat <
    (0x3fffffffffffffff#64).toNat)

theorem acoshFastFn_run (g : Fn1D) (cold name : String) (x : Binary64) :
    (acoshFastFn g cold name).run x = if acAll x = true then
      lfDDb fsP (fsArgB acXM x).1 (fsArgB acXM x).2.1 (fsArgB acXM x).2.2 (fun y => y) (g.run x)
        else g.run x := by
  unfold acoshFastFn
  refine fsFnB_run x g cold name ?_ (A := fsArgB acXM x) (fsArgBIR_eval x _ _ (acXMIR_eval x _ _)) ?_
  · simp only [acAllIR, Exp.evalP, Env.get]; rfl
  · intros
    simp only [acFinBIR, Exp.evalP, Env.get]

private theorem wa_1 : wordAbs 0x3ff0000000000001 = 1 + 1 / 2 ^ 52 := by unfold wordAbs; norm_num

/-- What the test says. -/
theorem acAll_spec {x : Binary64} (h : acAll x = true) : Fin64 x ∧ 1 + 1 / 2 ^ 52 ≤ val x := by
  have h1 := of_decide_eq_true h
  have hw := toNatBits_lt64 x
  have hb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  rw [BitVec.toNat_sub, hb,
    show (0x3ff0000000000001#64).toNat = 0x3ff0000000000001 from rfl,
    show (0x3fffffffffffffff#64).toNat = 0x3fffffffffffffff from rfl] at h1
  have h3 : 0x3ff0000000000001 ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by omega
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hp := (sign_word hf (by omega)).1 (by omega)
  have c0 := word_cmp hf (c := 0x3ff0000000000001) (by norm_num)
  rw [wa_1, abs_of_pos hp, hm] at c0
  refine ⟨hf, ?_⟩
  rcases Nat.lt_or_eq_of_le h3.1 with h | h
  · exact (c0.2.2 h).le
  · exact (c0.2.1 h.symm).ge

/-- The fast path, from its slow path. -/
private theorem acFast_spec {x slow : Binary64} (hd : acAll x = true)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.arcosh (val x))) :
    Fin64 (lfDDb fsP (fsArgB acXM x).1 (fsArgB acXM x).2.1 (fsArgB acXM x).2.2 (fun y => y) slow) ∧
      val (lfDDb fsP (fsArgB acXM x).1 (fsArgB acXM x).2.1 (fsArgB acXM x).2.2 (fun y => y) slow) =
        Model.roundAt fmt (Real.arcosh (val x)) := by
  obtain ⟨hx, h1⟩ := acAll_spec hd
  have hZ : Real.log (val x + √(val x * val x - 1)) = Real.arcosh (val x) := by
    rw [Real.arcosh, sq]
  have hY := arcosh_ge h1
  have hq0 := Real.sqrt_nonneg (val x * val x - 1)
  refine fsDDb_of hx (fun hc => ?_) hq0 ?_ (by linarith only [hq0, h1])
    (by rw [hZ]; exact le_trans (by linarith only [hY]) (le_abs_self _)) (fun y fy vy => ?_) hs
  · have := acX_spec hx h1 (lt_p50 hx hc)
    rwa [acX, ite_eq_left hc] at this
  · rw [Real.mul_self_sqrt (by
      have := mul_le_mul h1 h1 (by norm_num) (by linarith only [h1]); linarith only [this])]
    rw [show val x * val x - 1 - val x * val x = -1 by ring, abs_neg, abs_one]
  · rw [hZ] at vy
    exact ⟨fy, vy⟩

/-- **`acosh_cr` with its fast path is correctly rounded**, around a slow path that is. -/
theorem acoshFastFn_spec {g : Fn1D} (hg : AcoshSpec64CR g.run) (cold name : String) :
    AcoshSpec64CR (acoshFastFn g cold name).run := by
  have hr := acoshFastFn_run g cold name
  obtain ⟨hs, e1, e2⟩ := hg
  have off : ∀ x, ¬ acAll x = true → (acoshFastFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hd : acAll x = true
    · rw [hr, ite_eq_left hd]; exact acFast_spec hd (hs x hx h1)
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off x (fun h => hx ⟨(acAll_spec h).1, le_trans (by norm_num) (acAll_spec h).2⟩)]
    exact e2 x hx hi

end Mathri.Asinh
