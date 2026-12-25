/-
What the binary64 `tanh` programs on tables run outside `[2^-27, 20)`, with no axiom:

    |x| < 2^-27       x                              (`…_p0`, `…_p2_tab`)
                      x and its neighbour toward 0   (`…_in`)
    20 ≤ |x| < ∞      ±1                             (`…_p0`, `…_p2_tab`)
                      ±[1 - 2^-53, 1]                (`…_in`)
    ±∞, NaN           the earlier program

Half of the finite binary64 are 20 and above, so that they are worth more than a cold call.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickFn
public import Mathri.Sinh.F64.Small
import Mathri.F64.Bits
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Class
import Mathri.F64.EndsZ
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Real.Tanh
import Mathri.Sinh.F64.CR.TanhQuickB
import Mathri.Sinh.F64.IN.Big
import Mathri.Sinh.F64.TanhSpec

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- The word of `∞`. -/
def wInfT : BitVec 64 := 0x7ff0000000000000#64

/-- The constant `c` with the sign of `x` (variable 0). -/
def sgnCIR (c : BitVec 64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .ofBits64 (.xor (.word c) (.and (.bits64 (v# 0)) (.word wSgn64)))

/-- The same. -/
def sgnCF (c : BitVec 64) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (c ^^^ (bits64 x &&& wSgn64)).toNat

/-- `x` below `2^-27`, `±1` from 20, `slow` on `±∞` and NaN. -/
def tanhTailFn (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wSmallLo))
    (.note (.rem "tanh x rounds to x below 2^-27 and to +-1 from 20 on") <| .flag .underflow (v# 0) (v# 0))
    (quickShellIR wWideHiT wInfT (sgnCIR 0x3ff0000000000000#64) (slow.far slowName (v# 0)))⟩

/-- The same for the interval program. -/
def tanhTailInFn (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wSmallLo))
    (.note (.rem "|x| < 2^-27: tanh x lies just inside x") <|
      .let_ "c" (v# 0) (.let_ "e" (.bits64 (.neg64 (v# 0))) endsSIR))
    (quickShellIR wWideHiT wInfT
      (.note (.rem "|x| >= 20: between 1 - 2^-53 and 1, with the sign of x") <|
      .let_ "c" (sgnCIR 0x3fefffffffffffff#64) (.let_ "e" (.bits64 (v# 0)) endsSIR))
      (slow.far slowName (v# 0)))⟩

theorem tanhTailFn_run (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (tanhTailFn slow slowName name).run x = tinyShellF (fun x => x)
      (quickShellF wWideHiT wInfT (sgnCF 0x3ff0000000000000#64) slow.run) x := by
  unfold tanhTailFn tinyShellF quickShellIR quickShellF sgnCIR Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem tanhTailInFn_run (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (tanhTailInFn slow slowName name).run x = tinyShellF (fun x =>
      endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x))))
      (quickShellF wWideHiT wInfT (fun x => endsSF (sgnCF 0x3fefffffffffffff#64 x)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sgnCF 0x3fefffffffffffff#64 x)))) slow.run) x := by
  unfold tanhTailInFn tinyShellF quickShellIR quickShellF sgnCIR Fn1DI.run
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> first | (rw [endsSIR_eval]; rfl) | rfl

/-! ## The proof -/

/-- A property of the composition from those of its two parts. -/
private theorem sat_comp {α : Type} {P : Binary64 → α → Prop} {sat slow : Binary64 → α}
    (hs : ∀ x, P x (slow x)) (h : ∀ x, Fin64 x → 20 ≤ |val x| → P x (sat x)) (x : Binary64) :
    P x (quickShellF wWideHiT wInfT sat slow x) := by
  unfold quickShellF
  split_ifs with hw
  · rw [BitVec.toNat_sub, BitVec.toNat_sub, word64_abs_toNat] at hw
    have e1 : wWideHiT.toNat = 0x4034000000000000 := rfl
    have e2 : wInfT.toNat = 0x7ff0000000000000 := rfl
    rw [e1, e2] at hw
    have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
    have hx : Fin64 x := fin_of_magword (by omega)
    have := word_ge hx (c := wWideHiT.toNat) (by rw [e1]; norm_num) (by rw [e1]; omega)
    rw [wordAbs_tqW.2] at this
    exact h x hx this
  · exact hs x

/-- The constant's sign. -/
private theorem sgnCF_cases (c : BitVec 64) {x : Binary64} (hx : Fin64 x) :
    (0 ≤ val x ∧ sgnCF c x = ExecFloat.Binary.ofNatBits c.toNat) ∨
      (val x ≤ 0 ∧ sgnCF c x = ExecFloat.Binary.ofNatBits (c ^^^ wSgn64).toNat) := by
  obtain ⟨p, n, -, -⟩ := val_word_sign x hx
  have hb : bits64 x &&& wSgn64 = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else wSgn64 := by
    have h := sp64_bits x
    have hl := (bits64 x).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h, show wSgn64.toNat = 2 ^ 63 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rw [h] at hl
    split_ifs with hw
    · rw [Nat.div_eq_of_lt hw]; rfl
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl
  unfold sgnCF
  rw [hb]
  split_ifs with hw
  · exact .inl ⟨p hw, by rw [BitVec.xor_zero]⟩
  · exact .inr ⟨n (not_lt.1 hw), rfl⟩

private theorem one_spec : Fin64 one64 ∧ val one64 = 1 := th_one64

set_option maxRecDepth 100000 in
private theorem none_eq : (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 ^^^ wSgn64).toNat : Binary64) =
    -one64 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem npred_eq : (ExecFloat.Binary.ofNatBits (0x3fefffffffffffff#64 ^^^ wSgn64).toNat : Binary64) =
    -(ExecFloat.Binary.ofNatBits wPred1) := by decide +kernel

/-- `±1` is within an ulp. -/
private theorem sat_faithful {x : Binary64} (hx : Fin64 x) (h : 20 ≤ |val x|) :
    Fin64 (sgnCF 0x3ff0000000000000#64 x) ∧
      |val (sgnCF 0x3ff0000000000000#64 x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)) := by
  obtain ⟨f1, v1⟩ := one_spec
  have key : ∀ a : ℝ, 20 ≤ a → |1 - Real.tanh a| ≤ ulp (Real.tanh a) := fun a ha => by
    obtain ⟨h1, h2⟩ := tanh_big (a := a) (by linarith only [ha])
    have hu := ulp_ge_pow (v := Real.tanh a) (E := -1)
      (by rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
    rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [h1, h2, hu]
  rcases sgnCF_cases 0x3ff0000000000000#64 hx with ⟨s, e⟩ | ⟨s, e⟩
  · rw [e]
    rw [abs_of_nonneg s] at h
    refine ⟨f1, ?_⟩
    rw [show val (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64).toNat : Binary64) = 1 from v1]
    exact key _ h
  · rw [e, none_eq]
    rw [abs_of_nonpos s] at h
    refine ⟨neg_fin f1, ?_⟩
    have k := key _ h
    rw [Real.tanh_neg] at k
    rw [val_neg f1, v1, abs_sub_comm, ← ulp_neg]
    refine le_of_eq_of_le ?_ k
    congr 1; ring

/-- `±[1 - 2^-53, 1]`. -/
private theorem sat_encl {x : Binary64} (hx : Fin64 x) (h : 20 ≤ |val x|) :
    EnclX (endsSF (sgnCF 0x3fefffffffffffff#64 x)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sgnCF 0x3fefffffffffffff#64 x)))).1
      (endsSF (sgnCF 0x3fefffffffffffff#64 x)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sgnCF 0x3fefffffffffffff#64 x)))).2
      (Real.tanh (val x)) := by
  refine enclX_trunc ?_
  have key : ∀ a : ℝ, 20 ≤ a → TruncOK (ExecFloat.Binary.ofNatBits wPred1 : Binary64) (Real.tanh a) :=
    fun a ha => by
      obtain ⟨h1, h2⟩ := tanh_ge19 (a := a) (by linarith only [ha])
      exact pred1_truncOK h1 h2
  rcases sgnCF_cases 0x3fefffffffffffff#64 hx with ⟨s, e⟩ | ⟨s, e⟩
  · rw [e]
    rw [abs_of_nonneg s] at h
    exact key _ h
  · rw [e, npred_eq]
    rw [abs_of_nonpos s] at h
    have k := truncOK_neg (key _ h)
    rwa [Real.tanh_neg, neg_neg] at k

private theorem sat_ne {x : Binary64} (h : 20 ≤ |val x|) (h0 : val x = 0) : False := by
  rw [h0, abs_zero] at h; norm_num at h

theorem tanhTail_spec {p : ℤ} (hp : 0 ≤ p) {slow : Fn1D} (hs : TanhSpec64 slow.run p)
    (slowName name : String) : TanhSpec64 (tanhTailFn slow slowName name).run p := by
  rw [funext (tanhTailFn_run slow slowName name)]
  refine tinyTanh_shell hp ?_
  obtain ⟨s1, s4, s5, s6, s7⟩ := hs
  exact ⟨sat_comp (P := fun x y => Fin64 x →
      Fin64 y ∧ |val y - Real.tanh (val x)| ≤ 2 ^ p * ulp (Real.tanh (val x))) s1
      (fun x hx a _ => ⟨(sat_faithful hx a).1, (sat_faithful hx a).2.trans (le_mul_of_one_le_left
        ((abs_nonneg _).trans (sat_faithful hx a).2) (one_le_zpow₀ (by norm_num) hp))⟩),
    sat_comp (P := fun x y => x = inf64 → y = one64) (fun x h => h ▸ s4)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    sat_comp (P := fun x y => x = ninf64 → y = none64) (fun x h => h ▸ s5)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    sat_comp (P := fun x y => ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN y = true)
      s6 (fun x hx _ h => absurd hx (not_fin_of_nan h)),
    sat_comp (P := fun x y => Fin64 x → val x = 0 → y = x) s7 (fun x _ a _ h => (sat_ne a h).elim)⟩

theorem tanhTailIn_spec {slow : Fn1DI} (hs : TanhSpec64In slow.run) (slowName name : String) :
    TanhSpec64In (tanhTailInFn slow slowName name).run := by
  rw [funext (tanhTailInFn_run slow slowName name)]
  refine tinyTanhIn_shell ?_
  obtain ⟨s1, s4, s5, s6, s7⟩ := hs
  exact ⟨sat_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → EnclX y.1 y.2 (Real.tanh (val x))) s1
      (fun x hx a _ => sat_encl hx a),
    sat_comp (P := fun x (y : Binary64 × Binary64) => x = inf64 → y = (one64, one64)) (fun x h => h ▸ s4)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    sat_comp (P := fun x (y : Binary64 × Binary64) => x = ninf64 → y = (none64, none64))
      (fun x h => h ▸ s5) (fun x hx _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    sat_comp (P := fun x (y : Binary64 × Binary64) => ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN y.1 = true ∧ ExecFloat.Binary.isNaN y.2 = true)
      s6 (fun x hx _ h => absurd hx (not_fin_of_nan h)),
    sat_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → val x = 0 → y = (x, x)) s7
      (fun x _ a _ h => (sat_ne a h).elim)⟩

end Mathri.Sinh
