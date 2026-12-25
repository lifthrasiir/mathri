/-
`compoundnf_cr` as MathriIR: the fast path of `compoundnf_p0` without FMA (`t = n·log2(1 + x)`,
`E ≈ 2^t` within `3·2^-53`) with Ziv's test at `2^-36` (`cmZiv`), handing over to the slow path
(`cmSlowIR`, a cold call), and the theorem: the result is `(1 + x)^n` correctly rounded
(`compoundnf_cr`).
-/
module

public import Mathri.Compoundn.F32.CR.Core
public import Mathri.Compoundn.F32.CR.SlowIR
public import Mathri.Compoundn.F32.Fn
import Mathri.Compoundn.F32.CR.SlowSpec
import Mathri.Compoundn.F32.Shell

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Pow
open Mathri.Exp2 (wSH)
open Mathri.Compoundn.Ev
open Mathri.Log2 (L2Words CPWords CPC CPInst CPAcc l2TabOK L64Words L64Inst L64AccData L64AccOK)

/-- The core of `compoundnf_cr` around the exponential core `ec` (on `[sb, r, …]`), in the
context `[n, x]`. -/
def cmCRMagIR (lname kname : String) (W : L2Words) (C : CPWords)
    (ec : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: Γ) .f64) (D : PAccData) : Exp [.u64, .f32] .u32 :=
  -- L: [n, x]
  .let_ "L" (.call (ps := [.f32, .u32]) (params := ["x", "ux"]) lname .hot (cmLIR kname W C)
    (.tcons (v# 1) (.tcons (.bits (v# 1)) .tnil)))
  -- t: [L, n, x]
  (.let_ "t" (.note (.rem "compoundnf_cr: t = n*log2(1 + x), then 2^t and Ziv's test.")
      (.mul64 (.cvt64 (v# 1)) (v# 0)))
  -- [t, L, n, x]
  (.ite (.lt64 (v# 0) (.f64 wM151)) (.flag .underflow (.f32 1) (.word 0#32))
    (.ite (.lt64 (v# 0) (.f64 w128))
      -- s: [t, …]; r: [s, t, …]; sb: [r, s, t, …]
      (.let_ "s"
          (.note (.rem "\ns = t + shift rounds t to the table grid; r = t - (s - shift), e ~= 2^t.")
        (.add64 (v# 0) (.f64 wSH)))
      (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
      (.let_ "sb" (.bits64 (v# 1))
      -- e: [sb, r, s, t, L, n, x]
      (.let_ "e" ec
      -- lo: [e, …]; hi: [lo, e, …]
      (.let_ "lo"
          (.note (.rem "\nZiv's test: if both ends of e round to one float, done; else slow path.")
        (.bits (.rnd (.mul64 (v# 0) (.f64 wClo)))))
      (.let_ "hi" (.bits (.rnd (.mul64 (v# 1) (.f64 wChi))))
      -- [hi, lo, e, sb, r, s, t, L, n, x]
      (.ite (.expect (.eq (v# 0) (v# 1)) true) (v# 0) (cmSlowIR D (v# 9) (v# 8)))))))))
      (.flag .overflow (.f32 0x7f000000) (.word 0x7f800000#32)))))

/-- The call of the core on `(x, n)`. -/
def cmCRCallIR (name lname kname : String) (W : L2Words) (C : CPWords)
    (ec : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: Γ) .f64) (D : PAccData) {Γ : List Ty}
    (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) name .hot
    (cmCRMagIR lname kname W C ec D) (.tcons x (.tcons n .tnil))

theorem cmCRCallIR_ok (name lname kname : String) (W : L2Words) (C : CPWords)
    {ec : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: Γ) .f64} {ecF : BitVec 64 → Binary64 → Binary64}
    (hec : ∀ {Γ : List Ty} (sb : BitVec 64) (r : Binary64) (ρ : Env Γ),
      (ec (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons sb (.cons r ρ)) = ecF sb r)
    (D : PAccData) :
    CmMagOK (fun x n => cmCRCallIR name lname kname W C ec D x n) (cmCR W C ecF (cmSlowF D)) := by
  intro Γ x n ρ
  simp only [cmCRCallIR, cmCRMagIR, ev_call2, ev_call2', ev_let, ev_note, ev_var, Env.get, ev_bits, ev_mul64,
    ev_cvt64, ev_ite, ev_lt64, ev_f64, ev_flag, ev_word, ev_add64, ev_sub64, ev_bits64, ev_rnd,
    ev_expect, ev_eq, cmSlowIR_eval, cmLIR_eval, hec]
  rfl

/-- **`compoundnf_cr`**: around a `log2f_cr` kernel, an exponential core within `3·2^-53` and the
accurate data of `pow`, the shell is `(1 + x)^n` correctly rounded. -/
theorem compoundnf_cr {W : L2Words} {C : CPWords} {c : CPC} (htab : l2TabOK W.R W.Lh W.Ll = true)
    (hIc : CPInst C c) (hacc : CPAcc c) {ecF : BitVec 64 → Binary64 → Binary64}
    (hE : ∀ t : Binary64, Fin64 t → -151 ≤ val t → val t < 128 →
      Fin64 (cmE ecF t) ∧ |val (cmE ecF t) - (2 : ℝ) ^ val t| ≤ 3 / 2 ^ 53 * (2 : ℝ) ^ val t)
    {LW : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst LW c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK LW DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) :
    CompoundnSpec32CR (cmfG (cmCR W C ecF (cmSlowF D))) := by
  refine ⟨fun x n hd => ?_, cmfG_ends _⟩
  rw [cmfG_dom _ hd]
  refine (cmCR_spec htab hIc hacc hE (fun x n hd ht1 ht2 => ?_) hd).2
  unfold cmSlowF
  rw [cmSlowBody_eval hI hDL hD hRn hLin hd ht1 ht2]
  exact cmSlow_spec hI hDL hD hRn hd ht1 ht2

end Mathri.Compoundn
