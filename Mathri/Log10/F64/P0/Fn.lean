/-
The binary64 `log10_p0`: the kernel of `log2_p0` (`Mathri.Log2.F64.P0.Fn`), then the product by
`LH + LL ≈ log10 2` (`Mathri.Log10.F64.Fn`):

    (h, l) = log2_p0's kernel                    within (1.1·2^-55 + 2^-80)·|log2 x|
    rh = h·LH,  t = fma(h, LL, fma(h, LH, -rh))
    p0 = rh + fma(l, LH, t)

`|l|` is at most `0.006·|log2 x|` here, against `2^-12` for `cr`'s kernel: `l` carries `w²·q`. Its
product by `LH` still costs only `1.4·2^-53·|l|` (`Mathri.Log10.lgP0`), and the function is faithful
(`lgpFn_faithful`). The program needs FMA.
-/
module

public import Mathri.Log2.F64.P0.Fn
public import Mathri.Log10.F64.Spec
import Mathri.Log10.Real
public import Mathri.Log10.Spec

@[expose] public section

namespace Mathri.Log10

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The main path. -/
def lgpMainF (W : L64Words) (x : Binary64) : Binary64 :=
  let p := l64Pre x
  let r := l64pKer W p.1 p.2.1
  let q := lgHead r.1
  q.1 + ExecFloat.Binary.fma r.2 (d64 wLgH) q.2

/-- The main path. -/
def lgpMainIR (W : L64Words) : Exp [.u64, .f64] .f64 :=
  .note (.rem "Subnormal x: scale by 2^52 (xp) and adjust the constant a.") <|
   .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2)
      (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.note (.rem "\nh + l ~ log2(x), by the kernel of log2_p0.") <|
   .unpack (names := ["h", "l"]) (l64pKerIR W)
  -- [l, h, x', a, ux, x]
  (.note (.rem "Times log10(2) = LH + LL: rh + (l*LH + t), where t = h*LL + (h*LH - rh).") <|
   .let_ "rh" (.mul64 (v# 1) (.f64 wLgH))
  -- [rh, l, h, x', a, ux, x]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLgL)
      (.fma64 (v# 2) (.f64 wLgH) (.neg64 (v# 0))))
  -- [t, rh, l, h, x', a, ux, x]
  (.add64 (v# 1) (.fma64 (v# 2) (.f64 wLgH) (v# 0)))))))

private theorem lgpMainIR_eval (W : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lgpMainIR W).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      lgpMainF W x := by
  simp only [lgpMainIR, lgpMainF, lgHead, l64Pre, Exp.evalP, l64pKerIR_eval, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- The function an instance names. -/
def lgpFn (W : L64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (lgpMainIR W)⟩

private theorem lgpFn_run (W : L64Words) (name : String) (x : Binary64) :
    (lgpFn W name).run x = l64Shell (lgpMainF W) x :=
  l64ShellIR_eval (fun x => lgpMainIR_eval W _ x) x

/-- **Faithful**, with no axiom. -/
theorem lgpFn_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (name : String) :
    Log10Spec64 (lgpFn W name).run 0 := by
  rw [show (lgpFn W name).run = l64Shell (lgpMainF W) from funext (lgpFn_run W name)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos, zpow_zero, one_mul, Mathri.Log10.logb10_eq]
  obtain ⟨g1, g2, e1, e2, e3⟩ := l64MainB_spec (by norm_num) (by norm_num) (l64pBody_ok hI hP)
    hI.tab hx hpos
  exact lgP0 (by norm_num) (by norm_num) (by norm_num) g1 g2 e1 e2 e3
    (abs_logb2_le64 hx hpos)

end Mathri.Log10
