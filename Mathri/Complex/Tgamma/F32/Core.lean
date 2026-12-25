/-
The binary32 `ctgamma`: a binary64 one, rounded (`tgFn32_spec`). The arguments are exact in binary64.
-/
module

public import Mathri.Complex.Tgamma.Spec
public import Mathri.Complex.Word
import Mathri.Complex.Pow.F32.Conv
import Mathri.Complex.Norm32
import Mathri.F32.Sign
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Tgamma.F32

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val extF rndF)
open Mathri.F32 (Fin32)
open Mathri.Complex.Pow.F32 (rnd2 ext_nan ext_inf ext_negz)

/-- `g` in binary32. -/
def tgFn32 (name : String) (g : Fn2DI) : Fn2I where
  name := name
  body := .note (.rem "the binary64 function, rounded") <|
    .unpack (names := ["re", "im"]) (.call (ps := [.f64, .f64]) (g.name ++ "_parts") .dontCare g.body
      (.tcons (.ext (v# 1)) (.tcons (.ext (v# 0)) .tnil)) (params := ["x", "y"]))
    (pairE (.rnd (v# 1)) (.rnd (v# 0)))

private theorem run_eq {name : String} {g : Fn2DI} (x y : Binary32) :
    (tgFn32 name g).run x y = rnd2 (g.run (extF x) (extF y)) := rfl

private theorem conv_facts : extF F32.inf32 = F64.inf64 ∧ extF F32.ninf32 = F64.ninf64 ∧
    rndF F64.inf64 = F32.inf32 ∧ rndF F64.ninf64 = F32.ninf32 ∧
    rnd2 (F64.zero64, F64.zero64) = (F32.zero32, F32.zero32) := by decide

private theorem back_zeros : rndF (extF (ExecFloat.Binary.ofNatBits 0)) = ExecFloat.Binary.ofNatBits 0 ∧
    rndF (extF (ExecFloat.Binary.ofNatBits 0x80000000)) = ExecFloat.Binary.ofNatBits 0x80000000 := by
  decide

/-- A zero comes back as it was. -/
private theorem back_zero {y : Binary32} (hy : Fin32 y) (h0 : F32.val y = 0) : rndF (extF y) = y := by
  have h := F32.word_zero hy h0
  have h2 := F32.bits32_lt y
  rcases (by omega : ExecFloat.Binary.toNatBits y = 0 ∨ ExecFloat.Binary.toNatBits y = 0x80000000)
    with h | h
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h]; exact back_zeros.1
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h]; exact back_zeros.2

private theorem nan2 {r : Binary64 × Binary64} (h : NaN64 r.1 ∧ NaN64 r.2) :
    NaN32 (rnd2 r).1 ∧ NaN32 (rnd2 r).2 := Mathri.Complex.Pow.F32.rnd_nan2 h

private theorem nan1 {x : Binary64} (h : NaN64 x) : NaN32 (rndF x) :=
  (nan2 (r := (x, x)) ⟨h, h⟩).1

theorem tgFn32_spec (name : String) {g : Fn2DI} (h : CtgammaSpec64 g.run 8) :
    CtgammaSpec32 (tgFn32 name g).run 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ei, en, ri, rn, rz⟩ := conv_facts
  refine ⟨fun x y hx hy hr hκ => ?_, fun x y hy h0 => ?_, fun y hy h0 => ?_, fun x y hy => ?_,
    fun x y h => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨fy, vy⟩ := F64.ext_spec hy
    have := h1 _ _ fx fy
    rw [vx, vy, show c64 (extF x, extF y) = c32 (x, y) from Complex.ext vx vy] at this
    have k := kap_nonneg (c32 (x, y))
    rw [run_eq]
    refine (nclose32_rnd (this hr hκ) (by positivity)).mono ?_
    norm_num; linarith only [k]
  · obtain ⟨fy, vy⟩ := F64.ext_spec hy
    obtain ⟨a, b, c, d⟩ := h2 (extF x) (extF y) fy (vy.trans h0)
    rw [run_eq]
    refine ⟨fun hx hr => ?_, fun hx => ?_, fun hx hz => ?_, fun h => nan2 (d ?_)⟩
    · obtain ⟨fx, vx⟩ := F64.ext_spec hx
      have := (a fx (by rw [vx]; exact hr)).2
      change rndF (g.run _ _).2 = y
      rw [this]; exact back_zero hy h0
    · rw [b (by rw [hx]; exact ei)]
      exact Prod.ext ri (back_zero hy h0)
    · obtain ⟨fx, vx⟩ := F64.ext_spec hx
      obtain ⟨p, q⟩ := c fx (vx.trans hz)
      refine ⟨?_, nan1 q⟩
      change rndF (g.run _ _).1 = _
      rw [p, ext_negz hx]
      split_ifs
      · exact rn
      · exact ri
    · rcases h with ⟨hx, n, hn, hv⟩ | h | h
      · obtain ⟨fx, vx⟩ := F64.ext_spec hx
        exact .inl ⟨fx, n, hn, vx.trans hv⟩
      · exact .inr (.inl (by rw [h]; exact en))
      · exact .inr (.inr (ext_nan h))
  · obtain ⟨fy, vy⟩ := F64.ext_spec hy
    obtain ⟨⟨a, b⟩, c⟩ := h3 (extF y) fy (by rw [vy]; exact h0)
    rw [run_eq, run_eq, ei, en, c]
    refine ⟨⟨?_, nan1 b⟩, rz⟩
    change rndF (g.run _ _).1 = _
    rw [a]; exact ri
  · obtain ⟨a, b⟩ := h4 (extF x) (extF y) (ext_inf hy)
    rw [run_eq]
    refine ⟨fun hx => ?_, fun hx => nan2 (b (by rw [hx]; exact ei))⟩
    rw [a (hx.imp (fun q => (F64.ext_spec q).1) (fun q => by rw [q]; exact en))]
    exact rz
  · rw [run_eq]; exact nan2 (h5 _ _ (h.imp ext_nan ext_nan))

end Mathri.Complex.Tgamma.F32
