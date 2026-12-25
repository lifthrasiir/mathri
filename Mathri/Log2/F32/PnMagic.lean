/-
The binary32 `log2f` and `logf` programs `p6`, `p16`, `p19` (and so `log10f_p7`, `p17`, `p20`): the
fast path of `Mathri.Log2.lp32Fast` with the exponent `k = kk - 128` converted by the magic number
`2^23`, not by the conversion of an integer:

    kf = ofBits(kk + 0x4b000000) - ofBits(0x4b000080)       -- (2^23 + kk) - (2^23 + 128), exact

an integer addition and a subtraction, where `lp32Fast` has `cvt(zext(kk)) - 128` (a conversion of a
64-bit integer, which a SIMD loop cannot do in its 32-bit lanes). The two are the same binary32 on
`kk ≤ 256` (`lm32Kf_eq`, by `decide`), so `lm32F = lp32F` and every promise of `lp32F` holds;
likewise `lmn32F = lpn32F` without FMA.
-/
module

public import Mathri.Log2.F32.PnFn
public import Mathri.Log2.F32.NoFma.PnFn
import Mathri.Log2.F32.P1.Red

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F32 FloatLib.Floats

/-! ## The conversion -/

/-- `kk - 128` by the magic number. -/
def lm32Kf (kk : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (kk + 0x4b000000#32).toNat - d32 0x4b000080

/-- `kk - 128` by the conversion of `lp32Fast`. -/
def lm32Kc (kk : BitVec 32) : Binary32 := cvtF (kk.setWidth 64) - d32 w128f

/-- The two conversions agree on `kk ≤ 256`. -/
theorem lm32Kf_eq :
    ∀ q : Fin 257, lm32Kf (BitVec.ofNat 32 q.val) = lm32Kc (BitVec.ofNat 32 q.val) := by
  decide +kernel

theorem lm32Kf_eq' {kk : BitVec 32} (h : kk.toNat ≤ 256) : lm32Kf kk = lm32Kc kk := by
  have := lm32Kf_eq ⟨kk.toNat, by omega⟩
  simpa using this

/-! ## The fast path -/

/-- The fast path, on a positive normal `x`, with the magic conversion. -/
def lm32Fast (P : LP32Words) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let kk := (ix + wAdd32) >>> 23
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let kf := lm32Kf kk
  let kc := kf * d32 P.wCH
  let f := z - d32 wOne32
  ExecFloat.Binary.fma f (lp32Horn f P.cs) kc

/-- The fast path as a program, on `x` on top of the context. -/
def lm32FastIR (P : LP32Words) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- ix: [x]
  .note (.rem "log(x) in binary32: x = 2^k * z with z in [0.70, 1.41).")
  <| .let_ "ix" (.bits (v# 0))
  -- kk: [ix, x]
  (.let_ "kk" (.shr (.iadd (v# 0) (.word wAdd32)) 23)
  -- z: [kk, ix, x]
  (.let_ "z" (.ofBits (.iadd (.isub (v# 1) (.shl (v# 0) 23)) (.word 0x40000000#32)))
  -- kf: [z, kk, ix, x]
  (.note (.rem "\nk = kk - 128 as binary32 by the magic number: (2^23 + kk) - (2^23 + 128),")
    <| .note (.rem "exact, with no 64-bit integer conversion (it runs in 32-bit SIMD lanes).")
  <| .let_ "kf" (.sub (.ofBits (.iadd (v# 1) (.word 0x4b000000#32))) (.f32 0x4b000080))
  -- kc: [kf, z, kk, ix, x]
  (.note (.rem "\nResult: f * P(f) + k * log(2) (by FMA), f = z - 1 exact, P by Horner's scheme.")
  <| .let_ "kc" (.mul (v# 0) (.f32 P.wCH))
  -- f: [kc, kf, z, kk, ix, x]
  (.let_ "f" (.sub (v# 2) (.f32 wOne32))
  -- [f, kc, kf, z, kk, ix, x]
  (.fma (v# 0) (lp32HornIR P.cs) (v# 1)))))))

private theorem lm32HornIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lp32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lp32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := lm32HornIR_eval f ρ (c' :: cs)
    simp only [lp32HornIR, lp32Horn, Exp.evalP, Env.get, ih]

private theorem lm32FastIR_eval (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (lm32FastIR P).eval (.cons x ρ) = lm32Fast P x := by
  unfold Exp.eval lm32FastIR
  simp only [Exp.evalP, Env.get, lm32HornIR_eval]
  unfold lm32Fast lm32Kf
  rfl

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
def lm32F (P : LP32Words) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat then
    lm32Fast P x
  else slow x

/-- **The same function as `lp32F`.** -/
theorem lm32F_eq (P : LP32Words) (slow : Binary32 → Binary32) : lm32F P slow = lp32F P slow := by
  funext x
  unfold lm32F lp32F
  by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat <
      wNormW32.toNat
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
      (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hk : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 23).toNat ≤ 256 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show wMinN32.toNat = 2 ^ 23 from rfl, show wNormW32.toNat = 0x7f000000 from rfl] at hc
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show wAdd32.toNat = 0xcc8000 from rfl, Nat.shiftRight_eq_div_pow]
      omega
    unfold lm32Fast lp32Fast
    simp only [lm32Kf_eq' hk, lm32Kc]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- The program, around the program `slow` of the other inputs. -/
def lm32IR (P : LP32Words) (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Fast path for positive normal x; the other inputs go to the slow function.")
  <| .ite (.ult (.isub (.bits (v# 0)) (.word wMinN32)) (.word wNormW32)) (lm32FastIR P) slow

/-- The function an instance names. -/
def lm32Fn (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 := ⟨name, lm32IR P slow⟩

theorem lm32Fn_run (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) :
    (lm32Fn P slow name).run = lp32F P slowF := by
  rw [← lm32F_eq]
  funext x
  have h0 := hs x
  have h1 := lm32FastIR_eval P x (.nil)
  unfold Exp.eval at h0 h1
  unfold lm32Fn Fn1.run Exp.eval lm32IR lm32F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

/-- The function is the one of `lp32Fn`, so it keeps every promise of it. -/
theorem lm32Fn_run_eq (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) :
    (lm32Fn P slow name).run = (lp32Fn P slow name).run :=
  (lm32Fn_run P (slowF := fun x => slow.eval (.cons x .nil)) (fun _ => rfl) name).trans
    (funext (lp32Fn_run P (slowF := fun x => slow.eval (.cons x .nil)) (fun _ => rfl) name)).symm

/-! ## Without FMA -/

/-- The fast path without FMA, with the magic conversion. -/
def lmn32Fast (P : LP32Words) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let kk := (ix + wAdd32) >>> 23
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let kf := lm32Kf kk
  let kc := kf * d32 P.wCH
  let f := z - d32 wOne32
  f * lpn32Horn f P.cs + kc

private theorem lmn32HornIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lpn32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lpn32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := lmn32HornIR_eval f ρ (c' :: cs)
    simp only [lpn32HornIR, lpn32Horn, Exp.evalP, Env.get, ih]

/-- The fast path without FMA as a program, on `x` on top of the context. -/
def lmn32FastIR (P : LP32Words) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "log(x) in binary32 without FMA: x = 2^k * z with z in [0.70, 1.41).")
  <| .let_ "ix" (.bits (v# 0))
  (.let_ "kk" (.shr (.iadd (v# 0) (.word wAdd32)) 23)
  (.let_ "z" (.ofBits (.iadd (.isub (v# 1) (.shl (v# 0) 23)) (.word 0x40000000#32)))
  (.note (.rem "\nk = kk - 128 as binary32 by the magic number: (2^23 + kk) - (2^23 + 128),")
    <| .note (.rem "exact, with no 64-bit integer conversion (it runs in 32-bit SIMD lanes).")
  <| .let_ "kf" (.sub (.ofBits (.iadd (v# 1) (.word 0x4b000000#32))) (.f32 0x4b000080))
  (.note (.rem "\nResult: f * P(f) + k * log(2), f = z - 1 exact, P by Horner's scheme.")
  <| .let_ "kc" (.mul (v# 0) (.f32 P.wCH))
  (.let_ "f" (.sub (v# 2) (.f32 wOne32))
  (.add (.mul (v# 0) (lpn32HornIR P.cs)) (v# 1)))))))

private theorem lmn32FastIR_eval (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (lmn32FastIR P).eval (.cons x ρ) = lmn32Fast P x := by
  unfold Exp.eval lmn32FastIR
  simp only [Exp.evalP, Env.get, lmn32HornIR_eval]
  unfold lmn32Fast lm32Kf
  rfl

/-- The whole function without FMA. -/
def lmn32F (P : LP32Words) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat then
    lmn32Fast P x
  else slow x

/-- **The same function as `lpn32F`.** -/
theorem lmn32F_eq (P : LP32Words) (slow : Binary32 → Binary32) :
    lmn32F P slow = lpn32F P slow := by
  funext x
  unfold lmn32F lpn32F
  by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat <
      wNormW32.toNat
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
      (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hk : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 23).toNat ≤ 256 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show wMinN32.toNat = 2 ^ 23 from rfl, show wNormW32.toNat = 0x7f000000 from rfl] at hc
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show wAdd32.toNat = 0xcc8000 from rfl, Nat.shiftRight_eq_div_pow]
      omega
    unfold lmn32Fast lpn32Fast
    simp only [lm32Kf_eq' hk, lm32Kc]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- The program without FMA, around the program `slow` of the other inputs. -/
def lmn32Fn (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.bits (v# 0)) (.word wMinN32)) (.word wNormW32)) (lmn32FastIR P) slow⟩

theorem lmn32Fn_run (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) :
    (lmn32Fn P slow name).run = lpn32F P slowF := by
  rw [← lmn32F_eq]
  funext x
  have h0 := hs x
  have h1 := lmn32FastIR_eval P x (.nil)
  unfold Exp.eval at h0 h1
  unfold lmn32Fn Fn1.run Exp.eval lmn32F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

/-- The function is the one of `lpn32Fn`, so it keeps every promise of it. -/
theorem lmn32Fn_run_eq (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) :
    (lmn32Fn P slow name).run = (lpn32Fn P slow name).run :=
  (lmn32Fn_run P (slowF := fun x => slow.eval (.cons x .nil)) (fun _ => rfl) name).trans
    (funext (lpn32Fn_run P (slowF := fun x => slow.eval (.cons x .nil)) (fun _ => rfl) name)).symm

end Mathri.Log2
