/-
`mathri_log1pf_in` on the kernel of `mathri_log1pf_cr` (`Mathri.Log1p.lpKerM`), in every rounding
mode, as a MathriIR program and its Lean model (`lpInF`). On the word `ux` of `x` and `ax`, that of
`|x|`:

    2^-25 ≤ |x|, -1 < x, finite      the ends of the signed kernel, or of `±z` for the binary64 `z`
                                     listed for `ux`, with the sign of `x` (`lpSV`, `tail2FM`)
    x = 2^-149                       [+0, 2^-149]
    0 < |x| < 2^-25 otherwise        the ends of the exact `x·(1 ∓ 2^-26)` (`tail2FM`)
    +∞                               [+∞, +∞]
    -1                               [-∞, -∞]
    ±0                               [x, x]
    otherwise                        [NaN, NaN]

At `x = 2^-149`, `0 < log(1 + x) < 2^-149`: the ends of `tail2FM` need `|log(1 + x)| ≥ 2^-149`.
-/
module

public import Mathri.Log1p.F32.CR.Fn
public import Mathri.F32.EndsSel
public import Mathri.F32.EndsEx
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM)

/-- The binary64 that `mathri_log1pf_in` takes the ends of: the signed kernel `y`, or `±z` for the
`z` listed for `ux`, with the sign given by `sw` (`ux < sw` exactly when `x < 0`). -/
noncomputable def lpSV (E : List (Nat × Nat)) (sw ux : BitVec 32) (y : Binary64) : Binary64 :=
  match cpLook E ux with
  | some z => if ux.toNat < sw.toNat then -(f64w z) else f64w z
  | none => y

/-- The model of `mathri_log1pf_in` in the mode `m`. -/
noncomputable def lpInF (m : Mode) (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  let fast :=
    (if (ax - 0x33000000#32).toNat < (0x4c800000#32).toNat then 1#32 else 0#32) &&&
    (if ux.toNat < (0xbf800000#32).toNat then 1#32 else 0#32)
  if fast = 1#32 then
    tail2FM m (lpSV E (0#32 - (ux >>> 31)) ux (lpKerM m W ux))
  else if (ax - 1#32).toNat < (0x32ffffff#32).toNat then
    if ux = 1#32 then endsW 0#32 1#32
    else tail2FM m (mul64M m (extM m x)
      (if ux.toNat < (0x80000000#32).toNat then f64w wTp else f64w wTinyAt))
  else if ux = 0x7f800000#32 then (x, x, ())
  else if ux = 0xbf800000#32 then endsW 0xff800000#32 0xff800000#32
  else if ax = 0#32 then (x, x, ())
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- `tail2FM ∘ lpSV`, with `ux` in `v# 0` and `sw` in `v# 1`, the kernel `k`. -/
def lpSTailIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: .u32 :: Γ) .f64) :
    Exp (.u32 :: .u32 :: Γ) (.tup [.f32, .f32]) :=
  match E with
  | [] => .let_ "y" k tail2IR
  | _ :: _ =>
    .note (.rem "If x is listed, take the ends from the stored value z, with the sign of x.") <|
    .let_ "y" (.ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
        (.let_ "z" (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H)))
          (.ite (.expect (.ult (v# 1) (v# 2)) false) (.neg64 (v# 0)) (v# 0)))
        k)
      tail2IR

/-- The MathriIR of `mathri_log1pf_in`. -/
def lpInIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Interval [lo, hi] enclosing log(1 + x), in every rounding mode.") <|
  -- [ux, x]
  .let_ "ux" (.bits (v# 0))
  -- [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  -- [fast, ax, ux, x]
  (.note (.rem "One test for the fast path: 2^-25 <= |x| < inf and x > -1.") <|
   .let_ "fast" (.and
      (.ite (.ult (.isub (v# 0) (.word 0x33000000#32)) (.word 0x4c800000#32)) (.word 1#32) (.word 0#32))
      (.ite (.ult (v# 1) (.word 0xbf800000#32)) (.word 1#32) (.word 0#32)))
  (.ite (.eq (v# 0) (.word 1#32))
    -- [sw, fast, ax, ux, x], then [ux, sw, fast, ax, ux, x]
    (.note (.rem "sw: all ones for negative x, else zero.") <|
     .let_ "sw" (.isub (.word 0#32) (.shr (v# 2) 31))
      (.let_ "ux" (v# 3) (lpSTailIR H E (lpKerIR W))))
    (.note (.rem "\n0 < |x| < 2^-25. For x = 2^-149 the result is [0, 2^-149]; else the ends of") <|
     .note (.rem "x*(1 -+ 2^-26), on the same side of the binary32 grid as log(1 + x).") <|
     .ite (.ult (.isub (v# 1) (.word 1#32)) (.word 0x32ffffff#32))
      (.ite (.eq (v# 2) (.word 1#32)) (endsWIR 0#32 1#32)
        (.let_ "y" (.mul64 (.ext (v# 3))
            (.ite (.ult (v# 2) (.word 0x80000000#32)) (.f64 wTp) (.f64 wTinyAt)))
          tail2IR))
      (.note (.rem "\n+inf, then x = -1: [-inf, -inf], then +-0: [x, x], else [NaN, NaN].") <|
       .ite (.eq (v# 2) (.word 0x7f800000#32)) (.tcons (v# 3) (.tcons (v# 3) .tnil))
        (.ite (.eq (v# 2) (.word 0xbf800000#32)) (endsWIR 0xff800000#32 0xff800000#32)
          (.ite (.eq (v# 1) (.word 0#32)) (.tcons (v# 3) (.tcons (v# 3) .tnil))
            (endsWIR 0x7fc00000#32 0x7fc00000#32))))))))

/-- The program. -/
def lpInFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, lpInIR W E H⟩

/-! ## The program runs as its model -/

private theorem cpLook_some_mem3 {E : List (Nat × Nat)} {a : BitVec 32} {z : Nat}
    (h : cpLook E a = some z) : ∃ p ∈ E, p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons q r ih =>
    by_cases hw : a = BitVec.ofNat 32 q.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨q, List.mem_cons_self .., h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q', hq', e⟩ := ih h
      exact ⟨q', List.mem_cons_of_mem _ hq', e⟩

theorem lpSTailIR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : E ≠ [] → cpHashOK H E = true) (k : Exp (.u32 :: .u32 :: Γ) .f64) (ux sw : BitVec 32)
    (ρ : Env Γ) :
    (lpSTailIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons sw ρ)) =
      tail2FM m (lpSV E sw ux
        (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons sw ρ)))) := by
  unfold lpSV
  cases E with
  | nil =>
    simp only [lpSTailIR, Exp.evalM, tail2IR_evalM, cpLook]
  | cons p l =>
    have hok := hok (List.cons_ne_nil _ _)
    have hfit : ∀ p0 ∈ p :: l, p0.2 < 2 ^ 64 := by
      simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      exact fun p0 hp => (hok.1.1.2 p0 hp).2
    have hb : H.bits ≤ 32 := by
      simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.1.2
    have hL := cpHash_look hok ux
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [lpSTailIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq, tail2IR_evalM]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ux).toNat 0 = ux
    · rw [ite_eq_left hk] at hL
      rw [ite_eq_left hk]
      cases hz : cpLook (p :: l) ux with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, e⟩ := cpLook_some_mem3 hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
    · rw [ite_eq_right hk] at hL
      rw [ite_eq_right hk]
      cases hz : cpLook (p :: l) ux with
      | none => rfl
      | some z => rw [hz] at hL; simp at hL

theorem lpInFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (lpInFn W E H name).runM m x = ((lpInF m W E x).1, (lpInF m W E x).2.1) := by
  unfold lpInFn Fn1I.runM lpInIR lpInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, lpSTailIR_evalM m hok, lpKerIR_evalM,
    tail2IR_evalM, endsWIR, endsW]
  split_ifs <;> rfl

end Mathri.Log1p
