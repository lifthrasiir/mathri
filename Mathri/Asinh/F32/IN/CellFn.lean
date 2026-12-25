/-
`asinhf_in`, `atanhf_in` and `acoshf_in` on the kernels of the CellPoly `asinhf_cr`, `atanhf_cr`
and `acoshf_cr` (`Mathri.Asinh.F32.CR.CellPoly.Fn`), in every rounding mode, as MathriIR programs
and their Lean models:

    ux = bits(x); ax = ux & 0x7fffffff
    asinhf_in:  ax < 2^-12          [x⁻, x] for x > 0 (`tinyBelowF`)
                ax < +∞             the ends of ±y (`cpSTailFM`)
                otherwise           [x, x] (±∞, NaN)
    atanhf_in:  ax < 2^-12          [x, x⁺] for x > 0 (`tinyAboveF`)
                ax < 1              the ends of ±y
                ax = 1              [±∞, ±∞]
                otherwise           [NaN, NaN]
    acoshf_in:  1 < x < +∞          the ends of y
                x = 1               [+0, +0]
                x = +∞              [+∞, +∞]
                otherwise           [NaN, NaN]

`y` is the kernel's binary64 at `|x|`, or the binary64 listed for the word `ax` (the exceptions of
the `_cr` programs, `Mathri.Asinh.cpExcS`), with the sign of `x` (`ax < ux`).
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Fn
public import Mathri.F32.EndsSel
public import Mathri.F32.InShell
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tinyBelowF tinyBelowIR tinyAboveF tinyAboveIR tail2FM tail2IR
  tail2IR_evalM)

/-! ## The signed ends -/

/-- The binary64 of `y` or of the `z` listed for `ax`, with the sign of `x` (`ax < ux`). -/
noncomputable def cpSV (E : List (Nat × Nat)) (ux ax : BitVec 32) (y : Binary64) : Binary64 :=
  match cpLook E ax with
  | some z => if ax.toNat < ux.toNat then -(f64w z) else f64w z
  | none => if ax.toNat < ux.toNat then -y else y

/-- The ends of `cpSV`. -/
noncomputable def cpSTailFM (m : Mode) (E : List (Nat × Nat)) (ux ax : BitVec 32) (y : Binary64) :
    Ends32 :=
  tail2FM m (cpSV E ux ax y)

/-- `cpSTailFM`, with `ax` in `v# 0` and `ux` in `v# 1`, the kernel `k`. -/
def cpSTailIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: .u32 :: Γ) .f64) :
    Exp (.u32 :: .u32 :: Γ) (.tup [.f32, .f32]) :=
  match E with
  | [] => .let_ "y" k (.let_ "sy" (.ite (.ult (v# 1) (v# 2)) (.neg64 (v# 0)) (v# 0)) tail2IR)
  | _ :: _ =>
    .note (.rem "\ny: the kernel's value, or the listed one for the exceptional |x| (perfect") <|
    .note (.rem "hash of ax); sy: y with the sign of x. The ends come from sy.") <|
    .let_ "y" (.ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
        (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H))) k)
      (.let_ "sy" (.ite (.ult (v# 1) (v# 2)) (.neg64 (v# 0)) (v# 0)) tail2IR)

private theorem cpLook_some_mem2 {E : List (Nat × Nat)} {a : BitVec 32} {z : Nat}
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

theorem cpSTailIR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : E ≠ [] → cpHashOK H E = true) (k : Exp (.u32 :: .u32 :: Γ) .f64) (ax ux : BitVec 32)
    (ρ : Env Γ) :
    (cpSTailIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux ρ)) =
      cpSTailFM m E ux ax
        (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux ρ))) := by
  unfold cpSTailFM cpSV
  cases E with
  | nil =>
    simp only [cpSTailIR, Exp.evalM, Env.get, decide_eq_true_eq, tail2IR_evalM, cpLook]
  | cons p l =>
    have hok := hok (List.cons_ne_nil _ _)
    have hfit : ∀ p0 ∈ p :: l, p0.2 < 2 ^ 64 := by
      simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      exact fun p0 hp => (hok.1.1.2 p0 hp).2
    have hb : H.bits ≤ 32 := by
      simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.1.2
    have hL := cpHash_look hok ax
    have hlt := H.slot_lt hb ax
    have hs : (ax * H.mul) >>> (32 - H.bits) = H.slot ax := rfl
    simp only [cpSTailIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq, tail2IR_evalM]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ax).toNat 0 = ax
    · rw [ite_eq_left hk] at hL
      rw [ite_eq_left hk]
      cases hz : cpLook (p :: l) ax with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, e⟩ := cpLook_some_mem2 hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
    · rw [ite_eq_right hk] at hL
      rw [ite_eq_right hk]
      cases hz : cpLook (p :: l) ax with
      | none => split_ifs <;> rfl
      | some z => rw [hz] at hL; simp at hL

/-! ## The Lean models -/

/-- `asinhf_in` in the mode `m`. -/
noncomputable def cpAsInF (m : Mode) (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (BitVec.ofNat 32 wCPLo).toNat then tinyBelowF ux
  else if ax.toNat < (0x7f800000#32).toNat then cpSTailFM m E ux ax (cpKerAs m W ax)
  else (x, x, ())

/-- `atanhf_in` in the mode `m`. -/
noncomputable def cpAtInF (m : Mode) (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (BitVec.ofNat 32 wCPLo).toNat then tinyAboveF ux
  else if ax.toNat < (0x3f800000#32).toNat then cpSTailFM m E ux ax (cpKerAt m W ax)
  else if ax = 0x3f800000#32 then
    (if ux.toNat < (0x80000000#32).toNat then endsW 0x7f800000#32 0x7f800000#32
     else endsW 0xff800000#32 0xff800000#32)
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- `acoshf_in` in the mode `m`. -/
noncomputable def cpAcInF (m : Mode) (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 0x3f800001#32).toNat < (0x3fffffff#32).toNat then cpSTailFM m E ux ux (cpKerAc m W ux)
  else if ux = 0x3f800000#32 then endsW 0#32 0#32
  else if ux = 0x7f800000#32 then endsW 0x7f800000#32 0x7f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-! ## The MathriIR -/

/-- `asinhf_in`. -/
def cpAsInIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  -- [ux, x]
  .note (.rem "asinhf_in: the two floats that strictly enclose arsinh x, in every rounding") <|
  .note (.rem "mode. Finite |x| >= 2^-12 go to the binary64 kernel L(u) ~ log(1 + u), u = a +") <|
  .note (.rem "a^2/(1 + sqrt(1 + a^2)), a = |x|.") <|
  .let_ "ux" (.bits (v# 0))
  -- [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.note (.rem "\n|x| < 2^-12: [x-, x] for x > 0; then finite x by the kernel; +-inf and NaN") <|
  .note (.rem "give [x, x]") <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 32 wCPLo))) tinyBelowIR
    (.ite (.ult (v# 0) (.word 0x7f800000#32)) (cpSTailIR H E (cpKerIR W cpArgAsIR))
      (.tcons (v# 2) (.tcons (v# 2) .tnil)))))

/-- `atanhf_in`. -/
def cpAtInIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "atanhf_in: the two floats that strictly enclose artanh x, in every rounding") <|
  .note (.rem "mode. 2^-12 <= |x| < 1 go to half the binary64 kernel L(2a/(1 - a)), a = |x|.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.note (.rem "\n|x| < 2^-12: [x, x+] for x > 0; |x| < 1: the kernel") <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 32 wCPLo))) tinyAboveIR
    (.ite (.ult (v# 0) (.word 0x3f800000#32))
      (cpSTailIR H E (.mul64 (cpKerIR W cpArgAtIR) (.f64 wHalf64)))
      (.note (.rem "\n|x| = 1: both ends are the infinity with the sign of x; |x| > 1 or NaN:") <|
      .note (.rem "[NaN, NaN]") <|
      .ite (.eq (v# 0) (.word 0x3f800000#32))
        (.ite (.ult (v# 1) (.word 0x80000000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
          (endsWIR 0xff800000#32 0xff800000#32))
        (endsWIR 0x7fc00000#32 0x7fc00000#32)))))

/-- `acoshf_in`: the word of `x` serves as `ax` and `ux`. -/
def cpAcInIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "acoshf_in: the two floats that strictly enclose arcosh x, in every rounding") <|
  .note (.rem "mode. 1 < x < inf go to the binary64 kernel. The domain is positive, so the word") <|
  .note (.rem "of x serves as ax and ux.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (v# 0)
  (.ite (.ult (.isub (v# 0) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
    (cpSTailIR H E (cpKerIR W cpArgAcIR))
    (.note (.rem "\nx = 1: [+0, +0]; x = +inf: [+inf, +inf]; x < 1 or NaN: [NaN, NaN]") <|
    .ite (.eq (v# 0) (.word 0x3f800000#32)) (endsWIR 0#32 0#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32)))))

/-- The programs. -/
def cpAsInFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, cpAsInIR W E H⟩
def cpAtInFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, cpAtInIR W E H⟩
def cpAcInFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, cpAcInIR W E H⟩

/-! ## The programs run as their models -/

theorem cpAsInFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (cpAsInFn W E H name).runM m x = ((cpAsInF m W E x).1, (cpAsInF m W E x).2.1) := by
  unfold cpAsInFn Fn1I.runM cpAsInIR cpAsInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpSTailIR_evalM m hok,
    cpKerIR_evalM m W (arg := cpArgAsIR) (g := cpArgAsM m) (fun a _ _ => cpArgAsIR_evalM m a _)]
  simp only [tinyBelowIR, tinyBelowF, Exp.evalM, Env.get, decide_eq_true_eq, endsW]
  split_ifs <;> rfl

theorem cpAtInFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (cpAtInFn W E H name).runM m x = ((cpAtInF m W E x).1, (cpAtInF m W E x).2.1) := by
  unfold cpAtInFn Fn1I.runM cpAtInIR cpAtInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpSTailIR_evalM m hok,
    cpKerIR_evalM m W (arg := cpArgAtIR) (g := cpArgAtM m) (fun a _ _ => cpArgAtIR_evalM m a _)]
  simp only [tinyAboveIR, tinyAboveF, endsWIR, endsW, Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

theorem cpAcInFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (cpAcInFn W E H name).runM m x = ((cpAcInF m W E x).1, (cpAcInF m W E x).2.1) := by
  unfold cpAcInFn Fn1I.runM cpAcInIR cpAcInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpSTailIR_evalM m hok,
    cpKerIR_evalM m W (arg := cpArgAcIR) (g := cpArgAcM m) (fun a _ _ => cpArgAcIR_evalM m a _)]
  simp only [endsWIR, endsW, Exp.evalM]
  split_ifs <;> rfl

end Mathri.Asinh
