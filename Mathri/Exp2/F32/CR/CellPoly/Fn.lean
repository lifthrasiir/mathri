/-
The binary32 base-2 exponential with one polynomial that is correctly rounded in every rounding
mode (`mathri_exp2f_cr`, after RLIBM; docs/cellpoly.md), as a MathriIR program and its Lean model
in the mode `m`:

    ux = bits(x), ax = ux & 0x7fffffff
    |x| < 2^-26         → rnd(1 + x)
    x not finite        → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 128             → rnd(2^200)      (overflow in the mode)
    x < -150            → rnd(2^-200)     (+0 or the least subnormal in the mode)
    ux listed in E      → rnd(z), z its binary64 (an exception, `e2CPExc`; by a perfect hash)
    otherwise           → rnd(y), y the kernel of `Mathri.Exp2.e2KerM`

At `x = -150` the kernel runs: `2^-150` is the midpoint between +0 and the least subnormal, and
only itself rounds like it in every mode (to nearest-away, `2^-200` rounds to +0). The kernel's
result is exact there (`r = 0`).

Every operation rounds in the caller's mode, the final conversion included, and so do the
special cases: `rnd` of a constant behind an optimization barrier. The kernel is the one of the
other binary32 `exp2` programs, with coefficients from tools/cellpoly.

The exceptions are inputs where `2^x` lies within half a binary64 ulp of a binary32 midpoint:
there the kernel's `y` rounds to the midpoint itself, and the modes to nearest round it by their
tie rule, not by the side of `2^x`. Their `z` lies inside the cell of `2^x` on the 25-bit grid,
so `rnd(z)` is the rounding of `2^x` in every mode.
-/
module

public import Mathri.Exp2.F32.AnyMode.Fn
public import Mathri.IR.ExHash

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `2^200`, whose rounding overflows in every mode. -/
def wCPBig : Nat := 0x4c70000000000000

/-- `2^-200`, which rounds like any real in `(0, 2^-150]`. -/
def wCPTiny : Nat := 0x3370000000000000

/-- `-150`: below it, the program returns `rnd(2^-200)`. -/
def wM150 : Nat := 0xc3160000

/-- `2^-26`: below it in magnitude, the program returns `rnd(1 + x)`. -/
def wCPNear : Nat := 0x32800000

/-- The exceptions in the mode `m`: `rnd(z)` for the first pair `(w, z)` of `E` with `w = ux`,
`k` when there is none. -/
def e2CPExc (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (k : Binary32) : Binary32 :=
  E.foldr (fun p acc => if ux = BitVec.ofNat 32 p.1 then rndM m (f64w p.2) else acc) k

/-! ## The exceptions by a perfect hash

The program reads the exceptions from two tables indexed by the slot of the input's word under a
perfect hash `H` (`Mathri.IR.ExHash`, found by `tools/exhash.py`): the key stored there, and the
word of its binary64 `z`. `cpHashOK` checks the tables against the list, as `ExHash.ok` does for
binary32 values: then the lookup is the list's (`cpHash_look`). -/

/-- The `z` listed for the word `a`: that of the first pair whose key is `a`. -/
def cpLook : List (Nat × Nat) → BitVec 32 → Option Nat
  | [], _ => none
  | p :: l, a => if a = BitVec.ofNat 32 p.1 then some p.2 else cpLook l a

/-- The keys by slot; a slot no key hashes to holds the first key, which hashes to its own. -/
def cpKeys (H : ExHash) (E : List (Nat × Nat)) : List (BitVec 32) :=
  E.foldr (fun p K => K.set (H.slot (BitVec.ofNat 32 p.1)).toNat (BitVec.ofNat 32 p.1))
    (List.replicate H.size (BitVec.ofNat 32 (E.headD (0, 0)).1))

/-- The words of the `z` by slot (the first pair of a slot last, so that it stays). -/
def cpVals (H : ExHash) (E : List (Nat × Nat)) : List (BitVec 64) :=
  E.foldr (fun p V => V.set (H.slot (BitVec.ofNat 32 p.1)).toNat (BitVec.ofNat 64 p.2))
    (List.replicate H.size 0)

/-- **The check of the tables**: every key sits in its slot, and a slot's key hashes elsewhere or
is listed with the slot's value; the words fit. -/
def cpHashOK (H : ExHash) (E : List (Nat × Nat)) : Bool :=
  decide (0 < H.bits ∧ H.bits ≤ 32) && E.all (fun p => decide (p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 64)) &&
    E.all (fun p => decide ((cpKeys H E).getD (H.slot (BitVec.ofNat 32 p.1)).toNat 0 =
      BitVec.ofNat 32 p.1)) &&
    (List.range H.size).all fun i =>
      decide ((H.slot ((cpKeys H E).getD i 0)).toNat ≠ i ∨
        (cpLook E ((cpKeys H E).getD i 0)).map (BitVec.ofNat 64) = some ((cpVals H E).getD i 0))

private theorem cpLook_some_mem {E : List (Nat × Nat)} {a : BitVec 32} {z : Nat}
    (h : cpLook E a = some z) : ∃ p ∈ E, BitVec.ofNat 32 p.1 = a ∧ p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons p l ih =>
    by_cases hw : a = BitVec.ofNat 32 p.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨p, List.mem_cons_self .., hw.symm, h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q, hq, e⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

private theorem length_foldr_set {α : Type} (E : List (Nat × Nat)) (f : Nat × Nat → Nat)
    (g : Nat × Nat → α) (d : List α) :
    (E.foldr (fun p K => K.set (f p) (g p)) d).length = d.length := by
  induction E with
  | nil => rfl
  | cons p l ih => simp [ih]

theorem cpKeys_length (H : ExHash) (E : List (Nat × Nat)) : (cpKeys H E).length = H.size := by
  unfold cpKeys; rw [length_foldr_set, List.length_replicate]

theorem cpVals_length (H : ExHash) (E : List (Nat × Nat)) : (cpVals H E).length = H.size := by
  unfold cpVals; rw [length_foldr_set, List.length_replicate]

/-- **The table lookup is the list lookup.** -/
theorem cpHash_look {H : ExHash} {E : List (Nat × Nat)} (hok : cpHashOK H E = true)
    (a : BitVec 32) :
    (if (cpKeys H E).getD (H.slot a).toNat 0 = a then some ((cpVals H E).getD (H.slot a).toNat 0)
      else none) = (cpLook E a).map (BitVec.ofNat 64) := by
  simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨⟨_, hb⟩, _⟩, hA⟩, hB⟩ := hok
  split
  · rename_i hk
    have := hB _ (H.slot_lt hb a)
    rw [hk] at this
    exact (this.resolve_left (not_not.2 rfl)).symm
  · rename_i hk
    cases hl : cpLook E a with
    | none => rfl
    | some y =>
      obtain ⟨p, hp, e, -⟩ := cpLook_some_mem hl
      subst e
      exact absurd (hA p hp) hk

/-- The exceptions in the mode `m` are `rnd(z)` for the listed `z`. -/
theorem e2CPExc_look (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (k : Binary32) :
    e2CPExc m E ux k = match cpLook E ux with
      | some z => rndM m (f64w z)
      | none => k := by
  induction E with
  | nil => rfl
  | cons p l ih =>
    simp only [e2CPExc, List.foldr_cons] at ih ⊢
    by_cases h : ux = BitVec.ofNat 32 p.1
    · simp [h, cpLook]
    · simp only [h, ↓reduceIte, cpLook]; exact ih

/-- The slot of the input's word (in `v# 0`). -/
def cpSlotIR {Γ : List Ty} (H : ExHash) : Exp (.u32 :: Γ) .u32 :=
  .shr (.imul (v# 0) (.word H.mul)) (32 - H.bits)

/-- The MathriIR of the exceptions, with the input's word in `v# 0`: the key at its slot, and if
it is the input's word, `rnd(z)` for the `z` at that slot. The `let_` keeps the read of `z` out
of the SPMD versions' common path: they run it only when some lane is an exception. -/
def e2CPExcIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f32) :
    Exp (.u32 :: Γ) .f32 :=
  match E with
  | [] => k
  | _ :: _ =>
    .ite (.eq (.table (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.let_ (.table (cpVals H E) (cpSlotIR H)) (.rnd (.ofBits64 (v# 0)))) k

/-- The model of `e2CPIR` in the mode `m`. -/
def e2CPF (m : Mode) (W : E2Words) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPNear).toNat then
    rndM m (add64M m (f64w wOne64) (extM m x))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits wHi32 : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits wM150 : Binary32) then rndM m (f64w wCPTiny)
      else e2CPExc m E ux (rndM m (e2KerM m W x))
    else rndM m (f64w wCPBig)
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits 0
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of the program. -/
def e2CPIR (W : E2Words) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wCPNear)))
    (.rnd (.add64 (.f64 wOne64) (.ext (v# 1))))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.ite (.lt (v# 1) (.f32 wHi32))
        (.ite (.lt (v# 1) (.f32 wM150)) (.rnd (.opq64 (.f64 wCPTiny)))
          (e2CPExcIR H E (.rnd (e2KerIR W))))
        (.rnd (.opq64 (.f64 wCPBig))))
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0xff800000#32)) (.f32 0)
          (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def e2CPFn (W : E2Words) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, e2CPIR W E H⟩

private theorem e2KerIR_evalM' (m : Mode) (W : E2Words) (ux : BitVec 32) (x : Binary32) :
    (e2KerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2KerM m W x := by
  simp only [e2KerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

private theorem e2CPExcIR_evalM (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp [.u32, .f32] .f32) (ux : BitVec 32) (x : Binary32) :
    (e2CPExcIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2CPExc m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rw [e2CPExc_look]
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  cases E with
  | nil => rfl
  | cons p l =>
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [e2CPExcIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ux).toNat 0 = ux
    · rw [ite_eq_left hk] at hL
      cases hz : cpLook (p :: l) ux with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, -, e⟩ := cpLook_some_mem hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        simp only [hk, ↓reduceIte, hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
        rfl
    · rw [ite_eq_right hk] at hL
      cases hz : cpLook (p :: l) ux with
      | none => exact ite_eq_right hk
      | some z => rw [hz] at hL; simp at hL

/-- **The program in the mode `m` is the model.** -/
theorem e2CPFn_runM (m : Mode) (W : E2Words) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (e2CPFn W E H name).runM m x = e2CPF m W E x := by
  unfold e2CPFn Fn1.runM e2CPIR e2CPF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, e2CPExcIR_evalM m hok, e2KerIR_evalM']
  rfl

end Mathri.Exp2
