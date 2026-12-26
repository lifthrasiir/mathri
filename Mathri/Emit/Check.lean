/-
The names of the functions and tables that a library's programs call, checked on their IR before any C is
printed. The printers (`Mathri.Emit.expr`, `Mathri.Emit.Vec.expr`) stop at the second function of a name with
another body, but only when they come to it, and nearly all their time goes to the lowering of the
programs before it. Here every clash is found at once, in seconds.

Nothing rests on this check: the printers keep theirs.
-/
module

public import Std.Data.HashMap
public import Mathri.Emit.C

@[expose] public section

namespace Mathri.Emit.Check

open Mathri.IR Mathri.Emit

/-- The body of a program. -/
structure Body where
  {Γ : List Ty}
  {t : Ty}
  e : Exp Γ t

/-- The programs printed under one name: the scalar ones and the SPMD ones, with hardware FMA and
without. -/
structure Bodies where
  scalar : List Body
  spmd : List Body

/-- A function found under a name. -/
structure Seen where
  /-- A hash of its IR, the functions and the tables below it included. -/
  key : UInt64
  /-- `callKey` of what the scalar printer prints, the body lowered: compared only when `key`
  differs, since two bodies may be lowered to one. -/
  low : Thunk UInt64
  /-- The program it was found in first. -/
  by_ : String

/-- The address of an object, for `St.done`. -/
unsafe def addrImpl {α : Type} (a : α) : USize := ptrAddrUnsafe a

@[inherit_doc addrImpl, implemented_by addrImpl]
opaque addr {α : Type} (_ : α) : USize

structure St where
  /-- The functions in scalar C, those that SPMD programs call lane by lane included. -/
  scalar : Std.HashMap String Seen := {}
  /-- The functions on lanes, `<name>_xL`. -/
  spmd : Std.HashMap String Seen := {}
  tabs : TabNames := {}
  /-- The hashes of the bodies visited (`Seen.key`), by their address and a hash of the rest of the call:
  most calls are of the same object. The body is kept, so that its address is not used again. -/
  done : Std.HashMap (USize × UInt64) (UInt64 × Body) := {}
  /-- The same for the tables, by their address and their name (`tabId`). -/
  tabsDone : Std.HashMap (USize × UInt64) (UInt64 × (n : Nat) × List (BitVec n)) := {}
  errs : Array String := #[]

abbrev M := StateM St

def err (s : String) : M Unit := modify fun st =>
  if st.errs.contains s then st else { st with errs := st.errs.push s }

/-- The hash of what two parts call: `0` for nothing. -/
def join (a b : UInt64) : UInt64 := if a == 0 then b else if b == 0 then a else mixHash a b

/-- Visit the functions and the tables of `e`, a part of the program `prog`; `lanes`: as the SPMD
printer prints it. Gives a hash of them, in the order they stand in: with that of `e` itself
(`Exp.fpG false`) it tells `e` from any other, and each is computed once per body. -/
partial def visit (prog : String) (lanes : Bool) {Γ : List Ty} {t : Ty} : Exp Γ t → M UInt64
  | .var _ | .f32 _ | .word _ | .f64 _ | .tnil | .bconst _ | .isRn => pure 0
  | .add a b | .sub a b | .mul a b | .div a b | .xor a b | .and a b | .or a b | .iadd a b | .isub a b
  | .imul a b | .umulhi a b | .shlv a b | .shrv a b | .ult a b | .eq a b | .lt a b | .lt64 a b
  | .add64 a b | .sub64 a b | .mul64 a b | .div64 a b | .tcons a b | .let_ _ a b | .unpack a b _
  | .flag _ a b => do return join (← visit prog lanes a) (← visit prog lanes b)
  | .fma a b c | .fma64 a b c | .ite a b c => do
    return join (join (← visit prog lanes a) (← visit prog lanes b)) (← visit prog lanes c)
  | .neg a | .abs a | .bits a | .ofBits a | .shl a _ | .shr a _ | .zext a | .trunc a
  | .cvt a | .ext a | .rnd a | .bits64 a | .ofBits64 a | .cvt64 a | .neg64 a | .sqrt a
  | .sqrt64 a | .opq64 a | .expect a _ | .prim _ a | .note _ a | .fail a => visit prog lanes a
  | @Exp.table _ n nm ws i => do
    let at_ := (addr ws, hash nm)
    let k ← match (← get).tabsDone.get? at_ with
      | some (k, _) => pure k
      | none => do
        let k := tabId (ws.map (·.toNat))
        if !nm.isEmpty then
          match (← get).tabs.add k nm with
          | .ok T => modify ({ · with tabs := T })
          | .error e => err s!"{prog}: {e}"
        modify fun st => { st with tabsDone := st.tabsDone.insert at_ (k, ⟨n, ws⟩) }
        pure k
    return join (← visit prog lanes i) k
  | @Exp.call _ ps t name hint body args params => do
    let ka ← visit prog lanes args
    -- a cold function of an SPMD program is the scalar one, called on each lane
    let lanes := lanes && hint != .cold
    if !lanes && (publicCR? name).isSome then return ka
    let call := mixs [hash name, hash params, hintFp hint, tysFp ps, tyFp t, if lanes then 1 else 0]
    let at_ := (addr body, call)
    if let some (k, _) := (← get).done.get? at_ then return join ka k
    let key := mixs [call, body.fpG false, ← visit prog lanes body]
    modify fun st => { st with done := st.done.insert at_ (key, ⟨body⟩) }
    let s : Seen := {
      key, by_ := prog
      low := .mk fun _ => callKey ps t hint params (Lower.lower body (hint == .cold)) }
    let st ← get
    match (if lanes then st.spmd else st.scalar).get? name with
    | none =>
      set (if lanes then { st with spmd := st.spmd.insert name s }
        else { st with scalar := st.scalar.insert name s })
    | some o =>
      if o.key != s.key && (lanes || o.low.get != s.low.get) then
        err s!"two functions named '{name}'{if lanes then " on lanes" else ""} (or one with two sets of \
          names or remarks): in {o.by_} and in {prog}"
    return join ka key

/-- What is wrong with the functions and tables of the programs `ps`, by name, in one library whose
tables are `tabs`. -/
def clashes (tabs : TabNames) (ps : List (String × Bodies)) : Array String :=
  let go : M Unit := ps.forM fun (n, b) => do
    b.scalar.forM fun p => discard (visit n false p.e)
    b.spmd.forM fun p => discard (visit n true p.e)
  (go.run { tabs }).2.errs

end Mathri.Emit.Check
