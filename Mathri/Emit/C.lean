/-
The C99 printer for MathriIR. Trusted: each case must print C whose meaning under the build
contract below is the node's meaning in `Exp.evalP` (the table in `Mathri.IR`).

Build contract, enforced by the prelude where C can see it:

* `FLT_EVAL_METHOD == 0`: `float` operations round to binary32 (`#error` otherwise);
* FMA only where the target has it in hardware: `__builtin_fmaf` and `__builtin_fma` are printed
  only under `#if MATHRI_FMA`, which holds with `__FMA__` or `__ARM_FEATURE_FMA` (and without
  `MATHRI_NO_FMA`), so that they are one fused instruction and never a library call. Elsewhere a
  function is its proved FMA-free variant, or is left out (see `MathriEmit`);
* no contraction: `#pragma STDC FP_CONTRACT OFF` (not printed for GCC, which ignores it and warns),
  and the documented flag `-ffp-contract=off` for compilers that ignore the pragma (GCC);
* not `-ffast-math` (`#error` on `__FAST_MATH__`);
* round-to-nearest-even while the program runs: with `MATHRI_RM_GUARD` (the default) each public
  function checks the mode on entry (FPCR on AArch64, one probe addition on x86) and in any other
  mode runs itself again in round-to-nearest and restores the mode (`guarded`); without it the
  caller must stay in round-to-nearest. The exception flags are left unspecified.

* `int` no wider than 32 bits (`#error` otherwise), so `uint32_t` arithmetic is not promoted to a
  signed type and wraps modulo `2^32`;
* integer-to-float conversion rounds like IEEE 754 convertFromInt (C99 Annex F; one instruction on
  x86-64 and AArch64).

The output calls no library function (`nm -u` of the object is empty) except where a program can
fail (`fail`, below): bits move through a union,
`fma` is the builtin, and only where the target has the instruction. The square root is one
instruction too (`mathri_sqrtf`, `mathri_sqrt`): `__builtin_sqrt` where errno is off
(`__NO_MATH_ERRNO__`), else the instruction by an intrinsic (x86) or `asm` (AArch64), since with
errno the builtin keeps a call of the library's `sqrt` for negative inputs. On other targets it is
the builtin, which may call the library there unless errno is off (`-fno-math-errno`).

A function the printer defines for the calls of a program (`call`) is guarded by `#if MATHRI_FMA`
when its text has an FMA or it calls such a function (`newFuns`), and printed for every target
otherwise.

Lets become `const` locals, and a let whose variable no printed code reads is dropped (the body is
printed first, so a chain of dead lets goes as a whole); tables become `static const` arrays at the top of the function, one per
distinct table, and so is the pool of binary32 constants that are not cheap to write in place
(`f32K`). A conditional in tail position becomes `if`/`else` with a `return` in
each arm; elsewhere it is `?:` when its arms are names, literals or calls of one argument, and
otherwise `if`/`else` assigning a local, so that only the arm taken does its work (every node is pure, so the choice
changes the work done, not the result).

`fail` is a call of `mathri_fail` (prelude), which prints the public function that was called and
its arguments on `stderr`, asks for a report, and calls `exit(1)`. Its name comes from the caller:
every C function whose body reaches a `fail` node, directly or through the functions it calls,
takes the name as a first parameter `const char *mathri_fn` and passes it on; a program with a
`fail` node is printed as `NAME__n`, which takes the name, and `NAME`, which passes its own (the
public names pass theirs, `MathriEmit`). Functions that cannot fail are printed as before.
-/
import Mathri.IR

namespace Mathri.Emit

open Mathri.IR

def Var.idx {Γ : List Ty} {t : Ty} : Var Γ t → Nat
  | .zero => 0
  | .succ i => Var.idx i + 1

def hexDigits (n width : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (width - s.length) ++ s

def tyC : Ty → Except String String
  | .f32 => .ok "float"
  | .f64 => .ok "double"
  | .bv 32 => .ok "uint32_t"
  | .bv 64 => .ok "uint64_t"
  | .bv n => .error s!"no C type for {n}-bit words"
  | .bool => .ok "int"
  | .tup _ => .error "a tuple has no C type: the printer keeps its components apart"


/-- The width of a word type the printer accepts. -/
def wordC (n : Nat) : Except String Unit :=
  if n = 32 ∨ n = 64 then .ok () else .error s!"no C type for {n}-bit words"

/-- An unsigned literal of a word type. -/
def wordLit (n : Nat) (w : BitVec n) : Except String String := do
  wordC n
  return if n = 32 then s!"0x{hexDigits w.toNat 8}u" else s!"UINT64_C(0x{hexDigits w.toNat 16})"

/-- The C literal of a finite binary32 word: a hexadecimal float with the same value. -/
def f32Lit (w : Nat) : Except String String :=
  let s := (w >>> 31) % 2
  let e := (w >>> 23) % 256
  let f := w % 8388608
  let sign := if s = 1 then "-" else ""
  if w ≥ 2 ^ 32 then .error s!"word {w} is not 32 bits"
  else if e = 255 then .error s!"word 0x{hexDigits w 8} is not finite"
  else if e = 0 then .ok s!"({sign}0x0.{hexDigits (f * 2) 6}p-126f)"
  else .ok s!"({sign}0x1.{hexDigits (f * 2) 6}p{(e : Int) - 127}f)"

/-- The C literal of a finite binary64 word: a hexadecimal double with the same value. -/
def f64Lit (w : Nat) : Except String String :=
  let s := (w >>> 63) % 2
  let e := (w >>> 52) % 2048
  let f := w % 2 ^ 52
  let sign := if s = 1 then "-" else ""
  if w ≥ 2 ^ 64 then .error s!"word {w} is not 64 bits"
  else if e = 2047 then .error s!"word 0x{hexDigits w 16} is not finite"
  else if e = 0 then .ok s!"({sign}0x0.{hexDigits f 13}p-1022)"
  else .ok s!"({sign}0x1.{hexDigits f 13}p{(e : Int) - 1023})"

/-- The printer's state: the next fresh name, and the tables printed so far as
`(contents, name, declaration)`. -/
structure St where
  n : Nat := 0
  tabs : Array (String × String × String) := #[]
  /-- The variables read by the code printed so far. -/
  used : Std.HashSet String := {}
  /-- The functions printed so far, for the whole file: `(name, definition)`. -/
  funs : Array (String × String) := #[]
  /-- The vector printer's constants of the function, by vector type: the scalar literals. -/
  vk : Array (String × Array String) := #[]
  /-- The vector printer's bounds on its named words: the value is below `2 ^ b`. -/
  bnd : Std.HashMap String Nat := {}
  /-- The vector printer's masks of 64-bit lanes (`mv_mdxL`), by name or expression; every other
  mask is of 32-bit lanes (`mv_mxL`). -/
  md : Std.HashSet String := {}
  /-- The scalar printer's pool of binary32 constants of the function: their literals (`f32K`). -/
  sk : Array String := #[]

abbrev M := StateT St (Except String)

def fresh : M String := do
  let st ← get
  set { st with n := st.n + 1 }
  return s!"v{st.n}"

/-- The name of the `static const` table with these entries: a table is printed once per
function, however often the program reads it. -/
def table (t : String) (len : Nat) (lits : List String) : M String := do
  let key := s!"{t}[{len}] = \{{", ".intercalate lits}}"
  if let some (_, v, _) := (← get).tabs.find? (·.1 == key) then return v
  let v ← fresh
  modify fun st => { st with tabs := st.tabs.push (key, v, s!"static const {t} {v}[{len}] = \{{", ".intercalate lits}};") }
  return v

/-- Whether a binary32 constant costs one instruction where it is written: `0`, a word with one
nonzero byte (AArch64 `movi`), or a value of AArch64 `fmov`'s immediates `±(16 + m)/16 · 2^e`,
`0 ≤ m < 16`, `-3 ≤ e ≤ 4`. Any other is built in a general register and moved over (three
instructions on AArch64), so the printer reads it from the function's pool instead (`f32K`). -/
def f32Cheap (w : Nat) : Bool :=
  let e := (w >>> 23) % 256
  w % 2 ^ 24 == 0 || (w % 2 ^ 19 == 0 && 124 ≤ e && e ≤ 131)

/-- A binary32 constant: its literal where that is cheap (`f32Cheap`), and otherwise an entry of
the function's pool, `kf<i>`, which holds the same literal (see `skPool`). -/
def f32K (w : Nat) : M String := do
  let x ← liftM (m := Except String) (f32Lit w)
  if f32Cheap w then return x
  let st ← get
  let i := (st.sk.findIdx? (· == x)).getD st.sk.size
  if i == st.sk.size then set { st with sk := st.sk.push x }
  return s!"kf{i}"

/-- The declarations of a function's pool of binary32 constants: a `static const` array read
through a pointer the compiler cannot see through (an empty `asm` produces it), so that a constant
costs one load rather than a sequence of moves through a general register. Every entry is read
into its local `kf<i>` on entry: loads that run on every path leave the compiler free to compute
both arms of a conditional and select, which a load through the pointer in one arm would not. -/
def skPool (sk : Array String) : Array String :=
  if sk.isEmpty then #[] else
    #[s!"static const float k_f32_tab[{sk.size}] = \{{", ".intercalate sk.toList}};",
      "const float *k_f32 = k_f32_tab;", "__asm__(\"\" : \"+r\"(k_f32));"] ++
      (List.range sk.size).toArray.map fun i => s!"const float kf{i} = k_f32[{i}];"

/-- A binary operator on words of `n` bits. -/
def binop (n : Nat) (op a b : String) : M String := do
  liftM (m := Except String) (wordC n)
  return s!"({a} {op} {b})"

/-- A shift of a word of `n` bits by a constant. -/
def shift (n : Nat) (op a : String) (k : Nat) : M String := do
  liftM (m := Except String) (wordC n)
  if k ≥ n then throw s!"shift by {k} of a {n}-bit word"
  return s!"({a} {op} {k})"

def indent (xs : Array String) : Array String := xs.map ("  " ++ ·)

/-- Whether the variable `n` (de Bruijn) occurs in the expression. -/
def uses {Γ : List Ty} {t : Ty} : Exp Γ t → Nat → Bool
  | .var i, n => Var.idx i == n
  | .f32 _, _ | .word _, _ | .f64 _, _ => false
  | .add a b, n | .sub a b, n | .mul a b, n | .div a b, n | .xor a b, n | .and a b, n | .or a b, n
  | .iadd a b, n | .isub a b, n | .imul a b, n | .ult a b, n | .lt a b, n | .lt64 a b, n
  | .add64 a b, n | .sub64 a b, n | .mul64 a b, n | .div64 a b, n => uses a n || uses b n
  | .fma a b c, n | .fma64 a b c, n | .ite a b c, n => uses a n || uses b n || uses c n
  | .neg a, n | .abs a, n | .bits a, n | .ofBits a, n | .shl a _, n | .shr a _, n | .zext a, n
  | .trunc a, n | .table _ a, n | .cvt a, n | .ext a, n | .rnd a, n | .bits64 a, n
  | .ofBits64 a, n | .cvt64 a, n | .neg64 a, n | .sqrt a, n | .sqrt64 a, n
  | .opq64 a, n => uses a n
  | .let_ e body, n => uses e n || uses body (n + 1)
  | .tnil, _ => false
  | .tcons a b, n => uses a n || uses b n
  | @Exp.unpack _ ts _ e body, n => uses e n || uses body (n + ts.length)
  | .call _ _ _ args, n => uses args n
  | .fail args, n => uses args n

/-- The one C expression of a scalar. -/
def one (v : List String) : M String :=
  match v with
  | [x] => return x
  | _ => throw "a tuple where a scalar is expected"

def tyM (t : Ty) : M String := liftM (m := Except String) (tyC t)

/-- A C expression that is a name or a member of one: copying it costs nothing. -/
def isAtom (x : String) : Bool := !x.isEmpty && x.all fun c => c.isAlphanum || c == '_' || c == '.'

/-- Split the components `xs` of a tuple of types `ts` into one list per component. -/
def split : List Ty → List String → List (List String)
  | [], _ => []
  | t :: ts, xs => (xs.take t.leaves.length) :: split ts (xs.drop t.leaves.length)

/-- How an expression is printed: as a value (`none`), or in tail position, ending in `return`
(`some ""` for a scalar result, `some S` for a tuple returned as `struct S`). -/
abbrev Mode := Option String

/-- The statements returning the components `r`. -/
def ret (m : Mode) (r : List String) : M String := do
  match m with
  | some "" => return s!"return {← one r};"
  | some st => return s!"return (struct {st})\{ {", ".intercalate r} };"
  | none => throw "ret outside tail position"

/-- Finish an expression printed in tail position: a value left over is returned. The cases that
handle tail position themselves leave none (a tuple of no components is never returned). -/
def fin (m : Mode) : Array String × List String → M (Array String × List String)
  | (s, r) => do
    if m.isSome && !r.isEmpty then return (s.push (← ret m r), []) else return (s, r)

/-- Print the function `name`, whose body `print` prints, once for the file (a `static` C function, a `struct`
for a tuple result), and give its C name and whether it returns a tuple. -/
def funDef (ps : List Ty) (t : Ty) (name : String) (hint : Inline) (fails : Bool)
    (print : Mode → List (List String) → M (Array String × List String)) : M (String × Bool) := do
  if name.isEmpty || !name.all (fun c => c.isAlphanum || c == '_') then
    throw s!"function name '{name}' is not a C identifier"
  let cname := s!"mathri_{name}"
  let isTup := match t with | .tup _ => true | _ => false
  -- the definition, printed with a fresh state but the file's functions
  let st ← get
  set ({ funs := st.funs } : St)
  let pts := Ty.leavesL ps
  let pnames := (List.range pts.length).map (s!"p{·}")
  let m' : Mode := some (if isTup then s!"{cname}_r" else "")
  let (lines, _) ← fin m' (← print m' (split ps pnames).reverse)
  let st' ← get
  set { st with funs := st'.funs }
  let rty ← if isTup then pure s!"struct {cname}_r" else tyM t
  let mut params := if fails then #["const char *mathri_fn"] else #[]
  let mut voids := #[]
  for (ty, p) in pts.zip pnames do
    params := params.push s!"{← tyM ty} {p}"
    if !st'.used.contains p then voids := voids.push s!"(void){p};"
  let mut text := ""
  if isTup then
    let mut fields := #[]
    for (ty, j) in t.leaves.zip (List.range t.leaves.length) do fields := fields.push s!"{← tyM ty} r{j};"
    text := s!"struct {cname}_r \{ {" ".intercalate fields.toList} };\n"
  let ps' := if params.isEmpty then "void" else ", ".intercalate params.toList
  let body' := st'.tabs.map (·.2.2) ++ skPool st'.sk ++ voids ++ lines
  let attr := match hint with
    | .hot => "inline __attribute__((always_inline, unused)) "
    | .cold => "__attribute__((noinline, cold, unused)) "
    | .dontCare => "__attribute__((unused)) "
  text := text ++ s!"static {attr}{rty} {cname}({ps'}) \{\n" ++ "\n".intercalate (indent body').toList ++ "\n}\n"
  match (← get).funs.find? (·.1 == name) with
  | some (_, t') => if t' != text then throw s!"two functions named '{name}'"
  | none => modify fun st => { st with funs := st.funs.push (name, text) }
  return (cname, isTup)

/-- An expression: the statements to run first, and the C expressions of its scalar components
(one for a scalar). In tail position (`mode ≠ none`) the statements end in `return` and no
expression is left. -/
def expr (mode : Mode) {Γ : List Ty} {t : Ty} : Exp Γ t → List (List String) → M (Array String × List String)
  | .var i, ns => do
    let vs := ns.getD (Var.idx i) []
    modify fun st => { st with used := vs.foldl (·.insert ·) st.used }
    return (#[], vs)
  | .f32 w, _ => return (#[], [← f32K w])
  | @Exp.word _ n w, _ => return (#[], [← liftM (m := Except String) (wordLit n w)])
  | .add a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [s!"({a} + {b})"])
  | .sub a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [s!"({a} - {b})"])
  | .mul a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [s!"({a} * {b})"])
  | .div a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [s!"({a} / {b})"])
  | .fma a b c, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    let (s3, c) ← expr none c ns
    let c ← one c
    return (s1 ++ s2 ++ s3, [s!"__builtin_fmaf({a}, {b}, {c})"])
  | .neg a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"(-{a})"])
  | .abs a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"mathri_float(mathri_bits({a}) & 0x7fffffffu)"])
  | .bits a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"mathri_bits({a})"])
  | .ofBits a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"mathri_float({a})"])
  | @Exp.xor _ n a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [← binop n "^" a b])
  | @Exp.and _ n a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [← binop n "&" a b])
  | @Exp.or _ n a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [← binop n "|" a b])
  | @Exp.iadd _ n a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [← binop n "+" a b])
  | @Exp.isub _ n a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [← binop n "-" a b])
  | @Exp.imul _ n a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [← binop n "*" a b])
  | @Exp.ult _ n a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [← binop n "<" a b])
  | @Exp.shl _ n a k, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [← shift n "<<" a k])
  | @Exp.shr _ n a k, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [← shift n ">>" a k])
  | .zext a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"((uint64_t){a})"])
  | .trunc a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"((uint32_t){a})"])
  | @Exp.table _ n ws i, ns => do
    let len := ws.length
    if len = 0 ∨ len &&& (len - 1) ≠ 0 then
      throw s!"table of {len} entries: the length must be a power of two"
    let t ← liftM (m := Except String) (tyC (.bv n))
    let lits ← liftM (m := Except String) (ws.mapM (wordLit n))
    let (s1, i) ← expr none i ns
    let i ← one i
    let v ← table t len lits
    return (s1, [s!"{v}[{i} & {len - 1}u]"])
  | .cvt a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    -- a C99 compound literal reads the same bits as `int64_t` (exact-width: two's complement)
    return (s1, [s!"((float)((union \{ uint64_t u; int64_t i; }) \{ .u = {a} }).i)"])
  | .lt a b, ns | .lt64 a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [s!"({a} < {b})"])
  | @Exp.ite _ t c a b, ns => do
    let (s1, c) ← expr none c ns
    let c ← one c
    if mode.isSome then
      let (ta, _) ← fin mode (← expr mode a ns)
      let (tb, _) ← fin mode (← expr mode b ns)
      return (s1 ++ #[s!"if ({c}) \{"] ++ indent ta ++ #["} else {"] ++ indent tb ++ #["}"], [])
    let (s2, a) ← expr none a ns
    let (s3, b) ← expr none b ns
    if let ([a1], [b1]) := (a, b) then
      if s2.isEmpty && s3.isEmpty && !a1.contains ' ' && !b1.contains ' ' then
        return (s1, [s!"({c} ? {a1} : {b1})"])
    -- arms with statements, or a tuple: run only the arm taken, assigning a local per component
    let vs ← t.leaves.mapM fun _ => fresh
    let mut decls := #[]
    for (ty, v) in t.leaves.zip vs do decls := decls.push s!"{← tyM ty} {v};"
    let asg (xs : List String) : Array String := ((vs.zip xs).map fun (v, x) => s!"{v} = {x};").toArray
    return (s1 ++ decls ++ #[s!"if ({c}) \{"] ++ indent (s2 ++ asg a) ++ #["} else {"] ++
      indent (s3 ++ asg b) ++ #["}"], vs)
  | @Exp.let_ _ s _ e body, ns => do
    -- A binding the body does not read is dropped below, once the body is printed: testing first
    -- with `uses` costs a walk of the body at every `let`, quadratic in a long program.
    let vs ← s.leaves.mapM fun _ => fresh
    let (s2, r) ← fin mode (← expr mode body (vs :: ns))
    let used := (← get).used
    if !vs.any used.contains then return (s2, r)
    let (s1, es) ← expr none e ns
    let mut decls := #[]
    for (ty, v, x) in s.leaves.zip (vs.zip es) do
      if used.contains v then decls := decls.push s!"const {← tyM ty} {v} = {x};"
    return (s1 ++ decls ++ s2, r)
  | @Exp.unpack _ ts _ e body, ns => do
    if !(List.range ts.length).any (uses body) then
      return ← fin mode (← expr mode body ((split ts ((Ty.leavesL ts).map fun _ => "?")).reverse ++ ns))
    let (s1, es) ← expr none e ns
    -- a component that is not a name gets one, so that it is computed once
    let mut xs := #[]
    let mut fresh_ := #[]
    for (ty, x) in (Ty.leavesL ts).zip es do
      if isAtom x then xs := xs.push x
      else
        let v ← fresh
        xs := xs.push v
        fresh_ := fresh_.push (ty, v, x)
    let (s2, r) ← fin mode (← expr mode body ((split ts xs.toList).reverse ++ ns))
    let used := (← get).used
    let mut decls := #[]
    for (ty, v, x) in fresh_ do
      if used.contains v then decls := decls.push s!"const {← tyM ty} {v} = {x};"
    return (s1 ++ decls ++ s2, r)
  | .tnil, _ => if mode.isSome then throw "a function returning no value" else return (#[], [])
  | .tcons a b, ns => do
    let (s1, a) ← expr none a ns
    let (s2, b) ← expr none b ns
    return (s1 ++ s2, a ++ b)
  | @Exp.call _ ps t name hint body args, ns => do
    let (s1, xs0) ← expr none args ns
    let fails := body.hasFail
    let (cname, isTup) ← funDef ps t name hint fails (fun m ns' => expr m body ns')
    let rty ← if isTup then pure s!"struct {cname}_r" else tyM t
    -- the call (a function that can fail is given the name of the public function)
    let v ← fresh
    let c := s!"{cname}({", ".intercalate ((if fails then ["mathri_fn"] else []) ++ xs0)})"
    let (stmts, r) := if isTup then
        (s1.push s!"const {rty} {v} = {c};", (List.range t.leaves.length).map (s!"{v}.r{·}"))
      else (s1.push s!"const {rty} {v} = {c};", [v])
    if mode.isSome then return (stmts.push (← ret mode r), [])
    return (stmts, r)
  | @Exp.fail _ ps t args, ns => do
    let (s1, xs) ← expr none args ns
    for ty in Ty.leavesL ps do
      if !(ty matches .f32 || ty matches .f64) then throw "fail: an argument that is not a float"
    -- a value of each component after the call, which does not return
    let zs ← t.leaves.mapM fun ty => match ty with
      | .f32 => pure "0.0f"
      | .f64 => pure "0.0"
      | .bool => pure "0"
      | .bv n => liftM (m := Except String) (wordLit n 0)
      | .tup _ => throw "fail: a nested tuple"
    let c := s!"mathri_fail(mathri_fn, {xs.length}{String.join (xs.map (", (double)" ++ ·))});"
    if mode.isSome then return (s1.push c, [])
    return (s1.push c, zs)
  | .f64 w, _ => return (#[], [← liftM (m := Except String) (f64Lit w)])
  | .add64 a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [s!"({a} + {b})"])
  | .sub64 a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [s!"({a} - {b})"])
  | .mul64 a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [s!"({a} * {b})"])
  | .div64 a b, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    return (s1 ++ s2, [s!"({a} / {b})"])
  | .ext a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"((double){a})"])
  | .rnd a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"((float){a})"])
  | .bits64 a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"mathri_bits64({a})"])
  | .ofBits64 a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"mathri_double({a})"])
  | .cvt64 a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"((double)((union \{ uint64_t u; int64_t i; }) \{ .u = {a} }).i)"])
  | .fma64 a b c, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    let (s2, b) ← expr none b ns
    let b ← one b
    let (s3, c) ← expr none c ns
    let c ← one c
    return (s1 ++ s2 ++ s3, [s!"__builtin_fma({a}, {b}, {c})"])
  | .neg64 a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"(-{a})"])
  | .sqrt a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"mathri_sqrtf({a})"])
  | .sqrt64 a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"mathri_sqrt({a})"])
  | .opq64 a, ns => do
    let (s1, a) ← expr none a ns
    let a ← one a
    return (s1, [s!"mathri_opq64({a})"])

/-- An expression in tail position: statements ending in `return`. -/
def tail {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ns : List (List String)) : M (Array String) := do
  return (← fin (some "") (← expr (some "") e ns)).1

/-- `MATHRI_FMA`: whether the target has FMA in hardware, for `mathri.c` and `mathri.h`. -/
def fmaMacro : String := "#if (defined(__FMA__) || defined(__ARM_FEATURE_FMA)) && !defined(MATHRI_NO_FMA)
#define MATHRI_FMA 1
#else
#define MATHRI_FMA 0
#endif
"

/-- `MATHRI_IMPLS`: whether the programs are visible (`mathri_impl_…`) and enumerated
(`mathri_impls`, `mathri_exports`), for the tests; for `mathri.c` and `mathri.h`. -/
def implsMacro : String := "#ifndef MATHRI_IMPLS
#define MATHRI_IMPLS 0
#endif
"

/-- The C name of a program: `mathri_sinf_p3` → `mathri_impl_sinf_p3`. Only the public names
(`MathriEmit`) call it. -/
def implName (name : String) : String := "mathri_impl_" ++ (name.drop 7).toString

def prelude : String := "#include <stdint.h>
#include <float.h>
#include <limits.h>

#if !defined(FLT_EVAL_METHOD) || FLT_EVAL_METHOD != 0
#error \"mathri: the proofs assume FLT_EVAL_METHOD == 0\"
#endif
" ++ fmaMacro ++ implsMacro ++ "/* The programs: static, called only by the public names, unless the tests ask for them. */
#if MATHRI_IMPLS
#define MATHRI_IMPL __attribute__((noinline))
#else
#define MATHRI_IMPL static __attribute__((noinline, unused))
#endif
#if defined(__FAST_MATH__)
#error \"mathri: -ffast-math invalidates the proofs\"
#endif
#if INT_MAX > 0x7fffffff
#error \"mathri: uint32_t arithmetic must not promote to int\"
#endif
/* GCC ignores the pragma (and warns): there the documented flag -ffp-contract=off does it. */
#if !defined(__GNUC__) || defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif

/* The rounding-mode guard: the proofs hold in round-to-nearest, so with MATHRI_RM_GUARD (the
   default) every function checks the mode on entry and, in any other, sets round-to-nearest, calls
   itself again and restores the mode (on x86 the rounding bits only, keeping the flags raised
   meanwhile). -DMATHRI_RM_GUARD=0 drops it for callers that never leave round-to-nearest. */
#ifndef MATHRI_RM_GUARD
#define MATHRI_RM_GUARD 1
#endif
#if MATHRI_RM_GUARD
#if defined(__aarch64__)
typedef uint64_t mathri_rm_t;
static inline __attribute__((always_inline)) mathri_rm_t mathri_rm_get(void) {
  uint64_t c;
  __asm__ volatile(\"mrs %0, fpcr\" : \"=r\"(c));
  return c;
}
#define MATHRI_RM_NOT_RN() ((mathri_rm_get() & (UINT64_C(3) << 22)) != 0)
static inline mathri_rm_t mathri_rm_set_rn(void) {
  uint64_t c = mathri_rm_get();
  __asm__ volatile(\"msr fpcr, %0\" : : \"r\"(c & ~(UINT64_C(3) << 22)) : \"memory\");
  return c;
}
static inline void mathri_rm_restore(mathri_rm_t c) {
  __asm__ volatile(\"msr fpcr, %0\" : : \"r\"(c) : \"memory\");
}
#elif defined(__x86_64__) || defined(__i386__)
/* Reading MXCSR costs about 4.7 ns per call in throughput on Zen 5; one addition tells the mode
   instead: {1, -1} + {1.5*2^-24, -1.5*2^-24} is {1+u, -(1+u)} (u = 2^-23) in round-to-nearest
   only (RU {1+u, -1}, RD {1, -(1+u)}, RZ {1, -1}). It raises the inexact flag. */
typedef float mathri_rm_v4f __attribute__((vector_size(16)));
static inline __attribute__((always_inline)) int mathri_rm_not_rn(void) {
  mathri_rm_v4f a = {1.0f, -1.0f, 0.0f, 0.0f}, b = {0x1.8p-24f, -0x1.8p-24f, 0.0f, 0.0f};
  uint64_t u;
  __asm__ volatile(\"addps %1, %0\" : \"+x\"(a) : \"x\"(b));
  __builtin_memcpy(&u, &a, 8);
  return u != UINT64_C(0xbf8000013f800001);
}
#define MATHRI_RM_NOT_RN() mathri_rm_not_rn()
typedef uint32_t mathri_rm_t;
static inline __attribute__((always_inline)) mathri_rm_t mathri_rm_get(void) {
  uint32_t c;
  __asm__ volatile(\"stmxcsr %0\" : \"=m\"(c));
  return c;
}
static inline mathri_rm_t mathri_rm_set_rn(void) {
  uint32_t c = mathri_rm_get(), n = c & ~0x6000u;
  __asm__ volatile(\"ldmxcsr %0\" : : \"m\"(n) : \"memory\");
  return c;
}
static inline void mathri_rm_restore(mathri_rm_t c) {
  uint32_t n = (mathri_rm_get() & ~0x6000u) | (c & 0x6000u);
  __asm__ volatile(\"ldmxcsr %0\" : : \"m\"(n) : \"memory\");
}
#else
#error \"mathri: no rounding-mode guard for this target; define MATHRI_RM_GUARD=0 and call in round-to-nearest only\"
#endif
#endif

/* Failure (IR `fail`): a program that cannot decide its result reports the public function that
   was called (fn) and its n arguments, and exits. Only programs that can fail call it. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
static __attribute__((noreturn, noinline, cold, unused)) void mathri_fail(const char *fn, int n, ...) {
  va_list ap;
  va_start(ap, n);
  fprintf(stderr, \"mathri: %s(\", fn);
  for (int i = 0; i < n; i++) fprintf(stderr, i ? \", %a\" : \"%a\", va_arg(ap, double));
  va_end(ap);
  fprintf(stderr, \") cannot be rounded correctly: an input harder to round than its proof allows.\\n\"
    \"Please report it to mathri@mearie.org.\\n\");
  exit(1);
}

static inline uint32_t mathri_bits(float f) {
  union { float f; uint32_t u; } v;
  v.f = f;
  return v.u;
}

static inline float mathri_float(uint32_t u) {
  union { float f; uint32_t u; } v;
  v.u = u;
  return v.f;
}

static inline uint64_t mathri_bits64(double f) {
  union { double f; uint64_t u; } v;
  v.f = f;
  return v.u;
}

static inline double mathri_double(uint64_t u) {
  union { double f; uint64_t u; } v;
  v.u = u;
  return v.f;
}

/* The identity, opaque to the optimizer (IR `opq64`): keeps the compiler from packing independent
   scalar lines into vectors (SLP), whose lane moves cost latency. */
static inline __attribute__((always_inline)) double mathri_opq64(double a) {
#if defined(__aarch64__)
  __asm__(\"\" : \"+w\"(a));
#elif defined(__x86_64__)
  __asm__(\"\" : \"+x\"(a));
#endif
  return a;
}

/* The square root, IEEE 754 squareRoot: one instruction, never a call of the library's sqrt, which
   __builtin_sqrt keeps for negative inputs unless errno is off. */
#if defined(__NO_MATH_ERRNO__)
#define mathri_sqrtf(a) __builtin_sqrtf(a)
#define mathri_sqrt(a) __builtin_sqrt(a)
#elif defined(__SSE2__) || defined(__x86_64__)
#include <emmintrin.h>
static inline __attribute__((always_inline)) float mathri_sqrtf(float a) {
  return _mm_cvtss_f32(_mm_sqrt_ss(_mm_set_ss(a)));
}
static inline __attribute__((always_inline)) double mathri_sqrt(double a) {
  const __m128d v = _mm_set_sd(a);
  return _mm_cvtsd_f64(_mm_sqrt_sd(v, v));
}
#elif defined(__aarch64__)
static inline __attribute__((always_inline)) float mathri_sqrtf(float a) {
  float r;
  __asm__(\"fsqrt %s0, %s1\" : \"=w\"(r) : \"w\"(a));
  return r;
}
static inline __attribute__((always_inline)) double mathri_sqrt(double a) {
  double r;
  __asm__(\"fsqrt %d0, %d1\" : \"=w\"(r) : \"w\"(a));
  return r;
}
#else
/* Elsewhere the builtin, which may call the library's sqrt unless errno is off. */
#define mathri_sqrtf(a) __builtin_sqrtf(a)
#define mathri_sqrt(a) __builtin_sqrt(a)
#endif
"

/-- Whether printed C uses an FMA: the scalar builtins or the vector layer's operation. -/
def usesFma (text : String) : Bool :=
  (text.splitOn "__builtin_fma").length > 1 || (text.splitOn "mv_fma_").length > 1

/-- The parameter names of a program of `n` arguments: `x`, or `x`, `y`. -/
def params (n : Nat) : List String := if n = 1 then ["x"] else ["x", "y"]

/-- A program `rty name(aty x, …)` of the parameters `ps` with body `lines` (`MATHRI_IMPL`: static
unless the tests ask for it), behind the rounding-mode guard: a cold `name__rn` sets
round-to-nearest around a second call, and the empty `asm` statements keep the computation between
the mode's change and its restoration. -/
def guarded (rty name aty : String) (ps : List String) (lines : Array String)
    (fails : Bool := false) : String :=
  let decl := ", ".intercalate ((if fails then ["const char *mathri_fn"] else []) ++ ps.map (s!"{aty} " ++ ·))
  let args := ", ".intercalate ((if fails then ["mathri_fn"] else []) ++ ps)
  -- a program that can fail: `name__n` takes the name, and `name` passes its own
  let (st, name, wrap) := if fails then
      ("static __attribute__((noinline, unused))", name ++ "__n",
        s!"MATHRI_IMPL {rty} {name}({", ".intercalate (ps.map (s!"{aty} " ++ ·))}) \{\n" ++
        s!"  return {name}__n(\"{name}\", {", ".intercalate ps});\n}\n")
    else ("MATHRI_IMPL", name, "")
  s!"#if MATHRI_RM_GUARD\n{st} {rty} {name}({decl});\n" ++
  s!"static __attribute__((noinline, cold)) {rty} {name}__rn({decl}) \{\n" ++
  "  mathri_rm_t c = mathri_rm_set_rn();\n" ++
  String.join (ps.map (s!"  __asm__ volatile(\"\" : \"+m\"({·}));\n")) ++
  s!"  {rty} r = {name}({args});\n" ++
  "  __asm__ volatile(\"\" : \"+m\"(r));\n  mathri_rm_restore(c);\n  return r;\n}\n#endif\n" ++
  s!"{st} {rty} {name}({decl}) \{\n" ++
  s!"#if MATHRI_RM_GUARD\n  if (__builtin_expect(MATHRI_RM_NOT_RN(), 0)) return {name}__rn({args});\n#endif\n" ++
  "\n".intercalate (indent lines).toList ++ "\n}\n" ++ wrap

/-- The functions of a file printed so far: `(name, definition)`. -/
abbrev Funs := Array (String × String)

/-- The functions of `funs` that use an FMA, directly or through a function they call (each is
recorded after the functions it calls). -/
def fmaNames (funs : Funs) : List String :=
  funs.foldl (fun acc (n, t) =>
    if usesFma t || acc.any (fun m => (t.splitOn (m ++ "(")).length > 1) then n :: acc else acc) []

/-- The functions `funs[start:]`, each guarded by `#if MATHRI_FMA` when it uses an FMA, directly or
through a function it calls. -/
def newFuns (funs : Funs) (start : Nat) : String :=
  let names := fmaNames funs
  "".intercalate <| (funs.extract start funs.size).toList.map fun (n, t) =>
    if names.contains n then "#if MATHRI_FMA\n" ++ t ++ "\n#endif\n" else t ++ "\n"

/-- A public function as printed: the functions it calls that were not in the file yet (each guarded
as `newFuns` does), and its own definition. -/
structure Printed where
  helpers : String
  defn : String

/-- The definition of a public function `rty name(rty x, …)` of the parameters `ps`, behind the
rounding-mode guard (`guarded`), and the functions it calls that `funs` does not hold yet. The
body's context holds the parameters last to first (`var .zero` is the last, as `call` binds them). -/
def defn {Γ : List Ty} {t : Ty} (rty name : String) (ps : List String) (body : Exp Γ t)
    (funs : Funs) : Except String (Printed × Funs) := do
  let (lines, st) ← (tail body (ps.reverse.map ([·]))).run { funs }
  let lines := st.tabs.map (·.2.2) ++ skPool st.sk ++ lines
  return (⟨newFuns st.funs funs.size, guarded rty name rty ps lines body.hasFail⟩, st.funs)

/-- One `float name(float x)` definition. -/
def fn1 (f : Fn1) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "float" f.name (params 1) f.body funs

/-- One `double name(double x)` definition. -/
def fn1d (f : Fn1D) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "double" f.name (params 1) f.body funs

/-- One `float name(float x, float y)` definition. -/
def fn2 (f : Fn2) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "float" f.name (params 2) f.body funs

/-- One `double name(double x, double y)` definition. -/
def fn2d (f : Fn2D) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "double" f.name (params 2) f.body funs

end Mathri.Emit
