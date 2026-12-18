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
  caller must stay in round-to-nearest.
* exception flags: the operations raise what IEEE 754 says of them, and `flag` raises the rest that
  C's Annex F asks for (`mathri_flag_*`); inexact is left unspecified (the guard raises it on x86).

* `int` of 32 bits (`#error` otherwise), so `uint32_t` arithmetic is not promoted to a signed type
  and wraps modulo `2^32`, and a literal below `2^32` is an `int` or `unsigned int` of 32 bits (see
  `CE`);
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
when its body has an FMA node, in the bodies it calls included (`Exp.hasFma`; `newFuns`), and
printed for every target otherwise. Each function and table records what it calls and reads
(`Fun.refs`), so that a program's file can be given exactly the definitions it needs.

Lets become `const` locals, and a let whose variable no printed code reads is dropped (the body is
printed first, so a chain of dead lets goes as a whole). A table becomes a `static const` array
of the file, one per distinct table, its entries in the narrowest unsigned type that holds them
(`table`); the pools of binary32 and binary64 constants that are not cheap to write in place are
`static const` arrays at the top of the function (`f32K`, `f64K`). A conditional in tail position becomes `if`/`else` with a `return` in
each arm; elsewhere it is `?:` when its arms are names, literals or calls of one argument, and
otherwise `if`/`else` assigning a local, so that only the arm taken does its work (every node is pure, so the choice
changes the work done, not the result).

`flag k a e` is a statement `mathri_flag_K_f(a);` (`_d` for binary64) before the statements of `e`, so a
conditional with it in an arm is an `if`/`else`, and it runs only in the arm taken. Its operation
goes between empty `asm` statements, so that the compiler neither folds it on a constant `a` nor
drops its unused result. It runs where its value is printed: a `let` whose variable no code reads
drops it with the rest.

`fail` is a call of `mathri_fail` (`failDef`), which prints the public function that was called and
its arguments on `stderr`, asks for a report, and calls `abort()`. Its name comes from the caller:
every C function whose body reaches a `fail` node, directly or through the functions it calls,
takes the name as a first parameter `const char *mathri_fn` and passes it on; a program with a
`fail` node is printed as `NAME__n`, which takes the name, and `NAME`, which passes its own (the
public names pass theirs, `MathriEmit`). Functions that cannot fail are printed as before.
-/
module

public import Mathri.IR
public import Mathri.IR.IntervalN

@[expose] public section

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

/-- A natural number as C writes it best: in decimal when small (below 4096) and not a mask
`2^k - 1` of at least 8 bits, in hexadecimal without leading zeros otherwise. -/
def natLit (v : Nat) : String :=
  if v < 4096 && !(v ≥ 255 && (v + 1) &&& v == 0) then toString v
  else "0x" ++ String.ofList (Nat.toDigits 16 v)

/-- A word literal standing alone (an initializer, an argument): without suffix below `2^32`,
whose C type then converts to the word's without changing the value, and `UINT64_C` above. -/
def wordLit (n : Nat) (w : BitVec n) : Except String String := do
  wordC n
  return if w.toNat < 2 ^ 32 then natLit w.toNat else s!"UINT64_C({natLit w.toNat})"

/-- The hexadecimal fraction `.ddd` of the `width` digits of `f`, without trailing zeros (none for
zero). -/
def hexFrac (f width : Nat) : String :=
  let ds := ((hexDigits f width).toList.reverse.dropWhile (· == '0')).reverse
  if ds.isEmpty then "" else "." ++ String.ofList ds

/-- The C literal of a finite binary32 word: a hexadecimal float with the same value. -/
def f32Lit (w : Nat) : Except String String :=
  let s := (w >>> 31) % 2
  let e := (w >>> 23) % 256
  let f := w % 8388608
  let sign := if s = 1 then "-" else ""
  if w ≥ 2 ^ 32 then .error s!"word {w} is not 32 bits"
  else if e = 255 then .error s!"word 0x{hexDigits w 8} is not finite"
  else if e = 0 && f = 0 then .ok s!"{sign}0.0f"
  else if e = 0 then .ok s!"{sign}0x0{hexFrac (f * 2) 6}p-126f"
  else .ok s!"{sign}0x1{hexFrac (f * 2) 6}p{(e : Int) - 127}f"

/-- The C literal of a finite binary64 word: a hexadecimal double with the same value. -/
def f64Lit (w : Nat) : Except String String :=
  let s := (w >>> 63) % 2
  let e := (w >>> 52) % 2048
  let f := w % 2 ^ 52
  let sign := if s = 1 then "-" else ""
  if w ≥ 2 ^ 64 then .error s!"word {w} is not 64 bits"
  else if e = 2047 then .error s!"word 0x{hexDigits w 16} is not finite"
  else if e = 0 && f = 0 then .ok s!"{sign}0.0"
  else if e = 0 then .ok s!"{sign}0x0{hexFrac f 13}p-1022"
  else .ok s!"{sign}0x1{hexFrac f 13}p{(e : Int) - 1023}"

/-- A function or table of the file, printed once. -/
structure Fun where
  /-- The C name is `mathri_<name>`. -/
  name : String
  /-- `none` for a table, else how the function is to be inlined. -/
  hint : Option Inline := none
  /-- The `struct` of a tuple result (`struct mathri_<name>_r { … };`), or empty. -/
  struct_ : String := ""
  /-- The declarator with its type: `double mathri_f(double p0)`, `const uint64_t mathri_t[128]`. -/
  proto : String
  /-- What follows the declarator: ` {…}` for a function, ` = {…};` for a table. -/
  body : String
  /-- Whether its body has an FMA node (its calls included). -/
  fma : Bool := false
  /-- The functions and tables it names, each once. -/
  refs : Array String := #[]

/-- The attributes of a function, after `static` (the empty string for a table). -/
def Fun.attr (f : Fun) : String := match f.hint with
  | some .hot => "inline __attribute__((always_inline, unused)) "
  | some .cold => "__attribute__((noinline, cold, unused)) "
  | some .dontCare => "__attribute__((unused)) "
  | none => "__attribute__((unused)) "

/-- Its definition, `static` (a table of a function of the FMA-free variant only goes unread where
the FMA one is chosen: `unused`). -/
def Fun.text (f : Fun) : String := f.struct_ ++ s!"static {f.attr}{f.proto}{f.body}"

/-- The functions of a file printed so far, each after those it names. -/
abbrev Funs := Array Fun

/-- The printer's state: the next fresh name, and what it printed so far. -/
structure St where
  n : Nat := 0
  /-- The variables read by the code printed so far. -/
  used : Std.HashSet String := {}
  /-- The functions and tables printed so far, for the whole file. -/
  funs : Funs := #[]
  /-- The functions and tables the function being printed names, each once. -/
  refs : Array String := #[]
  /-- The vector printer's constants of the function, by vector type: the scalar literals. -/
  vk : Array (String × Array String) := #[]
  /-- The vector printer's bounds on its named words: the value is below `2 ^ b`. -/
  bnd : Std.HashMap String Nat := {}
  /-- The largest values of the named words (`maxBy`). -/
  vmax : Std.HashMap String Nat := {}
  /-- The vector printer's masks of 64-bit lanes (`mv_mdxL`), by name or expression; every other
  mask is of 32-bit lanes (`mv_mxL`). -/
  md : Std.HashSet String := {}
  /-- The scalar printer's pool of binary32 constants of the function: their literals (`f32K`). -/
  sk : Array String := #[]
  /-- The scalar printer's pool of binary64 constants of the function: their literals (`f64K`). -/
  dk : Array String := #[]

abbrev M := StateT St (Except String)

def fresh : M String := do
  let st ← get
  set { st with n := st.n + 1 }
  return s!"v{st.n}"

/-- Record that the function being printed names the function or table `name` of `funs`. -/
def noteRef (name : String) : M Unit :=
  modify fun st => if st.refs.contains name then st else { st with refs := st.refs.push name }

/-- Add the function `f` to the file, or check that the one of its name is the same. -/
def addFun (f : Fun) : M Unit := do
  match (← get).funs.find? (·.name == f.name) with
  | some g => if g.text != f.text then throw s!"two functions named '{f.name}'"
  | none => modify fun st => { st with funs := st.funs.push f }

/-- The width of the entries of a table of `n`-bit words `ws`: the narrowest of 8, 16 (when
`small`), 32 and `n` bits that holds them all. -/
def tabWidth (n : Nat) (ws : List Nat) (small : Bool) : Nat :=
  let m := ws.foldl max 0
  if small && m < 2 ^ 8 then 8 else if small && m < 2 ^ 16 then 16 else if m < 2 ^ 32 then min 32 n else n

/-- The initializer of a table: every entry in decimal when all are below 4096, in hexadecimal
otherwise; the trailing zeros left out (C fills them in), and a run of at least 16 leading ones
too, the first entry after it designated (`[k] = …`); lines of at most 100 columns. -/
def tabInit (ws : List Nat) : String := Id.run do
  let ws := (ws.reverse.dropWhile (· == 0)).reverse
  if ws.isEmpty then return "{0}"
  let z := (ws.takeWhile (· == 0)).length
  let (z, ws) := if z ≥ 16 then (z, ws.drop z) else (0, ws)
  let dec := ws.all (· < 4096)
  let lits := ws.map fun v => if dec || v = 0 then toString v else "0x" ++ String.ofList (Nat.toDigits 16 v)
  let lits := match lits with
    | x :: xs => if z = 0 then x :: xs else s!"[{z}] = {x}" :: xs
    | [] => []
  let mut lines : Array String := #[]
  let mut cur := " "
  for x in lits do
    if cur.length + x.length + 2 > 100 then
      lines := lines.push cur
      cur := " "
    cur := cur ++ " " ++ x ++ ","
  lines := lines.push cur
  return "{\n" ++ "\n".intercalate lines.toList ++ "\n}"

/-- The C name of the `static const` table of `len` entries `ws` of `w` bits, printed once in the
file: a `funs` entry, so that it comes before the first function that reads it, and with every
program that does (`MathriEmit.calls`, through `Fun.refs`). Its name `tab_<h>` comes from a hash of
its contents, so that it does not change when other tables come or go. -/
def table (w len : Nat) (ws : List Nat) : M String := do
  -- the initializer once: comparing whole texts, each rebuilt from `ws`, was quadratic
  let init := tabInit ws
  let body := s!" = {init};\n"
  let proto (n : String) := s!"const uint{w}_t mathri_{n}[{len}]"
  let tab (n : String) : Fun := { name := n, proto := proto n, body }
  let st ← get
  if let some f := st.funs.find? fun f =>
      f.hint.isNone && f.body == body && f.proto == proto f.name && f.struct_.isEmpty then
    noteRef f.name
    return s!"mathri_{f.name}"
  let h := hash s!"{w} {len} {init}"
  let hex := String.ofList (Nat.toDigits 16 (h.toNat % 2 ^ 32 + 2 ^ 32)) |>.drop 1
  -- a clash of two hashes (not seen) gets a suffix
  let taken (n : String) := st.funs.any (·.name == n)
  let n := (List.range 100).map (fun k => if k = 0 then s!"tab_{hex}" else s!"tab_{hex}_{k}")
    |>.find? (!taken ·) |>.getD s!"tab_{hex}_x"
  set { st with funs := st.funs.push (tab n) }
  noteRef n
  return s!"mathri_{n}"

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

/-- Whether a binary64 constant costs one instruction where it is written: `0` (AArch64 `movi`), or
a value of AArch64 `fmov`'s immediates `±(16 + m)/16 · 2^e`, `0 ≤ m < 16`, `-3 ≤ e ≤ 4`. Any other
is built in a general register (up to four `mov`/`movk`) and moved over, so the printer reads it from
the function's pool instead (`f64K`). -/
def f64Cheap (w : Nat) : Bool :=
  let e := (w >>> 52) % 2048
  w == 0 || (w % 2 ^ 48 == 0 && 1020 ≤ e && e ≤ 1027)

/-- A binary64 constant: its literal where that is cheap (`f64Cheap`), and otherwise an entry of
the function's pool, `kd<i>`, which holds the same literal (see `skPool`). -/
def f64K (w : Nat) : M String := do
  let x ← liftM (m := Except String) (f64Lit w)
  if f64Cheap w then return x
  let st ← get
  let i := (st.dk.findIdx? (· == x)).getD st.dk.size
  if i == st.dk.size then set { st with dk := st.dk.push x }
  return s!"kd{i}"

/-- Whether the C lines `body` name `n` (as a whole identifier). A constant goes into the pool when
it is printed, and the printer may drop what it printed: the components of a `let` or an `unpack`
of a tuple that the body does not read. Their entries stay in the array, but get no local. -/
def mentions (body : Array String) (n : String) : Bool :=
  let idc (c : Char) : Bool := c.isAlphanum || c == '_'
  body.any fun l =>
    let ps := l.splitOn n
    (List.range (ps.length - 1)).any fun i =>
      let a := ps.getD i ""
      let b := ps.getD (i + 1) ""
      (a.isEmpty || !idc (a.back)) && (b.isEmpty || !idc (b.front))

/-- The declarations of a function's pools of binary32 and binary64 constants: `static const` arrays read
through a pointer the compiler cannot see through (an empty `asm` produces it), so that a constant
costs one load rather than a sequence of moves through a general register. Every entry is read
into its local `kf<i>` (`kd<i>`) on entry: loads that run on every path leave the compiler free to compute
both arms of a conditional and select, which a load through the pointer in one arm would not. -/
def skPool (sk : Array String) (dk : Array String := #[]) (body : Array String) : Array String :=
  (if sk.isEmpty then #[] else
    #[s!"static const float k_f32_tab[{sk.size}] = \{{", ".intercalate sk.toList}};",
      "const float *k_f32 = k_f32_tab;", "__asm__(\"\" : \"+r\"(k_f32));"] ++
      ((List.range sk.size).filter (fun i => mentions body s!"kf{i}")).toArray.map
        fun i => s!"const float kf{i} = k_f32[{i}];") ++
  (if dk.isEmpty then #[] else
    #[s!"static const double k_f64_tab[{dk.size}] = \{{", ".intercalate dk.toList}};",
      "const double *k_f64 = k_f64_tab;", "__asm__(\"\" : \"+r\"(k_f64));"] ++
      ((List.range dk.size).filter (fun i => mentions body s!"kd{i}")).toArray.map
        fun i => s!"const double kd{i} = k_f64[{i}];")

/-! ## Printed expressions

The printer writes an operator's operands without parentheses where C parses them the same
(`bare`), except that a bitwise operator (`&`, `|`, `^`, `<<`, `>>`) meets no other one without them,
and it writes a word literal without suffix where C's conversions give the word its value
(`CE.typed`). -/

/-- A printed C expression. -/
structure CE where
  /-- Its text. -/
  s : String
  /-- The infix operator at its top (`?:` for a choice), or `""`: a name, a literal, a call, an
  index, a cast or a negation. -/
  op : String := ""
  /-- Whether its C type is its IR type's. Floats and bools always are. A word expression that is
  not has the word's value exactly, nonnegative, in a C type of 32 bits after the integer promotions
  (`int` is 32 bits): a literal below `2^32` without suffix (`lit`), an entry of a table of narrower
  words, a 32-bit word as a 64-bit one (`zext` prints nothing), or `&`, `|`, `^`, `>>` by less than
  32, or a choice, of such. The operations that could leave that type (`+`, `-`, `*`, `<<`) give an
  operand its type first (`typedAs`). -/
  typed : Bool := true
  /-- The value of a word literal printed without suffix. -/
  lit : Option Nat := none

/-- The binding strength of an infix operator: C's precedence, higher binds tighter. -/
def prec : String → Nat
  | "*" | "/" => 13
  | "+" | "-" => 12
  | "<<" | ">>" => 11
  | "<" => 10
  | "==" => 9
  | "&" => 8
  | "^" => 7
  | "|" => 6
  | "?:" => 3
  | _ => 16

def isBit (o : String) : Bool := o == "&" || o == "|" || o == "^" || o == "<<" || o == ">>"

/-- Whether the operand `x` of the infix `o` (its right one if `right`) goes without parentheses: C
parses it the same, a bitwise operator meets only itself (chains of `&`, `|`, `^`), and a right
operand of the same operator only where `assoc` says the regrouping keeps the value. A negation on
the right keeps them (`a - (-b)`). -/
def bare (o : String) (right assoc : Bool) (x : CE) : Bool :=
  if x.op.isEmpty then !(right && x.s.startsWith "-")
  else if x.op == "?:" then false
  else if isBit o || isBit x.op then x.op == o && (o == "&" || o == "|" || o == "^")
  else if right then prec x.op > prec o || (x.op == o && assoc)
  else prec x.op ≥ prec o

def paren (o : String) (right assoc : Bool) (x : CE) : String :=
  if bare o right assoc x then x.s else s!"({x.s})"

/-- `x` as the operand of a cast or a negation. -/
def unary (x : CE) : String := if x.op.isEmpty && !x.s.startsWith "-" then x.s else s!"({x.s})"

/-- `a o b`. -/
def binE (o : String) (a b : CE) (assoc : Bool := false) (typed : Bool := true) : CE :=
  { s := s!"{paren o false false a} {o} {paren o true assoc b}", op := o, typed }

/-- A word literal: without suffix below `2^32` (see `CE.typed`). -/
def wordCE (n : Nat) (w : BitVec n) : Except String CE := do
  wordC n
  let v := w.toNat
  if v < 2 ^ 32 then return { s := natLit v, typed := false, lit := some v }
  return { s := s!"UINT64_C({natLit v})" }

/-- `x` in the C type of the `n`-bit word: a literal gets its suffix, anything else a cast. -/
def typedAs (n : Nat) (x : CE) : CE :=
  if x.typed then x else match x.lit with
  | some v => { s := if n = 64 then s!"UINT64_C({natLit v})" else s!"{natLit v}u" }
  | none => { s := s!"(uint{n}_t){unary x}" }

/-- `+`, `-`, `*` on words of `n` bits: one operand at least in the word's type, so that the
operation is the word's, modulo `2^n`. A right operand `b` of the same operator regroups
(`a + (b + c)` as `a + b + c`) only when `a` has the word's type, as the regrouped `a + b` then does. -/
def iarith (n : Nat) (o : String) (assoc : Bool) (a b : CE) : M CE := do
  liftM (m := Except String) (wordC n)
  let a := if a.typed || b.typed then a else typedAs n a
  return binE o a b (assoc := assoc && a.typed)

/-- `&`, `|`, `^`, `<` on words of `n` bits: exact on any nonnegative values. -/
def ibit (n : Nat) (o : String) (a b : CE) : M CE := do
  liftM (m := Except String) (wordC n)
  return binE o a b (typed := o == "<" || o == "==" || a.typed || b.typed)

/-- A shift of a word of `n` bits by a constant: of the word's type, except a right shift by less
than 32 of a value of 32 bits, which is exact in any type. -/
def shift (n : Nat) (o : String) (a : CE) (k : Nat) : M CE := do
  liftM (m := Except String) (wordC n)
  if k ≥ n then throw s!"shift by {k} of a {n}-bit word"
  if o == ">>" && k < 32 && !a.typed then return binE o a { s := toString k } (typed := false)
  return binE o (typedAs n a) { s := toString k }

/-- The bit length of a natural number. -/
def bitLen (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- A bound on a word: its value is below `2 ^ b` (on every lane), from the operations (the names
`nm x` of `ns` by the bounds recorded for them, `St.bnd`), at most the width. The vector printer
chooses cheaper operations by it (`mulw`). -/
partial def boundBy {α : Type} (nm : α → String) {Γ : List Ty} {t : Ty} :
    Exp Γ t → List (List α) → M Nat
  | .var i, ns => do
    let w := match t with | .bv n => n | _ => 64
    match ns.getD (Var.idx i) [] with
    | [v] => return min w (((← get).bnd.get? (nm v)).getD w)
    | _ => return w
  | @Exp.word _ n w, _ => return min n (bitLen w.toNat)
  | @Exp.and _ n a b, ns => return min n (min (← boundBy nm a ns) (← boundBy nm b ns))
  | @Exp.or _ n a b, ns => return min n (max (← boundBy nm a ns) (← boundBy nm b ns))
  | @Exp.xor _ n a b, ns => return min n (max (← boundBy nm a ns) (← boundBy nm b ns))
  | @Exp.iadd _ n a b, ns => return min n (max (← boundBy nm a ns) (← boundBy nm b ns) + 1)
  | @Exp.imul _ n a b, ns => return min n ((← boundBy nm a ns) + (← boundBy nm b ns))
  | @Exp.shl _ n a k, ns => return min n ((← boundBy nm a ns) + k)
  | @Exp.shr _ n a k, ns => return min n ((← boundBy nm a ns) - k)
  | @Exp.shrv _ n a _, ns => return min n (← boundBy nm a ns)
  | .zext a, ns => return min 32 (← boundBy nm a ns)
  | .trunc a, ns => return min 32 (← boundBy nm a ns)
  | @Exp.table _ n ws _, _ => return min n (ws.foldl (fun m w => max m (bitLen w.toNat)) 0)
  | @Exp.ite _ _ _ a b, ns => return max (← boundBy nm a ns) (← boundBy nm b ns)
  | _, _ => return match t with | .bv n => n | _ => 64

/-- Record a bound for a named word. -/
def noteBound (v : String) (b : Nat) : M Unit :=
  modify fun st => { st with bnd := st.bnd.insert v b }

/-- The value of a constant word. -/
def wordVal? {Γ : List Ty} {t : Ty} : Exp Γ t → Option Nat
  | .word w => some w.toNat
  | _ => none

/-- The largest value a word takes (on every lane), from the operations (the names `nm x` of `ns`
by the values recorded for them, `St.vmax`), at most `2^n - 1`. A shift by a word below the width
needs no mask. -/
partial def maxBy {α : Type} (nm : α → String) {Γ : List Ty} {t : Ty} :
    Exp Γ t → List (List α) → M Nat
  | .var i, ns => do
    let top := match t with | .bv n => 2 ^ n - 1 | _ => 0
    match ns.getD (Var.idx i) [] with
    | [v] => return min top (((← get).vmax.get? (nm v)).getD top)
    | _ => return top
  | .word w, _ => return w.toNat
  | .and a b, ns => return min (← maxBy nm a ns) (← maxBy nm b ns)
  | .or a b, ns | .xor a b, ns => return 2 ^ bitLen (max (← maxBy nm a ns) (← maxBy nm b ns)) - 1
  | @Exp.iadd _ n a b, ns => return min (2 ^ n - 1) ((← maxBy nm a ns) + (← maxBy nm b ns))
  | @Exp.isub _ n a b, ns => do
    -- `c - b` with `b ≤ c` does not wrap
    match wordVal? a with
    | some c => return if (← maxBy nm b ns) ≤ c then c else 2 ^ n - 1
    | none => return 2 ^ n - 1
  | @Exp.imul _ n a b, ns => return min (2 ^ n - 1) ((← maxBy nm a ns) * (← maxBy nm b ns))
  | @Exp.shl _ n a k, ns => return min (2 ^ n - 1) ((← maxBy nm a ns) * 2 ^ k)
  | .shr a k, ns => return (← maxBy nm a ns) / 2 ^ k
  | .shrv a _, ns => maxBy nm a ns
  | .zext a, ns => maxBy nm a ns
  | .trunc a, ns => return min (2 ^ 32 - 1) (← maxBy nm a ns)
  | .table ws _, _ => return ws.foldl (fun m w => max m w.toNat) 0
  | .ite _ a b, ns => return max (← maxBy nm a ns) (← maxBy nm b ns)
  | _, _ => return match t with | .bv n => 2 ^ n - 1 | _ => 0

/-- Record the largest value of a named word. -/
def noteMax (v : String) (m : Nat) : M Unit :=
  modify fun st => { st with vmax := st.vmax.insert v m }

/-- A shift of a word of `n` bits by the word `k`, modulo `n`: `k` goes unmasked when its largest
value `m` (`maxBy`) is below `n`. -/
def shiftV (n : Nat) (o : String) (a k : CE) (m : Nat) : M CE := do
  liftM (m := Except String) (wordC n)
  if n &&& (n - 1) ≠ 0 then throw s!"variable shift of a {n}-bit word"
  let k := if m < n then k else binE "&" k { s := toString (n - 1), typed := false, lit := some (n - 1) } (typed := k.typed)
  return binE o (typedAs n a) k

def indent (xs : Array String) : Array String := xs.map ("  " ++ ·)

/-- Whether the variable `n` (de Bruijn) occurs in the expression. -/
def uses {Γ : List Ty} {t : Ty} : Exp Γ t → Nat → Bool
  | .var i, n => Var.idx i == n
  | .f32 _, _ | .word _, _ | .f64 _, _ => false
  | .add a b, n | .sub a b, n | .mul a b, n | .div a b, n | .xor a b, n | .and a b, n | .or a b, n
  | .iadd a b, n | .isub a b, n | .imul a b, n | .shlv a b, n | .shrv a b, n | .ult a b, n
  | .eq a b, n | .lt a b, n | .lt64 a b, n | .add64 a b, n | .sub64 a b, n | .mul64 a b, n
  | .div64 a b, n => uses a n || uses b n
  | .fma a b c, n | .fma64 a b c, n | .ite a b c, n => uses a n || uses b n || uses c n
  | .neg a, n | .abs a, n | .bits a, n | .ofBits a, n | .shl a _, n | .shr a _, n | .zext a, n
  | .trunc a, n | .table _ a, n | .cvt a, n | .ext a, n | .rnd a, n | .bits64 a, n
  | .ofBits64 a, n | .cvt64 a, n | .neg64 a, n | .sqrt a, n | .sqrt64 a, n
  | .opq64 a, n => uses a n
  | .flag _ a e, n => uses a n || uses e n
  | .let_ e body, n => uses e n || uses body (n + 1)
  | .tnil, _ => false
  | .tcons a b, n => uses a n || uses b n
  | @Exp.unpack _ ts _ e body, n => uses e n || uses body (n + ts.length)
  | .call _ _ _ args, n => uses args n
  | .fail args, n => uses args n

/-- The one C expression of a scalar. -/
def one {α : Type} (v : List α) : M α :=
  match v with
  | [x] => return x
  | _ => throw "a tuple where a scalar is expected"

def tyM (t : Ty) : M String := liftM (m := Except String) (tyC t)

/-- A C expression that is a name or a member of one: copying it costs nothing. -/
def isAtom (x : String) : Bool := !x.isEmpty && x.all fun c => c.isAlphanum || c == '_' || c == '.'

/-- Split the components `xs` of a tuple of types `ts` into one list per component. -/
def split {α : Type} : List Ty → List α → List (List α)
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

/-- `fin` for printed expressions. -/
def finE (m : Mode) : Array String × List CE → M (Array String × List CE)
  | (s, r) => do
    if m.isSome && !r.isEmpty then return (s.push (← ret m (r.map (·.s))), []) else return (s, r)

/-- Print the function `name`, whose body `print` prints, once for the file (a `static` C function, a `struct`
for a tuple result), and give its C name and whether it returns a tuple. `fma`: whether the body
has an FMA node. -/
def funDef (ps : List Ty) (t : Ty) (name : String) (hint : Inline) (fails fma : Bool)
    (print : Mode → List (List String) → M (Array String × List String)) : M (String × Bool) := do
  if name.isEmpty || !name.all (fun c => c.isAlphanum || c == '_') then
    throw s!"function name '{name}' is not a C identifier"
  -- the printer adds the prefix
  if name.startsWith "mathri_" then throw s!"function name '{name}': the printer adds mathri_ itself"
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
  let mut struct_ := ""
  if isTup then
    let mut fields := #[]
    for (ty, j) in t.leaves.zip (List.range t.leaves.length) do fields := fields.push s!"{← tyM ty} r{j};"
    struct_ := s!"struct {cname}_r \{ {" ".intercalate fields.toList} };\n"
  let ps' := if params.isEmpty then "void" else ", ".intercalate params.toList
  let body' := #["MATHRI_FP_EXCEPT"] ++ skPool st'.sk st'.dk lines ++ voids ++ lines
  addFun { name, hint, struct_, proto := s!"{rty} {cname}({ps'})",
           body := " {\n" ++ "\n".intercalate (indent body').toList ++ "\n}\n", fma, refs := st'.refs }
  noteRef name
  return (cname, isTup)

/-- An expression: the statements to run first, and the C expressions of its scalar components
(one for a scalar). In tail position (`mode ≠ none`) the statements end in `return` and no
expression is left. The context's names are all of their IR types (`CE.typed`). -/
def exprE (mode : Mode) {Γ : List Ty} {t : Ty} : Exp Γ t → List (List CE) → M (Array String × List CE)
  | .var i, ns => do
    let vs := ns.getD (Var.idx i) []
    modify fun st => { st with used := vs.foldl (·.insert ·.s) st.used }
    return (#[], vs)
  | .f32 w, _ => return (#[], [{ s := ← f32K w }])
  | @Exp.word _ n w, _ => return (#[], [← liftM (m := Except String) (wordCE n w)])
  | .f64 w, _ => return (#[], [{ s := ← f64K w }])
  | .add a b, ns | .add64 a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [binE "+" a b])
  | .sub a b, ns | .sub64 a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [binE "-" a b])
  | .mul a b, ns | .mul64 a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [binE "*" a b])
  | .div a b, ns | .div64 a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [binE "/" a b])
  | .lt a b, ns | .lt64 a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [binE "<" a b])
  | .fma a b c, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    let (s3, c) ← exprE none c ns
    let c ← one c
    return (s1 ++ s2 ++ s3, [{ s := s!"__builtin_fmaf({a.s}, {b.s}, {c.s})" }])
  | .fma64 a b c, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    let (s3, c) ← exprE none c ns
    let c ← one c
    return (s1 ++ s2 ++ s3, [{ s := s!"__builtin_fma({a.s}, {b.s}, {c.s})" }])
  | .neg a, ns | .neg64 a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"-{unary a}" }])
  | .abs a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_float(mathri_bits({a.s}) & 0x7fffffff)" }])
  | .bits a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_bits({a.s})" }])
  | .ofBits a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_float({a.s})" }])
  | .bits64 a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_bits64({a.s})" }])
  | .ofBits64 a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_double({a.s})" }])
  | .sqrt a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_sqrtf({a.s})" }])
  | .sqrt64 a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_sqrt({a.s})" }])
  | .opq64 a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_opq64({a.s})" }])
  | @Exp.flag _ s _ k a e, ns => do
    let suf ← match s with
      | .f32 => pure "f"
      | .f64 => pure "d"
      | _ => throw "flag: an argument that is not a float"
    let name := match k with
      | .invalid => "invalid" | .divByZero => "divbyzero" | .overflow => "overflow"
      | .underflow => "underflow"
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, r) ← finE mode (← exprE mode e ns)
    return (s1 ++ #[s!"mathri_flag_{name}_{suf}({a.s});"] ++ s2, r)
  | .ext a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"(double){unary a}" }])
  | .rnd a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"(float){unary a}" }])
  | .cvt a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"(float)mathri_i64({a.s})" }])
  | .cvt64 a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"(double)mathri_i64({a.s})" }])
  | @Exp.xor _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← ibit n "^" a b])
  | @Exp.and _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← ibit n "&" a b])
  | @Exp.or _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← ibit n "|" a b])
  | @Exp.ult _ n (.xor x y) (.word w), ns =>
    if w.toNat == 1 then do
      -- `(x ^ y) < 1` (as straight-line programs test equality) is `x == y`
      let (s1, x) ← exprE none x ns
      let x ← one x
      let (s2, y) ← exprE none y ns
      let y ← one y
      return (s1 ++ s2, [← ibit n "==" x y])
    else do
      let (s1, x) ← exprE none x ns
      let x ← one x
      let (s2, y) ← exprE none y ns
      let y ← one y
      return (s1 ++ s2, [← ibit n "<" (← ibit n "^" x y) (← liftM (m := Except String) (wordCE n w))])
  | @Exp.ult _ n a b, ns => do
    -- `a < 1` is the zero test `a == 0`
    let zero := match b with | .word w => w.toNat == 1 | _ => false
    let (s1, a) ← exprE none a ns
    let a ← one a
    if zero then return (s1, [← ibit n "==" a { s := "0" }])
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← ibit n "<" a b])
  | @Exp.eq _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← ibit n "==" a b])
  | @Exp.iadd _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← iarith n "+" true a b])
  | @Exp.isub _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← iarith n "-" false a b])
  | @Exp.imul _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← iarith n "*" true a b])
  | @Exp.shl _ n a k, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [← shift n "<<" a k])
  | @Exp.shr _ n a k, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [← shift n ">>" a k])
  | @Exp.shlv _ n a k, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, k') ← exprE none k ns
    return (s1 ++ s2, [← shiftV n "<<" a (← one k') (← maxBy (·.s) k ns)])
  | @Exp.shrv _ n a k, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, k') ← exprE none k ns
    return (s1 ++ s2, [← shiftV n ">>" a (← one k') (← maxBy (·.s) k ns)])
  | .zext a, ns => do
    -- the 32-bit word's value, in its own type (`CE.typed`)
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ a with typed := false }])
  | .trunc a, ns => do
    -- a value below `2^32` is its own low word
    let (s1, a) ← exprE none a ns
    let a ← one a
    if !a.typed then return (s1, [a])
    return (s1, [{ s := s!"(uint32_t){unary a}" }])
  | @Exp.table _ n ws i, ns => do
    let len := ws.length
    if len = 0 ∨ len &&& (len - 1) ≠ 0 then
      throw s!"table of {len} entries: the length must be a power of two"
    liftM (m := Except String) (wordC n)
    -- entries in the narrowest type that holds them: then of a type below the word's (`CE.typed`)
    let vs := ws.map (·.toNat)
    let w := tabWidth n vs true
    -- no mask where the index is below the length (`maxBy`)
    if (← maxBy (·.s) i ns) < len then
      let (s1, i) ← exprE none i ns
      let i ← one i
      let v ← table w len vs
      return (s1, [{ s := s!"{v}[{i.s}]", typed := w = n }])
    -- the mask keeps less than 32 bits, so a 64-bit word's low word goes without its cast
    let (s1, i) ← match i with
      | .trunc a => exprE none a ns
      | i => exprE none i ns
    let i ← one i
    let v ← table w len vs
    return (s1, [{ s := s!"{v}[{paren "&" false false i} & {natLit (len - 1)}]", typed := w = n }])
  | @Exp.ite _ t c a b, ns => do
    let (s1, c) ← exprE none c ns
    let c ← one c
    if mode.isSome then
      let (ta, _) ← finE mode (← exprE mode a ns)
      let (tb, _) ← finE mode (← exprE mode b ns)
      return (s1 ++ #[s!"if ({c.s}) \{"] ++ indent ta ++ #["} else {"] ++ indent tb ++ #["}"], [])
    let (s2, a) ← exprE none a ns
    let (s3, b) ← exprE none b ns
    if let ([a1], [b1]) := (a, b) then
      if s2.isEmpty && s3.isEmpty && !a1.s.contains ' ' && !b1.s.contains ' ' then
        let c' := if c.op == "?:" then s!"({c.s})" else c.s
        return (s1, [{ s := s!"{c'} ? {a1.s} : {b1.s}", op := "?:", typed := a1.typed || b1.typed }])
    -- arms with statements, or a tuple: run only the arm taken, assigning a local per component
    let vs ← t.leaves.mapM fun _ => fresh
    let mut decls := #[]
    for (ty, v) in t.leaves.zip vs do decls := decls.push s!"{← tyM ty} {v};"
    let asg (xs : List CE) : Array String := ((vs.zip xs).map fun (v, x) => s!"{v} = {x.s};").toArray
    return (s1 ++ decls ++ #[s!"if ({c.s}) \{"] ++ indent (s2 ++ asg a) ++ #["} else {"] ++
      indent (s3 ++ asg b) ++ #["}"], vs.map ({ s := · }))
  | @Exp.let_ _ s _ e body, ns => do
    -- A binding the body does not read is dropped below, once the body is printed: testing first
    -- with `uses` costs a walk of the body at every `let`, quadratic in a long program.
    let vs ← s.leaves.mapM fun _ => fresh
    if let (.bv _, [v]) := (s, vs) then noteMax v (← maxBy (·.s) e ns)
    let (s2, r) ← finE mode (← exprE mode body (vs.map ({ s := · }) :: ns))
    let used := (← get).used
    if !vs.any used.contains then return (s2, r)
    let (s1, es) ← exprE none e ns
    let mut decls := #[]
    for (ty, v, x) in s.leaves.zip (vs.zip es) do
      if used.contains v then decls := decls.push s!"const {← tyM ty} {v} = {x.s};"
    return (s1 ++ decls ++ s2, r)
  | @Exp.unpack _ ts _ e body, ns => do
    if !(List.range ts.length).any (uses body) then
      return ← finE mode (← exprE mode body
        ((split ts ((Ty.leavesL ts).map fun _ => ({ s := "?" } : CE))).reverse ++ ns))
    let (s1, es) ← exprE none e ns
    -- a component that is not a name of its type gets one, so that it is computed once
    let mut xs : Array CE := #[]
    let mut fresh_ := #[]
    for (ty, x) in (Ty.leavesL ts).zip es do
      if isAtom x.s && x.typed && x.lit.isNone then xs := xs.push x
      else
        let v ← fresh
        xs := xs.push { s := v }
        fresh_ := fresh_.push (ty, v, x)
    let (s2, r) ← finE mode (← exprE mode body ((split ts xs.toList).reverse ++ ns))
    let used := (← get).used
    let mut decls := #[]
    for (ty, v, x) in fresh_ do
      if used.contains v then decls := decls.push s!"const {← tyM ty} {v} = {x.s};"
    return (s1 ++ decls ++ s2, r)
  | .tnil, _ => if mode.isSome then throw "a function returning no value" else return (#[], [])
  | .tcons a b, ns => do
    let (s1, a) ← exprE none a ns
    let (s2, b) ← exprE none b ns
    return (s1 ++ s2, a ++ b)
  | @Exp.call _ ps t name hint body args, ns => do
    let (s1, xs0) ← exprE none args ns
    let fails := body.hasFail
    let (cname, isTup) ← funDef ps t name hint fails body.hasFma (fun m ns' => do
      let (st, r) ← exprE m body (ns'.map (·.map ({ s := · })))
      return (st, r.map (·.s)))
    let rty ← if isTup then pure s!"struct {cname}_r" else tyM t
    -- the call (a function that can fail is given the name of the public function)
    let v ← fresh
    let c := s!"{cname}({", ".intercalate ((if fails then ["mathri_fn"] else []) ++ xs0.map (·.s))})"
    let (stmts, r) := if isTup then
        (s1.push s!"const {rty} {v} = {c};", (List.range t.leaves.length).map (s!"{v}.r{·}"))
      else (s1.push s!"const {rty} {v} = {c};", [v])
    if mode.isSome then return (stmts.push (← ret mode r), [])
    return (stmts, r.map ({ s := · }))
  | @Exp.fail _ ps t args, ns => do
    let (s1, xs) ← exprE none args ns
    for ty in Ty.leavesL ps do
      if !(ty matches .f32 || ty matches .f64) then throw "fail: an argument that is not a float"
    -- a value of each component after the call, which does not return
    let zs ← t.leaves.mapM fun ty => match ty with
      | .f32 => pure ({ s := "0.0f" } : CE)
      | .f64 => pure { s := "0.0" }
      | .bool => pure { s := "0" }
      | .bv n => liftM (m := Except String) (wordCE n 0)
      | .tup _ => throw "fail: a nested tuple"
    let c := s!"mathri_fail(mathri_fn, {xs.length}{String.join (xs.map (", (double)" ++ unary ·))});"
    if mode.isSome then return (s1.push c, [])
    return (s1.push c, zs)

/-- `exprE` on a context of names. -/
def expr (mode : Mode) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ns : List (List String)) :
    M (Array String × List String) := do
  let (st, r) ← exprE mode e (ns.map (·.map ({ s := · })))
  return (st, r.map (·.s))

/-- An expression in tail position: statements ending in `return` (`m`: of a scalar, or of a tuple
as `struct S`). -/
def tail {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ns : List (List String)) (m : Mode := some "") :
    M (Array String) := do
  return (← fin m (← expr m e ns)).1

/-- `MATHRI_FMA`: whether the target has FMA in hardware, for `mathri.h` (which `internal.h` includes). -/
def fmaMacro : String := "#if (defined(__FMA__) || defined(__ARM_FEATURE_FMA)) && !defined(MATHRI_NO_FMA)
#define MATHRI_FMA 1
#else
#define MATHRI_FMA 0
#endif
"

/-- `MATHRI_IMPLS`: whether the programs are visible (`mathri_impl_…`) and enumerated
(`mathri_impls`, `mathri_exports`), for the tests; for `mathri.h`. -/
def implsMacro : String := "#ifndef MATHRI_IMPLS
#define MATHRI_IMPLS 0
#endif
"

/-- `MATHRI_HIDDEN`: external but hidden from a shared library, for the tables and the functions
several files call (`c/tables.h`). -/
def hiddenMacro : String := "#if defined(__ELF__) || defined(__APPLE__)
#define MATHRI_HIDDEN __attribute__((visibility(\"hidden\")))
#else
#define MATHRI_HIDDEN
#endif
"

/-- `mathri_fail`, declared in the prelude, defined once (`c/shared/fail.c`): the report of a
program that cannot decide its result (`fail`). It aborts rather than exits: no `atexit` handler
runs after a failure inside the library, and a debugger or a core dump gets the caller's stack. -/
def failDef : String := "#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>

MATHRI_HIDDEN void mathri_fail(const char *fn, int n, ...) {
  va_list ap;
  va_start(ap, n);
  fprintf(stderr, \"mathri: %s(\", fn);
  for (int i = 0; i < n; i++) fprintf(stderr, i ? \", %a\" : \"%a\", va_arg(ap, double));
  va_end(ap);
  fprintf(stderr, \") cannot be rounded correctly: an input harder to round than its proof allows.\\n\"
    \"Please report it to mathri@mearie.org.\\n\");
  abort();
}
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
/* MATHRI_FMA and MATHRI_IMPLS: mathri.h (Mathri.Emit.fmaMacro, implsMacro). */
/* The programs: static, called only by the public names, unless the tests ask for them. A program
   that another runs outside round-to-nearest (MATHRI_RM_ALT) is hidden instead: MATHRI_IMPL_ALT. */
#if MATHRI_IMPLS
#define MATHRI_IMPL __attribute__((noinline))
#define MATHRI_IMPL_ALT __attribute__((noinline))
#else
#define MATHRI_IMPL static __attribute__((noinline, unused))
#define MATHRI_IMPL_ALT MATHRI_HIDDEN __attribute__((noinline))
#endif
/* A scalar program raises the exception flags of the operations on its path only (C's Annex F).
   clang's default, -ffp-exception-behavior=ignore, lets it run the operations of a branch not
   taken (a division whose divisor is zero there raises divide-by-zero); MATHRI_FP_EXCEPT, first in
   every scalar function, forbids it. GCC's default, -ftrapping-math, does already. The SPMD
   versions leave their flags unspecified. */
#if defined(__clang__)
#define MATHRI_FP_EXCEPT _Pragma(\"clang fp exceptions(maytrap)\")
#else
#define MATHRI_FP_EXCEPT
#endif
#if defined(__FAST_MATH__)
#error \"mathri: -ffast-math invalidates the proofs\"
#endif
#if INT_MAX != 0x7fffffff
#error \"mathri: int must be 32 bits\"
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
/* The exception flags (FPSR). */
typedef uint64_t mathri_fl_t;
static inline mathri_fl_t mathri_fl_get(void) {
  uint64_t s;
  __asm__ volatile(\"mrs %0, fpsr\" : \"=r\"(s));
  return s;
}
static inline void mathri_fl_set(mathri_fl_t s) {
  __asm__ volatile(\"msr fpsr, %0\" : : \"r\"(s) : \"memory\");
}
/* The directed mode of a saved FPCR: 1 down, 2 up, 3 toward zero (RMode 2, 1, 3). */
static inline int mathri_rm_dir(mathri_rm_t c) {
  int r = (int)(c >> 22) & 3;
  return r == 1 ? 2 : r == 2 ? 1 : r;
}
#elif defined(__x86_64__) || defined(__i386__)
/* Reading MXCSR costs about 4.7 ns per call in throughput on Zen 5; one addition tells the mode
   instead: {1, -1} + {1.5*2^-24, -1.5*2^-24} is {1+u, -(1+u)} (u = 2^-23) in round-to-nearest
   only (RU {1+u, -1}, RD {1, -(1+u)}, RZ {1, -1}). It raises the inexact flag. With AVX it is the
   VEX encoding: a legacy SSE instruction among AVX ones, with the upper halves of the registers
   dirty, pays a state transition (older Intel cores) or a merge with the old upper bits, a false
   dependency (Skylake and later). */
typedef float mathri_rm_v4f __attribute__((vector_size(16)));
static inline __attribute__((always_inline)) int mathri_rm_not_rn(void) {
  mathri_rm_v4f a = {1.0f, -1.0f, 0.0f, 0.0f}, b = {0x1.8p-24f, -0x1.8p-24f, 0.0f, 0.0f};
  uint64_t u;
#if defined(__AVX__)
  __asm__ volatile(\"vaddps %1, %0, %0\" : \"+x\"(a) : \"x\"(b));
#else
  __asm__ volatile(\"addps %1, %0\" : \"+x\"(a) : \"x\"(b));
#endif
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
/* The exception flags, with the rest of MXCSR: set back in the same rounding mode. */
typedef uint32_t mathri_fl_t;
#define mathri_fl_get mathri_rm_get
static inline void mathri_fl_set(mathri_fl_t s) {
  __asm__ volatile(\"ldmxcsr %0\" : : \"m\"(s) : \"memory\");
}
/* The directed mode of a saved MXCSR: 1 down, 2 up, 3 toward zero (its RC field). */
static inline int mathri_rm_dir(mathri_rm_t c) { return (int)(c >> 13) & 3; }
#else
#error \"mathri: no rounding-mode guard for this target; define MATHRI_RM_GUARD=0 and call in round-to-nearest only\"
#endif
#endif
/* MATHRI_RM_RETRY(S, T, f) declares the program `S T f(T x)` and defines the cold f__rn, which runs
   it in round-to-nearest and restores the mode; the empty asm statements keep the computation
   between the two. MATHRI_RM_RETRY2 is for `f(T x, T y)`, MATHRI_RM_RETRYI2(S, T, I, f) for
   `f(T x, I n)` (I a long long or a vector of them); MATHRI_RM_RETRYN, MATHRI_RM_RETRYN2 and
   MATHRI_RM_RETRYNI2 for a program that can fail, which takes the public name first;
   MATHRI_RM_RETRYR and MATHRI_RM_RETRYR2 for a result of another type R (the interval versions).
   MATHRI_RM_ENTRY(f, args) begins the program: in any mode but round-to-nearest it returns
   f__rn(args). MATHRI_RM_ALT(g, args) begins a program in binary32 arithmetic instead: in any mode
   but round-to-nearest it returns g(args), a program of the same function that keeps a promise at
   least as strong in every mode (Mathri.AltMode32), with no change of mode.
   MATHRI_RM_DIR(S, T, f, g, R, O) declares `S T f(T x)` too, but its cold f__rn returns the result
   rounded in the caller's mode: in round-to-nearest it runs g, a strict interval version of the
   same function (result R), whose ends are the directed roundings (its flags, which no promise
   states, are dropped: mathri_fl_get, mathri_fl_set), and returns the end the mode selects
   (Mathri.F32.sel, Mathri.F64.sel): lo down, hi up, toward zero lo when its sign bit is clear and hi
   otherwise. Its flags come from the ends and the arguments (mathri_rm_dir_flags_float,
   mathri_rm_dir_flags_double), with no call of the round-to-nearest program f. O, an expression of
   the arguments that runs in round-to-nearest when one end only is infinite, tells whether the
   exact result then reaches 2^128 (binary64: 2^1024) in magnitude, where the end of the largest finite
   magnitude overflows too (0 for a function whose result never passes the largest finite value).
   MATHRI_RM_DIRV does the same on vectors, I the signed integer vectors of the lanes' width, with
   unspecified flags (no O). MATHRI_RM_DIR2 and MATHRI_RM_DIRV2 are for `f(T x, T y)`,
   MATHRI_RM_DIRI2 and MATHRI_RM_DIRVI2 for `f(T x, I n)` (M the signed integer vectors of the float
   lanes' width). MATHRI_RM_DIRN2 and MATHRI_RM_DIRVN2 are MATHRI_RM_DIR2 and MATHRI_RM_DIRV2 for a
   program that can fail, which takes the public name first and ignores it there: the interval
   version does not fail. MATHRI_RM_DIRNI2 and MATHRI_RM_DIRVNI2 are MATHRI_RM_DIRI2 and
   MATHRI_RM_DIRVI2 for a program that can fail whose interval version can fail too (`pown` for
   |n| > 2^53): a run of the interval version that cannot decide stops in mathri_fail under the
   interval version's name, and one that returns gives the directed rounding. */
#if MATHRI_RM_GUARD
#define MATHRI_RM_RUN(T, call, ...) \\
  mathri_rm_t c = mathri_rm_set_rn(); \\
  __VA_ARGS__ \\
  T r = call; \\
  __asm__ volatile(\"\" : \"+m\"(r)); \\
  mathri_rm_restore(c); \\
  return r;
#define MATHRI_RM_RETRY(S, T, f) S T f(T x); \\
  static __attribute__((noinline, cold)) T f##__rn(T x) { \\
    MATHRI_RM_RUN(T, f(x), __asm__ volatile(\"\" : \"+m\"(x));) \\
  }
#define MATHRI_RM_RETRY2(S, T, f) S T f(T x, T y); \\
  static __attribute__((noinline, cold)) T f##__rn(T x, T y) { \\
    MATHRI_RM_RUN(T, f(x, y), __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(y));) \\
  }
#define MATHRI_RM_RETRYN(S, T, f) S T f(const char *mathri_fn, T x); \\
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x) { \\
    MATHRI_RM_RUN(T, f(mathri_fn, x), __asm__ volatile(\"\" : \"+m\"(x));) \\
  }
#define MATHRI_RM_RETRYN2(S, T, f) S T f(const char *mathri_fn, T x, T y); \\
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, T y) { \\
    MATHRI_RM_RUN(T, f(mathri_fn, x, y), __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(y));) \\
  }
#define MATHRI_RM_RETRYI2(S, T, I, f) S T f(T x, I n); \\
  static __attribute__((noinline, cold)) T f##__rn(T x, I n) { \\
    MATHRI_RM_RUN(T, f(x, n), __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(n));) \\
  }
#define MATHRI_RM_RETRYNI2(S, T, I, f) S T f(const char *mathri_fn, T x, I n); \\
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, I n) { \\
    MATHRI_RM_RUN(T, f(mathri_fn, x, n), __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(n));) \\
  }
#define MATHRI_RM_RETRYR(S, R, T, f) S R f(T x); \\
  static __attribute__((noinline, cold)) R f##__rn(T x) { \\
    MATHRI_RM_RUN(R, f(x), __asm__ volatile(\"\" : \"+m\"(x));) \\
  }
#define MATHRI_RM_RETRYR2(S, R, T, f) S R f(T x, T y); \\
  static __attribute__((noinline, cold)) R f##__rn(T x, T y) { \\
    MATHRI_RM_RUN(R, f(x, y), __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(y));) \\
  }
#define MATHRI_RM_RETRYRI2(S, R, T, I, f) S R f(T x, I n); \\
  static __attribute__((noinline, cold)) R f##__rn(T x, I n) { \\
    MATHRI_RM_RUN(R, f(x, n), __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(n));) \\
  }
#define MATHRI_RM_RETRYRNI2(S, R, T, I, f) S R f(const char *mathri_fn, T x, I n); \\
  static __attribute__((noinline, cold)) R f##__rn(const char *mathri_fn, T x, I n) { \\
    MATHRI_RM_RUN(R, f(mathri_fn, x, n), __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(n));) \\
  }
#define MATHRI_RM_DIR_RUN(g, R, args, O, ...) \\
  mathri_rm_t c = mathri_rm_set_rn(); \\
  __VA_ARGS__ \\
  mathri_fl_t k = mathri_fl_get(); \\
  R e = g args; \\
  __asm__ volatile(\"\" : \"+m\"(e)); \\
  int o = __builtin_isinf(e.lo) != __builtin_isinf(e.hi) && (O); \\
  mathri_fl_set(k); \\
  mathri_rm_restore(c); \\
  int d = mathri_rm_dir(c);
#define MATHRI_RM_DIR_RUNV(g, R, args, ...) \\
  mathri_rm_t c = mathri_rm_set_rn(); \\
  __VA_ARGS__ \\
  R e = g args; \\
  __asm__ volatile(\"\" : \"+m\"(e)); \\
  mathri_rm_restore(c); \\
  int d = mathri_rm_dir(c);
#define MATHRI_RM_DIR_SEL(T, nan, fin) \\
    T z = d == 2 || (d == 3 && __builtin_signbit(e.lo)) ? e.hi : e.lo; \\
    mathri_rm_dir_flags_##T(z, e.lo, e.hi, nan, fin, o); \\
    return z;
/* Whether an argument is a NaN, whether it is finite: tests of its bits, which raise no flag (a
   signaling NaN argument raises nothing in the directed modes; Annex F leaves it unspecified). */
#define MATHRI_RM_DIR_NAN(T, x) mathri_rm_dir_nan_##T(x)
#define MATHRI_RM_DIR_FIN(T, x) mathri_rm_dir_fin_##T(x)
#define MATHRI_RM_DIR_SELV(T, I) \\
    if (d == 1) return e.lo; \\
    if (d == 2) return e.hi; \\
    I m = (I)e.lo < 0; \\
    return (T)(((I)e.hi & m) | ((I)e.lo & ~m));
#define MATHRI_RM_DIR(S, T, f, g, R, O) S T f(T x); \\
  static __attribute__((noinline, cold)) T f##__rn(T x) { \\
    MATHRI_RM_DIR_RUN(g, R, (x), O, __asm__ volatile(\"\" : \"+m\"(x));) \\
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \\
  }
#define MATHRI_RM_DIRV(S, T, I, f, g, R) S T f(T x); \\
  static __attribute__((noinline, cold)) T f##__rn(T x) { \\
    MATHRI_RM_DIR_RUNV(g, R, (x), __asm__ volatile(\"\" : \"+m\"(x));) \\
    MATHRI_RM_DIR_SELV(T, I) \\
  }
#define MATHRI_RM_DIR2(S, T, f, g, R, O) S T f(T x, T y); \\
  static __attribute__((noinline, cold)) T f##__rn(T x, T y) { \\
    MATHRI_RM_DIR_RUN(g, R, (x, y), O, \\
                      __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(y));) \\
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x) || MATHRI_RM_DIR_NAN(T, y), \\
                      MATHRI_RM_DIR_FIN(T, x) && MATHRI_RM_DIR_FIN(T, y)) \\
  }
#define MATHRI_RM_DIRV2(S, T, I, f, g, R) S T f(T x, T y); \\
  static __attribute__((noinline, cold)) T f##__rn(T x, T y) { \\
    MATHRI_RM_DIR_RUNV(g, R, (x, y), \\
                       __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(y));) \\
    MATHRI_RM_DIR_SELV(T, I) \\
  }
#define MATHRI_RM_DIRN2(S, T, f, g, R, O) S T f(const char *mathri_fn, T x, T y); \\
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, T y) { \\
    (void)mathri_fn; \\
    MATHRI_RM_DIR_RUN(g, R, (x, y), O, \\
                      __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(y));) \\
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x) || MATHRI_RM_DIR_NAN(T, y), \\
                      MATHRI_RM_DIR_FIN(T, x) && MATHRI_RM_DIR_FIN(T, y)) \\
  }
#define MATHRI_RM_DIRVN2(S, T, I, f, g, R) S T f(const char *mathri_fn, T x, T y); \\
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, T y) { \\
    (void)mathri_fn; \\
    MATHRI_RM_DIR_RUNV(g, R, (x, y), \\
                       __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(y));) \\
    MATHRI_RM_DIR_SELV(T, I) \\
  }
#define MATHRI_RM_DIRI2(S, T, I, f, g, R, O) S T f(T x, I n); \\
  static __attribute__((noinline, cold)) T f##__rn(T x, I n) { \\
    MATHRI_RM_DIR_RUN(g, R, (x, n), O, \\
                      __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(n));) \\
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \\
  }
#define MATHRI_RM_DIRVI2(S, T, I, M, f, g, R) S T f(T x, I n); \\
  static __attribute__((noinline, cold)) T f##__rn(T x, I n) { \\
    MATHRI_RM_DIR_RUNV(g, R, (x, n), \\
                       __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(n));) \\
    MATHRI_RM_DIR_SELV(T, M) \\
  }
#define MATHRI_RM_DIRNI2(S, T, I, f, g, R, O) S T f(const char *mathri_fn, T x, I n); \\
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, I n) { \\
    (void)mathri_fn; \\
    MATHRI_RM_DIR_RUN(g, R, (x, n), O, \\
                      __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(n));) \\
    MATHRI_RM_DIR_SEL(T, MATHRI_RM_DIR_NAN(T, x), MATHRI_RM_DIR_FIN(T, x)) \\
  }
#define MATHRI_RM_DIRVNI2(S, T, I, M, f, g, R) S T f(const char *mathri_fn, T x, I n); \\
  static __attribute__((noinline, cold)) T f##__rn(const char *mathri_fn, T x, I n) { \\
    (void)mathri_fn; \\
    MATHRI_RM_DIR_RUNV(g, R, (x, n), \\
                       __asm__ volatile(\"\" : \"+m\"(x)); __asm__ volatile(\"\" : \"+m\"(n));) \\
    MATHRI_RM_DIR_SELV(T, M) \\
  }
#define MATHRI_RM_ENTRY(f, ...) if (__builtin_expect(MATHRI_RM_NOT_RN(), 0)) return f##__rn(__VA_ARGS__)
#define MATHRI_RM_ALT(g, ...) if (__builtin_expect(MATHRI_RM_NOT_RN(), 0)) return g(__VA_ARGS__)
#else
#define MATHRI_RM_RETRY(S, T, f)
#define MATHRI_RM_RETRY2(S, T, f)
#define MATHRI_RM_RETRYN(S, T, f)
#define MATHRI_RM_RETRYN2(S, T, f)
#define MATHRI_RM_RETRYI2(S, T, I, f)
#define MATHRI_RM_RETRYNI2(S, T, I, f)
#define MATHRI_RM_RETRYR(S, R, T, f)
#define MATHRI_RM_RETRYR2(S, R, T, f)
#define MATHRI_RM_RETRYRI2(S, R, T, I, f)
#define MATHRI_RM_RETRYRNI2(S, R, T, I, f)
#define MATHRI_RM_DIR(S, T, f, g, R, O)
#define MATHRI_RM_DIRV(S, T, I, f, g, R)
#define MATHRI_RM_DIR2(S, T, f, g, R, O)
#define MATHRI_RM_DIRV2(S, T, I, f, g, R)
#define MATHRI_RM_DIRN2(S, T, f, g, R, O)
#define MATHRI_RM_DIRVN2(S, T, I, f, g, R)
#define MATHRI_RM_DIRI2(S, T, I, f, g, R, O)
#define MATHRI_RM_DIRVI2(S, T, I, M, f, g, R)
#define MATHRI_RM_DIRNI2(S, T, I, f, g, R, O)
#define MATHRI_RM_DIRVNI2(S, T, I, M, f, g, R)
#define MATHRI_RM_ENTRY(f, ...) (void)0
#define MATHRI_RM_ALT(g, ...) (void)0
#endif

/* Failure (IR `fail`): a program that cannot decide its result reports the public function that
   was called (fn) and its n arguments on stderr, and aborts. Only programs that can fail call it;
   it is defined once, in shared/fail.c. */
MATHRI_HIDDEN __attribute__((noreturn, noinline, cold)) void mathri_fail(const char *fn, int n, ...);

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

static inline int64_t mathri_i64(uint64_t u) {
  union { uint64_t u; int64_t i; } v;
  v.u = u;
  return v.i;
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

/* Exception flags (IR `flag`): the operation on a runs for the flag it raises and its result is
   dropped. (a - a) * inf raises invalid on any a but a NaN, 1 / a divide-by-zero on a zero, a * a
   overflow on a large a, a * (1 - 2^-24) (binary64: 1 - 2^-53) underflow on a nonzero subnormal a
   and on the least normal (an undeserved underflow, which Annex F allows), and on no other: the
   product of a subnormal is inexact and stays subnormal, that of the least normal is exact only in
   a wider exponent range, and that of a larger normal is normal. (1 + 2^-23 would miss the
   largest subnormal, whose product rounds to the least normal.) An
   empty asm makes a opaque, so that the compiler does not fold the operation on a constant, and
   another takes its result, so that it is not removed: one instruction, with no memory access
   (elsewhere, volatile accesses). */
#if defined(__x86_64__) || (defined(__i386__) && defined(__SSE2__))
#define MATHRI_FLAG_REG \"x\"
#elif defined(__aarch64__)
#define MATHRI_FLAG_REG \"w\"
#endif
#ifdef MATHRI_FLAG_REG
#define MATHRI_FLAG(name, T, op) \\
  static inline __attribute__((always_inline, unused)) void name(T b) { \\
    __asm__(\"\" : \"+\" MATHRI_FLAG_REG(b)); \\
    const T v = op; \\
    __asm__ volatile(\"\" : : MATHRI_FLAG_REG(v)); \\
  }
#else
#define MATHRI_FLAG(name, T, op) \\
  static inline __attribute__((always_inline, unused)) void name(T a) { \\
    volatile T v = a; \\
    const T b = v; \\
    v = op; \\
  }
#endif
MATHRI_FLAG(mathri_flag_invalid_f, float, (b - b) * __builtin_inff())
MATHRI_FLAG(mathri_flag_divbyzero_f, float, 1.0f / b)
MATHRI_FLAG(mathri_flag_overflow_f, float, b * b)
MATHRI_FLAG(mathri_flag_underflow_f, float, b * 0x1.fffffep-1f)
MATHRI_FLAG(mathri_flag_invalid_d, double, (b - b) * __builtin_inf())
MATHRI_FLAG(mathri_flag_divbyzero_d, double, 1.0 / b)
MATHRI_FLAG(mathri_flag_overflow_d, double, b * b)
MATHRI_FLAG(mathri_flag_underflow_d, double, b * 0x1.fffffffffffffp-1)
MATHRI_FLAG(mathri_flag_inexact_f, float, b + 0x1p-100f)
MATHRI_FLAG(mathri_flag_inexact_d, double, b + 0x1p-1000)
static inline __attribute__((unused)) int mathri_rm_dir_nan_float(float a) {
  uint32_t u;
  __builtin_memcpy(&u, &a, 4);
  return (u & 0x7fffffffu) > 0x7f800000u;
}
static inline __attribute__((unused)) int mathri_rm_dir_fin_float(float a) {
  uint32_t u;
  __builtin_memcpy(&u, &a, 4);
  return (u & 0x7fffffffu) < 0x7f800000u;
}
static inline __attribute__((unused)) int mathri_rm_dir_nan_double(double a) {
  uint64_t u;
  __builtin_memcpy(&u, &a, 8);
  return (u & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000);
}
static inline __attribute__((unused)) int mathri_rm_dir_fin_double(double a) {
  uint64_t u;
  __builtin_memcpy(&u, &a, 8);
  return (u & UINT64_C(0x7fffffffffffffff)) < UINT64_C(0x7ff0000000000000);
}
/* The flags of a result y rounded in a directed mode from the ends [lo, hi] of the strict interval
   version (MATHRI_RM_DIR), with no call of the round-to-nearest program: nan whether an argument
   is a NaN, fin whether every argument is finite, o whether the exact result, beyond the largest
   finite value, reaches 2^128 (binary64: 2^1024) in magnitude. Invalid on a NaN from arguments none
   of which is a NaN; divide-by-zero on an exact infinity from finite arguments (a pole); and on an
   inexact result (lo != hi): overflow on an infinite y or on o, underflow on an exact result below
   the least normal value (an end below it: tininess before rounding, which raises it also where y
   is the least normal value and the result rounded to the format's precision with an unbounded
   exponent is not tiny, an undeserved underflow Annex F allows, and never misses one tiny after
   rounding), inexact otherwise (the overflow and the underflow raise it too). None on an exact
   result. */
static inline __attribute__((unused)) void mathri_rm_dir_flags_float(float y, float lo, float hi,
                                                                      int nan, int fin, int o) {
  if (lo == hi) {
    if (fin && __builtin_isinf(lo)) mathri_flag_divbyzero_f(0.0f);
  } else if (__builtin_isnan(lo)) {
    if (!nan) mathri_flag_invalid_f(0.0f);
  } else if (o || __builtin_isinf(y)) mathri_flag_overflow_f(0x1.fffffep127f);
  else if (__builtin_isless(__builtin_fabsf(lo), 0x1p-126f) ||
           __builtin_isless(__builtin_fabsf(hi), 0x1p-126f)) mathri_flag_underflow_f(0x1p-149f);
  else mathri_flag_inexact_f(1.0f);
}
static inline __attribute__((unused)) void mathri_rm_dir_flags_double(double y, double lo, double hi,
                                                                       int nan, int fin, int o) {
  if (lo == hi) {
    if (fin && __builtin_isinf(lo)) mathri_flag_divbyzero_d(0.0);
  } else if (__builtin_isnan(lo)) {
    if (!nan) mathri_flag_invalid_d(0.0);
  } else if (o || __builtin_isinf(y)) mathri_flag_overflow_d(0x1.fffffffffffffp1023);
  else if (__builtin_isless(__builtin_fabs(lo), 0x1p-1022) ||
           __builtin_isless(__builtin_fabs(hi), 0x1p-1022)) mathri_flag_underflow_d(0x1p-1074);
  else mathri_flag_inexact_d(1.0);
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

/-- The parameter names of a program of `n` arguments: `x`, or `x`, `y`. -/
def params (n : Nat) : List String := if n = 1 then ["x"] else ["x", "y"]

/-- A program's C signature: one argument, two of one type, or one and a `long long` (`pown`). -/
inductive Sig | one | two | int
  deriving BEq, Inhabited

/-- The signature of a program of `n` arguments, the second an integer when `intArg`. -/
def Sig.of (n : Nat) (intArg : Bool) : Sig := if intArg then .int else if n = 1 then .one else .two

def Sig.params : Sig → List String
  | .one => ["x"]
  | .two => ["x", "y"]
  | .int => ["x", "n"]

/-- `T x`, `T x, T y` or `T x, I n`. -/
def Sig.decl (s : Sig) (T I : String) : String :=
  ", ".intercalate <| match s with
    | .one => [s!"{T} x"]
    | .two => [s!"{T} x", s!"{T} y"]
    | .int => [s!"{T} x", s!"{I} n"]

/-- `x`, `x, y` or `x, n`. -/
def Sig.args (s : Sig) : String := ", ".intercalate s.params

/-- Its code in `mathri_impl.args`: 1, 2, or 3 for an integer second argument. -/
def Sig.code : Sig → Nat
  | .one => 1
  | .two => 2
  | .int => 3

/-- The suffix of the macros of a signature: none, `_2`, `_n`. -/
def Sig.sfx : Sig → String
  | .one => ""
  | .two => "_2"
  | .int => "_n"

/-- A program `rty name(aty x, …)` of the parameters `ps` (one or two) with body `lines`
(`MATHRI_IMPL`: static unless the tests ask for it), behind the rounding-mode guard
(`MATHRI_RM_RETRY`, `MATHRI_RM_ENTRY`; `MATHRI_RM_RETRYR` when `rty` is not `aty`), and for a scalar
program `MATHRI_FP_EXCEPT` first. -/
def guarded (rty name aty : String) (ps : List String) (lines : Array String)
    (fails : Bool := false) (scalar : Bool := true) (ity : Option String := none) : String :=
  -- the last parameter is of type `ity`, if given
  let pdecl := (ps.zip (List.range ps.length)).map fun (p, i) =>
    s!"{if i + 1 == ps.length then ity.getD aty else aty} {p}"
  let decl := ", ".intercalate ((if fails then ["const char *mathri_fn"] else []) ++ pdecl)
  let args := ", ".intercalate ((if fails then ["mathri_fn"] else []) ++ ps)
  -- a program that can fail: `name__n` takes the name, and `name` passes its own
  let (st, name, wrap) := if fails then
      ("static __attribute__((noinline, unused))", name ++ "__n",
        s!"MATHRI_IMPL {rty} {name}({", ".intercalate pdecl}) \{\n" ++
        s!"  return {name}__n(\"{name}\", {", ".intercalate ps});\n}\n")
    else ("MATHRI_IMPL", name, "")
  let two := if ps.length = 2 then (if ity.isSome then "I2" else "2") else ""
  let ity' := match ity with | some i => s!"{i}, " | none => ""
  let retry := if rty == aty then s!"MATHRI_RM_RETRY{if fails then "N" else ""}{two}({st}, {rty}, {ity'}{name})"
    else s!"MATHRI_RM_RETRYR{if fails then "N" else ""}{two}({st}, {rty}, {aty}, {ity'}{name})"
  s!"{retry}\n" ++
  s!"{st} {rty} {name}({decl}) \{\n{if scalar then "  MATHRI_FP_EXCEPT\n" else ""}  MATHRI_RM_ENTRY({name}, {args});\n" ++
  "\n".intercalate (indent lines).toList ++ "\n}\n" ++ wrap

/-- The functions `funs[start:]`, each guarded by `#if MATHRI_FMA` when it has an FMA. -/
def newFuns (funs : Funs) (start : Nat) : String :=
  "".intercalate <| (funs.extract start funs.size).toList.map fun f =>
    if f.fma then "#if MATHRI_FMA\n" ++ f.text ++ "\n#endif\n" else f.text ++ "\n"

/-- A public function as printed: the functions it calls that were not in the file yet (each guarded
as `newFuns` does), and its own definition. -/
structure Printed where
  helpers : String
  defn : String
  /-- The functions and tables of the file it names. -/
  refs : Array String

/-- The definition of a public function `rty name(aty x, …)` of the parameters `ps`, behind the
rounding-mode guard (`guarded`), and the functions it calls that `funs` does not hold yet. The
body's context holds the parameters last to first (`v# 0` is the last, as `call` binds them). A
tuple result is returned as `struct rty` (`rty` the tag of a typedef'd struct). -/
def defn {Γ : List Ty} {t : Ty} (rty name : String) (ps : List String) (body : Exp Γ t)
    (funs : Funs) (aty : String := rty) (intArg : Bool := false) : Except String (Printed × Funs) := do
  let m : Mode := some (match t with | .tup _ => rty | _ => "")
  -- an integer parameter `n` (a `long long`) is read as the word `n_u`
  let names := if intArg then ps.dropLast ++ ps.getLast?.toList.map (· ++ "_u") else ps
  let (lines, st) ← (tail body (names.reverse.map ([·])) m).run { funs }
  let conv := if intArg then ps.getLast?.toList.map fun n => s!"const uint64_t {n}_u = (uint64_t){n};"
    else []
  let lines := skPool st.sk st.dk lines ++ conv.toArray ++ lines
  -- an interval version that can fail: only of a float and an integer (`MATHRI_RM_RETRYRNI2`)
  if rty != aty && body.hasFail && !intArg then throw s!"{name}: an interval version that can fail"
  return (⟨newFuns st.funs funs.size,
    guarded rty name aty ps lines body.hasFail (ity := if intArg then some "long long" else none),
    st.refs⟩, st.funs)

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

/-- One `float name(float x, long long n)` definition. -/
def fn2n (f : Fn2N) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "float" f.name Sig.int.params f.body funs (intArg := true)

/-- One `double name(double x, long long n)` definition. -/
def fn2nd (f : Fn2ND) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "double" f.name Sig.int.params f.body funs (intArg := true)

/-- One `mathri_f32_in name(float x)` definition: the interval `[lo, hi]`. -/
def fn1i (f : Fn1I) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f32_in" f.name (params 1) f.body funs "float"

/-- One `mathri_f32_in name(float x, float y)` definition: the interval `[lo, hi]`. -/
def fn2i (f : Fn2I) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f32_in" f.name (params 2) f.body funs "float"

/-- One `mathri_f32_in name(float x, long long n)` definition: the interval `[lo, hi]`. -/
def fn2ni (f : Fn2NI) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f32_in" f.name Sig.int.params f.body funs "float" (intArg := true)

/-- One `mathri_f64_in name(double x, long long n)` definition: the interval `[lo, hi]`. -/
def fn2ndi (f : Fn2NDI) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f64_in" f.name Sig.int.params f.body funs "double" (intArg := true)

/-- One `mathri_f64_in name(double x, double y)` definition: the interval `[lo, hi]`. -/
def fn2di (f : Fn2DI) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f64_in" f.name (params 2) f.body funs "double"

/-- One `mathri_f64_in name(double x)` definition: the interval `[lo, hi]`. -/
def fn1di (f : Fn1DI) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f64_in" f.name (params 1) f.body funs "double"

end Mathri.Emit
