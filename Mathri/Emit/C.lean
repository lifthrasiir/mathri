/-
The C99 printer for MathriIR. Trusted: each case must print C whose meaning under the build
contract below is the node's meaning in `Exp.evalP` (the table in `Mathri.IR`).

Build contract, enforced by `c/prelude.h` where C can see it:

* `FLT_EVAL_METHOD == 0`: `float` operations round to binary32 (`#error` otherwise);
* FMA only where the target has it in hardware: `mathri_fmaf` and `mathri_fma` (`__builtin_fmaf`,
  `__builtin_fma`) are printed only under `#if MATHRI_FMA`, which holds with `__FMA__` or `__ARM_FEATURE_FMA` (and without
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
* conversions round like IEEE 754 convertFormat and convertFromInt (C99 Annex F; `mathri_f2d`,
  `mathri_d2f`, `mathri_i2f`, `mathri_i2d`, one instruction on x86-64 and AArch64).
* unary `-` on a `double` is IEEE 754 negate, which flips the sign bit and nothing else (Annex F),
  so `mathri_ndouble(w)` is `-mathri_double(w)`.

The output calls no library function (`nm -u` of the object is empty) except where a program can
fail (`fail`, below): bits move through a union,
`fma` is the builtin (`mathri_fma`), and only where the target has the instruction. The square root is one
instruction too (`mathri_sqrtf`, `mathri_sqrt`): `asm` on x86, and on AArch64 unless errno is off
(`__NO_MATH_ERRNO__`), when it is `__builtin_sqrt`: with errno the builtin keeps a call of the
library's `sqrt` for negative inputs. On other targets it is the builtin, which may call the library there unless errno is off (`-fno-math-errno`).

The printed C writes no `__asm__` statement, `__builtin_` function, `__attribute__` or
compiler-specific pragma itself: it uses the macros of the first section of `c/prelude.h`
(`mathri_fma`, `mathri_memcpy`, `MATHRI_OPAQUE`, `MATHRI_NOINLINE`, `MV_UNROLL`, …), the only place
that names them, so that a port to another compiler or target replaces that section.

A function the printer defines for the calls of a program (`call`) is guarded by `#if MATHRI_FMA`
when its body has an FMA node, in the bodies it calls included (`Exp.hasFma`; `newFuns`), and
printed for every target otherwise. Each function and table records what it calls and reads
(`Fun.refs`), so that a program's file can be given exactly the definitions it needs.

Lets become `const` locals, and a let whose variable no printed code reads is dropped (the body is
printed first, so a chain of dead lets goes as a whole), and so is a call none of whose results is
read. A table becomes a `static const` array
of the file, one per distinct table, its entries in the narrowest unsigned type that holds them
(`table`); the pools of binary32 and binary64 constants that are not cheap to write in place are
`static const` arrays at the top of the function (`f32K`, `f64K`).

What is printed is not the program but `Lower.lower` of it, which has the operations with C forms of
their own as `prim` nodes and is proved to mean the same: which conditionals are selects, and which
patterns are one operation, is decided there. A conditional (`ite`) is `if`/`else` here, with a
`return` in each arm in tail position and otherwise assigning a local, so that only the arm taken
does its work; between truth values at hand it is `?:`.

A variable has the name the program gives it, with a suffix `_1`, `_2`, … where the function has it
already (`nameVar`); one without a name is `v0`, `v1`, …. A remark (`note`) is a comment above the
statement that computes its expression (`remLines`).

`flag k a e` is a statement `mathri_flag_K_f(a);` (`_d` for binary64) before the statements of `e`, so a
conditional with it in an arm is an `if`/`else`, and it runs only in the arm taken. Its operation
goes between empty `asm` statements, so that the compiler neither folds it on a constant `a` nor
drops its unused result. It runs where its value is printed: a `let` whose variable no code reads
drops it with the rest.

`fail` is a call of `mathri_fail` (`c/shared/fail.c`), which prints the public function that was called and
its arguments on `stderr`, asks for a report, and calls `abort()`. Its name comes from the caller:
every C function whose body reaches a `fail` node, directly or through the functions it calls,
takes the name as a first parameter `const char *mathri_fn` and passes it on; a program with a
`fail` node is printed as `NAME__n`, which takes the name, and `NAME`, which passes its own (the
public names pass theirs, `MathriEmit`). Functions that cannot fail are printed as before.
-/
module

public import Mathri.IR
public import Mathri.IR.Three
public import Mathri.IR.ThreeIn
public import Mathri.IR.IntervalN
public import Mathri.Emit.Lower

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

/-- Mix a list of hashes. -/
def mixs (hs : List UInt64) : UInt64 := hs.foldl mixHash 7

mutual
/-- A hash of a type. -/
def tyFp : Ty → UInt64
  | .f32 => 1
  | .f64 => 2
  | .bv n => mixs [3, hash n]
  | .bool => 4
  | .tup ts => mixs [5, tysFp ts]

/-- A hash of a list of types. -/
def tysFp : List Ty → UInt64
  | [] => 6
  | t :: ts => mixs [7, tyFp t, tysFp ts]
end

/-- A hash of a hint. -/
def hintFp : Inline → UInt64
  | .hot => 1
  | .cold => 2
  | .dontCare => 3

/-- A structural hash of an expression. It covers everything its C depends on: nodes, constants, word
widths, shift amounts, variables, names, hints and flags. Of the functions it calls it has the names and the
types, not the bodies, and of the tables the names and the lengths: a pass that went into the bodies would
take the time of the program with every call written out. -/
def _root_.Mathri.IR.Exp.fp {Γ : List Ty} {t : Ty} : Exp Γ t → UInt64
  | .var i => mixs [1, hash (Var.idx i)]
  | .f32 w => mixs [2, hash w]
  | @Exp.word _ n w => mixs [3, hash n, hash w.toNat]
  | .add a b => mixs [4, a.fp, b.fp]
  | .sub a b => mixs [5, a.fp, b.fp]
  | .mul a b => mixs [6, a.fp, b.fp]
  | .div a b => mixs [7, a.fp, b.fp]
  | .fma a b c => mixs [8, a.fp, b.fp, c.fp]
  | .neg a => mixs [9, a.fp]
  | .abs a => mixs [10, a.fp]
  | .bits a => mixs [11, a.fp]
  | .ofBits a => mixs [12, a.fp]
  | .xor a b => mixs [13, a.fp, b.fp]
  | .and a b => mixs [14, a.fp, b.fp]
  | .or a b => mixs [15, a.fp, b.fp]
  | .iadd a b => mixs [16, a.fp, b.fp]
  | .isub a b => mixs [17, a.fp, b.fp]
  | .imul a b => mixs [18, a.fp, b.fp]
  | .umulhi a b => mixs [19, a.fp, b.fp]
  | .shl a s => mixs [20, a.fp, hash s]
  | .shr a s => mixs [21, a.fp, hash s]
  | .shlv a b => mixs [22, a.fp, b.fp]
  | .shrv a b => mixs [23, a.fp, b.fp]
  | .ult a b => mixs [24, a.fp, b.fp]
  | .eq a b => mixs [25, a.fp, b.fp]
  | .bconst b => mixs [26, hash b]
  | .isRn => mixs [27]
  | .expect a v => mixs [28, a.fp, hash v]
  | .zext a => mixs [29, a.fp]
  | .trunc a => mixs [30, a.fp]
  | @Exp.table _ n name ws i => mixs [31, i.fp, hash n, hash ws.length, hash name]
  | .cvt a => mixs [32, a.fp]
  | .lt a b => mixs [33, a.fp, b.fp]
  | .lt64 a b => mixs [34, a.fp, b.fp]
  | .ite c a b => mixs [35, c.fp, a.fp, b.fp]
  | .let_ nm a b => mixs [36, a.fp, b.fp, hash nm]
  | .f64 w => mixs [37, hash w]
  | .add64 a b => mixs [38, a.fp, b.fp]
  | .sub64 a b => mixs [39, a.fp, b.fp]
  | .mul64 a b => mixs [40, a.fp, b.fp]
  | .div64 a b => mixs [41, a.fp, b.fp]
  | .ext a => mixs [42, a.fp]
  | .rnd a => mixs [43, a.fp]
  | .bits64 a => mixs [44, a.fp]
  | .ofBits64 a => mixs [45, a.fp]
  | .cvt64 a => mixs [46, a.fp]
  | .fma64 a b c => mixs [47, a.fp, b.fp, c.fp]
  | .neg64 a => mixs [48, a.fp]
  | .sqrt a => mixs [49, a.fp]
  | .sqrt64 a => mixs [50, a.fp]
  | .opq64 a => mixs [51, a.fp]
  | .flag k a e => mixs [52, a.fp, e.fp, hash (reprStr k)]
  | .tnil => mixs [53]
  | .tcons a b => mixs [54, a.fp, b.fp]
  | .unpack a b nms => mixs [55, a.fp, b.fp, hash nms]
  | @Exp.call _ ps t name hint _ args params =>
    mixs [56, args.fp, hash name, hintFp hint, tysFp ps, tyFp t, hash params]
  | @Exp.prim _ ps t p args => mixs [59, args.fp, hash p.name, hash p.imms, tysFp ps, tyFp t]
  | .note n e => mixs [60, e.fp, hash n.key, hash n.vals, hash n.text]
  | .fail a => mixs [57, a.fp]

/-- A function or table of the file, printed once. -/
structure Fun where
  /-- The C name is `mathri_<name>`. -/
  name : String
  /-- `none` for a table, else how the function is to be inlined. -/
  hint : Option Inline := none
  /-- Whether a `dontCare` function is never to be inlined (`isRest`, `Mathri.Emit.Vec.isFramed`). -/
  noinline : Bool := false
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
  /-- Whether it can fail, itself or in a function it calls: it takes the name of the public function. -/
  fails : Bool := false
  /-- For a function, `callKey`: the same name with another key is an error, unless the lowered bodies are
  the same (`low`). For a table, a hash of its contents, its type and its name in the library. -/
  key : UInt64 := 0
  /-- `callKey` of the lowered body, for the scalar printer. -/
  low : UInt64 := 0

/-- Whether a scalar function is never to be inlined, by its name: `…_cr…_rest`, the part of the domain
that a correctly rounded program leaves to the end. It is not cold (its inputs may come in a row), but
inlined, its calls make the program save registers on the main path too (`exp_cr`'s throughput on the
M4: 8.6 cycles, against 7.0). The interval versions (`…_in_rest`) lose by it. -/
def isRest (name : String) : Bool := name.endsWith "_rest" && (name.splitOn "_cr").length > 1

/-- The functions, not `cold`, that the SPMD versions call on the lanes one by one all the same: long ones, with
arms or rows of coefficients that differ between lanes. As a vector function such a one computes every arm that
some lane takes and gathers each coefficient, which costs more than it gains on every target. -/
def laneCalls : List String := ["gammainc_core", "gammainc_core_nf"]

/-- Whether the SPMD versions call a function on the lanes one by one. -/
def byLane (name : String) (hint : Inline) : Bool := hint == .cold || laneCalls.contains name

/-- The functions whose SPMD versions, in NEON code, call the scalar one on each lane: products of 64-bit words,
which NEON has not, and which in halves keep its four vector units busy three times as long as the scalar
ones. On the other targets they are vector functions. -/
def neonLaneCalls : List String := ["trig64_ph", "trig64_ph_nofma"]

/-- The attributes of a function, after `static` (the empty string for a table). -/
def Fun.attr (f : Fun) : String := match f.hint with
  | some .hot => "inline MATHRI_ALWAYS_INLINE MATHRI_UNUSED "
  | some .cold => "MATHRI_NOINLINE MATHRI_COLD MATHRI_UNUSED "
  | some .dontCare => if f.noinline then "MATHRI_NOINLINE MATHRI_UNUSED " else "MATHRI_UNUSED "
  | none => "MATHRI_UNUSED "

/-- Its definition, `static` (a table of a function of the FMA-free variant only goes unread where
the FMA one is chosen: `unused`). -/
def Fun.text (f : Fun) : String := f.struct_ ++ s!"static {f.attr}{f.proto}{f.body}"

/-- The functions of a file printed so far, each after those it names. -/
abbrev Funs := Array Fun

/-- The names of the library's tables (`Exp.table`): of each content (`tabId`), and the content of
each name: two names for one content and one name for two are errors. The library's are in
`Mathri.Registry.tables`; a program may name one too (`Exp.table`), which must agree. -/
structure TabNames where
  name : Std.HashMap UInt64 String := {}
  key : Std.HashMap String UInt64 := {}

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
  /-- The vector printer's groups of row entries read together (`Vec.rowPlan`): by the table, the mask of
  the row's start and the entry, the width of the group. -/
  rowW : Std.HashMap (String × Nat × Nat) Nat := {}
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
  /-- The names given in the function being printed. -/
  taken : Std.HashSet String := {}
  /-- Those the printer made up (`fresh`), which a name of the program may replace (`rename`). -/
  autos : Std.HashSet String := {}
  /-- The names of the tables, for the whole library. -/
  tabs : TabNames := {}
  /-- The text of the remarks right above the expression being printed (`noteLines`). -/
  rem? : Option String := none
  /-- Whether the code printed so far, with the functions it calls, has an FMA. -/
  fma : Bool := false
  /-- Whether it can fail (`Exp.fail`), the public functions it calls apart: no run of one fails, since
  `mathri-emit` prints a correctly rounded function that can fail only with the proof. -/
  fails : Bool := false
  /-- Whether it calls a public function that can fail. -/
  failsPub : Bool := false

abbrev M := StateT St (Except String)

/-- What a C variable cannot be called: the keywords, what `<math.h>` and `<complex.h>` may define as
macros, and the printer's own names in a function (`skPool`, `St.vk`). -/
def reserved (v : String) : Bool :=
  ["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum",
    "extern", "float", "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return",
    "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void",
    "volatile", "while", "asm", "typeof", "bool", "true", "false", "nullptr", "constexpr", "alignas",
    "alignof", "I", "NULL", "NAN", "INFINITY", "HUGE_VAL", "linux", "unix", "k_f32", "k_f64", "k_f32_tab",
    "k_f64_tab"].contains v ||
    ["kf", "kd", "mathri_", "MATHRI_", "mv_", "M_"].any fun p => v.startsWith p &&
      (p.length > 2 || (v.drop p.length).toString.all (·.isDigit))

/-- The name `nm` as a C identifier: a prime is a `p`, any other character C has not is left out. -/
def cIdent (nm : String) : String :=
  let s := (nm.map fun c => if c == '\'' then 'p' else c).toList.filter fun c => c.isAlphanum || c == '_'
  String.ofList (s.dropWhile fun c => !c.isAlpha)

/-- Take the name `v` in the function being printed. -/
def take (v : String) : M String := do
  modify fun st => { st with taken := st.taken.insert v }
  return v

/-- A name of the printer's own: `v0`, `v1`, … -/
partial def fresh : M String := do
  let st ← get
  set { st with n := st.n + 1 }
  let v := s!"v{st.n}"
  if st.taken.contains v then fresh else
    modify fun st => { st with autos := st.autos.insert v }
    take v

/-- The C name of a variable that the program calls `nm`: `nm`, or `nm_1`, `nm_2`, … when that is
taken in the function; one of the printer's own if `nm` is empty. -/
def nameVar (nm : String) : M String := do
  let nm := cIdent nm
  if nm.isEmpty then return ← fresh
  let taken := (← get).taken
  let nm := if reserved nm then nm ++ "_" else nm
  if !taken.contains nm then return ← take nm
  let rec go (fuel k : Nat) : String :=
    match fuel with
    | 0 => s!"{nm}_{k}"
    | f + 1 => if taken.contains s!"{nm}_{k}" then go f (k + 1) else s!"{nm}_{k}"
  take (go (taken.size + 1) 1)

/-- The names of `n` components of a variable called `nm`: `nm` alone, `nm0`, `nm1`, … for several. -/
def nameVars (nm : String) (n : Nat) : M (List String) :=
  if n = 1 then return [← nameVar nm]
  else (List.range n).mapM fun i => nameVar (if nm.isEmpty then "" else s!"{nm}{i}")

/-- The names of the scalar components of a tuple of types `ts` whose components are called `nms`. -/
def leafNames (ts : List Ty) (nms : List String) : List String :=
  (ts.zip (List.range ts.length)).flatMap fun (t, i) =>
    let nm := nms.getD i ""
    let k := t.leaves.length
    if k = 1 || nm.isEmpty then List.replicate k nm else (List.range k).map (s!"{nm}{·}")

/-- The names of `n` parameters called `params`: without names, the only parameter is `x`, and several
are `p0`, `p1`, …. -/
def paramsOr (params : List String) (n : Nat) : List String :=
  (List.range n).map fun i => match params[i]? with
    | some p => if p.isEmpty then s!"p{i}" else p
    | none => if n = 1 then "x" else s!"p{i}"

/-- The names of the `n` parameters of the function `fn`, called `params` (`paramsOr`). -/
def paramNames (fn : String) (params : List String) (n : Nat) : M (List String) := do
  if !params.isEmpty && params.length != n then
    throw s!"'{fn}': {params.length} names for {n} parameters"
  (paramsOr params n).mapM nameVar

/-- `s` with every identifier `v` replaced by `w`. -/
def replaceIdent (v w s : String) : String := Id.run do
  if (s.splitOn v).length ≤ 1 then return s
  let mut out := ""
  let mut cur := ""
  for c in s.toList do
    if c.isAlphanum || c == '_' then cur := cur.push c
    else
      out := (out ++ if cur == v then w else cur).push c
      cur := ""
  return out ++ if cur == v then w else cur

/-- `s` with the identifiers replaced as `ren` says, in order. -/
def replaceIdents (ren : Array (String × String)) (s : String) : String :=
  ren.foldl (fun s (v, w) => replaceIdent v w s) s

/-- Whether a line is a comment or empty: no code. -/
def isRem (l : String) : Bool :=
  let l := l.trimAscii.toString
  l.isEmpty || l.startsWith "//"

/-- Whether the statements `s` do nothing. -/
def noCode (s : Array String) : Bool := s.all isRem

/-- The lines of a comment: each line of the text as `//` lines of at most 90 columns, an empty line
as an empty line. -/
def remLines (text : String) : Array String := Id.run do
  let mut out := #[]
  for l in text.splitOn "\n" do
    let mut cur := ""
    for w in l.splitOn " " do
      if w.isEmpty then continue
      if !cur.isEmpty && cur.length + w.length + 4 > 90 then
        out := out.push s!"// {cur}"
        cur := w
      else cur := if cur.isEmpty then w else s!"{cur} {w}"
    -- a backslash at the end of a line would continue the comment
    while cur.endsWith "\\" do cur := (cur.dropEnd 1).toString
    out := out.push (if cur.isEmpty then "" else s!"// {cur}")
  return out

/-- Whether an expression starts with a remark. -/
def _root_.Mathri.IR.Exp.startsNote {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .note _ _ => true
  | _ => false

/-- The text `a` with that of the remark right below it, `b`: on the same line when `a` ends in a
line that the width of the Lean source broke (60 columns or more), as a new line otherwise. -/
def joinRem (a b : String) : String :=
  if a.isEmpty then b
  else if ((a.splitOn "\n").getLast!).length ≥ 60 && !b.startsWith "\n" then s!"{a} {b}"
  else s!"{a}\n{b}"

/-- What a remark prints above the statements of its expression (`Exp.note`): nothing when that
starts with a remark (`more`), which then prints both. The mark of the lowering for a choice that is
to be a branch (`Lower.branch`) is no text of the C. -/
def noteLines (n : Note) (more : Bool) : M (Array String) := do
  if n.key == "branch" && !more then
    let text := (← get).rem?
    modify fun st => { st with rem? := none }
    return (text.map remLines).getD #[]
  if n.key == "branch" then return #[]
  if n.key != "rem" then throw s!"unknown remark '{n.key}'"
  let text := match (← get).rem? with
    | some a => joinRem a n.text
    | none => n.text
  modify fun st => { st with rem? := if more then some text else none }
  return if more then #[] else remLines text

/-- The statements of a function, without empty lines where a block starts or ends, or in a row. -/
def tidy (ls : Array String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut gap := false
  for l in ls do
    let t := l.trimAscii.toString
    if t.isEmpty then gap := true
    else
      if gap && !t.startsWith "}" then
        if let some p := out.back? then
          if !p.endsWith "{" then out := out.push ""
      gap := false
      out := out.push l
  return out

/-- Record that the function being printed names the function or table `name` of `funs`. -/
def noteRef (name : String) : M Unit :=
  modify fun st => if st.refs.contains name then st else { st with refs := st.refs.push name }

/-- Record a call of the function `f` of the file. -/
def callFun (f : Fun) : M Unit := do
  noteRef f.name
  modify fun st => { st with fma := st.fma || f.fma, fails := st.fails || f.fails }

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

/-- The key of a table's contents, `len` entries `ws` of `w` bits, and its initializer. -/
def tabKey (w len : Nat) (ws : List Nat) : UInt64 × String :=
  let init := tabInit ws
  (hash s!"{w} {len} {init}", init)

/-- The identity of a table's contents, whatever the width it is kept in. -/
def tabId (ws : List Nat) : UInt64 := hash s!"{ws.length} {hash ws}"

/-- Record that the table of the contents `h` (`tabId`) is called `name`. -/
def TabNames.add (T : TabNames) (h : UInt64) (name : String) : Except String TabNames := do
  if !(name.all fun c => c.isAlphanum || c == '_') || name.startsWith "tab_" || name.startsWith "mathri_" then
    throw s!"table name '{name}': an identifier, to which the printer adds mathri_tab_"
  if let some g := T.name.get? h then
    if g != name then throw s!"one table with two names: '{g}' and '{name}'"
  if let some k := T.key.get? name then
    if k != h then throw s!"two tables named '{name}'"
  return { name := T.name.insert h name, key := T.key.insert name h }

/-- The names of a list of tables. -/
def TabNames.ofList (l : List (String × List Nat)) : Except String TabNames :=
  l.foldlM (fun T (nm, ws) => T.add (tabId ws) nm) {}

/-- The C name of the `static const` table of `len` entries `ws` of `w` bits, called `nm` where it is
read, printed once in the file: a `funs` entry, so that it comes before the first function that reads
it, and with every program that does (`MathriEmit.calls`, through `Fun.refs`). It is `tab_<name>`
with the table's name (`TabNames`), or a hash of the contents if it has none, so that it does not
change when other tables come or go. -/
def table (nm : String) (w len : Nat) (ws : List Nat) : M String := do
  let id := tabId ws
  -- the vector printer keeps 8- and 16-bit tables in 32 bits (its gathers read words)
  let wide := w == 32 && tabWidth 64 ws true < 32
  if !nm.isEmpty then
    let T ← liftM (m := Except String) ((← get).tabs.add id nm)
    modify ({ · with tabs := T })
  let st ← get
  let named := st.tabs.name.get? id
  -- a table is read in many places, and its text made once
  let key := hash s!"{id} {w} {len} {named}"
  if let some f := st.funs.find? (·.key == key) then
    noteRef f.name
    return s!"mathri_{f.name}"
  let (h, init) := tabKey w len ws
  let n := match named with
    | some n => if wide then s!"tab_{n}_w32" else s!"tab_{n}"
    | none => "tab_" ++ (String.ofList (Nat.toDigits 16 (h.toNat % 2 ^ 32 + 2 ^ 32)) |>.drop 1).toString
  let body := s!" = {init};\n"
  let proto := s!"const uint{w}_t mathri_{n}[{len}]"
  match st.funs.find? (·.name == n) with
  | some f => if f.body != body || f.proto != proto then throw s!"two tables named '{n}'"
  | none => set { st with funs := st.funs.push { name := n, proto, body, key } }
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
  -- an infinity or a NaN has no literal in C: its word, cast
  if (w >>> 23) % 256 == 255 then
    return s!"mathri_float({(← liftM (m := Except String) (wordLit 32 (BitVec.ofNat 32 w)))})"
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
  if (w >>> 52) % 2048 == 2047 then
    return s!"mathri_double({(← liftM (m := Except String) (wordLit 64 (BitVec.ofNat 64 w)))})"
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
costs one load rather than a sequence of moves through a general register. An array is aligned to
the power of two at least its size (`MATHRI_POOL_ALIGN`), so that no load of it (the compiler pairs
the entries, `ldp`) straddles a page. Every entry is read
into its local `kf<i>` (`kd<i>`) on entry: loads that run on every path leave the compiler free to compute
both arms of a conditional and select, which a load through the pointer in one arm would not. -/
def skPool (sk : Array String) (dk : Array String := #[]) (body : Array String) : Array String :=
  (if sk.isEmpty then #[] else
    #[s!"static const float k_f32_tab[{sk.size}] MATHRI_POOL_ALIGN({sk.size} * sizeof(float)) = \{{", ".intercalate sk.toList}};",
      "const float *k_f32 = k_f32_tab;", "MATHRI_OPAQUE(k_f32);"] ++
      ((List.range sk.size).filter (fun i => mentions body s!"kf{i}")).toArray.map
        fun i => s!"const float kf{i} = k_f32[{i}];") ++
  (if dk.isEmpty then #[] else
    #[s!"static const double k_f64_tab[{dk.size}] MATHRI_POOL_ALIGN({dk.size} * sizeof(double)) = \{{", ".intercalate dk.toList}};",
      "const double *k_f64 = k_f64_tab;", "MATHRI_OPAQUE(k_f64);"] ++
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
  | @Exp.umulhi _ n a b, ns => return min n ((← boundBy nm a ns) + (← boundBy nm b ns) - n)
  | @Exp.shl _ n a k, ns => return min n ((← boundBy nm a ns) + k)
  | @Exp.shr _ n a k, ns => return min n ((← boundBy nm a ns) - k)
  | @Exp.shrv _ n a _, ns => return min n (← boundBy nm a ns)
  | .zext a, ns => return min 32 (← boundBy nm a ns)
  | .trunc a, ns => return min 32 (← boundBy nm a ns)
  | @Exp.table _ n _ ws _, _ => return min n (ws.foldl (fun m w => max m (bitLen w.toNat)) 0)
  | @Exp.ite _ _ _ a b, ns => return max (← boundBy nm a ns) (← boundBy nm b ns)
  | .note _ a, ns => boundBy nm a ns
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
  | @Exp.umulhi _ n a b, ns => return (← maxBy nm a ns) * (← maxBy nm b ns) / 2 ^ n
  | @Exp.shl _ n a k, ns => return min (2 ^ n - 1) ((← maxBy nm a ns) * 2 ^ k)
  | .shr a k, ns => return (← maxBy nm a ns) / 2 ^ k
  | .shrv a _, ns => maxBy nm a ns
  | .zext a, ns => maxBy nm a ns
  | .trunc a, ns => return min (2 ^ 32 - 1) (← maxBy nm a ns)
  | .table _ ws _, _ => return ws.foldl (fun m w => max m w.toNat) 0
  | .ite _ a b, ns => return max (← maxBy nm a ns) (← maxBy nm b ns)
  | .note _ a, ns => maxBy nm a ns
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

def indent (xs : Array String) : Array String := xs.map fun l => if l.isEmpty then l else "  " ++ l

/-- An expression without the remarks around it. -/
def _root_.Mathri.IR.Exp.bare {Γ : List Ty} {t : Ty} : Exp Γ t → Exp Γ t
  | .note _ e => e.bare
  | e => e

/-- A C expression that is a name or a member of one: copying it costs nothing. -/
def isAtom (x : String) : Bool := !x.isEmpty && x.all fun c => c.isAlphanum || c == '_' || c == '.'

/-- Whether the variable `n` (de Bruijn) occurs in the expression. -/
def uses {Γ : List Ty} {t : Ty} : Exp Γ t → Nat → Bool
  | .var i, n => Var.idx i == n
  | .f32 _, _ | .word _, _ | .f64 _, _ | .bconst _, _ | .isRn, _ => false
  | .add a b, n | .sub a b, n | .mul a b, n | .div a b, n | .xor a b, n | .and a b, n | .or a b, n
  | .iadd a b, n | .isub a b, n | .imul a b, n | .umulhi a b, n | .shlv a b, n | .shrv a b, n
  | .ult a b, n | .eq a b, n | .lt a b, n | .lt64 a b, n | .add64 a b, n | .sub64 a b, n
  | .mul64 a b, n | .div64 a b, n => uses a n || uses b n
  | .fma a b c, n | .fma64 a b c, n | .ite a b c, n => uses a n || uses b n || uses c n
  | .neg a, n | .abs a, n | .bits a, n | .ofBits a, n | .shl a _, n | .shr a _, n | .zext a, n
  | .trunc a, n | .table _ _ a, n | .cvt a, n | .ext a, n | .rnd a, n | .bits64 a, n
  | .ofBits64 a, n | .cvt64 a, n | .neg64 a, n | .sqrt a, n | .sqrt64 a, n
  | .opq64 a, n | .expect a _, n | .prim _ a, n | .note _ a, n => uses a n
  | .flag _ a e, n => uses a n || uses e n
  | .let_ _ e body, n => uses e n || uses body (n + 1)
  | .tnil, _ => false
  | .tcons a b, n => uses a n || uses b n
  | @Exp.unpack _ ts _ e body _, n => uses e n || uses body (n + ts.length)
  | .call _ _ _ args _, n => uses args n
  | .fail args, n => uses args n

/-- The one C expression of a scalar. -/
def one {α : Type} (v : List α) : M α :=
  match v with
  | [x] => return x
  | _ => throw "a tuple where a scalar is expected"

def tyM (t : Ty) : M String := liftM (m := Except String) (tyC t)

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

/-- The key of a called function (`Fun.key`): its body, parameters, result and hint. `funDef` compares it in
place of the printed text when the file has a function of that name already, so that each body is printed
once. Of the functions that the body calls it has the names only: `Mathri.Emit.Check` has found before the
printing that no two functions or tables of the library share a name. -/
def callKey (ps : List Ty) (t : Ty) (hint : Inline) (params : List String) {Γ : List Ty} (body : Exp Γ t) :
    UInt64 :=
  mixs [body.fp, hintFp hint, tysFp ps, tyFp t, hash (paramsOr params (Ty.leavesL ps).length)]

/-- Print the function `name` of the body `body`, once for the file (a `static` C function, a `struct` for a
tuple result), and give its C name, whether it returns a tuple and whether it can fail. `print` prints
the body, lowered here. -/
def funDef (ps : List Ty) (t : Ty) (name : String) (hint : Inline) (body : Exp (ps.reverseAux []) t)
    (print : Mode → Exp (ps.reverseAux []) t → List (List String) → M (Array String × List String))
    (params : List String := []) : M (String × Bool × Bool) := do
  if name.isEmpty || !name.all (fun c => c.isAlphanum || c == '_') then
    throw s!"function name '{name}' is not a C identifier"
  -- the printer adds the prefix
  if name.startsWith "mathri_" then throw s!"function name '{name}': the printer adds mathri_ itself"
  let cname := s!"mathri_{name}"
  let isTup := match t with | .tup _ => true | _ => false
  -- printed already: the same body, by its key
  let key := callKey ps t hint params body
  if let some g := (← get).funs.find? (·.name == name) then
    if g.key != key && g.low != callKey ps t hint params (Lower.lower body (hint == .cold)) then
      throw s!"two functions named '{name}' (or one with two sets of names or remarks)"
    callFun g
    return (cname, isTup, g.fails)
  -- the definition, printed with a fresh state but the file's functions
  let body := Lower.lower body (hint == .cold)
  let low := callKey ps t hint params body
  let st ← get
  set ({ funs := st.funs, tabs := st.tabs } : St)
  let pts := Ty.leavesL ps
  let pnames ← paramNames name params pts.length
  let m' : Mode := some (if isTup then s!"{cname}_r" else "")
  let (lines, _) ← fin m' (← print m' body (split ps pnames).reverse)
  let lines := tidy lines
  let st' ← get
  set { st with funs := st'.funs, tabs := st'.tabs }
  let rty ← if isTup then pure s!"struct {cname}_r" else tyM t
  let mut params := if st'.fails then #["const char *mathri_fn"] else #[]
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
  let f : Fun := {
    name, hint, struct_, noinline := isRest name, proto := s!"{rty} {cname}({ps'})",
    body := " {\n" ++ "\n".intercalate (indent body').toList ++ "\n}\n", fma := st'.fma,
    refs := st'.refs, fails := st'.fails, key, low }
  addFun f
  callFun f
  return (cname, isTup, f.fails)

/-- The public name `mathri_<func>_cr` of a correctly rounded program `mathri_<func>_cr[_<suffix>]`:
which program it runs depends on the target, and the theorem of the caller holds of each, since it
uses only the promise. The complex `crootn` calls `rootn_p0` in the same way, and the complex programs
of the directed modes call the faithful `mathri_<func>_p0` under the names `mathri_<func>_p0_public`. -/
def publicCR? (name : String) : Option String :=
  match name.splitOn "_" with
  | "mathri" :: f :: "cr" :: _ => some s!"mathri_{f}_cr"
  | ["mathri", "rootn", "p0"] => some "mathri_rootn_p0"
  | ["mathri", f, "p0", "public"] => some s!"mathri_{f}_p0"
  | _ => none

/-- `Exp.hasFail`, but for the bodies of the public functions it calls. No run of one fails: `mathri-emit`
prints a correctly rounded function that can fail only with the proof. -/
def ownFail {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .fail _ => true
  | .call n _ a b _ => (publicCR? n).isNone && ownFail a || ownFail b
  | .var _ | .f32 _ | .word _ | .f64 _ | .tnil | .bconst _ | .isRn => false
  | .add a b | .sub a b | .mul a b | .div a b | .xor a b | .and a b | .or a b | .iadd a b | .isub a b
  | .imul a b | .umulhi a b | .shlv a b | .shrv a b | .ult a b | .eq a b | .lt a b | .lt64 a b
  | .add64 a b | .sub64 a b | .mul64 a b | .div64 a b | .tcons a b | .let_ _ a b | .unpack a b _
  | .flag _ a b => ownFail a || ownFail b
  | .fma a b c | .fma64 a b c | .ite a b c => ownFail a || ownFail b || ownFail c
  | .neg a | .abs a | .bits a | .ofBits a | .shl a _ | .shr a _ | .zext a | .trunc a | .table _ _ a
  | .cvt a | .ext a | .rnd a | .bits64 a | .ofBits64 a | .cvt64 a | .neg64 a | .sqrt a
  | .sqrt64 a | .opq64 a | .expect a _ | .prim _ a | .note _ a => ownFail a

/-- An expression: the statements to run first, and the C expressions of its scalar components
(one for a scalar). In tail position (`mode ≠ none`) the statements end in `return` and no
expression is left. The context's names are all of their IR types (`CE.typed`). -/
partial def exprE (mode : Mode) {Γ : List Ty} {t : Ty} : Exp Γ t → List (List CE) → M (Array String × List CE)
  | .var i, ns => do
    let vs := ns.getD (Var.idx i) []
    modify fun st => { st with used := vs.foldl (fun u v => u.insert v.s) st.used }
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
  | .lt a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [binE "<" a b])
  | .lt64 a b, ns => do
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
    modify ({ · with fma := true })
    return (s1 ++ s2 ++ s3, [{ s := s!"mathri_fmaf({a.s}, {b.s}, {c.s})" }])
  | .fma64 a b c, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    let (s3, c) ← exprE none c ns
    let c ← one c
    modify ({ · with fma := true })
    return (s1 ++ s2 ++ s3, [{ s := s!"mathri_fma({a.s}, {b.s}, {c.s})" }])
  | .neg a, ns | .neg64 a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"-{unary a}" }])
  | .abs a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_fabsf({a.s})" }])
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
    return (s1, [{ s := s!"mathri_f2d({a.s})" }])
  | .rnd a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_d2f({a.s})" }])
  | .cvt a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_i2f({a.s})" }])
  | .cvt64 a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_i2d({a.s})" }])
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
  | @Exp.ult _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← ibit n "<" a b])
  | @Exp.eq _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [← ibit n "==" a b])
  | .bconst b, _ => return (#[], [{ s := if b then "1" else "0" }])
  | .isRn, _ => return (#[], [{ s := "mathri_is_rn()" }])
  | .expect c v, ns => do
    let (s1, c) ← exprE none c ns
    let c ← one c
    return (s1, [{ s := s!"mathri_expect({c.s}, {if v then 1 else 0})" }])
  | @Exp.umulhi _ n a b, ns => do
    -- the high half of the double-width product: through `uint64_t` for 32-bit words
    liftM (m := Except String) (wordC n)
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    if n = 32 then
      let p := s!"(uint64_t){unary a} * {paren "*" true false b}"
      return (s1 ++ s2, [{ s := s!"(uint32_t)(({p}) >> 32)" }])
    return (s1 ++ s2, [{ s := s!"mathri_umulhi64({a.s}, {b.s})" }])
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
  | @Exp.table _ n nm ws i, ns => do
    let len := ws.length
    if len = 0 ∨ len &&& (len - 1) ≠ 0 then
      throw s!"table of {len} entries: the length must be a power of two"
    liftM (m := Except String) (wordC n)
    -- entries in the narrowest type that holds them: then of a type below the word's (`CE.typed`)
    let vs := ws.map (·.toNat)
    let w := tabWidth n vs true
    -- no mask where the index is below the length (`maxBy`)
    if (← maxBy (·.s) i ns) < len then
      -- `r + k` does not wrap there: entry `k` from `r` on, which is one address for a whole row
      if let some (r, k) := Lower.sumOf i then
        if k ≠ 0 then
          let (s1, r) ← exprE none r ns
          let r ← one r
          let v ← table nm w len vs
          return (s1, [{ s := s!"({(binE "+" { s := v } r).s})[{natLit k.toNat}]", typed := w = n }])
      let (s1, i) ← exprE none i ns
      let i ← one i
      let v ← table nm w len vs
      return (s1, [{ s := s!"{v}[{i.s}]", typed := w = n }])
    -- the mask keeps less than 32 bits, so a 64-bit word's low word goes without its cast
    let (s1, i) ← match i with
      | .trunc a => exprE none a ns
      | i => exprE none i ns
    let i ← one i
    let v ← table nm w len vs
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
    if let (.bool, [a1], [b1]) := (t, a, b) then
      -- between truth values at hand
      if noCode s2 && noCode s3 && !a1.s.contains ' ' && !b1.s.contains ' ' then
        return (s1, [{ s := s!"{if c.op == "?:" then s!"({c.s})" else c.s} ? {a1.s} : {b1.s}", op := "?:" }])
    -- run only the arm taken, assigning a local per component
    let vs ← t.leaves.mapM fun _ => fresh
    let mut decls := #[]
    for (ty, v) in t.leaves.zip vs do decls := decls.push s!"{← tyM ty} {v};"
    let asg (xs : List CE) : Array String := ((vs.zip xs).map fun (v, x) => s!"{v} = {x.s};").toArray
    return (s1 ++ decls ++ #[s!"if ({c.s}) \{"] ++ indent (s2 ++ asg a) ++ #["} else {"] ++
      indent (s3 ++ asg b) ++ #["}"], vs.map ({ s := · }))
  | .note n e, ns => do
    let c ← noteLines n e.startsNote
    let (s1, r) ← finE mode (← exprE mode e ns)
    return (c ++ s1, r)
  | .prim p args, ns => do
    if p.name.isEmpty || !p.name.all (fun c => c.isAlphanum || c == '_') then
      throw s!"primitive '{p.name}' is not a C identifier"
    let (s1, xs) ← exprE none args ns
    return (s1, [{ s := s!"mathri_{p.name}({", ".intercalate (xs.map (·.s) ++ p.imms.map natLit)})" }])
  | @Exp.let_ _ s _ nm e body, ns => do
    -- A binding the body does not read is dropped below, once the body is printed: testing first
    -- with `uses` costs a walk of the body at every `let`, quadratic in a long program.
    let vs ← nameVars nm s.leaves.length
    if let (.bv _, [v]) := (s, vs) then noteMax v (← maxBy (·.s) e ns)
    let (s2, r) ← finE mode (← exprE mode body (vs.map ({ s := · }) :: ns))
    let used := (← get).used
    if !vs.any used.contains then return (s2, r)
    let old := (← get).autos
    let (s1, es) ← exprE none e ns
    let mut s1 := s1
    let mut decls := #[]
    let mut ren := #[]
    for (ty, v, x) in s.leaves.zip (vs.zip es) do
      if used.contains v then
        -- a variable of the printer's own that `e` ends in gets the name instead of a copy
        if (← get).autos.contains x.s && !old.contains x.s && (es.filter (·.s == x.s)).length = 1 then
          s1 := s1.map (replaceIdent x.s v)
          ren := ren.push (x.s, v)
          modify fun st => { st with autos := st.autos.erase x.s }
        else decls := decls.push s!"const {← tyM ty} {v} = {x.s};"
    -- the other components may read it too
    return (s1 ++ decls.map (replaceIdents ren) ++ s2, r)
  | @Exp.unpack _ ts _ e body nms, ns => do
    if !nms.isEmpty && nms.length != ts.length then
      throw s!"{nms.length} names for a tuple of {ts.length} components: {nms}"
    if !(List.range ts.length).any (uses body) then
      return ← finE mode (← exprE mode body
        ((split ts ((Ty.leavesL ts).map fun _ => ({ s := "?" } : CE))).reverse ++ ns))
    let old := (← get).autos
    -- what `e` reads counts only if `e` stays: kept apart until the body is printed
    let outer := (← get).used
    modify fun st => { st with used := {} }
    let (s1, es) ← exprE none e ns
    let read := (← get).used
    modify fun st => { st with used := outer }
    let mut s1 := s1
    -- a component that is not a name of its type gets one, so that it is computed once; so does a
    -- component of a call's result, if the program has a name for it
    let mut xs : Array CE := #[]
    let mut fresh_ := #[]
    let mut ren := #[]
    for (ty, x, nm) in (Ty.leavesL ts).zip (es.zip (leafNames ts nms)) do
      if !nm.isEmpty && (← get).autos.contains x.s && !old.contains x.s && (es.filter (·.s == x.s)).length = 1 then
        let v ← nameVar nm
        s1 := s1.map (replaceIdent x.s v)
        ren := ren.push (x.s, v)
        modify fun st => { st with autos := st.autos.erase x.s }
        xs := xs.push { x with s := v }
      else if isAtom x.s && x.typed && x.lit.isNone && (nm.isEmpty || !x.s.contains '.') then xs := xs.push x
      else
        let v ← nameVar nm
        xs := xs.push { s := v }
        fresh_ := fresh_.push (ty, v, x)
    let (s2, r) ← finE mode (← exprE mode body ((split ts xs.toList).reverse ++ ns))
    -- a call whose results are read only by what was dropped goes, too, as an unread `let` does
    if es.all (fun x => x.lit.isNone && x.s.contains '.') && !es.isEmpty && !xs.any ((← get).used.contains ·.s) then return (s2, r)
    modify fun st => { st with used := read.fold (·.insert ·) st.used }
    let used := (← get).used
    let mut decls := #[]
    for (ty, v, x) in fresh_ do
      if used.contains v then decls := decls.push s!"const {← tyM ty} {v} = {x.s};"
    -- the other components may read a variable that got a name
    decls := decls.map (replaceIdents ren)
    -- a component the arms of a conditional assign and nothing reads: not an unused variable to C
    for (ty, x) in (Ty.leavesL ts).zip xs.toList do
      if !used.contains x.s && s1.contains s!"{← tyM ty} {x.s};" then
        decls := decls.push s!"(void){x.s};"
    return (s1 ++ decls ++ s2, r)
  | .tnil, _ => if mode.isSome then throw "a function returning no value" else return (#[], [])
  | .tcons a b, ns => do
    let (s1, a) ← exprE none a ns
    let (s2, b) ← exprE none b ns
    return (s1 ++ s2, a ++ b)
  | @Exp.call _ ps t name hint body args params, ns => do
    let (s1, xs0) ← exprE none args ns
    if let some f := publicCR? name then
      -- a correctly rounded real program (`Mathri.Complex.call1`): a call of its public name
      if body.hasFail then modify ({ · with failsPub := true })
      let v ← fresh
      let stmts := s1.push s!"const {← tyM t} {v} = {f}({", ".intercalate (xs0.map (·.s))});"
      if mode.isSome then return (stmts.push (← ret mode [v]), [])
      return (stmts, [{ s := v }])
    -- any other helper: the prefix is the printer's (`funDef`), written or not; a whole program
    -- called by another is a function on the parts, apart from its public name
    let name := if name.startsWith "mathri_" then
        let n := (name.drop 7).toString
        if ((n.splitOn "_").getLast?.getD "").startsWith "p" && (n.splitOn "_").length == 2
        then n ++ "_parts" else n
      else name
    let (cname, isTup, fails) ← funDef ps t name hint body
      (fun m body ns' => do
        let (st, r) ← exprE m body (ns'.map (·.map ({ s := · })))
        return (st, r.map (·.s))) params
    let rty ← if isTup then pure s!"struct {cname}_r" else tyM t
    -- the call (a function that can fail is given the name of the public function)
    let c := s!"{cname}({", ".intercalate ((if fails then ["mathri_fn"] else []) ++ xs0.map (·.s))})"
    if mode.isSome && !isTup then return (s1.push s!"return {c};", [])
    let v ← if isTup then nameVar "res" else fresh
    let (stmts, r) := if isTup then
        (s1.push s!"const {rty} {v} = {c};", (List.range t.leaves.length).map (s!"{v}.r{·}"))
      else (s1.push s!"const {rty} {v} = {c};", [v])
    if mode.isSome then return (stmts.push (← ret mode r), [])
    return (stmts, r.map ({ s := · }))
  | @Exp.fail _ ps t args, ns => do
    let (s1, xs) ← exprE none args ns
    modify ({ · with fails := true })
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

/-- `MATHRI_M4`: whether the public names run the programs chosen for the Apple M4
(`Registry.Fam.ladderM4`), not those chosen for x86-64, the default everywhere else; for `mathri.h`.
`-DMATHRI_M4=0` tests the default choice on an Apple processor, `-DMATHRI_M4=1` the M4's elsewhere
(e.g. on Linux in a virtual machine on the M4). -/
def m4Macro : String := "#ifndef MATHRI_M4
#if defined(__APPLE__) && defined(__aarch64__)
#define MATHRI_M4 1
#else
#define MATHRI_M4 0
#endif
#endif
"

/-- `MATHRI_IMPLS`: whether the programs are visible (`mathri_impl_…`) and enumerated
(`mathri_impls`, `mathri_exports`), for the tests; for `mathri.h`. -/
def implsMacro : String := "#ifndef MATHRI_IMPLS
#define MATHRI_IMPLS 0
#endif
"

/-- The C name of a program: `mathri_sinf_p3` → `mathri_impl_sinf_p3`. Only the public names
(`MathriEmit`) call it. -/
def implName (name : String) : String := "mathri_impl_" ++ (name.drop 7).toString

/- The C the printed programs stand on, written by hand in `c/` (not printed here): `c/prelude.h`
(the build contract, the rounding-mode guard and its cold paths, the flags, `mathri_bits`,
`mathri_sqrt`, the declaration of `mathri_fail`), `c/tables.h` (`MATHRI_HIDDEN`) and
`c/shared/fail.c` (`mathri_fail`). -/

/-- The parameter names of a program of `n` arguments: `x`, `x`, `y`, or `x`, `y`, `z`. -/
def params (n : Nat) : List String := ["x", "y", "z"].take n

/-- A program's C signature: one argument, two or three of one type, or one and an `int64_t` (`pown`). A public
name may take the integer first, and then an `int32_t`, C's `int` (`intl`: `jn`, `Mathri.Family.intFirst`); its
program takes it last, sign-extended to an `int64_t`. -/
inductive Sig | one | two | int | three | intl
  deriving BEq, Inhabited

/-- The signature of a program of `n` arguments, the second an integer when `intArg`. -/
def Sig.of (n : Nat) (intArg : Bool) : Sig :=
  if intArg then .int else if n = 1 then .one else if n = 2 then .two else .three

/-- The signature of the program behind a public name. -/
def Sig.prog : Sig → Sig
  | .intl => .int
  | s => s

/-- The parameters, in the order of the program. -/
def Sig.params : Sig → List String
  | .one => ["x"]
  | .two => ["x", "y"]
  | .int | .intl => ["x", "n"]
  | .three => ["x", "y", "z"]

/-- `T x`, `T x, T y`, `T x, T y, T z`, `T x, I n` or `I n, T x`. -/
def Sig.decl (s : Sig) (T I : String) : String :=
  ", ".intercalate <| match s with
    | .one => [s!"{T} x"]
    | .two => [s!"{T} x", s!"{T} y"]
    | .int => [s!"{T} x", s!"{I} n"]
    | .intl => [s!"{I} n", s!"{T} x"]
    | .three => [s!"{T} x", s!"{T} y", s!"{T} z"]

/-- `x`, `x, y`, `x, y, z` or `x, n`: the arguments of a call of the program. -/
def Sig.args (s : Sig) : String := ", ".intercalate s.params

/-- Its code in `mathri_impl.args`: 1, 2, 3 for an integer second argument, 4 for three arguments, 5 for an
integer that the public names take first, as an `int32_t`. -/
def Sig.code : Sig → Nat
  | .one => 1
  | .two => 2
  | .int => 3
  | .three => 4
  | .intl => 5

/-- The suffix of the macros of a signature: none, `_2`, `_n`, `_3`, `_nl`. -/
def Sig.sfx : Sig → String
  | .one => ""
  | .two => "_2"
  | .int => "_n"
  | .three => "_3"
  | .intl => "_nl"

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
      ("static MATHRI_NOINLINE MATHRI_UNUSED", name ++ "__n",
        s!"MATHRI_IMPL {rty} {name}({", ".intercalate pdecl}) \{\n" ++
        s!"  return {name}__n(\"{name}\", {", ".intercalate ps});\n}\n")
    else ("MATHRI_IMPL", name, "")
  let two := if ps.length = 2 then (if ity.isSome then "I2" else "2") else if ps.length = 3 then "3" else ""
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

/-- Whether an expression reads no variable of its context (of `n` variables). -/
def closedIn {Γ : List Ty} {t : Ty} (e : Exp Γ t) (n : Nat) : Bool := (List.range n).all (!uses e ·)

/-- `act` printed with pools of constants of its own (`sk`, `dk` empty on entry, restored after), and
those pools. -/
def ownPools {α : Type} (act : M α) : M (α × Array String × Array String) := do
  let st ← get
  set { st with sk := #[], dk := #[] }
  let r ← act
  let st' ← get
  set { st' with sk := st.sk, dk := st.dk }
  return (r, st'.sk, st'.dk)

/-- The body of a public function in tail position (`tail`). A choice at the top on a condition
that reads no variable (the test of round-to-nearest-even of `Mathri.F32.Dual`, `rneIR`: one of
two whole programs runs) loads each arm's constants inside the arm (its own `skPool`), so that the
program that runs reads only its own. -/
def bodyLines {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ns : List (List String)) (m : Mode) :
    M (Array String) := do
  match e with
  | .ite c a b =>
    if !closedIn c Γ.length then return ← tail e ns m
    let (s1, cs) ← exprE none c (ns.map (·.map ({ s := · })))
    let c ← one cs
    let arm (x : Exp Γ t) : M (Array String) := do
      let (ls, sk, dk) ← ownPools (tail x ns m)
      return skPool sk dk ls ++ ls
    let ta ← arm a
    let tb ← arm b
    return s1 ++ #[s!"if ({c.s}) \{"] ++ indent ta ++ #["} else {"] ++ indent tb ++ #["}"]
  | _ => tail e ns m

/-- The definition of a public function `rty name(aty x, …)` of the parameters `ps`, behind the
rounding-mode guard (`guarded`), and the functions it calls that `funs` does not hold yet. The
body's context holds the parameters last to first (`v# 0` is the last, as `call` binds them). A
tuple result is returned as `struct rty` (`rty` the tag of a typedef'd struct). -/
def defn {Γ : List Ty} {t : Ty} (rty name : String) (ps : List String) (prog : Exp Γ t)
    (funs : Funs) (aty : String := rty) (intArg : Bool := false) (tabs : TabNames := {}) :
    Except String (Printed × Funs) := do
  let m : Mode := some (match t with | .tup _ => rty | _ => "")
  let body := Lower.lower prog
  -- an integer parameter `n` (an `int64_t`) is read as the word `n_u`
  let names := if intArg then ps.dropLast ++ ps.getLast?.toList.map (· ++ "_u") else ps
  let (lines, st) ← (bodyLines body (names.reverse.map ([·])) m).run
    { funs, tabs, taken := Std.HashSet.ofList (ps ++ names) }
  let conv := if intArg then ps.getLast?.toList.map fun n => s!"const uint64_t {n}_u = (uint64_t){n};"
    else []
  let lines := tidy (skPool st.sk st.dk lines ++ conv.toArray ++ lines)
  return (⟨newFuns st.funs funs.size,
    guarded rty name aty ps lines (st.fails || st.failsPub) (ity := if intArg then some "int64_t" else none),
    st.refs⟩, st.funs)

/-- One `float name(float x)` definition. -/
def fn1 (f : Fn1) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "float" f.name (params 1) f.body funs (tabs := tabs)

/-- One `double name(double x)` definition. -/
def fn1d (f : Fn1D) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "double" f.name (params 1) f.body funs (tabs := tabs)

/-- One `float name(float x, float y)` definition. -/
def fn2 (f : Fn2) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "float" f.name (params 2) f.body funs (tabs := tabs)

/-- One `double name(double x, double y)` definition. -/
def fn2d (f : Fn2D) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "double" f.name (params 2) f.body funs (tabs := tabs)

/-- One `float name(float x, float y, float z)` definition. -/
def fn3 (f : Fn3) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "float" f.name (params 3) f.body funs (tabs := tabs)

/-- One `double name(double x, double y, double z)` definition. -/
def fn3d (f : Fn3D) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "double" f.name (params 3) f.body funs (tabs := tabs)

/-- One `float name(float x, int64_t n)` definition. -/
def fn2n (f : Fn2N) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "float" f.name Sig.int.params f.body funs (intArg := true) (tabs := tabs)

/-- One `double name(double x, int64_t n)` definition. -/
def fn2nd (f : Fn2ND) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "double" f.name Sig.int.params f.body funs (intArg := true) (tabs := tabs)

/-- One `mathri_f32_in name(float x)` definition: the interval `[lo, hi]`; or the pair `res`. -/
def fn1i (f : Fn1I) (funs : Funs := #[]) (tabs : TabNames := {}) (res : String := "in") :
    Except String (Printed × Funs) :=
  defn s!"mathri_f32_{res}" f.name (params 1) f.body funs "float" (tabs := tabs)

/-- One `mathri_f32_in name(float x, float y)` definition: the interval `[lo, hi]`. -/
def fn2i (f : Fn2I) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "mathri_f32_in" f.name (params 2) f.body funs "float" (tabs := tabs)

/-- One `mathri_f32_in name(float x, float y, float z)` definition: the interval `[lo, hi]`. -/
def fn3i (f : Fn3I) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "mathri_f32_in" f.name (params 3) f.body funs "float" (tabs := tabs)

/-- One `mathri_f32_in name(float x, int64_t n)` definition: the interval `[lo, hi]`. -/
def fn2ni (f : Fn2NI) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "mathri_f32_in" f.name Sig.int.params f.body funs "float" (intArg := true) (tabs := tabs)

/-- One `mathri_f64_in name(double x, int64_t n)` definition: the interval `[lo, hi]`. -/
def fn2ndi (f : Fn2NDI) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "mathri_f64_in" f.name Sig.int.params f.body funs "double" (intArg := true) (tabs := tabs)

/-- One `mathri_f64_in name(double x, double y)` definition: the interval `[lo, hi]`. -/
def fn2di (f : Fn2DI) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn "mathri_f64_in" f.name (params 2) f.body funs "double" (tabs := tabs)

/-- One `mathri_f64_in name(double x)` definition: the interval `[lo, hi]`; or the pair `res`. -/
def fn1di (f : Fn1DI) (funs : Funs := #[]) (tabs : TabNames := {}) (res : String := "in") :
    Except String (Printed × Funs) :=
  defn s!"mathri_f64_{res}" f.name (params 1) f.body funs "double" (tabs := tabs)

end Mathri.Emit
