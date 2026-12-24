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
  so `ofBits64 (w ^ 0x8000…)` prints as `-mathri_double(w)`.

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
printed first, so a chain of dead lets goes as a whole). A table becomes a `static const` array
of the file, one per distinct table, its entries in the narrowest unsigned type that holds them
(`table`); the pools of binary32 and binary64 constants that are not cheap to write in place are
`static const` arrays at the top of the function (`f32K`, `f64K`). A conditional whose arms are
cheap (`cheap`, `cheapMax`: a few operations on words, signs and bit casts) is a select, also where
it is nested or yields a tuple: `mathri_sel…` of `c/prelude.h`, which is the target's select
instruction and never a branch, whatever the compiler. On a comparison it takes the operands and
compares itself (`selE`), so a `let` of a comparison is not a local but the comparison, repeated
where it is read (`isCmp`). Any other conditional, and one whose condition the program calls
predictable (`expect`) or that is (a test for a subnormal operand, `isTiny`; a choice that gives a NaN,
`isNaNK`), is `if`/`else`, with a `return` in each arm in tail position and otherwise
assigning a local, so that only the arm taken does its work (every node is pure, so the choice
changes the work done, not the result). In a slow path (`Inline.cold`; not
in its `Inline.dontCare` helpers, whose choices may be on bits nothing predicts, such as those of a
quotient) neighbouring cheap choices on
one condition are one `if` (`mergeSel`), and one alone is a select.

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

/-- Mix a list of hashes. -/
def mixs (hs : List UInt64) : UInt64 := hs.foldl mixHash 7

/-- A structural hash of an expression, called functions' bodies included. `funDef` compares it in
place of the printed text when the file has a function of that name already, so that each body is
printed once. It covers everything the C depends on: nodes, constants, word widths, shift
amounts, variables, names, hints and flags. -/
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
  | @Exp.table _ n ws i => mixs [31, i.fp, hash n, hash (ws.map (·.toNat))]
  | .cvt a => mixs [32, a.fp]
  | .lt a b => mixs [33, a.fp, b.fp]
  | .lt64 a b => mixs [34, a.fp, b.fp]
  | .ite c a b => mixs [35, c.fp, a.fp, b.fp]
  | .let_ a b => mixs [36, a.fp, b.fp]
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
  | .unpack a b => mixs [55, a.fp, b.fp]
  | @Exp.call _ ps t name hint body args =>
    mixs [56, body.fp, args.fp, hash name, hash (reprStr hint ++ reprStr ps ++ reprStr t)]
  | .fail a => mixs [57, a.fp]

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
  /-- For a function, the structural hash of its IR body (`Exp.fp`), its parameters and its hint:
  the same name with another key is an error. -/
  key : UInt64 := 0

/-- The attributes of a function, after `static` (the empty string for a table). -/
def Fun.attr (f : Fun) : String := match f.hint with
  | some .hot => "inline MATHRI_ALWAYS_INLINE MATHRI_UNUSED "
  | some .cold => "MATHRI_NOINLINE MATHRI_COLD MATHRI_UNUSED "
  | some .dontCare => "MATHRI_UNUSED "
  | none => "MATHRI_UNUSED "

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
  /-- The scalar printer's named right shifts of names: what is shifted, and by how much (`lowOf`). -/
  shr : Std.HashMap String (String × Nat) := {}
  /-- The vector printer's masks of 64-bit lanes (`mv_mdxL`), by name or expression; every other
  mask is of 32-bit lanes (`mv_mxL`). -/
  md : Std.HashSet String := {}
  /-- The scalar printer's pool of binary32 constants of the function: their literals (`f32K`). -/
  sk : Array String := #[]
  /-- The scalar printer's pool of binary64 constants of the function: their literals (`f64K`). -/
  dk : Array String := #[]
  /-- The function being printed is a slow path (`Inline.cold`): neighbouring choices on one
  condition are one branch (`mergeSel`). -/
  cold : Bool := false
  /-- The scalar printer's names of what has a name already: a word that is another one, or the word
  of a float (`rootOf`). -/
  same : Std.HashMap String String := {}
  /-- The scalar printer's bounds on words, from the branches around the code being printed: the word
  (`rootOf`), its least and its largest value (`decided`). -/
  known : List (String × Nat × Nat) := []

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

/-- A comparison as the selects of `c/prelude.h` take it, `mathri_selT_OPK(x, y, a, b)`: the operation
and the type of its operands (`ltf`, `ltd`, `lt32`, `lt64`, `eq32`, `eq64`), and the operands. The
test of a word's sign bit is `pos32` or `pos64`, true if it is clear, `y` empty. -/
structure Cmp where
  op : String
  x : String
  y : String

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
  /-- The comparison it is, so that a choice on it compares and selects in one (`selE`). -/
  cmp : Option Cmp := none
  /-- The value the program says it usually has (`expect`): a choice on it is an `if`. -/
  usual : Option Bool := none
  /-- The variables it reads, for a comparison put where its variable stood (`inlineCmp`). -/
  deps : Std.HashSet String := {}
  /-- For a value given the sign of a word (`mathri_xsgnT_K(v, w)`): `T_K`, `v` and `w`. -/
  sgn : Option (String × String × String) := none
  /-- For a select: its condition, as text and as a comparison, and its two arms (`choice`). -/
  pick : Option (String × Option Cmp × String × String) := none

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
  | @Exp.umulhi _ n a b, ns => return (← maxBy nm a ns) * (← maxBy nm b ns) / 2 ^ n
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

/-- The name of a variable of one component. -/
def nameOf {Γ : List Ty} {t : Ty} : Exp Γ t → List (List CE) → Option String
  | .var i, ns => match ns.getD (Var.idx i) [] with | [v] => some v.s | _ => none
  | _, _ => none

/-- `k` if `a - b` is the low `k` bits of the 64-bit word `a`, `32 < k`: `b` is `(a >> k) << k`, the
shift possibly named before. As `&` with a constant it needs `mathri_low64`, and compilers see it. -/
def lowOf {Γ : List Ty} (n : Nat) (a b : Exp Γ (.bv n)) (ns : List (List CE)) : M (Option Nat) := do
  let some v := nameOf a ns | return none
  let .shl e k := b | return none
  if n ≠ 64 || k ≤ 32 then return none
  let sh := match e with
    | .shr x j => (nameOf x ns).map (·, j)
    | _ => none
  let sh := sh <|> ((nameOf e ns).bind (← get).shr.get?)
  return if sh == some (v, k) then some k else none

/-- A shift of a word of `n` bits by the word `k`, modulo `n`: `k` goes unmasked when its largest
value `m` (`maxBy`) is below `n`. -/
def shiftV (n : Nat) (o : String) (a k : CE) (m : Nat) : M CE := do
  liftM (m := Except String) (wordC n)
  if n &&& (n - 1) ≠ 0 then throw s!"variable shift of a {n}-bit word"
  let k := if m < n then k else binE "&" k { s := toString (n - 1), typed := false, lit := some (n - 1) } (typed := k.typed)
  return binE o (typedAs n a) k

def indent (xs : Array String) : Array String := xs.map ("  " ++ ·)

/-- Whether `e` is the constant NaN, or has one among its components. A program gives it for an
invalid operand, or for a value it could not decide: the choice that gives it is predictable, so it
is an `if`, and the result does not wait for its condition. -/
def isNaNK {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .f32 w => decide (0x7f800000 < w % 2 ^ 31)
  | .f64 w => decide (0x7ff0000000000000 < w % 2 ^ 63)
  | .ofBits (.word w) => decide (0x7f800000 < w.toNat % 2 ^ 31)
  | .ofBits64 (.word w) => decide (0x7ff0000000000000 < w.toNat % 2 ^ 63)
  | .tcons a b => isNaNK a || isNaNK b
  | _ => false

/-- Whether `e` is a constant. -/
def isConstK {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .f32 _ | .f64 _ | .word _ | .ofBits (.word _) | .ofBits64 (.word _) => true
  | .tcons a b => isConstK a && isConstK b
  | .tnil => true
  | _ => false

/-- The operations of an expression that costs little and that nothing forbids to evaluate where its
value is not used, `none` for any other: no call, table, multiplication or floating-point arithmetic
or comparison (they raise flags), only words, bit casts, signs and choices among such. A choice
between two such arms is printed as a select (`mathri_sel…`), never as an `if`. -/
def cheap {Γ : List Ty} {t : Ty} : Exp Γ t → Option Nat
  | .var _ | .f32 _ | .word _ | .f64 _ | .tnil | .bconst _ => some 0
  | .xor a b | .and a b | .or a b | .iadd a b | .isub a b | .ult a b | .eq a b =>
    return (← cheap a) + (← cheap b) + 1
  | .tcons a b | .let_ a b => return (← cheap a) + (← cheap b)
  | .neg a | .abs a | .neg64 a | .bits a | .ofBits a | .bits64 a | .ofBits64 a | .shl a _ | .shr a _
  | .zext a | .trunc a => return (← cheap a) + 1
  | .ite c a b => if isNaNK a || isNaNK b then none else
    return (← cheap c) + (← cheap a) + (← cheap b) + 1
  | _ => none

/-- The most operations the two arms of a choice printed as a select may have together. -/
def cheapMax : Nat := 8

/-- The select of `c/prelude.h` for a component of type `t`, if there is one. -/
def selName : Ty → Option String
  | .f32 => some "mathri_self"
  | .f64 => some "mathri_seld"
  | .bv 32 => some "mathri_sel32"
  | .bv 64 => some "mathri_sel64"
  | _ => none

/-- The comparison of two `n`-bit words for a select, if there is one of that width. -/
def wcmp (op : String) (n : Nat) (x y : CE) : Option Cmp :=
  if n != 32 && n != 64 then none
  else if op == "lt" && (y.s == s!"UINT64_C({natLit (2 ^ (n - 1))})" || y.lit == some (2 ^ (n - 1))) then
    some ⟨s!"pos{n}", x.s, ""⟩
  else some ⟨s!"{op}{n}", x.s, y.s⟩

/-- A C expression that is a name or a member of one: copying it costs nothing. -/
def isAtom (x : String) : Bool := !x.isEmpty && x.all fun c => c.isAlphanum || c == '_' || c == '.'

/-- The choice `c ? x : y` as the select `f` (`selName`): on a comparison, of its operands. The larger
or the smaller of two numbers, a value or its negation, and a choice on a word's parity have forms
of their own, shorter on x86. -/
def selE1 (f : String) (c x y : CE) : CE :=
  let t := (f.drop "mathri_sel".length).toString
  let float := t == "f" || t == "d"
  let general : CE := match c.cmp with
    | some ⟨op, u, ""⟩ => { s := s!"{f}_{op}({u}, {x.s}, {y.s})" }
    | some k => { s := s!"{f}_{k.op}({k.x}, {k.y}, {x.s}, {y.s})" }
    | none => { s := s!"{f}({c.s}, {x.s}, {y.s})" }
  match c.cmp with
  | none => general
  | some ⟨op, u, v⟩ =>
    let neg (a b : CE) : Bool := float && isAtom b.s && a.s == s!"-{b.s}"
    if v.isEmpty then
      let k := op.drop "pos".length
      let xsgn (v : String) : CE := { s := s!"mathri_xsgn{t}_{k}({v}, {u})", sgn := some (s!"{t}_{k}", v, u) }
      if neg y x || neg x y then xsgn x.s
      else general
    else if float && op == s!"lt{t}" && x.s == v && y.s == u then { s := s!"mathri_max{t}({u}, {v})" }
    else if float && op == s!"lt{t}" && x.s == u && y.s == v then { s := s!"mathri_min{t}({u}, {v})" }
    else if op.startsWith "eq" && v == "0" && u.endsWith " & 1" && isAtom (u.dropEnd 4).toString then
      { s := s!"{f}_even{op.drop 2}({u.dropEnd 4}, {x.s}, {y.s})" }
    else if neg x y then { s := s!"mathri_neg{t}_{op}({u}, {v}, {y.s})" }
    else if neg y x then { s := s!"mathri_neg{t}_{op}({u}, {v}, {y.s})" }
    else general

/-- `selE1`; of two values given the sign of one word, the choice first and then the sign, once. -/
def selE (f : String) (c x y : CE) : CE :=
  match x.sgn, y.sgn with
  | some (k, a, w), some (k', b, w') =>
    if k == k' && w == w' then
      { s := s!"mathri_xsgn{k}({(selE1 f c { s := a } { s := b }).s}, {w})" }
    else selE1 f c x y
  | _, _ => selE1 f c x y

/-- Whether `e` is a comparison: its variable stands for the comparison itself, repeated where it is
read, so that each select compares its operands (`selE`). They get names (`cmpAtom`). -/
def isCmp {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .lt _ _ | .lt64 _ _ | .ult _ _ | .eq _ _ => true
  | _ => false

/-- Whether `e` is the negation of a variable: it is written where it is read, so that a choice
between a value and its negation shows as one (`selE`). -/
def isNegVar {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .neg (.var _) | .neg64 (.var _) => true
  | _ => false

/-- What a choice on `e` is told of it (`expect`). -/
def usualOf {Γ : List Ty} {t : Ty} : Exp Γ t → Option Bool
  | .expect _ v => some v
  | _ => none

/-- Whether a comparison asks if a word is below the smallest normal number of its format: a test for
a subnormal operand, predictable as `expect` is. -/
def isTiny (c : CE) : Bool :=
  match c.cmp with
  | some ⟨"lt64", _, y⟩ => y == s!"UINT64_C({natLit (2 ^ 52)})"
  | some ⟨"lt32", _, y⟩ => y == natLit (2 ^ 23)
  | _ => false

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
  | .trunc a, n | .table _ a, n | .cvt a, n | .ext a, n | .rnd a, n | .bits64 a, n
  | .ofBits64 a, n | .cvt64 a, n | .neg64 a, n | .sqrt a, n | .sqrt64 a, n
  | .opq64 a, n | .expect a _, n => uses a n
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

/-- Whether the name `v` occurs in the C text `s`. -/
def names (s v : String) : Bool :=
  (s.splitOn v).length > 1 &&
    ((s.map fun c => if c.isAlphanum || c == '_' then c else ' ').splitOn " ").contains v

/-- A choice of a slow path, as `choice` leaves it among the statements for `mergeSel`: the type and
the name it defines, the condition, the select, and the two arms. -/
structure Pend where
  ty : String
  v : String
  c : String
  sel : String
  x : String
  y : String

/-- The line that stands for a choice of a slow path until `mergeSel`: its fields after a mark that
no C line has. -/
def Pend.line (p : Pend) : String := "\x01".intercalate ["", p.ty, p.v, p.c, p.sel, p.x, p.y]

/-- The choice a line stands for, and the line's indentation. -/
def Pend.of? (l : String) : Option (String × Pend) :=
  match l.splitOn "\x01" with
  | [ind, ty, v, c, sel, x, y] => some (ind, { ty, v, c, sel, x, y })
  | _ => none

/-- Neighbouring choices, as C: several on one condition are one `if` that assigns them all, and one
alone is a select. -/
def Pend.print (ind : String) (ps : Array Pend) : Array String :=
  if h : ps.size = 0 then #[] else
  if ps.size = 1 then #[s!"{ind}const {ps[0].ty} {ps[0].v} = {ps[0].sel};"] else
    ps.map (fun p => s!"{ind}{p.ty} {p.v};") ++ #[s!"{ind}if ({ps[0].c}) \{"] ++
      ps.map (fun p => s!"{ind}  {p.v} = {p.x};") ++ #[s!"{ind}} else \{"] ++
      ps.map (fun p => s!"{ind}  {p.v} = {p.y};") ++ #[s!"{ind}}"]

/-- Print the choices of a slow path (`Pend`) among its statements `ls`. Those that follow each other
on the same condition, none reading another, become one `if`, a branch: in the word programs a
choice between two numbers is one per limb, and as many selects cost more than the branch, which a
slow path seldom mispredicts often enough to matter. A name that only renames a choice
(`const T w = v;`) takes its place. -/
def mergeSel (ls : Array String) : Array String := Id.run do
  let mut out := #[]
  let mut ind := ""
  let mut run : Array Pend := #[]
  for l in ls do
    if let some (i, p) := Pend.of? l then
      let joins := match run[0]? with
        | some q => i == ind && p.c == q.c && !run.any fun q => names p.x q.v || names p.y q.v
        | none => false
      if !joins then
        out := out ++ Pend.print ind run
        run := #[]
      ind := i
      run := run.push p
    else
      if let some p := run.back? then
        let pre := s!"{ind}const {p.ty} "
        let post := s!" = {p.v};"
        if l.startsWith pre && l.endsWith post then
          let w := ((l.drop pre.length).dropEnd post.length).toString
          if isAtom w then
            run := run.pop.push { p with v := w }
            continue
      out := (out ++ Pend.print ind run).push l
      run := #[]
  return out ++ Pend.print ind run

/-- The value of a word literal as printed (`natLit`, with `UINT64_C` or not). -/
def litVal (s : String) : Option Nat :=
  let s := if s.startsWith "UINT64_C(" then ((s.drop 9).dropEnd 1).toString else s
  if s.startsWith "0x" then
    (s.drop 2).toString.toList.foldlM (init := 0) fun n c =>
      if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none
  else s.toNat?

/-- The first name of the word printed as `x`, through the names given to it again and those of a
float's word: two words with one root are equal. -/
def rootOf (same : Std.HashMap String String) (x : String) : String :=
  let name (x : String) := same.getD x x
  match ["mathri_bits(", "mathri_bits64("].find? (fun f => x.startsWith f) with
  | some f => s!"{f}{name ((x.drop f.length).dropEnd 1).toString})"
  | none => name x

/-- What a comparison of a word with a constant says of the word: its root, and the bounds where the
comparison is true and where it is false. -/
def boundsOf (same : Std.HashMap String String) (c : Cmp) :
    Option (String × (Nat × Nat) × (Nat × Nat)) := do
  let top := if c.op.endsWith "64" then 2 ^ 64 - 1 else 2 ^ 32 - 1
  if c.op == "pos32" || c.op == "pos64" then
    return (rootOf same c.x, (0, top / 2), (top / 2 + 1, top))
  if c.op == "lt32" || c.op == "lt64" then
    match litVal c.x, litVal c.y with
    | none, some k => return (rootOf same c.x, (0, k - 1), (k, top))
    | some k, none => return (rootOf same c.y, (k + 1, top), (0, k))
    | _, _ => none
  none

/-- The value of a comparison that the branches around it decide. The compiler cannot fold it: the
selects are instructions to it. -/
def decided (c : CE) : M (Option Bool) := do
  let st ← get
  let some k := c.cmp | return none
  let some (w, (l1, h1), (l0, h0)) := boundsOf st.same k | return none
  let (lo, hi) := st.known.foldl (init := (0, 2 ^ 64 - 1)) fun (lo, hi) (w', l, h) =>
    if w' == w then (max lo l, min hi h) else (lo, hi)
  return if h1 < lo || hi < l1 then some false else if h0 < lo || hi < l0 then some true else none

/-- Run `act`, which prints the arm of a choice on `c` taken where `c` is `v`, knowing that. -/
def within {α : Type} (c : CE) (v : Bool) (act : M α) : M α := do
  let st ← get
  let some (w, t, f) := c.cmp.bind (boundsOf st.same) | act
  set { st with known := (w, if v then t else f) :: st.known }
  let r ← act
  modify ({ · with known := st.known })
  return r

/-- The choice between `x` and `y` of type `ty` on `c`, both already evaluated: a select, and in a
slow path a statement that `mergeSel` prints. Of two floats chosen on one condition `k`, two selects
do where three would stand: `c ? (k ? a : b) : (k ? a : d)` is `k ? a : (c ? b : d)`, and
`c ? (k ? a : -a) : (k ? -a : a)` is `c ? a : -a`, negated unless `k`. -/
def choice (ty : Ty) (c x y : CE) : M (Array String × CE) := do
  -- two arms alike
  if x.s == y.s then return (#[], x)
  let sel (c x y : CE) : CE :=
    { selE ((selName ty).getD "") c x y with pick := some (c.s, c.cmp, x.s, y.s) }
  if let (true, some (k, kc, a, b), some (k', _, a', b')) := (ty matches .f32 | .f64, x.pick, y.pick) then
    if k == k' then
      let k : CE := { s := k, cmp := kc }
      if a == a' then return (#[], sel k { s := a } (sel c { s := b } { s := b' }))
      if b == b' then return (#[], sel k (sel c { s := a } { s := a' }) { s := b })
      if a == b' && b == a' && (isAtom a && b == s!"-{a}" || isAtom b && a == s!"-{b}") then
        let v ← fresh
        return (#[s!"const {← tyM ty} {v} = {(sel c { s := a } { s := b }).s};"], sel k { s := v } { s := s!"-{v}" })
  let e := selE ((selName ty).getD "") c x y
  if !(← get).cold then return (#[], sel c x y)
  let v ← fresh
  return (#[({ ty := ← tyM ty, v, c := c.s, sel := e.s, x := x.s, y := y.s } : Pend).line],
    { s := v, typed := true })

/-- Whether an operand of a comparison can be repeated as it is: a name or a constant. -/
def cmpAtom (x : String) : Bool :=
  isAtom x || x.startsWith "UINT64_C(" || x.startsWith "(-0x" || x.startsWith "-0x" ||
    x.startsWith "mathri_float(0x" || x.startsWith "mathri_double(UINT64_C("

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

/-- The key of a called function (`Fun.key`): its body, parameters, result and hint. -/
def callKey (ps : List Ty) (t : Ty) (hint : Inline) {Γ : List Ty} (body : Exp Γ t) : UInt64 :=
  mixs [body.fp, hash (reprStr hint ++ reprStr ps ++ reprStr t)]

/-- Print the function `name`, whose body `print` prints, once for the file (a `static` C function, a `struct`
for a tuple result), and give its C name and whether it returns a tuple. `fma`: whether the body
has an FMA node. -/
def funDef (ps : List Ty) (t : Ty) (name : String) (hint : Inline) (fails fma : Bool) (key : UInt64)
    (print : Mode → List (List String) → M (Array String × List String)) : M (String × Bool) := do
  if name.isEmpty || !name.all (fun c => c.isAlphanum || c == '_') then
    throw s!"function name '{name}' is not a C identifier"
  -- the printer adds the prefix
  if name.startsWith "mathri_" then throw s!"function name '{name}': the printer adds mathri_ itself"
  let cname := s!"mathri_{name}"
  let isTup := match t with | .tup _ => true | _ => false
  -- printed already: the same body, by its key
  if let some g := (← get).funs.find? (·.name == name) then
    if g.key != key then throw s!"two functions named '{name}'"
    noteRef name
    return (cname, isTup)
  -- the definition, printed with a fresh state but the file's functions
  let st ← get
  set ({ funs := st.funs, cold := hint matches .cold } : St)
  let pts := Ty.leavesL ps
  let pnames := (List.range pts.length).map (s!"p{·}")
  let m' : Mode := some (if isTup then s!"{cname}_r" else "")
  let (lines, _) ← fin m' (← print m' (split ps pnames).reverse)
  let lines := mergeSel lines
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
           body := " {\n" ++ "\n".intercalate (indent body').toList ++ "\n}\n", fma,
           refs := st'.refs, key }
  noteRef name
  return (cname, isTup)

/-- An expression: the statements to run first, and the C expressions of its scalar components
(one for a scalar). In tail position (`mode ≠ none`) the statements end in `return` and no
expression is left. The context's names are all of their IR types (`CE.typed`). -/
def exprE (mode : Mode) {Γ : List Ty} {t : Ty} : Exp Γ t → List (List CE) → M (Array String × List CE)
  | .var i, ns => do
    let vs := ns.getD (Var.idx i) []
    modify fun st => { st with used := vs.foldl (fun u v => v.deps.fold (·.insert ·) (u.insert v.s)) st.used }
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
    return (s1 ++ s2, [{ binE "<" a b with cmp := some ⟨"ltf", a.s, b.s⟩ }])
  | .lt64 a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [{ binE "<" a b with cmp := some ⟨"ltd", a.s, b.s⟩ }])
  | .fma a b c, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    let (s3, c) ← exprE none c ns
    let c ← one c
    return (s1 ++ s2 ++ s3, [{ s := s!"mathri_fmaf({a.s}, {b.s}, {c.s})" }])
  | .fma64 a b c, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    let (s3, c) ← exprE none c ns
    let c ← one c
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
  | .ofBits (.xor (.bits a) (.and w (.word m))), ns => do
    -- a sign given to a value: in the register the value is in
    if m = 0x80000000#32 then
      let (s1, a) ← exprE none a ns
      let a ← one a
      let (s2, w) ← exprE none w ns
      let w ← one w
      return (s1 ++ s2, [{ s := s!"mathri_flipsignf({a.s}, {w.s})" }])
    else
      let (s1, a) ← exprE none a ns
      let a ← one a
      let (s2, w) ← exprE none (.and w (.word m)) ns
      let w ← one w
      return (s1 ++ s2, [{ s := s!"mathri_xorf({a.s}, {w.s})" }])
  | .ofBits (.xor (.bits a) w), ns => do
    -- in the register the value is in
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, w) ← exprE none w ns
    let w ← one w
    return (s1 ++ s2, [{ s := s!"mathri_xorf({a.s}, {w.s})" }])
  | .ofBits64 (.xor (.bits64 a) (.and w (.word m))), ns => do
    if m = 0x8000000000000000#64 then
      let (s1, a) ← exprE none a ns
      let a ← one a
      let (s2, w) ← exprE none w ns
      let w ← one w
      return (s1 ++ s2, [{ s := s!"mathri_flipsignd({a.s}, {w.s})" }])
    else
      let (s1, a) ← exprE none (.xor (.bits64 a) (.and w (.word m))) ns
      let a ← one a
      return (s1, [{ s := s!"mathri_double({a.s})" }])
  | .ofBits a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_float({a.s})" }])
  | .bits64 a, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_bits64({a.s})" }])
  | .ofBits64 (.xor a (.word w)), ns => do
    -- the word with its sign flipped: the IEEE negation, one `fneg` of the double rather than an
    -- integer `xor` and a move
    if w = 0x8000000000000000#64 then
      let (s1, a) ← exprE none a ns
      let a ← one a
      return (s1, [{ s := s!"-mathri_double({a.s})" }])
    else
      let (s1, a) ← exprE none (.xor a (.word w)) ns
      let a ← one a
      return (s1, [{ s := s!"mathri_double({a.s})" }])
  | .ofBits64 (.and (.bits64 a) (.word 0x7fffffffffffffff#64)), ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    return (s1, [{ s := s!"mathri_fabs({a.s})" }])
  | .ofBits64 (.and a (.word w)), ns => do
    -- the word with its sign cleared: the IEEE absolute value, in the register it is in
    if w = 0x7fffffffffffffff#64 then
      let (s1, a) ← exprE none a ns
      let a ← one a
      return (s1, [{ s := s!"mathri_fabs(mathri_double({a.s}))" }])
    else
      let (s1, a) ← exprE none (.and a (.word w)) ns
      let a ← one a
      return (s1, [{ s := s!"mathri_double({a.s})" }])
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
    -- the low `k` bits, `32 < k < 64`: not `&` with the constant (`mathri_low64`)
    if let (64, .word w) := (n, b) then
      let k := bitLen w.toNat
      if 32 < k && k < 64 && w.toNat + 1 == 2 ^ k then
        -- of a double's word, all but the sign: the absolute value, in the register the double is in
        if k == 63 && a.op.isEmpty && a.s.startsWith "mathri_bits64(" then
          return (s1, [{ s := s!"mathri_bits64(mathri_fabs({(a.s.drop "mathri_bits64(".length)})" }])
        return (s1, [{ s := s!"mathri_low64({a.s}, {k})" }])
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
      return (s1 ++ s2, [{ ← ibit n "==" x y with cmp := wcmp "eq" n x y }])
    else do
      let (s1, x) ← exprE none x ns
      let x ← one x
      let (s2, y) ← exprE none y ns
      let y ← one y
      let xy ← ibit n "^" x y
      let w ← liftM (m := Except String) (wordCE n w)
      return (s1 ++ s2, [{ ← ibit n "<" xy w with cmp := wcmp "lt" n xy w }])
  | @Exp.ult _ n a b, ns => do
    -- `a < 1` is the zero test `a == 0`
    let zero := match b with | .word w => w.toNat == 1 | _ => false
    let (s1, a) ← exprE none a ns
    let a ← one a
    if zero then
      return (s1, [{ ← ibit n "==" a { s := "0" } with cmp := wcmp "eq" n a { s := "0" } }])
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [{ ← ibit n "<" a b with cmp := wcmp "lt" n a b }])
  | @Exp.eq _ n a b, ns => do
    let (s1, a) ← exprE none a ns
    let a ← one a
    let (s2, b) ← exprE none b ns
    let b ← one b
    return (s1 ++ s2, [{ ← ibit n "==" a b with cmp := wcmp "eq" n a b }])
  | .bconst b, _ => return (#[], [{ s := if b then "1" else "0" }])
  | .isRn, _ => return (#[], [{ s := "mathri_is_rn()" }])
  | .expect c v, ns => do
    let (s1, c) ← exprE none c ns
    let c ← one c
    return (s1, [{ s := s!"mathri_expect({c.s}, {if v then 1 else 0})", usual := some v }])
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
    let low ← lowOf n a b ns
    let (s1, a) ← exprE none a ns
    let a ← one a
    if let some k := low then return (s1, [{ s := s!"mathri_low64({a.s}, {k})" }])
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
  | .ite (.bconst k) a b, ns => do
    -- a constant condition: its arm alone
    if k then finE mode (← exprE mode a ns) else finE mode (← exprE mode b ns)
  | @Exp.ite _ t c a b, ns => do
    -- both arms cheap, and the condition not one the program calls predictable (`expect`, `isTiny`) nor
    -- one that gives a NaN: a select
    let used := (← get).used
    let (s1, c) ← exprE none c ns
    let c ← one c
    -- decided by a branch around it: its arm alone
    if let (true, some k) := (s1.isEmpty, ← decided c) then
      modify ({ · with used })
      return ← if k then do finE mode (← exprE mode a ns) else do finE mode (← exprE mode b ns)
    let test := c
    let c := if c.usual.isNone && isTiny c then { c with usual := some false } else c
    let isNaN := isNaNK a || isNaNK b
    -- a NaN in place of a value at hand, and a subnormal operand: said to the compiler too, which
    -- would make a select of the `if`
    let rare := if c.usual == some false && isTiny c then some false
      else if c.usual.isNone && isNaNK a && !isConstK b && (cheap b).isSome then some false
      else if c.usual.isNone && isNaNK b && !isConstK a && (cheap a).isSome then some true
      else none
    let c := match rare with
      | some v => { c with s := s!"mathri_expect({c.s}, {if v then 1 else 0})", usual := some v, cmp := none, op := "" }
      | none => c
    let flat := c.usual.isNone && !isNaN && t.leaves.all (selName · |>.isSome) &&
      (match cheap a, cheap b with | some x, some y => x + y ≤ cheapMax | _, _ => false)
    if flat then
      let (s2, xs) ← exprE none a ns
      let (s3, ys) ← exprE none b ns
      -- the condition is used once per component
      let (s1, c) ← if t.leaves.length ≤ 1 || isAtom c.s || c.cmp.isSome then pure (s1, c) else
        let v ← fresh
        pure (s1.push s!"const int {v} = {c.s};", ({ s := v } : CE))
      let mut sels := #[]
      let mut r : List CE := []
      for (ty, x, y) in t.leaves.zip (xs.zip ys) do
        match ty, x.lit, y.lit with
        -- between 0 and 1, the condition's own value
        | .bv n, some 1, some 0 => r := r ++ [{ s := s!"(uint{n}_t)({c.s})" }]
        | .bv n, some 0, some 1 => r := r ++ [{ s := s!"(uint{n}_t)!({c.s})" }]
        -- between all ones and 0, a mask by one subtraction
        | .bv 32, some 0xffffffff, some 0 => r := r ++ [{ s := s!"0 - (uint32_t)({c.s})", op := "-" }]
        | .bv 32, some 0, some 0xffffffff => r := r ++ [{ s := s!"(uint32_t)({c.s}) - 1", op := "-" }]
        | _, _, _ =>
          let (l, e) ← choice ty c x y
          sels := sels ++ l
          r := r ++ [e]
      return ← finE mode (s1 ++ s2 ++ s3 ++ sels, r)
    if mode.isSome then
      let (ta, _) ← within test true (do finE mode (← exprE mode a ns))
      let (tb, _) ← within test false (do finE mode (← exprE mode b ns))
      return (s1 ++ #[s!"if ({c.s}) \{"] ++ indent ta ++ #["} else {"] ++ indent tb ++ #["}"], [])
    let (s2, a) ← within test true (exprE none a ns)
    let (s3, b) ← within test false (exprE none b ns)
    if let ([a1], [b1]) := (a, b) then
      if c.usual.isNone && !isNaN && s2.isEmpty && s3.isEmpty && !a1.s.contains ' ' && !b1.s.contains ' ' then
        -- atoms after all (a constant folded): a select as well
        if (selName t).isSome then
          let (l, e) ← choice t c a1 b1
          return ← finE mode (s1 ++ l, [e])
        -- between truth values, the condition's own
        if a1.s == "1" && b1.s == "0" then return ← finE mode (s1, [c])
        if a1.s == "0" && b1.s == "1" then return ← finE mode (s1, [{ s := s!"!({c.s})" }])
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
    if isCmp e then
      let used := (← get).used
      modify ({ · with used := {} })
      let (s1, c) ← exprE none e ns
      let deps := (← get).used
      modify ({ · with used })
      if let [c@{ cmp := some k, .. }] := c then
        let ty := if k.op.endsWith "32" then "uint32_t" else if k.op.endsWith "64" then "uint64_t"
          else if k.op.endsWith "d" then "double" else "float"
        -- the operands, named unless they can be repeated
        let ops ← [k.x, k.y].mapM fun x => do
          if x.isEmpty || cmpAtom x then pure (x, none) else return (← fresh, some x)
        let names := ops.filterMap fun (v, x) => x.map (v, ·)
        let c ← if names.isEmpty then pure { c with deps } else
          let [(x, _), (y, _)] := ops | throw "a comparison of two operands"
          let s := if k.op.startsWith "pos" then
              s!"{x} < {if k.op == "pos64" then "UINT64_C(0x8000000000000000)" else "0x80000000"}"
            else s!"{x} {if k.op.startsWith "lt" then "<" else "=="} {y}"
          -- read where the comparison is: these two; what the named ones read, at their declaration
          pure { c with s, cmp := some { k with x, y }, deps := ({} : Std.HashSet String).insertMany [x, y] }
        let (s2, r) ← finE mode (← exprE mode body ([c] :: ns))
        let used := (← get).used
        let decls := (names.filter fun (v, _) => used.contains v).map fun (v, x) =>
          s!"const {ty} {v} = {x};"
        if names.isEmpty then return (s1 ++ s2, r)
        if decls.isEmpty then return (s2, r)
        modify fun st => { st with used := deps.fold (·.insert ·) st.used }
        return (s1 ++ decls.toArray ++ s2, r)
    if isNegVar e then
      let used := (← get).used
      modify ({ · with used := {} })
      let (s1, c) ← exprE none e ns
      let deps := (← get).used
      modify ({ · with used })
      if let (true, [c]) := (s1.isEmpty, c) then
        if isAtom (c.s.drop 1).toString then
          return ← finE mode (← exprE mode body ([{ c with deps }] :: ns))
    let vs ← s.leaves.mapM fun _ => fresh
    if let (.bv _, [v]) := (s, vs) then noteMax v (← maxBy (·.s) e ns)
    let root := match e with
      | .var _ => nameOf e ns
      | .bits a => (nameOf a ns).map (s!"mathri_bits({·})")
      | .bits64 a => (nameOf a ns).map (s!"mathri_bits64({·})")
      | _ => none
    if let ([v], some x) := (vs, root) then
      modify fun st => { st with same := st.same.insert v (rootOf st.same x) }
    if let ([v], some h) := (vs, match e with | .shr x k => (nameOf x ns).map (·, k) | _ => none) then
      modify fun st => { st with shr := st.shr.insert v h }
    let (s2, r) ← finE mode (← exprE mode body (vs.map ({ s := ·, usual := usualOf e }) :: ns))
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
  | @Exp.call _ ps t name hint body args, ns => do
    let (s1, xs0) ← exprE none args ns
    let fails := body.hasFail
    let (cname, isTup) ← funDef ps t name hint fails body.hasFma (callKey ps t hint body)
      (fun m ns' => do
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

/-- `MATHRI_X86`: whether the public names run the programs chosen for x86 (`Registry.Fam.ladderX86`);
for `mathri.h`. `-DMATHRI_X86=1` tests that choice on another target, `-DMATHRI_X86=0` the other one
on x86. -/
def x86Macro : String := "#ifndef MATHRI_X86
#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__) || defined(_M_IX86)
#define MATHRI_X86 1
#else
#define MATHRI_X86 0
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

/-- The parameter names of a program of `n` arguments: `x`, or `x`, `y`. -/
def params (n : Nat) : List String := if n = 1 then ["x"] else ["x", "y"]

/-- A program's C signature: one argument, two of one type, or one and an `int64_t` (`pown`). -/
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
      ("static MATHRI_NOINLINE MATHRI_UNUSED", name ++ "__n",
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
def defn {Γ : List Ty} {t : Ty} (rty name : String) (ps : List String) (body : Exp Γ t)
    (funs : Funs) (aty : String := rty) (intArg : Bool := false) : Except String (Printed × Funs) := do
  let m : Mode := some (match t with | .tup _ => rty | _ => "")
  -- an integer parameter `n` (an `int64_t`) is read as the word `n_u`
  let names := if intArg then ps.dropLast ++ ps.getLast?.toList.map (· ++ "_u") else ps
  let (lines, st) ← (bodyLines body (names.reverse.map ([·])) m).run { funs }
  let conv := if intArg then ps.getLast?.toList.map fun n => s!"const uint64_t {n}_u = (uint64_t){n};"
    else []
  let lines := skPool st.sk st.dk lines ++ conv.toArray ++ lines
  return (⟨newFuns st.funs funs.size,
    guarded rty name aty ps lines body.hasFail (ity := if intArg then some "int64_t" else none),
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

/-- One `float name(float x, int64_t n)` definition. -/
def fn2n (f : Fn2N) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "float" f.name Sig.int.params f.body funs (intArg := true)

/-- One `double name(double x, int64_t n)` definition. -/
def fn2nd (f : Fn2ND) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "double" f.name Sig.int.params f.body funs (intArg := true)

/-- One `mathri_f32_in name(float x)` definition: the interval `[lo, hi]`. -/
def fn1i (f : Fn1I) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f32_in" f.name (params 1) f.body funs "float"

/-- One `mathri_f32_in name(float x, float y)` definition: the interval `[lo, hi]`. -/
def fn2i (f : Fn2I) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f32_in" f.name (params 2) f.body funs "float"

/-- One `mathri_f32_in name(float x, int64_t n)` definition: the interval `[lo, hi]`. -/
def fn2ni (f : Fn2NI) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f32_in" f.name Sig.int.params f.body funs "float" (intArg := true)

/-- One `mathri_f64_in name(double x, int64_t n)` definition: the interval `[lo, hi]`. -/
def fn2ndi (f : Fn2NDI) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f64_in" f.name Sig.int.params f.body funs "double" (intArg := true)

/-- One `mathri_f64_in name(double x, double y)` definition: the interval `[lo, hi]`. -/
def fn2di (f : Fn2DI) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f64_in" f.name (params 2) f.body funs "double"

/-- One `mathri_f64_in name(double x)` definition: the interval `[lo, hi]`. -/
def fn1di (f : Fn1DI) (funs : Funs := #[]) : Except String (Printed × Funs) :=
  defn "mathri_f64_in" f.name (params 1) f.body funs "double"

end Mathri.Emit
