/-
The SPMD printer: a MathriIR program printed as C on vectors of `L` lanes (128-, 256- and 512-bit
vectors: `lanes32`, `lanes64`), each lane running the
program on its own input. Trusted, like `Mathri.Emit.C`: lane `i` of every printed value must be
the value `Exp.evalP` gives on lane `i` of the inputs, so that every lane inherits the scalar
function's theorem.

Every value of type `t` becomes a vector of the layer, `mv_f32xL`, `mv_f64xL`, `mv_u32xL` or
`mv_u64xL`; a `bool` becomes a mask `mv_mxL`. Every node is printed as one operation of the layer,
`mv_OP_TxL`, which lane by lane is the scalar operation (under the build contract of
`Mathri.Emit.C`):

| node              | operation                                                              |
|-------------------|------------------------------------------------------------------------|
| constants         | an entry of the function's pool, the scalar literal in every lane     |
| `+ - *`, `fma`, bits | `add`, `sub`, `mul`, `fma`, `and`, `or`, `xor`, `neg`, `abs`        |
| `sqrt`, `sqrt64`  | `sqrt`                                                                 |
| `opq64`           | its argument (no barrier: the vectors are explicit)                     |
| `flag k a e`      | `e`: the SPMD versions leave the exception flags unspecified            |
| `imul` of words   | `mulw` where both factors are below `2^32`, `mulh` where the first is (by `bound`), else `mul` |
| `umulhi`          | `mulw` of the 32-bit halves (64-bit words), of the zero-extended words (32-bit), with their carries |
| `bconst`, `isRn`  | `true`, `zero` (`isRn`: by the scalar test `mathri_is_rn()`); a conditional on a `bconst` prints only its arm |
| `expect c v`      | `c` (no hint)                                                          |
| `bits`, `ofBits`… | `bits`, `ofbits`: the same bits                                        |
| `shl`, `shr`      | `shl`, `shr` by the constant                                           |
| `shlv`, `shrv`    | `shlv`, `shrv` by the lanes of the amount, masked unless below the width |
| `ult`, `eq`, `lt`, `lt64` | `ult`, `eq`, `lt`: a mask (of 64-bit lanes for 64-bit operands) |
| `zext`, `trunc`, `ext`, `rnd`, `cvt`, `cvt64` | `zext`, `trunc`, `ext`, `rnd`, `cvtf`, `cvtd` |
| `table`           | `gather`: lane `j` reads entry `i[j] & (len - 1)` of the `static const` array, or entry `(r[j] & m) + k` where that is the index and in the table (`Lower.rows`) (a 64-bit table whose entries fit in 32 bits is stored as 32-bit words and zero-extended); `rowW`, `W` = 8, 4 or 2, where most of `W` entries side by side of one row are read (`rowPlan`): the same entry, and on x86 from 4 lanes on the lanes' rows loaded as vectors and transposed |
| `ite`             | both arms where needed, blended by the mask (`sel`)                    |
| `call`            | a vector function `mathri_NAME_xL`; a `cold` one runs the scalar function per lane, through arrays of lanes (`store`, `load`), from 4 lanes on in a function `mathri_NAME_lanes_xL` if under a mask. One of `neonLaneCalls` has both bodies, the loop over the lanes for NEON |
| `fail`            | only inside a `cold` function, whose scalar code runs on the lanes that take it alone |

The layer is the reference one (`prelude`: GCC/Clang vector types and operators) or one of
intrinsics (`Mathri.Emit.CVecLayer`: AVX2, AVX-512, NEON), chosen by the target.

The SPMD part is control: each arm of an `ite` runs only when a lane still running takes it, so
a branch the lanes agree on costs what the scalar branch costs, and the result is blended by the
mask. A function receives the mask of its running lanes (`act`), and a `cold` function (a rare
slow path) is called as the scalar function on those lanes only. Every node is pure and total
(a table index is masked into range), so a lane that does not take an arm computes a value that
is never used, and nothing else. The one exception, `fail`, is refused outside a `cold` function, so it
runs exactly on the lanes whose scalar run reaches it; the name of the public function travels as
in the scalar printer (`mathri_fn`).

A long chain `ite c₁ a₁ (ite c₂ a₂ (… d))` of cheap arms (the exceptions of a correctly rounded
function) is flattened (`chain`): nested, every level would keep its mask and its value live
across the levels below it, and the spills of 80 exceptions take a stack frame past a page, which
Darwin probes with a call to `___chkstk_darwin`. Flat, the values are blended into one vector and
the lanes that are no exception into one mask, from the last exception up (the first takes
precedence), before `d` runs on the lanes left.

A `dontCare` function with `_frame` in its name (`isFramed`) is printed `MATHRI_NOINLINE`: a function split
off to keep the stack frames within a page, which a compiler would undo by inlining a function called
once. It is a binary64 body, or a part of one, that a binary32 function runs on its own number of
lanes, where a value takes up to eight registers, or a part of a long binary64 body.
-/
module

public import Mathri.Emit.C
public import Mathri.Emit.CVecLayer

@[expose] public section

namespace Mathri.Emit.Vec

open Mathri.IR Mathri.Emit

/-- The lane type of a scalar type, as it appears in the names of the layer (`mv_f32x4`, `mv_mx4`). -/
def elem : Ty → Except String String
  | .f32 => .ok "f32"
  | .f64 => .ok "f64"
  | .bv 32 => .ok "u32"
  | .bv 64 => .ok "u64"
  | .bv n => .error s!"no C type for {n}-bit words"
  | .bool => .ok "m"
  | .tup _ => .error "a tuple has no C type: the printer keeps its components apart"

/-- Whether a vector function is never to be inlined, by its name: one split off to keep the stack
frames within a page. -/
def isFramed (name : String) : Bool := (name.splitOn "_frame").length > 1

/-- The scalar C type of a lane (a mask lane is an `int32_t`, `-1` or `0`). -/
def laneC : Ty → Except String String
  | .f32 => .ok "float"
  | .f64 => .ok "double"
  | .bv 32 => .ok "uint32_t"
  | .bv 64 => .ok "uint64_t"
  | .bool => .ok "int32_t"
  | t => .error s!"no lane type for {repr t}"

/-- The layer's vector type of `L` lanes of a scalar type. -/
def vty (L : Nat) (t : Ty) : M String := do
  return s!"mv_{← liftM (m := Except String) (elem t)}x{L}"

/-- The name of an operation of the layer on `L` lanes of type `t`. -/
def op (o : String) (L : Nat) (t : Ty) : M String := do
  return s!"mv_{o}_{← liftM (m := Except String) (elem t)}x{L}"

/-- A constant vector with the scalar literal `x` in every lane: an entry of the function's pool
of constants of that type (see `pool`). -/
def konst (ty x : String) : M String := do
  let st ← get
  let lits := ((st.vk.find? (·.1 == ty)).map (·.2)).getD #[]
  let i := (lits.findIdx? (· == x)).getD lits.size
  if i == lits.size then
    let vk := if st.vk.any (·.1 == ty) then st.vk.map fun (t, ls) => if t == ty then (t, ls.push x) else (t, ls)
      else st.vk.push (ty, #[x])
    set { st with vk }
  let tn := ty.replace "mv_" ""
  return s!"mv_k_{tn}(k_{tn}[{i}])"

/-- The declarations of a function's pools of constants: a `static const` array per vector type
(an entry is the layer's `MK_K_<type>(x)`, of its type `mk_<type>`, which `mv_k_<type>` makes the
vector with `x` in every lane: one register of it, or on AVX-512 the scalar), aligned as the scalar
pools are (`Mathri.Emit.C.skPool`), read through a pointer the compiler
cannot see through (an empty `asm` produces it), so that a constant costs one load rather than a
sequence of moves into a general register and a broadcast. -/
def pool (vk : Array (String × Array String)) : Array String := Id.run do
  let mut out := #[]
  for (ty, lits) in vk do
    let tn := ty.replace "mv_" ""
    let es := lits.toList.map fun x => s!"MK_K_{tn}({x})"
    let k := s!"k_{tn}"
    out := out.push s!"static const mk_{tn} {ty}_k[{lits.size}] MATHRI_POOL_ALIGN({lits.size} * sizeof(mk_{tn})) = \{{", ".intercalate es}};"
    out := out.push s!"const mk_{tn} *{k} = {ty}_k;"
    out := out.push s!"MATHRI_OPAQUE({k});"
  return out

/-! Masks come in two layouts: of 32-bit lanes (`mv_mxL`), and of 64-bit lanes (`mv_mdxL`), which
a comparison of 64-bit words gives and a blend of 64-bit lanes takes as it is. The printer tracks
which (`St.md`) and converts where the other is needed; the mask of the running lanes, a mask
argument and a mask result of a function are of 32-bit lanes. -/

/-- The lane width of a printed mask. -/
def wOf (x : String) : M Nat := return if (← get).md.contains x then 64 else 32

def markW (x : String) (w : Nat) : M Unit :=
  if w = 64 then modify fun st => { st with md := st.md.insert x } else pure ()

def mty (L w : Nat) : String := if w = 64 then s!"mv_mdx{L}" else s!"mv_mx{L}"
def md (w : Nat) : String := if w = 64 then "md" else "m"

/-- A mask in the layout of lane width `w`. -/
def mconv (L : Nat) (x : String) (w : Nat) : M String := do
  let w0 ← wOf x
  if w0 = w then return x
  let y := if w = 32 then s!"mv_narrow_mdx{L}({x})" else s!"mv_widen_mx{L}({x})"
  markW y w
  return y

/-- Name an expression, so that it is computed once. -/
def named (L : Nat) (t : Ty) (x : String) : M (Array String × String) := do
  if isAtom x then return (#[], x)
  let v ← fresh
  if t matches .bool then
    let w ← wOf x
    markW v w
    return (#[s!"const {mty L w} {v} = {x};"], v)
  return (#[s!"const {← vty L t} {v} = {x};"], v)

/-- `boundBy` on the vector printer's names. -/
abbrev bound {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ns : List (List String)) : M Nat := boundBy id e ns

/-- Bounds on the components of a tuple, where it is written out (`tcons`); none otherwise. -/
partial def tupBounds {Γ : List Ty} {t : Ty} : Exp Γ t → List (List String) → M (Array Nat)
  | .tcons a b, ns => do
    match t with
    | .tup (.bv _ :: _) => return #[← bound a ns] ++ (← tupBounds b ns)
    | _ => return #[]
  | _, _ => return #[]

/-- `const T v = x;`, a mask converted to the layout recorded for `v`. -/
def decl (L : Nat) (ty : Ty) (v x : String) : M String := do
  if ty matches .bool then
    let w ← wOf v
    return s!"const {mty L w} {v} = {← mconv L x w};"
  return s!"const {← vty L ty} {v} = {x};"

/-- The lane width the printer gives the mask of an expression (before printing it). -/
partial def mwidth {Γ : List Ty} {t : Ty} : Exp Γ t → List (List String) → M Nat
  | @Exp.ult _ n _ _, _ | @Exp.eq _ n _ _, _ => return if n = 64 then 64 else 32
  | .lt64 _ _, _ => return 64
  | .var i, ns => match ns.getD (Var.idx i) [] with
    | [v] => wOf v
    | _ => return 32
  | @Exp.ite _ _ _ a _, ns => mwidth a ns
  | .expect c _, ns => mwidth c ns
  | .note _ e, ns => mwidth e ns
  | _, _ => return 32

/-- An arm cheap enough to compute on every lane: bit operations on variables and constants. -/
def cheap {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .var _ | .f32 _ | .word _ | .f64 _ | .bconst _ => true
  | .xor a b | .and a b | .or a b => cheap a && cheap b
  | .ofBits a | .bits a | .ofBits64 a | .bits64 a | .neg a | .abs a | .neg64 a | .note _ a =>
    cheap a
  | _ => false

/-- The levels `(cᵢ, aᵢ)` of a chain `ite c₁ a₁ (ite c₂ a₂ (… d))` with cheap arms `aᵢ`, and `d`. -/
def chain {Γ : List Ty} {t : Ty} : Exp Γ t → List (Exp Γ .bool × Exp Γ t) × Exp Γ t
  | .ite c a b => if cheap a then let (l, d) := chain b; ((c, a) :: l, d) else ([], .ite c a b)
  | e => ([], e)

/-- The `cold` functions that are vector functions in the SPMD versions, out of line, and not called on the
lanes one by one: the program for the rest of the domain, or for the inputs that a short first stage leaves,
of a function whose inputs may well be there. One lane is seldom there alone, and the vector function costs
about what two or three calls do. -/
def vecRest : List String :=
  ["erff_cr_slow", "erfcf_cr_slow", "lgammaf_cr_slow", "log2f_cr_slow", "atan_rest", "atanpi_rest",
    "asinpi_rest", "acospi_rest", "cotpi_p0_slow"]

/-- Whether a vector function is never to be inlined, by its name: `sin_pN_full`, `cos_pN_full` and `tan_pN_full`,
FMA-free (`…_nf_full`) or not, the program for the arguments that the short reduction leaves. Payne–Hanek in it
takes every register: inlined, it makes the compiler spill the input on the common path too (`sin_p26_x4`'s throughput
on the M4: 4.0 cycles, against 3.4). On two lanes, which leave registers free, the call only costs. -/
def isTrigFull (L : Nat) (name : String) : Bool :=
  4 ≤ L && name.endsWith "_full" && ["sin_p", "cos_p", "tan_p"].any (·.isPrefixOf name)

/-- The least number of levels of a chain that is flattened. -/
def chainMin : Nat := 8

/-- From this many lanes on, the loop of a `cold` call over the lanes is a cold function of its own
(`laneLoop`): it is rarely run, and written in the program it took a quarter of the vector code and
registers around it. On two lanes the loop is as short as the call. A call on all the lanes (no mask)
keeps its loop too: it is no rare one, but what the program does in the directed modes. -/
def outLanes : Nat := 4

/-- The scalar function `cname`, of result `rty`, on the running lanes `act` one by one: the arguments
`xs` are stored to arrays of lanes, the results, of types `ts`, are read from arrays of lanes (`0` where a
lane does not run). -/
def laneLoop (L : Nat) (cname : String) (isTup fails : Bool) (rty : String) (xs : List (Ty × String))
    (ts : List Ty) (act : Option String) : M (Array String × List String) := do
  let mut pre := #[]
  let mut bufs := #[]
  for (ty, x) in xs do
    let b ← fresh
    pre := pre.push s!"{← liftM (m := Except String) (laneC ty)} {b}[{L}];"
    let st ← if ty matches .bool then pure s!"mv_store_{md (← wOf x)}x{L}" else op "store" L ty
    pre := pre.push s!"{st}({b}, {x});"
    bufs := bufs.push b
  let k ← fresh
  let lane (ty : Ty) (b : String) : String :=
    if ty matches .bool then s!"({b}[{k}] != 0)" else s!"{b}[{k}]"
  let call := s!"{cname}({", ".intercalate ((if fails then ["mathri_fn"] else []) ++
    (xs.zip bufs.toList).map fun ((ty, _), b) => lane ty b)})"
  let rbs ← ts.mapM fun _ => fresh
  for (ty, rb) in ts.zip rbs do
    pre := pre.push s!"{← liftM (m := Except String) (laneC ty)} {rb}[{L}] = \{0};"
  let r ← fresh
  let mut put := #[s!"const {rty} {r} = {call};"]
  for (ty, rb, j) in ts.zip (rbs.zip (List.range rbs.length)) do
    let x := if isTup then s!"{r}.r{j}" else r
    put := put.push (if ty matches .bool then s!"{rb}[{k}] = -{x};" else s!"{rb}[{k}] = {x};")
  let mut body := put
  if let some m := act then
    let ab ← fresh
    pre := pre.push s!"int32_t {ab}[{L}];"
    pre := pre.push s!"mv_store_{md (← wOf m)}x{L}({ab}, {m});"
    body := #[s!"if ({ab}[{k}]) \{"] ++ indent put ++ #["}"]
  let vs ← ts.mapM fun _ => fresh
  let mut post := #[]
  for (ty, v, rb) in ts.zip (vs.zip rbs) do
    post := post.push s!"const {← vty L ty} {v} = {← op "load" L ty}({rb});"
  return (pre ++ #["MV_UNROLL", s!"for (int {k} = 0; {k} < {L}; {k}++) \{"] ++ indent body ++ #["}"] ++ post, vs)

/-! A row of a 64-bit table is read by `mv_rowW` (`W` = 8, 4 or 2) where the program reads most of `W`
entries that lie side by side: `rowPlan` finds them. The entries of one row are those read at one place
(an arm of a choice is a place of its own) from one start, `ixKey`. -/

/-- An index as a key, the same for the same value: a variable by its number in `ids`, under conversions,
shifts and masks. -/
def ixKey {Γ : List Ty} {t : Ty} (ids : List Nat) : Exp Γ t → Option String
  | .var i => some s!"v{ids.getD (Var.idx i) 0}"
  | .trunc a => (ixKey ids a).map ("t" ++ ·)
  | .zext a => (ixKey ids a).map ("z" ++ ·)
  | .bits64 a => (ixKey ids a).map ("b" ++ ·)
  | .shl a k => (ixKey ids a).map (s!"l{k}" ++ ·)
  | .shr a k => (ixKey ids a).map (s!"r{k}" ++ ·)
  | .and a (.word w) => (ixKey ids a).map (s!"a{w.toNat}" ++ ·)
  | .note _ a => ixKey ids a
  | _ => none

/-- What `rowReads` collects: the next number of a variable or place, and for each row (its table, the mask
of the start, the place and the start) the entries read. -/
structure Reads where
  n : Nat := 0
  rows : Std.HashMap (String × Nat × Nat × String) (List Nat) := {}

/-- Collect the entries of rows that a program reads at the place `at_`; a function it calls is another. -/
def rowReads {Γ : List Ty} {t : Ty} (at_ : Nat) (ids : List Nat) : Exp Γ t → StateM Reads Unit
  | .var _ | .f32 _ | .word _ | .f64 _ | .bconst _ | .isRn | .tnil | .fail _ => pure ()
  | .add a b | .sub a b | .mul a b | .div a b | .xor a b | .and a b | .or a b | .iadd a b | .isub a b
  | .imul a b | .umulhi a b | .shlv a b | .shrv a b | .ult a b | .eq a b | .lt a b | .lt64 a b
  | .add64 a b | .sub64 a b | .mul64 a b | .div64 a b | .tcons a b | .flag _ a b => do
    rowReads at_ ids a; rowReads at_ ids b
  | .fma a b c | .fma64 a b c => do rowReads at_ ids a; rowReads at_ ids b; rowReads at_ ids c
  | .neg a | .abs a | .bits a | .ofBits a | .shl a _ | .shr a _ | .zext a | .trunc a | .cvt a | .ext a
  | .rnd a | .bits64 a | .ofBits64 a | .cvt64 a | .neg64 a | .sqrt a | .sqrt64 a | .opq64 a
  | .expect a _ | .prim _ a | .note _ a | .call _ _ _ a _ => rowReads at_ ids a
  | .table nm ws i => do
    rowReads at_ ids i
    if let some (r, m, k) := Lower.startOf i then
      if m + k < ws.length then
        if let some x := ixKey ids r then
          modify fun s => { s with rows := s.rows.alter (nm, m, at_, x) fun l => some ((l.getD []).insert k) }
  | .ite c a b => do
    rowReads at_ ids c
    let n ← modifyGet fun s => (s.n, { s with n := s.n + 2 })
    rowReads n ids a
    rowReads (n + 1) ids b
  | .let_ _ e body => do
    rowReads at_ ids e
    let i ← match e.bare with
      | .var i => pure (ids.getD (Var.idx i) 0)
      | _ => modifyGet fun s => (s.n, { s with n := s.n + 1 })
    rowReads at_ (i :: ids) body
  | @Exp.unpack _ ts _ e body _ => do
    rowReads at_ ids e
    let n ← modifyGet fun s => (s.n, { s with n := s.n + ts.length })
    rowReads at_ ((List.range ts.length).map (n + ·) ++ ids) body

/-- The width `W` of the group in which entry `k` is read, of a row with the entries `ks`: the widest whose
`W` entries lie in the row (of `s`) and are read, but for a quarter of them. -/
def groupOf (s : Nat) (ks : List Nat) (k : Nat) : Option Nat :=
  [8, 4, 2].find? fun W =>
    let b := k - k % W
    b + W ≤ s && W - W / 4 ≤ (ks.filter fun j => b ≤ j && j < b + W).length

/-- The groups of a program: for a table, the mask of the start and the entry, the width of the group it is
read in, where that is the same in every row. -/
def rowPlan {Γ : List Ty} {t : Ty} (e : Exp Γ t) : Std.HashMap (String × Nat × Nat) Nat := Id.run do
  let (_, r) := (rowReads 0 (List.range Γ.length) e).run { n := Γ.length + 1 }
  let mut good : Std.HashMap (String × Nat × Nat) Nat := {}
  let mut bad : Std.HashSet (String × Nat × Nat) := {}
  for ((nm, m, _, _), ks) in r.rows.toList do
    -- the entries after a start: the lowest bit of the mask
    let s := 2 ^ Lower.tz 32 m
    for k in ks do
      match groupOf s ks k with
      | none => bad := bad.insert (nm, m, k)
      | some W =>
        if good.getD (nm, m, k) W != W then bad := bad.insert (nm, m, k)
        good := good.insert (nm, m, k) W
  return bad.fold (fun g x => g.erase x) good

/-- An expression on vectors of `L` lanes, while the lanes of the mask `act` run (`none`: all of
them): the statements to run first and the C expressions of its scalar components. Every node is
an operation of the layer (`layer`), lane by lane the scalar one. -/
partial def expr (L : Nat) (act : Option String) {Γ : List Ty} {t : Ty} :
    Exp Γ t → List (List String) → M (Array String × List String)
  | .var i, ns => do
    let vs := ns.getD (Var.idx i) []
    modify fun st => { st with used := vs.foldl (·.insert ·) st.used }
    return (#[], vs)
  | .f32 w, _ => return (#[], [← konst s!"mv_f32x{L}" (← liftM (m := Except String) (f32Lit w))])
  | .f64 w, _ => return (#[], [← konst s!"mv_f64x{L}" (← liftM (m := Except String) (f64Lit w))])
  | @Exp.word _ n w, _ => do
    return (#[], [← konst (← vty L (.bv n)) (← liftM (m := Except String) (wordLit n w))])
  | .add a b, ns => bin "add" .f32 a b ns
  | .add64 a b, ns => bin "add" .f64 a b ns
  | .sub a b, ns => bin "sub" .f32 a b ns
  | .sub64 a b, ns => bin "sub" .f64 a b ns
  | .mul a b, ns => bin "mul" .f32 a b ns
  | .mul64 a b, ns => bin "mul" .f64 a b ns
  | .div a b, ns => bin "div" .f32 a b ns
  | .div64 a b, ns => bin "div" .f64 a b ns
  | @Exp.xor _ n a b, ns => bin "xor" (.bv n) a b ns
  | @Exp.and _ n a b, ns => bin "and" (.bv n) a b ns
  | @Exp.or _ n a b, ns => bin "or" (.bv n) a b ns
  | @Exp.iadd _ n a b, ns => bin "add" (.bv n) a b ns
  | @Exp.isub _ n a b, ns => bin "sub" (.bv n) a b ns
  | @Exp.imul _ n a b, ns => do
    -- both factors below 2^32: the widening multiply of their low halves (`mulw`) is the
    -- product; one of them (`mulh`, that one first): two such multiplies
    if n = 64 then
      let ba ← bound a ns
      let bb ← bound b ns
      if ba ≤ 32 ∧ bb ≤ 32 then bin "mulw" (.bv n) a b ns
      else if ba ≤ 32 then bin "mulh" (.bv n) a b ns
      else if bb ≤ 32 then bin "mulh" (.bv n) b a ns
      else bin "mul" (.bv n) a b ns
    else bin "mul" (.bv n) a b ns
  | @Exp.umulhi _ n a b, ns => do
    let (s1, a) ← one' a ns
    let (s2, b) ← one' b ns
    let f (o : String) : M String := op o L (.bv 64)
    if n = 32 then
      let z ← op "zext" L (.bv 32)
      return (s1 ++ s2,
        [s!"{← op "trunc" L (.bv 64)}({← f "shr"}({← f "mulw"}({z}({a}), {z}({b})), 32))"])
    if n ≠ 64 then throw s!"no C type for {n}-bit words"
    -- the products of the 32-bit halves, each below 2^64 (`mulw`), and the carries of the middle
    let k ← konst (← vty L (.bv 64)) (← liftM (m := Except String) (wordLit 64 0xffffffff#64))
    let ty ← vty L (.bv 64)
    let al ← fresh; let ah ← fresh; let bl ← fresh; let bh ← fresh
    let lh ← fresh; let hl ← fresh; let mid ← fresh
    let st := #[s!"const {ty} {al} = {← f "and"}({a}, {k});",
      s!"const {ty} {ah} = {← f "shr"}({a}, 32);",
      s!"const {ty} {bl} = {← f "and"}({b}, {k});",
      s!"const {ty} {bh} = {← f "shr"}({b}, 32);",
      s!"const {ty} {lh} = {← f "mulw"}({al}, {bh});",
      s!"const {ty} {hl} = {← f "mulw"}({ah}, {bl});",
      s!"const {ty} {mid} = {← f "add"}({← f "add"}(\
        {← f "shr"}({← f "mulw"}({al}, {bl}), 32), {← f "and"}({lh}, {k})), \
        {← f "and"}({hl}, {k}));"]
    let hi := s!"{← f "add"}({← f "add"}({← f "mulw"}({ah}, {bh}), {← f "shr"}({lh}, 32)), \
      {← f "shr"}({hl}, 32))"
    return (s1 ++ s2 ++ st, [s!"{← f "add"}({hi}, {← f "shr"}({mid}, 32))"])
  | .note n e, ns => do
    let c ← noteLines n e.startsNote
    let (s1, r) ← expr L act e ns
    return (c ++ s1, r)
  | .prim p args, ns => do
    -- the function `mv_<name>_xL`, lane by lane the scalar one
    if p.name.isEmpty || !p.name.all (fun c => c.isAlphanum || c == '_') then
      throw s!"primitive '{p.name}' is not a C identifier"
    let (s1, xs) ← expr L act args ns
    return (s1, [s!"mv_{p.name}_x{L}({", ".intercalate (xs ++ p.imms.map natLit)})"])
  | .bconst b, _ => return (#[], [if b then s!"mv_true_mx{L}()" else s!"mv_zero_mx{L}()"])
  | .isRn, _ => return (#[], [s!"(mathri_is_rn() ? mv_true_mx{L}() : mv_zero_mx{L}())"])
  | .expect c _, ns => expr L act c ns
  | .fma a b c, ns => do modify ({ · with fma := true }); tri "fma" .f32 a b c ns
  | .fma64 a b c, ns => do modify ({ · with fma := true }); tri "fma" .f64 a b c ns
  | .neg a, ns => un "neg" .f32 a ns
  | .neg64 a, ns => un "neg" .f64 a ns
  | .sqrt a, ns => un "sqrt" .f32 a ns
  | .sqrt64 a, ns => un "sqrt" .f64 a ns
  | .opq64 a, ns => expr L act a ns
  | .flag _ _ e, ns => expr L act e ns  -- in a called function's body (`dropFlags`)
  | .fail _, _ => throw "fail outside a cold function: only the scalar code of a cold call, run on the lanes that take it, may fail"
  | .abs a, ns => un "abs" .f32 a ns
  | .bits a, ns => un "bits" .f32 a ns
  | .ofBits a, ns => un "ofbits" (.bv 32) a ns
  | .bits64 a, ns => un "bits" .f64 a ns
  | .ofBits64 a, ns => un "ofbits" (.bv 64) a ns
  | @Exp.shl _ n a k, ns => do
    if k ≥ n then throw s!"shift by {k} of a {n}-bit word"
    let (s1, a) ← one' a ns
    return (s1, [s!"{← op "shl" L (.bv n)}({a}, {k})"])
  | @Exp.shr _ n a k, ns => do
    if k ≥ n then throw s!"shift by {k} of a {n}-bit word"
    let (s1, a) ← one' a ns
    return (s1, [s!"{← op "shr" L (.bv n)}({a}, {k})"])
  | @Exp.shlv _ n a k, ns => do
    -- the amount modulo `n`: masked unless its bound puts it below `n`
    let k : Exp Γ (.bv n) := if (← maxBy id k ns) < n then k else .and k (.word (BitVec.ofNat n (n - 1)))
    bin "shlv" (.bv n) a k ns
  | @Exp.shrv _ n a k, ns => do
    let k : Exp Γ (.bv n) := if (← maxBy id k ns) < n then k else .and k (.word (BitVec.ofNat n (n - 1)))
    bin "shrv" (.bv n) a k ns
  | @Exp.ult _ n a b, ns => do
    let (s1, r) ← bin "ult" (.bv n) a b ns
    if n = 64 then markW (r.headD "") 64
    return (s1, r)
  | @Exp.eq _ n a b, ns => do
    let (s1, r) ← bin "eq" (.bv n) a b ns
    if n = 64 then markW (r.headD "") 64
    return (s1, r)
  | .lt a b, ns => bin "lt" .f32 a b ns
  | .lt64 a b, ns => do
    let (s1, r) ← bin "lt" .f64 a b ns
    markW (r.headD "") 64
    return (s1, r)
  | .zext a, ns => un "zext" (.bv 32) a ns
  | .trunc a, ns => un "trunc" (.bv 64) a ns
  | .ext a, ns => un "ext" .f32 a ns
  | .rnd a, ns => un "rnd" .f64 a ns
  | .cvt a, ns => un "cvtf" (.bv 64) a ns
  | .cvt64 a, ns => un "cvtd" (.bv 64) a ns
  | @Exp.table _ n nm ws i, ns => do
    let len := ws.length
    if len = 0 ∨ len &&& (len - 1) ≠ 0 then
      throw s!"table of {len} entries: the length must be a power of two"
    -- a 64-bit table whose entries fit in 32 bits is stored as 32-bit words, zero-extended when
    -- read (the same values): a product of two such words is then a widening vector multiply
    liftM (m := Except String) (wordC n)
    let vs := ws.map (·.toNat)
    let w := tabWidth n vs false
    let narrow32 := w < n
    -- lane j of `mv_gather_uWxL(t, i, m)` is `t[i[j] & m]`. An index `(r & m) + k` with `m + k` in the
    -- table is `r` in the table from `k` on (`Lower.rows`), whatever `r` is: no lane, one that is not
    -- in use included, reads past the end
    let (i, m, k) := match Lower.startOf i with
      | some (r, m, k) => if m + k < len then (r, m, k) else (i, len - 1, 0)
      | none => (i, len - 1, 0)
    let (s1, i) ← one' i ns
    let v ← table nm w len vs
    let row := (← get).rowW.get? (nm, m, k) |>.filter fun _ => w = 64
    let k0 := match row with
      | some W => k - k % W
      | none => k
    let v := if k0 = 0 then v else s!"{v} + {natLit k0}"
    let g ← match row with
      | some W => pure s!"mv_row{W}_u64x{L}({v}, {i}, {m}u, {k - k0})"
      | none => pure s!"{← op "gather" L (.bv w)}({v}, {i}, {m}u)"
    if narrow32 then return (s1, [s!"{← op "zext" L (.bv 32)}({g})"])
    return (s1, [g])
  | .ite (.bconst k) a b, ns => expr L act (if k then a else b) ns
  | @Exp.ite _ t c a b, ns => do
    let (ex, d) := chain (.ite c a b)
    if ex.length ≥ chainMin && (match t with | .f32 => true | .bv 32 => true | _ => false) then
      -- flat: `e` the blend of the exceptions' values, `n` the running lanes that are none
      let ety ← vty L t
      let sel := s!"mv_sel_{← liftM (m := Except String) (elem t)}x{L}"
      let e ← fresh
      let n ← fresh
      let v ← fresh
      markW n 32
      let n0 ← match act with
        | some m => mconv L m 32
        | none => pure s!"mv_true_mx{L}()"
      let mut pre : Array String := #[s!"{mty L 32} {n} = {n0};"]
      let mut first := true
      for (ci, ai) in ex.reverse do
        let (s1, cs) ← one' ci ns
        let (s2, cv) ← named L .bool cs
        let cw ← mconv L cv 32
        let (sa, xa) ← expr L act ai ns
        let x ← match xa with
          | [x] => pure x
          | _ => throw "a chain of more than one component"
        pre := pre ++ s1 ++ s2 ++ sa
        pre := pre.push (if first then s!"{ety} {e} = {x};" else s!"{e} = {sel}({cw}, {x}, {e});")
        first := false
        pre := pre.push s!"{n} = mv_andn_mx{L}({n}, {cw});"
      let (sd, xd) ← expr L (some n) d ns
      let y ← match xd with
        | [y] => pure y
        | _ => throw "a chain of more than one component"
      if noCode sd then pre := pre.push s!"const {ety} {v} = {sel}({n}, {y}, {e});"
      else
        pre := pre.push s!"{ety} {v} = {e};"
        pre := pre ++ #[s!"if (mv_any_mx{L}({n})) \{"] ++ indent (sd.push s!"{v} = {sel}({n}, {y}, {v});") ++
          #["}"]
      modify fun st => { st with used := ((st.used.insert n).insert e).insert v }
      return (pre, [v])
    let (s1, c) ← one' c ns
    let (s2, c) ← named L .bool c
    let wc ← wOf c
    -- the lanes running each arm
    let mT ← fresh
    let mE ← fresh
    markW mT wc
    markW mE wc
    let (sa, xa) ← expr L (some mT) a ns
    let (sb, xb) ← expr L (some mE) b ns
    let used := (← get).used
    let mut pre := s1 ++ s2
    -- the blend of a component of type `ty`: `c` as it is for lanes of its width, else converted
    let mut cn : Option String := none
    let mut sels : Array (String → String → String) := #[]
    let mut rw : Array Nat := #[]
    for (ty, x) in t.leaves.zip xa do
      match ty with
      | .bool =>
        let w ← wOf x
        rw := rw.push w
        let cw ← mconv L c w
        sels := sels.push fun x y => s!"mv_sel_{md w}x{L}({cw}, {x}, {y})"
      | _ =>
        rw := rw.push 0
        let e ← liftM (m := Except String) (elem ty)
        if wc = 64 then
          if e == "f64" ∨ e == "u64" then
            sels := sels.push fun x y => s!"mv_seld_{e}x{L}({c}, {x}, {y})"
          else
            let n ← match cn with
              | some n => pure n
              | none => do
                let n ← fresh
                pre := pre.push s!"const mv_mx{L} {n} = mv_narrow_mdx{L}({c});"
                cn := some n
                pure n
            sels := sels.push fun x y => s!"mv_sel_{e}x{L}({n}, {x}, {y})"
        else sels := sels.push fun x y => s!"mv_sel_{e}x{L}({c}, {x}, {y})"
    -- the second arm's masks in the first's layout
    let mut xb' := #[]
    for (ty, y, w) in t.leaves.zip (xb.zip rw.toList) do
      xb' := xb'.push (← if ty matches .bool then mconv L y w else pure y)
    if noCode sa && noCode sb && !used.contains mT && !used.contains mE then
      -- plain arms: compute both and blend
      let mut r := #[]
      for ((f, w), x, y) in (sels.toList.zip rw.toList).zip (xa.zip xb'.toList) do
        let z := f x y
        markW z w
        r := r.push z
      return (pre, r.toList)
    let xT ← match act with
      | some m => pure s!"mv_and_{md wc}x{L}({← mconv L m wc}, {c})"
      | none => pure c
    let xE ← match act with
      | some m => pure s!"mv_andn_{md wc}x{L}({← mconv L m wc}, {c})"
      | none => pure s!"mv_not_{md wc}x{L}({c})"
    if !noCode sa || used.contains mT then pre := pre.push s!"const {mty L wc} {mT} = {xT};"
    if !noCode sb || used.contains mE then pre := pre.push s!"const {mty L wc} {mE} = {xE};"
    let vs ← t.leaves.mapM fun _ => fresh
    for ((ty, v), w) in (t.leaves.zip vs).zip rw.toList do
      if ty matches .bool then
        markW v w
        pre := pre.push s!"{mty L w} {v} = mv_zero_{md w}x{L}();"
      else pre := pre.push s!"{← vty L ty} {v} = {← op "zero" L ty}();"
    let asgA := ((vs.zip xa).map fun (v, x) => s!"{v} = {x};").toArray
    let mut asgB := #[]
    for (f, v, y) in sels.toList.zip (vs.zip xb'.toList) do
      asgB := asgB.push s!"{v} = {f v y};"
    let armA := if noCode sa then asgA
      else #[s!"if (mv_any_{md wc}x{L}({mT})) \{"] ++ indent (sa ++ asgA) ++ #["}"]
    let armB := if noCode sb then asgB
      else #[s!"if (mv_any_{md wc}x{L}({mE})) \{"] ++ indent (sb ++ asgB) ++ #["}"]
    modify fun st => { st with used := (vs.foldl (·.insert ·) st.used).insert mT |>.insert mE }
    return (pre ++ armA ++ armB, vs)
  | @Exp.let_ _ s _ nm e body, ns => do
    -- as in the scalar printer: an unread binding is dropped once the body is printed
    let vs ← nameVars nm s.leaves.length
    if let [v] := vs then
      noteBound v (← bound e ns)
      if s matches .bv _ then noteMax v (← maxBy id e ns)
      if s matches .bool then markW v (← mwidth e ns)
    let (s2, r) ← expr L act body (vs :: ns)
    let used := (← get).used
    if !vs.any used.contains then return (s2, r)
    let old := (← get).autos
    let (s1, es) ← expr L act e ns
    let mut s1 := s1
    let mut decls := #[]
    let mut ren := #[]
    for (ty, v, x) in s.leaves.zip (vs.zip es) do
      if used.contains v then
        -- as in the scalar printer, the name takes the place of the printer's own (but a mask's)
        if !(ty matches .bool) && (← get).autos.contains x && !old.contains x && (es.filter (· == x)).length = 1 then
          s1 := s1.map (replaceIdent x v)
          ren := ren.push (x, v)
          modify fun st => { st with autos := st.autos.erase x }
        else decls := decls.push (← decl L ty v x)
    return (s1 ++ decls.map (replaceIdents ren) ++ s2, r)
  | @Exp.unpack _ ts _ e body nms, ns => do
    if !(List.range ts.length).any (uses body) then
      return ← expr L act body ((split ts ((Ty.leavesL ts).map fun _ => "?")).reverse ++ ns)
    let old := (← get).autos
    let (s1, es) ← expr L act e ns
    let mut s1 := s1
    let bs ← tupBounds e.bare ns
    let mut xs := #[]
    let mut fresh_ := #[]
    let mut ren := #[]
    for (ty, x, nm) in (Ty.leavesL ts).zip (es.zip (leafNames ts nms)) do
      if !nm.isEmpty && !(ty matches .bool) && (← get).autos.contains x && !old.contains x &&
          (es.filter (· == x)).length = 1 then
        let v ← nameVar nm
        s1 := s1.map (replaceIdent x v)
        ren := ren.push (x, v)
        modify fun st => { st with autos := st.autos.erase x }
        xs := xs.push v
      else if isAtom x && (nm.isEmpty || !x.contains '.') then xs := xs.push x
      else
        let v ← nameVar nm
        xs := xs.push v
        fresh_ := fresh_.push (ty, v, x)
        if ty matches .bool then markW v (← wOf x)
      if let some b := bs[xs.size - 1]? then noteBound xs.back! b
    let (s2, r) ← expr L act body ((split ts xs.toList).reverse ++ ns)
    let used := (← get).used
    let mut decls := #[]
    for (ty, v, x) in fresh_ do
      if used.contains v then decls := decls.push (← decl L ty v x)
    -- the other components may read a variable that got a name
    return (s1 ++ decls.map (replaceIdents ren) ++ s2, r)
  | .tnil, _ => return (#[], [])
  | .tcons a b, ns => do
    let (s1, a) ← expr L act a ns
    let (s2, b) ← expr L act b ns
    return (s1 ++ s2, a ++ b)
  | @Exp.call _ ps t name hint body args params, ns => do
    let (s1, xs0) ← expr L act args ns
    let pts := Ty.leavesL ps
    if byLane name hint then
      -- the scalar function, on the running lanes one by one
      let (cname, isTup, fails) ← funDef ps t name hint body
        (fun m body ns' => Mathri.Emit.expr m body ns') params
      let rs := t.leaves
      let rty0 ← if isTup then pure s!"struct {cname}_r" else tyM t
      let some act := (if L < outLanes then none else act) |
        let (ls, vs) ← laneLoop L cname isTup fails rty0 (pts.zip xs0) rs act
        return (s1 ++ ls, vs)
      -- on more lanes the loop is a function of its own (cold as the scalar one), given the mask of the running lanes
      let vname := s!"{name}_lanes_x{L}"
      let vcname := s!"mathri_{vname}"
      let isTup' := rs.length != 1
      let rty ← if isTup' then pure s!"struct {vcname}_r" else vty L t
      let key := mixs [callKey ps t hint params body, hash L, 1]
      let f ← match (← get).funs.find? (·.name == vname) with
      | some g => if g.key != key then throw s!"two functions named '{vname}'" else pure g
      | none => do
        let st ← get
        let some scalar := st.funs.find? (s!"mathri_{·.name}" == cname) | throw s!"no function {cname}"
        set ({ funs := st.funs, tabs := st.tabs, taken := Std.HashSet.ofList ["act"] } : St)
        callFun scalar
        let pnames ← paramNames name params pts.length
        let (ls, vs) ← laneLoop L cname isTup fails rty0
          (pts.zip pnames) rs (some "act")
        let ret := if isTup' then s!"return ({rty})\{ {", ".intercalate vs} };" else s!"return {vs.headD ""};"
        let mut ps' := if fails then #["const char *mathri_fn"] else #[]
        for (ty, p) in pts.zip pnames do ps' := ps'.push s!"{← vty L ty} {p}"
        let mut fields := #[]
        for (ty, j) in rs.zip (List.range rs.length) do fields := fields.push s!"{← vty L ty} r{j};"
        let st' ← get
        set { st with funs := st'.funs, tabs := st'.tabs }
        let f : Fun := {
          name := vname, hint := some hint, noinline := true,
          struct_ := if isTup' then s!"{rty} \{ {" ".intercalate fields.toList} };\n" else "",
          proto := s!"{rty} {vcname}({", ".intercalate (ps'.push s!"mv_mx{L} act").toList})",
          body := " {\n" ++ "\n".intercalate (indent (ls.push ret)).toList ++ "\n}\n",
          fma := st'.fma, refs := st'.refs, fails, key }
        addFun f
        pure f
      callFun f
      let m ← mconv L act 32
      let mut xs1 := #[]
      for (ty, x) in pts.zip xs0 do
        xs1 := xs1.push (← if ty matches .bool then mconv L x 32 else pure x)
      let v ← if isTup' then nameVar "res" else fresh
      let c := s!"{vcname}({", ".intercalate ((if fails then ["mathri_fn"] else []) ++ xs1.toList ++ [m])})"
      return (s1.push s!"const {rty} {v} = {c};",
        if isTup' then (List.range rs.length).map (s!"{v}.r{·}") else [v])
    -- a vector function, given the mask of the running lanes
    if name.startsWith "mathri_" then throw s!"function name '{name}': the printer adds mathri_ itself"
    let vname := s!"{name}_x{L}"
    let cname := s!"mathri_{vname}"
    let isTup := match t with | .tup _ => true | _ => false
    let key := mixs [callKey ps t hint params body, hash L]
    let rty ← if isTup then pure s!"struct {cname}_r" else vty L t
    -- printed already: the same body, by its key
    let f ← match (← get).funs.find? (·.name == vname) with
    | some g => if g.key != key then throw s!"two functions named '{vname}'" else pure g
    | none => do
      let st ← get
      let body' := Lower.vector body
      set ({ funs := st.funs, tabs := st.tabs, taken := Std.HashSet.ofList ["act"], rowW := rowPlan body' } : St)
      let pnames ← paramNames name params pts.length
      let (lines, r) ← expr L (some "act") body' (split ps pnames).reverse
      -- for NEON, the scalar function on all the lanes one by one
      let neon ← if !neonLaneCalls.contains name then pure none else do
        let (sname, isTupS, failsS) ← funDef ps t name hint body
          (fun m body ns' => Mathri.Emit.expr m body ns') params
        let rtyS ← if isTupS then pure s!"struct {sname}_r" else tyM t
        let (ls, vs) ← laneLoop L sname isTupS failsS rtyS (pts.zip pnames) t.leaves none
        pure (some (ls.push (if isTup then s!"return (struct {cname}_r)\{ {", ".intercalate vs} };"
          else s!"return {vs.headD ""};")))
      let st' ← get
      set { st with funs := st'.funs, tabs := st'.tabs }
      let lines := tidy lines
      let mut params := if st'.fails then #["const char *mathri_fn"] else #[]
      let mut voids := #[]
      for (ty, p) in pts.zip pnames do
        params := params.push s!"{← vty L ty} {p}"
        if !st'.used.contains p then voids := voids.push s!"(void){p};"
      params := params.push s!"mv_mx{L} act"
      if !st'.used.contains "act" then voids := voids.push "(void)act;"
      let mut struct_ := ""
      if isTup then
        let mut fields := #[]
        for (ty, j) in t.leaves.zip (List.range t.leaves.length) do
          fields := fields.push s!"{← vty L ty} r{j};"
        struct_ := s!"struct {cname}_r \{ {" ".intercalate fields.toList} };\n"
      -- a mask result in 32-bit lanes (in the callee's state, where its widths are recorded)
      let st'' ← get
      set st'
      let mut r' := #[]
      for (ty, x) in t.leaves.zip r do
        r' := r'.push (← if ty matches .bool then mconv L x 32 else pure x)
      set st''
      let ret ← if isTup then pure s!"return (struct {cname}_r)\{ {", ".intercalate r'.toList} };"
        else pure s!"return {← one r'.toList};"
      let code := pool st'.vk ++ voids ++ lines.push ret
      let body' := match neon with
        | some ls => #["#if defined(MATHRI_LAYER_NEON)"] ++ voids ++ ls ++ #["#else"] ++ code ++ #["#endif"]
        | none => code
      let f : Fun := {
               name := vname, hint, struct_, noinline := isFramed name || vecRest.contains name || isTrigFull L name,
               proto := s!"{rty} {cname}({", ".intercalate params.toList})",
               body := " {\n" ++ "\n".intercalate (indent body').toList ++ "\n}\n",
               fma := st'.fma, refs := st'.refs, fails := st'.fails, key }
      addFun f
      pure f
    callFun f
    let fails := f.fails
    let v ← if isTup then nameVar "res" else fresh
    let m ← match act with
      | some m => mconv L m 32
      | none => pure s!"mv_true_mx{L}()"
    let mut xs1 := #[]
    for (ty, x) in pts.zip xs0 do
      xs1 := xs1.push (← if ty matches .bool then mconv L x 32 else pure x)
    let c := s!"{cname}({", ".intercalate ((if fails then ["mathri_fn"] else []) ++ xs1.toList ++ [m])})"
    let stmts := s1.push s!"const {rty} {v} = {c};"
    return (stmts, if isTup then (List.range t.leaves.length).map (s!"{v}.r{·}") else [v])
where
  one' {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ns : List (List String)) : M (Array String × String) := do
    let (s, x) ← expr L act e ns
    return (s, ← one x)
  /-- `o` on the operands' type `ty` -/
  bin {Γ : List Ty} {t : Ty} (o : String) (ty : Ty) (a b : Exp Γ t) (ns : List (List String)) :
      M (Array String × List String) := do
    let (s1, a) ← one' a ns
    let (s2, b) ← one' b ns
    return (s1 ++ s2, [s!"{← op o L ty}({a}, {b})"])
  tri {Γ : List Ty} {t : Ty} (o : String) (ty : Ty) (a b c : Exp Γ t) (ns : List (List String)) :
      M (Array String × List String) := do
    let (s1, a) ← one' a ns
    let (s2, b) ← one' b ns
    let (s3, c) ← one' c ns
    return (s1 ++ s2 ++ s3, [s!"{← op o L ty}({a}, {b}, {c})"])
  un {Γ : List Ty} {s : Ty} (o : String) (ty : Ty) (a : Exp Γ s) (ns : List (List String)) :
      M (Array String × List String) := do
    let (s1, a) ← one' a ns
    return (s1, [s!"{← op o L ty}({a})"])

/-- The lane counts printed: 128-, 256- and 512-bit vectors of binary32 (4, 8, 16 lanes) and of
binary64 (2, 4, 8 lanes). -/
def lanes32 : List Nat := [4, 8, 16]
def lanes64 : List Nat := [2, 4, 8]

/-- `MATHRI_VEC256` and `MATHRI_VEC512`: the public functions on 256- and 512-bit vectors exist where
the target has registers that wide (on x86, AVX and AVX-512F), so that the calling convention of a
public function does not depend on the compiler's flags; elsewhere (AArch64, whose convention does
not) they all exist. -/
def widthGuards : String := "
#if !(defined(__x86_64__) || defined(__i386__)) || defined(__AVX__)
#define MATHRI_VEC256 1
#endif
#if !(defined(__x86_64__) || defined(__i386__)) || defined(__AVX512F__)
#define MATHRI_VEC512 1
#endif
"

/-- The guard of the public functions on vectors of this many bytes, if any. -/
def guard (bytes : Nat) : Option String :=
  if bytes ≤ 16 then none else if bytes ≤ 32 then some "MATHRI_VEC256" else some "MATHRI_VEC512"

/-- The layer: the vector types `mv_TxL` (`T` = `f32`, `f64`, `u32`, `u64`; `m` for masks, lanes
`-1` or `0`) and the operations `mv_OP_TxL` the printer calls, for 2 to 16 lanes, each lane by lane
the scalar operation. This is the reference implementation, on GCC/Clang vector types: C operators,
`mathri_convertvector`, and the shims below (FMA, lane tests, gathers). -/
def prelude : String := Id.run do
  let mut out := "
#ifndef MATHRI_VEC128
#error \"mathri: the library needs GNU C vector extensions (GCC or Clang)\"
#endif

/* The ISA shim: FMA by x86 or NEON intrinsics, for compilers without clang's vector builtins (GCC)
   or with MATHRI_VEC_NO_BUILTINS; AVX2 gathers (below). Only the functions of MATHRI_FMA targets
   call the FMA. MATHRI_VEC_FALLBACK leaves only per-lane code. */
#if !defined(MATHRI_VEC_FALLBACK) && defined(__FMA__) && (defined(__x86_64__) || defined(__i386__))
#include <immintrin.h>
#define MATHRI_X86_FMA 1
#endif
#if !defined(MATHRI_VEC_FALLBACK) && defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>
#define MATHRI_NEON_FMA 1
#endif
#if MATHRI_HAS_ELEMENTWISE_FMA && !defined(MATHRI_VEC_NO_BUILTINS) && !defined(MATHRI_VEC_FALLBACK)
#define MATHRI_BUILTIN_FMA 1
#endif
#if MATHRI_HAS_REDUCE_OR && !defined(MATHRI_VEC_NO_BUILTINS) && !defined(MATHRI_VEC_FALLBACK)
#define MATHRI_BUILTIN_REDUCE 1
#endif
#define MV_INLINE static inline MATHRI_UNUSED MATHRI_ALWAYS_INLINE
/* MV_UNROLL, before each loop over the lanes around a scalar call: c/prelude.h. */
"
  let Ls := [2, 4, 8, 16]
  for L in Ls do
    for (e, c, w) in [("f32", "float", 4), ("f64", "double", 8), ("u32", "uint32_t", 4),
        ("u64", "uint64_t", 8), ("m32", "int32_t", 4), ("i64", "int64_t", 8)] do
      -- the public types are `mathri.h`'s (`headerTypes`)
      if !(e == "f32" && lanes32.contains L || e == "f64" && lanes64.contains L || e == "i64") then
        out := out ++ s!"typedef {c} mathri_{e}x{L} MATHRI_VECTOR_SIZE({w * L});\n"
  -- the gather policy (all layers): see the reference layer's table reads below
  out := out ++ "
#ifndef MATHRI_GATHER_MIN
#if defined(__GNUC__) && !defined(__clang__) && !defined(__AVX512F__)
#define MATHRI_GATHER_MIN 8
#else
#define MATHRI_GATHER_MIN 0
#endif
#endif

/* The layer: by intrinsics for AVX-512 (F, VL, DQ, BW), AVX2 (with FMA) and NEON; elsewhere, and
   with MATHRI_VEC_REFERENCE, MATHRI_VEC_NO_BUILTINS or MATHRI_VEC_FALLBACK, the reference layer. */
#if !defined(MATHRI_VEC_REFERENCE) && !defined(MATHRI_VEC_NO_BUILTINS) && !defined(MATHRI_VEC_FALLBACK)
#if defined(__AVX512F__) && defined(__AVX512VL__) && defined(__AVX512DQ__) && defined(__AVX512BW__) && defined(__FMA__)
#define MATHRI_LAYER_AVX512 1
#elif defined(__AVX2__) && defined(__FMA__)
#define MATHRI_LAYER_AVX2 1
#elif defined(__aarch64__) && defined(__ARM_NEON)
#define MATHRI_LAYER_NEON 1
#endif
#endif
#if defined(MATHRI_LAYER_AVX512)
" ++ Layer.layer Layer.avx512 ++ "
#elif defined(MATHRI_LAYER_AVX2)
" ++ Layer.layer Layer.avx2 ++ "
#elif defined(MATHRI_LAYER_NEON)
" ++ Layer.layer Layer.neon ++ "
#else
"
  for L in Ls do
    for e in ["f32", "f64", "u32", "u64"] do
      out := out ++ s!"typedef mathri_{e}x{L} mv_{e}x{L};\n"
      out := out ++ s!"#define MV_K_{e}x{L}(x) \{{", ".intercalate (List.replicate L "x")}}\n"
      out := out ++ Layer.poolWhole s!"{e}x{L}"
    out := out ++ s!"typedef mathri_m32x{L} mv_mx{L};\n"
  -- FMA, by increasing width: a vector wider than the intrinsics is done as its two halves
  for L in Ls do
    for (e, f, eb, sfx, neon) in [("f32", "mathri_fmaf", 4, "ps", "f32"), ("f64", "mathri_fma", 8, "pd", "f64")] do
      let t := s!"mathri_{e}x{L}"
      let bytes := eb * L
      let d := if e == "f64" then "d" else ""
      let x86 : String := match bytes with
        | 16 => s!"#elif defined(MATHRI_X86_FMA)\n  return ({t})_mm_fmadd_{sfx}((__m128{d})a, (__m128{d})b, (__m128{d})c);\n"
        | 32 => s!"#elif defined(MATHRI_X86_FMA) && defined(__AVX__)\n  return ({t})_mm256_fmadd_{sfx}((__m256{d})a, (__m256{d})b, (__m256{d})c);\n"
        | 64 => s!"#elif defined(MATHRI_X86_FMA) && defined(__AVX512F__)\n  return ({t})_mm512_fmadd_{sfx}((__m512{d})a, (__m512{d})b, (__m512{d})c);\n"
        | _ => ""
      let nt := if e == "f32" then "float32x4_t" else "float64x2_t"
      let arm : String := match bytes with
        | 16 => s!"#elif defined(MATHRI_NEON_FMA)\n  return ({t})vfmaq_{neon}(({nt})c, ({nt})a, ({nt})b);\n"
        | 8 => if e == "f32" then s!"#elif defined(MATHRI_NEON_FMA)\n  return ({t})vfma_f32((float32x2_t)c, (float32x2_t)a, (float32x2_t)b);\n" else ""
        | _ => ""
      let split : String := if bytes > 16 then
          let h := s!"mathri_{e}x{L / 2}"
          s!"#elif defined(MATHRI_X86_FMA) || defined(MATHRI_NEON_FMA)
  union \{ {t} v; {h} h[2]; } ua, ub, uc, r;
  ua.v = a;
  ub.v = b;
  uc.v = c;
  r.h[0] = mv_fma_{e}x{L / 2}(ua.h[0], ub.h[0], uc.h[0]);
  r.h[1] = mv_fma_{e}x{L / 2}(ua.h[1], ub.h[1], uc.h[1]);
  return r.v;
"
        else ""
      out := out ++ s!"
MV_INLINE {t} mv_fma_{e}x{L}({t} a, {t} b, {t} c) \{
#if defined(MATHRI_BUILTIN_FMA)
  return mathri_elementwise_fma(a, b, c);
{x86}{arm}{split}#else
  {t} r = a;
  for (int i = 0; i < {L}; i++) r[i] = {f}(a[i], b[i], c[i]);
  return r;
#endif
}
"
  -- Table reads: lane by lane, a vector literal. A gather instruction is used where it measured
  -- faster (Zen 5): GCC with AVX2 and without AVX-512F, which builds a 512-bit literal through the
  -- stack, from 8 lanes on. `-DMATHRI_GATHER_MIN=n` sets the lane count from which gathers are
  -- used where AVX2 is (0 for never). A vector wider than one instruction is two halves joined in
  -- registers, never through memory (a load over two stores would wait for both).
  out := out ++ "
#if !defined(MATHRI_VEC_FALLBACK) && defined(__AVX2__) && MATHRI_HAS_SHUFFLEVECTOR
#define MATHRI_X86_GATHER 1
#endif
"
  let idx (a b : Nat) := ", ".intercalate ((List.range (b - a)).map fun k => toString (a + k))
  let iTy (b : Nat) : String := if b ≤ 16 then "__m128i" else if b ≤ 32 then "__m256i" else "__m512i"
  -- the instructions: `mathri_hwgather_uWxL`, under MATHRI_X86_GATHER
  out := out ++ "#ifdef MATHRI_X86_GATHER\n"
  for L in Ls do
    for (w, ct) in [(32, "uint32_t"), (64, "uint64_t")] do
      let t := s!"mathri_u{w}x{L}"
      let ii := s!"({iTy (4 * L)})(i & m)"
      let direct : Option (String × String) :=
        if w = 32 then
          if L = 4 then some ("1", s!"({t})_mm_i32gather_epi32((const int *)tb, {ii}, 4)")
          else if L = 8 then some ("1", s!"({t})_mm256_i32gather_epi32((const int *)tb, {ii}, 4)")
          else if L = 16 then some ("defined(__AVX512F__)", s!"({t})_mm512_i32gather_epi32({ii}, (const void *)tb, 4)")
          else none
        else
          if L = 2 then some ("1", s!"({t})_mm_i32gather_epi64((const long long *)tb, (__m128i)mathri_shufflevector(i & m, i & m, 0, 1, 0, 1), 8)")
          else if L = 4 then some ("1", s!"({t})_mm256_i32gather_epi64((const long long *)tb, {ii}, 8)")
          else if L = 8 then some ("defined(__AVX512F__)", s!"({t})_mm512_i32gather_epi64({ii}, (const void *)tb, 8)")
          else none
      let h := L / 2
      -- in registers where the whole vector fits one (AVX-512F); else the vector lives in memory
      -- anyway, and a union stores the halves as wholes, read back as wholes
      let halves := s!"#if defined(__AVX512F__) && {w * L} <= 512
  return mathri_shufflevector(
      mathri_hwgather_u{w}x{h}(tb, mathri_shufflevector(i, i, {idx 0 h}), m),
      mathri_hwgather_u{w}x{h}(tb, mathri_shufflevector(i, i, {idx h L}), m), {idx 0 L});
#else
  union \{ {t} v; mathri_u{w}x{h} h[2]; } r;
  r.h[0] = mathri_hwgather_u{w}x{h}(tb, mathri_shufflevector(i, i, {idx 0 h}), m);
  r.h[1] = mathri_hwgather_u{w}x{h}(tb, mathri_shufflevector(i, i, {idx h L}), m);
  return r.v;
#endif
"
      let body := match direct with
        | some ("1", e) => s!"  return {e};\n"
        | some (c, e) => s!"#if {c}\n  return {e};\n#else\n{halves}#endif\n"
        | none => if L ≥ 4 then halves else ""
      if body ≠ "" then
        out := out ++ s!"static inline MATHRI_UNUSED MATHRI_ALWAYS_INLINE {t} mathri_hwgather_u{w}x{L}(const {ct} *tb, mathri_u32x{L} i, uint32_t m) \{\n{body}}\n"
  out := out ++ "#endif\n"
  -- the table reads of the generated code: `mv_gather_uWxL(t, i, m)` is lane k of `t[i[k] & m]`
  for L in Ls do
    for (w, ct) in [(32, "uint32_t"), (64, "uint64_t")] do
      let t := s!"mathri_u{w}x{L}"
      let lit := ", ".intercalate ((List.range L).map fun k => s!"tb[i[{k}] & m]")
      let hw := if w = 32 ∧ L = 2 then "" else
        s!"#if defined(MATHRI_X86_GATHER)
  if (MATHRI_GATHER_MIN > 0 && {L} >= MATHRI_GATHER_MIN) return mathri_hwgather_u{w}x{L}(tb, i, m);
#endif
"
      out := out ++ s!"
static inline MATHRI_UNUSED MATHRI_ALWAYS_INLINE {t} mv_gather_u{w}x{L}(const {ct} *tb, mathri_u32x{L} i, uint32_t m) \{
{hw}  return ({t})\{{lit}};
}
"
    for W in [2, 4, 8] do
      out := out ++ s!"#define mv_row{W}_u64x{L}(t, i, m, k) mv_gather_u64x{L}((t) + (k), i, m)\n"
  -- the rest, by C operators and conversions
  for L in Ls do
    let m := s!"mv_mx{L}"
    let f := s!"MV_INLINE"
    let mut o := ""
    for e in ["f32", "f64", "u32", "u64"] do
      let t := s!"mv_{e}x{L}"
      for (n, opr) in [("add", "+"), ("sub", "-"), ("mul", "*")] do
        o := o ++ s!"{f} {t} mv_{n}_{e}x{L}({t} a, {t} b) \{ return a {opr} b; }\n"
      o := o ++ s!"{f} {t} mv_zero_{e}x{L}(void) \{ return ({t})MV_K_{e}x{L}(0); }\n"
      o := o ++ s!"{f} void mv_store_{e}x{L}(void *p, {t} a) \{ mathri_memcpy(p, &a, sizeof a); }\n"
      o := o ++ s!"{f} {t} mv_load_{e}x{L}(const void *p) \{ {t} a; mathri_memcpy(&a, p, sizeof a); return a; }\n"
      let w := if e == "f32" ∨ e == "u32" then 32 else 64
      let mw := if w = 32 then s!"(mathri_u32x{L})mk" else s!"(mathri_u64x{L})mathri_convertvector(mk, mathri_i64x{L})"
      o := o ++ s!"{f} {t} mv_sel_{e}x{L}({m} mk, {t} a, {t} b) \{
  const mathri_u{w}x{L} w = {mw};
  return ({t})(((mathri_u{w}x{L})a & w) | ((mathri_u{w}x{L})b & ~w));
}
"
    for (e, w, sq, v128, i128) in [("f32", 32, "mathri_sqrtf", "__m128", "_mm_sqrt_ps"),
        ("f64", 64, "mathri_sqrt", "__m128d", "_mm_sqrt_pd")] do
      let t := s!"mv_{e}x{L}"
      let sse := if L * w < 128 then "" else s!"#elif defined(__SSE2__) && !defined(MATHRI_VEC_FALLBACK)
  {t} r;
  for (size_t i = 0; i < sizeof a; i += 16) \{
    {v128} v;
    mathri_memcpy(&v, (const char *)&a + i, 16);
    v = {i128}(v);
    mathri_memcpy((char *)&r + i, &v, 16);
  }
  return r;
"
      o := o ++ s!"{f} {t} mv_neg_{e}x{L}({t} a) \{ return -a; }\n"
      -- the square root: clang's builtin, else 128 bits at a time (SSE2), else lane by lane (the
      -- scalar instruction, which no compiler puts together)
      o := o ++ s!"{f} {t} mv_sqrt_{e}x{L}({t} a) \{
#if MATHRI_HAS_ELEMENTWISE_SQRT && !defined(MATHRI_VEC_NO_BUILTINS) && !defined(MATHRI_VEC_FALLBACK)
  return mathri_elementwise_sqrt(a);
{sse}#else
  {t} r = a;
  for (int i = 0; i < {L}; i++) r[i] = {sq}(a[i]);
  return r;
#endif
}
"
      o := o ++ s!"{f} {t} mv_div_{e}x{L}({t} a, {t} b) \{ return a / b; }\n"
    o := o ++ s!"{f} mv_f32x{L} mv_abs_f32x{L}(mv_f32x{L} a) \{ return (mv_f32x{L})((mathri_u32x{L})a & 0x7fffffffu); }\n"
    -- the primitive `Mathri.F64.rnePrim`
    o := o ++ s!"{f} mv_f64x{L} mv_rne64_x{L}(mv_f64x{L} a) \{
  mv_f64x{L} r = a;
  for (int i = 0; i < {L}; i++) r[i] = mathri_rne64(a[i]);
  return r;
}
"
    for e in ["u32", "u64"] do
      let t := s!"mv_{e}x{L}"
      for (n, opr) in [("and", "&"), ("or", "|"), ("xor", "^")] do
        o := o ++ s!"{f} {t} mv_{n}_{e}x{L}({t} a, {t} b) \{ return a {opr} b; }\n"
      o := o ++ s!"{f} {t} mv_shl_{e}x{L}({t} a, int k) \{ return a << k; }\n"
      o := o ++ s!"{f} {t} mv_shr_{e}x{L}({t} a, int k) \{ return a >> k; }\n"
      -- by the lanes of `k`, each below the width (`expr` masks it otherwise)
      o := o ++ s!"{f} {t} mv_shlv_{e}x{L}({t} a, {t} k) \{ return a << k; }\n"
      o := o ++ s!"{f} {t} mv_shrv_{e}x{L}({t} a, {t} k) \{ return a >> k; }\n"
    -- products where the printer's bounds put both factors (`mulw`) or the first (`mulh`) below 2^32
    o := o ++ s!"{f} mv_u64x{L} mv_mulw_u64x{L}(mv_u64x{L} a, mv_u64x{L} b) \{ return a * b; }\n"
    o := o ++ s!"{f} mv_u64x{L} mv_mulh_u64x{L}(mv_u64x{L} a, mv_u64x{L} b) \{ return a * b; }\n"
    o := o ++ s!"{f} {m} mv_ult_u32x{L}(mv_u32x{L} a, mv_u32x{L} b) \{ return ({m})(a < b); }\n"
    o := o ++ s!"{f} {m} mv_eq_u32x{L}(mv_u32x{L} a, mv_u32x{L} b) \{ return ({m})(a == b); }\n"
    -- masks of 64-bit lanes
    let md := s!"mv_mdx{L}"
    o := o ++ s!"typedef mathri_i64x{L} {md};\n"
    o := o ++ s!"{f} {md} mv_ult_u64x{L}(mv_u64x{L} a, mv_u64x{L} b) \{ return ({md})(a < b); }\n"
    o := o ++ s!"{f} {md} mv_eq_u64x{L}(mv_u64x{L} a, mv_u64x{L} b) \{ return ({md})(a == b); }\n"
    o := o ++ s!"{f} {md} mv_lt_f64x{L}(mv_f64x{L} a, mv_f64x{L} b) \{ return ({md})(a < b); }\n"
    o := o ++ s!"{f} {m} mv_narrow_mdx{L}({md} a) \{ return mathri_convertvector(a, {m}); }\n"
    o := o ++ s!"{f} {md} mv_widen_mx{L}({m} a) \{ return mathri_convertvector(a, {md}); }\n"
    o := o ++ s!"{f} {md} mv_and_mdx{L}({md} a, {md} b) \{ return a & b; }\n"
    o := o ++ s!"{f} {md} mv_andn_mdx{L}({md} a, {md} b) \{ return a & ~b; }\n"
    o := o ++ s!"{f} {md} mv_not_mdx{L}({md} a) \{ return ~a; }\n"
    o := o ++ s!"{f} {md} mv_true_mdx{L}(void) \{ return ({md})MV_K_u64x{L}(~(uint64_t)0); }\n"
    o := o ++ s!"{f} {md} mv_zero_mdx{L}(void) \{ return ({md})MV_K_u64x{L}(0); }\n"
    o := o ++ s!"{f} {md} mv_sel_mdx{L}({md} k, {md} a, {md} b) \{ return (a & k) | (b & ~k); }\n"
    for e in ["f64", "u64"] do
      o := o ++ s!"{f} mv_{e}x{L} mv_seld_{e}x{L}({md} k, mv_{e}x{L} a, mv_{e}x{L} b) \{ return (mv_{e}x{L})(((mathri_u64x{L})a & (mathri_u64x{L})k) | ((mathri_u64x{L})b & ~(mathri_u64x{L})k)); }\n"
    o := o ++ s!"{f} {m} mv_lt_f32x{L}(mv_f32x{L} a, mv_f32x{L} b) \{ return ({m})(a < b); }\n"
    o := o ++ s!"{f} mv_u32x{L} mv_bits_f32x{L}(mv_f32x{L} a) \{ return (mv_u32x{L})a; }\n"
    o := o ++ s!"{f} mv_f32x{L} mv_ofbits_u32x{L}(mv_u32x{L} a) \{ return (mv_f32x{L})a; }\n"
    o := o ++ s!"{f} mv_u64x{L} mv_bits_f64x{L}(mv_f64x{L} a) \{ return (mv_u64x{L})a; }\n"
    o := o ++ s!"{f} mv_f64x{L} mv_ofbits_u64x{L}(mv_u64x{L} a) \{ return (mv_f64x{L})a; }\n"
    -- lane by lane: the multiple is the instruction's own operand
    o := o ++ s!"#define mv_nearf_x{L}(a, s) __extension__ (\{ const mv_f32x{L} a_ = (a); mv_f32x{L} r_; for (int i_ = 0; i_ < {L}; i_++) r_[i_] = mathri_nearf(a_[i_], s); r_; })\n"
    o := o ++ Layer.nearOps L
    o := o ++ s!"{f} mv_u64x{L} mv_zext_u32x{L}(mv_u32x{L} a) \{ return mathri_convertvector(a, mv_u64x{L}); }\n"
    o := o ++ s!"{f} mv_u32x{L} mv_trunc_u64x{L}(mv_u64x{L} a) \{ return mathri_convertvector(a, mv_u32x{L}); }\n"
    o := o ++ s!"{f} mv_f64x{L} mv_ext_f32x{L}(mv_f32x{L} a) \{ return mathri_convertvector(a, mv_f64x{L}); }\n"
    o := o ++ s!"{f} mv_f32x{L} mv_rnd_f64x{L}(mv_f64x{L} a) \{ return mathri_convertvector(a, mv_f32x{L}); }\n"
    o := o ++ s!"{f} mv_f32x{L} mv_cvtf_u64x{L}(mv_u64x{L} a) \{ return mathri_convertvector((mathri_i64x{L})a, mv_f32x{L}); }\n"
    o := o ++ s!"{f} mv_f64x{L} mv_cvtd_u64x{L}(mv_u64x{L} a) \{ return mathri_convertvector((mathri_i64x{L})a, mv_f64x{L}); }\n"
    -- the primitives of `Mathri.IR.PrimNear`
    o := o ++ s!"{f} mv_f64x{L} mv_rintd_x{L}(mv_f64x{L} a) \{ mv_f64x{L} r = a; for (int i = 0; i < {L}; i++) r[i] = mathri_rintd(a[i]); return r; }\n"
    o := o ++ s!"{f} mv_u32x{L} mv_rintw_x{L}(mv_f64x{L} a) \{ mv_u32x{L} r; for (int i = 0; i < {L}; i++) r[i] = mathri_rintw(a[i]); return r; }\n"
    o := o ++ s!"{f} mv_f64x{L} mv_snapd_x{L}(mv_f64x{L} a) \{ return (mv_f64x{L})(((mathri_u64x{L})a + 0x10000000) & ~UINT64_C(0x1fffffff)); }\n"
    -- masks
    o := o ++ s!"{f} {m} mv_and_mx{L}({m} a, {m} b) \{ return a & b; }\n"
    o := o ++ s!"{f} {m} mv_andn_mx{L}({m} a, {m} b) \{ return a & ~b; }\n"
    o := o ++ s!"{f} {m} mv_not_mx{L}({m} a) \{ return ~a; }\n"
    o := o ++ s!"{f} {m} mv_true_mx{L}(void) \{ return ({m})MV_K_u32x{L}(-1); }\n"
    o := o ++ s!"{f} {m} mv_zero_mx{L}(void) \{ return ({m})MV_K_u32x{L}(0); }\n"
    o := o ++ s!"{f} {m} mv_sel_mx{L}({m} mk, {m} a, {m} b) \{ return (a & mk) | (b & ~mk); }\n"
    o := o ++ s!"{f} void mv_store_mx{L}(int32_t *p, {m} a) \{ mathri_memcpy(p, &a, sizeof a); }\n"
    o := o ++ s!"{f} {m} mv_load_mx{L}(const int32_t *p) \{ {m} a; mathri_memcpy(&a, p, sizeof a); return a; }\n"
    o := o ++ s!"{f} int mv_any_mx{L}({m} a) \{
#ifdef MATHRI_BUILTIN_REDUCE
  return mathri_reduce_or(a) != 0;
#else
  int32_t r = 0;
  for (int i = 0; i < {L}; i++) r |= a[i];
  return r != 0;
#endif
}
"
    o := o ++ s!"{f} int mv_any_mdx{L}(mv_mdx{L} a) \{ return mv_any_mx{L}(mv_narrow_mdx{L}(a)); }\n"
    o := o ++ s!"{f} void mv_store_mdx{L}(int32_t *p, mv_mdx{L} a) \{ mv_store_mx{L}(p, mv_narrow_mdx{L}(a)); }\n"
    -- the public types
    for e in ["f32", "f64"] do
      o := o ++ s!"{f} mv_{e}x{L} mv_in_{e}x{L}(mathri_{e}x{L} a) \{ return a; }\n"
      o := o ++ s!"{f} mathri_{e}x{L} mv_out_{e}x{L}(mv_{e}x{L} a) \{ return a; }\n"
    o := o ++ s!"{f} mv_u64x{L} mv_in_i64x{L}(mathri_i64x{L} a) \{ return (mv_u64x{L})a; }\n"
    out := out ++ "\n" ++ o
  out := out ++ "#endif\n"
  return out

/-- The results of the interval versions (`mathri_<f>_in`): a pair `lo`, `hi`, of scalars or of
vectors (`mathri_f32x4_in` holds the four `lo` in one vector and the four `hi` in another). Printed
in `mathri.h`, once. -/
def inTypes : String := Id.run do
  let mut out := "#ifndef MATHRI_IN_TYPES
#define MATHRI_IN_TYPES 1
/* The interval versions mathri_<f>_in return lo <= f(x) <= hi with no finite value of the format
   strictly between lo and hi (lo == hi when f(x) is that value, best effort); the SPMD versions
   _xL return a vector of the lo and one of the hi. */
typedef struct mathri_f32_in { float lo, hi; } mathri_f32_in;
typedef struct mathri_f64_in { double lo, hi; } mathri_f64_in;
#ifdef MATHRI_VEC128
"
  for L in lanes32 do
    out := out ++ s!"typedef struct mathri_f32x{L}_in \{ mathri_f32x{L} lo, hi; } mathri_f32x{L}_in;\n"
  for L in lanes64 do
    out := out ++ s!"typedef struct mathri_f64x{L}_in \{ mathri_f64x{L} lo, hi; } mathri_f64x{L}_in;\n"
  return out ++ "#endif\n#endif\n"

/-- The results of `mathri_sincos_<a>` and its like (`Mathri.InFamily.sincos`), printed in the header of
a library that has one. -/
def sincosTypes : String := Id.run do
  let mut out := "#ifndef MATHRI_SINCOS_TYPES
#define MATHRI_SINCOS_TYPES 1
/* The functions that return a sine and a cosine at once; the SPMD versions _xL return a vector of
   the sines and one of the cosines. */
typedef struct mathri_f32_sincos { float sin, cos; } mathri_f32_sincos;
typedef struct mathri_f64_sincos { double sin, cos; } mathri_f64_sincos;
#ifdef MATHRI_VEC128
"
  for L in lanes32 do
    out := out ++ s!"typedef struct mathri_f32x{L}_sincos \{ mathri_f32x{L} sin, cos; } mathri_f32x{L}_sincos;\n"
  for L in lanes64 do
    out := out ++ s!"typedef struct mathri_f64x{L}_sincos \{ mathri_f64x{L} sin, cos; } mathri_f64x{L}_sincos;\n"
  return out ++ "#endif\n#endif\n"

/-- The vector types of the public names, in `mathri.h`, with the guards of their widths: the
vectors exist only with GNU C vector extensions (`MATHRI_VEC128`), so that another compiler still
reads the header for the scalar names. -/
def headerTypes : String := Id.run do
  let mut out := "#include <stdint.h>\n\n#if defined(__GNUC__) || defined(__clang__)\n" ++
    "#define MATHRI_VEC128 1\n" ++ (widthGuards.drop 1).toString
  for L in lanes32 do
    out := out ++ s!"typedef float mathri_f32x{L} __attribute__((vector_size({4 * L})));\n"
  for L in lanes64 do
    out := out ++ s!"typedef double mathri_f64x{L} __attribute__((vector_size({8 * L})));\n"
  -- the integer argument of `pown`, and of `jn`, on any lane count
  for L in [2, 4, 8, 16] do
    out := out ++ s!"typedef int64_t mathri_i64x{L} __attribute__((vector_size({8 * L})));\n"
  for L in [2, 4, 8, 16] do
    out := out ++ s!"typedef int32_t mathri_i32x{L} __attribute__((vector_size({4 * L})));\n"
  return out ++ "#endif\n"

/-- The expression without its `flag` nodes, in the inline functions it calls too but not in the cold
ones (which the scalar printer shares by name): the SPMD versions leave the exception flags unspecified, and
the analyses here (`cheap`, `chain`, `bound`, `mwidth`) see the program as it is without them. -/
partial def dropFlags {Γ : List Ty} {t : Ty} : Exp Γ t → Exp Γ t
  | .flag _ _ e => dropFlags e
  | .var i => .var i
  | .f32 w => .f32 w
  | .word w => .word w
  | .f64 w => .f64 w
  | .add a b => .add (dropFlags a) (dropFlags b)
  | .sub a b => .sub (dropFlags a) (dropFlags b)
  | .mul a b => .mul (dropFlags a) (dropFlags b)
  | .div a b => .div (dropFlags a) (dropFlags b)
  | .fma a b c => .fma (dropFlags a) (dropFlags b) (dropFlags c)
  | .neg a => .neg (dropFlags a)
  | .abs a => .abs (dropFlags a)
  | .bits a => .bits (dropFlags a)
  | .ofBits a => .ofBits (dropFlags a)
  | .xor a b => .xor (dropFlags a) (dropFlags b)
  | .and a b => .and (dropFlags a) (dropFlags b)
  | .or a b => .or (dropFlags a) (dropFlags b)
  | .iadd a b => .iadd (dropFlags a) (dropFlags b)
  | .isub a b => .isub (dropFlags a) (dropFlags b)
  | .imul a b => .imul (dropFlags a) (dropFlags b)
  | .umulhi a b => .umulhi (dropFlags a) (dropFlags b)
  | .bconst b => .bconst b
  | .isRn => .isRn
  | .expect c v => .expect (dropFlags c) v
  | .shl a k => .shl (dropFlags a) k
  | .shr a k => .shr (dropFlags a) k
  | .shlv a b => .shlv (dropFlags a) (dropFlags b)
  | .shrv a b => .shrv (dropFlags a) (dropFlags b)
  | .ult a b => .ult (dropFlags a) (dropFlags b)
  | .eq a b => .eq (dropFlags a) (dropFlags b)
  | .zext a => .zext (dropFlags a)
  | .trunc a => .trunc (dropFlags a)
  | .table nm ws i => .table nm ws (dropFlags i)
  | .cvt a => .cvt (dropFlags a)
  | .lt a b => .lt (dropFlags a) (dropFlags b)
  | .lt64 a b => .lt64 (dropFlags a) (dropFlags b)
  | .ite c a b => .ite (dropFlags c) (dropFlags a) (dropFlags b)
  | .let_ nm e body => .let_ nm (dropFlags e) (dropFlags body)
  | .add64 a b => .add64 (dropFlags a) (dropFlags b)
  | .sub64 a b => .sub64 (dropFlags a) (dropFlags b)
  | .mul64 a b => .mul64 (dropFlags a) (dropFlags b)
  | .div64 a b => .div64 (dropFlags a) (dropFlags b)
  | .ext a => .ext (dropFlags a)
  | .rnd a => .rnd (dropFlags a)
  | .bits64 a => .bits64 (dropFlags a)
  | .ofBits64 a => .ofBits64 (dropFlags a)
  | .cvt64 a => .cvt64 (dropFlags a)
  | .fma64 a b c => .fma64 (dropFlags a) (dropFlags b) (dropFlags c)
  | .neg64 a => .neg64 (dropFlags a)
  | .sqrt a => .sqrt (dropFlags a)
  | .sqrt64 a => .sqrt64 (dropFlags a)
  | .opq64 a => .opq64 (dropFlags a)
  | .tnil => .tnil
  | .tcons a b => .tcons (dropFlags a) (dropFlags b)
  | .unpack e body nms => .unpack (dropFlags e) (dropFlags body) nms
  | .call name hint body args params =>
    -- a cold function is the scalar one, called on each lane
    let hint := if vecRest.contains name then .dontCare else hint
    .call name hint (if byLane name hint then body else dropFlags body) (dropFlags args) params
  | .prim p args => .prim p (dropFlags args)
  | .note n e => .note n (dropFlags e)
  | .fail args => .fail (dropFlags args)

/-- The programs whose SPMD versions run the scalar program on the lanes one by one, as `laneCalls` for a whole
program: long ones, whose arms and rows of coefficients differ between lanes. With each, the numbers of lanes on
which only the M4 does so (`MATHRI_M4`), as a vector is faster on x86-64. -/
def lanePrograms : List (String × List Nat) :=
  [("kvf_p0k", []), ("ivf_p0k", [4]), ("lambertw0_p0", []), ("cif_p0a", []), ("ci_p0a", [8])]

/-- The scalar program of the vector function `name` on `L` lanes, if that runs it lane by lane, and whether
only on the M4. -/
def laneProgram? (name : String) (L : Nat) : Option (String × Bool) :=
  lanePrograms.findSome? fun (p, m4) => ["mathri_", "mathri_impl_"].findSome? fun pre =>
    if name == s!"{pre}{p}_x{L}" then some (pre ++ p, m4.contains L) else none

/-- The definition of a public vector function `rty name(rty x, …)` on `L` lanes of the
parameters `ps`, behind the rounding-mode guard (`guarded`), whose arguments and result are of type
`t` (`f32` or `f64`), preceded by the functions it calls that `funs` does not hold yet. The body's
context holds the parameters last to first, as in `Mathri.Emit.defn`. A result that is a pair of
`t` (an interval version) is returned as the struct `rty` of two vectors, `aty` the arguments'. -/
def defn {Γ : List Ty} {t : Ty} (L : Nat) (rty name : String) (ps : List String) (body : Exp Γ t)
    (funs : Funs) (aty : String := rty) (intArg : Bool := false) (tabs : TabNames := {}) :
    Except String (Printed × Funs) := do
  let et := match t with | .tup (u :: _) => u | u => u
  let e ← elem et
  let ns := ps.reverse.map fun p => [p ++ "v"]
  let ret (r : List String) : M String := match t with
    | .tup _ => pure s!"return ({rty})\{ {", ".intercalate (r.map (s!"mv_out_{e}x{L}(" ++ · ++ ")"))} };"
    | _ => do let x ← one r; pure s!"return mv_out_{e}x{L}({x});"
  -- the whole body, its pools first
  let whole (b : Exp Γ t) : M (Array String) := do
    let st ← get
    set { st with vk := #[], rowW := rowPlan b }
    let (ls, r) ← expr L none b ns
    let ls := ls.push (← ret r)
    let vk := (← get).vk
    modify fun st' => { st' with vk := st.vk }
    return pool vk ++ ls
  -- A choice at the top on a condition that reads no variable (the test of round-to-nearest-even
  -- of `Mathri.F32.Dual`): the same on every lane, so one scalar test chooses which whole program
  -- runs, each arm with its own pools (as `Mathri.Emit.bodyLines`), with no mask.
  let body := Lower.vector (dropFlags body)
  let vec : M (Array String) := match body with
    | .ite c a b => do
      if !closedIn c Γ.length then return ← whole body
      let ((s1, cs), sk, dk) ← ownPools (Mathri.Emit.exprE none c (ns.map (·.map ({ s := · }))))
      let c ← one cs
      let ta ← whole a
      let tb ← whole b
      return skPool sk dk (s1.push c.s) ++ s1 ++ #[s!"if ({c.s}) \{"] ++ indent ta ++ #["} else {"] ++
        indent tb ++ #["}"]
    | b => whole b
  let prog : M (Array String) := do
    let some (f, m4) := laneProgram? name L | vec
    let (ls, r) ← laneLoop L f false false (← liftM (m := Except String) (laneC t))
      (ps.map fun p => (et, p ++ "v")) [t] none
    let ls := ls.push (← ret r)
    if !m4 then return ls
    return #["#if MATHRI_M4"] ++ ls ++ #["#else"] ++ (← vec) ++ #["#endif"]
  let (lines, st) ← prog.run
    { funs, tabs, taken := Std.HashSet.ofList (ps ++ ps.map (· ++ "v")) }
  -- an integer parameter (the last, with `intArg`) comes as `mathri_i64xL`, read as words
  let input (p : String) (i : Nat) : String :=
    if intArg && i + 1 == ps.length then s!"const mv_u64x{L} {p}v = mv_in_i64x{L}({p});"
    else s!"const mv_{e}x{L} {p}v = mv_in_{e}x{L}({p});"
  let lines := ((ps.zip (List.range ps.length)).map fun (p, i) => input p i).toArray ++ tidy lines
  return (⟨newFuns st.funs funs.size, guarded rty name aty ps lines (st.fails || st.failsPub) (scalar := false)
    (ity := if intArg then some s!"mathri_i64x{L}" else none), st.refs⟩, st.funs)

/-- The declaration of `NAME_xL` on binary32 lanes. -/
private def proto1 (name : String) (L : Nat) : String := s!"mathri_f32x{L} {name}_x{L}(mathri_f32x{L} x)"

/-- The declaration of `NAME_xL` on binary64 lanes. -/
private def proto1d (name : String) (L : Nat) : String := s!"mathri_f64x{L} {name}_x{L}(mathri_f64x{L} x)"

/-- `mathri_f32xL NAME_xL(mathri_f32xL x)`. -/
def fn1 (L : Nat) (f : Fn1) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f32x{L}" s!"{f.name}_x{L}" (params 1) f.body funs (tabs := tabs)

/-- `mathri_f64xL NAME_xL(mathri_f64xL x)`. -/
def fn1d (L : Nat) (f : Fn1D) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f64x{L}" s!"{f.name}_x{L}" (params 1) f.body funs (tabs := tabs)

/-- `mathri_f32xL NAME_xL(mathri_f32xL x, mathri_f32xL y)`. -/
def fn2 (L : Nat) (f : Fn2) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f32x{L}" s!"{f.name}_x{L}" (params 2) f.body funs (tabs := tabs)

/-- `mathri_f64xL NAME_xL(mathri_f64xL x, mathri_f64xL y)`. -/
def fn2d (L : Nat) (f : Fn2D) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f64x{L}" s!"{f.name}_x{L}" (params 2) f.body funs (tabs := tabs)

/-- `mathri_f32xL NAME_xL(mathri_f32xL x, mathri_f32xL y, mathri_f32xL z)`. -/
def fn3 (L : Nat) (f : Fn3) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f32x{L}" s!"{f.name}_x{L}" (params 3) f.body funs (tabs := tabs)

/-- `mathri_f64xL NAME_xL(mathri_f64xL x, mathri_f64xL y, mathri_f64xL z)`. -/
def fn3d (L : Nat) (f : Fn3D) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f64x{L}" s!"{f.name}_x{L}" (params 3) f.body funs (tabs := tabs)

/-- `mathri_f32xL NAME_xL(mathri_f32xL x, mathri_i64xL n)`. -/
def fn2n (L : Nat) (f : Fn2N) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f32x{L}" s!"{f.name}_x{L}" Sig.int.params f.body funs (intArg := true) (tabs := tabs)

/-- `mathri_f64xL NAME_xL(mathri_f64xL x, mathri_i64xL n)`. -/
def fn2nd (L : Nat) (f : Fn2ND) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f64x{L}" s!"{f.name}_x{L}" Sig.int.params f.body funs (intArg := true) (tabs := tabs)

/-- `mathri_f32xL_in NAME_xL(mathri_f32xL x)`: the interval `[lo, hi]` lane by lane. -/
def fn1i (L : Nat) (f : Fn1I) (funs : Funs := #[]) (tabs : TabNames := {}) (res : String := "in") :
    Except String (Printed × Funs) :=
  defn L s!"mathri_f32x{L}_{res}" s!"{f.name}_x{L}" (params 1) f.body funs s!"mathri_f32x{L}" (tabs := tabs)

/-- `mathri_f32xL_in NAME_xL(mathri_f32xL x, mathri_f32xL y)`: the interval `[lo, hi]` lane by
lane, as a vector of the `lo` and one of the `hi`. -/
def fn2i (L : Nat) (f : Fn2I) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f32x{L}_in" s!"{f.name}_x{L}" (params 2) f.body funs s!"mathri_f32x{L}" (tabs := tabs)

/-- `mathri_f32xL_in NAME_xL(mathri_f32xL x, mathri_f32xL y, mathri_f32xL z)`: the interval lane by lane. -/
def fn3i (L : Nat) (f : Fn3I) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f32x{L}_in" s!"{f.name}_x{L}" (params 3) f.body funs s!"mathri_f32x{L}" (tabs := tabs)

/-- `mathri_f32xL_in NAME_xL(mathri_f32xL x, mathri_i64xL n)`: the interval lane by lane. -/
def fn2ni (L : Nat) (f : Fn2NI) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f32x{L}_in" s!"{f.name}_x{L}" Sig.int.params f.body funs s!"mathri_f32x{L}"
    (intArg := true) (tabs := tabs)

/-- `mathri_f64xL_in NAME_xL(mathri_f64xL x, mathri_i64xL n)`: the binary64 interval. -/
def fn2ndi (L : Nat) (f : Fn2NDI) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f64x{L}_in" s!"{f.name}_x{L}" Sig.int.params f.body funs s!"mathri_f64x{L}"
    (intArg := true) (tabs := tabs)

/-- `mathri_f64xL_in NAME_xL(mathri_f64xL x, mathri_f64xL y)`: the binary64 interval. -/
def fn2di (L : Nat) (f : Fn2DI) (funs : Funs := #[]) (tabs : TabNames := {}) : Except String (Printed × Funs) :=
  defn L s!"mathri_f64x{L}_in" s!"{f.name}_x{L}" (params 2) f.body funs s!"mathri_f64x{L}" (tabs := tabs)

/-- `mathri_f64xL_in NAME_xL(mathri_f64xL x)`: the binary64 interval. -/
def fn1di (L : Nat) (f : Fn1DI) (funs : Funs := #[]) (tabs : TabNames := {}) (res : String := "in") :
    Except String (Printed × Funs) :=
  defn L s!"mathri_f64x{L}_{res}" s!"{f.name}_x{L}" (params 1) f.body funs s!"mathri_f64x{L}" (tabs := tabs)

end Mathri.Emit.Vec
