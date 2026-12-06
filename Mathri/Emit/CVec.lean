/-
The SPMD printer: a MathriIR program printed as C on vectors of `L` lanes (128-, 256- and 512-bit
vectors: `lanes32`, `lanes64`), each lane running the
program on its own input. Trusted, like `Mathri.Emit.C`: lane `i` of every printed value must be
the value `Exp.evalP` gives on lane `i` of the inputs, so that every lane inherits the scalar
function's theorem.

Every value of type `t` becomes a GCC/Clang vector of `L` lanes (`mathri_f32xL`, `mathri_f64xL`,
`mathri_u32xL`, `mathri_u64xL`); a `bool` becomes a mask `mathri_m32xL` of 32-bit lanes, `-1` for
true and `0` for false. Under the build contract of `Mathri.Emit.C`, the vector operations are
the scalar ones lane by lane:

| node              | C, lane by lane                                                        |
|-------------------|------------------------------------------------------------------------|
| constants         | the scalar literal in every lane                                       |
| `+ - *`, words    | the same operator on the vectors (no promotion: lanes keep their type) |
| `fma`, `fma64`    | `mathri_fma_*`: `__builtin_elementwise_fma`, else NEON/x86 intrinsics, else `__builtin_fma` per lane |
| `bits`, `ofBits`… | a vector cast between types of the same size (the bits are kept)       |
| `shl`, `shr`      | the shift of every lane by the constant                                |
| `ult`, `lt`       | the comparison (`-1`/`0` lanes), narrowed to 32-bit lanes when 64-bit  |
| `zext`, `trunc`, `ext`, `rnd`, `cvt`, `cvt64` | `__builtin_convertvector`, the C conversion per lane |
| `table`           | a gather: the lanes read the `static const` array one by one (a 64-bit table whose entries fit in 32 bits is stored as 32-bit words and zero-extended) |
| `ite`             | both arms where needed, blended by the mask (`mathri_sel_*`)           |
| `call`            | a vector function `mathri_NAME_xL`; a `cold` one runs the scalar function per lane |

The SPMD part is control: each arm of an `ite` runs only when a lane still running takes it, so
a branch the lanes agree on costs what the scalar branch costs, and the result is blended by the
mask. A function receives the mask of its running lanes (`act`), and a `cold` function (a rare
slow path) is called as the scalar function on those lanes only. Every node is pure and total
(a table index is masked into range), so a lane that does not take an arm computes a value that
is never used, and nothing else.
-/
import Mathri.Emit.C

namespace Mathri.Emit.Vec

open Mathri.IR Mathri.Emit

/-- The lane type of a scalar type: its name without `mathri_` and `xL`. -/
def elem : Ty → Except String String
  | .f32 => .ok "f32"
  | .f64 => .ok "f64"
  | .bv 32 => .ok "u32"
  | .bv 64 => .ok "u64"
  | .bv n => .error s!"no C type for {n}-bit words"
  | .bool => .ok "m32"
  | .tup _ => .error "a tuple has no C type: the printer keeps its components apart"

/-- The vector type of `L` lanes of a scalar type. -/
def vty (L : Nat) (t : Ty) : M String := do
  return s!"mathri_{← liftM (m := Except String) (elem t)}x{L}"

/-- The scalar `x` in every lane of a vector of type `ty`. -/
def splat (L : Nat) (ty x : String) : String :=
  s!"(({ty})\{{", ".intercalate (List.replicate L x)}})"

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
  return s!"k_{ty.replace "mathri_" ""}[{i}]"

/-- The declarations of a function's pools of constants: a `static const` array per vector type,
read through a pointer the compiler cannot see through (an empty `asm` produces it), so that a
constant costs one load rather than a sequence of moves into a general register and a `dup`. -/
def pool (L : Nat) (vk : Array (String × Array String)) : Array String := Id.run do
  let mut out := #[]
  for (ty, lits) in vk do
    let es := lits.toList.map fun x => s!"\{{", ".intercalate (List.replicate L x)}}"
    let k := s!"k_{ty.replace "mathri_" ""}"
    out := out.push s!"static const {ty} {ty}_k[{lits.size}] = \{{", ".intercalate es}};"
    out := out.push s!"const {ty} *{k} = {ty}_k;"
    out := out.push s!"__asm__(\"\" : \"+r\"({k}));"
  return out

/-- Name an expression, so that it is computed once and its lanes can be read. -/
def named (L : Nat) (t : Ty) (x : String) : M (Array String × String) := do
  if isAtom x then return (#[], x)
  let v ← fresh
  return (#[s!"const {← vty L t} {v} = {x};"], v)

/-- A mask of 64-bit lanes narrowed to the 32-bit mask type. -/
def narrow (L : Nat) (x : String) : String := s!"__builtin_convertvector({x}, mathri_m32x{L})"

/-- An expression on vectors of `L` lanes, while the lanes of the mask `act` run (`none`: all of
them): the statements to run first and the C expressions of its scalar components. -/
partial def expr (L : Nat) (act : Option String) {Γ : List Ty} {t : Ty} :
    Exp Γ t → List (List String) → M (Array String × List String)
  | .var i, ns => do
    let vs := ns.getD (Var.idx i) []
    modify fun st => { st with used := vs.foldl (·.insert ·) st.used }
    return (#[], vs)
  | .f32 w, _ => return (#[], [← konst s!"mathri_f32x{L}" (← liftM (m := Except String) (f32Lit w))])
  | .f64 w, _ => return (#[], [← konst s!"mathri_f64x{L}" (← liftM (m := Except String) (f64Lit w))])
  | @Exp.word _ n w, _ => do
    return (#[], [← konst (← vty L (.bv n)) (← liftM (m := Except String) (wordLit n w))])
  | .add a b, ns => bin "+" a b ns
  | .add64 a b, ns => bin "+" a b ns
  | .sub a b, ns => bin "-" a b ns
  | .sub64 a b, ns => bin "-" a b ns
  | .mul a b, ns => bin "*" a b ns
  | .mul64 a b, ns => bin "*" a b ns
  | @Exp.xor _ n a b, ns => do liftM (m := Except String) (wordC n); bin "^" a b ns
  | @Exp.and _ n a b, ns => do liftM (m := Except String) (wordC n); bin "&" a b ns
  | @Exp.or _ n a b, ns => do liftM (m := Except String) (wordC n); bin "|" a b ns
  | @Exp.iadd _ n a b, ns => do liftM (m := Except String) (wordC n); bin "+" a b ns
  | @Exp.isub _ n a b, ns => do liftM (m := Except String) (wordC n); bin "-" a b ns
  | @Exp.imul _ n a b, ns => do liftM (m := Except String) (wordC n); bin "*" a b ns
  | .fma a b c, ns => do
    let (s1, a) ← one' a ns
    let (s2, b) ← one' b ns
    let (s3, c) ← one' c ns
    return (s1 ++ s2 ++ s3, [s!"mathri_fma_f32x{L}({a}, {b}, {c})"])
  | .fma64 a b c, ns => do
    let (s1, a) ← one' a ns
    let (s2, b) ← one' b ns
    let (s3, c) ← one' c ns
    return (s1 ++ s2 ++ s3, [s!"mathri_fma_f64x{L}({a}, {b}, {c})"])
  | .neg a, ns => un (fun a => s!"(-{a})") a ns
  | .neg64 a, ns => un (fun a => s!"(-{a})") a ns
  | .abs a, ns =>
    do
      let k ← konst s!"mathri_u32x{L}" "0x7fffffffu"
      un (fun a => s!"((mathri_f32x{L})((mathri_u32x{L})({a}) & {k}))") a ns
  | .bits a, ns => un (fun a => s!"((mathri_u32x{L})({a}))") a ns
  | .ofBits a, ns => un (fun a => s!"((mathri_f32x{L})({a}))") a ns
  | .bits64 a, ns => un (fun a => s!"((mathri_u64x{L})({a}))") a ns
  | .ofBits64 a, ns => un (fun a => s!"((mathri_f64x{L})({a}))") a ns
  | @Exp.shl _ n a k, ns => do
    let (s1, a) ← one' a ns
    return (s1, [← shift n "<<" a k])
  | @Exp.shr _ n a k, ns => do
    let (s1, a) ← one' a ns
    return (s1, [← shift n ">>" a k])
  | @Exp.ult _ n a b, ns => do
    liftM (m := Except String) (wordC n)
    let (s1, a) ← one' a ns
    let (s2, b) ← one' b ns
    return (s1 ++ s2, [if n = 32 then s!"({a} < {b})" else narrow L s!"({a} < {b})"])
  | .lt a b, ns => do
    let (s1, a) ← one' a ns
    let (s2, b) ← one' b ns
    return (s1 ++ s2, [s!"({a} < {b})"])
  | .zext a, ns => un (fun a => s!"__builtin_convertvector({a}, mathri_u64x{L})") a ns
  | .trunc a, ns => un (fun a => s!"__builtin_convertvector({a}, mathri_u32x{L})") a ns
  | .ext a, ns => un (fun a => s!"__builtin_convertvector({a}, mathri_f64x{L})") a ns
  | .rnd a, ns => un (fun a => s!"__builtin_convertvector({a}, mathri_f32x{L})") a ns
  | .cvt a, ns => un (fun a => s!"__builtin_convertvector((mathri_i64x{L})({a}), mathri_f32x{L})") a ns
  | .cvt64 a, ns => un (fun a => s!"__builtin_convertvector((mathri_i64x{L})({a}), mathri_f64x{L})") a ns
  | @Exp.table _ n ws i, ns => do
    let len := ws.length
    if len = 0 ∨ len &&& (len - 1) ≠ 0 then
      throw s!"table of {len} entries: the length must be a power of two"
    -- a 64-bit table whose entries fit in 32 bits is stored as 32-bit words, zero-extended when
    -- read (the same values): a product of two such words is then a widening vector multiply
    let narrow32 := n = 64 ∧ ws.all (·.toNat < 2 ^ 32)
    let t ← liftM (m := Except String) (tyC (.bv (if narrow32 then 32 else n)))
    let lits ← if narrow32 then liftM (m := Except String) (ws.mapM fun w => wordLit 32 (BitVec.ofNat 32 w.toNat))
      else liftM (m := Except String) (ws.mapM (wordLit n))
    let (s1, i) ← one' i ns
    let (s2, i) ← named L .u32 i
    let v ← table t len lits
    -- `mathri_gather_uWxL(t, i, m)` is lane k of the vector `t[i[k] & m]` (the prelude)
    let w := if narrow32 then 32 else n
    if w ≠ 32 ∧ w ≠ 64 then
      let lanes := (List.range L).map fun j => s!"{v}[{i}[{j}] & {len - 1}u]"
      return (s1 ++ s2, [s!"(({← vty L (.bv n)})\{{", ".intercalate lanes}})"])
    let g := s!"mathri_gather_u{w}x{L}({v}, {i}, {len - 1}u)"
    if narrow32 then
      return (s1 ++ s2, [s!"__builtin_convertvector({g}, mathri_u64x{L})"])
    return (s1 ++ s2, [g])
  | @Exp.ite _ t c a b, ns => do
    let (s1, c) ← one' c ns
    let (s2, c) ← named L .bool c
    -- the lanes running each arm
    let mT ← fresh
    let mE ← fresh
    let (sa, xa) ← expr L (some mT) a ns
    let (sb, xb) ← expr L (some mE) b ns
    let used := (← get).used
    let mut pre := s1 ++ s2
    if sa.isEmpty && sb.isEmpty && !used.contains mT && !used.contains mE then
      -- plain arms: compute both and blend
      let mut r := #[]
      for (ty, x, y) in t.leaves.zip (xa.zip xb) do
        r := r.push s!"mathri_sel_{← liftM (m := Except String) (elem ty)}x{L}({c}, {x}, {y})"
      return (pre, r.toList)
    let xT := match act with | some m => s!"({m} & {c})" | none => c
    let xE := match act with | some m => s!"({m} & ~{c})" | none => s!"(~{c})"
    if !sa.isEmpty || used.contains mT then pre := pre.push s!"const mathri_m32x{L} {mT} = {xT};"
    if !sb.isEmpty || used.contains mE then pre := pre.push s!"const mathri_m32x{L} {mE} = {xE};"
    let vs ← t.leaves.mapM fun _ => fresh
    for (ty, v) in t.leaves.zip vs do
      let vt ← vty L ty
      pre := pre.push s!"{vt} {v} = {splat L vt "0"};"
    let asgA := ((vs.zip xa).map fun (v, x) => s!"{v} = {x};").toArray
    let mut asgB := #[]
    for (ty, v, y) in t.leaves.zip (vs.zip xb) do
      asgB := asgB.push s!"{v} = mathri_sel_{← liftM (m := Except String) (elem ty)}x{L}({c}, {v}, {y});"
    let armA := if sa.isEmpty then asgA
      else #[s!"if (mathri_any_m32x{L}({mT})) \{"] ++ indent (sa ++ asgA) ++ #["}"]
    let armB := if sb.isEmpty then asgB
      else #[s!"if (mathri_any_m32x{L}({mE})) \{"] ++ indent (sb ++ asgB) ++ #["}"]
    modify fun st => { st with used := (vs.foldl (·.insert ·) st.used).insert mT |>.insert mE }
    return (pre ++ armA ++ armB, vs)
  | @Exp.let_ _ s _ e body, ns => do
    if !uses body 0 then return ← expr L act body ((s.leaves.map fun _ => "?") :: ns)
    let vs ← s.leaves.mapM fun _ => fresh
    let (s2, r) ← expr L act body (vs :: ns)
    let used := (← get).used
    if !vs.any used.contains then return (s2, r)
    let (s1, es) ← expr L act e ns
    let mut decls := #[]
    for (ty, v, x) in s.leaves.zip (vs.zip es) do
      if used.contains v then decls := decls.push s!"const {← vty L ty} {v} = {x};"
    return (s1 ++ decls ++ s2, r)
  | @Exp.unpack _ ts _ e body, ns => do
    if !(List.range ts.length).any (uses body) then
      return ← expr L act body ((split ts ((Ty.leavesL ts).map fun _ => "?")).reverse ++ ns)
    let (s1, es) ← expr L act e ns
    let mut xs := #[]
    let mut fresh_ := #[]
    for (ty, x) in (Ty.leavesL ts).zip es do
      if isAtom x then xs := xs.push x
      else
        let v ← fresh
        xs := xs.push v
        fresh_ := fresh_.push (ty, v, x)
    let (s2, r) ← expr L act body ((split ts xs.toList).reverse ++ ns)
    let used := (← get).used
    let mut decls := #[]
    for (ty, v, x) in fresh_ do
      if used.contains v then decls := decls.push s!"const {← vty L ty} {v} = {x};"
    return (s1 ++ decls ++ s2, r)
  | .tnil, _ => return (#[], [])
  | .tcons a b, ns => do
    let (s1, a) ← expr L act a ns
    let (s2, b) ← expr L act b ns
    return (s1 ++ s2, a ++ b)
  | @Exp.call _ ps t name hint body args, ns => do
    let (s1, xs0) ← expr L act args ns
    let pts := Ty.leavesL ps
    if hint == .cold then
      -- the scalar function, on the running lanes one by one
      let (cname, isTup) ← funDef ps t name hint (fun m ns' => Mathri.Emit.expr m body ns')
      let mut pre := s1
      let mut xs := #[]
      for (ty, x) in pts.zip xs0 do
        let (s, x) ← named L ty x
        pre := pre ++ s
        xs := xs.push x
      let k ← fresh
      let lane (ty : Ty) (x : String) : String :=
        if ty matches .bool then s!"({x}[{k}] != 0)" else s!"{x}[{k}]"
      let call := s!"{cname}({", ".intercalate ((pts.zip xs.toList).map fun (ty, x) => lane ty x)})"
      let vs ← t.leaves.mapM fun _ => fresh
      for (ty, v) in t.leaves.zip vs do
        let vt ← vty L ty
        pre := pre.push s!"{vt} {v} = {splat L vt "0"};"
      let r ← fresh
      let rty ← if isTup then pure s!"struct {cname}_r" else tyM t
      let mut put := #[s!"const {rty} {r} = {call};"]
      for (ty, v, j) in t.leaves.zip (vs.zip (List.range vs.length)) do
        let x := if isTup then s!"{r}.r{j}" else r
        put := put.push (if ty matches .bool then s!"{v}[{k}] = -{x};" else s!"{v}[{k}] = {x};")
      let body' := match act with
        | some m => #[s!"if ({m}[{k}]) \{"] ++ indent put ++ #["}"]
        | none => put
      return (pre ++ #[s!"for (int {k} = 0; {k} < {L}; {k}++) \{"] ++ indent body' ++ #["}"], vs)
    -- a vector function, given the mask of the running lanes
    let vname := s!"{name}_x{L}"
    let cname := s!"mathri_{vname}"
    let isTup := match t with | .tup _ => true | _ => false
    let st ← get
    set ({ funs := st.funs } : St)
    let pnames := (List.range pts.length).map (s!"p{·}")
    let (lines, r) ← expr L (some "act") body (split ps pnames).reverse
    let st' ← get
    set { st with funs := st'.funs }
    let rty ← if isTup then pure s!"struct {cname}_r" else vty L t
    let mut params := #[]
    let mut voids := #[]
    for (ty, p) in pts.zip pnames do
      params := params.push s!"{← vty L ty} {p}"
      if !st'.used.contains p then voids := voids.push s!"(void){p};"
    params := params.push s!"mathri_m32x{L} act"
    if !st'.used.contains "act" then voids := voids.push "(void)act;"
    let mut text := ""
    if isTup then
      let mut fields := #[]
      for (ty, j) in t.leaves.zip (List.range t.leaves.length) do
        fields := fields.push s!"{← vty L ty} r{j};"
      text := s!"struct {cname}_r \{ {" ".intercalate fields.toList} };\n"
    let ret ← if isTup then pure s!"return (struct {cname}_r)\{ {", ".intercalate r} };"
      else pure s!"return {← one r};"
    let body' := st'.tabs.map (·.2.2) ++ pool L st'.vk ++ voids ++ lines.push ret
    let attr := match hint with
      | .hot => "inline __attribute__((always_inline)) "
      | .cold => "__attribute__((noinline, cold)) "
      | .dontCare => ""
    text := text ++ s!"static {attr}{rty} {cname}({", ".intercalate params.toList}) \{\n" ++
      "\n".intercalate (indent body').toList ++ "\n}\n"
    match (← get).funs.find? (·.1 == vname) with
    | some (_, t') => if t' != text then throw s!"two functions named '{vname}'"
    | none => modify fun st => { st with funs := st.funs.push (vname, text) }
    let v ← fresh
    let m := act.getD (splat L s!"mathri_m32x{L}" "-1")
    let c := s!"{cname}({", ".intercalate (xs0 ++ [m])})"
    let stmts := s1.push s!"const {rty} {v} = {c};"
    return (stmts, if isTup then (List.range t.leaves.length).map (s!"{v}.r{·}") else [v])
where
  one' {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ns : List (List String)) : M (Array String × String) := do
    let (s, x) ← expr L act e ns
    return (s, ← one x)
  bin {Γ : List Ty} {t : Ty} (op : String) (a b : Exp Γ t) (ns : List (List String)) :
      M (Array String × List String) := do
    let (s1, a) ← one' a ns
    let (s2, b) ← one' b ns
    return (s1 ++ s2, [s!"({a} {op} {b})"])
  un {Γ : List Ty} {t : Ty} (f : String → String) (a : Exp Γ t) (ns : List (List String)) :
      M (Array String × List String) := do
    let (s1, a) ← one' a ns
    return (s1, [f a])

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

/-- The vector types, and the operations C does not spell as operators, for 2 to 16 lanes. -/
def prelude : String := Id.run do
  let mut out := "
#ifndef __has_builtin
#define __has_builtin(x) 0
#endif
" ++ widthGuards ++ "
/* GCC warns (-Wpsabi) when a vector wider than the target's registers is passed by value. Only
   static functions here take such vectors (the public ones of a width exist only where the target
   has its registers), so the calling convention is the compiler's own business. */
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic ignored \"-Wpsabi\"
#endif

/* The ISA shim: FMA by x86 or NEON intrinsics, for compilers without clang's vector builtins (GCC)
   or with MATHRI_VEC_NO_BUILTINS; AVX2 gathers (below; AVX2 comes with FMA, which mathri.c
   requires). MATHRI_VEC_FALLBACK leaves only per-lane code. */
#if !defined(MATHRI_VEC_FALLBACK) && defined(__FMA__) && (defined(__x86_64__) || defined(__i386__))
#include <immintrin.h>
#define MATHRI_X86_FMA 1
#endif
#if !defined(MATHRI_VEC_FALLBACK) && defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>
#define MATHRI_NEON_FMA 1
#endif
#if __has_builtin(__builtin_elementwise_fma) && !defined(MATHRI_VEC_NO_BUILTINS) && !defined(MATHRI_VEC_FALLBACK)
#define MATHRI_BUILTIN_FMA 1
#endif
#if __has_builtin(__builtin_reduce_or) && !defined(MATHRI_VEC_NO_BUILTINS) && !defined(MATHRI_VEC_FALLBACK)
#define MATHRI_BUILTIN_REDUCE 1
#endif
"
  let Ls := [2, 4, 8, 16]
  for L in Ls do
    for (e, c, w) in [("f32", "float", 4), ("f64", "double", 8), ("u32", "uint32_t", 4),
        ("u64", "uint64_t", 8), ("m32", "int32_t", 4), ("i64", "int64_t", 8)] do
      out := out ++ s!"typedef {c} mathri_{e}x{L} __attribute__((vector_size({w * L})));\n"
  for L in Ls do
    let m := s!"mathri_m32x{L}"
    -- the blend: lanes of `a` where `m` is set, of `b` elsewhere
    for (e, w) in [("f32", 32), ("f64", 64), ("u32", 32), ("u64", 64), ("m32", 32)] do
      let t := s!"mathri_{e}x{L}"
      let u := s!"mathri_u{w}x{L}"
      let mw := if w = 32 then s!"({u})m" else s!"({u})__builtin_convertvector(m, mathri_i64x{L})"
      out := out ++ s!"
static inline __attribute__((unused)) {t} mathri_sel_{e}x{L}({m} m, {t} a, {t} b) \{
  const {u} w = {mw};
  return ({t})((({u})a & w) | (({u})b & ~w));
}
"
    out := out ++ s!"
static inline __attribute__((unused)) int mathri_any_m32x{L}({m} m) \{
#ifdef MATHRI_BUILTIN_REDUCE
  return __builtin_reduce_or(m) != 0;
#else
  int32_t r = 0;
  for (int i = 0; i < {L}; i++) r |= m[i];
  return r != 0;
#endif
}
"
  -- FMA, by increasing width: a vector wider than the intrinsics is done as its two halves
  for L in Ls do
    for (e, f, eb, sfx, neon) in [("f32", "__builtin_fmaf", 4, "ps", "f32"), ("f64", "__builtin_fma", 8, "pd", "f64")] do
      let t := s!"mathri_{e}x{L}"
      let bytes := eb * L
      let x86 : String := match bytes with
        | 16 => s!"#elif defined(MATHRI_X86_FMA)\n  return ({t})_mm_fmadd_{sfx}((__m128{if e == "f64" then "d" else ""})a, (__m128{if e == "f64" then "d" else ""})b, (__m128{if e == "f64" then "d" else ""})c);\n"
        | 32 => s!"#elif defined(MATHRI_X86_FMA) && defined(__AVX__)\n  return ({t})_mm256_fmadd_{sfx}((__m256{if e == "f64" then "d" else ""})a, (__m256{if e == "f64" then "d" else ""})b, (__m256{if e == "f64" then "d" else ""})c);\n"
        | 64 => s!"#elif defined(MATHRI_X86_FMA) && defined(__AVX512F__)\n  return ({t})_mm512_fmadd_{sfx}((__m512{if e == "f64" then "d" else ""})a, (__m512{if e == "f64" then "d" else ""})b, (__m512{if e == "f64" then "d" else ""})c);\n"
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
  r.h[0] = mathri_fma_{e}x{L / 2}(ua.h[0], ub.h[0], uc.h[0]);
  r.h[1] = mathri_fma_{e}x{L / 2}(ua.h[1], ub.h[1], uc.h[1]);
  return r.v;
"
        else ""
      out := out ++ s!"
static inline __attribute__((unused)) {t} mathri_fma_{e}x{L}({t} a, {t} b, {t} c) \{
#if defined(MATHRI_BUILTIN_FMA)
  return __builtin_elementwise_fma(a, b, c);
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
#if !defined(MATHRI_VEC_FALLBACK) && defined(__AVX2__) && __has_builtin(__builtin_shufflevector)
#define MATHRI_X86_GATHER 1
#endif
#ifndef MATHRI_GATHER_MIN
#if defined(__GNUC__) && !defined(__clang__) && !defined(__AVX512F__)
#define MATHRI_GATHER_MIN 8
#else
#define MATHRI_GATHER_MIN 0
#endif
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
          if L = 2 then some ("1", s!"({t})_mm_i32gather_epi64((const long long *)tb, (__m128i)__builtin_shufflevector(i & m, i & m, 0, 1, 0, 1), 8)")
          else if L = 4 then some ("1", s!"({t})_mm256_i32gather_epi64((const long long *)tb, {ii}, 8)")
          else if L = 8 then some ("defined(__AVX512F__)", s!"({t})_mm512_i32gather_epi64({ii}, (const void *)tb, 8)")
          else none
      let h := L / 2
      -- in registers where the whole vector fits one (AVX-512F); else the vector lives in memory
      -- anyway, and a union stores the halves as wholes, read back as wholes
      let halves := s!"#if defined(__AVX512F__) && {w * L} <= 512
  return __builtin_shufflevector(
      mathri_hwgather_u{w}x{h}(tb, __builtin_shufflevector(i, i, {idx 0 h}), m),
      mathri_hwgather_u{w}x{h}(tb, __builtin_shufflevector(i, i, {idx h L}), m), {idx 0 L});
#else
  union \{ {t} v; mathri_u{w}x{h} h[2]; } r;
  r.h[0] = mathri_hwgather_u{w}x{h}(tb, __builtin_shufflevector(i, i, {idx 0 h}), m);
  r.h[1] = mathri_hwgather_u{w}x{h}(tb, __builtin_shufflevector(i, i, {idx h L}), m);
  return r.v;
#endif
"
      let body := match direct with
        | some ("1", e) => s!"  return {e};\n"
        | some (c, e) => s!"#if {c}\n  return {e};\n#else\n{halves}#endif\n"
        | none => if L ≥ 4 then halves else ""
      if body ≠ "" then
        out := out ++ s!"static inline __attribute__((unused, always_inline)) {t} mathri_hwgather_u{w}x{L}(const {ct} *tb, mathri_u32x{L} i, uint32_t m) \{\n{body}}\n"
  out := out ++ "#endif\n"
  -- the table reads of the generated code: `mathri_gather_uWxL(t, i, m)` is lane k of `t[i[k] & m]`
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
static inline __attribute__((unused, always_inline)) {t} mathri_gather_u{w}x{L}(const {ct} *tb, mathri_u32x{L} i, uint32_t m) \{
{hw}  return ({t})\{{lit}};
}
"
  return out

/-- The public typedefs, for the header. -/
def headerTypes : String := Id.run do
  let mut out := "#include <stdint.h>\n" ++ widthGuards
  for L in lanes32 do
    out := out ++ s!"typedef float mathri_f32x{L} __attribute__((vector_size({4 * L})));\n"
  for L in lanes64 do
    out := out ++ s!"typedef double mathri_f64x{L} __attribute__((vector_size({8 * L})));\n"
  return out

/-- The definition of a public vector function `head` on `L` lanes, preceded by the functions it
calls that `funs` does not hold yet. -/
def defn {Γ : List Ty} {t : Ty} (L : Nat) (head : String) (body : Exp Γ t) (ns : List (List String))
    (funs : Funs) : Except String (String × Funs) := do
  let ((lines, r), st) ← (expr L none body ns).run { funs }
  let x ← (one r).run' st
  let lines := st.tabs.map (·.2.2) ++ pool L st.vk ++ lines.push s!"return {x};"
  let new := (st.funs.extract funs.size st.funs.size).toList.map (·.2 ++ "\n")
  return ("".intercalate new ++ head ++ " {\n" ++ "\n".intercalate (indent lines).toList ++ "\n}\n",
    st.funs)

/-- The declaration of `NAME_xL` on binary32 lanes. -/
def proto1 (name : String) (L : Nat) : String := s!"mathri_f32x{L} {name}_x{L}(mathri_f32x{L} x)"

/-- The declaration of `NAME_xL` on binary64 lanes. -/
def proto1d (name : String) (L : Nat) : String := s!"mathri_f64x{L} {name}_x{L}(mathri_f64x{L} x)"

/-- `mathri_f32xL NAME_xL(mathri_f32xL x)`. -/
def fn1 (L : Nat) (f : Fn1) (funs : Funs := #[]) : Except String (String × Funs) :=
  defn L (proto1 f.name L) f.body [["x"]] funs

/-- `mathri_f64xL NAME_xL(mathri_f64xL x)`. -/
def fn1d (L : Nat) (f : Fn1D) (funs : Funs := #[]) : Except String (String × Funs) :=
  defn L (proto1d f.name L) f.body [["x"]] funs

end Mathri.Emit.Vec
