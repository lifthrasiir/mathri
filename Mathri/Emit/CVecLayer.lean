/-
The ISA layers of the SPMD printer (`Mathri.Emit.CVec`): the vector types `mv_TxL` and the
operations `mv_OP_TxL` on them, written with the intrinsics of AVX2, AVX-512 and NEON. Trusted,
like the reference layer of `CVec.prelude`: lane `i` of every operation is the scalar operation on
lane `i` of its operands (the tests check every layer against the scalar functions, lane by lane).

A vector of `L` lanes of `T` is one register where it fits the widest one (`Isa.W` bytes; on x86
a vector below 16 bytes is held in the low lanes of a 16-byte register), else a struct of `P`
registers of `W` bytes (`p[0]` holding the first lanes). An operation on registers of one element
size is done register by register. One that changes the element size (`zext`, `trunc`, `ext`,
`rnd`, `cvtf`, a 64-bit comparison giving a mask, a blend of 64-bit lanes by a mask, a gather of
64-bit words) is done per register of 64-bit lanes, with the lanes of the 32-bit side it covers:
the whole of a 32-bit register, or its low or high half.

A mask is a vector of 32-bit lanes, `-1` or `0` (AVX2, NEON), or the bits of an `uint32_t`, bit
`i` for lane `i` and the bits from `L` on clear (AVX-512).
-/
module

@[expose] public section

namespace Mathri.Emit.Vec.Layer

/-- The lane types. -/
inductive E where
  | f32 | f64 | u32 | u64
  deriving BEq, Inhabited

def E.n : E → String
  | .f32 => "f32" | .f64 => "f64" | .u32 => "u32" | .u64 => "u64"

def E.sz : E → Nat
  | .f32 => 4 | .f64 => 8 | .u32 => 4 | .u64 => 8

def E.c : E → String
  | .f32 => "float" | .f64 => "double" | .u32 => "uint32_t" | .u64 => "uint64_t"

def E.isF : E → Bool
  | .f32 | .f64 => true | _ => false

/-- The unsigned lane type of the same size. -/
def E.u : E → E
  | .f32 | .u32 => .u32 | .f64 | .u64 => .u64

def es : List E := [.f32, .f64, .u32, .u64]

structure Isa where
  /-- `avx2`, `avx512` or `neon`. -/
  tag : String
  /-- The narrowest register, in bytes. -/
  minR : Nat
  /-- The widest register, in bytes. -/
  W : Nat
  /-- Masks as bits (AVX-512). -/
  kmask : Bool
  x86 : Bool

def avx2 : Isa := { tag := "avx2", minR := 16, W := 32, kmask := false, x86 := true }
def avx512 : Isa := { tag := "avx512", minR := 16, W := 64, kmask := true, x86 := true }
def neon : Isa := { tag := "neon", minR := 8, W := 16, kmask := false, x86 := false }

/-- The register size and count of `L` lanes of `e`. -/
def rep (isa : Isa) (e : E) (L : Nat) : Nat × Nat :=
  let B := e.sz * L
  if B ≤ isa.W then (max B isa.minR, 1) else (isa.W, B / isa.W)

/-- The register sizes holding lanes of `e`. -/
def regs (isa : Isa) (e : E) : List Nat :=
  ([8, 16, 32, 64].filter fun R => isa.minR ≤ R ∧ R ≤ isa.W ∧ 2 * e.sz ≤ R)

def rt (e : E) (R : Nat) : String := s!"mr_{e.n}_{R}"
def vt (e : E) (L : Nat) : String := s!"mv_{e.n}x{L}"
def mt (L : Nat) : String := s!"mv_mx{L}"

/-- The half of a register of 64-bit lanes: the register holding as many 32-bit lanes. -/
def half (isa : Isa) (R : Nat) : Nat := max (R / 2) isa.minR

def fn := "MV_INLINE"

/-! ### x86 registers -/

def xp (R : Nat) : String := if R = 16 then "_mm_" else if R = 32 then "_mm256_" else "_mm512_"
def xi (R : Nat) : String := if R = 16 then "__m128i" else if R = 32 then "__m256i" else "__m512i"
def xsi (R : Nat) : String := if R = 16 then "si128" else if R = 32 then "si256" else "si512"
def xf (e : E) (R : Nat) : String :=
  let b := if R = 16 then "__m128" else if R = 32 then "__m256" else "__m512"
  match e with | .f32 => b | .f64 => b ++ "d" | _ => xi R
def xs (e : E) : String := match e with | .f32 => "ps" | .f64 => "pd" | .u32 => "epi32" | .u64 => "epi64"

/-- Entry `k` of a table's row on the 64-bit lanes of a register of `R` bytes, for x86 (`mr_rowW_R(t, i, m, k)`
is `t[(i[j] & m) + k]`, `k < W`), where the program reads most of the `W` entries: each lane's row is loaded
as one vector, and the rows are transposed. The calls for the entries of one row share all of this (the
operations are pure, so a compiler computes them once), which is a load and at most three shuffles an entry
on AVX-512, where lane by lane it takes eight loads and seven. -/
def rowOps (R : Nat) : String :=
  let sg (W ir : String) (body : String) := s!"MV_INLINE mr_u64_{R} mr_row{W}_{R}(const uint64_t *t, {ir} i, uint32_t m, int k) \{
  const mr_u32_{if R = 64 then 32 else 16} j = i & m;
{body}}
"
  let q (x : String) := s!"_mm_loadu_si128((const __m128i *)(t + {x}))"
  let y (x : String) := s!"_mm256_loadu_si256((const __m256i *)(t + {x}))"
  let z (x : String) := s!"_mm512_loadu_si512((const void *)(t + {x}))"
  if R = 64 then
    let ir := "mr_u32_32"
    let q4 (a b c d : Nat) := s!"_mm512_inserti64x2(_mm512_inserti64x2(_mm512_inserti64x2(_mm512_castsi128_si512(\
{q s!"j[{a}]"}), {q s!"j[{b}]"}, 1), {q s!"j[{c}]"}, 2), {q s!"j[{d}]"}, 3)"
    let y2 (a b : Nat) := s!"_mm512_inserti64x4(_mm512_castsi256_si512({y s!"j[{a}]"}), {y s!"j[{b}]"}, 1)"
    let un (c a b : String) := s!"{c} ? _mm512_unpackhi_epi64({a}, {b}) : _mm512_unpacklo_epi64({a}, {b})"
    sg "2" ir s!"  const __m512i a = {q4 0 2 4 6};
  const __m512i b = {q4 1 3 5 7};
  return (mr_u64_64)({un "k" "a" "b"});
" ++
    sg "4" ir s!"  const __m512i r0 = {y2 0 4}, r1 = {y2 1 5};
  const __m512i r2 = {y2 2 6}, r3 = {y2 3 7};
  const __m512i a = {un "(k & 1)" "r0" "r1"};
  const __m512i b = {un "(k & 1)" "r2" "r3"};
  return (mr_u64_64)(k & 2 ? _mm512_permutex2var_epi64(a, _mm512_setr_epi64(2, 3, 10, 11, 6, 7, 14, 15), b)
      : _mm512_permutex2var_epi64(a, _mm512_setr_epi64(0, 1, 8, 9, 4, 5, 12, 13), b));
" ++
    sg "8" ir (String.join ((List.range 4).map fun n =>
        let (a, b) := (z s!"j[{2 * n}]", z s!"j[{2 * n + 1}]")
        s!"  const __m512i a{n} = {un "(k & 1)" a b};\n") ++
      "  const __m512i b0 = k & 2 ? _mm512_shuffle_i64x2(a0, a1, 0xdd) : _mm512_shuffle_i64x2(a0, a1, 0x88);
  const __m512i b1 = k & 2 ? _mm512_shuffle_i64x2(a2, a3, 0xdd) : _mm512_shuffle_i64x2(a2, a3, 0x88);
  return (mr_u64_64)(k & 4 ? _mm512_shuffle_i64x2(b0, b1, 0xdd) : _mm512_shuffle_i64x2(b0, b1, 0x88));
")
  else if R = 32 then
    let ir := "mr_u32_16"
    let q2 (a b : Nat) := s!"_mm256_inserti128_si256(_mm256_castsi128_si256({q s!"j[{a}]"}), {q s!"j[{b}]"}, 1)"
    let un (c a b : String) := s!"{c} ? _mm256_unpackhi_epi64({a}, {b}) : _mm256_unpacklo_epi64({a}, {b})"
    sg "2" ir s!"  const __m256i a = {q2 0 2}, b = {q2 1 3};
  return (mr_u64_32)({un "k" "a" "b"});
" ++
    sg "4" ir s!"  const __m256i a = {un "(k & 1)" (y "j[0]") (y "j[1]")};
  const __m256i b = {un "(k & 1)" (y "j[2]") (y "j[3]")};
  return (mr_u64_32)(k & 2 ? _mm256_permute2x128_si256(a, b, 0x31) : _mm256_permute2x128_si256(a, b, 0x20));
" ++
    "MV_INLINE mr_u64_32 mr_row8_32(const uint64_t *t, mr_u32_16 i, uint32_t m, int k) { return mr_row4_32(t + (k & 4), i, m, k & 3); }\n"
  else ""


/-- The register-level operations of x86 on registers of `R` bytes. -/
def x86Regs (isa : Isa) (R : Nat) : String := Id.run do
  let p := xp R
  let I := xi R
  let si := xsi R
  let k := isa.kmask
  let mut o := ""
  for e in es do
    let t := rt e R
    let F := xf e R
    let s := xs e
    let A (x : String) := s!"({F})({x})"
    -- arithmetic
    for (n, f) in [("add", "add"), ("sub", "sub")] do
      o := o ++ s!"{fn} {t} mr_{n}_{e.n}_{R}({t} a, {t} b) \{ return ({t}){p}{f}_{s}({A "a"}, {A "b"}); }\n"
    match e with
    | .f32 | .f64 =>
      o := o ++ s!"{fn} {t} mr_mul_{e.n}_{R}({t} a, {t} b) \{ return ({t}){p}mul_{s}({A "a"}, {A "b"}); }\n"
      o := o ++ s!"{fn} {t} mr_div_{e.n}_{R}({t} a, {t} b) \{ return ({t}){p}div_{s}({A "a"}, {A "b"}); }\n"
      o := o ++ s!"{fn} {t} mr_sqrt_{e.n}_{R}({t} a) \{ return ({t}){p}sqrt_{s}({A "a"}); }\n"
      if e == .f64 then
        let g := if R = 64 then "roundscale" else "round"
        o := o ++ s!"{fn} {t} mr_rne_f64_{R}({t} a) \{ return ({t}){p}{g}_{s}({A "a"}, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC); }\n"
      o := o ++ s!"{fn} {t} mr_fma_{e.n}_{R}({t} a, {t} b, {t} c) \{ return ({t}){p}fmadd_{s}({A "a"}, {A "b"}, {A "c"}); }\n"
      let z := if e == .f32 then "-0.0f" else "-0.0"
      o := o ++ s!"{fn} {t} mr_neg_{e.n}_{R}({t} a) \{ return ({t}){p}xor_{s}({A "a"}, {p}set1_{s}({z})); }\n"
      o := o ++ s!"{fn} {t} mr_abs_{e.n}_{R}({t} a) \{ return ({t}){p}andnot_{s}({p}set1_{s}({z}), {A "a"}); }\n"
      -- to the nearest integer in any rounding mode (`Mathri.IR.PrimNear`), and that integer
      if e == .f64 then
        let r := if R = 64 then "_mm512_roundscale_pd" else s!"{p}round_pd"
        o := o ++ s!"{fn} {t} mr_rintd_{R}({t} a) \{ return ({t}){r}({A "a"}, 8); }\n"
        o := o ++ s!"{fn} mr_u64_{R} mr_rinti_{R}({t} a) \{ return (mr_u64_{R})mr_add_f64_{R}(mr_rintd_{R}(a), ({t}){p}set1_pd(0x1.8p52)); }\n"
      -- to the nearest multiple of 2^-s in any rounding mode
      if e == .f32 then
        o := o ++ if k then s!"#define mr_nearf_{R}(a, s) (({t}){p}roundscale_ps(({F})(a), ((s) << 4) | 8))\n"
          else s!"#define mr_nearf_{R}(a, s) (({t}){p}mul_ps({p}round_ps({p}mul_ps(({F})(a), {p}set1_ps((float)(1 << (s)))), 8), {p}set1_ps(1.0f / (float)(1 << (s)))))\n"
    | .u32 =>
      o := o ++ s!"{fn} {t} mr_mul_u32_{R}({t} a, {t} b) \{ return ({t}){p}mullo_epi32(({I})a, ({I})b); }\n"
    | .u64 =>
      o := o ++ s!"{fn} {t} mr_mulw_u64_{R}({t} a, {t} b) \{ return ({t}){p}mul_epu32(({I})a, ({I})b); }\n"
      -- one factor below 2^32: two widening multiplies, or AVX-512DQ's one 64-bit multiply
      if k then
        o := o ++ s!"{fn} {t} mr_mulh_u64_{R}({t} a, {t} b) \{ return ({t}){p}mullo_epi64(({I})a, ({I})b); }\n"
      else
        o := o ++ s!"{fn} {t} mr_mulh_u64_{R}({t} a, {t} b) \{
  return ({t}){p}add_epi64({p}mul_epu32(({I})a, ({I})b),
      {p}slli_epi64({p}mul_epu32(({I})a, {p}srli_epi64(({I})b, 32)), 32));
}
"
      if k then
        o := o ++ s!"{fn} {t} mr_mul_u64_{R}({t} a, {t} b) \{ return ({t}){p}mullo_epi64(({I})a, ({I})b); }\n"
      else
        o := o ++ s!"{fn} {t} mr_mul_u64_{R}({t} a, {t} b) \{
  const {I} c = {p}add_epi64({p}mul_epu32(({I})a, {p}srli_epi64(({I})b, 32)),
      {p}mul_epu32({p}srli_epi64(({I})a, 32), ({I})b));
  return ({t}){p}add_epi64({p}mul_epu32(({I})a, ({I})b), {p}slli_epi64(c, 32));
}
"
    -- bits
    if !e.isF then
      for n in ["and", "or", "xor"] do
        o := o ++ s!"{fn} {t} mr_{n}_{e.n}_{R}({t} a, {t} b) \{ return ({t}){p}{n}_{si}(({I})a, ({I})b); }\n"
      o := o ++ s!"{fn} {t} mr_andn_{e.n}_{R}({t} a, {t} b) \{ return ({t}){p}andnot_{si}(({I})b, ({I})a); }\n"
      o := o ++ s!"#define mr_shl_{e.n}_{R}(a, k) (({t}){p}slli_{s}(({I})(a), k))\n"
      o := o ++ s!"#define mr_shr_{e.n}_{R}(a, k) (({t}){p}srli_{s}(({I})(a), k))\n"
      o := o ++ s!"{fn} {t} mr_shlv_{e.n}_{R}({t} a, {t} b) \{ return ({t}){p}sllv_{s}(({I})a, ({I})b); }\n"
      o := o ++ s!"{fn} {t} mr_shrv_{e.n}_{R}({t} a, {t} b) \{ return ({t}){p}srlv_{s}(({I})a, ({I})b); }\n"
  -- comparisons, blends, lane tests
  let u32 := rt .u32 R
  let u64 := rt .u64 R
  if k then
    o := o ++ s!"{fn} uint32_t mr_ult_u32_{R}({u32} a, {u32} b) \{ return {p}cmplt_epu32_mask(({I})a, ({I})b); }\n"
    o := o ++ s!"{fn} uint32_t mr_ult_u64_{R}({u64} a, {u64} b) \{ return {p}cmplt_epu64_mask(({I})a, ({I})b); }\n"
    o := o ++ s!"{fn} uint32_t mr_eq_u32_{R}({u32} a, {u32} b) \{ return {p}cmpeq_epu32_mask(({I})a, ({I})b); }\n"
    o := o ++ s!"{fn} uint32_t mr_eq_u64_{R}({u64} a, {u64} b) \{ return {p}cmpeq_epu64_mask(({I})a, ({I})b); }\n"
    o := o ++ s!"{fn} uint32_t mr_lt_f32_{R}({rt .f32 R} a, {rt .f32 R} b) \{ return {p}cmp_ps_mask(({xf .f32 R})a, ({xf .f32 R})b, _CMP_LT_OQ); }\n"
    o := o ++ s!"{fn} uint32_t mr_lt_f64_{R}({rt .f64 R} a, {rt .f64 R} b) \{ return {p}cmp_pd_mask(({xf .f64 R})a, ({xf .f64 R})b, _CMP_LT_OQ); }\n"
    for e in es do
      let t := rt e R
      let bw := if e.sz = 4 then "epi32" else "epi64"
      let mk := if R / e.sz ≤ 8 then "__mmask8" else "__mmask16"
      o := o ++ s!"{fn} {t} mr_sel_{e.n}_{R}(uint32_t m, {t} a, {t} b) \{ return ({t}){p}mask_blend_{bw}(({mk})m, ({I})b, ({I})a); }\n"
  else
    o := o ++ s!"{fn} {u32} mr_ult_u32_{R}({u32} a, {u32} b) \{
  const {I} s = {p}set1_epi32((int)0x80000000u);
  return ({u32}){p}cmpgt_epi32({p}xor_{si}(({I})b, s), {p}xor_{si}(({I})a, s));
}
"
    o := o ++ s!"{fn} {u64} mr_ult_u64_{R}({u64} a, {u64} b) \{
  const {I} s = {p}set1_epi64x((long long)0x8000000000000000ull);
  return ({u64}){p}cmpgt_epi64({p}xor_{si}(({I})b, s), {p}xor_{si}(({I})a, s));
}
"
    o := o ++ s!"{fn} {u32} mr_eq_u32_{R}({u32} a, {u32} b) \{ return ({u32}){p}cmpeq_epi32(({I})a, ({I})b); }\n"
    o := o ++ s!"{fn} {u64} mr_eq_u64_{R}({u64} a, {u64} b) \{ return ({u64}){p}cmpeq_epi64(({I})a, ({I})b); }\n"
    let cs := if R = 16 then "_mm_castps_si128" else "_mm256_castps_si256"
    o := o ++ s!"{fn} {u32} mr_lt_f32_{R}({rt .f32 R} a, {rt .f32 R} b) \{ return ({u32}){cs}({p}cmp_ps(({xf .f32 R})a, ({xf .f32 R})b, _CMP_LT_OQ)); }\n"
    let csd := if R = 16 then "_mm_castpd_si128" else "_mm256_castpd_si256"
    o := o ++ s!"{fn} {u64} mr_lt_f64_{R}({rt .f64 R} a, {rt .f64 R} b) \{ return ({u64}){csd}({p}cmp_pd(({xf .f64 R})a, ({xf .f64 R})b, _CMP_LT_OQ)); }\n"
    -- a blend by a mask of the lanes' size: bytewise
    for e in es do
      let t := rt e R
      o := o ++ s!"{fn} {t} mr_sel_{e.n}_{R}({rt e.u R} m, {t} a, {t} b) \{ return ({t}){p}blendv_epi8(({I})b, ({I})a, ({I})m); }\n"
    o := o ++ s!"{fn} int mr_any_{R}({u32} m) \{ return !{p}testz_{si}(({I})m, ({I})m); }\n"
    o := o ++ s!"{fn} {u32} mr_not_u32_{R}({u32} a) \{ return ({u32}){p}xor_{si}(({I})a, {p}set1_epi32(-1)); }\n"
  -- across lane sizes: this register of 64-bit lanes, and the 32-bit lanes of its half
  let H := half isa R
  let hp := xp H
  let hI := xi H
  let uh := rt .u32 H
  o := o ++ s!"{fn} {u64} mr_zext_{R}({uh} h) \{ return ({u64}){p}cvtepu32_epi64(({hI})h); }\n"
  if !k then
    o := o ++ s!"{fn} {u64} mr_sext_{R}({uh} h) \{ return ({u64}){p}cvtepi32_epi64(({hI})h); }\n"
  if k then
    o := o ++ s!"{fn} {uh} mr_trunc_{R}({u64} a) \{ return ({uh}){p}cvtepi64_epi32(({I})a); }\n"
  else if R = 32 then
    o := o ++ s!"{fn} {uh} mr_trunc_{R}({u64} a) \{
  return ({uh})_mm256_castsi256_si128(_mm256_permutevar8x32_epi32(({I})a, _mm256_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6)));
}
"
  else
    o := o ++ s!"{fn} {uh} mr_trunc_{R}({u64} a) \{ return ({uh})_mm_shuffle_epi32(({I})a, 8); }\n"
  o := o ++ s!"{fn} {rt .f64 R} mr_ext_{R}({rt .f32 H} h) \{ return ({rt .f64 R}){p}cvtps_pd(({xf .f32 H})h); }\n"
  o := o ++ s!"{fn} {rt .f32 H} mr_rnd_{R}({rt .f64 R} a) \{ return ({rt .f32 H}){p}cvtpd_ps(({xf .f64 R})a); }\n"
  if k then
    o := o ++ s!"{fn} {rt .f64 R} mr_cvtd_{R}({u64} a) \{ return ({rt .f64 R}){p}cvtepi64_pd(({I})a); }\n"
    o := o ++ s!"{fn} {rt .f32 H} mr_cvtf_{R}({u64} a) \{ return ({rt .f32 H}){p}cvtepi64_ps(({I})a); }\n"
  else
    -- no instruction: lane by lane in registers, as C converts (an array of lanes would be read back
    -- by one load over several stores, which waits for them)
    let fh := rt .f32 H
    if R = 32 then
      o := o ++ s!"{fn} {fh} mr_cvtf_32({u64} a) \{
  const __m128i l = _mm256_castsi256_si128((__m256i)a), h = _mm256_extracti128_si256((__m256i)a, 1);
  return ({fh})_mm_setr_ps((float)_mm_cvtsi128_si64(l), (float)_mm_extract_epi64(l, 1),
      (float)_mm_cvtsi128_si64(h), (float)_mm_extract_epi64(h, 1));
}
"
    else
      o := o ++ s!"{fn} {fh} mr_cvtf_16({u64} a) \{
  return ({fh})_mm_setr_ps((float)_mm_cvtsi128_si64((__m128i)a), (float)_mm_extract_epi64((__m128i)a, 1), 0.0f, 0.0f);
}
"
    -- exact: the signed high and the unsigned low halves are exact doubles (by the 2^52 trick),
    -- and one fused multiply-add rounds their sum once
    let D := xf .f64 R
    o := o ++ s!"{fn} {rt .f64 R} mr_cvtd_{R}({u64} a) \{
  const {I} e = {p}set1_epi64x(0x4330000000000000ll);
  const {I} lo = {p}or_{si}({p}and_{si}(({I})a, {p}set1_epi64x(0xffffffffll)), e);
  const {I} hi = {p}or_{si}({p}xor_{si}({p}srli_epi64(({I})a, 32), {p}set1_epi64x(0x80000000ll)), e);
  const {D} l = {p}sub_pd({p}castsi{if R = 16 then "128" else "256"}_pd(lo), {p}set1_pd(0x1p52));
  const {D} h = {p}sub_pd({p}castsi{if R = 16 then "128" else "256"}_pd(hi), {p}set1_pd(0x1p52 + 0x1p31));
  return ({rt .f64 R}){p}fmadd_pd(h, {p}set1_pd(0x1p32), l);
}
"
  -- gathers (`m` is the index mask)
  let g32 := if R = 64 then s!"_mm512_i32gather_epi32(({I})(i & m), (const void *)t, 4)"
    else s!"{p}i32gather_epi32((const int *)t, ({I})(i & m), 4)"
  o := o ++ s!"{fn} {u32} mr_hwgather32_{R}(const uint32_t *t, {u32} i, uint32_t m) \{ return ({u32}){g32}; }\n"
  let g64 := if R = 64 then s!"_mm512_i32gather_epi64(({hI})(i & m), (const void *)t, 8)"
    else s!"{p}i32gather_epi64((const long long *)t, ({hI})(i & m), 8)"
  o := o ++ s!"{fn} {u64} mr_hwgather64_{R}(const uint64_t *t, {uh} i, uint32_t m) \{ return ({u64}){g64}; }\n"
  o := o ++ rowOps R
  let _ := hp
  -- the halves of a register of 32-bit lanes
  if R ≥ 32 then
    let h := R / 2
    let (lo, hi, cat) := if R = 32 then
        (s!"_mm256_castsi256_si128(({I})x)", s!"_mm256_extracti128_si256(({I})x, 1)",
         s!"_mm256_inserti128_si256(_mm256_castsi128_si256(({xi h})l), ({xi h})h, 1)")
      else
        (s!"_mm512_castsi512_si256(({I})x)", s!"_mm512_extracti64x4_epi64(({I})x, 1)",
         s!"_mm512_inserti64x4(_mm512_castsi256_si512(({xi h})l), ({xi h})h, 1)")
    o := o ++ s!"{fn} {rt .u32 h} mr_lo_{R}({u32} x) \{ return ({rt .u32 h}){lo}; }\n"
    o := o ++ s!"{fn} {rt .u32 h} mr_hi_{R}({u32} x) \{ return ({rt .u32 h}){hi}; }\n"
    o := o ++ s!"{fn} {u32} mr_cat_{R}({rt .u32 h} l, {rt .u32 h} h) \{ return ({u32}){cat}; }\n"
  return o

/-! ### NEON registers -/

def nt (e : E) (R : Nat) : String :=
  let l := R / e.sz
  match e with
  | .f32 => s!"float32x{l}_t" | .f64 => s!"float64x{l}_t"
  | .u32 => s!"uint32x{l}_t" | .u64 => s!"uint64x{l}_t"

def nq (R : Nat) : String := if R = 16 then "q" else ""

def neonRegs (isa : Isa) (R : Nat) : String := Id.run do
  let q := nq R
  let mut o := ""
  for e in es do
    if !(regs isa e).contains R then continue
    let t := rt e R
    let N := nt e R
    let A (x : String) := s!"({N})({x})"
    for n in ["add", "sub"] do
      o := o ++ s!"{fn} {t} mr_{n}_{e.n}_{R}({t} a, {t} b) \{ return ({t})v{n}{q}_{e.n}({A "a"}, {A "b"}); }\n"
    match e with
    | .f32 | .f64 =>
      o := o ++ s!"{fn} {t} mr_mul_{e.n}_{R}({t} a, {t} b) \{ return ({t})vmul{q}_{e.n}({A "a"}, {A "b"}); }\n"
      o := o ++ s!"{fn} {t} mr_div_{e.n}_{R}({t} a, {t} b) \{ return ({t})vdiv{q}_{e.n}({A "a"}, {A "b"}); }\n"
      o := o ++ s!"{fn} {t} mr_sqrt_{e.n}_{R}({t} a) \{ return ({t})vsqrt{q}_{e.n}({A "a"}); }\n"
      if e == .f64 then
        o := o ++ s!"{fn} {t} mr_rne_f64_{R}({t} a) \{ return ({t})vrndn{q}_f64({A "a"}); }\n"
      o := o ++ s!"{fn} {t} mr_fma_{e.n}_{R}({t} a, {t} b, {t} c) \{ return ({t})vfma{q}_{e.n}({A "c"}, {A "a"}, {A "b"}); }\n"
      o := o ++ s!"{fn} {t} mr_neg_{e.n}_{R}({t} a) \{ return ({t})vneg{q}_{e.n}({A "a"}); }\n"
      o := o ++ s!"{fn} {t} mr_abs_{e.n}_{R}({t} a) \{ return ({t})vabs{q}_{e.n}({A "a"}); }\n"
      -- to the nearest integer in any rounding mode (`Mathri.IR.PrimNear`), and that integer
      if e == .f64 then
        o := o ++ s!"{fn} {t} mr_rintd_{R}({t} a) \{ return ({t})vrndn{q}_f64({A "a"}); }\n"
        o := o ++ s!"{fn} mr_u64_{R} mr_rinti_{R}({t} a) \{ return (mr_u64_{R})vcvtn{q}_s64_f64({A "a"}); }\n"
      if e == .f32 then
        o := o ++ s!"#define mr_nearf_{R}(a, s) (({t})vmul{q}_n_f32(vrndn{q}_f32(vmul{q}_n_f32(({N})(a), (float)(1 << (s)))), 1.0f / (float)(1 << (s))))\n"
    | .u32 =>
      o := o ++ s!"{fn} {t} mr_mul_u32_{R}({t} a, {t} b) \{ return ({t})vmul{q}_u32({A "a"}, {A "b"}); }\n"
    | .u64 =>
      o := o ++ s!"{fn} {t} mr_mulw_u64_{R}({t} a, {t} b) \{ return ({t})vmull_u32(vmovn_u64({A "a"}), vmovn_u64({A "b"})); }\n"
      o := o ++ s!"{fn} {t} mr_mulh_u64_{R}({t} a, {t} b) \{
  const uint32x2_t l = vmovn_u64({A "a"});
  return ({t})vaddq_u64(vmull_u32(l, vmovn_u64({A "b"})), vshlq_n_u64(vmull_u32(l, vshrn_n_u64({A "b"}, 32)), 32));
}
"
      o := o ++ s!"{fn} {t} mr_mul_u64_{R}({t} a, {t} b) \{
  const uint32x2_t al = vmovn_u64({A "a"}), bl = vmovn_u64({A "b"});
  const uint32x2_t c = vmla_u32(vmul_u32(al, vshrn_n_u64({A "b"}, 32)), vshrn_n_u64({A "a"}, 32), bl);
  return ({t})vaddq_u64(vmull_u32(al, bl), vshll_n_u32(c, 32));
}
"
    if !e.isF then
      for (n, f) in [("and", "vand"), ("or", "vorr"), ("xor", "veor")] do
        o := o ++ s!"{fn} {t} mr_{n}_{e.n}_{R}({t} a, {t} b) \{ return ({t}){f}{q}_{e.n}({A "a"}, {A "b"}); }\n"
      o := o ++ s!"{fn} {t} mr_andn_{e.n}_{R}({t} a, {t} b) \{ return ({t})vbic{q}_{e.n}({A "a"}, {A "b"}); }\n"
      o := o ++ s!"#define mr_shl_{e.n}_{R}(a, k) (({t})vshl{q}_n_{e.n}(({N})(a), k))\n"
      o := o ++ s!"#define mr_shr_{e.n}_{R}(a, k) (({t})vshr{q}_n_{e.n}(({N})(a), k))\n"
      -- by a vector: `vshl` shifts right by a negative amount
      let S := s!"int{e.sz * 8}x{R / e.sz}_t"
      o := o ++ s!"{fn} {t} mr_shlv_{e.n}_{R}({t} a, {t} b) \{ return ({t})vshl{q}_{e.n}({A "a"}, ({S})(b)); }\n"
      o := o ++ s!"{fn} {t} mr_shrv_{e.n}_{R}({t} a, {t} b) \{ return ({t})vshl{q}_{e.n}({A "a"}, vneg{q}_s{e.sz * 8}(({S})(b))); }\n"
  if (regs isa .u32).contains R then
    let u := rt .u32 R
    let U := nt .u32 R
    o := o ++ s!"{fn} {u} mr_ult_u32_{R}({u} a, {u} b) \{ return ({u})vclt{q}_u32(({U})a, ({U})b); }\n"
    o := o ++ s!"{fn} {u} mr_eq_u32_{R}({u} a, {u} b) \{ return ({u})vceq{q}_u32(({U})a, ({U})b); }\n"
    o := o ++ s!"{fn} {u} mr_lt_f32_{R}({rt .f32 R} a, {rt .f32 R} b) \{ return ({u})vclt{q}_f32(({nt .f32 R})a, ({nt .f32 R})b); }\n"
    o := o ++ s!"{fn} int mr_any_{R}({u} m) \{ return vmaxv{q}_u32(({U})m) != 0; }\n"
    -- nonzero when a or b is, for `mv_any_…`. An `orr` of two comparisons `x < k` clang makes a
    -- comparison of their `fminnm`, which is false for both when one `x` is a signaling NaN.
    o := o ++ s!"{fn} {u} mr_orm_{R}({u} a, {u} b) \{ return ({u})vpmax{q}_u32(({U})a, ({U})b); }\n"
    o := o ++ s!"{fn} {u} mr_not_u32_{R}({u} a) \{ return ({u})vmvn{q}_u32(({U})a); }\n"
  for e in es do
    if !(regs isa e).contains R then continue
    let t := rt e R
    let U := nt e.u R
    o := o ++ s!"{fn} {t} mr_sel_{e.n}_{R}({rt e.u R} m, {t} a, {t} b) \{ return ({t})vbsl{q}_{e.u.n}(({U})m, ({U})a, ({U})b); }\n"
  if R = 16 then
    let u64 := rt .u64 16
    let uh := rt .u32 8
    o := o ++ s!"{fn} {u64} mr_ult_u64_16({u64} a, {u64} b) \{ return ({u64})vcltq_u64((uint64x2_t)a, (uint64x2_t)b); }\n"
    o := o ++ s!"{fn} {u64} mr_eq_u64_16({u64} a, {u64} b) \{ return ({u64})vceqq_u64((uint64x2_t)a, (uint64x2_t)b); }\n"
    o := o ++ s!"{fn} {u64} mr_lt_f64_16({rt .f64 16} a, {rt .f64 16} b) \{ return ({u64})vcltq_f64((float64x2_t)a, (float64x2_t)b); }\n"
    o := o ++ s!"{fn} {u64} mr_zext_16({uh} h) \{ return ({u64})vmovl_u32((uint32x2_t)h); }\n"
    o := o ++ s!"{fn} {u64} mr_sext_16({uh} h) \{ return ({u64})vmovl_s32((int32x2_t)h); }\n"
    o := o ++ s!"{fn} {uh} mr_trunc_16({u64} a) \{ return ({uh})vmovn_u64((uint64x2_t)a); }\n"
    o := o ++ s!"{fn} {rt .f64 16} mr_ext_16({rt .f32 8} h) \{ return ({rt .f64 16})vcvt_f64_f32((float32x2_t)h); }\n"
    o := o ++ s!"{fn} {rt .f32 8} mr_rnd_16({rt .f64 16} a) \{ return ({rt .f32 8})vcvt_f32_f64((float64x2_t)a); }\n"
    o := o ++ s!"{fn} {rt .f64 16} mr_cvtd_16({u64} a) \{ return ({rt .f64 16})vcvtq_f64_s64((int64x2_t)a); }\n"
    o := o ++ s!"{fn} {rt .f32 8} mr_cvtf_16({u64} a) \{
  const float l = (float)vgetq_lane_s64((int64x2_t)a, 0), h = (float)vgetq_lane_s64((int64x2_t)a, 1);
  return ({rt .f32 8})vset_lane_f32(h, vdup_n_f32(l), 1);
}
"
    o := o ++ s!"{fn} {uh} mr_lo_16({rt .u32 16} x) \{ return ({uh})vget_low_u32((uint32x4_t)x); }\n"
    o := o ++ s!"{fn} {uh} mr_hi_16({rt .u32 16} x) \{ return ({uh})vget_high_u32((uint32x4_t)x); }\n"
    o := o ++ s!"{fn} {rt .u32 16} mr_cat_16({uh} l, {uh} h) \{ return ({rt .u32 16})vcombine_u32((uint32x2_t)l, (uint32x2_t)h); }\n"
  return o

/-! ### The types and operations, from the registers -/

/-- Register `i` of a value `x` held in `P` registers. -/
def reg (P i : Nat) (x : String) : String := if P = 1 then x else s!"{x}.p[{i}]"

/-- An operation done register by register: `f` gives the register-level call for register `i`. -/
def perReg (rty : String) (P : Nat) (f : Nat → String) : String :=
  if P = 1 then s!"return {f 0};"
  else
    let lines := (List.range P).map fun i => s!"r.p[{i}] = {f i}; "
    s!"{rty} r; {String.join lines}return r;"

/-- The entry of a pool of constants of the type `mv_<ty>` (`Mathri.Emit.Vec.pool`): the type `mk_<ty>`, its
initializer `MK_K_<ty>(x)`, and the vector `mv_k_<ty>(a)` of the entry `a`. Here the whole vector. -/
def poolWhole (ty : String) : String :=
  s!"typedef mv_{ty} mk_{ty};\n#define MK_K_{ty}(x) MV_K_{ty}(x)\n#define mv_k_{ty}(a) (a)\n"

/-- The entry of a pool of vectors of `P` registers of `R` bytes: one register, which all `P` share
(the pools are a quarter of the library's size with whole vectors); on AVX-512, whose operations take a
scalar in memory and broadcast it, the scalar. -/
def poolEntry (isa : Isa) (e : E) (L : Nat) : String :=
  let (R, P) := rep isa e L
  let ty := s!"{e.n}x{L}"
  let n := R / e.sz
  let splat (x : String) := "{" ++ ", ".intercalate (List.replicate n x) ++ "}"
  let fill (x : String) := s!"mv_{ty} r; " ++
    String.join ((List.range P).map fun i => s!"r.p[{i}] = {x}; ") ++ "return r;"
  if isa.kmask then
    s!"typedef {e.c} mk_{ty};\n#define MK_K_{ty}(x) x\n" ++
      s!"{fn} mv_{ty} mv_k_{ty}(mk_{ty} a) \{ const {rt e R} s = {splat "a"}; {if P = 1 then "return s;" else fill "s"} }\n"
  else if P = 1 then poolWhole ty
  else s!"typedef {rt e R} mk_{ty};\n#define MK_K_{ty}(x) {splat "x"}\n" ++
    s!"{fn} mv_{ty} mv_k_{ty}(mk_{ty} a) \{ {fill "a"} }\n"

/-- `mr_orm_R` of all the masks `xs`, in pairs. -/
def ormTree (R : Nat) (xs : List String) : String :=
  let rec pairs : List String → List String
    | a :: b :: r => s!"mr_orm_{R}({a}, {b})" :: pairs r
    | r => r
  (List.range xs.length).foldl (fun l _ => pairs l) xs |>.headD ""

/-- `mathri_neari` and `mathri_near24` on `L` lanes, from the other operations. -/
def nearOps (L : Nat) : String :=
  s!"#define mv_neari_x{L}(a, s) mv_and_u32x{L}(mv_bits_f32x{L}(mv_add_f32x{L}(mv_nearf_x{L}(a, s), (mv_f32x{L})MV_K_f32x{L}((float)(3 << (22 - (s)))))), (mv_u32x{L})MV_K_u32x{L}(127))
{fn} mv_f64x{L} mv_near24_x{L}(mv_f64x{L} a) \{
  return mv_ofbits_u64x{L}(mv_and_u64x{L}(mv_add_u64x{L}(mv_bits_f64x{L}(a), (mv_u64x{L})MV_K_u64x{L}(UINT64_C(0x10000000))), (mv_u64x{L})MV_K_u64x{L}(UINT64_C(0xffffffffe0000000))));
}
"

/-- The types, constants and operations of `L` lanes. -/
def typeLevel (isa : Isa) (L : Nat) : String := Id.run do
  let mut o := ""
  -- types and constants
  for e in es do
    let (R, P) := rep isa e L
    let n := R / e.sz
    let one := "{" ++ ", ".intercalate (List.replicate n "x") ++ "}"
    if P = 1 then
      o := o ++ s!"typedef {rt e R} {vt e L};\n#define MV_K_{e.n}x{L}(x) {one}\n"
    else
      o := o ++ s!"typedef struct \{ {rt e R} p[{P}]; } {vt e L};\n"
      o := o ++ s!"#define MV_K_{e.n}x{L}(x) \{\{{", ".intercalate (List.replicate P one)}}}\n"
    o := o ++ poolEntry isa e L
  let m := mt L
  if isa.kmask then o := o ++ s!"typedef uint32_t {m};\n"
  else o := o ++ s!"typedef {vt .u32 L} {m};\n"
  let full := if L = 32 then "0xffffffffu" else s!"0x{String.ofList (Nat.toDigits 16 (2 ^ L - 1))}u"
  -- elementwise operations
  for e in es do
    let (R, P) := rep isa e L
    let t := vt e L
    let ops2 : List String := if e.isF then ["add", "sub", "mul", "div"]
      else ["add", "sub", "mul", "and", "or", "xor", "shlv", "shrv"] ++
        (if e == .u64 then ["mulw", "mulh"] else [])
    for n in ops2 do
      o := o ++ s!"{fn} {t} mv_{n}_{e.n}x{L}({t} a, {t} b) \{ {perReg t P fun i => s!"mr_{n}_{e.n}_{R}({reg P i "a"}, {reg P i "b"})"} }\n"
    if e.isF then
      o := o ++ s!"{fn} {t} mv_fma_{e.n}x{L}({t} a, {t} b, {t} c) \{ {perReg t P fun i => s!"mr_fma_{e.n}_{R}({reg P i "a"}, {reg P i "b"}, {reg P i "c"})"} }\n"
      o := o ++ s!"{fn} {t} mv_neg_{e.n}x{L}({t} a) \{ {perReg t P fun i => s!"mr_neg_{e.n}_{R}({reg P i "a"})"} }\n"
      o := o ++ s!"{fn} {t} mv_sqrt_{e.n}x{L}({t} a) \{ {perReg t P fun i => s!"mr_sqrt_{e.n}_{R}({reg P i "a"})"} }\n"
      if e == .f32 then
        o := o ++ s!"{fn} {t} mv_abs_f32x{L}({t} a) \{ {perReg t P fun i => s!"mr_abs_f32_{R}({reg P i "a"})"} }\n"
      else
        -- the primitive `Mathri.F64.rnePrim`
        o := o ++ s!"{fn} {t} mv_rne64_x{L}({t} a) \{ {perReg t P fun i => s!"mr_rne_f64_{R}({reg P i "a"})"} }\n"
    else
      for sh in ["shl", "shr"] do
        if P = 1 then o := o ++ s!"#define mv_{sh}_{e.n}x{L}(a, k) mr_{sh}_{e.n}_{R}(a, k)\n"
        else
          let ls := (List.range P).map fun i => s!"r_.p[{i}] = mr_{sh}_{e.n}_{R}(a_.p[{i}], k); "
          o := o ++ s!"#define mv_{sh}_{e.n}x{L}(a, k) __extension__ (\{ const {t} a_ = (a); {t} r_; {String.join ls}r_; })\n"
    o := o ++ s!"{fn} {t} mv_zero_{e.n}x{L}(void) \{ return ({t})MV_K_{e.n}x{L}(0); }\n"
    -- lanes to and from memory: the first L lanes
    o := o ++ s!"{fn} void mv_store_{e.n}x{L}(void *p, {t} a) \{ mathri_memcpy(p, &a, {e.sz * L}); }\n"
    o := o ++ s!"{fn} {t} mv_load_{e.n}x{L}(const void *p) \{ {t} a = ({t})MV_K_{e.n}x{L}(0); mathri_memcpy(&a, p, {e.sz * L}); return a; }\n"
  -- reinterpretations
  for (a, b, n) in [(E.f32, E.u32, "bits"), (E.u32, E.f32, "ofbits"), (E.f64, E.u64, "bits"), (E.u64, E.f64, "ofbits")] do
    let (R, P) := rep isa a L
    let tb := vt b L
    o := o ++ s!"{fn} {tb} mv_{n}_{a.n}x{L}({vt a L} a) \{ {perReg tb P fun i => s!"({rt b R}){reg P i "a"}"} }\n"
  -- `mathri_nearf`, `mathri_neari` and `mathri_near24` (c/prelude.h)
  let (RF, PF) := rep isa .f32 L
  if PF = 1 then o := o ++ s!"#define mv_nearf_x{L}(a, s) mr_nearf_{RF}(a, s)\n"
  else
    let ls := (List.range PF).map fun i => s!"r_.p[{i}] = mr_nearf_{RF}(a_.p[{i}], s); "
    o := o ++ s!"#define mv_nearf_x{L}(a, s) __extension__ (\{ const {vt .f32 L} a_ = (a); {vt .f32 L} r_; {String.join ls}r_; })\n"
  o := o ++ nearOps L
  -- groups: register j of 64-bit lanes and the 32-bit lanes it covers (`lanes32 j x`)
  let (R64, P64) := rep isa .u64 L
  let (R32, P32) := rep isa .u32 L
  let H := half isa R64
  let kk := R32 / H
  let lanes32 (j : Nat) (x : String) : String :=
    if kk = 1 then reg P32 j x
    else s!"mr_{if j % 2 = 0 then "lo" else "hi"}_{R32}({reg P32 (j / 2) x})"
  -- the 32-bit value from the halves `hs j`
  let gather32 (ty : String) (cast : String) (hs : Nat → String) : String :=
    if kk = 1 then perReg ty P32 fun j => s!"{cast}{hs j}"
    else perReg ty P32 fun i => s!"{cast}mr_cat_{R32}({hs (2 * i)}, {hs (2 * i + 1)})"
  let uh := rt .u32 H
  o := o ++ s!"{fn} {vt .u64 L} mv_zext_u32x{L}({vt .u32 L} a) \{ {perReg (vt .u64 L) P64 fun j => s!"mr_zext_{R64}({lanes32 j "a"})"} }\n"
  o := o ++ s!"{fn} {vt .f64 L} mv_ext_f32x{L}({vt .f32 L} a) \{ {perReg (vt .f64 L) P64 fun j => s!"mr_ext_{R64}(({rt .f32 H}){lanes32 j s!"mv_bits_f32x{L}(a)"})"} }\n"
  o := o ++ s!"{fn} {vt .u32 L} mv_trunc_u64x{L}({vt .u64 L} a) \{ {gather32 (vt .u32 L) "" fun j => s!"mr_trunc_{R64}({reg P64 j "a"})"} }\n"
  -- the primitives of `Mathri.IR.PrimNear`
  o := o ++ s!"{fn} {vt .f64 L} mv_rintd_x{L}({vt .f64 L} a) \{ {perReg (vt .f64 L) P64 fun i => s!"mr_rintd_{R64}({reg P64 i "a"})"} }\n"
  o := o ++ s!"{fn} {vt .u32 L} mv_rintw_x{L}({vt .f64 L} a) \{ {gather32 (vt .u32 L) "" fun j => s!"mr_trunc_{R64}(mr_rinti_{R64}({reg P64 j "a"}))"} }\n"
  o := o ++ s!"{fn} {vt .f64 L} mv_snapd_x{L}({vt .f64 L} a) \{
  return mv_ofbits_u64x{L}(mv_and_u64x{L}(mv_add_u64x{L}(mv_bits_f64x{L}(a), ({vt .u64 L})MV_K_u64x{L}(0x10000000)), ({vt .u64 L})MV_K_u64x{L}(~UINT64_C(0x1fffffff))));
}
"
  o := o ++ s!"{fn} {vt .f32 L} mv_rnd_f64x{L}({vt .f64 L} a) \{ {gather32 (vt .f32 L) s!"({rt .f32 R32})" fun j => s!"({uh})mr_rnd_{R64}({reg P64 j "a"})"} }\n"
  o := o ++ s!"{fn} {vt .f64 L} mv_cvtd_u64x{L}({vt .u64 L} a) \{ {perReg (vt .f64 L) P64 fun j => s!"mr_cvtd_{R64}({reg P64 j "a"})"} }\n"
  o := o ++ s!"{fn} {vt .f32 L} mv_cvtf_u64x{L}({vt .u64 L} a) \{ {gather32 (vt .f32 L) s!"({rt .f32 R32})" fun j => s!"({uh})mr_cvtf_{R64}({reg P64 j "a"})"} }\n"
  -- gathers: lane i of the result is t[i[k] & m]; by instructions from MATHRI_GATHER_MIN lanes on
  -- (x86), else by loads of the lanes
  let lit (rty : String) (n : Nat) := Id.run do
    let ls := (List.range n).map fun k => s!"t[i[{k}] & m]"
    return s!"\{ return ({rty})\{{", ".intercalate ls}}; }"
  for (e, R) in [(E.u32, R32), (E.u64, R64)] do
    let n := R / e.sz
    let ir := if e == .u32 then rt .u32 R else uh
    o := o ++ s!"{fn} {rt e R} mv_lgather_{e.n}_{R}x{L}(const {e.c} *t, {ir} i, uint32_t m) {lit (rt e R) n}\n"
  let hw := if isa.x86 then s!"MATHRI_GATHER_MIN > 0 && {L} >= MATHRI_GATHER_MIN" else "0"
  o := o ++ s!"{fn} {vt .u32 L} mv_gather_u32x{L}(const uint32_t *t, {vt .u32 L} i, uint32_t m) \{
#if {if isa.x86 then "1" else "0"}
  if ({hw}) \{ {perReg (vt .u32 L) P32 fun j => s!"mr_hwgather32_{R32}(t, {reg P32 j "i"}, m)"} }
#endif
  {perReg (vt .u32 L) P32 fun j => s!"mv_lgather_u32_{R32}x{L}(t, {reg P32 j "i"}, m)"}
}
"
  o := o ++ s!"{fn} {vt .u64 L} mv_gather_u64x{L}(const uint64_t *t, {vt .u32 L} i, uint32_t m) \{
#if {if isa.x86 then "1" else "0"}
  if ({hw}) \{ {perReg (vt .u64 L) P64 fun j => s!"mr_hwgather64_{R64}(t, {lanes32 j "i"}, m)"} }
#endif
  {perReg (vt .u64 L) P64 fun j => s!"mv_lgather_u64_{R64}x{L}(t, {lanes32 j "i"}, m)"}
}
"
  -- entry k of a row whose entries are read together (`rowOps`): on x86 from 4 lanes on
  for W in [2, 4, 8] do
    if isa.x86 && R64 ≥ 32 then
      o := o ++ s!"{fn} {vt .u64 L} mv_row{W}_u64x{L}(const uint64_t *t, {vt .u32 L} i, uint32_t m, int k) \{ {perReg (vt .u64 L) P64 fun j => s!"mr_row{W}_{R64}(t, {lanes32 j "i"}, m, k)"} }\n"
    else o := o ++ s!"#define mv_row{W}_u64x{L}(t, i, m, k) mv_gather_u64x{L}((t) + (k), i, m)\n"
  -- masks, comparisons, blends, lane tests
  let md := s!"mv_mdx{L}"
  if isa.kmask then
    -- the bits of register j start at lane j * n
    let bits (e : E) (f : Nat → String) : String :=
      let (R, P) := rep isa e L
      let n := R / e.sz
      let parts := (List.range P).map fun j => s!"((uint32_t)({f j}) << {j * n})"
      s!"return ({" | ".intercalate parts}) & {full};"
    let _ := R64
    o := o ++ s!"{fn} {m} mv_ult_u32x{L}({vt .u32 L} a, {vt .u32 L} b) \{ {bits .u32 fun j => s!"mr_ult_u32_{R32}({reg P32 j "a"}, {reg P32 j "b"})"} }\n"
    o := o ++ s!"{fn} {m} mv_eq_u32x{L}({vt .u32 L} a, {vt .u32 L} b) \{ {bits .u32 fun j => s!"mr_eq_u32_{R32}({reg P32 j "a"}, {reg P32 j "b"})"} }\n"
    o := o ++ s!"typedef uint32_t {md};\n"
    o := o ++ s!"{fn} {md} mv_ult_u64x{L}({vt .u64 L} a, {vt .u64 L} b) \{ {bits .u64 fun j => s!"mr_ult_u64_{R64}({reg P64 j "a"}, {reg P64 j "b"})"} }\n"
    o := o ++ s!"{fn} {md} mv_eq_u64x{L}({vt .u64 L} a, {vt .u64 L} b) \{ {bits .u64 fun j => s!"mr_eq_u64_{R64}({reg P64 j "a"}, {reg P64 j "b"})"} }\n"
    o := o ++ s!"{fn} {md} mv_lt_f64x{L}({vt .f64 L} a, {vt .f64 L} b) \{ {bits .f64 fun j => s!"mr_lt_f64_{R64}({reg P64 j "a"}, {reg P64 j "b"})"} }\n"
    o := o ++ s!"{fn} {m} mv_lt_f32x{L}({vt .f32 L} a, {vt .f32 L} b) \{ {bits .f32 fun j => s!"mr_lt_f32_{R32}({reg P32 j "a"}, {reg P32 j "b"})"} }\n"
    for e in es do
      let (R, P) := rep isa e L
      let n := R / e.sz
      let t := vt e L
      o := o ++ s!"{fn} {t} mv_sel_{e.n}x{L}({m} k, {t} a, {t} b) \{ {perReg t P fun j => s!"mr_sel_{e.n}_{R}(k >> {j * n}, {reg P j "a"}, {reg P j "b"})"} }\n"
    o := o ++ s!"{fn} {m} mv_and_mx{L}({m} a, {m} b) \{ return a & b; }\n"
    o := o ++ s!"{fn} {m} mv_andn_mx{L}({m} a, {m} b) \{ return a & ~b; }\n"
    o := o ++ s!"{fn} {m} mv_not_mx{L}({m} a) \{ return ~a & {full}; }\n"
    o := o ++ s!"{fn} {m} mv_true_mx{L}(void) \{ return {full}; }\n"
    o := o ++ s!"{fn} {m} mv_zero_mx{L}(void) \{ return 0; }\n"
    o := o ++ s!"{fn} {m} mv_sel_mx{L}({m} k, {m} a, {m} b) \{ return (a & k) | (b & ~k); }\n"
    o := o ++ s!"{fn} int mv_any_mx{L}({m} a) \{ return a != 0; }\n"
    o := o ++ s!"{fn} void mv_store_mx{L}(int32_t *p, {m} a) \{ for (int i = 0; i < {L}; i++) p[i] = -(int32_t)((a >> i) & 1); }\n"
    o := o ++ s!"{fn} {m} mv_load_mx{L}(const int32_t *p) \{ {m} a = 0; for (int i = 0; i < {L}; i++) a |= (uint32_t)(p[i] != 0) << i; return a; }\n"
    -- masks of 64-bit lanes are the same bits
    for (n, args, body) in [("and", s!"{md} a, {md} b", "a & b"), ("andn", s!"{md} a, {md} b", "a & ~b"),
        ("not", s!"{md} a", s!"~a & {full}"), ("sel", s!"{md} k, {md} a, {md} b", "(a & k) | (b & ~k)")] do
      o := o ++ s!"{fn} {md} mv_{n}_mdx{L}({args}) \{ return {body}; }\n"
    o := o ++ s!"{fn} int mv_any_mdx{L}({md} a) \{ return a != 0; }\n"
    o := o ++ s!"{fn} {md} mv_true_mdx{L}(void) \{ return {full}; }\n"
    o := o ++ s!"{fn} {md} mv_zero_mdx{L}(void) \{ return 0; }\n"
    o := o ++ s!"{fn} {m} mv_narrow_mdx{L}({md} a) \{ return a; }\n"
    o := o ++ s!"{fn} {md} mv_widen_mx{L}({m} a) \{ return a; }\n"
    o := o ++ s!"{fn} void mv_store_mdx{L}(int32_t *p, {md} a) \{ mv_store_mx{L}(p, a); }\n"
    for e in [E.f64, E.u64] do
      o := o ++ s!"{fn} {vt e L} mv_seld_{e.n}x{L}({md} k, {vt e L} a, {vt e L} b) \{ return mv_sel_{e.n}x{L}(k, a, b); }\n"
  else
    o := o ++ s!"{fn} {m} mv_ult_u32x{L}({vt .u32 L} a, {vt .u32 L} b) \{ {perReg m P32 fun j => s!"mr_ult_u32_{R32}({reg P32 j "a"}, {reg P32 j "b"})"} }\n"
    o := o ++ s!"{fn} {m} mv_eq_u32x{L}({vt .u32 L} a, {vt .u32 L} b) \{ {perReg m P32 fun j => s!"mr_eq_u32_{R32}({reg P32 j "a"}, {reg P32 j "b"})"} }\n"
    o := o ++ s!"{fn} {m} mv_lt_f32x{L}({vt .f32 L} a, {vt .f32 L} b) \{ {perReg m P32 fun j => s!"mr_lt_f32_{R32}({reg P32 j "a"}, {reg P32 j "b"})"} }\n"
    -- a comparison of 64-bit lanes gives a mask of 64-bit lanes (`mv_mdxL`, the layout of
    -- `mv_u64xL`), which blends of 64-bit lanes use as it is
    let u64t := vt .u64 L
    o := o ++ s!"typedef {u64t} {md};\n"
    o := o ++ s!"{fn} {md} mv_ult_u64x{L}({u64t} a, {u64t} b) \{ {perReg md P64 fun j => s!"mr_ult_u64_{R64}({reg P64 j "a"}, {reg P64 j "b"})"} }\n"
    o := o ++ s!"{fn} {md} mv_eq_u64x{L}({u64t} a, {u64t} b) \{ {perReg md P64 fun j => s!"mr_eq_u64_{R64}({reg P64 j "a"}, {reg P64 j "b"})"} }\n"
    o := o ++ s!"{fn} {md} mv_lt_f64x{L}({vt .f64 L} a, {vt .f64 L} b) \{ {perReg md P64 fun j => s!"mr_lt_f64_{R64}({reg P64 j "a"}, {reg P64 j "b"})"} }\n"
    o := o ++ s!"{fn} {m} mv_narrow_mdx{L}({md} a) \{ {gather32 m "" fun j => s!"mr_trunc_{R64}({reg P64 j "a"})"} }\n"
    o := o ++ s!"{fn} {md} mv_widen_mx{L}({m} a) \{ {perReg md P64 fun j => s!"mr_sext_{R64}({lanes32 j "a"})"} }\n"
    o := o ++ s!"{fn} {md} mv_and_mdx{L}({md} a, {md} b) \{ return mv_and_u64x{L}(a, b); }\n"
    o := o ++ s!"{fn} {md} mv_andn_mdx{L}({md} a, {md} b) \{ {perReg md P64 fun j => s!"mr_andn_u64_{R64}({reg P64 j "a"}, {reg P64 j "b"})"} }\n"
    o := o ++ s!"{fn} {md} mv_not_mdx{L}({md} a) \{ return mv_xor_u64x{L}(a, ({md})MV_K_u64x{L}(~(uint64_t)0)); }\n"
    o := o ++ s!"{fn} {md} mv_true_mdx{L}(void) \{ return ({md})MV_K_u64x{L}(~(uint64_t)0); }\n"
    o := o ++ s!"{fn} {md} mv_zero_mdx{L}(void) \{ return ({md})MV_K_u64x{L}(0); }\n"
    for e in [E.f64, E.u64] do
      let (R, P) := rep isa e L
      o := o ++ s!"{fn} {vt e L} mv_seld_{e.n}x{L}({md} k, {vt e L} a, {vt e L} b) \{ {perReg (vt e L) P fun j => s!"mr_sel_{e.n}_{R}({reg P j "k"}, {reg P j "a"}, {reg P j "b"})"} }\n"
    o := o ++ s!"{fn} {md} mv_sel_mdx{L}({md} k, {md} a, {md} b) \{ return mv_seld_u64x{L}(k, a, b); }\n"
    let anyd := if P64 = 1 then s!"return mr_any_{R64}(({rt .u32 R64})a);"
      else
        if !isa.x86 then
          s!"return mr_any_{R64}({ormTree R64 ((List.range P64).map fun j => s!"({rt .u32 R64})a.p[{j}]")});"
        else
          let ors := (List.range (P64 - 1)).foldl (fun acc j => s!"mr_or_u64_{R64}({acc}, a.p[{j + 1}])") "a.p[0]"
          s!"return mr_any_{R64}(({rt .u32 R64}){ors});"
    o := o ++ s!"{fn} int mv_any_mdx{L}({md} a) \{ {anyd} }\n"
    for e in es do
      let (R, P) := rep isa e L
      let t := vt e L
      if e.sz = 4 then
        o := o ++ s!"{fn} {t} mv_sel_{e.n}x{L}({m} k, {t} a, {t} b) \{ {perReg t P fun j => s!"mr_sel_{e.n}_{R}({reg P j "k"}, {reg P j "a"}, {reg P j "b"})"} }\n"
      else
        o := o ++ s!"{fn} {t} mv_sel_{e.n}x{L}({m} k, {t} a, {t} b) \{ {perReg t P fun j => s!"mr_sel_{e.n}_{R}(mr_sext_{R}({lanes32 j "k"}), {reg P j "a"}, {reg P j "b"})"} }\n"
    let u := vt .u32 L
    o := o ++ s!"{fn} {m} mv_and_mx{L}({m} a, {m} b) \{ return mv_and_u32x{L}(a, b); }\n"
    o := o ++ s!"{fn} {m} mv_andn_mx{L}({m} a, {m} b) \{ {perReg u P32 fun j => s!"mr_andn_u32_{R32}({reg P32 j "a"}, {reg P32 j "b"})"} }\n"
    o := o ++ s!"{fn} {m} mv_not_mx{L}({m} a) \{ {perReg u P32 fun j => s!"mr_not_u32_{R32}({reg P32 j "a"})"} }\n"
    o := o ++ s!"{fn} {m} mv_true_mx{L}(void) \{ return ({m})MV_K_u32x{L}(0xffffffffu); }\n"
    o := o ++ s!"{fn} {m} mv_zero_mx{L}(void) \{ return ({m})MV_K_u32x{L}(0); }\n"
    o := o ++ s!"{fn} {m} mv_sel_mx{L}({m} k, {m} a, {m} b) \{ return mv_sel_u32x{L}(k, a, b); }\n"
    -- the lanes beyond L of a padded register are not tested
    let n32 := R32 / 4
    let any := if n32 > L then
        let ms := "{" ++ ", ".intercalate ((List.range n32).map fun k => if k < L then "0xffffffffu" else "0") ++ "}"
        s!"return mr_any_{R32}(mr_and_u32_{R32}(a, ({rt .u32 R32}){ms}));"
      else if P32 = 1 then s!"return mr_any_{R32}(a);"
      else
        if !isa.x86 then
          s!"return mr_any_{R32}({ormTree R32 ((List.range P32).map fun j => s!"a.p[{j}]")});"
        else
          let ors := (List.range (P32 - 1)).foldl (fun acc j => s!"mr_or_u32_{R32}({acc}, a.p[{j + 1}])") "a.p[0]"
          s!"return mr_any_{R32}({ors});"
    o := o ++ s!"{fn} int mv_any_mx{L}({m} a) \{ {any} }\n"
    o := o ++ s!"{fn} void mv_store_mx{L}(int32_t *p, {m} a) \{ mv_store_u32x{L}(p, a); }\n"
    o := o ++ s!"{fn} {m} mv_load_mx{L}(const int32_t *p) \{ return mv_load_u32x{L}(p); }\n"
    o := o ++ s!"{fn} void mv_store_mdx{L}(int32_t *p, {md} a) \{ mv_store_mx{L}(p, mv_narrow_mdx{L}(a)); }\n"
  -- the public types (a public function on vectors wider than the registers exists only where the
  -- calling convention does not depend on the registers, and takes them through memory anyway)
  for e in [E.f32, E.f64] do
    let (R, P) := rep isa e L
    let t := vt e L
    if P = 1 ∧ R = e.sz * L then
      o := o ++ s!"{fn} {t} mv_in_{e.n}x{L}(mathri_{e.n}x{L} a) \{ return ({t})a; }\n"
      o := o ++ s!"{fn} mathri_{e.n}x{L} mv_out_{e.n}x{L}({t} a) \{ return (mathri_{e.n}x{L})a; }\n"
    else
      o := o ++ s!"{fn} {t} mv_in_{e.n}x{L}(mathri_{e.n}x{L} a) \{ {t} r; mathri_memcpy(&r, &a, sizeof r); return r; }\n"
      o := o ++ s!"{fn} mathri_{e.n}x{L} mv_out_{e.n}x{L}({t} a) \{ mathri_{e.n}x{L} r; mathri_memcpy(&r, &a, sizeof r); return r; }\n"
  -- the integer argument of `pown`, as words
  let t := vt E.u64 L
  o := o ++ s!"{fn} {t} mv_in_i64x{L}(mathri_i64x{L} a) \{ {t} r; mathri_memset(&r, 0, sizeof r); mathri_memcpy(&r, &a, sizeof a); return r; }\n"
  return o

/-- The whole layer of an ISA: register types, register-level operations, then every lane count. -/
def layer (isa : Isa) : String := Id.run do
  let mut o := ""
  for e in es do
    for R in regs isa e do
      o := o ++ s!"typedef {e.c} {rt e R} MATHRI_VECTOR_SIZE({R});\n"
  for R in [8, 16, 32, 64] do
    if isa.minR ≤ R ∧ R ≤ isa.W then
      o := o ++ (if isa.x86 then x86Regs isa R else neonRegs isa R)
  for L in [2, 4, 8, 16] do
    o := o ++ typeLevel isa L
  return o

end Mathri.Emit.Vec.Layer
