#!/usr/bin/env python3
"""Write `Mathri/Sin/F64/FnIR.lean`: the binary64 `sin` family as MathriIR programs.

Each program is written here with named `let`s in Python expression syntax and printed as a typed
de Bruijn term. The `let` structure follows the Lean model (`Mathri.Sin.F64.Fn`, `Mathri.Sin.F64.CW`, `PH`,
`PHF`, and the kernels `Kernel`, `P2.Kernel`, `P9.Kernel`, `P26.Kernel`, `P29.KernelF32`) step by step, so that each eval
lemma is `simp only [Exp.evalP, Env.get]` and `rfl`. Nothing here is trusted: the eval lemmas are
checked by Lean.

    tools/gen_d1ir.py            # writes Mathri/Sin/F64/FnIR.lean
"""
import ast
import os
from leanmod import as_module

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, 'Mathri', 'Sin', 'F64', 'FnIR.lean')


class Prog:
    """A sequence of `let`s over a context (head first) ending in an expression."""

    def __init__(self, ctx):
        self.ctx = list(ctx)  # names, innermost first
        self.lets = []

    def let(self, name, src):
        self.lets.append((name, src))

    def emit(self, final, indent='  '):
        ctx = list(self.ctx)
        out = []
        for k, (name, src) in enumerate(self.lets):
            out.append(f'{indent}{"(" if k else ""}.let_ ({expr(src, ctx)})')
            ctx.insert(0, name)
        body = expr(final, ctx)
        return '\n'.join(out) + f'\n{indent}  ({body})' + ')' * max(len(self.lets) - 1, 0)


def var(i):
    return f'v# {i}'


UNARY = {'neg64': '.neg64', 'bits64': '.bits64', 'ofBits64': '.ofBits64', 'cvt64': '.cvt64',
         'trunc': '.trunc', 'zext': '.zext', 'rnd': '.rnd', 'ext': '.ext'}
BINARY = {'add64': '.add64', 'sub64': '.sub64', 'mul64': '.mul64', 'div64': '.div64', 'iadd': '.iadd', 'isub': '.isub',
          'imul': '.imul', 'and_': '.and', 'or_': '.or', 'xor': '.xor', 'ult': '.ult', 'mul32': '.mul'}


def expr(src, ctx):
    return emit_node(ast.parse(src, mode='eval').body, ctx)


def emit_node(n, ctx):
    if isinstance(n, ast.Name):
        if n.id not in ctx:
            raise KeyError(n.id)
        return var(ctx.index(n.id))
    assert isinstance(n, ast.Call), ast.dump(n)
    f = n.func.id
    a = n.args
    if f in UNARY:
        return f'{UNARY[f]} ({emit_node(a[0], ctx)})'
    if f in BINARY:
        return f'{BINARY[f]} ({emit_node(a[0], ctx)}) ({emit_node(a[1], ctx)})'
    if f in ('fma64', 'fma32'):
        op = '.fma64' if f == 'fma64' else '.fma'
        return f'{op} ({emit_node(a[0], ctx)}) ({emit_node(a[1], ctx)}) ({emit_node(a[2], ctx)})'
    if f == 'dk':  # Dekker's product `ab - p` (`Mathri.F64.dkPCall`)
        return f'dkPCall ({emit_node(a[0], ctx)}) ({emit_node(a[1], ctx)}) ({emit_node(a[2], ctx)})'
    if f == 'retry':  # the second kernel without FMA (`Mathri.NoFma.nfRetryCall`)
        return 'nfRetryCall ws ' + ' '.join(f'({emit_node(x, ctx)})' for x in a)
    if f in ('shl', 'shr'):
        return f'.{f} ({emit_node(a[0], ctx)}) {a[1].value}'
    if f == 'ite':
        return f'.ite ({emit_node(a[0], ctx)}) ({emit_node(a[1], ctx)}) ({emit_node(a[2], ctx)})'
    if f == 'f64':  # a Lean name of a binary64 word
        return f'.f64 {a[0].id}'
    if f == 'f32':  # a Lean name of a binary32 word
        return f'.f32 {a[0].id}'
    if f == 'w64':
        return f'.word ({a[0].value if isinstance(a[0].value, str) else hex(a[0].value)}#64)'
    if f == 'w32':
        return f'.word ({hex(a[0].value) if a[0].value > 9 else a[0].value}#32)'
    if f == 'table':
        return f'.table {a[0].id} ({emit_node(a[1], ctx)})'
    if f == 'pair':  # a tuple of two components
        return f'.tcons ({emit_node(a[0], ctx)}) (.tcons ({emit_node(a[1], ctx)}) .tnil)'
    if f == 'lean':  # a Lean expression in the current context
        return a[0].value
    raise ValueError(f)


def table_loads(prog, comps):
    """The table words of entry `i`: those of sh, sl, ch, cl named in `comps`."""
    prog.let('i4', 'shl(i, 2)')
    for c, name in enumerate(('sh', 'sl', 'ch', 'cl')):
        if name in comps.split():
            idx = 'i4' if c == 0 else f'iadd(i4, w32({c}))'
            prog.let(name, f'ofBits64(table(ws, {idx}))')


def polys(prog, deg7=True):
    prog.let('z', 'mul64(rh, rh)')
    if deg7:
        prog.let('ps', 'mul64(mul64(rh, z), fma64(z, fma64(z, f64(wS3), f64(wS2)), f64(wS1)))')
        prog.let('pc', 'mul64(z, fma64(z, fma64(z, f64(wC3), f64(wC2)), f64(wNH)))')
    else:
        prog.let('ps', 'mul64(mul64(rh, z), fma64(z, f64(wS2), f64(wS1)))')
        prog.let('pc', 'mul64(z, fma64(z, f64(wC2), f64(wNH)))')


# The kernels, in the context [rl, rh, i, ...]. p = 0: `d1Ker`.
KER0 = Prog(['rl', 'rh', 'i'])
table_loads(KER0, 'sh sl ch cl')
polys(KER0)
KER0.let('p', 'mul64(ch, rh)')
KER0.let('pe', 'fma64(ch, rh, neg64(p))')
KER0.let('s0', 'add64(sh, p)')
KER0.let('se', 'add64(sub64(sh, s0), p)')
KER0_FINAL = 'add64(s0, fma64(ch, add64(rl, ps), fma64(sh, pc, add64(add64(sl, se), fma64(cl, rh, pe)))))'

# p = 2: `d2Ker`
KER2 = Prog(['rl', 'rh', 'i'])
table_loads(KER2, 'sh sl ch cl')
polys(KER2)
KER2_FINAL = 'add64(sh, fma64(ch, rh, fma64(ch, add64(rl, ps), fma64(cl, rh, fma64(sh, pc, sl)))))'

# p = 9: `d3Ker`
KER3 = Prog(['rl', 'rh', 'i'])
table_loads(KER3, 'sh ch')
polys(KER3, deg7=False)
KER3_FINAL = 'add64(sh, fma64(ch, rh, fma64(sh, pc, mul64(ch, add64(rl, ps)))))'

# p = 26: `d5Ker`, degree 2/3 from q = rh + rl
KER5 = Prog(['rl', 'rh', 'i'])
table_loads(KER5, 'sh ch')
KER5.let('q', 'add64(rh, rl)')
KER5.let('z', 'mul64(q, q)')
KER5_FINAL = 'fma64(sh, fma64(z, f64(wNH), f64(wONE)), mul64(ch, fma64(mul64(q, z), f64(wS1), q)))'

# p = 29, the work version: `d4Ker`, the corrections in binary32
KER4 = Prog(['rl', 'rh', 'i'])
table_loads(KER4, 'sh ch')
KER4.let('rf', 'rnd(rh)')
KER4.let('z', 'mul32(rf, rf)')
KER4.let('ps', 'mul32(mul32(rf, z), f32(wS1f))')
KER4.let('pc', 'mul32(z, f32(wMHf))')
KER4.let('c', 'fma32(rnd(sh), pc, mul32(rnd(ch), ps))')
KER4_FINAL = 'add64(sh, fma64(ch, rh, fma64(ch, rl, ext(c))))'

KERNELS = [  # (IR name, model kernel, unfold list, program, final expression, doc)
    ('d1KerIR', 'd1Ker', 'd1Ker, d1KS', KER0, KER0_FINAL, 'The faithful kernel (`p = 0`).'),
    ('d2KerIR', 'd2Ker', 'd2Ker, d2KS', KER2, KER2_FINAL, 'The kernel within 4 ulps (`p = 2`).'),
    ('d3KerIR', 'd3Ker', 'd3Ker, d3KS', KER3, KER3_FINAL, 'The kernel within `2^9` ulps (`p = 9`).'),
    ('d5KerIR', 'd5Ker', 'd5Ker, d5KS, d5KQ', KER5, KER5_FINAL,
     'The kernel within `2^26` ulps (`p = 26`), for the short reduction.'),
    ('d4KerIR', 'd4Ker', 'd4Ker, d4KS, rndF, extF', KER4, KER4_FINAL,
     'The kernel within `2^29` ulps (`p = 29`), the corrections in binary32.'),
]

# Cody–Waite, in the context [ax, ux, x]
CW = Prog(['ax', 'ux', 'x'])
CW.let('kf0', 'fma64(x, f64(wMK), f64(wC))')
CW.let('kf', 'sub64(kf0, f64(wC))')
CW.let('r1', 'fma64(kf, f64(wNP1), x)')
CW.let('w', 'mul64(kf, f64(wP2))')
CW.let('we', 'fma64(kf, f64(wP2), neg64(w))')
CW.let('i', 'trunc(bits64(kf0))')
CW.let('rh', 'sub64(r1, w)')
CW.let('rl', 'sub64(sub64(sub64(r1, rh), w), fma64(kf, f64(wP3), we))')

# the short Cody–Waite: `rl = -RN(k·P3 + we)`
CW5 = Prog(['ax', 'ux', 'x'])
CW5.lets = CW.lets[:-1] + [('rl', 'neg64(fma64(kf, f64(wP3), we))')]

# Payne–Hanek, in the context [ax, ux, x]
PH = Prog(['ax', 'ux', 'x'])
PH.let('sft', 'isub(w64(2046), shr(ax, 52))')
PH.let('q', 'trunc(shr(sft, 5))')
PH.let('pw', 'table(d1PW, trunc(and_(sft, w64(31))))')
PH.let('D0', 'imul(table(d1PB, q), pw)')
for j in range(1, 7):
    PH.let(f'D{j}', f'imul(table(d1PB, iadd(q, w32({j}))), pw)')
for j in range(6):
    PH.let(f'w{j}', f'iadd(shr(D{j}, 32), and_(D{j+1}, w64(0xffffffff)))')
PH.let('m', 'iadd(and_(ax, w64(0xfffffffffffff)), w64(0x10000000000000))')
PH.let('mh', 'shr(m, 32)')
PH.let('ml', 'and_(m, w64(0xffffffff))')
PH.let('t0', 'imul(ml, w0)')
for j in range(1, 6):
    PH.let(f't{j}', f'iadd(imul(ml, w{j}), shr(t{j-1}, 32))')
PH.let('u0', 'imul(mh, w0)')
for j in range(1, 5):
    PH.let(f'u{j}', f'iadd(imul(mh, w{j}), shr(u{j-1}, 32))')
PH.let('c1', 'iadd(and_(t1, w64(0xffffffff)), and_(u0, w64(0xffffffff)))')
for j in range(2, 6):
    PH.let(f'c{j}', f'iadd(iadd(and_(t{j}, w64(0xffffffff)), and_(u{j-1}, w64(0xffffffff))), shr(c{j-1}, 32))')
PH.let('P0', 'iadd(and_(t0, w64(0xffffffff)), shl(and_(c1, w64(0xffffffff)), 32))')
PH.let('P1', 'iadd(and_(c2, w64(0xffffffff)), shl(and_(c3, w64(0xffffffff)), 32))')
PH.let('P2', 'iadd(and_(c4, w64(0xffffffff)), shl(c5, 32))')
PH.let('G2', 'iadd(P2, w64(0x80000000000000))')
PH.let('n2', 'shr(shl(G2, 8), 11)')
PH.let('n1', 'iadd(shl(and_(G2, w64(7)), 49), shr(P1, 15))')
PH.let('n0', 'iadd(shl(and_(P1, w64(0x7fff)), 37), shr(P0, 27))')
PH.let('v2', 'fma64(cvt64(n2), f64(wT53), f64(wNH))')
PH.let('v1', 'mul64(cvt64(n1), f64(wT105))')
PH.let('v0', 'mul64(cvt64(n0), f64(wT157))')
PH.let('sv', 'add64(v2, v1)')
PH.let('lo', 'add64(add64(sub64(v2, sv), v1), v0)')
PH.let('i', 'trunc(shr(G2, 56))')
PH.let('rh', 'mul64(sv, f64(wPCH))')
PH.let('rl', 'add64(fma64(sv, f64(wPCH), neg64(rh)), fma64(sv, f64(wP2), mul64(lo, f64(wPCH))))')
PH.let('y', 'lean("kerIR")')

KTY = '{Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64'
KER_T = 'BitVec 32 → Binary64 → Binary64 → Binary64'
POOL = '(fun w => ExecFloat.Binary.ofNatBits w)'

HEADER = """/-
Generated by `tools/gen_d1ir.py`. Do not edit: rerun the script.

The binary64 `sin` family as MathriIR programs: the reductions and the dispatch (`d1IR`), generic in
a Cody–Waite program and a kernel program, the two Cody–Waite programs (`d1CWF`, `d1CWF5`) and the
kernels. Each part follows its Lean model `let` by `let`, and the eval lemmas say so.
-/
import Mathri.Sin.F64.P29.KernelF32
import Mathri.Sin.F64.P2.Kernel

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- A kernel program means the kernel `ker`, under the run's constant pool. -/
def D1KerIR (kerIR : KTY) (ker : KER_T) : Prop :=
  ∀ {Γ : List Ty} (i : BitVec 32) (rh rl : Binary64) (ρ : Env Γ),
    (kerIR (Γ := Γ)).evalP POOL (.cons rl (.cons rh (.cons i ρ))) = ker i rh rl

/-- A kernel program as a call of the C function `name` on `i, rh, rl`: the same kernel, printed
once however many reductions run it. -/
def kerCall (name : String) (kerIR : KTY) : KTY := fun {_} =>
  .call (ps := [.u32, .f64, .f64]) name .hot (kerIR (Γ := []))
    (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem kerCall_eval {kerIR : KTY} {ker : KER_T} (name : String) (h : D1KerIR kerIR ker) :
    D1KerIR (kerCall name kerIR) ker := by
  intro Γ i rh rl ρ
  simp only [kerCall, Exp.evalP, Env.get, Env.pushT]
  exact h i rh rl .nil
"""

KERNEL = """
/-- DOC In the context `[rl, rh, i, …]`. -/
def NAME (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
BODY

theorem NAME_eval (ws : List (BitVec 64)) : D1KerIR (NAME ws) (MODEL ws) := by
  intro Γ i rh rl ρ
  simp only [NAME, Exp.evalP, Env.get, UNFOLD]
"""

REST = """
/-- A Cody–Waite program, with its kernel, means the reduction `cw` and then `ker`, in the context
`[ax, ux, x]`. -/
def D1CWIR (cwIR : Exp [.u64, .u64, .f64] .f64) (cw : Binary64 → Binary64 × Binary64 × Binary64)
    (ker : KER_T) : Prop :=
  ∀ (ax ux : BitVec 64) (x : Binary64), cwIR.evalP POOL (.cons ax (.cons ux (.cons x .nil))) =
    ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32) (cw x).2.1 (cw x).2.2

/-- Cody–Waite (`d1CWF`), then the kernel, in the context `[ax, ux, x]`. -/
def d1CWIR (kerIR : KTY) : Exp [.u64, .u64, .f64] .f64 :=
CWBODY

theorem d1CWIR_eval {kerIR : KTY} {ker : KER_T} (hk : D1KerIR kerIR ker) :
    D1CWIR (d1CWIR kerIR) d1CWF ker := by
  intro ax ux x
  simp only [d1CWIR, Exp.evalP, Env.get]
  rw [hk]
  rfl

/-- The short Cody–Waite (`d1CWF5`), then the kernel, in the context `[ax, ux, x]`. -/
def d1CW5IR (kerIR : KTY) : Exp [.u64, .u64, .f64] .f64 :=
CW5BODY

theorem d1CW5IR_eval {kerIR : KTY} {ker : KER_T} (hk : D1KerIR kerIR ker) :
    D1CWIR (d1CW5IR kerIR) d1CWF5 ker := by
  intro ax ux x
  simp only [d1CW5IR, Exp.evalP, Env.get]
  rw [hk]
  rfl

/-- Payne–Hanek, then the kernel and the sign, in the context `[ax, ux, x]` with
`ax = ux & 0x7fff…`, `ux = bits(x)`. -/
def d1PHIR (kerIR : KTY) : Exp [.u64, .u64, .f64] .f64 :=
PHBODY

set_option maxRecDepth 100000 in
theorem d1PHIR_eval {kerIR : KTY} {ker : KER_T} (hk : D1KerIR kerIR ker) (x : Binary64) :
    (d1PHIR kerIR).evalP POOL
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2
      else -ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2 := by
  simp only [d1PHIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hk]
  rfl

/-- The whole program, for a Cody–Waite program (with its kernel) and a kernel program. -/
def d1IR (cwIR : Exp [.u64, .u64, .f64] .f64) (kerIR : KTY) : Exp [.f64] .f64 :=
TOPBODY

/-- The function of a Cody–Waite program and a kernel program. -/
def d1Fn (name : String) (cwIR : Exp [.u64, .u64, .f64] .f64) (kerIR : KTY) : Fn1D :=
  ⟨name, d1IR cwIR kerIR⟩

theorem d1Fn_run {cwIR : Exp [.u64, .u64, .f64] .f64} {kerIR : KTY}
    {cw : Binary64 → Binary64 × Binary64 × Binary64} {ker : KER_T} (hc : D1CWIR cwIR cw ker)
    (hk : D1KerIR kerIR ker) (name : String) (x : Binary64) :
    (d1Fn name cwIR kerIR).run x = d1SinG cw ker x := by
  unfold d1Fn Fn1D.run Exp.eval d1IR
  simp only [Exp.evalP, Env.get, d1PHIR_eval hk, decide_eq_true_eq]
  rw [hc]
  rfl

/-- **The program is a `sin` within `2^p` ulps** for a kernel within `2^p` ulps and a reduction as
precise as it asks. -/
theorem d1Fn_spec {cwIR : Exp [.u64, .u64, .f64] .f64} {kerIR : KTY}
    {cw : Binary64 → Binary64 × Binary64 × Binary64} {ker : KER_T} {p : ℤ} {ε : ℝ}
    (hc : D1CWIR cwIR cw ker) (hk : D1KerIR kerIR ker) (hcw : D1CWOK cw ε) (hok : D1KerOK ker p ε)
    (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) (name : String) : SinSpec64 (d1Fn name cwIR kerIR).run p := by
  have e : (d1Fn name cwIR kerIR).run = d1SinG cw ker := funext (d1Fn_run hc hk name)
  rw [e]; exact d1SinG_spec hcw hok hε hp

end Mathri.Sin
"""


def main():
    src = HEADER
    for name, model, unf, prog, final, doc in KERNELS:
        src += (KERNEL.replace('NAME', name).replace('MODEL', model).replace('UNFOLD', unf)
                .replace('DOC', doc).replace('BODY', prog.emit(final)))
    top = Prog(['x'])
    top.let('ux', 'bits64(x)')
    top.let('ax', 'and_(ux, w64(0x7fffffffffffffff))')
    whole = top.emit('ite(ult(ax, w64(0x7ff0000000000000)), ite(ult(ax, w64(0x3e50000000000000)), x, '
                     'ite(ult(ax, w64(0x41d0000000000000)), lean("cwIR"), lean("d1PHIR kerIR"))), '
                     'ofBits64(w64(0x7ff8000000000000)))')
    src += (REST.replace('CW5BODY', CW5.emit('lean("kerIR")')).replace('CWBODY', CW.emit('lean("kerIR")'))
            .replace('PHBODY', PH.emit('ite(ult(ux, w64(0x8000000000000000)), y, neg64(y))'))
            .replace('TOPBODY', whole))
    src = src.replace('KTY', KTY).replace('KER_T', KER_T).replace('POOL', POOL)
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(src))


if __name__ == '__main__':
    main()
