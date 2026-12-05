#!/usr/bin/env python3
"""Write `Mathri/Sin/D1IR.lean`: the faithful binary64 `sin` as a MathriIR program.

Each program is written here with named `let`s in Python expression syntax and printed as a typed
de Bruijn term. The `let` structure follows the Lean model (`Mathri.Sin.D1Inst`, `D1CW`, `D1PH`,
`D1PHF`) step by step, so that each eval lemma is `simp only [Exp.evalP, Env.get]` and `rfl`.
Nothing here is trusted: the eval lemmas are checked by Lean.

    tools/gen_d1ir.py            # writes Mathri/Sin/D1IR.lean
"""
import ast
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, 'Mathri', 'Sin', 'D1IR.lean')

M32 = '0xffffffff#64'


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
    s = '.zero'
    for _ in range(i):
        s = f'(.succ {s})'
    return f'.var {s}'


UNARY = {'neg64': '.neg64', 'bits64': '.bits64', 'ofBits64': '.ofBits64', 'cvt64': '.cvt64',
         'trunc': '.trunc', 'zext': '.zext'}
BINARY = {'add64': '.add64', 'sub64': '.sub64', 'mul64': '.mul64', 'iadd': '.iadd', 'isub': '.isub',
          'imul': '.imul', 'and_': '.and', 'or_': '.or', 'xor': '.xor', 'ult': '.ult'}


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
    if f == 'fma64':
        return f'.fma64 ({emit_node(a[0], ctx)}) ({emit_node(a[1], ctx)}) ({emit_node(a[2], ctx)})'
    if f in ('shl', 'shr'):
        return f'.{f} ({emit_node(a[0], ctx)}) {a[1].value}'
    if f == 'ite':
        return f'.ite ({emit_node(a[0], ctx)}) ({emit_node(a[1], ctx)}) ({emit_node(a[2], ctx)})'
    if f == 'f64':  # a Lean name of a word
        return f'.f64 {a[0].id}'
    if f == 'w64':
        return f'.word ({a[0].value if isinstance(a[0].value, str) else hex(a[0].value)}#64)'
    if f == 'w32':
        return f'.word ({hex(a[0].value) if a[0].value > 9 else a[0].value}#32)'
    if f == 'table':
        return f'.table {a[0].id} ({emit_node(a[1], ctx)})'
    if f == 'lean':  # a Lean expression in the current context
        return a[0].value
    raise ValueError(f)


def w64(v):
    return f'w64({hex(v)})'


# the kernel, in the context [rl, rh, i, ...]
KER = Prog(['rl', 'rh', 'i'])
KER.let('i4', 'shl(i, 2)')
KER.let('sh', 'ofBits64(table(ws, i4))')
KER.let('sl', 'ofBits64(table(ws, iadd(i4, w32(1))))')
KER.let('ch', 'ofBits64(table(ws, iadd(i4, w32(2))))')
KER.let('cl', 'ofBits64(table(ws, iadd(i4, w32(3))))')
KER.let('z', 'mul64(rh, rh)')
KER.let('ps', 'mul64(mul64(rh, z), fma64(z, fma64(z, f64(wS3), f64(wS2)), f64(wS1)))')
KER.let('pc', 'mul64(z, fma64(z, fma64(z, f64(wC3), f64(wC2)), f64(wNH)))')
KER.let('p', 'mul64(ch, rh)')
KER.let('pe', 'fma64(ch, rh, neg64(p))')
KER.let('s0', 'add64(sh, p)')
KER.let('se', 'add64(sub64(sh, s0), p)')
KER_FINAL = 'add64(s0, fma64(ch, add64(rl, ps), fma64(sh, pc, add64(add64(sl, se), fma64(cl, rh, pe)))))'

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
PH.let('y', 'lean("d1KerIR ws")')


def main():
    ker = KER.emit(KER_FINAL)
    cw = CW.emit('lean("d1KerIR ws")')
    ph = PH.emit('ite(ult(ux, w64(0x8000000000000000)), y, neg64(y))')
    top = Prog(['x'])
    top.let('ux', 'bits64(x)')
    top.let('ax', 'and_(ux, w64(0x7fffffffffffffff))')
    whole = top.emit('ite(ult(ax, w64(0x7ff0000000000000)), ite(ult(ax, w64(0x3e50000000000000)), x, '
                     'ite(ult(ax, w64(0x41d0000000000000)), lean("d1CWIR ws"), lean("d1PHIR ws"))), '
                     'ofBits64(w64(0x7ff8000000000000)))')
    src = f'''/-
The faithful binary64 `sin` as a MathriIR program. Generated by `tools/gen_d1ir.py`; each part
follows its Lean model `let` by `let`, and the eval lemmas say so.
-/
import Mathri.Sin.D1Inst

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The kernel, in the context `[rl, rh, i, …]`. -/
def d1KerIR {{Γ : List Ty}} (ws : List (BitVec 64)) : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
{ker}

theorem d1KerIR_eval {{Γ : List Ty}} (pool : Nat → Binary32) (ws : List (BitVec 64)) (i : BitVec 32)
    (rh rl : Binary64) (ρ : Env Γ) :
    (d1KerIR ws).evalP pool (.cons rl (.cons rh (.cons i ρ))) = d1Ker ws i rh rl := by
  simp only [d1KerIR, Exp.evalP, Env.get, d1Ker, d1KS]

/-- Cody–Waite, in the context `[ax, ux, x]`. -/
def d1CWIR (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
{cw}

theorem d1CWIR_eval (pool : Nat → Binary32) (ws : List (BitVec 64)) (ax ux : BitVec 64) (x : Binary64) :
    (d1CWIR ws).evalP pool (.cons ax (.cons ux (.cons x .nil))) =
      d1Ker ws ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d1CWF x).1)).setWidth 32)
        (d1CWF x).2.1 (d1CWF x).2.2 := by
  simp only [d1CWIR, Exp.evalP, Env.get, d1KerIR_eval]
  rfl

/-- Payne–Hanek, in the context `[ax, ux, x]` with `ax = ux & 0x7fff…`, `ux = bits(x)`. -/
def d1PHIR (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
{ph}

set_option maxRecDepth 100000 in
theorem d1PHIR_eval (pool : Nat → Binary32) (ws : List (BitVec 64)) (x : Binary64) :
    (d1PHIR ws).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        d1Ker ws (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2
      else -d1Ker ws (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2 := by
  simp only [d1PHIR, Exp.evalP, Env.get, d1KerIR_eval, decide_eq_true_eq]
  rfl

/-- The whole program. -/
def d1IR (ws : List (BitVec 64)) : Exp [.f64] .f64 :=
{whole}

/-- The function a table names. -/
def d1Fn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name, d1IR ws⟩

theorem d1Fn_run (ws : List (BitVec 64)) (name : String) (x : Binary64) :
    (d1Fn ws name).run x = d1SinF ws x := by
  unfold d1Fn Fn1D.run Exp.eval d1IR
  simp only [Exp.evalP, Env.get, d1CWIR_eval, d1PHIR_eval, decide_eq_true_eq]
  rfl

/-- **The program is a faithful `sin`** for every table that passes `D1Tab.ok`. -/
theorem d1Fn_spec {{T : D1Tab}} (hok : T.ok = true) (name : String) :
    SinSpec64 (d1Fn T.ws name).run 0 := by
  have e : (d1Fn T.ws name).run = d1SinF T.ws := funext (d1Fn_run T.ws name)
  rw [e]; exact d1SinF_spec hok

end Mathri.Sin
'''
    with open(OUT, 'w') as f:
        f.write(src)


if __name__ == '__main__':
    main()
