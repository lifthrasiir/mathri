"""Straight-line binary64 kernels for generators: `Kernel` records operations, prints them as the `sl%` term of
`Mathri.IR.SL` and computes the bounds of `Mathri.IR.SL.absRun` for them, with FMA or without (`fma=False`: a product
and a sum, and Dekker's error of a product). Used by tools/gen/expint/gen_dilog64.py and tools/gen/erf/gen_fresnel64.py.
"""
import os
import sys
from fractions import Fraction as Q

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import erfrow as er  # noqa: E402

U = 2 ** 256


def av(m, l=0, e=0, p=0, g=1074):
    """Bounds from rationals: |X| <= m, |X| >= l, |x - X| <= e, rounded outwards."""
    return (-((-Q(m) * U) // 1), Q(l) * U // 1, -((-Q(e) * U) // 1), p, g)


class V:
    def __init__(self, k, name, b, neg=False):
        self.k, self.name, self.b, self.neg = k, name, b, neg

    def __neg__(self):
        return V(self.k, self.name, self.b, not self.neg)

    def __str__(self):
        return '-' + self.name if self.neg else self.name

    def __mul__(self, o):
        return self.k.op('*', self, o)

    def __add__(self, o):
        return self.k.op('+', self, o)

    def __sub__(self, o):
        return self.k.op('-', self, o)


class Kernel:
    """`bounds` are the input bounds, by name, in the order of the `sl%` list."""

    def __init__(self, bounds, fma=True, cfg=(U, 0)):
        self.fma, self.cfg, self.out, self.n = fma, cfg, [], 0
        self.args = list(bounds)
        self.v = {a: V(self, a, b) for a, b in bounds.items()}

    def c(self, w):
        """A constant, by its word."""
        return V(self, f'0x{w:016x}', er.cst(w))

    def new(self, name, text, b):
        if name is None:
            self.n += 1
            name = f't{self.n}'
        self.out.append(f'{name} := {text};')
        return V(self, name, b)

    def op(self, o, x, y, name=None):
        b = er.mul_x(x.b, y.b) if o == '*' else er.add_x(self.cfg[0], x.b, y.b)
        return self.new(name, f'{x} {o} {y}', er.rnd(self.cfg, b))

    def mul(self, name, x, y):
        return self.op('*', x, y, name)

    def add(self, name, x, y):
        return self.op('+', x, y, name)

    def sub(self, name, x, y):
        return self.op('-', x, y, name)

    def ma(self, name, x, y, z):
        """x*y + z."""
        if self.fma:
            return self.new(name, f'fma({x}, {y}, {z})',
                            er.rnd(self.cfg, er.add_x(self.cfg[0], er.mul_x(x.b, y.b), z.b)))
        return self.add(name, self.mul(f'm_{name}', x, y), z)

    def two(self, s, e, x, y):
        """Fast2Sum."""
        R, c = self.cfg[0], er.com(x.b, y.b)
        a, b = er.lower(R, c, x.b), er.lower(R, c, y.b)
        assert er.zero(x.b) or er.zero(y.b) or b[0] + b[2] + a[2] + 1 <= a[1], (s, e)
        t = er.add_x(R, x.b, y.b)
        eb, sb = er.split(t, er.rnd(self.cfg, t))
        self.out.append(f'({s}, {e}) := {x} + {y};')
        return V(self, s, sb), V(self, e, eb)

    def prod(self, p, e, x, y):
        """A product and its error."""
        t = er.mul_x(x.b, y.b)
        eb, pb = er.split(t, er.rnd(self.cfg, t))
        for a in (x.b, y.b):
            assert er.zero(a) or er.low(self.cfg, a) <= 484, (p, e)
        self.out.append(f'({p}, {e}) := {x} * {y};' if self.fma else f'({p}, {e}) := dk({x}, {y});')
        return V(self, p, pb), V(self, e, eb)

    def poly(self, pre, x, ws, pw=None):
        """Estrin's scheme for the coefficients `ws` (words, the constant term first); `pw` holds x^2, x^4, ..."""
        cs = [self.c(w) for w in ws]
        lev, y = 0, x
        while len(cs) > 1:
            if lev:
                y = pw[2 ** lev] if pw and 2 ** lev in pw else self.mul(f'{x.name}{2 ** lev}', y, y)
                if pw is not None:
                    pw[2 ** lev] = y
            nx = []
            for i in range(0, len(cs) - 1, 2):
                nx.append(self.ma(f'{pre}{"abcdefg"[lev]}{i // 2}', y, cs[i + 1], cs[i]))
            if len(cs) % 2:
                nx.append(cs[-1])
            cs, lev = nx, lev + 1
        return cs[0]

    def text(self):
        return 'sl% [' + ', '.join(reversed(self.args)) + '] {\n  ' + '\n  '.join(self.out) + ' }'
