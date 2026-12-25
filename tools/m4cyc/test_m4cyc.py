"""python -m unittest test_m4cyc   (needs zig for the Build tests)"""
import math, shutil, tempfile, unittest
from pathlib import Path

import m4cyc
from m4cyc import Core, Insn, classify, estimate, simulate

HERE = Path(__file__).parent
POLY = HERE / 'examples' / 'poly.c'


def chain(m, n, dependent=True):
    kind, lat = classify(m, 'd0, d0, d1')
    return [Insn(4 * i, m, '', ('v0',) if dependent else (), ('v0',), kind, lat) for i in range(n)]


class Model(unittest.TestCase):
    def test_classify(self):
        for m, ops, want in (('fmadd', 'd0, d1, d2, d3', ('fp', 4)), ('fadd', 'd0, d0, d1', ('fp', 2)),
                             ('ldr', 'd0, [x0, #8]', ('ld', 5)), ('ldr', 'x0, [x0, #8]', ('ld', 4)),
                             ('fmov', 'x0, d0', ('fp', 5)), ('fmov', 'd0, x0', ('x2v', 5)),
                             ('fmov', 'd0, #1.0', ('fp', 2)), ('fdiv', 's0, s1, s2', ('div', 8)),
                             ('tbz', 'w0, #3, #0x100', ('br', 1)), ('tbl', 'v0.16b, {v1.16b}, v2.16b', ('fp', 2)),
                             ('ret', '', ('br', 1)), ('add', 'x0, x0, #1', ('alu', 1))):
            self.assertEqual(classify(m, ops), want, (m, ops))

    def test_dependent_chain_costs_latency(self):
        for m, lat in (('fadd', 2), ('fmul', 4), ('fdiv', 10), ('fsqrt', 13)):
            self.assertAlmostEqual(simulate(chain(m, 1000), {}).cycles / 800, lat, delta=.1, msg=m)

    def test_independent_work_costs_ports(self):
        self.assertAlmostEqual(simulate(chain('fadd', 1000, False), {}).cycles / 800, 1 / 4, delta=.02)
        self.assertAlmostEqual(simulate(chain('fadd', 1000, False), {}, Core(fp=2)).cycles / 800, 1 / 2, delta=.02)
        self.assertAlmostEqual(simulate(chain('fsqrt', 1000, False), {}).cycles / 800, 2, delta=.1)


@unittest.skipUnless(shutil.which('zig'), 'zig not found')
class Build(unittest.TestCase):
    def test_outputs_are_computed(self):
        r = estimate([POLY], 'double estrin(double)', ['0:0.1'], n=50)
        for x, y in zip(*r.inputs, r.outputs): self.assertAlmostEqual(y, math.exp(x), delta=1e-12)
        self.assertEqual(r.warnings, [])

    def test_estrin_beats_horner_on_latency(self):
        h, e = (estimate([POLY], f) for f in ('horner', 'estrin'))
        self.assertGreater(h.latency, 7 * 4)
        self.assertLess(e.latency, h.latency)

    def test_unpredictable_branch(self):
        f = 'double branchy(double, double)'
        self.assertGreater(estimate([POLY], f, ['0:1', '0:1']).mispredicts, .3)
        self.assertLess(estimate([POLY], f, ['0:1', '2:3']).mispredicts, .02)

    def test_types(self):
        r = estimate([POLY], 'uint64_t mix(uint64_t)', ['0:0xffffffffffffffff'], n=50)
        z = r.inputs[0][0]; M = 2 ** 64 - 1
        z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9 & M; z = (z ^ z >> 27) * 0x94d049bb133111eb & M
        self.assertEqual(r.outputs[0], z ^ z >> 31)
        self.assertGreater(r.latency, 2 * 3)
        self.assertGreater(estimate([POLY], 'float hornerf(float)').latency, 28)

    def test_mixed_types_errno_and_constants(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 'a b.c'
            src.write_text('#include <errno.h>\n#include <math.h>\n_Thread_local int t = 5;\n'
                           'int f(double x) { errno = 3; return (int)x + t++; }\n'
                           'double g(int n, double x) { return ldexp(x, n); }\n')
            r = estimate([src], 'int f(double)', ['2'], n=10)
            self.assertIsNone(r.latency)
            self.assertEqual(r.outputs, list(range(7, 17)))
            r = estimate([src], 'double g(int, double)', ['3', '1:2'], n=10, chain=1)
            self.assertEqual(r.outputs, [8 * x for x in r.inputs[1]])
            self.assertIsNotNone(r.latency)

    def test_warnings(self):
        self.assertTrue(estimate([POLY], 'double branchy(double, double)', ['-2:-1', '0:1']).warnings)
        self.assertTrue(estimate([POLY], 'horner', ['1e40']).warnings)

    def test_errors(self):
        for src, f, r in (('nope.c', 'horner', '0:1'), (POLY, 'nope', '0:1'), (POLY, 'char *f(int)', '0:1'),
                          (POLY, 'horner', 'x:y'), (POLY, 'uint64_t mix(uint64_t)', '-1:1')):
            with self.assertRaises(m4cyc.Error, msg=(src, f, r)): estimate([src], f, [r])


if __name__ == '__main__': unittest.main()
