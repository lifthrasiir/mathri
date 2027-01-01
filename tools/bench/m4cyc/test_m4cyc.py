"""python -m unittest test_m4cyc   (needs zig for the Build tests)"""
import math, shutil, tempfile, unittest
from pathlib import Path

import m4cyc
from m4cyc import Core, Insn, classify, estimate, simulate

HERE = Path(__file__).parent
POLY = HERE / 'examples' / 'poly.c'

# instructions that read their destination, and some that do not
MODIFY = '''
    bic v0.2s, #0x40, lsl #24 | orr v0.2s, #0x40, lsl #24 | bic v0.4h, #1 | orr v0.4s, #1 |
    bsl v0.16b, v1.16b, v2.16b | bit v0.16b, v1.16b, v2.16b | bif v0.16b, v1.16b, v2.16b | mov v0.d[1], v1.d[0] |
    mov v0.s[0], v1.s[2] | mov v0.d[1], x1 | mov v0.s[1], w1 | movk x0, #5, lsl #16 | movk w0, #5 |
    fmla v0.2d, v1.2d, v2.2d | fmls v0.2d, v1.2d, v2.2d | fmla v0.2d, v1.2d, v2.d[0] | fmls v0.4s, v1.4s, v2.s[1] |
    fmla d0, d1, v2.d[1] | mla v0.4s, v1.4s, v2.4s | mls v0.4s, v1.4s, v2.4s | tbx v0.16b, {v1.16b}, v2.16b |
    sri v0.2d, v1.2d, #3 | sli v0.2d, v1.2d, #3 | sri d0, d1, #3 | sli d0, d1, #3 | xtn2 v0.4s, v1.2d |
    fcvtn2 v0.4s, v1.2d | sqxtn2 v0.4s, v1.2d | shrn2 v0.4s, v1.2d, #3 | fcvtxn2 v0.4s, v1.2d | bfi x0, x1, #3, #4 |
    bfxil x0, x1, #3, #4 | bfi w0, w1, #3, #4 | umlal v0.2d, v1.2s, v2.2s | umlal2 v0.2d, v1.4s, v2.4s |
    smlsl v0.2d, v1.2s, v2.2s | usra v0.2d, v1.2d, #3 | ssra v0.2d, v1.2d, #3 | usra d0, d1, #3 |
    ld1 {v0.d}[1], [x1] | uadalp v0.2d, v1.4s | suqadd v0.2d, v1.2d | ins v3.d[0], v1.d[0]'''
OVERWRITE = '''
    bic v0.16b, v1.16b, v2.16b | orr v0.16b, v1.16b, v2.16b | bic x0, x1, x2 | movz x0, #5 | movi v0.2d, #0 |
    fmadd d0, d1, d2, d3 | fmul v0.2d, v1.2d, v2.d[0] | mov v0.16b, v1.16b | dup v0.2d, v1.d[0] | mov d0, v1.d[1] |
    xtn v0.2s, v1.2d | tbl v0.16b, {v1.16b}, v2.16b | shrn v0.2s, v1.2d, #3 | fcvtn v0.2s, v1.2d |
    ushr v0.2d, v1.2d, #3 | mvn w0, w1 | fneg d0, d1 | ubfx x0, x1, #3, #4 | csel x0, x1, x2, eq |
    fcsel d0, d1, d2, eq | ldr d0, [x1] | umull v0.2d, v1.2s, v2.2s | fmov v0.2d, #1.0 | fmov d0, x1'''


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

    def test_which_instructions_read_their_destination(self):
        table = [(i.strip(), rmw) for t, rmw in ((MODIFY, True), (OVERWRITE, False)) for i in t.split('|')]
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 'table.c'
            src.write_text('double f(double x) { return x; }\n__attribute__((naked, used)) void table(void) { __asm__('
                           + ''.join(f'"{i}\\n"' for i, _ in table) + '"ret"); }\n')
            emu = m4cyc.Emulator(m4cyc.build([src], m4cyc.Signature.parse('double f(double)'), d))
            for k, (text, rmw) in enumerate(table):
                with self.subTest(text):
                    i = emu.decode(emu.symbols['table'] + 4 * k)
                    self.assertEqual(len(i.writes), 1)
                    self.assertEqual(i.writes[0] in i.reads, rmw)

    def test_warnings(self):
        self.assertTrue(estimate([POLY], 'double branchy(double, double)', ['-2:-1', '0:1']).warnings)
        self.assertTrue(estimate([POLY], 'horner', ['1e40']).warnings)

    def test_errors(self):
        for src, f, r in (('nope.c', 'horner', '0:1'), (POLY, 'nope', '0:1'), (POLY, 'char *f(int)', '0:1'),
                          (POLY, 'horner', 'x:y'), (POLY, 'uint64_t mix(uint64_t)', '-1:1')):
            with self.assertRaises(m4cyc.Error, msg=(src, f, r)): estimate([src], f, [r])


if __name__ == '__main__': unittest.main()
