"""python -m unittest test_zen5cyc   (needs zig for the Build tests)"""
import math, random, shutil, struct, tempfile, unittest
from pathlib import Path

import zen5cyc
from x86emu import Insn
from zen5cyc import ALU, CLASSES, Core, Emulator, Predictor, estimate, m4cyc, simulate

POLY = Path(zen5cyc.__file__).parent.parent / 'm4cyc' / 'examples' / 'poly.c'


def insn(i, cls, reads=(), writes=(), load=None, store=None, areads=(), cond=False):
    return Insn(4 * i, 4, cls, '', areads, reads, writes, cls, load, store, cond)


def per(insns, mem=None, core=None): return simulate(insns, mem or {}, core).cycles / (.8 * len(insns))


class Model(unittest.TestCase):
    def test_dependent_chain_costs_latency(self):
        for c in ('alu', 'imul', 'fadd', 'fmul', 'fma', 'divd'):
            self.assertAlmostEqual(per([insn(i, c, ('v0',), ('v0',)) for i in range(1000)]), CLASSES[c].latency, delta=.1, msg=c)

    def test_independent_work_costs_ports(self):
        for c, want in (('fma', 1 / 2), ('fadd', 1 / 2), ('alu', 1 / len(ALU)), ('mov', 1 / 8), ('divd', CLASSES['divd'].busy)):
            self.assertAlmostEqual(per([insn(i, c, (), ('v0',)) for i in range(2000)]), want, delta=.03 * max(1, want), msg=c)
        self.assertAlmostEqual(per([insn(i, 'mov') for i in range(2000)], core=Core(width=4)), 1 / 4, delta=.01)

    def test_store_forwarding(self):
        n = 1000; code = [insn(i, 'move', ('v0',), (), store='v', areads=('r7',)) if i % 2 == 0 else insn(i, 'move', (), ('v0',), load='v', areads=('r7',)) for i in range(n)]
        mem = {i: [(4096, i % 2 == 0, 8)] for i in range(n)}; same = per(code, mem)
        self.assertAlmostEqual(same, Core().fwd / 2, delta=.5)
        self.assertLess(per(code, {i: [(4096 + 8 * i, w, 8)] for i, [(_, w, _)] in mem.items()}), same)

    def test_assist(self):
        """Operations on subnormal numbers wait for all before them and hold up all after them, but close ones share the cost."""
        c = Core(); n = 4 * c.shared
        def cycles(sub): return simulate([insn(i, 'fmul', (), ('v0',))._replace(sub=i in sub) for i in range(n)], {}, warmup=0).cycles
        none, one, near, far = (cycles(s) for s in ((), (100,), (100, 101, 99 + c.shared), (100, 100 + c.shared)))
        self.assertGreater(one, none + c.assist)
        self.assertEqual(near, one)
        self.assertGreater(far, one + c.assist)

    def test_predictor(self):
        def misses(outcomes): p = Predictor(); return sum(p.wrong(0, t) for t in outcomes) / len(outcomes)
        rng = random.Random(1)
        self.assertLess(misses([True] * 1000), .01)
        self.assertLess(misses([i % 3 == 0 for i in range(1000)]), .05)
        self.assertGreater(misses([rng.random() < .5 for _ in range(1000)]), .4)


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

    def test_integers(self):
        r = estimate([POLY], 'uint64_t mix(uint64_t)', ['0:0xffffffffffffffff'], n=50)
        z = r.inputs[0][0]; M = 2 ** 64 - 1
        z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9 & M; z = (z ^ z >> 27) * 0x94d049bb133111eb & M
        self.assertEqual(r.outputs[0], z ^ z >> 31)

    def test_vectors(self):
        """Instructions of AVX-512 and BMI, against what they are defined to do."""
        source = '''#include <immintrin.h>
void f(const double*x,const double*t,double*o,long n){__m512d v=_mm512_loadu_pd(x);__m512i i=_mm512_and_si512(_mm512_cvttpd_epi64(v),_mm512_set1_epi64(7));
 _mm512_storeu_pd(o,_mm512_i64gather_pd(i,t,8));_mm512_storeu_pd(o+8,_mm512_mask_sqrt_pd(v,_mm512_cmp_pd_mask(v,_mm512_set1_pd(4),_CMP_GT_OQ),v));
 _mm512_storeu_pd(o+16,_mm512_fnmadd_pd(v,v,_mm512_set1_pd(1)));_mm512_storeu_pd(o+24,_mm512_permutexvar_pd(i,v));
 o[32]=(double)_bextr_u64((unsigned long long)n,5,9);o[33]=(double)_bzhi_u64((unsigned long long)n,11);}
double g(double x){return x;}'''
        x = [0.5, 1.25, 7.0, 3.5, 6.75, 2.0, 5.5, 4.0]; t = [10. + k for k in range(8)]; n = 0x123456789abcdef
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 'v.c'; src.write_text(source)
            emu = Emulator(m4cyc.build([src], m4cyc.Signature.parse('double g(double)'), d, cc=zen5cyc.CC, defaults=zen5cyc.CFLAGS))
        a, b = (emu.alloc(struct.pack('<8d', *v)) for v in (x, t)); o = emu.alloc(bytes(34 * 8))
        insns, mem = emu.trace('f', a, b, o, n); out = struct.unpack('<34d', emu.read(o, 34 * 8))
        self.assertTrue(any(i.cls == 'gather8' for i in insns))
        self.assertEqual(out[:8], tuple(t[int(v)] for v in x))
        self.assertEqual(out[8:16], tuple(math.sqrt(v) if v > 4 else v for v in x))
        self.assertEqual(out[16:24], tuple(1 - v * v for v in x))
        self.assertEqual(out[24:32], tuple(x[int(v)] for v in x))
        self.assertEqual(out[32:], (n >> 5 & 0x1ff, n & 0x7ff))
        self.assertGreater(simulate(insns, mem, warmup=0).cycles, 20)

    def test_subnormal(self):
        """Which executions count as operations on subnormal numbers."""
        source = '''#include <immintrin.h>
#define F(n,e) __attribute__((noinline)) void n(const double*a,const double*b,double*o){__m128d x=_mm_load_sd(a),y=_mm_load_sd(b);_mm_store_sd(o,e);}
F(mul,_mm_mul_sd(x,y)) F(add,_mm_add_sd(x,y)) F(quo,_mm_div_sd(x,y)) F(fma_,_mm_fmadd_sd(x,y,_mm_setzero_pd())) F(low,_mm_min_sd(x,y))
double g(double x){return x;}'''
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 's.c'; src.write_text(source)
            emu = Emulator(m4cyc.build([src], m4cyc.Signature.parse('double g(double)'), d, cc=zen5cyc.CC, defaults=zen5cyc.CFLAGS))
        for f, x, y, want in (('mul', 1e-200, 1e-200, True), ('mul', 1e-200, 1e-110, True), ('mul', 1e-310, 1e10, True), ('mul', 1e-200, 0., False),
                              ('mul', 0., 1e-200, False), ('mul', 1e-100, 1e-100, False), ('add', 1e-310, 1., True), ('add', 1., -1., False),
                              ('quo', 1e-200, 1e200, True), ('quo', 1., math.inf, False), ('quo', 0., 2., False),
                              ('fma_', 1e-200, 1e-200, False), ('low', 1e-310, 1., False)):
            a, b, o = (emu.alloc(struct.pack('<d', v)) for v in (x, y, 0))
            self.assertEqual(any(i.sub for i in emu.trace(f, a, b, o)[0]), want, (f, x, y))

    def test_errors(self):
        for src, f, r in (('nope.c', 'horner', '0:1'), (POLY, 'nope', '0:1'), (POLY, 'horner', 'x:y')):
            with self.assertRaises(m4cyc.Error, msg=(src, f, r)): estimate([src], f, [r])


if __name__ == '__main__': unittest.main()
