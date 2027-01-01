#!/usr/bin/env python3
"""Write the binary64 `sin` family on every input: the table `Mathri/Sin/F64/TableData.lean`, the
instances `Mathri/Sin/F64/P*/GenFull.lean` and `Mathri/Cos/F64/P*/GenFull.lean` (the same kernels at the
table entry `k + 64`, `Mathri.Cos.d1CosFn`), and for `tan` `Mathri/Tan/F64/P*/GenFull.lean`, which divide
two `sin` kernels at `k` and `k + 64` (`Mathri.Tan.tanDFn`).

The programs of the public `pN` names are written by hand (`Mathri/Sin/F64/P*/Gen.lean`, …): they have a
faster path below `2^20` (`Mathri.Sin.F64.Short`) and call the ones written here above it. The kernels
here keep their names, since `sinpi`, `cospi` and `tanpi` print the same; the short ones are `…_short_kernel`.

The only instance data is the table: entry `i < 256` is the double-double `sh + sl ≈ sin(iπ/128)`,
`ch + cl ≈ cos(iπ/128)` (each part rounded to nearest from a 400-bit value; exact zeros and ±1 at
the multiples of π/2, zeros signed so that entry `i + 64` is `ch, cl, -sh, -sl` of entry `i`), stored as words `4i .. 4i+3` with their rational values. `D1Tab.ok`, decided
by the kernel, checks every entry against the enclosures of `Sin.TableEncl`; the program and its
proof are `Mathri.Sin.d1Fn` and `d1Fn_spec`, with the kernel program of each `p`. Nothing here is
trusted.

    tools/gen/trig/synth_sin64.py            # writes them all
"""
import os
import struct
from fractions import Fraction as F

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from modname import instance_module, module_path
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))

# (name, p, Cody–Waite program, kernel program, kernel proof, reduction proof, what it is)
VARIANTS = [
    ('mathri_sin_p0_full', 0, 'd1CWIR', 'd1KerIR', 'd1Ker_ok', 'd1CW_ok',
     'the faithful binary64 `sin` (within one ulp)'),
    ('mathri_sin_p2_full', 2, 'd1CWIR', 'd2KerIR', 'd2Ker_ok', 'd1CW_ok',
     'the binary64 `sin` within 4 ulps: the kernel without the exact product'),
    ('mathri_sin_p9_full', 9, 'd1CWIR', 'd3KerIR', 'd3Ker_ok', 'd1CW_ok',
     'the binary64 `sin` within `2^9` ulps: no table tails, degree-5 polynomials'),
    ('mathri_sin_p26_full', 26, 'd1CW5IR', 'd5KerIR', 'd5Ker_ok', 'd1CW5_ok',
     'the binary64 `sin` within `2^26` ulps: the short reduction, degree 2/3 from `rh + rl`'),
    ('mathri_sin_p29_f32', 29, 'd1CWIR', 'd4KerIR', 'd4Ker_ok', 'd1CW_ok',
     'a binary64 `sin` within `2^29` ulps with the corrections in binary32, a work version kept '
     'to measure the demotion'),
]

# The `cos` instances: (name, p, the `sin` variant whose reduction and kernel it runs).
# The work version `mathri_sin_p29_f32` has no `cos`.
COS_VARIANTS = [
    ('mathri_cos_p0_full', 0, 'mathri_sin_p0_full', 'the faithful binary64 `cos` (within one ulp)'),
    ('mathri_cos_p2_full', 2, 'mathri_sin_p2_full', 'the binary64 `cos` within 4 ulps'),
    ('mathri_cos_p9_full', 9, 'mathri_sin_p9_full', 'the binary64 `cos` within `2^9` ulps'),
    ('mathri_cos_p26_full', 26, 'mathri_sin_p26_full', 'the binary64 `cos` within `2^26` ulps'),
]

# The `tan` instances `RN(s/c)`: (name, p, the `sin` variant whose kernel gives `s` and `c`,
# its kernel program, its relative promise `D1KerRel`, what it is). `p = 2` takes the faithful
# kernel: two of the `p = 2` kernels give only `2^3` ulps.
TAN_VARIANTS = [
    ('mathri_tan_p2_full', 2, 'sin_p0_full', 'd1KerIR', 'd1Ker_rel',
     'the binary64 `tan` within 4 ulps: the faithful `sin` kernel at `k` and `k + 64`'),
    ('mathri_tan_p10_full', 10, 'sin_p9_full', 'd3KerIR', 'd3Ker_rel',
     'the binary64 `tan` within `2^10` ulps: the `p = 9` `sin` kernel at `k` and `k + 64`'),
    ('mathri_tan_p27_full', 27, 'sin_p26_full', 'd5KerIR', 'd5Ker_rel',
     'the binary64 `tan` within `2^27` ulps: the `p = 26` `sin` kernel at `k` and `k + 64`'),
]

mp.mp.prec = 400


def w64(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def dd(v):
    """The double-double `h + l` of an mpf: both parts rounded to nearest."""
    h = float(v)
    l = float(v - mp.mpf(h))
    return h, l


def table():
    vals = []
    for i in range(256):
        if i % 64 == 0:
            # The signs of the zeros make every row `i + 64` exactly `ch, cl, -sh, -sl` of row `i`
            # (`Mathri.Tan.tabRot`), which lets `tan` read both entries from one row.
            vals += [(0.0, 0.0, 1.0, 0.0), (1.0, 0.0, -0.0, -0.0), (-0.0, -0.0, -1.0, -0.0),
                     (-1.0, -0.0, 0.0, 0.0)][i // 64]
            continue
        a = mp.mpf(i) * mp.pi / 128
        vals += [*dd(mp.sin(a)), *dd(mp.cos(a))]
    return vals


def lean_q(x):
    q = F(x)
    if q == 0:
        return '(0 : ℚ)'
    if q.denominator == 1:
        return f'({q.numerator} : ℚ)'
    return f'(({q.numerator} : ℚ) / ({q.denominator} : ℚ))'


def rows(items, per):
    return '[\n    ' + ',\n    '.join(', '.join(items[i:i + per]) for i in range(0, len(items), per)) + ']'


def main():
    vals = table()
    assert len(vals) == 1024
    ws = rows([f'0x{w64(v):016x}#64' for v in vals], 4)
    qs = rows([lean_q(v) for v in vals], 2)
    tab = f'''/-
Generated by `tools/gen/trig/synth_sin64.py`.
Do not edit: rerun the script.

The table of the binary64 `sin` family: `sh, sl, ch, cl` of `iπ/128` at words `4i .. 4i+3`.
-/
import Mathri.Sin.F64.Table

namespace Mathri.Sin.F64.TableData

open Mathri.Sin

set_option maxHeartbeats 4000000 in
/-- The table: `sh, sl, ch, cl` of `iπ/128` at words `4i .. 4i+3`. -/
def T : D1Tab where
  ws := {ws}
  qs := {qs}

set_option maxRecDepth 100000 in
theorem T_ok : T.ok = true := by decide +kernel

end Mathri.Sin.F64.TableData
'''
    with open(module_path('Mathri.Sin.F64.TableData'), 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(tab))
    for name, p, cw, ker, ok, cwok, what in VARIANTS:
        mod = instance_module(name)
        kname = name.removeprefix('mathri_').removesuffix('_full') + '_kernel'
        src = f'''/-
Generated by `tools/gen/trig/synth_sin64.py`.
Do not edit: rerun the script.

`{name}`: {what}, on every input, with no axiom.
-/
import Mathri.Sin.F64.FnIR
import Mathri.Sin.F64.TableData

namespace {mod}

open Mathri.Sin Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := d1Fn "{name}" ({cw} (kerCall "{kname}" ({ker} T.ws))) (kerCall "{kname}" ({ker} T.ws))
  p := {p}
  theorem_ := "{mod}.certified"
  sound := d1Fn_spec ({cw}_eval (kerCall_eval _ ({ker}_eval T.ws))) (kerCall_eval _ ({ker}_eval T.ws))
    {cwok} ({ok} T_ok) (by norm_num) (by norm_num) "{name}"

end {mod}
'''
        with open(module_path(mod), 'w', encoding='utf-8', newline='\n') as f:
            f.write(as_module(src))
    sins = {v[0]: v for v in VARIANTS}
    for name, p, sname, what in COS_VARIANTS:
        mod = instance_module(name)
        _, sp, cw, ker, ok, cwok, _ = sins[sname]
        assert sp == p
        kname = sname.removeprefix('mathri_').removesuffix('_full') + '_kernel'
        kc = f'(kerCallAt "{kname}" ({ker} T.ws) 64#32)'
        ke = f'(kerCallAt_eval _ _ ({ker}_eval T.ws))'
        src = f'''/-
Generated by `tools/gen/trig/synth_sin64.py`.
Do not edit: rerun the script.

`{name}`: {what}, on every input, with no axiom. It runs the reduction and the
kernel of `{sname}`, the kernel at the table entry `k + 64`.
-/
import Mathri.Cos.F64.Fn
import Mathri.Sin.F64.TableData

namespace {mod}

open Mathri.Sin Mathri.Cos Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := d1CosFn "{name}" ({cw} {kc}) {kc}
  p := {p}
  theorem_ := "{mod}.certified"
  sound := d1CosFn_spec ({cw}_eval {ke}) {ke}
    {cwok} ({ok} T_ok) (by norm_num) (by norm_num) "{name}"

end {mod}
'''
        with open(module_path(mod), 'w', encoding='utf-8', newline='\n') as f:
            f.write(as_module(src))

    for name, p, sin, kir, krel, what in TAN_VARIANTS:
        mod = instance_module(name)
        tname = name.removeprefix('mathri_').removesuffix('_full') + '_kernel'
        kname = sin.removesuffix('_full') + '_kernel'
        src = f'''/-
Generated by `tools/gen/trig/synth_sin64.py`.
Do not edit: rerun the script.

`{name}`: {what}, divided and rounded once (`Mathri.Tan.tanDFn`), on every input, with no axiom.
-/
import Mathri.Tan.F64.Div
import Mathri.Sin.F64.TableData

namespace {mod}

open Mathri.Sin Mathri.Tan Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := tanDFn "{name}" "{tname}" "{kname}" ({kir} T.ws)
  p := {p}
  theorem_ := "{mod}.certified"
  sound := tanDFn_spec ({kir}_eval T.ws) ({krel} T_ok) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) "{name}" "{tname}" "{kname}"

end {mod}
'''
        with open(module_path(mod), 'w', encoding='utf-8', newline='\n') as f:
            f.write(as_module(src, private_imports=r"Mathri\.Sin\.F64\.TableData"))


if __name__ == '__main__':
    main()
