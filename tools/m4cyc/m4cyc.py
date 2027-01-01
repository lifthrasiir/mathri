#!/usr/bin/env python3
"""Per-function cycle estimates for the Apple M4 P-core, without the hardware.

A function is cross-compiled for AArch64 together with a small driver, run in an emulator (Unicorn), and the
instruction trace is replayed through an out-of-order core model.  See README.md for usage and limitations.

    python m4cyc.py foo.c -f "double foo(double)" -r 0:1

Layers, each usable alone:
    simulate(insns, mem, core)     core model over a decoded trace
    Emulator(elf).trace(sym, ...)  runs one function of a static ELF and records its trace
    build(...), estimate(...)      driver generation, compilation and measurement
"""
import argparse, math, random, re, shlex, struct, subprocess, sys, tempfile
from collections import namedtuple
from dataclasses import dataclass, field
from pathlib import Path

from capstone import CS_ARCH_ARM64, CS_MODE_ARM, Cs
from elftools.elf.elffile import ELFFile
from unicorn import (UC_ARCH_ARM64, UC_HOOK_CODE, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE, UC_MEM_WRITE, UC_MODE_ARM,
                     Uc, UcError)
from unicorn import arm64_const as reg


class Error(Exception):
    """A problem with the request or its input, reported without a traceback by the command line."""


# ---------------------------------------------------------------- core model

@dataclass
class Core:
    """Core parameters, fitted to 148 measured scalar math functions (README.md)."""
    width: int = 12     # instructions fetched per cycle
    rob: int = 600      # reorder window, instructions
    miss: int = 14      # branch mispredict penalty
    sys: int = 45       # a write of FPCR: it waits for every earlier instruction, and nothing later starts before its end
    front: int = 5      # cycles from fetch to the earliest issue
    fp: int = 4         # units per class, from here on
    ld: int = 3
    st: int = 2
    alu: int = 9
    br: int = 2
    mul: int = 2
    x2v: int = 2        # GPR -> FP moves


# kind: the unit class that executes it (None: eliminated at rename); reads/writes: canonical register names
Insn = namedtuple('Insn', 'addr mnemonic operands reads writes kind latency')
Timing = namedtuple('Timing', 'cycles mispredicts')

FP_LATENCY = {
    **dict.fromkeys(('fmul', 'fnmul', 'fmadd', 'fmsub', 'fnmadd', 'fnmsub', 'fmla', 'fmls'), 4),
    **dict.fromkeys(('fadd', 'fsub', 'fabd', 'faddp'), 2),
    **dict.fromkeys(('frecpe', 'frsqrte'), 3),
    **dict.fromkeys(('fcmp', 'fcmpe', 'fccmp', 'fccmpe'), 5),
}
MUL = {'mul', 'madd', 'msub', 'umulh', 'smulh', 'umull', 'umaddl', 'smull', 'smaddl', 'umsubl', 'smsubl'}
COND_BRANCH = ('b.', 'cbz', 'cbnz', 'tbz', 'tbnz')
COMPARE = {'cmp', 'cmn', 'tst', 'ccmp', 'ccmn', 'fcmp', 'fcmpe', 'fccmp', 'fccmpe'}
# plain "dst, src..." instructions, for which Capstone's register lists are not relied on
DST_SRC = {'ushr', 'sshr', 'shl', 'lsr', 'lsl', 'asr', 'ror', 'ubfx', 'ubfiz', 'sbfx', 'sbfiz', 'bic', 'orn', 'extr',
           'mvn', 'sxtw', 'uxtw'}


def classify(m, ops):
    """(unit class, latency) of an instruction, from its mnemonic and operand text."""
    is_v = lambda s: re.match(r'[bhsdqv]\d', s) is not None
    args = [x.strip().strip('{} ') for x in ops.split(',')]
    dst, dst_v, src_v = args[0], is_v(args[0]), any(map(is_v, args[1:]))
    if m.startswith(('ldr', 'ldp', 'ldur', 'ldnp', 'ld1')): return 'ld', 5 if dst_v else 4
    if m.startswith(('str', 'stp', 'stur', 'st1')): return 'st', 1
    if m in ('b', 'bl', 'br', 'blr', 'ret') or m.startswith(COND_BRANCH): return 'br', 1
    if m in FP_LATENCY: return 'fp', FP_LATENCY[m]
    if m.startswith('fcvt'): return 'fp', 3 if dst_v else 7
    if m in ('scvtf', 'ucvtf'): return 'fp', 3 if src_v else 8
    if m.startswith('frint'): return 'fp', 3
    if m == 'fdiv': return 'div', 10 if dst[0] == 'd' else 8
    if m == 'fsqrt': return 'sqrt', 13 if dst[0] == 'd' else 10
    if m == 'fmov':
        if not dst_v: return 'fp', 5
        return ('fp', 2) if src_v or '#' in ops or 'zr' in ops else ('x2v', 5)
    if dst_v: return 'fp', 2
    if src_v: return 'fp', 5
    if m in MUL: return 'mul', 3
    if m == 'msr' and ops.startswith('fpcr'): return 'sys', 0
    if m in ('sdiv', 'udiv'): return 'mul', 8
    return 'alu', 1


def simulate(insns, mem, core=None, warmup=0.2):
    """Replay a trace.  insns: Insn per executed instruction; mem: {index: [(address, is_write)]}.

    The first `warmup` fraction of the trace trains the branch predictor and fills the window, and is not counted."""
    c = core or Core()
    cap = dict(fp=c.fp, ld=c.ld, st=c.st, alu=c.alu, br=c.br, mul=c.mul, x2v=c.x2v)
    used = {k: {} for k in cap}                 # unit class -> {cycle: instructions issued}
    busy = {'div': {}, 'sqrt': {}}              # the unpipelined units; they also take an fp slot
    hold = {'div': 1, 'sqrt': 2}
    ready, stored, counter = {}, {}, {}         # register / memory word -> cycle; branch -> 2-bit counter
    n = len(insns); skip = int(n * warmup); retire = [0] * n
    fetch = slot = last = start = misses = 0
    for i, ins in enumerate(insns):
        if slot >= c.width: fetch += 1; slot = 0
        slot += 1
        if i >= c.rob and retire[i - c.rob] > fetch: fetch = retire[i - c.rob]; slot = 1
        t = fetch + c.front
        for r in ins.reads: t = max(t, ready.get(r, 0))
        accesses = mem.get(i, ())
        for a, w in accesses:
            if not w: t = max(t, stored.get(a & ~7, 0) - 1)
        k = ins.kind
        if k in busy:
            unit, b, h = used['fp'], busy[k], hold[k]
            while any(t + j in b for j in range(h)) or unit.get(t, 0) >= c.fp: t += 1
            b.update((t + j, True) for j in range(h)); unit[t] = unit.get(t, 0) + 1
        elif k == 'sys':
            t = max(t, last) + c.sys; fetch = max(fetch, t - c.front); slot = 0
        elif k:
            unit = used[k]
            while unit.get(t, 0) >= cap[k]: t += 1
            unit[t] = unit.get(t, 0) + 1
        end = t + ins.latency
        for r in ins.writes: ready[r] = end
        for a, w in accesses:
            if w: stored[a & ~7] = end + 1
        if k == 'br' and i + 1 < n:
            taken = insns[i + 1].addr != ins.addr + 4
            if ins.mnemonic.startswith(COND_BRANCH):
                s = counter.get(ins.addr, 2)
                if (s >= 2) != taken:
                    misses += i > skip
                    fetch = max(fetch, end + c.miss - c.front); slot = 0
                counter[ins.addr] = min(3, s + 1) if taken else max(0, s - 1)
            if taken and slot < c.width: slot = max(slot, c.width - 2)     # little is fetched past a taken branch
        last = max(last, end); retire[i] = last
        if i == skip: start = last
    return Timing(last - start, misses)


# ---------------------------------------------------------------- emulator

def _canonical(name):
    """w5 -> x5, d3/s3/q3 -> v3."""
    if re.fullmatch(r'w\d+', name): return 'x' + name[1:]
    if re.fullmatch(r'[bhsdqv]\d+', name): return 'v' + name[1:]
    return name


class Emulator:
    """Runs functions of a statically linked AArch64 ELF, recording instructions and memory accesses.

    Only the named function runs: no libc start-up, no constructors, no system calls."""
    STACK, STACK_SIZE = 0x7e0000000000, 0x800000
    HEAP, HEAP_SIZE = 0x7f0000000000, 0x4000000
    TLS, TLS_SIZE = 0x7d0000000000, 0x200000
    RETURN = 0x7c0000000000
    simulate = staticmethod(simulate)       # the core model that measure() replays its traces through

    def __init__(self, elf):
        with open(elf, 'rb') as f:
            e = ELFFile(f)
            if e['e_machine'] != 'EM_AARCH64' or e['e_type'] != 'ET_EXEC':
                raise Error(f'{elf}: not a static (non-PIE) AArch64 executable')
            segs = [(g['p_vaddr'], g['p_memsz'], g.data()) for g in e.iter_segments() if g['p_type'] == 'PT_LOAD']
            tls = [(g['p_align'], g.data()) for g in e.iter_segments() if g['p_type'] == 'PT_TLS']
            tab = e.get_section_by_name('.symtab')
            if tab is None: raise Error(f'{elf}: no symbol table (stripped?)')
            self.symbols = {y.name: y['st_value'] for y in tab.iter_symbols() if y['st_shndx'] != 'SHN_UNDEF'}
        uc = self.uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        end = 0
        for a, size, _ in sorted(segs):
            lo = max(a & ~0xffff, end); hi = (a + size + 0xffff) & ~0xffff
            if hi > lo: uc.mem_map(lo, hi - lo); end = hi
        for a, _, data in segs: uc.mem_write(a, data)
        for a, size in ((self.STACK, self.STACK_SIZE), (self.HEAP, self.HEAP_SIZE), (self.TLS, self.TLS_SIZE),
                        (self.RETURN, 0x10000)):
            uc.mem_map(a, size)
        tp = self.TLS + self.TLS_SIZE // 2          # libc's thread block below it, the program's TLS above
        for align, data in tls: uc.mem_write(tp + max(16, align), data)
        uc.reg_write(reg.UC_ARM64_REG_TPIDR_EL0, tp)
        uc.reg_write(reg.UC_ARM64_REG_CPACR_EL1, 3 << 20)      # enable FP/SIMD
        self._cs = Cs(CS_ARCH_ARM64, CS_MODE_ARM); self._cs.detail = True
        self.mode = 0                               # of rounding, as FPCR.RMode: 1 up, 2 down, 3 to zero
        self._decoded = {}; self._pcs = []; self._mem = {}; self._top = self.HEAP
        uc.hook_add(UC_HOOK_CODE, lambda _u, a, _n, _x: self._pcs.append(a))
        uc.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, self._on_mem)

    def _on_mem(self, _uc, access, addr, _size, _value, _data):
        self._mem.setdefault(len(self._pcs) - 1, []).append((addr, access == UC_MEM_WRITE))

    def reset(self):
        """Forget every buffer made by alloc()."""
        self._top = self.HEAP

    def alloc(self, data):
        """Copy bytes to the emulated memory, or reserve that many bytes given an int.  Returns the address."""
        data = bytes(data); a = self._top; top = (a + len(data) + 63) & ~63
        if top > self.HEAP + self.HEAP_SIZE: raise Error('emulated heap exhausted')
        self.uc.mem_write(a, data); self._top = top
        return a

    def read(self, addr, size):
        return bytes(self.uc.mem_read(addr, size))

    def decode(self, addr):
        d = self._decoded.get(addr)
        if d is None: d = self._decoded[addr] = self._decode(addr)
        return d

    def _decode(self, addr):
        i = next(self._cs.disasm(self.read(addr, 4), addr), None)
        if i is None: raise Error(f'cannot disassemble the instruction at {addr:#x}')
        m, ops = i.mnemonic, i.op_str
        reads, writes = ([_canonical(i.reg_name(r)) for r in rs] for rs in i.regs_access())
        kind, latency = classify(m, ops)
        # Capstone's register lists are wrong or too coarse for these
        named = [_canonical(r) for r in re.findall(r'\b[wxbhsdqv]\d+\b', ops)]
        if m in COMPARE: reads, writes = named + ['nzcv'] * ('cc' in m), ['nzcv']
        elif m == 'fmov' and '#' in ops or m == 'mvni': reads, writes = [], named[:1]
        elif m in ('cbz', 'cbnz', 'tbz', 'tbnz'): reads, writes = named, []
        elif m in ('bic', 'orr') and len(named) == 1: reads, writes = named, named      # v0.2s, #imm
        elif m in DST_SRC or m == 'tbl': reads, writes = named[1:], named[:1]
        elif m.endswith('n2'): reads, writes = named, named[:1]      # xtn2, fcvtn2, ...: the lower half is kept
        if m in ('nop', 'movi', 'bti') or m == 'mov' and re.fullmatch(r'[xw]\d+, [xw]\d+', ops): kind, latency = None, 0
        zero = ('xzr', 'wzr')
        return Insn(addr, m, ops, tuple(r for r in reads if r not in zero), tuple(r for r in writes if r not in zero),
                    kind, latency)

    def trace(self, symbol, *args, limit=20_000_000):
        """Call symbol(*args), at most eight integers or pointers.  Returns (insns, mem) for simulate()."""
        if symbol not in self.symbols: raise Error(f'no symbol {symbol!r} in the executable')
        if len(args) > 8: raise Error('at most 8 register arguments')
        uc = self.uc; self._pcs.clear(); self._mem = {}
        uc.reg_write(reg.UC_ARM64_REG_SP, self.STACK + self.STACK_SIZE - 0x10000)
        uc.reg_write(reg.UC_ARM64_REG_X30, self.RETURN)
        uc.reg_write(reg.UC_ARM64_REG_FPCR, self.mode << 22)
        for k, v in enumerate(args): uc.reg_write(reg.UC_ARM64_REG_X0 + k, v)
        try: uc.emu_start(self.symbols[symbol], self.RETURN, count=limit)
        except UcError as ex:
            pc = uc.reg_read(reg.UC_ARM64_REG_PC)
            near = max((a, s) for s, a in self.symbols.items() if a <= pc)[1] if pc >= min(self.symbols.values()) else '?'
            raise Error(f'emulation of {symbol} failed at {pc:#x} (near {near}): {ex}') from ex
        if uc.reg_read(reg.UC_ARM64_REG_PC) != self.RETURN: raise Error(f'{symbol}: over {limit} instructions')
        return [self.decode(a) for a in self._pcs], self._mem


# ---------------------------------------------------------------- driver and measurement

# C type -> (struct code, is floating point)
TYPES = {'double': ('d', True), 'float': ('f', True),
         'int': ('i', False), 'int32_t': ('i', False), 'unsigned': ('I', False), 'uint32_t': ('I', False),
         'long': ('q', False), 'int64_t': ('q', False), 'uint64_t': ('Q', False), 'size_t': ('Q', False)}
# keeps the dependency on the previous result while (for sane results) leaving the next input unchanged
TINY = {'double': 2.0 ** -200, 'float': 2.0 ** -100}
TINY_C = {'double': '0x1p-200', 'float': '0x1p-100f'}

# without SHA3: the emulator does not know EOR3, which the compiler takes for a three-way exclusive or
CC = 'zig cc -target aarch64-linux-musl -mcpu=apple_m1-sha3'
# without fuse-literals, FP constants needing more than two integer moves are loaded from memory instead
CFLAGS = ('-O3 -fno-sanitize=all -ffp-contract=off -fno-math-errno '
          '-Xclang -target-feature -Xclang -fuse-literals')


@dataclass
class Signature:
    ret: str
    name: str
    args: list

    @classmethod
    def parse(cls, text):
        """'double foo(double x, float)'; a bare name means double(double)."""
        text = text.strip().rstrip(';')
        if re.fullmatch(r'\w+', text): return cls('double', text, ['double'])
        m = re.fullmatch(r'(\w+)\s+(\w+)\s*\(([^()]*)\)', text)
        if not m: raise Error(f'cannot parse the signature {text!r}')
        args = [a.replace('const ', '').split() for a in m[3].split(',')]
        for t in [m[1]] + [a[0] if a else '' for a in args]:
            if t not in TYPES: raise Error(f'unsupported type {t!r} in {text!r}; known: {", ".join(TYPES)}')
        if len(args) > 6: raise Error('at most 6 arguments')
        return cls(m[1], m[2], [a[0] for a in args])

    def chainable(self, k):
        return TYPES[self.ret][1] == TYPES[self.args[k]][1]


def driver_source(sig, chain=0):
    """C source with L_<name>, each call waiting for the previous result, and T_<name>, independent calls."""
    n, r = sig.name, sig.ret
    params = ''.join(f'const {t}*a{k},' for k, t in enumerate(sig.args)) + f'{r}*o,long n'
    plain = [f'a{k}[i]' for k in range(len(sig.args))]
    out = ['#include <stdint.h>', '#include <stddef.h>', f'{r} {n}({",".join(sig.args)});',
           f'__attribute__((noinline)) void T_{n}({params}){{for(long i=0;i<n;i++)o[i]={n}({",".join(plain)});}}']
    if sig.chainable(chain):
        t = sig.args[chain]; dep = list(plain); pre = ''
        if TYPES[t][1]: dep[chain] += f'+y*{TINY_C[r]}'
        else: pre = f'{r} z=zero;'; dep[chain] += f'+({t})(y&z)'
        out += [f'volatile {r} zero;',
                f'__attribute__((noinline)) {r} L_{n}({params}){{{r} y=0;{pre}'
                f'for(long i=0;i<n;i++)y={n}({",".join(dep)});return y;}}']
    refs = ','.join(f'(void*){p}_{n}' for p in ('TL' if sig.chainable(chain) else 'T'))
    out.append(f'int main(int c,char**v){{void*volatile p[]={{{refs}}};return p[c]!=0;}}')
    return '\n'.join(out) + '\n'


def _run(cmd):
    try: p = subprocess.run(cmd, capture_output=True, text=True)
    except FileNotFoundError: raise Error(f'compiler not found: {cmd[0]}') from None
    if p.returncode: raise Error(f'command failed: {shlex.join(map(str, cmd))}\n{p.stdout}{p.stderr}'.rstrip())
    if p.stderr.strip(): print(p.stderr.rstrip(), file=sys.stderr)


def build(sources, sig, out_dir, chain=0, cc=CC, cflags='', defaults=CFLAGS, link=('-static', '-lm')):
    """Compile sources (.c, or prebuilt .o/.a of the target) with the driver.  Returns the path of the ELF."""
    out_dir = Path(out_dir); cc = shlex.split(cc); objs = []
    driver = out_dir / 'driver.c'; driver.write_text(driver_source(sig, chain))
    for k, s in enumerate(map(Path, sources)):
        if not s.exists(): raise Error(f'{s}: no such file')
        if s.suffix in ('.o', '.a'): objs.append(str(s)); continue
        o = out_dir / f'{k}_{s.stem}.o'; objs.append(str(o))
        _run(cc + shlex.split(defaults) + shlex.split(cflags) + ['-c', str(s), '-o', str(o)])
    elf = out_dir / 'driver.elf'
    # separate objects, no LTO: the function is called, never inlined into the loops
    _run(cc + ['-O3', '-w', '-fno-sanitize=all', '-fno-builtin', str(driver), *objs, *link, '-o', str(elf)])
    return elf


def make_inputs(spec, ctype, n, rng):
    """n values from a sequence (repeated as needed) or from 'lo:hi' (uniform), 'log:lo:hi' (log-uniform), 'value'."""
    code, is_fp = TYPES[ctype]
    num = float if is_fp else lambda s: int(s, 0)
    try:
        if not isinstance(spec, str): v = list(spec)
        elif spec.startswith('log:'):
            lo, hi = (math.log(float(x)) for x in spec[4:].split(':'))
            v = [math.exp(rng.uniform(lo, hi)) for _ in range(n)]
        elif ':' in spec:
            lo, hi = map(num, spec.split(':'))
            v = [rng.uniform(lo, hi) if is_fp else rng.randint(lo, hi) for _ in range(n)]
        else: v = [num(spec)]
        if not v: raise ValueError('no values')
        v = [v[i % len(v)] if is_fp else int(v[i % len(v)]) for i in range(n)]
        return list(struct.unpack(f'<{n}{code}', struct.pack(f'<{n}{code}', *v)))
    except (ValueError, OverflowError, struct.error) as ex: raise Error(f'bad input {spec!r} for {ctype}: {ex}') from None


@dataclass
class Result:
    """Per call.  latency is None when the result cannot be fed back to the chained argument."""
    name: str
    latency: float | None
    throughput: float               # reciprocal: cycles per independent call
    mispredicts: float              # in the throughput loop
    instructions: float             # in the throughput loop, its overhead included
    inputs: list = field(repr=False)
    outputs: list = field(repr=False)
    warnings: list = field(repr=False)
    listing: list = field(repr=False)       # (times executed, Insn) by address

    def __str__(self):
        lat = '   n/a' if self.latency is None else f'{self.latency:6.1f}'
        return (f'{self.name}: latency {lat}  throughput {self.throughput:6.1f} cycles/call  '
                f'mispredicts {self.mispredicts:.2f}  instructions {self.instructions:.0f}')


def measure(emu, sig, inputs, chain=0, core=None):
    """Measure sig in an Emulator, or an ELF made by build().  inputs: one list per argument, equally long."""
    if isinstance(emu, (str, Path)): emu = Emulator(emu)
    n = len(inputs[0]); warmup = 0.2; calls = n * (1 - warmup); code = TYPES[sig.ret][0]
    emu.reset()
    ptr = [emu.alloc(struct.pack(f'<{n}{TYPES[t][0]}', *v)) for t, v in zip(sig.args, inputs)]
    size = n * struct.calcsize('<' + code); out = emu.alloc(size)

    latency = None; warnings = []
    if sig.chainable(chain):
        latency = emu.simulate(*emu.trace(f'L_{sig.name}', *ptr, out, n), core, warmup).cycles / calls
    insns, mem = emu.trace(f'T_{sig.name}', *ptr, out, n)
    t = emu.simulate(insns, mem, core, warmup)
    outputs = list(struct.unpack(f'<{n}{code}', emu.read(out, size)))

    if TYPES[sig.ret][1]:
        bad = sum(not math.isfinite(y) for y in outputs)
        if bad: warnings.append(f'{bad} of {n} results are inf or NaN: check the input range')
        if latency is not None:
            tiny = TINY[sig.ret]; eps = 2.0 ** -24 if sig.args[chain] == 'float' else 2.0 ** -53
            moved = sum(not abs(y * tiny) <= abs(x) * eps for x, y in zip(inputs[chain][1:], outputs) if y)
            if moved: warnings.append(f'{moved} chained inputs are disturbed by the previous result: latency is unreliable')
    count = {}
    for i in insns: count[i] = count.get(i, 0) + 1
    return Result(sig.name, latency, t.cycles / calls, t.mispredicts / calls, len(insns) / n, inputs, outputs, warnings,
                  sorted(((c, i) for i, c in count.items()), key=lambda x: x[1].addr))


def estimate(sources, function, ranges=('0:1',), n=250, seed=1, chain=0, core=None, cc=CC, cflags='', keep=None,
             emulator=Emulator, **target):
    """Build and measure one function.

    function: C signature.  ranges: per argument, see make_inputs (the last one repeats for the remaining arguments).
    chain: the argument that receives the previous result in the latency loop.  keep: directory for the build files.
    emulator, target: another processor than the M4 (zen5cyc): its Emulator, and `defaults` and `link` of build()."""
    sig = Signature.parse(function); ranges = list(ranges)
    if n < 10: raise Error('at least 10 calls are needed')
    if not 0 <= chain < len(sig.args): raise Error(f'no argument {chain} to chain through')
    if not 0 < len(ranges) <= len(sig.args): raise Error(f'{len(ranges)} ranges for {len(sig.args)} arguments')
    ranges += ranges[-1:] * (len(sig.args) - len(ranges))
    rng = random.Random(seed)
    inputs = [make_inputs(s, t, n, rng) for s, t in zip(ranges, sig.args)]
    if keep:
        Path(keep).mkdir(parents=True, exist_ok=True)
        return measure(emulator(build(sources, sig, keep, chain, cc, cflags, **target)), sig, inputs, chain, core)
    with tempfile.TemporaryDirectory(prefix='m4cyc-') as d:
        return measure(emulator(build(sources, sig, d, chain, cc, cflags, **target)), sig, inputs, chain, core)


# ---------------------------------------------------------------- command line

def main(argv=None, cpu='Apple M4', core=None, cc=CC, defaults=CFLAGS, **target):
    """The command line; the other arguments are of zen5cyc."""
    core = core or Core()
    p = argparse.ArgumentParser(description=f'Estimate {cpu} cycles per call of C functions.')
    p.add_argument('sources', nargs='+', help='.c files, or .o/.a files of the same architecture, for Linux')
    p.add_argument('-f', '--function', action='append', required=True, metavar='SIG',
                   help='"double foo(double, int)", or a bare name for double(double); repeatable')
    p.add_argument('-r', '--range', action='append', metavar='R',
                   help='inputs of the next argument: lo:hi, log:lo:hi, a constant, or @file (default 0:1); '
                        'the last one repeats.  Write -r=-1:1 for a negative bound')
    p.add_argument('-n', type=int, default=250, help='calls per loop (default %(default)s)')
    p.add_argument('--seed', type=int, default=1)
    p.add_argument('--chain', type=int, default=0, metavar='K', help='argument fed by the previous result (default 0)')
    p.add_argument('--cc', default=cc, help='compiler command (default: %(default)s)')
    p.add_argument('--cflags', default='', help=f'added after the defaults ({defaults})'.replace('%', '%%'))
    p.add_argument('--set', action='append', default=[], metavar='NAME=N',
                   help='core parameter: ' + ', '.join(f'{k}={v}' for k, v in vars(core).items() if isinstance(v, int)))
    p.add_argument('--dump', action='store_true', help='list executed instructions: count per call, unit, latency')
    p.add_argument('--keep', metavar='DIR', help='keep the driver and the objects there')
    a = p.parse_args(argv)
    try:
        for s in a.set:
            k, _, v = s.partition('=')
            if not isinstance(getattr(core, k, None), int) or not v.isdigit() or int(v) < 1: raise Error(f'bad parameter {s!r}')
            setattr(core, k, int(v))
        ranges = [[float(x) for x in Path(r[1:]).read_text().split()] if r.startswith('@') else r
                  for r in a.range or ['0:1']]
        for f in a.function:
            r = estimate(a.sources, f, ranges, a.n, a.seed, a.chain, core, a.cc, a.cflags, a.keep, defaults=defaults, **target)
            print(r, flush=True)
            for w in r.warnings: print(f'  warning: {w}', file=sys.stderr)
            if a.dump:
                for c, i in r.listing:
                    unit = f'{i.kind or "-":4s} {i.latency:2d}' if isinstance(i, Insn) else core.describe(i)
                    print(f'  {c / a.n:7.2f}  {unit}  {i.addr:#x}  {i.mnemonic} {i.operands}')
    except (Error, OSError, ValueError) as ex:
        print(f'{Path(p.prog).stem}: {ex}', file=sys.stderr); return 1
    return 0


if __name__ == '__main__': sys.exit(main())
