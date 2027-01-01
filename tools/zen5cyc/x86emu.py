"""An emulator of the x86-64 instructions that compiled math code consists of, SSE2 to AVX-512, for zen5cyc.py.

Unicorn, which m4cyc uses, knows no AVX.  This one runs a function of a static ELF and records its trace; an instruction
it does not know is an Error that names it.  Results are exact, in all four rounding modes, except the payloads and signs
of NaNs; the exception flags of MXCSR stay clear.  Registers are Python integers (general, mask) and 64-byte strings
(vector); every instruction becomes a closure the first time it runs.
"""
import ctypes, ctypes.util, math, platform, re, struct, sys
from collections import namedtuple

from capstone import CS_ARCH_X86, CS_MODE_64, Cs
from capstone.x86 import X86_OP_IMM, X86_OP_MEM, X86_OP_REG
from elftools.elf.elffile import ELFFile

from m4cyc import Error

# areads: registers of the address; reads: the others; cls: the class in zen5cyc.CLASSES; load, store: 'i' or 'v' or None;
# cond: a conditional branch; sub: whether this execution, of an addition, multiplication, division or square root, had a
# subnormal operand or result, or one that underflowed to zero
Insn = namedtuple('Insn', 'addr size mnemonic operands areads reads writes cls load store cond sub', defaults=(False,))

M64, M32 = 2 ** 64 - 1, 2 ** 32 - 1
GPR = {}        # name -> (index, size, shift)
for _i, _r in enumerate('ax cx dx bx sp bp si di'.split()):
    GPR['r' + _r] = _i, 8, 0; GPR['e' + _r] = _i, 4, 0; GPR[_r] = _i, 2, 0
    GPR[_r[0] + 'l' if _r[1] == 'x' else _r + 'l'] = _i, 1, 0
    if _r[1] == 'x': GPR[_r[0] + 'h'] = _i, 1, 8
for _i in range(8, 16):
    for _s, _n in (('', 8), ('d', 4), ('w', 2), ('b', 1)): GPR[f'r{_i}{_s}'] = _i, _n, 0
RSP = 4
PARITY = [bin(i).count('1') + 1 & 1 for i in range(256)]
CF, ZF, SF, OF, PF = range(5)
CC = {}
for _names, _fn in (('o', lambda f: f[OF]), ('no', lambda f: not f[OF]), ('b c nae', lambda f: f[CF]), ('ae nb nc', lambda f: not f[CF]),
                    ('e z', lambda f: f[ZF]), ('ne nz', lambda f: not f[ZF]), ('be na', lambda f: f[CF] or f[ZF]),
                    ('a nbe', lambda f: not (f[CF] or f[ZF])), ('s', lambda f: f[SF]), ('ns', lambda f: not f[SF]), ('p pe', lambda f: f[PF]),
                    ('np po', lambda f: not f[PF]), ('l nge', lambda f: f[SF] != f[OF]), ('ge nl', lambda f: f[SF] == f[OF]),
                    ('le ng', lambda f: f[ZF] or f[SF] != f[OF]), ('g nle', lambda f: not f[ZF] and f[SF] == f[OF])):
    for _n in _names.split(): CC[_n] = _fn

# ---------------------------------------------------------------- arithmetic of the host

_libm = ctypes.CDLL('ucrtbase' if sys.platform == 'win32' else ctypes.util.find_library('m') or None)
_fma, _fmaf = _libm.fma, _libm.fmaf
_fma.restype, _fma.argtypes = ctypes.c_double, [ctypes.c_double] * 3
_fmaf.restype, _fmaf.argtypes = ctypes.c_float, [ctypes.c_float] * 3
_FE = ((0, 0x800000, 0x400000, 0xc00000) if platform.machine().lower() in ('arm64', 'aarch64') else
       (0, 0x100, 0x200, 0x300) if sys.platform == 'win32' else (0, 0x400, 0x800, 0xc00))      # by MXCSR.RC


def _div(a, b):
    if b: return a / b
    if a != a or b != b or a == 0: return math.nan
    return math.copysign(math.inf, math.copysign(1, a) * math.copysign(1, b))


def _sqrt(a): return math.sqrt(a) if a >= 0 else a if a == 0 or a != a else math.nan


BIN = {'add': lambda a, b: a + b, 'sub': lambda a, b: a - b, 'mul': lambda a, b: a * b, 'div': _div,
       'min': lambda a, b: a if a < b else b, 'max': lambda a, b: a if a > b else b}


def _round(x, mode):
    """To an integral value: mode 0 nearest even, 1 down, 2 up, 3 towards zero."""
    if x != x or abs(x) >= 2.0 ** 52: return x
    r = (round, math.floor, math.ceil, math.trunc)[mode](x)
    return math.copysign(float(r), x)


def _from_int(x):
    """An integer of up to 64 bits to binary64, rounded once in the current mode."""
    return float(x >> 32) * 4294967296.0 + float(x & M32)


def _odd(x):
    """The same for a further rounding to binary32: to odd, so that it is as if rounded once."""
    a = abs(x); k = max(a.bit_length() - 50, 0)
    a = (a >> k | (a & (1 << k) - 1 != 0)) << k
    return float(-a if x < 0 else a)


_S = {(c, n): struct.Struct(f'<{n}{c}') for c in 'fdbBhHiIqQ' for n in (1, 2, 4, 8, 16, 32, 64)}
_PF = {n: ctypes.c_float * n for n in (1, 2, 4, 8, 16)}
SIZE = {'f': 4, 'd': 8, 'b': 1, 'B': 1, 'h': 2, 'H': 2, 'i': 4, 'I': 4, 'q': 8, 'Q': 8}


def unpack(c, b): return _S[c, len(b) // SIZE[c]].unpack(b)


def pack(c, v):
    if c == 'f':
        try: return _S['f', len(v)].pack(*v)
        except OverflowError: return bytes(_PF[len(v)](*v))         # to infinity or the largest number
    return _S[c, len(v)].pack(*v)


NORMAL = {'d': 2.0 ** -1022, 'f': 2.0 ** -126}       # the smallest normal number

PRED = {}       # comparison predicate, by name and by number
_BASE = {'eq': (lambda a, b: a == b, 0), 'lt': (lambda a, b: a < b, 0), 'le': (lambda a, b: a <= b, 0), 'unord': (lambda a, b: False, 1),
         'neq': (lambda a, b: a != b, 1), 'nlt': (lambda a, b: a >= b, 1), 'nle': (lambda a, b: a > b, 1), 'ord': (lambda a, b: True, 0),
         'eq_uq': (lambda a, b: a == b, 1), 'nge': (lambda a, b: a < b, 1), 'ngt': (lambda a, b: a <= b, 1), 'false': (lambda a, b: False, 0),
         'neq_oq': (lambda a, b: a != b, 0), 'ge': (lambda a, b: a >= b, 0), 'gt': (lambda a, b: a > b, 0), 'true': (lambda a, b: True, 1)}
for _i, (_n, (_f, _u)) in enumerate(_BASE.items()):
    _g = (lambda f, u: lambda a, b: u if a != a or b != b else f(a, b))(_f, bool(_u))
    PRED[_n] = PRED[_i] = PRED[_i + 16] = _g
for _i, _n in enumerate('eq_os lt_oq le_oq unord_s neq_us nlt_uq nle_uq ord_s eq_us nge_uq ngt_uq false_os neq_os ge_oq gt_oq true_us'.split()):
    PRED[_n] = PRED[_i]
for _n, _i in (('eq_oq', 0), ('lt_os', 1), ('le_os', 2), ('unord_q', 3), ('neq_uq', 4), ('nlt_us', 5), ('nle_us', 6), ('ord_q', 7), ('nge_us', 9),
               ('ngt_us', 10), ('ge_os', 13), ('gt_os', 14)): PRED[_n] = PRED[_i]
IPRED = {'eq': lambda a, b: a == b, 'lt': lambda a, b: a < b, 'le': lambda a, b: a <= b, 'neq': lambda a, b: a != b,
         'nlt': lambda a, b: a >= b, 'nle': lambda a, b: a > b, 'gt': lambda a, b: a > b, 'ge': lambda a, b: a >= b}
IPRED.update({0: IPRED['eq'], 1: IPRED['lt'], 2: IPRED['le'], 3: lambda a, b: False, 4: IPRED['neq'], 5: IPRED['nlt'], 6: IPRED['nle'],
              7: lambda a, b: True})
UNSIGNED = {'b': 'B', 'w': 'H', 'd': 'I', 'q': 'Q'}; SIGNED = {'b': 'b', 'w': 'h', 'd': 'i', 'q': 'q'}
LOGIC = {'and': lambda a, b: a & b, 'or': lambda a, b: a | b, 'xor': lambda a, b: a ^ b, 'andn': lambda a, b: ~a & b}


def _sat(x, lo, hi): return lo if x < lo else hi if x > hi else x


class Op:
    """An operand: kind r (general), v (vector), k (mask), i (immediate), m (memory)."""
    __slots__ = 'kind idx size shift value address regs bcast vindex scale'.split()


class Emulator:
    """Runs functions of a statically linked x86-64 ELF, recording instructions and memory accesses.

    Only the named function runs: no libc start-up, no constructors, no system calls."""
    STACK, STACK_SIZE = 0x7e0000000000, 0x800000
    HEAP, HEAP_SIZE = 0x7f0000000000, 0x1000000
    RETURN = 0x7c0000000000

    def __init__(self, elf):
        with open(elf, 'rb') as f:
            e = ELFFile(f)
            if e['e_machine'] != 'EM_X86_64' or e['e_type'] != 'ET_EXEC': raise Error(f'{elf}: not a static (non-PIE) x86-64 executable')
            segs = [(g['p_vaddr'], g['p_memsz'], g.data()) for g in e.iter_segments() if g['p_type'] == 'PT_LOAD']
            tab = e.get_section_by_name('.symtab')
            if tab is None: raise Error(f'{elf}: no symbol table (stripped?)')
            self.symbols = {y.name: y['st_value'] for y in tab.iter_symbols() if y['st_shndx'] != 'SHN_UNDEF'}
        lo = min(a for a, _, _ in segs) & ~0xfff; hi = (max(a + n for a, n, _ in segs) + 0xffff) & ~0xffff
        image = bytearray(hi - lo)
        for a, _, data in segs: image[a - lo:a - lo + len(data)] = data
        self._regions = [(self.STACK, self.STACK + self.STACK_SIZE, bytearray(self.STACK_SIZE)),
                         (self.HEAP, self.HEAP + self.HEAP_SIZE, bytearray(self.HEAP_SIZE)), (lo, hi, image)]
        self.g = [0] * 16; self.v = [bytes(64)] * 32; self.k = [0] * 8; self.f = [0] * 5; self.mxcsr = 0x1f80
        self.mode = 0       # of rounding, as MXCSR.RC: 1 down, 2 up, 3 to zero
        self._cs = Cs(CS_ARCH_X86, CS_MODE_64); self._cs.detail = True
        self._code = {}; self._trace = []; self._mem = {}; self._top = self.HEAP

    # ---- memory

    def _at(self, a, n):
        for lo, hi, buf in self._regions:
            if lo <= a and a + n <= hi: return buf, a - lo
        raise Error(f'access to unmapped memory at {a:#x}')

    def load(self, a, n):
        buf, o = self._at(a, n); self._mem.setdefault(len(self._trace) - 1, []).append((a, False, n))
        return bytes(buf[o:o + n])

    def store(self, a, b):
        buf, o = self._at(a, len(b)); self._mem.setdefault(len(self._trace) - 1, []).append((a, True, len(b)))
        buf[o:o + len(b)] = b

    def reset(self):
        """Forget every buffer made by alloc()."""
        self._top = self.HEAP

    def alloc(self, data):
        """Copy bytes to the emulated memory, or reserve that many bytes given an int.  Returns the address."""
        data = bytes(data); a = self._top; top = (a + len(data) + 63) & ~63
        if top > self.HEAP + self.HEAP_SIZE - 64: raise Error('emulated heap exhausted')
        buf, o = self._at(a, len(data)); buf[o:o + len(data)] = data; self._top = top
        return a

    def read(self, addr, size):
        buf, o = self._at(addr, size)
        return bytes(buf[o:o + size])

    # ---- running

    def trace(self, symbol, *args, limit=20_000_000):
        """Call symbol(*args), at most six integers or pointers.  Returns (insns, mem) for simulate()."""
        if symbol not in self.symbols: raise Error(f'no symbol {symbol!r} in the executable')
        if len(args) > 6: raise Error('at most 6 register arguments')
        trace = self._trace = []; self._mem = {}; self.sub = False
        self.g[RSP] = self.STACK + self.STACK_SIZE - 0x10000 - 8; self.store(self.g[RSP], self.RETURN.to_bytes(8, 'little')); self._mem.clear()
        for r, x in zip((7, 6, 2, 1, 8, 9), args): self.g[r] = x & M64
        pc = self.symbols[symbol]; code = self._code; done = self.RETURN; self._rounding(0x1f80 | self.mode << 13)
        try:
            while pc != done:
                c = code.get(pc)
                if c is None: c = code[pc] = self._decode(pc)
                trace.append(c[0]); pc = c[1]() or c[2]
                if self.sub: trace[-1] = c[0]._replace(sub=True); self.sub = False
                if len(trace) > limit: raise Error(f'{symbol}: over {limit} instructions')
        except (Error, struct.error, OverflowError, ValueError, ZeroDivisionError) as ex:
            near = max(((a, s) for s, a in self.symbols.items() if a <= pc), default=(0, '?'))[1]
            i = self._code.get(pc, [None])[0]
            raise Error(f'emulation of {symbol} failed at {pc:#x} ({near}: {i and i.mnemonic + " " + i.operands}): {ex}') from ex
        finally: self._rounding(0x1f80)
        return trace, self._mem

    def _rounding(self, mxcsr):
        if (mxcsr ^ self.mxcsr) & 0x6000: _libm.fesetround(_FE[mxcsr >> 13 & 3])
        self.mxcsr = mxcsr

    # ---- operands

    def _operand(self, i, o):
        p = Op(); p.size = o.size; p.bcast = 0; p.regs = (); p.shift = 0; p.vindex = None
        if o.type == X86_OP_REG:
            n = i.reg_name(o.reg)
            if n in GPR: p.kind = 'r'; p.idx, p.size, p.shift = GPR[n]
            elif n[1:3] == 'mm': p.kind = 'v'; p.idx = int(n[3:]); p.size = {'x': 16, 'y': 32, 'z': 64}[n[0]]
            elif n[0] == 'k': p.kind = 'k'; p.idx = int(n[1:])
            else: raise Error(f'register {n}')
        elif o.type == X86_OP_IMM: p.kind = 'i'; p.value = o.imm
        elif o.type == X86_OP_MEM:
            m = o.mem; p.kind = 'm'; g = self.g; d, s = m.disp, m.scale
            b, x = (i.reg_name(r) if r else None for r in (m.base, m.index))
            if m.segment and i.reg_name(m.segment) in ('fs', 'gs'): raise Error('thread-local storage')
            if x in ('riz', 'eiz'): x = None
            if x and x[1:3] == 'mm': p.vindex = int(x[3:]), {'x': 16, 'y': 32, 'z': 64}[x[0]]; p.scale = s; x = None
            if b == 'rip': d += i.address + i.size; b = None
            bi, xi = (GPR[r][0] if r else None for r in (b, x)); p.regs = tuple(f'r{r}' for r in (bi, xi) if r is not None)
            p.address = ((lambda: d & M64) if bi is None and xi is None else (lambda: g[bi] + d & M64) if xi is None else
                         (lambda: g[xi] * s + d & M64) if bi is None else (lambda: g[bi] + g[xi] * s + d & M64))
        return p

    def _get(self, p, size=None):
        """A closure that reads an operand as an unsigned integer."""
        n = size or p.size; mask = (1 << 8 * n) - 1; g, v, k = self.g, self.v, self.k; i = getattr(p, 'idx', None)
        if p.kind == 'r':
            if n == 8: return lambda: g[i]
            s = p.shift
            return lambda: g[i] >> s & mask
        if p.kind == 'i': x = p.value & mask; return lambda: x
        if p.kind == 'k': return lambda: k[i] & mask
        if p.kind == 'v': return lambda: int.from_bytes(v[i][:n], 'little')
        load, a = self.load, p.address
        return lambda: int.from_bytes(load(a(), n), 'little')

    def _put(self, p, size=None):
        n = size or p.size; g = self.g; i = getattr(p, 'idx', None)
        if p.kind == 'r':
            if n >= 4:
                def put(x): g[i] = x
            else:
                s = p.shift; keep = M64 ^ ((1 << 8 * n) - 1 << s)
                def put(x): g[i] = g[i] & keep | x << s
            return put
        store, a = self.store, p.address
        return lambda x: store(a(), x.to_bytes(n, 'little'))

    def _bytes(self, p, n):
        """A closure that reads n bytes of a vector register or of memory, or a broadcast element."""
        if p.kind == 'v':
            v, i = self.v, p.idx
            return (lambda: v[i]) if n == 64 else (lambda: v[i][:n])
        load, a = self.load, p.address
        if p.bcast: b = p.bcast; r = n // b; return lambda: load(a(), b) * r
        return lambda: load(a(), n)

    def _vput(self, p, n, esize=8, vex=True, mask=None, zero=False):
        """A closure that writes n bytes to a vector register (the rest cleared, or kept by the SSE forms) or to memory."""
        v, k = self.v, self.k
        if p.kind == 'm':
            store, a = self.store, p.address
            if mask is None: return lambda b: store(a(), b)
            def put(b):
                at, m = a(), k[mask]; buf, o = self._at(at, n); old = bytes(buf[o:o + n])
                store(at, b''.join((b if m >> j // esize & 1 else old)[j:j + esize] for j in range(0, n, esize)))
            return put
        i = p.idx; pad = bytes(64 - n)
        if not vex:
            def put(b): v[i] = b + v[i][n:]
        elif mask is not None:
            clear = bytes(64)
            def put(b):
                m = k[mask]; old = clear if zero else v[i]
                v[i] = b''.join((b if m >> j // esize & 1 else old)[j:j + esize] for j in range(0, n, esize)) + pad
        else:
            def put(b): v[i] = b + pad
        return put

    # ---- decoding

    def _decode(self, addr):
        buf, o = self._at(addr, 16)
        i = next(self._cs.disasm(bytes(buf[o:o + 16]), addr), None)
        if i is None: raise Error(f'cannot disassemble the instruction at {addr:#x}')
        m, text = i.mnemonic, i.op_str
        m = re.sub(r'^(notrack|bnd|rep|repz|repne|data16) ', '', m)
        ops = [self._operand(i, x) for x in i.operands]
        t = re.search(r'\{k([1-7])\}', text); mask = int(t[1]) if t else None; zero = '{z}' in text
        if mask is not None:        # the write mask is an operand of its own, after the first
            ops.pop(next(j for j, p in enumerate(ops) if p.kind == 'k' and p.idx == mask and (j or m.startswith('vscatter'))))
        t = re.search(r'\{1to(\d+)\}', text)
        d = _Decoder(self, m, ops, mask, zero, int(t[1]) if t else 0, i)
        run = d.build()
        ar = [r for p in ops if p.kind == 'm' and m != 'lea' for r in p.regs]
        ld, st = d.load, d.store
        return (Insn(addr, i.size, m, text, tuple(dict.fromkeys(ar)), tuple(dict.fromkeys(d.reads)), tuple(dict.fromkeys(d.writes)),
                     d.cls, ld, st, d.cond), run, addr + i.size)

    def decode(self, addr):
        c = self._code.get(addr)
        if c is None: c = self._code[addr] = self._decode(addr)
        return c[0]


def reg(p): return {'r': 'r', 'v': 'v', 'k': 'k'}[p.kind] + str(p.idx)


class _Decoder:
    """Builds the closure of one instruction, and what the core model needs to know of it."""

    def __init__(self, emu, m, ops, mask, zero, bcast, insn):
        self.e, self.m, self.ops, self.mask, self.zero, self.nb, self.insn = emu, m, ops, mask, zero, bcast, insn
        self.vex = m[0] == 'v'; self.name = m[1:] if self.vex else m
        self.reads, self.writes, self.cls, self.load, self.store, self.cond = [], [], None, None, None, False
        self.n = max([p.size for p in ops if p.kind == 'v'] + [p.vindex[1] for p in ops if p.vindex], default=0)
        if self.n and re.match(r'cvt', self.name) and ops[-1].kind == 'm':      # a narrowing conversion of a longer memory operand
            wide = 8 if re.match(r'cvtt?pd2|cvtu?qq2', self.name) else 4
            self.n = max(self.n, bcast * wide or ops[-1].size)

    def build(self):
        ops = self.ops
        run = self.integer() or self.vector()
        if run is None: raise Error(f'the emulator does not know {self.m} {self.insn.op_str}')
        if self.n == 64 and self.cls in ('divd', 'divs', 'sqrtd', 'sqrts', 'cvtw'): self.cls += 'z'
        vec = any(p.kind in 'vk' for p in ops)
        for j, p in enumerate(ops):
            if p.kind == 'm' and self.m != 'lea' and self.cls != 'nop':
                if self.wmem and j == 0:
                    self.store = 'v' if vec else 'i'
                    if self.wmem == 2: self.load = self.store
                else: self.load = 'v' if vec else 'i'
        return run

    wmem = 0        # the first operand, if memory, is written (1), and read (2)

    def uses(self, reads=(), writes=(), flags=''):
        """Record operands read and written; flags: r and w."""
        self.reads += [reg(p) for p in reads if p.kind in 'rvk']; self.writes += [reg(p) for p in writes if p.kind in 'rvk']
        for p in writes:
            if p.kind == 'r' and p.size < 4: self.reads.append(reg(p))       # the rest of the register is kept
        for p in reads: self.reads += [f'v{p.vindex[0]}'] if p.vindex else []
        if 'r' in flags: self.reads.append('flags')
        if 'w' in flags: self.writes.append('flags')

    # ---- general instructions

    def integer(self):
        m, ops, e = self.m, self.ops, self.e; g, f, k = e.g, e.f, e.k; get, put = e._get, e._put
        self.cls = 'alu'
        if any(p.kind == 'v' for p in ops): return None
        n = ops[0].size if ops else 0; bits = 8 * n; M = (1 << bits) - 1; top = bits - 1
        def logic_flags(r, cf=0, of=0): f[:] = cf, r == 0, r >> top, of, PARITY[r & 255]
        if m in ('nop', 'endbr64', 'vzeroupper', 'pause', 'mfence', 'lfence'):
            self.cls = 'nop'
            if m != 'vzeroupper': return lambda: None
            def run():
                for i in range(16): e.v[i] = e.v[i][:16] + bytes(48)
            return run
        if m in ('mov', 'movabs'):
            d, s = ops; self.wmem = 1; self.uses([s], [d]); a, b = get(s, n), put(d)
            self.cls = 'mov' if s.kind == d.kind == 'r' and n >= 4 else 'movi' if s.kind == 'i' else 'move'
            return lambda: b(a())
        if m in ('add', 'sub', 'cmp', 'and', 'or', 'xor', 'test', 'adc', 'sbb'):
            d, s = ops; a, b = get(d), get(s, n); w = m not in ('cmp', 'test'); c = put(d) if w else lambda x: None; self.wmem = 2 * w
            same = d.kind == s.kind == 'r' and d.idx == s.idx and d.shift == s.shift
            if same and m in ('xor', 'sub') and n >= 4: self.uses([], [d], 'w'); self.cls = 'zero'
            elif same and m == 'sbb': self.uses([], [d], 'rw')
            else: self.uses([d, s], [d] * w, 'rw' if m in ('adc', 'sbb') else 'w')
            if m in ('and', 'test', 'or', 'xor'):
                h = LOGIC[{'test': 'and'}.get(m, m)]
                def run(): r = h(a(), b()); c(r); logic_flags(r)
                return run
            if m in ('add', 'adc'):
                carry = m == 'adc'
                def run():
                    x, y = a(), b(); r = x + y + (carry and f[CF]); q = r & M; c(q)
                    f[:] = r >> bits, q == 0, q >> top, ((x ^ q) & (y ^ q)) >> top, PARITY[q & 255]
                return run
            borrow = m == 'sbb'
            def run():
                x, y = a(), b(); r = x - y - (borrow and f[CF]); q = r & M; c(q)
                f[:] = r < 0, q == 0, q >> top, ((x ^ y) & (x ^ q)) >> top, PARITY[q & 255]
            return run
        if m in ('inc', 'dec', 'neg', 'not'):
            d, = ops; a, c = get(d), put(d); self.wmem = 2; self.uses([d], [d], 'w' * (m != 'not')); mid = 1 << top
            if m == 'not': return lambda: c(a() ^ M)
            def run():
                x = a(); r = (x + 1 if m == 'inc' else x - 1 if m == 'dec' else -x) & M; c(r)
                f[:] = f[CF] if m != 'neg' else x != 0, r == 0, r >> top, r == (mid - 1 if m == 'dec' else mid), PARITY[r & 255]
            return run
        if m == 'lea':
            d, s = ops; c = put(d); a = s.address; self.uses([], [d]); self.reads += s.regs; self.cls = 'lea'
            return lambda: c(a() & M)
        if m in ('movzx', 'movsx', 'movsxd', 'cdqe', 'cwde'):
            if not ops: d = s = Op(); d.kind = 'r'; d.idx = d.shift = 0; d.vindex = None; d.regs = (); d.size = 8 if m == 'cdqe' else 4; ns = d.size // 2
            else: d, s = ops; ns = s.size
            a, c = get(s, ns), put(d); self.uses([s], [d]); D = (1 << 8 * d.size) - 1; h = 1 << 8 * ns - 1; self.cls = 'alu' if s.kind == 'r' else 'move'
            return (lambda: c(a())) if m == 'movzx' else lambda: c((a() ^ h) - h & D)
        if m in ('cdq', 'cqo'):
            w = 32 if m == 'cdq' else 64; self.reads += ['r0']; self.writes += ['r2']
            def run(): g[2] = (1 << w) - 1 if g[0] >> w - 1 & 1 else 0
            return run
        if m in ('shl', 'sal', 'shr', 'sar', 'rol', 'ror'):
            d = ops[0]; one = Op(); one.kind = 'i'; one.value = 1; s = ops[1] if len(ops) > 1 else one
            a, b, c = get(d), get(s, 1), put(d); self.wmem = 2; self.cls = 'shift'; cm = 63 if n == 8 else 31
            self.uses([d, s], [d], 'w' if s.kind == 'i' else 'rw')       # a count of 0 keeps the flags
            def run():
                x, q = a(), b() & cm
                if not q: return
                if m in ('shl', 'sal'): r = x << q; cf = r >> bits & 1; r &= M; of = r >> top ^ cf
                elif m == 'shr': r = x >> q; cf = x >> q - 1 & 1; of = x >> top
                elif m == 'sar': y = x - (x >> top << bits); r = y >> q & M; cf = y >> q - 1 & 1; of = 0
                else:
                    q %= bits; r = (x << q | x >> bits - q if m == 'rol' else x >> q | x << bits - q) & M
                    f[CF] = r & 1 if m == 'rol' else r >> top; c(r); return
                c(r); f[:] = cf, r == 0, r >> top, of, PARITY[r & 255]
            return run
        if m in ('shld', 'shrd'):
            d, s, t = ops; a, b, q_, c = get(d), get(s), get(t, 1), put(d); self.wmem = 2; self.cls = 'shld'; self.uses(ops, [d], 'w')
            def run():
                x, y, q = a(), b(), q_() & (63 if n == 8 else 31)
                if not q: return
                r = (x << q | y >> bits - q if m == 'shld' else x >> q | y << bits - q) & M
                c(r); logic_flags(r, x >> (bits - q if m == 'shld' else q - 1) & 1)
            return run
        if m in ('shlx', 'shrx', 'sarx', 'rorx', 'bzhi', 'bextr', 'andn'):
            d, x_, y_ = ops; a, b, c = get(x_), get(y_, {'andn': n, 'bextr': 2}.get(m, 1)), put(d); self.uses([x_, y_], [d], 'w' * (m in ('bzhi', 'bextr', 'andn')))
            self.cls = 'alu' if m == 'andn' else 'shift'; cm = 63 if n == 8 else 31
            if m == 'andn':
                def run(): r = ~a() & b() & M; c(r); logic_flags(r)
            elif m == 'bzhi':
                def run(): x, q = a(), b(); r = x if q >= bits else x & (1 << q) - 1; c(r); logic_flags(r, q >= bits)
            elif m == 'bextr':
                def run(): q = b(); r = a() >> (q & 255) & (1 << (q >> 8)) - 1; c(r); logic_flags(r)
            else:
                def run():
                    x, q = a(), b() & cm
                    c((x << q if m == 'shlx' else x >> q if m == 'shrx' else x - (x >> top << bits) >> q if m == 'sarx' else x >> q | x << bits - q) & M)
            return run
        if m in ('bt', 'bts', 'btr', 'btc'):
            d, s = ops; w = m != 'bt'; a, b = get(d), get(s, n); c = put(d) if w else None; self.wmem = 2 * w; self.uses([d, s], [d] * w, 'w')
            self.cls = 'shift'
            if d.kind == 'm' and s.kind != 'i': return None
            def run():
                x, q = a(), 1 << b() % bits; f[CF] = x & q != 0
                if w: c(x | q if m == 'bts' else x & ~q if m == 'btr' else x ^ q)
            return run
        if m in ('mul', 'imul', 'mulx'):
            sg = lambda x: x - (x >> top << bits); self.cls = 'imul'
            if m == 'mulx':
                h, l, s = ops; a, ph, pl = get(s), put(h), put(l); self.uses([s], [h, l]); self.reads.append('r2'); self.cls = 'mulwide'
                def run(): r = a() * (g[2] & M); pl(r & M); ph(r >> bits)
                return run
            if len(ops) == 1:
                s, = ops; a = get(s); self.uses([s], [], 'w'); self.reads.append('r0'); self.writes += ['r0', 'r2']; self.cls = 'mulwide'
                if n < 4: return None
                def run():
                    r = a() * (g[0] & M) if m == 'mul' else sg(a()) * sg(g[0] & M)
                    g[0], g[2] = r & M, r >> bits & M; f[CF] = f[OF] = g[2] != (0 if m == 'mul' else M * (g[0] >> top))
                return run
            d, x_, y_ = ops if len(ops) == 3 else (ops[0], *ops); a, b, c = get(x_), get(y_, n), put(d); self.uses([x_, y_], [d], 'w')
            def run(): r = sg(a()) * sg(b()); q = r & M; c(q); f[CF] = f[OF] = sg(q) != r
            return run
        if m in ('div', 'idiv'):
            s, = ops; a = get(s); self.uses([s], [], 'w'); self.reads += ['r0', 'r2']; self.writes += ['r0', 'r2']; self.cls = 'idiv'
            if n < 4: return None
            def run():
                y, x = a(), (g[2] & M) << bits | g[0] & M
                if m == 'idiv': y -= y >> top << bits; x -= x >> 2 * bits - 1 << 2 * bits
                q = abs(x) // abs(y); q = -q if (x < 0) != (y < 0) else q; g[0], g[2] = q & M, x - q * y & M
            return run
        if m in ('bsf', 'bsr', 'tzcnt', 'lzcnt', 'popcnt', 'blsr', 'blsi', 'blsmsk', 'bswap'):
            d, s = ops if len(ops) == 2 else ops * 2; a, c = get(s), put(d); self.uses([s] + [d] * (m[:2] == 'bs'), [d], 'w' * (m != 'bswap'))
            if m in ('bsf', 'bsr'): self.cls = 'bsr'
            def run():
                x = a()
                if m == 'bswap': return c(int.from_bytes(x.to_bytes(n, 'little'), 'big'))
                if m in ('bsf', 'bsr') and not x: f[ZF] = True; return
                r = ((x & -x).bit_length() - 1 if m == 'bsf' or m == 'tzcnt' and x else x.bit_length() - 1 if m == 'bsr' else bits if m == 'tzcnt' else
                     bits - x.bit_length() if m == 'lzcnt' else bin(x).count('1') if m == 'popcnt' else
                     x & x - 1 if m == 'blsr' else x & -x if m == 'blsi' else (x ^ x - 1) & M)
                c(r); logic_flags(r, x == 0 if m != 'blsi' else x != 0)
                if m in ('bsf', 'bsr'): f[ZF] = False
            return run
        if m.startswith('cmov'):
            d, s = ops; t, a, b, c = CC[m[4:]], get(d), get(s, n), put(d); self.uses([d, s], [d], 'r'); self.cls = 'cmov'
            def run(): x = b(); c(x if t(f) else a())
            return run
        if m.startswith('set'):
            t, c = CC[m[3:]], put(ops[0]); self.wmem = 1; self.uses([], ops, 'r'); self.cls = 'setcc'
            return lambda: c(1 if t(f) else 0)
        if m == 'xchg' and all(p.kind == 'r' for p in ops):
            d, s = ops; a, b, c, h = get(d), get(s), put(d), put(s); self.uses(ops, ops)
            def run(): x, y = a(), b(); c(y); h(x)
            return run
        if m in ('push', 'pop'):
            p, = ops; self.uses([p] * (m == 'push'), [p] * (m == 'pop')); self.cls = 'move'       # the stack engine tracks rsp
            if m == 'push':
                a = get(p, 8); self.store = 'i'
                def run(): x = a(); g[RSP] -= 8; e.store(g[RSP], x.to_bytes(8, 'little'))
            else:
                c = put(p); self.load = 'i'
                def run(): x = e.load(g[RSP], 8); g[RSP] += 8; c(int.from_bytes(x, 'little'))
            return run
        if m == 'ret':
            self.cls = 'jump'; self.load = 'i'
            def run(): x = e.load(g[RSP], 8); g[RSP] += 8; return int.from_bytes(x, 'little')
            return run
        if m in ('call', 'jmp'):
            p, = ops; self.cls = 'jump'; self.uses([p]); a = get(p, 8); nxt = self.insn.address + self.insn.size
            if m == 'jmp': return a
            self.store = 'i'
            def run(): t = a(); g[RSP] -= 8; e.store(g[RSP], nxt.to_bytes(8, 'little')); return t
            return run
        if m[0] == 'j' and m[1:] in CC:
            t, x = CC[m[1:]], ops[0].value & M64; self.cls = 'jcc'; self.cond = True; self.reads.append('flags')
            return lambda: x if t(f) else None
        if m in ('ldmxcsr', 'stmxcsr', 'vldmxcsr', 'vstmxcsr'):
            p, = ops; self.cls = m.lstrip('v'); a = p.address
            if 'st' in m: self.wmem = 1; self.reads.append('mxcsr'); return lambda: e.store(a(), e.mxcsr.to_bytes(4, 'little'))
            self.writes.append('mxcsr')
            return lambda: e._rounding(int.from_bytes(e.load(a(), 4), 'little'))
        t = re.fullmatch(r'k(mov|and|andn|or|xor|xnor|not|add|ortest|test|shiftl|shiftr|unpck)(b|w|d|q|bw|wd|dq)', m)
        if t:
            o, w = t[1], {'b': 8, 'w': 16, 'd': 32, 'q': 64, 'bw': 8, 'wd': 16, 'dq': 32}[t[2]]; W = (1 << w) - 1
            if o == 'mov':
                d, s = ops; self.wmem = 1; self.uses([s], [d]); a = get(s, w // 8)
                self.cls = 'kmov' if d.kind == s.kind else 'k2r' if d.kind == 'r' else 'r2k' if s.kind == 'r' else 'move'
                if d.kind != 'k': c = put(d, None if d.kind == 'r' else w // 8); return lambda: c(a())
                i = d.idx
                def run(): k[i] = a()
                return run
            if o in ('ortest', 'test'):
                a, b = (get(p, w // 8) for p in ops); self.uses(ops, [], 'w'); self.cls = 'ktest'
                def run():
                    x, y = a(), b()
                    f[:] = ((x | y) == W, (x | y) == 0, 0, 0, 0) if o == 'ortest' else (~x & y == 0, x & y == 0, 0, 0, 0)
                return run
            d, *s = ops; i = d.idx; same = len(s) == 2 and s[0].kind == s[1].kind == 'k' and s[0].idx == s[1].idx and o in ('xor', 'xnor')
            self.uses([] if same else s, [d]); a = get(s[0], 8); b = get(s[-1], 8); self.cls = 'zero' if same else 'klogic'
            h = {'and': lambda x, y: x & y, 'andn': lambda x, y: ~x & y, 'or': lambda x, y: x | y, 'xor': lambda x, y: x ^ y,
                 'xnor': lambda x, y: ~(x ^ y), 'not': lambda x, y: ~x, 'add': lambda x, y: x + y, 'shiftl': lambda x, y: x << (y & 255),
                 'shiftr': lambda x, y: (x & W) >> (y & 255), 'unpck': lambda x, y: (x & W) << w | y & W}[o]
            Z = (1 << 2 * w) - 1 if o == 'unpck' else W
            def run(): k[i] = h(a(), b()) & Z
            return run
        return None

    # ---- vector instructions

    def vector(self):
        e, m, ops, n, vex = self.e, self.name, self.ops, self.n, self.vex
        if not n: return None
        self.cls = None; mask, zero = self.mask, self.zero; v, k, f = e.v, e.k, e.f; B = e._bytes

        def three():
            """dst, src1, src2 of the VEX and the SSE forms."""
            return ops[:3] if vex and len([p for p in ops if p.kind != 'i']) > 2 else [ops[0], ops[0], ops[1]]

        def out(esize, size=n, dst=None, kept=False):
            """The writer of the destination, and the dependence on it that a merging mask makes."""
            d = dst or ops[0]
            if d.kind == 'v': self.uses([d] * (kept or mask is not None and not zero or not vex and size < 16), [d])
            if mask is not None: self.reads.append(f'k{mask}')
            return e._vput(d, size, esize, vex, mask, zero)

        def src(p, size=n, esize=0):
            if p.kind == 'm' and self.nb: p.bcast = size // self.nb if esize == 0 else esize
            self.uses([p]); return B(p, size)

        def imm(): return ops[-1].value & 255

        def to_k(esize, test, a, b, c):
            """A comparison into a mask register."""
            d = ops[0].idx; self.uses([], [ops[0]]); self.cls = 'kcmp'
            if mask is not None: self.reads.append(f'k{mask}')
            def run():
                r = 0
                for j, (x, y) in enumerate(zip(unpack(c, a()), unpack(c, b()))):
                    if test(x, y): r |= 1 << j
                k[d] = r & k[mask] if mask is not None else r
            return run

        def lanes(c, fn, *srcs, rc=None):
            """One element of the result from those of the sources."""
            p = out(SIZE[rc or c]); q = rc or c
            if len(srcs) == 1: a, = srcs; return lambda: p(pack(q, [fn(x) for x in unpack(c, a())]))
            if len(srcs) == 2: a, b = srcs; return lambda: p(pack(q, [fn(x, y) for x, y in zip(unpack(c, a()), unpack(c, b()))]))
            return lambda: p(pack(q, [fn(*x) for x in zip(*(unpack(c, s()) for s in srcs))]))

        def bits(fn, *srcs):
            p = out(self.esize)
            return lambda: p(fn(*(int.from_bytes(s(), 'little') for s in srcs)).to_bytes(n, 'little', signed=False))

        def watch(c, fn):
            """fn, an operation on numbers of the format c, noting the subnormal ones and those that underflow to zero."""
            t = NORMAL[c]; product = re.match('mul|div', m)
            def h(*x):
                r = fn(*x)
                if -t < r < t and (r or product and all(x) and abs(x[-1]) != math.inf) or any(-t < y < t and y for y in x): e.sub = True
                return r
            return h

        self.esize = 8
        # ---- floating point
        t = re.fullmatch(r'(add|sub|mul|div|min|max|sqrt)([ps])([ds])', m)
        if t:
            o, c, w = t[1], 'd' if t[3] == 'd' else 'f', 8 if t[3] == 'd' else 4
            self.cls = {'add': 'fadd', 'sub': 'fadd', 'mul': 'fmul', 'min': 'fminmax', 'max': 'fminmax'}.get(o) or o + t[3]
            op = _sqrt if o == 'sqrt' else BIN[o]
            if self.cls != 'fminmax': op = watch(c, op)
            if t[2] == 'p':
                if o == 'sqrt': return lanes(c, op, src(ops[1], n, w * bool(self.nb)))
                _, x, y = three(); return lanes(c, op, src(x), src(y, n, w * bool(self.nb)))
            d, x, y = three(); h = (lambda a, b: op(b)) if o == 'sqrt' else op
            return self.scalar(d, x, y, c, w, lambda a, b: h(unpack(c, a)[0], unpack(c, b)[0]), out, src)
        t = re.fullmatch(r'f(n?)m(add|sub)(132|213|231)([ps])([ds])', m)
        if t:
            c, w = ('d', 8) if t[5] == 'd' else ('f', 4); size = n if t[4] == 'p' else w; self.cls = 'fma'; f1 = _fma if c == 'd' else _fmaf
            s = [src(ops[0], size), src(ops[1], size), src(ops[2], size, w * bool(self.nb))]
            a, b, z = {'132': (s[0], s[2], s[1]), '213': (s[1], s[0], s[2]), '231': (s[1], s[2], s[0])}[t[3]]
            neg, sub = bool(t[1]), t[2] == 'sub'
            fn = ((lambda x, y, q: f1(-x, y, -q)) if neg and sub else (lambda x, y, q: f1(-x, y, q)) if neg else
                  (lambda x, y, q: f1(x, y, -q)) if sub else f1)
            if t[4] == 'p': return lanes(c, fn, a, b, z)
            p = out(16, 16); i = ops[0].idx
            if mask is not None: p = self.low(p, w)
            return lambda: p(pack(c, [fn(unpack(c, a())[0], unpack(c, b())[0], unpack(c, z())[0])]) + v[i][w:16])
        t = re.fullmatch(r'(and|andn|or|xor)p([ds])', m) or re.fullmatch(r'p(and|andn|or|xor)([dq]?)', m)
        if t:
            _, x, y = three(); self.cls = 'vlogic'; self.esize = 8 if t[2] in ('d', 'q') and t[0][-1] in ('q',) or t[0].endswith('pd') else 4
            if x.kind == y.kind == 'v' and x.idx == y.idx and 'xor' in m: self.cls = 'zero'; p = out(8); return lambda: p(bytes(n))
            a, b = src(x), src(y, n, self.esize * bool(self.nb)); h = LOGIC[t[1]]; full = (1 << 8 * n) - 1
            return bits(lambda q, r: h(q, r) & full, a, b)
        t = re.fullmatch(r'cmp(\w*?)([ps])([ds])', m)
        if t:
            c, w = ('d', 8) if t[3] == 'd' else ('f', 4); h = PRED[t[1] or imm() & 31]; size = n if t[2] == 'p' else w
            x, y = (ops[1], ops[2]) if vex else ops[:2]
            a, b = src(x, size), src(y, size, w * bool(self.nb)); self.cls = 'fcmp'
            if ops[0].kind == 'k': return to_k(w, h, a, b, c)
            ones = b'\xff' * w; none = bytes(w)
            if t[2] == 'p':
                p = out(w); return lambda: p(b''.join(ones if h(q, r) else none for q, r in zip(unpack(c, a()), unpack(c, b()))))
            p = out(16, 16); i = x.idx; self.uses([x])
            return lambda: p((ones if h(unpack(c, a())[0], unpack(c, b())[0]) else none) + v[i][w:16])
        t = re.fullmatch(r'u?comis([ds])', m)
        if t:
            c, w = ('d', 8) if t[1] == 'd' else ('f', 4); a, b = src(ops[0], w), src(ops[1], w); self.uses([], [], 'w'); self.cls = 'comi'
            def run():
                x, y = unpack(c, a())[0], unpack(c, b())[0]
                f[:] = (1, 1, 0, 0, 1) if x != x or y != y else (x < y, x == y, 0, 0, 0)
            return run
        t = re.fullmatch(r'(?:round|rndscale)([ps])([ds])', m)
        if t:
            c, w = ('d', 8) if t[2] == 'd' else ('f', 4); q = imm(); self.cls = 'fround'
            k = 2.0 ** (q >> 4)     # rndscale: to a multiple of 1/k
            h = lambda x: _round(x * k, e.mxcsr >> 13 & 3 if q & 4 else q & 3) / k
            if t[1] == 'p': return lanes(c, h, src(ops[1], n, w * bool(self.nb)))
            d, x, y = ops[:3] if vex else (ops[0], ops[0], ops[1])
            return self.scalar(d, x, y, c, w, lambda a, b: h(unpack(c, b)[0]), out, src)
        # ---- conversions
        t = re.fullmatch(r'cvt(t?)([ps])([ds])2(u?)(dq|qq|si)', m)
        if t:
            c, w = ('d', 8) if t[3] == 'd' else ('f', 4)
            def conv(size, u):
                lo, hi = (0, 1 << 8 * size) if u else (-1 << 8 * size - 1, 1 << 8 * size - 1); bad = (1 << 8 * size) - 1 if u else lo
                def h(x):
                    if x != x or abs(x) == math.inf: return bad
                    r = int(_round(x, 3 if t[1] else e.mxcsr >> 13 & 3))
                    return r if lo <= r < hi else bad
                return h
            if t[5] == 'si':
                d = ops[0]; a = src(ops[1], w); h = conv(d.size, t[4]); p = e._put(d); M = (1 << 8 * d.size) - 1; self.uses([], [d]); self.cls = 'f2r'
                return lambda: p(h(unpack(c, a())[0]) & M)
            r = ('Q' if t[4] else 'q') if t[5] == 'qq' else 'I' if t[4] else 'i'; z = SIZE[r]; h = conv(z, t[4]); size = ops[0].size
            cnt = min(size // z, n // w); a = src(ops[1], cnt * w, w * bool(self.nb)); p = out(z, size); self.cls = 'cvti' if w == z else 'cvtw'
            return lambda: p(pack(r, [h(x) for x in unpack(c, a())]).ljust(size, b'\0'))
        t = re.fullmatch(r'cvt(u?)(dq|qq)2p([ds])[xyz]?', m)
        if t:
            i = {'dq': 'i', 'qq': 'q'}[t[2]]; i = i.upper() if t[1] else i; c = 'd' if t[3] == 'd' else 'f'; w, z = SIZE[i], SIZE[c]
            size = ops[0].size; cnt = min(n // w, size // z); a = src(ops[1], cnt * w, w * bool(self.nb)); p = out(z, size)
            self.cls = 'cvti' if w == z else 'cvtw'; h = _from_int if c == 'd' else _odd
            return lambda: p(pack(c, [h(x) for x in unpack(i, a())]).ljust(size, b'\0'))
        t = re.fullmatch(r'cvt(u?)si2s([ds])[lq]?', m)
        if t:
            c, w = ('d', 8) if t[2] == 'd' else ('f', 4); d, x, s = ops if vex else (ops[0], ops[0], ops[1])
            z = s.size; a = e._get(s, z); top = 8 * z - 1; h = _from_int if c == 'd' else _odd; p = out(16, 16); self.uses([x, s]); i = x.idx; self.cls = 'r2f'
            def run(): q = a(); p(pack(c, [h(q if t[1] else q - (q >> top << top + 1))]) + v[i][w:16])
            return run
        if m in ('cvtss2sd', 'cvtsd2ss'):
            d, x, y = ops[:3] if vex else (ops[0], ops[0], ops[1]); a, r = ('f', 'd') if m == 'cvtss2sd' else ('d', 'f'); self.cls = 'cvtf'
            b = src(y, SIZE[a]); p = out(16, 16); self.uses([x]); i = x.idx; w = SIZE[r]
            if mask is not None: p = self.low(p, w)
            return lambda: p(pack(r, unpack(a, b())) + v[i][w:16])
        t = re.fullmatch(r'cvtp(s2pd|d2ps)[xyz]?', m)
        if t:
            a, r = ('f', 'd') if t[1] == 's2pd' else ('d', 'f'); size = ops[0].size; cnt = min(n // 8, size // SIZE[r]); w = SIZE[a]
            s = src(ops[1], cnt * w, w * bool(self.nb)); p = out(SIZE[r], size); self.cls = 'cvtw'
            return lambda: p(pack(r, unpack(a, s())).ljust(size, b'\0'))
        # ---- moves
        t = re.fullmatch(r'mov(?:[au]p[ds]|dq[au](8|16|32|64)?|ntp[ds]|ntdq|ntdqa)|lddqu', m)
        if t:
            d, s = ops; w = int(t[1]) // 8 if t[1] else 8 if m.endswith('pd') else 4; self.wmem = 1; a = src(s); p = out(w)
            self.cls = ('move' if 'm' in d.kind + s.kind else 'mov') if mask is None else 'vblendm'
            return lambda: p(a())
        t = re.fullmatch(r'movs([ds])', m)
        if t:
            w = 8 if t[1] == 'd' else 4; self.wmem = 1
            if ops[0].kind == 'm': a = src(ops[1], w); p = out(w, w); self.cls = 'move'; return lambda: p(a())
            if ops[1].kind == 'm':
                a = src(ops[1], w); self.cls = 'move'; p = e._vput(ops[0], 16, 16, vex); self.uses([], [ops[0]]); i = ops[0].idx; pad = bytes(16 - w)
                if mask is None: return lambda: p(a() + pad)
                self.reads += [f'k{mask}'] + [f'v{i}'] * (not zero); self.cls = 'vblendm'
                return lambda: p((a() if k[mask] & 1 else bytes(w) if zero else v[i][:w]) + pad)
            d, x, y = ops if len(ops) == 3 else (ops[0], ops[0], ops[1]); a, b = src(x, 16), src(y, w); self.uses([], [d]); self.cls = 'vshuf'
            p = e._vput(d, 16, 16, vex); i = d.idx
            if mask is None: return lambda: p(b() + a()[w:])
            self.reads += [f'k{mask}'] + [f'v{i}'] * (not zero); self.cls = 'vblendm'
            return lambda: p((b() if k[mask] & 1 else bytes(w) if zero else v[i][:w]) + a()[w:])
        if m in ('movd', 'movq'):
            d, s = ops; w = 8 if m == 'movq' else 4; self.wmem = 1
            if d.kind != 'v':
                a = src(s, w); self.uses([], [d]); self.cls = 'v2r' if d.kind == 'r' else 'move'; p = e._put(d, w)
                return lambda: p(int.from_bytes(a(), 'little'))
            self.uses([s], [d]); a = e._get(s, w); p = e._vput(d, 16, 16, vex); self.cls = 'r2v' if s.kind == 'r' else 'vshuf' if s.kind == 'v' else 'move'
            return lambda: p(a().to_bytes(16, 'little'))
        if m in ('movddup', 'movshdup', 'movsldup'):
            self.cls = 'vshuf'; w = 8 if m == 'movddup' else 4; a = src(ops[1], 8 if w == 8 and n == 16 else n); p = out(w)
            if w == 8: return lambda: p(b''.join(b[j:j + 8] * 2 for b in (a(),) for j in range(0, n, 16)))
            h = 4 * (m == 'movshdup'); return lambda: p(b''.join(b[j + h:j + h + 4] * 2 for b in (a(),) for j in range(0, n, 8)))
        if m in ('movlhps', 'movhlps'):
            d, x, y = three(); a, b = src(x, 16), src(y, 16); p = out(16, 16); self.cls = 'vshuf'
            return (lambda: p(a()[:8] + b()[:8])) if m == 'movlhps' else lambda: p(b()[8:] + a()[8:])
        t = re.fullmatch(r'mov([lh])p[ds]', m)
        if t:
            h = 8 * (t[1] == 'h')
            if ops[0].kind == 'm': self.wmem = 1; a = src(ops[1], 16); p = out(8, 8); self.cls = 'move'; return lambda: p(a()[h:h + 8])
            d, x, y = three(); a, b = src(x, 16), src(y, 8); p = out(16, 16); self.cls = 'vshuf'
            return (lambda: p(a()[:8] + b())) if h else lambda: p(b() + a()[8:])
        t = re.fullmatch(r'(movmskp[ds]|pmovmskb)', m)
        if t:
            c = {'d': 'Q', 's': 'I', 'b': 'B'}[m[-1]]; a = src(ops[1], ops[1].size); s = 8 * SIZE[c] - 1; p = e._put(ops[0]); self.uses([], [ops[0]]); self.cls = 'movmsk'
            return lambda: p(sum(1 << j for j, x in enumerate(unpack(c, a())) if x >> s))
        t = re.fullmatch(r'pmovm2([bwdq])', m)
        if t: c = SIGNED[t[1]]; q = ops[1].idx; self.uses([ops[1]]); p = out(8); self.cls = 'r2v'; return lambda: p(pack(c, [-(k[q] >> j & 1) for j in range(n // SIZE[c])]))
        t = re.fullmatch(r'pmov([bwdq])2m', m)
        if t: a = src(ops[1]); z = lambda: bytes(n); return to_k(0, lambda x, y: x < 0, a, z, SIGNED[t[1]])
        # ---- integer arithmetic
        t = re.fullmatch(r'p(add|sub|mull|cmpeq|cmpgt|mins|minu|maxs|maxu|sllv|srlv|srav|mulh|mulhu|avg)([bwdq])', m) if m != 'pmulhuw' else None
        if t:
            o, c = t[1], t[2]; z = {'b': 1, 'w': 2, 'd': 4, 'q': 8}[c]; w = 8 * z; M = (1 << w) - 1; _, x, y = three()
            if ops[0].kind == 'k': x, y = ops[1], ops[2]
            same = x.kind == y.kind == 'v' and x.idx == y.idx
            a, b = (lambda: bytes(n),) * 2 if same and o in ('cmpeq', 'cmpgt', 'sub') and ops[0].kind == 'v' else (src(x), src(y, n, z * bool(self.nb)))
            U, S = UNSIGNED[c], SIGNED[c]
            if ops[0].kind == 'k': return to_k(z, IPRED[o[3:]], a, b, S)
            self.cls = ('zero' if same and o in ('cmpgt', 'sub') else 'one' if same and o == 'cmpeq' else 'vmul' if o == 'mull' else
                        'vshift' if o[-1] == 'v' else 'vint')
            if o in ('mins', 'maxs', 'cmpgt', 'srav'):
                h = {'mins': min, 'maxs': max, 'cmpgt': lambda q, r: -(q > r), 'srav': lambda q, r: q >> min(r & M, w - 1)}[o]
                return lanes(S, h, a, b)
            h = {'add': lambda q, r: q + r & M, 'sub': lambda q, r: q - r & M, 'mull': lambda q, r: q * r & M, 'cmpeq': lambda q, r: M if q == r else 0,
                 'minu': min, 'maxu': max, 'sllv': lambda q, r: q << r & M if r < w else 0, 'srlv': lambda q, r: q >> r if r < w else 0}.get(o)
            return h and lanes(U, h, a, b)
        if m in ('pmuludq', 'pmuldq'):
            _, x, y = three(); a, b = src(x), src(y, n, 8 * bool(self.nb)); self.cls = 'vmul'
            if m == 'pmuludq': return lanes('Q', lambda q, r: (q & M32) * (r & M32), a, b)
            s = lambda q: (q & M32 ^ 1 << 31) - (1 << 31); return lanes('q', lambda q, r: s(q) * s(r), a, b)
        t = re.fullmatch(r'p(sll|srl|sra)([wdq])', m)
        if t:
            o, c = t[1], t[2]; z = {'w': 2, 'd': 4, 'q': 8}[c]; w = 8 * z; M = (1 << w) - 1; s = ops[-1]; self.cls = 'vshift'
            a = src(ops[1] if len(ops) == 3 else ops[0], n, z * bool(self.nb)); C = SIGNED[c] if o == 'sra' else UNSIGNED[c]
            if s.kind == 'i': q0 = s.value & 255; cnt = lambda: q0
            else: self.uses([s]); b = B(s, 16); cnt = lambda: int.from_bytes(b()[:8], 'little')
            p = out(z)
            def run():
                q = cnt(); x = unpack(C, a())
                p(pack(C, [y >> min(q, w - 1) for y in x] if o == 'sra' else [0] * len(x) if q >= w else
                       [y << q & M for y in x] if o == 'sll' else [y >> q for y in x]))
            return run
        if m in ('pslldq', 'psrldq'):
            a = src(ops[1] if len(ops) == 3 else ops[0]); q = min(imm(), 16); p = out(16); pad = bytes(q); self.cls = 'vshuf'
            return lambda: p(b''.join(pad + x[j:j + 16 - q] if m == 'pslldq' else x[j + q:j + 16] + pad for x in (a(),) for j in range(0, n, 16)))
        t = re.fullmatch(r'psh([lr])d(v?)([dq])', m)
        if t:
            z = 4 if t[3] == 'd' else 8; w = 8 * z; M = (1 << w) - 1; q0 = imm() % w if not t[2] else None; left = t[1] == 'l'; self.cls = 'vshift'
            h = lambda x, y, q: (x << q | y >> w - q if left else x >> q | y << w - q) & M
            if t[2]: a, b, c = src(ops[0]), src(ops[1]), src(ops[2], n, z * bool(self.nb)); return lanes(UNSIGNED[t[3]], lambda x, y, q: h(x, y, q % w), a, b, c)
            return lanes(UNSIGNED[t[3]], lambda x, y: h(x, y, q0), src(ops[1]), src(ops[2], n, z * bool(self.nb)))
        t = re.fullmatch(r'pternlog([dq])', m)
        if t:
            z = 8 if t[1] == 'q' else 4; q = imm(); self.cls = 'vlogic'; full = (1 << 8 * n) - 1; self.esize = z
            if q in (0, 255): self.cls = 'one'; p = out(z); r = bytes([q]) * n; return lambda: p(r)
            a, b, c = src(ops[0]), src(ops[1]), src(ops[2], n, z * bool(self.nb))
            def h(x, y, w):
                r = 0
                for j in range(8):
                    if q >> j & 1: r |= (x if j & 4 else ~x) & (y if j & 2 else ~y) & (w if j & 1 else ~w)
                return r & full
            return bits(h, a, b, c)
        t = re.fullmatch(r'pcmp(eq|lt|le|neq|nlt|nle|ne|ge|gt|)(u?)([bwdq])', m)
        if t:
            h = IPRED[{'ne': 'neq'}.get(t[1], t[1]) or imm() & 7]; C = (UNSIGNED if t[2] else SIGNED)[t[3]]; z = SIZE[C]
            return to_k(z, h, src(ops[1]), src(ops[2], n, z * bool(self.nb)), C)
        t = re.fullmatch(r'ptest(n?)m([bwdq])', m)
        if t:
            C = UNSIGNED[t[2]]; h = (lambda x, y: x & y == 0) if t[1] else lambda x, y: x & y != 0
            return to_k(0, h, src(ops[1]), src(ops[2], n, SIZE[C] * bool(self.nb)), C)
        t = re.fullmatch(r'(ptest|testp[ds])', m)
        if t:
            a, b = src(ops[0]), src(ops[1]); self.uses([], [], 'w'); self.cls = 'ptest'; full = (1 << 8 * n) - 1
            if m != 'ptest': z = 8 if m[-1] == 'd' else 4; full = int.from_bytes((bytes(z - 1) + b'\x80') * (n // z), 'little')
            def run(): x, y = (int.from_bytes(q(), 'little') & full for q in (a, b)); f[:] = ~x & y == 0, x & y == 0, 0, 0, 0
            return run
        t = re.fullmatch(r'pabs([bwdq])', m)
        if t: self.cls = 'vint'; return lanes(SIGNED[t[1]], abs, src(ops[1], n, SIZE[SIGNED[t[1]]] * bool(self.nb)), rc=UNSIGNED[t[1]])
        t = re.fullmatch(r'pack([su])s(wb|dw)', m)
        if t:
            _, x, y = three(); a, b = src(x), src(y); r, i = ('b', 'h') if t[2] == 'wb' else ('h', 'i'); w = 8 * SIZE[r]; self.cls = 'vshuf'; p = out(SIZE[r])
            lo, hi = (0, (1 << w) - 1) if t[1] == 'u' else (-1 << w - 1, (1 << w - 1) - 1); R = r.upper() if t[1] == 'u' else r
            return lambda: p(b''.join(pack(R, [_sat(q, lo, hi) for q in unpack(i, s[j:j + 16])]) for q0 in ((a(), b()),) for j in range(0, n, 16) for s in q0))
        t = re.fullmatch(r'pmov([sz])x([bwd])([wdq])', m)
        if t:
            C, R = (SIGNED if t[1] == 's' else UNSIGNED)[t[2]], (SIGNED if t[1] == 's' else UNSIGNED)[t[3]]; cnt = n // SIZE[R]
            a = src(ops[1], cnt * SIZE[C]); p = out(SIZE[R]); self.cls = 'vshuf' if n == 16 else 'vperm'
            return lambda: p(pack(R, unpack(C, a())))
        t = re.fullmatch(r'pmov([dqw])([bwd])', m)
        if t:
            z, w = SIZE[SIGNED[t[1]]], SIZE[SIGNED[t[2]]]; a = src(ops[1], ops[1].size); cnt = ops[1].size // z; d = ops[0]; self.wmem = 1; self.cls = 'vperm'
            size = cnt * w if d.kind == 'm' else max(16, cnt * w); p = out(w, size)
            return lambda: p(b''.join(x[j:j + w] for x in (a(),) for j in range(0, z * cnt, z)).ljust(size, b'\0'))
        # ---- shuffles
        if m in ('pshufd', 'permilps', 'permilpd', 'pshuflw', 'pshufhw') and ops[-1].kind == 'i':
            z = 8 if m[-1] == 'd' and m[1] == 'e' else 2 if m[-1] == 'w' else 4; q = imm(); a = src(ops[1], n, z * bool(self.nb)); p = out(z); self.cls = 'vshuf'
            base = 8 * (m == 'pshufhw')
            if z == 8: idx = [(j & ~15) + 8 * (q >> j // 8 & 1) for j in range(0, n, 8)]
            elif z == 4: idx = [(j & ~15) + 4 * (q >> 2 * (j // 4 & 3) & 3) for j in range(0, n, 4)]
            else: idx = [j if (j & 8) != base else (j & ~15) + base + 2 * (q >> 2 * (j // 2 & 3) & 3) for j in range(0, n, 2)]
            return lambda: p(b''.join(x[j:j + z] for x in (a(),) for j in idx))
        if m in ('permilps', 'permilpd'):
            z, C = (4, 'I') if m[-1] == 's' else (8, 'Q'); a, b = src(ops[1]), src(ops[2], n, z * bool(self.nb)); p = out(z); self.cls = 'vshuf'
            sel = (lambda j, q: (j & ~15) + 4 * (q & 3)) if z == 4 else lambda j, q: (j & ~15) + 8 * (q >> 1 & 1)
            return lambda: p(b''.join(x[s:s + z] for x in (a(),) for j, q in enumerate(unpack(C, b())) for s in (sel(j * z, q),)))
        if m == 'pshufb':
            _, x, y = three(); a, b = src(x), src(y); p = out(1); self.cls = 'vshuf'
            return lambda: p(bytes(0 if q & 128 else x[(j & ~15) + (q & 15)] for x in (a(),) for j, q in enumerate(b())))
        t = re.fullmatch(r'shufp([ds])', m)
        if t:
            z = 8 if t[1] == 'd' else 4; q = imm(); x, y = (ops[1], ops[2]) if vex else ops[:2]; a, b = src(x), src(y, n, z * bool(self.nb)); p = out(z); self.cls = 'vshuf'
            idx = ([(j // 8 & 1, (j & ~15) + 8 * (q >> j // 8 & 1)) for j in range(0, n, 8)] if z == 8 else
                   [((j & 15) >= 8, (j & ~15) + 4 * (q >> 2 * (j // 4 & 3) & 3)) for j in range(0, n, 4)])
            return lambda: p(b''.join(s[i][j:j + z] for s in ((a(), b()),) for i, j in idx))
        t = re.fullmatch(r'(?:unpck([lh])p([ds])|punpck([lh])(bw|wd|dq|qdq))', m)
        if t:
            z = {'d': 8, 's': 4, 'bw': 1, 'wd': 2, 'dq': 4, 'qdq': 8}[t[2] or t[4]]; h = 8 * ((t[1] or t[3]) == 'h'); _, x, y = three()
            a, b = src(x), src(y, n, z * bool(self.nb)); p = out(z); self.cls = 'vshuf'; idx = [j + h + i for j in range(0, n, 16) for i in range(0, 8, z)]
            return lambda: p(b''.join(s[j:j + z] for q in ((a(), b()),) for j in idx for s in q))
        t = re.fullmatch(r'perm(q|pd)', m)
        if t and ops[-1].kind == 'i':
            q = imm(); a = src(ops[1], n, 8 * bool(self.nb)); p = out(8); self.cls = 'vperm'; idx = [(j & ~31) + 8 * (q >> 2 * (j // 8 & 3) & 3) for j in range(0, n, 8)]
            return lambda: p(b''.join(x[j:j + 8] for x in (a(),) for j in idx))
        t = re.fullmatch(r'perm(d|q|ps|pd|w|b)', m)
        if t:
            z, C = {'d': (4, 'I'), 'ps': (4, 'I'), 'q': (8, 'Q'), 'pd': (8, 'Q'), 'w': (2, 'H'), 'b': (1, 'B')}[t[1]]; a, b = src(ops[1]), src(ops[2], n, z * bool(self.nb))
            p = out(z); M = n // z - 1; self.cls = 'vperm'
            return lambda: p(b''.join(x[(q & M) * z:(q & M) * z + z] for x in (b(),) for q in unpack(C, a())))
        t = re.fullmatch(r'perm([ti])2(d|q|ps|pd|w|b)', m)
        if t:
            z, C = {'d': (4, 'I'), 'ps': (4, 'I'), 'q': (8, 'Q'), 'pd': (8, 'Q'), 'w': (2, 'H'), 'b': (1, 'B')}[t[2]]; M = 2 * n // z - 1; self.cls = 'vperm2'
            a, b, c = src(ops[0]), src(ops[1]), src(ops[2], n, z * bool(self.nb)); p = out(z, kept=True)
            lo, ix = (a, b) if t[1] == 't' else (b, a)
            return lambda: p(b''.join(x[(q & M) * z:(q & M) * z + z] for i in (unpack(C, ix()),) for x in (lo() + c(),) for q in i))
        if m in ('perm2f128', 'perm2i128'):
            a, b = src(ops[1]), src(ops[2]); q = imm(); p = out(16); self.cls = 'vperm'
            half = lambda x, s: bytes(16) if s & 8 else x[16 * (s & 3):16 * (s & 3) + 16]
            return lambda: p(b''.join(half(x, s) for x in (a() + b(),) for s in (q & 15, q >> 4)))
        t = re.fullmatch(r'shuf[fi](32x4|64x2)', m)
        if t:
            a, b = src(ops[1]), src(ops[2]); q = imm(); p = out(4 if t[1] == '32x4' else 8); self.cls = 'vperm'
            if n == 32: return lambda: p(a()[16 * (q & 1):][:16] + b()[16 * (q >> 1 & 1):][:16])
            return lambda: p(b''.join((a, b)[j // 2]()[16 * (q >> 2 * j & 3):][:16] for j in range(4)))
        t = re.fullmatch(r'extract[fi](128|32x4|64x2|64x4|32x8)', m)
        if t:
            size = 32 if t[1] in ('64x4', '32x8') else 16; q = imm() % (ops[1].size // size) * size; a = src(ops[1], ops[1].size); self.wmem = 1; self.cls = 'vext'
            p = out(int(t[1][:2]) // 8 if t[1] != '128' else 8, size); return lambda: p(a()[q:q + size])
        t = re.fullmatch(r'insert[fi](128|32x4|64x2|64x4|32x8)', m)
        if t:
            size = 32 if t[1] in ('64x4', '32x8') else 16; q = imm() % (n // size) * size; a, b = src(ops[1]), src(ops[2], size); self.cls = 'vins'
            p = out(int(t[1][:2]) // 8 if t[1] != '128' else 8); return lambda: p(x[:q] + b() + x[q + size:] if (x := a()) else b'')
        t = re.fullmatch(r'pinsr([bwdq])', m)
        if t:
            z = {'b': 1, 'w': 2, 'd': 4, 'q': 8}[t[1]]; q = imm() * z % 16; _, x, y = ops[:3] if len(ops) == 4 else (ops[0], ops[0], ops[1])
            a = src(x, 16); self.uses([y]); b = e._get(y, z); p = out(16, 16); self.cls = 'pinsr'
            return lambda: p(w[:q] + b().to_bytes(z, 'little') + w[q + z:] if (w := a()) else b'')
        t = re.fullmatch(r'(?:pextr([bwdq])|extractps)', m)
        if t:
            z = {'b': 1, 'w': 2, 'd': 4, 'q': 8}[t[1] or 'd']; q = imm() * z % 16; a = src(ops[1], 16); self.wmem = 1; self.uses([], [ops[0]]); self.cls = 'pextr'
            p = e._put(ops[0], None if ops[0].kind == 'r' else z); return lambda: p(int.from_bytes(a()[q:q + z], 'little'))
        if m == 'insertps':
            q = imm(); _, x, y = ops[:3] if len(ops) == 4 else (ops[0], ops[0], ops[1]); a, b = src(x, 16), src(y, 4 if y.kind == 'm' else 16); p = out(16, 16)
            s = 0 if y.kind == 'm' else 4 * (q >> 6); t = 4 * (q >> 4 & 3); self.cls = 'vshuf'; none = bytes(4)
            def run(): x = a(); x = x[:t] + b()[s:s + 4] + x[t + 4:]; p(b''.join(none if q >> j & 1 else x[4 * j:4 * j + 4] for j in range(4)))
            return run
        t = re.fullmatch(r'(?:broadcasts([ds])|pbroadcast([bwdq])|broadcast[fi](128|32x4|64x2|64x4|32x8|32x2))', m)
        if t:
            z = {'d': 8, 's': 4}.get(t[1]) if t[1] else {'b': 1, 'w': 2, 'd': 4, 'q': 8}[t[2]] if t[2] else {'64x4': 32, '32x8': 32, '32x2': 8}.get(t[3], 16)
            s = ops[1]; size = ops[0].size; w = z if z <= 8 else 4 if t[3].startswith('32') else 8
            if s.kind == 'r': self.uses([s]); g = e._get(s, z); a = lambda: g().to_bytes(z, 'little'); self.cls = 'r2v'
            else: a = src(s, z); self.cls = 'move' if s.kind == 'm' and mask is None else 'vperm' if size > 16 else 'vshuf'
            p = out(w, size); return lambda: p(a() * (size // z))
        if m in ('palignr', 'alignd', 'alignq'):
            _, x, y = ops[:3] if len(ops) == 4 else (ops[0], ops[0], ops[1]); a, b = src(x), src(y); q = imm(); self.cls = 'vshuf' if m == 'palignr' else 'vperm'
            if m == 'palignr': p = out(1); return lambda: p(b''.join((s[1][j:j + 16] + s[0][j:j + 16] + bytes(32))[min(q, 32):][:16] for s in ((a(), b()),) for j in range(0, n, 16)))
            z = 4 if m[-1] == 'd' else 8; q = q % (n // z) * z; p = out(z); return lambda: p((b() + a())[q:q + n])
        t = re.fullmatch(r'(?:blendp([ds])|pblend([wd]))', m)
        if t:
            z = {'d': 8, 's': 4}[t[1]] if t[1] else {'w': 2, 'd': 4}[t[2]]; q = imm(); x, y = (ops[1], ops[2]) if vex else ops[:2]; a, b = src(x), src(y); p = out(z)
            self.cls = 'vblend'; return lambda: p(b''.join(s[q >> j // z % 8 & 1][j:j + z] for s in ((a(), b()),) for j in range(0, n, z)))
        t = re.fullmatch(r'(?:blendvp([ds])|pblendvb)', m)
        if t:
            z = {'d': 8, 's': 4, None: 1}[t[1]]; self.cls = 'vblendv'
            if vex: x, y, s = ops[1:]
            else: x, y = ops[:2]; s = Op(); s.kind = 'v'; s.idx = 0; s.vindex = None
            a, b, c = src(x), src(y), src(s); p = out(z)
            return lambda: p(b''.join(q[w[j + z - 1] >> 7][j:j + z] for q in ((a(), b()),) for w in (c(),) for j in range(0, n, z)))
        t = re.fullmatch(r'p?blendm(p[ds]|[bwdq])', m)
        if t:
            z = {'pd': 8, 'ps': 4, 'b': 1, 'w': 2, 'd': 4, 'q': 8}[t[1]]; a, b = src(ops[1]), src(ops[2], n, z * bool(self.nb)); self.cls = 'vblendm'
            p = e._vput(ops[0], n); self.uses([], [ops[0]])
            if mask is None: return lambda: p(b())
            self.reads.append(f'k{mask}'); none = bytes(n)
            return lambda: p(b''.join((y if w >> j // z & 1 else x)[j:j + z] for x, y, w in ((none if zero else a(), b(), k[mask]),) for j in range(0, n, z)))
        t = re.fullmatch(r'h(add|sub)p([ds])', m)
        if t:
            C, z = ('d', 8) if t[2] == 'd' else ('f', 4); _, x, y = three(); a, b = src(x), src(y); p = out(z); self.cls = 'hadd'; h = watch(C, BIN[t[1]])
            return lambda: p(b''.join(pack(C, [h(u[i], u[i + 1]) for i in range(0, len(u), 2)]) for q in ((a(), b()),) for j in range(0, n, 16)
                                      for s in q for u in (unpack(C, s[j:j + 16]),)))
        t = re.fullmatch(r'p?gather([dq])(p[ds]|[dq])', m)
        if t: return self.gather(4 if t[1] == 'd' else 8, 8 if t[2] in ('pd', 'q') else 4)
        return None

    def low(self, put, w):
        """Of a scalar result under a mask, the low element is chosen and the rest written."""
        v, k, i, mask, zero = self.e.v, self.e.k, self.ops[0].idx, self.mask, self.zero; raw = self.e._vput(self.ops[0], 16, 16)
        return lambda b: raw((b[:w] if k[mask] & 1 else bytes(w) if zero else v[i][:w]) + b[w:])

    def scalar(self, d, x, y, c, w, fn, out, src):
        """A scalar operation: the result in the low element, the rest from the first source."""
        a, b = src(x, 16), src(y, w); p = out(16, 16)
        if self.mask is not None: p = self.low(p, w)
        def run(): q = a(); p(pack(c, [fn(q[:w], b())]) + q[w:])
        return run

    def gather(self, isize, w):
        """Both forms: AVX2 with a vector of masks as third operand, AVX-512 with a mask register."""
        e, d, s = self.e, self.ops[0], self.ops[1]; vi, vsize = s.vindex; v, k = e.v, e.k; base, scale, mask = s.address, s.scale, self.mask
        cnt = min(vsize // isize, d.size // w); C = 'i' if isize == 4 else 'q'; i = d.idx; self.cls = f'gather{cnt}'
        self.uses([d, s], [d]); third = self.ops[2].idx if mask is None else None
        if mask is None: self.uses([self.ops[2]], [self.ops[2]])
        else: self.reads.append(f'k{mask}'); self.writes.append(f'k{mask}')
        def run():
            old = v[i]; b = base(); ix = unpack(C, v[vi][:vsize]); r = []
            for j in range(cnt):
                on = v[third][j * w + w - 1] >> 7 if mask is None else k[mask] >> j & 1
                r.append(e.load(b + ix[j] * scale & M64, w) if on else old[j * w:j * w + w])
            v[i] = b''.join(r).ljust(64, b'\0')
            if mask is None: v[third] = bytes(64)
            else: k[mask] = 0
        return run
