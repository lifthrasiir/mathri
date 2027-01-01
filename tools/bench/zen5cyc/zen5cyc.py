#!/usr/bin/env python3
"""zen5cyc: estimated cycles of a C function on an AMD Zen 5 core (Ryzen 7 9700X).

What m4cyc.py is for the Apple M4, with its driver, measurements and command line: only the emulator (x86emu.py)
and the core model here differ.  README.md says how the parameters were found and how far off the results are.
"""
import heapq, sys
from collections import namedtuple
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'm4cyc'))
import m4cyc                                                                                    # noqa: E402
from m4cyc import Timing                                                                        # noqa: E402
from x86emu import Emulator as _Emulator                                                        # noqa: E402

# issue ports: six ALUs, four address units (the first two also load vectors, the last two store), four vector pipes,
# two pipes between the vector and the general registers
ALU, LOAD, VLOAD, STORE, FP, X = (0, 1, 2, 3, 4, 5), (6, 7, 8, 9), (6, 7), (8, 9), (12, 13, 14, 15), (16, 17)
# ports, latency, cycles that the port is busy, ports taken, macro-ops
Class = namedtuple('Class', 'ports latency busy issues slots', defaults=(1, 1, 1))
CLASSES = {
    # moves that rename eliminates, and `move`, a load or a store and nothing else
    'mov': Class((), 0), 'zero': Class((), 0), 'nop': Class((), 0), 'move': Class((), 0),
    # general registers
    'movi': Class(ALU, 1), 'alu': Class(ALU, 1), 'lea': Class(ALU, 1), 'shift': Class((0, 1, 2), 1), 'cmov': Class(ALU, 1), 'setcc': Class(ALU, 1),
    'imul': Class((0, 1, 2), 3), 'mulwide': Class((0, 1, 2), 4, 1, 2, 2), 'idiv': Class((0,), 12, 7, 1, 2), 'bsr': Class((0, 1), 2, 1, 1, 2), 'shld': Class((0, 1, 2), 3, 1, 3, 4), 'jcc': Class((3, 4, 5), 1), 'jump': Class((3, 4, 5), 1),
    # floating point; z: of 512 bits
    'fadd': Class((14, 15), 3), 'fmul': Class((12, 13), 3), 'fma': Class((12, 13), 4), 'fminmax': Class((14, 15), 3), 'fround': Class((14, 15), 3), 'fcmp': Class((14, 15), 5),
    'comi': Class((14, 15), 5, 1, 1, 2), 'hadd': Class((14, 15), 5, 1, 2, 3),
    'divd': Class((13,), 13, 4), 'divs': Class((13,), 10, 2), 'sqrtd': Class((12, 13), 20, 9), 'sqrts': Class((13,), 15, 4),
    'divdz': Class((13,), 13, 10), 'divsz': Class((13,), 11, 6, 2), 'sqrtdz': Class((12, 13), 21, 18), 'sqrtsz': Class((13,), 15, 10),
    'cvtf': Class((14, 15), 2), 'cvtw': Class((14, 15), 6, 1, 1, 2), 'cvtwz': Class(FP, 9, 1, 2, 2), 'cvti': Class((13,), 3), 'f2r': Class((14, 15), 7, 1, 1, 2), 'r2f': Class((14, 15), 4, 1, 1, 2),
    # vectors of integers and shuffles
    'vlogic': Class(FP, 2), 'one': Class(FP, 1), 'vint': Class(FP, 2), 'vmul': Class((12, 13), 4), 'vshift': Class(FP, 2), 'vshuf': Class(FP, 1),
    'vperm': Class((13, 14), 3), 'vperm2': Class((13, 14), 3), 'vext': Class((14,), 3), 'vins': Class((13, 14), 5), 'vblend': Class(FP, 1), 'vblendv': Class(FP, 2), 'vblendm': Class(FP, 2),
    # between the vector, mask and general registers
    'pinsr': Class((13, 14), 1, 1, 1, 2), 'pextr': Class(X, 2, 1, 1, 2), 'movmsk': Class(X, 5), 'ptest': Class(X, 6), 'v2r': Class(X, 2), 'r2v': Class(X, 5),
    'kmov': Class(FP, 1), 'k2r': Class(X, 4, 1, 1, 3), 'r2k': Class(X, 4), 'klogic': Class(FP, 1), 'ktest': Class(X, 4, 1, 1, 2), 'kcmp': Class((14, 15), 4, 1, 1, 2),
    # gathers, whose elements are separate loads
    'gather2': Class(VLOAD, 12, 1, 2, 8), 'gather4': Class(VLOAD, 19, 1, 4, 21), 'gather8': Class(VLOAD, 15, 2, 9, 30), 'gather16': Class(VLOAD, 24, 2, 16, 50),
    # the rounding mode
    'ldmxcsr': Class((0,), 12, 10, 1, 8), 'stmxcsr': Class((0,), 10, 8, 1, 8),
}


@dataclass
class Core:
    """Core parameters."""
    width: int = 8      # macro-ops dispatched per cycle
    rob: int = 384      # reorder window, instructions
    miss: int = 22      # branch mispredict penalty
    intq: int = 144     # instructions that wait for their operands, general
    fpq: int = 66       # and vector
    nsq: int = 96       # vector instructions that wait to enter the scheduler
    front: int = 3      # cycles from dispatch to the earliest issue
    taken: int = 0      # macro-ops that can still be dispatched after a taken branch in its cycle
    ldi: int = 4        # load to use, general registers
    ldv: int = 9        # and vector registers
    fwd: int = 10       # from a store's data to a load of it
    stack: int = 1      # the same for general registers saved on the stack, which are renamed
    assist: int = 40    # an operation on subnormal numbers, after every earlier instruction is done; nothing later starts before its end
    shared: int = 104   # instructions after such an operation among which further ones cost nothing more
    classes: dict = field(default_factory=lambda: CLASSES)

    def describe(self, ins):
        """The class of an instruction and its latency, that of its load included."""
        k = self.classes[ins.cls]
        return f'{ins.cls:8s} {k.latency + (self.ldv if ins.load == "v" else self.ldi if ins.load else 0):2d}'


class Predictor:
    """Of conditional branches: for each, two-bit counters by the address and the last 0, 2, 4 or 6 outcomes of all
    branches, and of these four predictions the one that has been right most often for this branch."""
    LENGTHS = 0, 2, 4, 6

    def __init__(self): self.history = 0; self.counters = {}; self.right = {}

    def wrong(self, addr, taken):
        """Whether the branch is mispredicted; learns its outcome."""
        score = self.right.setdefault(addr, [32] * len(self.LENGTHS)); best = score.index(max(score)); wrong = False
        for j, n in enumerate(self.LENGTHS):
            key = addr, n, self.history & (1 << n) - 1; s = self.counters.get(key, 2); hit = (s >= 2) == taken
            if j == best: wrong = not hit
            score[j] += (64 - score[j] >> 3) if hit else -(score[j] >> 3)
            self.counters[key] = min(3, s + 1) if taken else max(0, s - 1)
        self.history = self.history << 1 & 63 | taken
        return wrong


def simulate(insns, mem, core=None, warmup=0.2):
    """Replay a trace.  insns: Insn per executed instruction; mem: {index: [(address, is_write, size)]}.

    The first `warmup` fraction of the trace trains the branch predictor and fills the window, and is not counted."""
    c = core or Core(); classes = c.classes
    busy = [set() for _ in range(18)]; load = [0] * 18
    ready, stored, target = {}, {}, {}
    n = len(insns); skip = int(n * warmup); retire = [0] * n
    fetch = slot = last = start = misses = 0; prev = None
    waiting = [], []            # the issue cycles of the instructions in either scheduler
    queue = []                  # when each vector instruction that waited for the scheduler entered it
    predictor = Predictor(); assisted = -c.shared

    def issue(t, ports, hold, count=1):
        """The cycle from t on at which one of the ports is free for `hold` cycles, the last of `count` such; takes them."""
        first = t
        for _ in range(count):
            t = first
            while True:
                free = [p for p in ports if t not in busy[p] and (hold == 1 or not any(t + j in busy[p] for j in range(1, hold)))]
                if free: break
                t += 1
            p = min(free, key=lambda p: load[p]); load[p] += hold
            busy[p].update(range(t, t + hold))
        return t

    for i, ins in enumerate(insns):
        k = classes[ins.cls]
        # a compare or an arithmetic instruction and the conditional branch after it are one macro-op
        slots = 0 if ins.cond and prev is not None and prev.cls == 'alu' and 'flags' in prev.writes else k.slots
        if slot + slots > c.width and slot: fetch += 1; slot = 0
        while slot + slots > c.width: fetch += 1; slots -= c.width
        slot += slots
        if i >= c.rob and retire[i - c.rob] > fetch: fetch = retire[i - c.rob]; slot = slots
        fp = bool(k.ports) and k.ports[0] >= FP[0] or ins.load == 'v'
        q, room = waiting[fp], c.fpq if fp else c.intq
        enter = 0
        if (k.ports or ins.load or ins.store) and len(q) >= room:
            enter = heapq.heappop(q) + 1
            if fp:
                if len(queue) >= c.nsq and queue[-c.nsq] - c.front > fetch: fetch = queue[-c.nsq] - c.front; slot = slots
                queue.append(enter)
            elif enter - c.front > fetch: fetch = enter - c.front; slot = slots
        t0 = fetch + c.front
        if fp: t0 = max(t0, enter)
        t = t0
        for r in ins.reads: t = max(t, ready.get(r, 0))
        accesses = mem.get(i, ())
        if ins.load or ins.store: ta = max([t0] + [ready.get(r, 0) for r in ins.areads])
        gather = ins.cls.startswith('gather')
        if ins.load and not gather:
            v = ins.load == 'v'; d = issue(ta, VLOAD if v else LOAD, 1) + (c.ldv if v else c.ldi)
            for a, w, size in accesses:
                if not w:
                    s = max(stored.get(x, 0) for x in range(a >> 3, a + size + 7 >> 3))
                    if not v and s and (not ins.areads or ins.areads == ('r4',)): d = max(t0, s + c.stack)
                    else: d = max(d, s + c.fwd)
            t = max(t, d)
        if gather: t = max(t, ta)
        if k.ports: t = issue(t, k.ports, k.busy, k.issues)
        end = t + k.latency
        if ins.sub and i - assisted >= c.shared: assisted = i; end = max(end, last) + c.assist; fetch = max(fetch, end - c.front); slot = 0
        if k.ports or ins.load or ins.store: heapq.heappush(q, t)
        for r in ins.writes: ready[r] = end
        if ins.store:
            s = max(issue(ta, STORE, 1) + 1, end)
            for a, w, size in accesses:
                if w:
                    for x in range(a >> 3, a + size + 7 >> 3): stored[x] = s
            end = max(end, s)
        if ins.cls in ('jcc', 'jump') and i + 1 < n:
            to = insns[i + 1].addr; taken = to != ins.addr + ins.size; wrong = False
            if ins.cond:
                wrong = predictor.wrong(ins.addr, taken)
            elif ins.reads: wrong = target.get(ins.addr) != to; target[ins.addr] = to       # through a register
            if wrong:
                misses += i > skip
                fetch = max(fetch, end + c.miss - c.front); slot = 0
            if taken and slot < c.width: slot = max(slot, c.width - c.taken)
        last = max(last, end); retire[i] = last; prev = ins
        if i == skip: start = last
    return Timing(last - start, misses)


class Emulator(_Emulator):
    """The emulator, with the core model that m4cyc.measure() replays its traces through."""
    simulate = staticmethod(simulate)


CC = 'zig cc -target x86_64-linux-musl -mcpu=znver5'
CFLAGS = '-O3 -fomit-frame-pointer -fno-sanitize=all -ffp-contract=off -fno-math-errno'


def estimate(sources, function, *args, core=None, cc=CC, **kw):
    """m4cyc.estimate() for this core."""
    return m4cyc.estimate(sources, function, *args, core=core or Core(), cc=cc, emulator=Emulator, defaults=CFLAGS, **kw)


def main(argv=None):
    return m4cyc.main(argv, cpu='AMD Zen 5', core=Core(), cc=CC, defaults=CFLAGS, emulator=Emulator)


if __name__ == '__main__': sys.exit(main())
