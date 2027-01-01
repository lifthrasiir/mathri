"""The graphs of the speed page that README.md and docs/*.md show: site/speed/inserts/<function>.<arch>.svg.
tools/bench/site_speed.py writes them from the data of the page.

A graph sets the latency of the scalar implementations of a function against their throughput, both in core
cycles and on logarithmic axes, in the case that matters most: FMA, round-to-nearest and the typical inputs.
Black dots are the programs of Mathri, labelled with the accuracies from which their public names run them (`cr p0`:
one program for both), the ladder of `_cr` and `_pN` joined in that order; `_in` stands apart. Gray dots are the
other libraries, whatever their accuracy.

Two graphs for README.md sum up the elementary functions, by the cycles of Mathri over those of the best library, which
is chosen for latency and for throughput apart, whatever its accuracy:

* overview.<arch>.svg, in the same case: a dot for `_cr` of every function, and one for its most accurate
  `_pN` unless that is the same program;
* configs.<arch>.svg, of `_cr` alone: the median and the quartiles over the functions, in round-to-nearest and in the
  directed modes (the geometric mean of the three, which hardly differ), on both domains.

Every file is self-contained: it refers to no font, style, script or picture outside it. It paints its own
background, so that it is legible on any page, in the light or dark colours that the reader prefers.
"""
import math
import os
import statistics
from xml.sax.saxutils import escape

SITE = 'https://lifthrasiir.github.io/mathri/speed/'  # where .github/workflows/pages.yml publishes the page
SIDES = ('ryzen-9700x', 'apple-m4')  # of a page, from the left: x86-64, AArch64
W, H = 480, 360
LEFT, RIGHT, TOP, BOTTOM = 56, W - 14, 58, H - 42  # the plot
CASE = 0  # typical inputs, RN: of CASES in tools/bench/site_speed.py
R = 4     # of a dot
MIN_SPAN = 3  # an axis covers at least this ratio, so that differences within the noise look small
TICKS = ((1, 1.5, 2, 3, 4, 5, 6, 7, 8, 9), (1, 2, 3, 5, 7), (1, 2, 5), (1,))
STYLE = """
svg { --surface: #fff; --ink: #111; --ink2: #595959; --lib: #c6c6c6; --grid: #ededed; --axis: #b5b5b5;
  --cr: #257de0; --pn: #f47230; --rn: #00b894; --directed: #6a4ce2; --good: #f1f7f1; }
@media (prefers-color-scheme: dark) {
  svg { --surface: #161616; --ink: #f2f2f2; --ink2: #a8a8a8; --lib: #585858; --grid: #272727; --axis: #555;
    --cr: #338ced; --pn: #e76624; --rn: #00a888; --directed: #9887ef; --good: #1a231b; }
}
text { font: 12px system-ui, -apple-system, "Segoe UI", Roboto, "Noto Sans", Arial, sans-serif; fill: var(--ink2); }
.title { font-size: 16px; font-weight: 600; fill: var(--ink); }
.label { font-weight: 600; fill: var(--ink); stroke: var(--surface); stroke-width: 3px; stroke-linejoin: round; paint-order: stroke; }
.grid { stroke: var(--grid); }
.axis { stroke: var(--axis); }
.lib { fill: var(--lib); }
.dot { fill: var(--ink); stroke: var(--surface); stroke-width: 1.5px; paint-order: stroke; }
.ladder { fill: none; stroke: var(--ink); stroke-width: 1.5px; stroke-linejoin: round; }
.leader { stroke: var(--ink2); stroke-width: .75px; }
"""


def width_of(s, size=12):
    """An estimate of the width of a text, on the wide side for the fonts of STYLE."""
    return size * sum(0.3 if c in " ,.;:()[]{}|il-" else 0.95 if c in 'mwMW' else 0.62 for c in s)


class Axis:
    """A logarithmic axis for `values`, from the pixel a to b."""

    def __init__(self, values, a, b, gap):
        lo, hi = math.log(min(values)), math.log(max(values))
        pad = max((hi - lo) * 0.09, (math.log(MIN_SPAN) - (hi - lo)) / 2)
        self.lo, self.hi, self.a, self.b = lo - pad, hi + pad, a, b
        for steps in TICKS:  # the densest that leaves `gap` pixels between the ticks
            self.ticks = [t for e in range(-3, 7) for k in steps if self.lo < math.log(t := k * 10.0 ** e) < self.hi]
            at = [self(t) for t in self.ticks]
            if all(abs(p - q) >= gap for p, q in zip(at, at[1:])):
                break

    def __call__(self, v):
        return self.a + (math.log(v) - self.lo) / (self.hi - self.lo) * (self.b - self.a)


def names_of(program):
    """The label of a program: the first accuracy of each run in `cr,p0-p3`."""
    return [run.split('-')[0] for run in program['names'].split(',')]


def rank(program):
    return -1 if program['acc'] == 'cr' else program['acc']


def overlap(r, s):
    return max(0, min(r[2], s[2]) - max(r[0], s[0])) * max(0, min(r[3], s[3]) - max(r[1], s[1]))


def place(labels, dots, line):
    """Where each label hides the least: [(x, y of the baseline, leader or None)] for labels [(x, y, text)]."""
    taken = [(x - R - 1, y - R - 1, x + R + 1, y + R + 1) for x, y in dots]
    for (x0, y0), (x1, y1) in zip(line, line[1:]):  # the ladder, as small squares
        n = int(math.hypot(x1 - x0, y1 - y0) / 4) + 1
        taken += [(x - 2, y - 2, x + 2, y + 2) for i in range(n + 1)
                  for x, y in [(x0 + (x1 - x0) * i / n, y0 + (y1 - y0) * i / n)]]
    out = []
    for x, y, text in labels:
        w, h, best = width_of(text), 12, None
        for far in (0, 8, 16, 26, 38):
            for k in range(16):
                c, s = math.cos(k * math.pi / 8), math.sin(k * math.pi / 8)
                # the box touches a circle about the dot, on the side away from it
                cx, cy = x + c * (R + 3 + far + w / 2), y + s * (R + 2 + far + h / 2)
                box = (cx - w / 2, cy - h / 2, cx + w / 2, cy + h / 2)
                cost = sum(overlap(box, t) for t in taken) + far * 1.2 + (0 if k % 8 == 0 else 1)
                if box[0] < LEFT + 2 or box[2] > RIGHT or box[1] < TOP or box[3] > BOTTOM - 2:
                    cost += 1e5
                if best is None or cost < best[0]:
                    best = (cost, box, far)
        _, box, far = best
        taken.append(box)
        nearest = (min(max(x, box[0]), box[2]), min(max(y, box[1]), box[3]))
        out.append((box[0], box[3] - 2, nearest if far else None))
    return out


def graph(f, cpu):
    """The graph of a function (of `functions` of site/speed/data.js), or None without a program to show."""
    timed = lambda v: v['lat'][CASE] is not None and v['thr'][CASE] is not None
    programs = sorted((p for p in f['programs'] if p['lanes'] == 1 and p['fma'] and timed(p) and p['acc'] != 'in'), key=rank)
    interval = [p for p in f['programs'] if p['lanes'] == 1 and p['fma'] and timed(p) and p['acc'] == 'in']
    libs = [l for l in f['libs'] if timed(l)]
    if not programs and not interval:
        return None
    shown = programs + interval + libs
    X = Axis([v['lat'][CASE] for v in shown], LEFT, RIGHT, 28)
    Y = Axis([v['thr'][CASE] for v in shown], BOTTOM, TOP, 20)
    at = lambda v: (X(v['lat'][CASE]), Y(v['thr'][CASE]))
    ladder = [at(p) for p in programs]

    # programs whose dots coincide share a label
    groups = []
    for p in programs + interval:
        x, y = at(p)
        for g in groups:
            if math.hypot(g[0] - x, g[1] - y) < R:
                g[2].extend(names_of(p))
                break
        else:
            groups.append((x, y, names_of(p)))
    labels = [(x, y, ' '.join(names)) for x, y, names in groups]

    title = f'{f["name"]} on {cpu["name"]}'
    case = f'FMA, round-to-nearest (RN), typical inputs: {f["sets"][CASE]}'
    out = []
    add = out.append
    text = lambda x, y, s, attrs='': add(f'<text x="{x:.1f}" y="{y:.1f}"{attrs}>{escape(s)}</text>')
    line = lambda cls, x0, y0, x1, y1: add(f'<path class="{cls}" d="M{x0:.1f} {y0:.1f}L{x1:.1f} {y1:.1f}"/>')
    circle = lambda cls, x, y, r, tip: add(f'<circle class="{cls}" cx="{x:.1f}" cy="{y:.1f}" r="{r}"><title>{escape(tip)}</title></circle>')

    text(12, 23, title, ' class="title"')
    size = min(12, 12 * (W - 24) / width_of(case))
    text(12, 42, case, f' style="font-size: {size:.1f}px"' if size < 12 else '')
    x = W - 12  # the key, from the right
    for cls, name in ([('lib', 'other libms')] if libs else []) + [('dot', 'Mathri')]:
        x -= width_of(name)
        text(x, 22, name)
        add(f'<circle class="{cls}" cx="{x - 9:.1f}" cy="18" r="{R}"/>')
        x -= 26

    for t in X.ticks:
        line('grid', X(t), TOP, X(t), BOTTOM)
        text(X(t), BOTTOM + 15, f'{t:g}', ' text-anchor="middle"')
    for t in Y.ticks:
        line('grid', LEFT, Y(t), RIGHT, Y(t))
        text(LEFT - 6, Y(t) + 4, f'{t:g}', ' text-anchor="end"')
    add(f'<path class="axis" fill="none" d="M{LEFT} {TOP}V{BOTTOM}H{RIGHT}"/>')
    text((LEFT + RIGHT) / 2, H - 9, 'latency (cycles)', ' text-anchor="middle"')
    y = (TOP + BOTTOM) / 2
    text(14, y, 'reciprocal throughput (cycles)', f' text-anchor="middle" transform="rotate(-90 14 {y:.1f})"')

    tip = lambda name, v: f'{name}: {v["lat"][CASE]:.1f} / {v["thr"][CASE]:.1f}'
    for l in libs:
        circle('lib', *at(l), R, tip(l['lib'], l))
    if len(ladder) > 1:
        add('<path class="ladder" d="M' + 'L'.join(f'{x:.1f} {y:.1f}' for x, y in ladder) + '"/>')
    placed = place(labels, [at(v) for v in shown], ladder)
    for (x, y, _), (_, _, end) in zip(labels, placed):
        if end:
            line('leader', x, y, *end)
    for p in interval + programs[::-1]:
        circle('dot', *at(p), R, tip(p['name'], p))
    for (_, _, s), (x, y, _) in zip(labels, placed):
        text(x, y, s, ' class="label"')

    body = '\n'.join(out)
    return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" aria-labelledby="t">\n'
            f'<title id="t">{escape(title)}: latency and throughput. {escape(case)}</title>\n<style>{STYLE}</style>\n'
            f'<rect width="{W}" height="{H}" rx="6" fill="var(--surface)"/>\n{body}\n</svg>\n')


# ---- the summaries -------------------------------------------------------------------------------

SW, SH = 480, 440  # of a summary
SLEFT, SRIGHT, STOP, SBOTTOM = 56, SW - 14, 74, SH - 42
CONFIGS = (('RN, typical inputs', 'rn', True, (0,)), ('RN, all inputs', 'rn', False, (4,)),
           ('RD/RU/RZ, typical inputs', 'directed', True, (1, 2, 3)), ('RD/RU/RZ, all inputs', 'directed', False, (5, 6, 7)))


def ratios(f, program, cases):
    """The cycles (latency, throughput) of a program over the least of the libraries', the geometric mean over
    `cases`, or None when some of them are missing."""
    out = []
    for metric in ('lat', 'thr'):
        logs = []
        for t in cases:
            best = [l[metric][t] for l in f['libs'] if l[metric][t] is not None]
            if not best or program[metric][t] is None:
                return None
            logs.append(math.log(program[metric][t] / min(best)))
        out.append(math.exp(sum(logs) / len(logs)))
    return tuple(out)


def best_programs(f):
    """The scalar programs, with FMA, that `_cr` and the most accurate `_pN` run (each may be None)."""
    programs = [p for p in f['programs'] if p['lanes'] == 1 and p['fma'] and p['acc'] != 'in']
    first = lambda named: min((p for p in programs if named(names_of(p))), key=rank, default=None)
    return first(lambda names: 'cr' in names), first(lambda names: any(n != 'cr' for n in names))


def overview_points(cpu):
    """[(function, ratios of `_cr`, ratios of `_pN`, whether one program is both)]"""
    out = []
    for f in cpu['functions']:
        if f['group'] == 'real':
            cr, pn = best_programs(f)
            a, b = (p and ratios(f, p, (CASE,)) for p in (cr, pn))
            if a or b:
                out.append((f['name'], a, b, cr is pn))
    return out


def config_points(cpu):
    """[(label, class, filled, number of functions, quartiles of latency, quartiles of throughput)]"""
    programs = [(f, best_programs(f)[0]) for f in cpu['functions'] if f['group'] == 'real']
    out = []
    for label, cls, filled, cases in CONFIGS:
        rs = [r for f, p in programs if p and (r := ratios(f, p, cases))]
        out.append((label, cls, filled, len(rs), *(statistics.quantiles(v, n=4, method='inclusive') for v in zip(*rs))))
    return out


class Frame:
    """The plot of a summary: the same scale on both axes, around all the ratios `xs` and `ys` and 1."""

    def __init__(self, xs, ys, title, lines):
        spans = [(math.log(min(*v, 1)), math.log(max(*v, 1))) for v in (xs, ys)]
        sizes = (SRIGHT - SLEFT, SBOTTOM - STOP)
        self.scale = min(size / ((hi - lo) * 1.12) for size, (lo, hi) in zip(sizes, spans))
        mid = [(lo + hi) / 2 for lo, hi in spans]
        self.X = lambda v: (SLEFT + SRIGHT) / 2 + (math.log(v) - mid[0]) * self.scale
        self.Y = lambda v: (STOP + SBOTTOM) / 2 - (math.log(v) - mid[1]) * self.scale
        self.title, self.lines, self.out = title, lines, []
        X, Y = self.X, self.Y
        self.add(f'<rect x="{SLEFT}" y="{Y(1):.1f}" width="{X(1) - SLEFT:.1f}" height="{SBOTTOM - Y(1):.1f}" fill="var(--good)"/>')
        step = 1 if self.scale * math.log(2) < 90 else 0.5  # in powers of 2
        for k in range(-16, 17):
            v = 2 ** (k * step)
            name = f'{v:.2g}×'
            cls = 'axis' if k == 0 else 'grid'
            if SLEFT < X(v) < SRIGHT:
                self.line(cls, X(v), STOP, X(v), SBOTTOM)
                self.text(X(v), SBOTTOM + 15, name, ' text-anchor="middle"')
            if STOP < Y(v) < SBOTTOM:
                self.line(cls, SLEFT, Y(v), SRIGHT, Y(v))
                self.text(SLEFT - 6, Y(v) + 4, name, ' text-anchor="end"')
        self.text(12, 23, title, ' class="title"')
        for i, s in enumerate(lines):
            self.text(12, 42 + 17 * i, s)
        self.text((SLEFT + SRIGHT) / 2, SH - 9, 'latency, relative to the best libm', ' text-anchor="middle"')
        y = (STOP + SBOTTOM) / 2
        self.text(14, y, 'reciprocal throughput, relative to the best libm', f' text-anchor="middle" transform="rotate(-90 14 {y:.1f})"')

    def add(self, s):
        self.out.append(s)

    def text(self, x, y, s, attrs=''):
        self.add(f'<text x="{x:.1f}" y="{y:.1f}"{attrs}>{escape(s)}</text>')

    def line(self, cls, x0, y0, x1, y1, attrs=''):
        self.add(f'<path class="{cls}" d="M{x0:.1f} {y0:.1f}L{x1:.1f} {y1:.1f}"{attrs}/>')

    def svg(self):
        body = '\n'.join(self.out)
        return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{SW}" height="{SH}" viewBox="0 0 {SW} {SH}" role="img" aria-labelledby="t">\n'
                f'<title id="t">{escape(self.title)}. {escape(" ".join(self.lines))}</title>\n<style>{STYLE}</style>\n'
                f'<rect width="{SW}" height="{SH}" rx="6" fill="var(--surface)"/>\n{body}\n</svg>\n')


def overview(cpu, cpus):
    points = overview_points(cpu)
    every = [r for c in cpus for _, a, b, _ in overview_points(c) for r in (a, b) if r]  # the same axes for all CPUs
    g = Frame(*zip(*every), f'Mathri against the best libm on {cpu["name"]}',
              [f'{len(points)} elementary functions. FMA, round-to-nearest (RN), typical inputs'])
    series = [('cr', '_cr', [(n, a) for n, a, _, _ in points if a]), ('pn', 'most accurate _pN that is distinct from _cr', [(n, b) for n, a, b, one in points if b and not (one and a)])]
    x = 12
    for cls, name, _ in series:
        g.add(f'<circle cx="{x + 4}" cy="57" r="{R}" fill="var(--{cls})"/>')
        g.text(x + 13, 61, name)
        x += 13 + width_of(name) + 14
    for cls, name, rs in series[::-1]:
        for n, (a, b) in rs:
            g.add(f'<circle cx="{g.X(a):.1f}" cy="{g.Y(b):.1f}" r="{R}" fill="var(--{cls})" stroke="var(--surface)"><title>{n}{"" if cls == "pn" else "_cr"}: {a:.2f}× / {b:.2f}×</title></circle>')
    # how many are in the two quadrants, in their corners away from the diagonal
    for x, y, anchor, head, test in ((SLEFT + 7, g.Y(1) + 16, 'start', 'faster in both', lambda r: max(r) < 1),
                                     (SRIGHT - 5, g.Y(1) - 38, 'end', 'slower in both', lambda r: min(r) > 1)):
        g.text(x, y, head, f' class="label" text-anchor="{anchor}"')
        for i, (short, (_, _, rs)) in enumerate(zip(('_cr', '_pN'), series)):
            share = sum(test(r) for _, r in rs) / len(rs)
            g.text(x, y + 16 * (i + 1), f'{share:.0%} of {short}', f' text-anchor="{anchor}"')
    return g.svg()


def configs(cpu, cpus):
    points = config_points(cpu)
    every = [(q[4], q[5]) for c in cpus for q in config_points(c)]
    g = Frame([v for x, _ in every for v in x], [v for _, y in every for v in y], f'Mathri _cr against the best libm on {cpu["name"]}',
              [f'Median and quartiles of {max(q[3] for q in points)} elementary functions, with FMA', 'All inputs: log-uniform over the whole domain'])
    dots = [(g.X(x[1]), g.Y(y[1])) for *_, x, y in points]
    for _, cls, filled, _, x, y in points:
        attrs = f' stroke="var(--{cls})" stroke-width="2" stroke-linecap="round"' + ('' if filled else ' stroke-dasharray="1 4"')
        g.line('', g.X(x[0]), g.Y(y[1]), g.X(x[2]), g.Y(y[1]), attrs)
        g.line('', g.X(x[1]), g.Y(y[0]), g.X(x[1]), g.Y(y[2]), attrs)
    for (label, cls, filled, _, x, y), (px, py) in zip(points, dots):
        look = f'fill="var(--{cls})" stroke="var(--surface)"' if filled else f'fill="var(--surface)" stroke="var(--{cls})" stroke-width="2"'
        g.add(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="6" {look}><title>{label}: {x[1]:.2f}× / {y[1]:.2f}×</title></circle>')
        # the four follow the diagonal: typical inputs to the left, RN below, so that no two labels meet
        g.text(px + (-7 if filled else 9), py + (-10 if cls == 'directed' else 19), label, ' class="label"' + (' text-anchor="end"' if filled else ''))
    return g.svg()


def html(name, cpus, graph=None):
    """The graphs of a function (or `graph`, of no function) side by side, for a page of Markdown, each a link to
    the speed page of its CPU. cpus: {arch: name}."""
    out = []
    for arch in SIDES:
        href = f'{SITE}?cpu={arch}' + ('' if graph else f'#{name}')
        out.append(f'<a href="{href}"><img src="{SITE}inserts/{graph or name}.{arch}.svg" alt="{name} on {cpus[arch]}" width="49%"></a>')
    return '<p>\n' + '\n'.join(out) + '\n</p>'


def write_all(cpus, directory):
    """Write the graphs of `cpus` of site/speed/data.js, remove those of functions that are gone, and return their number."""
    os.makedirs(directory, exist_ok=True)
    files = {}
    for cpu in cpus:
        for f in cpu['functions']:
            if (svg := graph(f, cpu)) is not None:
                files[f'{f["name"]}.{cpu["arch"]}.svg'] = svg
        files[f'overview.{cpu["arch"]}.svg'] = overview(cpu, cpus)
        files[f'configs.{cpu["arch"]}.svg'] = configs(cpu, cpus)
    for name in os.listdir(directory):
        if name.endswith('.svg') and name not in files:
            os.remove(os.path.join(directory, name))
    for name, svg in files.items():
        with open(os.path.join(directory, name), 'w', encoding='utf-8') as out:
            out.write(svg)
    return len(files)
