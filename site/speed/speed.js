// The speed page: the summary of every function (#), and the graphs of one (#sin).
'use strict';

const $ = id => document.getElementById(id);
const DOMAIN_NAMES = ['Typical inputs', 'All inputs (log-uniform)'];
const FMA_NAMES = ['no FMA', 'FMA'];
const WIDTHS = ['Scalar', '128-bit', '256-bit', '512-bit'];
const LEVEL_VARS = LEVELS.map(l => `var(--${l})`);
const CPUS = SPEED.cpus;
for (const c of CPUS) c.byName = new Map(c.functions.map(f => [f.name, f]));
// The libraries that have a function, on any of the CPUs: how popular it is does not depend on the machine.
const implementers = new Map();
for (const c of CPUS)
  for (const f of c.functions) {
    if (!implementers.has(f.name)) implementers.set(f.name, new Set());
    for (const l of f.libs) implementers.get(f.name).add(l.lib);
  }
const view = {cpu: CPUS.find(c => c.arch === new URLSearchParams(location.search).get('cpu')) ?? CPUS[0], width: 0, sort: 'gap'};
let listed = [];  // the functions of the summary, in the order of its rows

// An element: h('td', {class: 'x', data-c: 3}, 'text', child, …).
function h(tag, attrs = {}, ...children) {
  const svg = tag.startsWith('svg:');
  const e = svg ? document.createElementNS('http://www.w3.org/2000/svg', tag.slice(4)) : document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) if (v !== undefined && v !== null && v !== false) e.setAttribute(k, v);
  e.append(...children.flat().filter(c => c !== null && c !== undefined));
  return e;
}
const cycles = y => y >= 99.95 ? y.toFixed(0) : y.toFixed(1);
const times = r => (r >= 9.95 ? r.toFixed(0) : r >= 1.995 ? r.toFixed(1) : r.toFixed(2)) + '×';
const options = () => ({libs: $('rivals').value !== 'own', own: $('rivals').value !== 'libs', libsNoFma: $('libsNoFma').checked});
const implName = q => q.kind === 'pair' ? callName(q) + ', RD + RU' : callName(q);
const callName = q => q.l ? `${LIBS[q.l.lib].name} ${q.l.name}` : (q.p.lanes > 1 ? `${q.p.name}_x${q.p.lanes}` : q.p.name);
const caseName = c => `${DOMAIN_NAMES[c.domain]}, ${FMA_NAMES[c.fma]}, ${MODES[c.mode]}`;

// ---- the states of all functions -----------------------------------------------------------------

const cache = new Map();
// {lat: [status by case], thr: […], score, worst} of every function, for a width, a CPU and the present options.
function states(width, cpu = view.cpu) {
  const opt = options(), key = JSON.stringify([cpu.arch, width, opt]);
  if (cache.has(key)) return cache.get(key);
  const out = new Map();
  for (const f of cpu.functions) {
    const s = {score: 0, worst: null, any: false};
    for (const m of METRICS) {
      s[m] = CASES.map(c => status(f, c, m, width, opt));
      s[m].forEach((x, i) => {
        if (!x) return;
        s.any = true;
        if (x.ratio <= NOISE) return;
        // round-to-nearest weighs as much as the three directed modes together
        s.score += Math.log2(x.ratio) * (CASES[i].mode ? 1 : 3);
        if (!s.worst || x.ratio > s.worst.x.ratio) s.worst = {x, m, c: CASES[i]};
      });
    }
    if (s.any) out.set(f.name, s);
  }
  cache.set(key, out);
  return out;
}

// ---- the tooltip ---------------------------------------------------------------------------------

function tip(e, lines) {
  const t = $('tip');
  t.replaceChildren(...lines);
  t.hidden = false;
  const r = t.getBoundingClientRect();
  t.style.left = Math.max(4, Math.min(e.clientX + 14, innerWidth - r.width - 6)) + 'px';
  t.style.top = (e.clientY + 16 + r.height > innerHeight ? Math.max(4, e.clientY - r.height - 10) : e.clientY + 16) + 'px';
}
const untip = () => { $('tip').hidden = true; };

function gapLine(g) {
  return h('div', {}, h('b', {}, times(g.ratio)), ` ${implName(g.q)}: ${cycles(g.q.y)}, but ${implName(g.by)}: ${cycles(g.by.y)}`,
    g.lib && g.lib !== g.by ? ` (${times(g.libRatio)} by ${implName(g.lib)})` : null);
}

// ---- the summary ---------------------------------------------------------------------------------

function tile(s) {
  if (!s) return h('span', {class: 'tile none'}, '·');
  return h('span', {class: `tile ${LEVELS[s.level]}${s.own ? ' own' : ''}`}, s.ratio >= 1.005 ? times(s.ratio).slice(0, -1) : null);
}
const sep = c => c.i === 8 ? 'sep' : c.mode === 0 && c.i ? 'sep2' : null;

// The functions of a CPU that the filters leave.
function matching(cpu) {
  const st = states(view.width, cpu), find = $('find').value.trim().toLowerCase(), group = $('group').value, bits = $('bits').value;
  return cpu.functions.filter(f => st.has(f.name) && (!group || f.group === group) && (!bits || f.bits === +bits) && f.name.includes(find));
}

function overview() {
  const st = states(view.width), all = matching(view.cpu);
  listed = $('onlyGaps').checked ? all.filter(f => st.get(f.name).worst) : [...all];
  const value = f => {
    if (view.sort === 'pop') return implementers.get(f.name).size;
    const s = st.get(f.name);
    return view.sort === 'gap' ? s.score : Math.max(...METRICS.map(m => s[m][view.sort]?.ratio ?? 0));
  };
  if (view.sort !== 'name') listed.sort((a, b) => value(b) - value(a));  // stable: names in order among equals

  const sorter = (key, text, attrs = {}) => h('th', {...attrs, scope: 'col', 'aria-sort': view.sort === key ? (key === 'name' ? 'ascending' : 'descending') : null},
    h('button', {type: 'button', 'data-sort': key}, text));
  const head = h('thead', {},
    h('tr', {}, h('th', {class: 'name'}), h('th'), DOMAIN_NAMES.map((d, i) => h('th', {colspan: 8, class: i ? 'sep' : null}, d)), h('th'), h('th')),
    h('tr', {}, h('th', {class: 'name'}), h('th'), [0, 4, 8, 12].map(i => h('th', {colspan: 4, class: sep(CASES[i])}, FMA_NAMES[CASES[i].fma])), h('th'), h('th')),
    h('tr', {}, sorter('name', 'Function', {class: 'name'}), h('th'), CASES.map(c => sorter(c.i, MODES[c.mode], {class: sep(c)})),
      sorter('pop', h('abbr', {title: 'Popularity'}, 'Pop.'), {class: 'sep'}), sorter('gap', 'Largest gap (sorts by all of them)')));

  // how many functions have a gap: on this CPU, and dimmed on the others, a click away
  const order = [view.cpu, ...CPUS.filter(c => c !== view.cpu)];
  const sums = order.map((cpu, row) => {
    const own = cpu === view.cpu, fs = own ? all : matching(cpu), s = states(view.width, cpu);
    const gap = fs.filter(f => s.get(f.name).worst).length;
    return h('tr', {class: [own ? null : 'other', row === order.length - 1 ? 'sums-end' : null].filter(Boolean).join(' ') || null, 'data-cpu': cpu.arch},
      h('th', {class: 'name cpu', scope: 'row'}, own ? h('span', {}, cpu.name) : h('button', {type: 'button', title: `Show the ${cpu.name}`}, cpu.name)),
      h('td', {class: 'which'}, METRICS.map(m => h('span', {class: 'sum'}, m))),
      CASES.map(c => h('td', {class: sep(c), 'data-sum': c.i}, METRICS.map(m => {
        const n = count(fs, s, m, c.i);
        return h('div', {class: 'sum'}, String(n[2] + n[3] + n[4]), h('i', {}, n.map((k, l) => k ? h('s', {style: `flex:${k};background:${LEVEL_VARS[l]}`}) : null)));
      }))),
      h('td'),
      h('td', {class: 'why'}, h('span', {}, h('b', {}, String(gap)), ` of ${fs.length} functions with a gap`)));
  });

  const rows = listed.map(f => {
    const s = st.get(f.name), w = s.worst, libs = Object.keys(LIBS).filter(l => implementers.get(f.name).has(l));
    return h('tr', {'data-f': f.name},
      h('th', {class: 'name', scope: 'row'}, h('a', {href: '#' + f.name}, f.name), f.norm && f.libs.length ? ' †' : null),
      h('td', {class: 'which'}, METRICS.map(m => h('span', {}, m))),
      CASES.map(c => h('td', {class: sep(c), 'data-c': c.i}, METRICS.map(m => tile(s[m][c.i])))),
      h('td', {class: 'pop sep', title: libs.map(l => LIBS[l].name).join(', ') || null}, String(libs.length)),
      h('td', {class: 'why'}, w ? [h('b', {}, times(w.x.ratio)), ` _${w.x.gaps[0].q.p.suffix} behind ${w.x.gaps[0].by.l ? LIBS[w.x.gaps[0].by.l.lib].name : '_' + w.x.gaps[0].by.p.suffix}${w.x.gaps[0].by.kind === 'pair' ? ', RD + RU' : ''}`,
        h('br'), `${METRIC_NAMES[w.m].toLowerCase()}, ${w.c.domain ? 'all' : 'typical'}, ${FMA_NAMES[w.c.fma]}, ${MODES[w.c.mode]}`] : null));
  });
  $('table').replaceChildren(h('table', {}, head, h('tbody', {}, sums, rows)),
    listed.length ? '' : h('p', {}, 'No function matches.'));
}
function count(fs, st, m, i) {
  const n = LEVELS.map(() => 0);
  for (const f of fs) { const s = st.get(f.name)[m][i]; if (s) n[s.level]++; }
  return n;
}

function legend() {
  const t = (cls, text, label) => h('span', {}, h('span', {class: 'tile ' + cls}, text), label);
  $('legend').replaceChildren(
    t('optimal', '', 'every program is Pareto-optimal'), t('near', '1.06', 'behind by 10% or less (noise)'),
    t('behind', '1.3', 'up to 1.5×'), t('far', '1.7', 'up to 2×'), t('worst', '2.4', 'more'),
    t('own behind', '1.3', 'only behind another Mathri program'), t('none', '·', 'no such program'),
    h('span', {}, 'FMA-free programs are compared with each other only, unless the box above holds them to the libraries.'),
    h('span', {}, 'A number is how many times slower the worst program is than the fastest one at least as accurate. † the errors of the libraries are measured otherwise than Mathri’s. _in is compared with two calls of a correctly rounded function, one in RD and one in RU.'),
    h('span', {}, `Pop. (popularity) is the number of other libraries, of the ${Object.keys(LIBS).length} compared, that have the function, on any CPU.`),
    view.cpu.errors ? h('span', {}, `The errors of the libraries were not measured on the ${view.cpu.name}: those measured on the ${view.cpu.errors} stand in for them.`) : '');
}

function overviewTip(e) {
  const td = e.target.closest('td[data-c], td[data-sum]');
  if (!td) return untip();
  const st = states(view.width);
  if (td.dataset.sum) {
    const c = CASES[td.dataset.sum];
    const cpu = CPUS.find(x => x.arch === td.parentNode.dataset.cpu), fs = matching(cpu), s = states(view.width, cpu);
    return tip(e, [h('div', {class: 't'}, `${cpu.name}: ${caseName(c)}`), ...METRICS.flatMap(m => [h('div', {class: 't'}, METRIC_NAMES[m]),
      ...count(fs, s, m, c.i).map((n, l) => n ? h('div', {}, h('b', {}, String(n)), ' ' + LEVEL_NAMES[l]) : null).filter(Boolean)])]);
  }
  const c = CASES[td.dataset.c], f = td.parentNode.dataset.f, s = st.get(f);
  tip(e, [h('div', {class: 't'}, `${f}: ${caseName(c)}`), ...METRICS.flatMap(m => {
    const x = s[m][c.i];
    return [h('div', {class: 't'}, METRIC_NAMES[m] + (!x ? ': no such program' : x.gaps.length ? '' : ': optimal')), ...(x ? x.gaps.map(gapLine) : [])];
  })]);
}

// ---- one function --------------------------------------------------------------------------------

// The points of a panel: those of its modes, merged when there are several (the median, with the range).
function panelPoints(f, domain, fma, modes, metric) {
  const by = new Map();
  for (const mode of modes)
    for (const q of points(f, CASES[(domain * 2 + 1 - fma) * 4 + mode], metric, view.width)) {
      if (!by.has(q.key)) by.set(q.key, []);
      by.get(q.key).push(q);
    }
  const median = a => a.sort((x, y) => x - y)[a.length >> 1];
  return [...by.values()].map(qs => ({...qs[0], x: qs.some(q => q.x === null) ? null : median(qs.map(q => q.x)),
    y: median(qs.map(q => q.y)), lo: Math.min(...qs.map(q => q.y)), hi: Math.max(...qs.map(q => q.y)), modes, domain, metric}));
}

function detail(f) {
  const el = $('detail'), opt = options(), split = $('split').checked;
  const modeSets = split ? [[0], [1], [2], [3]] : [[0], [1, 2, 3]];
  const panels = [];
  for (const metric of METRICS)
    for (const domain of [0, 1])
      for (const modes of modeSets) {
        const builds = [1, 0].map(fma => {
          const pts = panelPoints(f, domain, fma, modes, metric);
          return {fma, pts, gaps: gaps(pts, {fma}, opt) || []};
        });
        const shown = new Map();
        for (const b of builds) {
          const rivals = new Set(b.gaps.map(g => g.by.key));
          for (const q of b.pts)
            if (q.kind !== 'scalar' || rivals.has(q.key)) shown.set(q.key, q);
        }
        panels.push({metric, domain, modes, builds, shown: [...shown.values()]});
      }

  const at = listed.indexOf(f), near = d => { const g = listed[at + d]; return at >= 0 && g ? h('a', {href: '#' + g.name}, d < 0 ? `← ${g.name}` : `${g.name} →`) : null; };
  const kids = [
    h('div', {class: 'head'}, h('h2', {}, f.name), h('span', {}, `binary${f.bits}, ${view.cpu.name}`), h('nav', {}, h('a', {href: '#'}, 'All functions'), near(-1), near(1))),
    h('p', {class: 'facts'}, `Typical inputs: ${f.sets[0]}. All inputs: ${f.sets[1]}, log-uniform.`),
    f.norm && f.libs.length ? h('p', {class: 'note'}, `† Mathri bounds the error of ${f.name} relative to the modulus of the result and its condition; the errors of the libraries are of each part by itself, which can be far larger. They may be placed too far to the right, and a gap may be missing here.`) : null,
  ];
  const hasPrograms = f.programs.some(p => p.lanes === lanesOf(f, view.width));
  if (!hasPrograms) {
    el.replaceChildren(...kids.filter(Boolean), h('p', {}, `${f.name} has no ${WIDTHS[view.width]} version.`));
    return;
  }
  const grid = h('div', {class: 'panels'});
  el.replaceChildren(...kids.filter(Boolean), panelLegend(), grid, h('h3', {}, 'Behind the frontier'), gapTable(f, opt), h('h3', {}, 'All implementations: latency / throughput in cycles'), h('div', {class: 'scroll'}, implTable(f)));

  // the horizontal axis is that of all panels, the vertical one that of the panels of a metric and domain
  const xs = panels.flatMap(p => p.shown.map(q => q.x));
  const top = Math.max(2, ...xs.filter(x => x !== null));
  const cr = -Math.max(3, top * 0.14);
  const axis = {top: top * 1.06, cr, left: xs.includes(IN) ? 2 * cr : cr, wrong: xs.includes(null)};
  for (const p of panels) {
    const ys = panels.filter(q => q.metric === p.metric && q.domain === p.domain).flatMap(q => q.shown.flatMap(r => [r.lo, r.hi]));
    if (!ys.length) continue;
    const box = h('figure', {class: 'panel', style: 'margin:0'}, h('h4', {}, `${METRIC_NAMES[p.metric]}, ${p.modes.length > 1 ? 'RD RU RZ' : MODES[p.modes[0]]} `, h('span', {}, DOMAIN_NAMES[p.domain].toLowerCase())));
    grid.append(box);
    drawPanel(box, f, p, axis, [Math.min(...ys), Math.max(...ys)]);
  }
}

function panelLegend() {
  const icon = (...c) => h('svg:svg', {width: 26, height: 14}, ...c);
  const s = (i, text) => h('span', {}, i, text);
  const line = (color, w, extra) => h('svg:path', {d: 'M1 7H25', stroke: color, 'stroke-width': w, ...extra});
  return h('div', {class: 'legend'},
    s(icon(line('var(--fma)', 2), h('svg:circle', {cx: 13, cy: 7, r: 4, fill: 'var(--fma)'})), 'Mathri'),
    s(icon(line('var(--nofma)', 2), h('svg:rect', {x: 9.5, y: 3.5, width: 7, height: 7, fill: 'var(--nofma)'})), 'Mathri without FMA'),
    s(icon(h('svg:circle', {cx: 13, cy: 7, r: 3, fill: 'var(--lib)'})), 'library, by what it claims'),
    s(icon(h('svg:circle', {cx: 13, cy: 7, r: 3, fill: 'var(--surface)', stroke: 'var(--lib)', 'stroke-width': 1.5})), 'by its largest error measured, as it claims nothing'),
    h('span', {}, Object.entries(LIBS).filter(([k]) => view.cpu.functions.some(f => f.libs.some(l => l.lib === k))).map(([, l]) => `${l.mark} ${l.name}`).join(', ')),
    s(icon(h('svg:circle', {cx: 13, cy: 7, r: 3.5, fill: 'var(--surface)', stroke: 'var(--fma)', 'stroke-width': 1.5})), 'over “in”: _cr called in RD and in RU; elsewhere, a scalar program'),
    s(icon(line('var(--frontier)', 8)), 'Pareto frontier with FMA'),
    s(icon(line('var(--behind)', 3)), 'gap to the fastest one at least as accurate (dashed: only Mathri’s own)'));
}

function drawPanel(box, f, p, axis, [ymin, ymax]) {
  const W = Math.max(220, box.clientWidth - 8), H = 270, L = 36, R = W - (axis.wrong ? 44 : 10), T = 12, B = H - 34;
  const x0 = axis.left - (axis.top - axis.left) * 0.05;
  const X = x => x === null ? W - 20 : L + ((x === CR ? axis.cr : x === IN ? axis.left : x) - x0) / (axis.top - x0) * (R - L);
  const lo = Math.log(ymin / 1.12), hi = Math.log(ymax * 1.18);
  const Y = y => B - (Math.log(y) - lo) / (hi - lo) * (B - T);
  const svg = h('svg:svg', {viewBox: `0 0 ${W} ${H}`, height: H, role: 'img', 'aria-label': `${f.name}: ${box.firstChild.textContent}. The table below has the values.`});
  const add = (tag, attrs, ...c) => { const e = h('svg:' + tag, attrs, ...c); svg.append(e); return e; };
  const path = (d, attrs) => add('path', {d, fill: 'none', ...attrs});

  // grid and axes
  let ticks = [];
  for (let e = -2; e < 5; e++) for (const k of [1, 2, 5]) ticks.push(k * 10 ** e);
  ticks = ticks.filter(t => Math.log(t) > lo && Math.log(t) < hi);
  if (ticks.length < 3) {
    const step = [0.1, 0.2, 0.5, 1, 2, 5, 10, 20, 50, 100].find(s => (ymax * 1.18 - ymin / 1.12) / s <= 5) || 200;
    ticks = [];
    for (let t = Math.ceil(ymin / 1.12 / step) * step; t < ymax * 1.18; t += step) ticks.push(+t.toFixed(1));
  }
  for (const t of ticks) {
    path(`M${L} ${Y(t)}H${W - 6}`, {stroke: 'var(--grid)'});
    add('text', {x: L - 5, y: Y(t) + 4, 'text-anchor': 'end'}, String(+t.toFixed(2)));
  }
  let axisPath = `M${L} ${B}`;
  for (const cut of [...(axis.left < axis.cr ? [(X(IN) + X(CR)) / 2] : []), (X(CR) + X(-1)) / 2])
    axisPath += `H${cut - 3}m-2 4l4 -8m2 8l4 -8M${cut + 3} ${B}`;
  path(axisPath + `H${R}`, {stroke: 'var(--axis)'});
  const label = (x, s) => add('text', {x, y: B + 14, 'text-anchor': 'middle'}, s);
  label(X(CR), 'cr');
  if (axis.left < axis.cr) label(X(IN), 'in');
  const step = [1, 2, 5, 10].find(s => axis.top / s * 26 < X(axis.top) - X(0)) || 10;
  for (let t = 0; t <= axis.top; t += step) label(X(t), String(t));
  add('text', {x: (L + R) / 2, y: H - 5, 'text-anchor': 'middle'}, 'lg of the error in ulps');
  if (axis.wrong) label(X(null), 'wrong');

  // the frontier of what an FMA build could run, and the ladders, each accuracy with the program its name runs
  const stairs = pts => pts.map((q, i) => `${i ? 'V' + Y(q.y) : 'M' + X(q.x) + ' ' + Y(q.y)}H${i + 1 < pts.length ? X(pts[i + 1].x) : R}`).join('');
  const rivals = p.builds[0].pts.filter(q => q.x !== null && q.x !== IN && (q.kind === 'rung' || isRival(q, {fma: 1}, options())));
  if (rivals.length) path(stairs(frontier(rivals)), {stroke: 'var(--frontier)', 'stroke-width': 8, 'stroke-linejoin': 'round'});
  const colors = ['var(--nofma)', 'var(--fma)'];
  for (const b of [...p.builds].reverse()) {
    const rungs = b.pts.filter(q => q.kind === 'rung').sort((a, c) => a.x - c.x);
    if (rungs.length) path(stairs(rungs), {stroke: colors[b.fma], 'stroke-width': b.fma ? 2 : 1.5, opacity: 0.75});
  }

  // the gaps
  const taken = [], labels = [];
  for (const b of p.builds) {
    let said = null;
    for (const g of [...b.gaps].sort((a, c) => a.q.x - c.q.x)) {
      if (g.ratio <= NOISE) continue;
      const x = X(g.q.x) + (b.fma ? -2 : 2);
      path(`M${x} ${Y(g.q.y)}V${Y(g.by.y)}M${x - 4} ${Y(g.by.y)}h8`, {stroke: LEVEL_VARS[levelOf(g.ratio)], 'stroke-width': 3, 'stroke-dasharray': g.libRatio > NOISE ? null : '3 2'});
      if (times(g.ratio) !== said) labels.push({x, y: (Y(g.q.y) + Y(g.by.y)) / 2, d: 5, text: said = times(g.ratio), cls: 'ratio'});
    }
  }

  // the marks
  const layer = q => q.l ? 2 : q.p.fma;  // where they coincide, the circle leaves the corners of the square visible
  const marks = [...p.shown].sort((a, b) => layer(a) - layer(b)).map(q => {
    const x = X(q.x), y = Y(q.y), g = add('g', {'data-key': q.key});
    const put = (tag, attrs) => g.append(h('svg:' + tag, attrs));
    if (q.modes.length > 1 && q.hi > q.lo * 1.05) put('path', {d: `M${x} ${Y(q.lo)}V${Y(q.hi)}`, stroke: q.l ? 'var(--lib)' : colors[q.p.fma]});
    if (q.l) {
      const claimed = q.l.claim[q.modes[0]];
      put('circle', {cx: x, cy: y, r: 3, fill: claimed ? 'var(--lib)' : 'var(--surface)', stroke: claimed ? 'var(--surface)' : 'var(--lib)', 'stroke-width': claimed ? 1 : 1.5});
      labels.push({x, y, d: 5, text: LIBS[q.l.lib].mark, cls: 'mark', key: q.key});
    } else {
      const full = q.kind === 'rung' || q.kind === 'in', c = colors[q.p.fma], r = full ? 4.5 : 3.5;
      const look = {fill: full ? c : 'var(--surface)', stroke: full ? 'var(--surface)' : c, 'stroke-width': 1.5};
      if (q.p.fma) put('circle', {cx: x, cy: y, r, ...look});
      else put('rect', {x: x - r + 0.5, y: y - r + 0.5, width: 2 * r - 1, height: 2 * r - 1, ...look});
    }
    taken.push([x - 5, y - 5, x + 5, y + 5]);
    return {q, x, y, g};
  });

  // each label where it hides the least
  for (const l of labels) {
    const w = l.text.length * 6.5 + 1, k = 10;
    let best = null;
    for (const [dx, dy] of [[l.d, 0], [-l.d - w, 0], [l.d - 1, -9], [l.d - 1, 9], [-l.d - w + 1, -9], [-l.d - w + 1, 9], [-w / 2, -11], [-w / 2, 11], [l.d + 10, 0], [-l.d - w - 10, 0]]) {
      const r = [l.x + dx, l.y + dy - k / 2, l.x + dx + w, l.y + dy + k / 2];
      let cost = r[0] < L || r[2] > W || r[1] < 0 || r[3] > B ? 1e4 : 0;
      for (const t of taken) cost += Math.max(0, Math.min(r[2], t[2]) - Math.max(r[0], t[0])) * Math.max(0, Math.min(r[3], t[3]) - Math.max(r[1], t[1]));
      if (!best || cost < best.cost - 0.5) best = {cost, r};
    }
    taken.push(best.r);
    add('text', {x: best.r[0], y: best.r[3] - 1, class: l.cls, 'data-key': l.key}, l.text);
  }

  // the nearest mark answers the pointer
  svg.addEventListener('pointermove', e => {
    const r = svg.getBoundingClientRect(), k = W / r.width, px = (e.clientX - r.left) * k, py = (e.clientY - r.top) * k;
    let hit = null, d = 24;
    for (const m of marks) { const dd = Math.hypot(m.x - px, m.y - py); if (dd < d) { d = dd; hit = m; } }
    highlight(hit && hit.q.key);
    if (hit) tip(e, pointLines(f, hit.q, p)); else untip();
  });
  svg.addEventListener('pointerleave', () => { highlight(null); untip(); });
  box.append(svg);
}

function highlight(key) {
  for (const e of $('detail').querySelectorAll('.panels [data-key]')) e.classList.toggle('fade', key !== null && e.dataset.key !== key);
}

const lg = x => x.toFixed(2).replace(/\.?0+$/, '').replace('-0', '0').replace(/^0\./, '0.');
function precision(f, l, t) {
  const c = l.claim[t % 4], e = l.ulp[t], claim = !c ? 'claims nothing' : c[0] === 'cr' ? 'claims correct rounding' : `${c[1]} ulp ${c[0]}`;
  return claim + (e === null ? '' : `, ${e >= 1e5 ? e.toExponential(1) : +e.toPrecision(4)} ulp measured${view.cpu.errors ? ` on the ${view.cpu.errors}` : ''}`) + (l.wrong[t] ? `, ${l.wrong[t]} results of the wrong kind` : '');
}
function pointLines(f, q, p) {
  const out = [h('div', {class: 't'}, implName(q) + (q.l || q.p.fma ? '' : ', no FMA'))];
  const v = q.l || q.p;
  if (q.kind === 'pair') return [...out, h('div', {}, h('b', {}, cycles(q.y)), ' cycles for the two calls that give the bounds of _in')];
  for (const m of q.modes) out.push(h('div', {}, h('b', {}, cycles(v[q.metric][q.domain * 4 + m])), ` cycles, ${MODES[m]}` + (q.l ? `; ${precision(f, q.l, q.domain * 4 + m)}` : '')));
  if (q.p) out.push(h('div', {}, q.p.acc === 'in' ? 'interval version' : `runs for ${q.p.names.replaceAll('-', '–').replaceAll(',', ', ')}` + (q.kind === 'scalar' ? ' (scalar)' : '')));
  for (const b of p.builds) for (const g of b.gaps) if (g.q.key === q.key) out.push(gapLine(g));
  return out;
}

function gapTable(f, opt) {
  const rows = new Map();  // by program and metric
  for (const metric of METRICS)
    for (const c of CASES)
      for (const g of status(f, c, metric, view.width, opt)?.gaps ?? []) {
        if (g.ratio <= NOISE) continue;
        const k = g.q.key + metric;
        if (!rows.has(k)) rows.set(k, {metric, q: g.q, n: 0, worst: g, at: c});
        const r = rows.get(k);
        r.n++;
        if (g.ratio > r.worst.ratio) { r.worst = g; r.at = c; }
      }
  if (!rows.size) return h('p', {}, 'Nothing by more than 10%.');
  return h('div', {class: 'scroll'}, h('table', {class: 'list'},
    h('thead', {}, h('tr', {}, ['Program', 'Build', 'Metric', 'Cases', 'Worst', 'Faster one', 'In'].map((s, i) => h('th', {class: [3, 4].includes(i) ? null : 'l', scope: 'col'}, s)))),
    h('tbody', {}, [...rows.values()].sort((a, b) => b.worst.ratio - a.worst.ratio).map(r => h('tr', {},
      h('td', {}, implName(r.q)), h('td', {class: 'l'}, FMA_NAMES[r.q.p.fma]), h('td', {class: 'l'}, METRIC_NAMES[r.metric].toLowerCase()), h('td', {}, `${r.n} of 8`), h('td', {}, times(r.worst.ratio)),
      h('td', {class: 'l'}, `${implName(r.worst.by)}: ${cycles(r.worst.by.y)} against ${cycles(r.worst.q.y)}`), h('td', {class: 'l'}, `${DOMAIN_NAMES[r.at.domain].toLowerCase()}, ${MODES[r.at.mode]}`))))));
}

function implTable(f) {
  const cell = v => [0, 1, 2, 3, 4, 5, 6, 7].map(t => h('td', {}, v.lat[t] === null ? '—' : `${cycles(v.lat[t])} / ${cycles(v.thr[t])}`));
  const lanes = lanesOf(f, view.width);
  return h('table', {class: 'list'},
    h('thead', {}, h('tr', {}, h('th', {rowspan: 2, scope: 'col'}, 'Implementation'), h('th', {rowspan: 2, class: 'l', scope: 'col'}, 'Accuracy (libraries: typical inputs, RN)'), DOMAIN_NAMES.map(d => h('th', {colspan: 4, scope: 'colgroup'}, d))),
      h('tr', {}, [...MODES, ...MODES].map(m => h('th', {scope: 'col'}, m)))),
    h('tbody', {},
      f.programs.filter(p => p.lanes === lanes).map(p => h('tr', {'data-key': `${p.name}/${p.lanes}/${p.fma}`}, h('td', {}, implName({p}), p.fma ? '' : ', no FMA'),
        h('td', {class: 'l'}, p.acc === 'in' ? 'interval' : 'runs for ' + p.names.replaceAll('-', '–').replaceAll(',', ', ')), cell(p))),
      f.libs.map(l => h('tr', {'data-key': l.lib}, h('td', {}, implName({l})), h('td', {class: 'l'}, precision(f, l, 0)), cell(l)))));
}

// ---- the page ------------------------------------------------------------------------------------

function cpus() {
  $('cpu').replaceChildren($('cpu').querySelector('legend'), ...CPUS.map(c =>
    h('label', {}, h('input', {type: 'radio', name: 'cpu', value: c.arch, ...(c === view.cpu ? {checked: ''} : {})}), c.name)));
}
// Show the timings of another CPU. The address keeps it, for links and a reload.
function choose(arch) {
  view.cpu = CPUS.find(c => c.arch === arch);
  const url = new URL(location);
  if (view.cpu === CPUS[0]) url.searchParams.delete('cpu'); else url.searchParams.set('cpu', arch);
  try { history.replaceState(null, '', url); } catch { /* a browser may refuse it for a file */ }
  for (const e of $('cpu').querySelectorAll('input')) e.checked = e.value === arch;
  legend();
  widths();
}
// The function that the address names: {name, f}, f undefined when this CPU has no timings of it, or null.
function named() {
  const name = decodeURIComponent(location.hash.slice(1));
  return CPUS.some(c => c.byName.has(name)) ? {name, f: view.cpu.byName.get(name)} : null;
}
function one({name, f}) {
  if (f) return detail(f);
  $('detail').replaceChildren(h('div', {class: 'head'}, h('h2', {}, name), h('nav', {}, h('a', {href: '#'}, 'All functions'))),
    h('p', {}, `There are no timings of ${name} on the ${view.cpu.name}.`));
}

function widths() {
  const legendEl = $('width').querySelector('legend');
  $('width').replaceChildren(legendEl, ...WIDTHS.map((w, i) => {
    const st = states(i), n = [...st.values()].filter(s => s.worst).length;
    return h('label', {title: `${n} of ${st.size} functions have a gap in some case`}, h('input', {type: 'radio', name: 'width', value: i, ...(i === view.width ? {checked: ''} : {})}), `${w} (${n}/${st.size})`);
  }));
}

let scroll = 0;
function show() {
  const f = named();
  untip();
  if (f && !$('overview').hidden) scroll = scrollY;
  const back = !f && $('overview').hidden;
  document.body.className = f ? 'detail' : 'overview';
  $('overview').hidden = !!f;
  $('detail').hidden = !f;
  document.title = (f ? f.name + ' – ' : '') + 'Mathri: speed against accuracy';
  overview();
  if (f) { one(f); scrollTo(0, 0); } else if (back) scrollTo(0, scroll);
}
function redraw() {
  const f = document.body.className === 'detail' && named();
  untip();
  overview();
  if (f) one(f);
}

$('controls').addEventListener('input', e => {
  if (e.target.name === 'cpu') choose(e.target.value);
  if (e.target.name === 'width') view.width = +e.target.value;
  if (['rivals', 'libsNoFma'].includes(e.target.id)) widths();
  redraw();
});
$('controls').addEventListener('submit', e => e.preventDefault());
$('table').addEventListener('click', e => {
  const b = e.target.closest('button[data-sort]'), td = e.target.closest('td[data-c]'), other = e.target.closest('tr.other');
  if (other) {
    choose(other.dataset.cpu);
    redraw();
    $('cpu').querySelector(':checked').focus({preventScroll: true});
  } else if (b) {
    view.sort = /^\d+$/.test(b.dataset.sort) ? +b.dataset.sort : b.dataset.sort;
    overview();
    $('table').querySelector(`button[data-sort="${view.sort}"]`).focus();
  } else if (td) location.hash = td.parentNode.dataset.f;
});
$('table').addEventListener('pointermove', overviewTip);
$('table').addEventListener('pointerleave', untip);
addEventListener('scroll', untip, {passive: true});
addEventListener('hashchange', show);
let last = innerWidth;
addEventListener('resize', () => { if (innerWidth !== last) { last = innerWidth; redraw(); } });
cpus();
legend();
widths();
show();
