// What the speed page computes from the timings: no DOM here, so that node can run it too.
'use strict';

const MODES = ['RN', 'RD', 'RU', 'RZ'];
const METRICS = ['lat', 'thr'];
const METRIC_NAMES = {lat: 'Latency', thr: 'Throughput'};
const LIBS = {
  apple: {name: 'Apple', mark: 'A'}, glibc: {name: 'glibc', mark: 'G'}, musl: {name: 'musl', mark: 'M'},
  'llvm-libc': {name: 'LLVM-libc', mark: 'L'}, 'core-math': {name: 'CORE-MATH', mark: 'C'}, gsl: {name: 'GSL', mark: 'S'},
};
// Correct rounding stands this far left of an error of 1 ulp (lg 0): well past the 0.5 ulp (lg -1) of a
// library that is nearly correctly rounded but does not say that it is.
const CR = -3;
// The interval versions, further left. They stand apart: the only rivals of `_in` are the pairs of calls that
// give the same two bounds, a correctly rounded function in RD and again in RU.
const IN = 2 * CR;
// The latencies were measured with an `and` and an addition between the calls, which a pair has once, not twice.
const CHAIN = {lat: 5, thr: 0};
// Code layout alone moves a timing by up to 10%.
const NOISE = 1.1;

// The 16 cases, i = 0..15: domain, FMA, rounding mode. `t` indexes the lists of the data by case.
const CASES = [];
for (const domain of [0, 1])
  for (const fma of [1, 0])
    for (const mode of [0, 1, 2, 3]) CASES.push({i: CASES.length, domain, fma, mode, t: domain * 4 + mode});

const lanesOf = (f, width) => width === 0 ? 1 : (f.bits === 32 ? 2 : 1) << width;  // width: 0 scalar, 1 128-bit, …
const mantissa = f => f.bits === 32 ? 22 : 51;

// lg of a library's error in ulps, CR for correct rounding by its own claim, or null when it gives results of
// the wrong kind or no correct bit. An error measured above the claim counts, one below it does not: it is a
// lower bound.
function libPrecision(f, l, t) {
  if (l.wrong[t]) return null;
  const claim = l.claim[t % 4];
  if (claim && claim[0] === 'cr') return CR;
  const ulp = Math.max(claim ? claim[1] : 0, l.ulp[t] || 0);
  const lg = ulp > 0 ? Math.max(Math.log2(ulp), -1) : null;
  return lg === null || lg > mantissa(f) ? null : lg;
}

// The cost of the calls in RD and RU, one after the other (the change of the rounding mode between them, which
// is not counted, leaves them little to overlap), or null.
function pairCost(v, c, metric) {
  const [rd, ru] = [1, 2].map(m => v[metric][c.domain * 4 + m]);
  return rd === null || ru === null ? null : rd + ru - CHAIN[metric];
}

// Every implementation of f with a timing in a case: {key, kind, x, y, …}. kind is `rung` (a program of the
// ladder), `in` (the interval program), `lib`, `scalar` (a scalar program beside the vector ones) or `pair` (the
// two calls that could replace `in`).
function points(f, c, metric, width) {
  const out = [], lanes = lanesOf(f, width);
  for (const p of f.programs) {
    if (p.fma !== c.fma || p.lanes !== lanes || p[metric][c.t] === null) continue;
    const key = p.name + '/' + p.lanes + '/' + p.fma, pair = p.acc === 'cr' ? pairCost(p, c, metric) : null;
    out.push({key, kind: p.acc === 'in' ? 'in' : 'rung', p, x: {cr: CR, in: IN}[p.acc] ?? p.acc, y: p[metric][c.t]});
    if (pair !== null) out.push({key: key + '/pair', kind: 'pair', p, x: IN, y: pair});
  }
  // A vector call has the latency of several results: only its throughput compares with a scalar function's.
  if (width === 0 || metric === 'thr')
    for (const l of f.libs) {
      if (l[metric][c.t] !== null) out.push({key: l.lib, kind: 'lib', l, x: libPrecision(f, l, c.t), y: l[metric][c.t]});
      const pair = [1, 2].every(m => libPrecision(f, l, c.domain * 4 + m) === CR) ? pairCost(l, c, metric) : null;
      if (pair !== null) out.push({key: l.lib + '/pair', kind: 'pair', l, x: IN, y: pair});
    }
  if (width > 0 && metric === 'thr')
    for (const q of points(f, c, metric, 0))
      if (q.kind === 'rung') out.push({...q, kind: 'scalar'});
      else if (q.kind === 'pair' && q.p) out.push(q);
  return out.some(q => q.kind === 'in') ? out : out.filter(q => q.kind !== 'pair');
}

// The implementations that `opt` lets the ladder be compared with. The libraries were all built with FMA, so
// that they are no measure of the FMA-free programs unless asked for.
function isRival(q, c, opt) {
  if (q.x === null) return false;
  return q.l ? opt.libs && (c.fma === 1 || opt.libsNoFma) : opt.own;
}

// The programs of the ladder, and the interval program, that are off the Pareto frontier, each with the fastest rival at least as
// accurate (`by`) and, apart, the fastest library (`lib`): [{q, by, ratio, lib, libRatio}], the worst first.
// null when no public name has a program here.
function gaps(pts, c, opt) {
  const rungs = pts.filter(q => q.kind === 'rung' || q.kind === 'in');
  if (!rungs.length) return null;
  const rivals = pts.filter(q => isRival(q, c, opt)), out = [];
  for (const q of rungs) {
    let by = null, lib = null;
    for (const r of rivals) {
      if (r === q || r.x > q.x || r.y >= q.y || (r.x === IN) !== (q.x === IN)) continue;
      if (!by || r.y < by.y) by = r;
      if (r.l && (!lib || r.y < lib.y)) lib = r;
    }
    if (by) out.push({q, by, ratio: q.y / by.y, lib, libRatio: lib ? q.y / lib.y : 1});
  }
  return out.sort((a, b) => b.ratio - a.ratio);
}

const LEVELS = ['optimal', 'near', 'behind', 'far', 'worst'];
const LEVEL_NAMES = ['Pareto-optimal', 'behind by 10% or less (noise)', 'behind by up to 1.5×', 'behind by up to 2×', 'behind by more than 2×'];
const levelOf = ratio => ratio <= 1 ? 0 : ratio <= NOISE ? 1 : ratio <= 1.5 ? 2 : ratio <= 2 ? 3 : 4;

// The state of a function in a case: the worst gap of its ladder. `own`: only Mathri's own programs beat it by
// more than the noise.
function status(f, c, metric, width, opt) {
  const g = gaps(points(f, c, metric, width), c, opt);
  if (!g) return null;
  const ratio = g.length ? g[0].ratio : 1;
  return {gaps: g, ratio, level: levelOf(ratio), own: ratio > NOISE && !g.some(e => e.libRatio > NOISE)};
}

// The lower-left staircase of the points: [{x, y}], from the most accurate.
function frontier(pts) {
  const out = [];
  for (const q of [...pts].sort((a, b) => a.x - b.x || a.y - b.y))
    if (!out.length || q.y < out[out.length - 1].y) {
      if (out.length && out[out.length - 1].x === q.x) out.pop();
      out.push(q);
    }
  return out;
}

if (typeof module !== 'undefined')
  module.exports = {MODES, METRICS, CASES, LIBS, CR, IN, NOISE, LEVELS, points, gaps, status, frontier, libPrecision, lanesOf};
