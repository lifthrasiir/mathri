#!/usr/bin/env node
// What the speed page does not show in green: the programs behind the fastest library at least as accurate by
// more than the noise (1.1 times).
//
//     tools/bench/speed_gaps.js [--sum] [FUNC...]       without FUNC, every function; --sum: one line for each function
//
// A line is a program on a machine, for a number of lanes, a metric and a domain; then, for each rounding mode that
// has a gap, its cycles, those of the library, its name and the ratio. Made from docs/timings/*.tsv by tools/bench/site_speed.py.
'use strict';
const fs = require('fs'), os = require('os'), path = require('path'), {execFileSync} = require('child_process');
const root = path.resolve(__dirname, '../..'), P = require(path.join(root, 'site/speed/pareto.js'));
const args = process.argv.slice(2), sum = args.includes('--sum'), names = args.filter(a => !a.startsWith('--'));
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'gaps-')), file = path.join(dir, 'data.js');
execFileSync(process.env.PYTHON || (process.platform === 'win32' ? 'python' : 'python3'), [path.join(root, 'tools/bench/site_speed.py'), '-o', file]);
const text = fs.readFileSync(file, 'utf8');
fs.rmSync(dir, {recursive: true});
const SPEED = new Function(text + 'return SPEED;')();  // a script, not JSON: it has infinities
const opt = {libs: true, own: false, libsNoFma: false}, rows = new Map(), fns = new Map();
for (const cpu of SPEED.cpus)
  for (const f of cpu.functions) {
    if (names.length && !names.includes(f.name)) continue;
    for (let w = 0; w < 4; w++)
      for (const m of P.METRICS)
        for (const c of P.CASES)
          for (const g of P.status(f, c, m, w, opt)?.gaps ?? []) {
            if (g.ratio <= P.NOISE) continue;
            const k = [g.q.p.name.slice(7) + ':' + g.q.p.lanes, cpu.arch, m, c.domain ? 'log' : 'typical'].join('  ');
            if (!rows.has(k)) rows.set(k, []);
            rows.get(k).push(`${P.MODES[c.mode]} ${g.q.y} / ${g.by.y} ${g.by.l.lib} = ${g.ratio.toFixed(2)}`);
            const s = fns.get(f.name) ?? {n: 0, max: 0};
            s.n++; s.max = Math.max(s.max, g.ratio);
            fns.set(f.name, s);
          }
  }
if (sum) for (const [f, s] of [...fns].sort((a, b) => b[1].n - a[1].n)) console.log(`${f}  ${s.n} cells, at most ${s.max.toFixed(2)}`);
else for (const [k, v] of rows) console.log(k + '   ' + v.join(', '));
