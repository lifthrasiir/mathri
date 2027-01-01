# Brief for the optimization sessions of 2027-01-01 (temporary; the main session removes this file)

The user's request, in short: fix every configuration that the speed page does not show in green, i.e. every program more
than 1.1 times slower than the fastest libm at least as accurate. One main session collects the work on
`opt-20270101`; each other session takes the functions named in its prompt.

**Hard deadline: 19:00 KST = 10:00 UTC on 2027-01-01, set by the user.** Start nothing new after 09:30 UTC, have everything pushed by
09:45 UTC, then end your turn. Check `date -u` often. The account's usage limit may also stop you without notice: commit and
push each finished improvement at once, never a batch at the end.

## Set up (about 2 minutes)

    tools/setup_prebuilt.sh > /tmp/setup.log 2>&1      # the prebuilt .olean files, Lean, Mathlib's cache, .venv
    .venv/bin/pip install -q -r tools/m4cyc/requirements.txt ziglang
    export PATH=$HOME/.elan/bin:$PATH

Run it in the background and read code meanwhile. The release is older than the branch: modules changed since are rebuilt when you build
what needs them (`tools/buildpar.py --root Mathri.X`). Build only what your functions need.

## Work

1. `tools/speed_gaps.js FUNC...` lists the gaps of your functions (program:lanes, machine, metric, domain, modes). The Ryzen cells were
   measured at 361c672ac, older than the code: estimate the present C first, as some are fixed already. Only cells against a *library*
   count, and only the build with FMA has such rivals; do not make the FMA-free build slower.
2. Most gaps are in the directed modes (RD, RU, RZ) and on log-uniform inputs. Usual causes: a change of the rounding mode
   (about 90 cycles a call on the M4), an FMA-free `AnyMode` program run by the FMA build for want of one with FMA, a slow path for tiny, huge or
   saturated arguments, unpredictable branches. Read "No change of mode in the directed modes" in `DEVELOPING.md`,
   `Mathri/Registry/AnyNoFma.lean`, and `docs/<func>.md` first. Take the causes that cover most cells, and the largest ratios, first.
3. Estimate old and new with `tools/m4est.py` and `tools/zen5est.py` (`--mode RD`, `--log`, `name:LANES`, `--new x.c` with the output of
   `tools/emit1.py`; for special functions `--c build/mini` after `tools/mini_emit.py`). Try a design in C or in the IR before you prove it. Differences under
   10% are noise. Do not slow down round-to-nearest or the typical domain.
4. Everything is proved: no `sorry`, no new axiom (a `Mathri.TMD` axiom needs an exhaustive search, for which there is no time), no weaker statement or
   promise, no change of the ABI. Do not change `Mathri/IR.lean` or other modules that everything imports; put new lemmas in new modules. `CLAUDE.md` holds.
5. Test what you can: your programs against MPFR in all four modes (`tools/check_ext.py --c build/mini FUNC` for special functions; for the others
   compile the output of `emit1.py` with a small driver). The full print of the library and the tests of `c/` are the main session's.
   Say plainly in your report what you did not test.

## Commits

* Work on your own branch `claude/opt-20270101-<topic>` (from `opt-20270101`), push only there, open no pull request. Small commits by topic; each must build
  (the modules it touches, and `Mathri.Registry` or your `Mathri.Registry.Special.<Func>` where you changed a registration).
* **Do not commit generated C** (`c/impl`, `c/shared`, `c/special`, `c/complex`, `c/mathri*.h`, manifests): the main session prints it once after the
  merge. Edit `c/prelude.h`, `Mathri/Registry.lean`, `Mathri/Registry/AnyNoFma.lean`, `Mathri/Registry/Tables.lean` and `Mathri.lean` only where needed, with small local changes: other sessions edit them too.
* Update `docs/<func>.md` where it describes what changed; no table of timings.
* Keep `CHANGES.d/<topic>.md` current and committed with each improvement:
  a list of the files changed with one line on each; a table `program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X`,
  estimates by the two tools above for before *and* after (say so where a number is a measured one, or could not be estimated: leave it `—`, never a guess);
  and the gaps that are left, each with why.
* Spawn no subagents or sessions. Do not message other sessions. Nothing of this needs the user: decide, note it in your report, go on.
