# Working on Mathri

## Running Lean

- Run every Lean process under `tools/leanw`, never bare:
  - one file: `tools/leanw lake env lean -M 8000 File.lean`;
  - one module: `tools/leanw lake build Mathri.X`.

  `tools/leanw` samples the memory of the whole process tree every second (via `tools/memtree.py`) and kills it above 8 GB (`LEANW_MAX_GB`) or after 1500 s (`LEANW_TIMEOUT`). `-M` alone does not cap memory: runaway proofs have reached 11 GB.
- For a full build, use `tools/buildpar.py`. A plain `lake build` starts every ready module at once, and their memory adds up past the cap, especially after an edit low in the import graph.
  - Mathlib and FloatLib account for about 3.3 GB of each process's resident memory, but those are shared, memory-mapped `.olean` pages. What adds up across processes is each process's private memory.
- Keep the hypothesis context small before `omega` or `nlinarith`: move the step into a standalone lemma, or `clear` first. With large contexts, `omega` on goals with big powers of two has exhausted memory.

## Compile time: 10 s per module

A module that takes more than 10 s to compile (wall time, one file, about 2–4 s of which is loading imports) is a bug to fix, not normal.

- **`nlinarith` in a large context is the usual cause.** Find the product fact it needs (e.g. `mul_pos hR0 hc0`), state it, and use `linarith`. Otherwise write a direct lemma.
- **Bare `linarith` in long proofs also adds up.** Each call reprocesses every hypothesis in scope, and the profiler does not attribute most of that time. Use `linarith only [...]`, which restricts it to the listed facts; `linarith [...]` only adds facts.
  - `tools/lin_only.py FILE` rewrites every bare `linarith` in a file to a minimal `linarith only [...]`.
  - Mathlib's `linarith?` fails in this toolchain, even on trivial goals.
  - Give `have`s names: a fact hidden behind a later `this` cannot be named in an `only` list.
- If a module is still over 10 s, split long proofs into separate lemmas: the contexts are smaller, and Lean checks separate theorems in parallel.
- **Finding the slow part:**
  - Use `set_option profiler true` with a low `profiler.threshold` and sum the reported times per tactic.
  - When the profiler does not account for the wall time, time copies of the file truncated after successive lines, with `all_goals sorry` closing the proof.
- **Exception:** the generated `Mathri/Gen/*` modules may exceed 10 s. Their time is the kernel checking certificates (`decide +kernel`, `interval`), not proof style, and nothing but `Mathri/Gen/All.lean` imports them.

## Documentation and commits

- `README.md` holds only what applies to every function: the timing method, what the theorems promise, the scheme of the TMD axioms, FMA selection and the build.
- How a family is built and proved goes in `docs/<iso-c-name>.md` (e.g. `docs/sin.md`, `docs/pif.md`), linked from its row in the README table. That row also carries the libm timings. Never add paragraphs about one function to the README.
- Split commits by topic, into reviewable steps (e.g. the TMD axiom, the function, the FMA-free variant). A reorganization goes in its own commit.
