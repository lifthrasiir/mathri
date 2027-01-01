#!/usr/bin/env python3
"""A perfect hash for the exceptions of a binary32 function (`Mathri.IR.ExHash`).

Reads the keys (the words of the hard cases, any base Python reads: `0x3e19205e`, `1042849886`)
from the arguments, from the list of hard cases named by `--list` (the first word of each entry
between `-- BEGIN <name>` and `-- END <name>` in a `TMD.lean`), or from standard input, and prints
the `ExHash` with the fewest slots whose slot `(key * mul mod 2^32) >> (32 - bits)` differs for
every key:

    tools/gen/common/exhash.py --list tanfHard
    ⟨0xd7d6e077#32, 9⟩

The multipliers are tried in a fixed order (a seeded generator, then `FOUND`), so a rerun gives the same hash.
Lean checks the hash (`ExHash.ok`), so the keys only need to be the list's: in Lean,
`#eval ex.map (·.1.toNat)` prints them.
"""
import math
import pathlib
import random
import re
import sys

TRIES = 200_000
# found by trying all 2^31 odd multipliers, where the random ones need one more bit: tgammafHard at
# 10 bits, tanfInHard at 9
FOUND = [0x0004d827, 0x00a28453]


def find(keys):
    keys = sorted(set(keys))
    n = len(keys)
    rng = random.Random(0x6d617468)  # "math"
    muls = [rng.getrandbits(32) | 1 for _ in range(TRIES)] + FOUND
    for bits in range(max(1, math.ceil(math.log2(n))), 33):
        sh = 32 - bits
        for m in muls:
            if len({((k * m) & 0xFFFFFFFF) >> sh for k in keys}) == n:
                return m, bits
    raise SystemExit("no hash found")


def hard_keys(name):
    root = pathlib.Path(__file__).resolve().parents[3] / "Mathri"
    for f in sorted(root.rglob("TMD.lean")):
        m = re.search(rf"-- BEGIN {name}\n(.*?)-- END {name}", f.read_text(), re.S)
        if m:
            return [int(w, 0) for w in re.findall(r"\(\s*(0x[0-9a-fA-F]+|\d+)\s*,", m.group(1))]
    raise SystemExit(f"no list {name}")


def main():
    if sys.argv[1:2] == ["--list"]:
        keys = hard_keys(sys.argv[2])
    else:
        words = sys.argv[1:] or sys.stdin.read().replace(",", " ").replace("[", " ").replace("]", " ").split()
        keys = [int(w, 0) for w in words]
    if not keys:
        raise SystemExit("no keys")
    m, bits = find(keys)
    print(f"⟨0x{m:08x}#32, {bits}⟩")


if __name__ == "__main__":
    main()
