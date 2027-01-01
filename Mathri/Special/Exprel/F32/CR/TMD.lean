/-
The axiom of `mathri_log1mexpf_cr` and `_in` (docs/exprel.md): the table-maker's dilemma of
`-log(1 - e^x)` on the 25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided
by `tools/tmd/tmd_log1mexpf_cell.c` with MPFR for every binary32 `x` with `-104 < x < 0` (1120927743
inputs).

Either `x` is listed (by its word) with the cell `n` that holds the value, or that cell holds every
real within `2^-49` of the value, relatively: the binary64 kernel is within `2^3` ulp, at most `2^-49`
(`Mathri.Special.Exprel.lmV_cell`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_log1mexpf_cell tools/tmd/tmd_log1mexpf_cell.c -lmpfr -lgmp -lpthread
    ./tmd_log1mexpf_cell 49 | diff - <(sed -n '/^-- BEGIN/,/^-- END/p' Mathri/Special/Exprel/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathri.Special.Exprel.Real

@[expose] public section

namespace Mathri.TMD

open Mathri.Special

open Mathri.F32 FloatLib.Floats

/-- For every finite binary32 `-104 < x < 0`: `x` is listed in `near` (by its word) with the cell of
the 25-bit grid that holds `v = -log1mexp x`, or that cell holds every real within `2^-49·v` of `v`. -/
def LmCell (near : List (ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, Fin32 x → -104 < val x → val x < 0 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < -Exprel.log1mexp (val x) ∧ -Exprel.log1mexp (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < -Exprel.log1mexp (val x) - 1 / 2 ^ 49 * -Exprel.log1mexp (val x) ∧
        -Exprel.log1mexp (val x) + 1 / 2 ^ 49 * -Exprel.log1mexp (val x) < g25 (n + 1)

/-- The inputs whose `-log1mexp x` lies within `2^-49` of the grid, relatively. -/
def log1mexpfCellNear : List (Nat × Nat) := [
-- BEGIN log1mexpfCellNear
  (0x81d5abc5, 2236989529),
  (0x8212e5b3, 2236906051),
  (0x82263f3b, 2236873614),
  (0x822ae487, 2236866388),
  (0x83d2f29f, 2236266074),
  (0x853143c8, 2235766565),
  (0x864cb44b, 2235365428),
  (0x87c060fa, 2234836595),
  (0x8b265d7b, 2233602749),
  (0x8bc682e6, 2233374733),
  (0x8dc8bba4, 2232644999),
  (0x8f61ff63, 2232068809),
  (0x911c87f8, 2231438269),
  (0x91774bdf, 2231267036),
  (0x91b257e3, 2231075004),
  (0x91d8ab91, 2230972943),
  (0x9232419f, 2230711851),
  (0x93cfa209, 2229541645),
  (0x93fcd84a, 2229438359),
  (0x945cb6d4, 2229146205),
  (0x94907055, 2229005100),
  (0x955d60fc, 2228417811),
  (0x958772eb, 2228311975),
  (0x95d9dac2, 2228062815),
  (0x965ae42e, 2227696917),
  (0x966e30c7, 2227652618),
  (0x96c5ee7a, 2227386280),
  (0x96f8b667, 2227266545),
  (0x98b06f2a, 2225992925),
  (0x997fb389, 2225434972),
  (0x9a10bbc9, 2225006536),
  (0x9a21db87, 2224947909),
  (0x9a3de5e8, 2224864143),
  (0x9a7499e4, 2224731423),
  (0x9a8446cb, 2224690313),
  (0x9a9a75b2, 2224609027),
  (0x9aaa2b1e, 2224558248),
  (0x9aac80dc, 2224551103),
  (0x9adfd25d, 2224414560),
  (0x9b7679ff, 2224000601),
  (0x9b81ab52, 2223973932),
  (0x9bc5db4c, 2223752391),
  (0x9dc9e7c1, 2222288137),
  (0x9e6bc9fa, 2221843391),
  (0x9e88452d, 2221767447),
  (0x9f116ab8, 2221369979),
  (0xa0428e11, 2220490536),
  (0xa06fdc0f, 2220380782),
  (0xa0f3e599, 2220008621),
  (0xa26b5068, 2218937178),
  (0xa2925ad4, 2218822746),
  (0xa2c096e2, 2218678815),
  (0xa2f6d580, 2218548711),
  (0xa3ac5bf1, 2218010183),
  (0xa423c085, 2217673633),
  (0xa4a8fb14, 2217293744),
  (0xa505a469, 2217053343),
  (0xa5be734f, 2216504219),
  (0xa5f12e61, 2216380405),
  (0xa710ab4a, 2215558142),
  (0xa758eec4, 2215345733),
  (0xa77a8e47, 2215270185),
  (0xa7a51454, 2215125539),
  (0xa8e3fa26, 2213866431),
  (0xa9e6126b, 2212403205),
  (0xa9fd22f8, 2212303027),
  (0xaa3171fd, 2211948733),
  (0xaa6c2dff, 2211648913),
  (0xaada54a4, 2211004495),
  (0xab654bd4, 2210226293),
  (0xab703a1f, 2210177462),
  (0xab7f79b2, 2210112931),
  (0xac5e79a6, 2208804325),
  (0xac7eff20, 2208661262),
  (0xadfde00c, 2206485431),
  (0xae79d581, 2205775439),
  (0xaec7e29d, 2205282510),
  (0xaf52607d, 2204502051),
  (0xb00916c9, 2203497489),
  (0xb0fa7029, 2202138820),
  (0xb12f073c, 2201787669),
  (0xb1d3d20a, 2200860793),
  (0xb24ad3d8, 2200179466),
  (0xb3b03c80, 2198146370),
  (0xb47dbb38, 2196259501),
  (0xb4887ec5, 2196106072),
  (0xb4ad88f6, 2195602567),
  (0xb4e1011d, 2195057853),
  (0xb5a3775f, 2192820650),
  (0xb5cddaa1, 2192337130),
  (0xb65bfb05, 2190744306),
  (0xb6dbc0d8, 2189292842),
  (0xb7e10807, 2186335818),
  (0xb89ce99c, 2184184730),
  (0xb946cbcc, 2182235048),
  (0xb9a78176, 2181140712),
  (0xbb81ce65, 2170691339),
  (0xbbe1bdc7, 2168376568),
  (0xbdd295a5, 2150215847),
  (0xbe252ac6, 2145874350),
  (0xbf2273ab, 2122497739),
  (0xbf415f66, 2118444885),
  (0xc07d9eba, 2033873787),
  (0xc0906029, 2020197086),
  (0xc0b10f86, 1996725449),
  (0xc14a0d79, 1823995402),
  (0xc1920985, 1687529392),
  (0xc1c74c66, 1527428722),
  (0xc236bd8c, 1024494169)
-- END log1mexpfCellNear
]

/-- **The axiom of `log1mexp`**, decided by `tools/tmd/tmd_log1mexpf_cell.c 49`. -/
axiom log1mexpf_cell : LmCell log1mexpfCellNear

end Mathri.TMD
