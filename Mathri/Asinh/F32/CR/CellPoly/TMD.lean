/-
The axioms of the one-polynomial `mathri_asinhf_cr`, `mathri_acoshf_cr` and `mathri_atanhf_cr`
(docs/asinhf.md, "CellPoly"; docs/cellpoly.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every positive binary32 input
of the polynomial's domain by `tools/tmd/tmd_asinhf_cell.c <f> 3 50` with MPFR.

For such an `x`, either `x` is listed in `<f>fCellNear` with the cell `n` that holds `F(x)`, or the
cell of `F(x)` holds every real within `b(x) = 3·2^-50·F(x)` of it. A real in the cell of
`F(x)` rounds like `F(x)` in every mode (`Mathri.F32.roundAt_cell`), and the programs' binary64
result lies within `b(x)` of `F(x)` at the inputs that are not listed. The odd `asinh` and `atanh`
take `|x|`: the cells of `-F(x)` are those of `F(x)`, mirrored. Below `2^-12` (`asinh`, `atanh`)
and at `1` (`acosh`) the programs have paths of their own, which need no axiom.

The domains (positive words):
- `asinhf`: x ≥ 2^-12 (words `0x39800000 … 0x7f7fffff`), 163 listed;
- `acoshf`: x > 1 (words `0x3f800001 … 0x7f7fffff`), 144 listed;
- `atanhf`: 2^-12 ≤ x < 1 (words `0x39800000 … 0x3f7fffff`), 13 listed.

Audit: the lists between the markers are the tool's output, byte for byte,

    cc -O2 -o tmd_asinhf_cell tools/tmd/tmd_asinhf_cell.c -lmpfr -lgmp -lpthread
    for f in asinh acosh atanh; do
      ./tmd_asinhf_cell $f 3 50 | diff - <(sed -n "/^-- BEGIN ${f}fCellNear/,/^-- END ${f}fCellNear/p" \
        Mathri/Asinh/F32/CR/CellPoly/TMD.lean)
    done
-/
module

public import Mathri.F32.Cell
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axioms place in one cell: `3·2^-50·F`. -/
noncomputable def asinhfCellB (F : ℝ) : ℝ := 3 / 2 ^ 50 * F

/-- The inputs `2^-12 ≤ x` whose `Real.arsinh x` lies within `asinhfCellB` of the 25-bit grid, with the cell
of `Real.arsinh x`. -/
def asinhfCellNear : List (Nat × Nat) := [
-- BEGIN asinhfCellNear
  (0x39e89769, 1943088848),
  (0x3a5352c8, 1957078413),
  (0x3acd4843, 1973063803),
  (0x3afa8d3a, 1978997344),
  (0x3afea8e9, 1979535805),
  (0x3b5058cd, 1990242668),
  (0x3b563809, 1991012320),
  (0x3be4e68b, 2009713697),
  (0x3c09d03d, 2014551973),
  (0x3ca05aea, 2034282645),
  (0x3ca1078c, 2034371016),
  (0x3d0655d8, 2047647580),
  (0x3dbde5d0, 2071675094),
  (0x3df717d3, 2079129270),
  (0x3e5983ef, 2091897580),
  (0x3f09ffa1, 2114461717),
  (0x3fe1a91f, 2136281778),
  (0x4041409b, 2144541198),
  (0x40e62a97, 2153112498),
  (0x4119341d, 2155495117),
  (0x42a17fa5, 2168809732),
  (0x42eb3bb2, 2170387045),
  (0x43727d0d, 2173421666),
  (0x43aef614, 2174959950),
  (0x43b770a4, 2175158437),
  (0x441f488d, 2177473455),
  (0x44b4e0e0, 2180913986),
  (0x44d7b3ee, 2181345292),
  (0x450a0b68, 2181862915),
  (0x454f0281, 2182712659),
  (0x45abaf26, 2183773897),
  (0x45e19b90, 2184346715),
  (0x469142e5, 2186330687),
  (0x47ac8314, 2189598525),
  (0x47d2b0e2, 2190017799),
  (0x47e7296f, 2190212260),
  (0x47ffb38c, 2190423845),
  (0x481c5bff, 2190845989),
  (0x484d8ecf, 2191419708),
  (0x4924f63d, 2193865577),
  (0x492b0ca7, 2193941574),
  (0x493b6170, 2194132813),
  (0x49832d98, 2194838633),
  (0x49d29048, 2195831071),
  (0x4af7325a, 2198445007),
  (0x4b770db3, 2199171217),
  (0x4b88ff78, 2199279753),
  (0x4bdd65a5, 2199783061),
  (0x4c2ee398, 2200262617),
  (0x4c803f2c, 2200664171),
  (0x4ce04ebe, 2201250391),
  (0x4dbbe9de, 2202518390),
  (0x4e05f412, 2202890274),
  (0x4f64ab24, 2204904669),
  (0x4f8ffb03, 2205146420),
  (0x4f99cf82, 2205215671),
  (0x505e2c72, 2206328090),
  (0x505fef2e, 2206336366),
  (0x50666c5e, 2206366319),
  (0x515fc20a, 2207789175),
  (0x51ea304f, 2208563769),
  (0x52bb7744, 2209784064),
  (0x53a84e24, 2211124643),
  (0x542cf3d3, 2211880022),
  (0x542f989d, 2211895928),
  (0x5508e13b, 2213088380),
  (0x5539c419, 2213408599),
  (0x55a10e9a, 2213985755),
  (0x55b81be3, 2214126021),
  (0x5600826b, 2214475849),
  (0x58719e31, 2216318827),
  (0x5902af5d, 2216723435),
  (0x591bc863, 2216815538),
  (0x5a0f8e03, 2217499496),
  (0x5a1007c2, 2217501230),
  (0x5a50ef94, 2217696267),
  (0x5a842ba3, 2217819587),
  (0x5aba193c, 2217998989),
  (0x5aeb92b2, 2218122587),
  (0x5af77193, 2218148362),
  (0x5b000531, 2218166269),
  (0x5b18e163, 2218259313),
  (0x5b69c85f, 2218481997),
  (0x5b79890b, 2218516184),
  (0x5b8630d7, 2218554357),
  (0x5bc920bc, 2218766526),
  (0x5c2ffb5e, 2219059910),
  (0x5c569e88, 2219163974),
  (0x5d000341, 2219619872),
  (0x5d0b2d5b, 2219663713),
  (0x5d12c37f, 2219691539),
  (0x5d207e05, 2219738422),
  (0x5e68984e, 2220659778),
  (0x5e7bcaae, 2220701356),
  (0x5ee4c24a, 2221014468),
  (0x5f145685, 2221150768),
  (0x5f45b6ce, 2221301412),
  (0x602c40bc, 2221955951),
  (0x606923b5, 2222114640),
  (0x6075c5d6, 2222142307),
  (0x60afe32a, 2222330308),
  (0x6109180c, 2222563076),
  (0x6109ae2e, 2222565313),
  (0x610e7d46, 2222583314),
  (0x61a8438b, 2223033894),
  (0x623467ba, 2223433831),
  (0x625c7608, 2223538959),
  (0x62713366, 2223586096),
  (0x62f7a05a, 2223963290),
  (0x633134d9, 2224151268),
  (0x63ca8b82, 2224584747),
  (0x643c5793, 2224910039),
  (0x64627fa3, 2225006758),
  (0x6502c1af, 2225445532),
  (0x654b4e62, 2225676939),
  (0x655890d3, 2225710065),
  (0x65ba55ee, 2225994649),
  (0x65de7ca6, 2226087616),
  (0x6628c860, 2226306187),
  (0x662bbd63, 2226315292),
  (0x6747db99, 2227121605),
  (0x67b18803, 2227422907),
  (0x67d82167, 2227526053),
  (0x687e600e, 2227974883),
  (0x6894cb96, 2228057148),
  (0x68db140c, 2228259974),
  (0x69a510d0, 2228838372),
  (0x6a44c84a, 2229293927),
  (0x6af5041e, 2229772274),
  (0x6b251fde, 2229928786),
  (0x6b68cf96, 2230108893),
  (0x6b7c89b7, 2230151535),
  (0x6c31ffbb, 2230694966),
  (0x6c34a3d8, 2230702687),
  (0x6c590be4, 2230798949),
  (0x6c9f23eb, 2230999658),
  (0x6cec9d3a, 2231207615),
  (0x6d452a58, 2231422563),
  (0x6d71014f, 2231475196),
  (0x6df054f2, 2231656166),
  (0x6e34641e, 2231762663),
  (0x6eb1a8ec, 2231940369),
  (0x71699003, 2232920608),
  (0x72502527, 2233253814),
  (0x72ecc271, 2233469284),
  (0x7385dee8, 2233683226),
  (0x74096a73, 2233871782),
  (0x749aff3b, 2234085048),
  (0x76232b61, 2234643631),
  (0x7646a49d, 2234695200),
  (0x76be09de, 2234865296),
  (0x76f32e0b, 2234929934),
  (0x77196704, 2234990859),
  (0x78c19d9c, 2235597002),
  (0x7967ec37, 2235826030),
  (0x7997f30a, 2235896886),
  (0x79f08b30, 2236017302),
  (0x7a054203, 2236044180),
  (0x7a3d2a15, 2236136018),
  (0x7baca90d, 2236657200),
  (0x7c7e8d89, 2236940663),
  (0x7d18b8f4, 2237170147),
  (0x7f7e7321, 2238030783)
-- END asinhfCellNear
]

/-- The statement of the axiom of `asinhf`, for a list of near inputs. -/
def AsinhfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 12 ≤ val x →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Real.arsinh (val x) ∧ Real.arsinh (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < Real.arsinh (val x) - asinhfCellB (Real.arsinh (val x)) ∧
        Real.arsinh (val x) + asinhfCellB (Real.arsinh (val x)) < g25 (n + 1)

/-- **The axiom of `asinhf`**, decided by `tools/tmd/tmd_asinhf_cell.c asinh 3 50`. -/
axiom asinhf_cell : AsinhfCell asinhfCellNear

/-- The inputs `1 < x` whose `Real.arcosh x` lies within `asinhfCellB` of the 25-bit grid, with the cell
of `Real.arcosh x`. -/
def acoshfCellNear : List (Nat × Nat) := [
-- BEGIN acoshfCellNear
  (0x3fbf0ef7, 2129223835),
  (0x40629807, 2146424254),
  (0x40787f3a, 2147757818),
  (0x40d1d695, 2152247394),
  (0x41b5b653, 2162714381),
  (0x41d1a877, 2163915416),
  (0x4243b73e, 2166707870),
  (0x424d0074, 2166902336),
  (0x4270b7d1, 2167576083),
  (0x4296b2ab, 2168519060),
  (0x42afb693, 2169163253),
  (0x42dde10f, 2170141749),
  (0x43cee7aa, 2175663298),
  (0x43db811a, 2175911234),
  (0x44208636, 2177505997),
  (0x4510c05a, 2181962407),
  (0x4559f1c7, 2182820609),
  (0x45dc6414, 2184297654),
  (0x46be8be5, 2186899774),
  (0x48b6c3a1, 2192626863),
  (0x491116f2, 2193596382),
  (0x49c4e369, 2195690245),
  (0x4a03a512, 2196299716),
  (0x4a150688, 2196559784),
  (0x4a2be14f, 2196859005),
  (0x4af7325a, 2198445007),
  (0x4b770db3, 2199171217),
  (0x4b88ff78, 2199279753),
  (0x4bdd65a5, 2199783060),
  (0x4c2ee398, 2200262617),
  (0x4c803f2c, 2200664171),
  (0x4ce04ebe, 2201250391),
  (0x4dbbe9de, 2202518390),
  (0x4e05f412, 2202890274),
  (0x4f64ab24, 2204904669),
  (0x4f8ffb03, 2205146420),
  (0x4f99cf82, 2205215671),
  (0x505e2c72, 2206328090),
  (0x505fef2e, 2206336366),
  (0x50666c5e, 2206366319),
  (0x515fc20a, 2207789175),
  (0x51ea304f, 2208563769),
  (0x52bb7744, 2209784064),
  (0x53a84e24, 2211124643),
  (0x542cf3d3, 2211880022),
  (0x542f989d, 2211895928),
  (0x5508e13b, 2213088380),
  (0x5539c419, 2213408599),
  (0x55a10e9a, 2213985755),
  (0x55b81be3, 2214126021),
  (0x5600826b, 2214475849),
  (0x58719e31, 2216318827),
  (0x5902af5d, 2216723435),
  (0x591bc863, 2216815538),
  (0x5a0f8e03, 2217499496),
  (0x5a1007c2, 2217501230),
  (0x5a50ef94, 2217696267),
  (0x5a842ba3, 2217819587),
  (0x5aba193c, 2217998989),
  (0x5aeb92b2, 2218122587),
  (0x5af77193, 2218148362),
  (0x5b000531, 2218166269),
  (0x5b18e163, 2218259313),
  (0x5b69c85f, 2218481997),
  (0x5b79890b, 2218516184),
  (0x5b8630d7, 2218554357),
  (0x5bc920bc, 2218766526),
  (0x5c2ffb5e, 2219059910),
  (0x5c569e88, 2219163974),
  (0x5d000341, 2219619872),
  (0x5d0b2d5b, 2219663713),
  (0x5d12c37f, 2219691539),
  (0x5d207e05, 2219738422),
  (0x5e68984e, 2220659778),
  (0x5e7bcaae, 2220701356),
  (0x5ee4c24a, 2221014468),
  (0x5f145685, 2221150768),
  (0x5f45b6ce, 2221301412),
  (0x602c40bc, 2221955951),
  (0x606923b5, 2222114640),
  (0x6075c5d6, 2222142307),
  (0x60afe32a, 2222330308),
  (0x6109180c, 2222563076),
  (0x6109ae2e, 2222565313),
  (0x610e7d46, 2222583314),
  (0x61a8438b, 2223033894),
  (0x623467ba, 2223433831),
  (0x625c7608, 2223538959),
  (0x62713366, 2223586096),
  (0x62f7a05a, 2223963290),
  (0x633134d9, 2224151268),
  (0x63ca8b82, 2224584747),
  (0x643c5793, 2224910039),
  (0x64627fa3, 2225006758),
  (0x6502c1af, 2225445532),
  (0x654b4e62, 2225676939),
  (0x655890d3, 2225710065),
  (0x65ba55ee, 2225994649),
  (0x65de7ca6, 2226087616),
  (0x6628c860, 2226306187),
  (0x662bbd63, 2226315292),
  (0x6747db99, 2227121605),
  (0x67b18803, 2227422907),
  (0x67d82167, 2227526053),
  (0x687e600e, 2227974883),
  (0x6894cb96, 2228057148),
  (0x68db140c, 2228259974),
  (0x69a510d0, 2228838372),
  (0x6a44c84a, 2229293927),
  (0x6af5041e, 2229772274),
  (0x6b251fde, 2229928786),
  (0x6b68cf96, 2230108893),
  (0x6b7c89b7, 2230151535),
  (0x6c31ffbb, 2230694966),
  (0x6c34a3d8, 2230702687),
  (0x6c590be4, 2230798949),
  (0x6c9f23eb, 2230999658),
  (0x6cec9d3a, 2231207615),
  (0x6d452a58, 2231422563),
  (0x6d71014f, 2231475196),
  (0x6df054f2, 2231656166),
  (0x6e34641e, 2231762663),
  (0x6eb1a8ec, 2231940369),
  (0x71699003, 2232920608),
  (0x72502527, 2233253814),
  (0x72ecc271, 2233469284),
  (0x7385dee8, 2233683226),
  (0x74096a73, 2233871782),
  (0x749aff3b, 2234085048),
  (0x76232b61, 2234643631),
  (0x7646a49d, 2234695200),
  (0x76be09de, 2234865296),
  (0x76f32e0b, 2234929934),
  (0x77196704, 2234990859),
  (0x78c19d9c, 2235597002),
  (0x7967ec37, 2235826030),
  (0x7997f30a, 2235896886),
  (0x79f08b30, 2236017302),
  (0x7a054203, 2236044180),
  (0x7a3d2a15, 2236136018),
  (0x7baca90d, 2236657200),
  (0x7c7e8d89, 2236940663),
  (0x7d18b8f4, 2237170147),
  (0x7f7e7321, 2238030783)
-- END acoshfCellNear
]

/-- The statement of the axiom of `acoshf`, for a list of near inputs. -/
def AcoshfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 < val x →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Real.arcosh (val x) ∧ Real.arcosh (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < Real.arcosh (val x) - asinhfCellB (Real.arcosh (val x)) ∧
        Real.arcosh (val x) + asinhfCellB (Real.arcosh (val x)) < g25 (n + 1)

/-- **The axiom of `acoshf`**, decided by `tools/tmd/tmd_asinhf_cell.c acosh 3 50`. -/
axiom acoshf_cell : AcoshfCell acoshfCellNear

/-- The inputs `2^-12 ≤ x < 1` whose `Real.artanh x` lies within `asinhfCellB` of the 25-bit grid, with the cell
of `Real.artanh x`. -/
def atanhfCellNear : List (Nat × Nat) := [
-- BEGIN atanhfCellNear
  (0x39b89ba2, 1936799557),
  (0x3a71e7a1, 1961086795),
  (0x3a7a8d2e, 1962220133),
  (0x3ad637eb, 1974235118),
  (0x3aeafd43, 1976957606),
  (0x3afa8d25, 1978997361),
  (0x3b06f2f9, 1980622346),
  (0x3cb7ce0d, 2037361637),
  (0x3d112080, 2049073181),
  (0x3d90047c, 2065728223),
  (0x3dcd9576, 2073857697),
  (0x3ddc2ece, 2075792127),
  (0x3e94f69d, 2100480415)
-- END atanhfCellNear
]

/-- The statement of the axiom of `atanhf`, for a list of near inputs. -/
def AtanhfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 12 ≤ val x → val x < 1 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Real.artanh (val x) ∧ Real.artanh (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < Real.artanh (val x) - asinhfCellB (Real.artanh (val x)) ∧
        Real.artanh (val x) + asinhfCellB (Real.artanh (val x)) < g25 (n + 1)

/-- **The axiom of `atanhf`**, decided by `tools/tmd/tmd_asinhf_cell.c atanh 3 50`. -/
axiom atanhf_cell : AtanhfCell atanhfCellNear

end Mathri.TMD
