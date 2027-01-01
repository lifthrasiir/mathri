/-
The table-maker's-dilemma axiom behind `mathri_erfif_cr` and `mathri_erfif_in`.

`erfif_cell` lists the binary32 inputs `0 < x < 0x1.322db0p3 = 1254107/2^17` (from where
`erfi x > 2^128`) whose `erfi x` lies within `2^-49·erfi x` of a point of the 25-bit grid (the
binary32 values and their midpoints), each with the cell `n` of the grid that holds `erfi x`:
`erfi x` lies strictly between the grid points `n` and `n + 1` (`Mathri.F32.g25`), which decides its
rounding in every mode. `erfi` is odd.

It is decided by `tools/tmd/tmd_erfif_cell.c`, which computes `erfi x` with MPFR for each of the
1092163287 inputs: 124 are listed, 272 s on 4 threads of a cloud x86 machine.
-/
module

public import Mathri.F32.Cell
public import Mathri.Special.Erfi.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats

/-- The positive inputs whose `erfi x` lies within `2^-49·erfi x` of the 25-bit grid, with the cell
of `erfi x`. -/
def erfifCellNear : List (Nat × Nat) := [
-- BEGIN erfifCellNear
  (0x00aa320c, 25171728),
  (0x012a320c, 41948944),
  (0x01aa320c, 58726160),
  (0x022a320c, 75503376),
  (0x02aa320c, 92280592),
  (0x032a320c, 109057808),
  (0x03aa320c, 125835024),
  (0x042a320c, 142612240),
  (0x04aa320c, 159389456),
  (0x052a320c, 176166672),
  (0x05aa320c, 192943888),
  (0x062a320c, 209721104),
  (0x06aa320c, 226498320),
  (0x072a320c, 243275536),
  (0x07aa320c, 260052752),
  (0x082a320c, 276829968),
  (0x08aa320c, 293607184),
  (0x092a320c, 310384400),
  (0x09aa320c, 327161616),
  (0x0a2a320c, 343938832),
  (0x0aaa320c, 360716048),
  (0x0b2a320c, 377493264),
  (0x0baa320c, 394270480),
  (0x0c2a320c, 411047696),
  (0x0caa320c, 427824912),
  (0x0d2a320c, 444602128),
  (0x0daa320c, 461379344),
  (0x0e2a320c, 478156560),
  (0x0eaa320c, 494933776),
  (0x0f2a320c, 511710992),
  (0x0faa320c, 528488208),
  (0x102a320c, 545265424),
  (0x10aa320c, 562042640),
  (0x112a320c, 578819856),
  (0x11aa320c, 595597072),
  (0x122a320c, 612374288),
  (0x12aa320c, 629151504),
  (0x132a320c, 645928720),
  (0x13aa320c, 662705936),
  (0x142a320c, 679483152),
  (0x14aa320c, 696260368),
  (0x152a320c, 713037584),
  (0x15aa320c, 729814800),
  (0x162a320c, 746592016),
  (0x16aa320c, 763369232),
  (0x172a320c, 780146448),
  (0x17aa320c, 796923664),
  (0x182a320c, 813700880),
  (0x18aa320c, 830478096),
  (0x192a320c, 847255312),
  (0x19aa320c, 864032528),
  (0x1a2a320c, 880809744),
  (0x1aaa320c, 897586960),
  (0x1b2a320c, 914364176),
  (0x1baa320c, 931141392),
  (0x1c2a320c, 947918608),
  (0x1caa320c, 964695824),
  (0x1d2a320c, 981473040),
  (0x1daa320c, 998250256),
  (0x1e2a320c, 1015027472),
  (0x1eaa320c, 1031804688),
  (0x1f2a320c, 1048581904),
  (0x1faa320c, 1065359120),
  (0x202a320c, 1082136336),
  (0x20aa320c, 1098913552),
  (0x212a320c, 1115690768),
  (0x21aa320c, 1132467984),
  (0x222a320c, 1149245200),
  (0x22aa320c, 1166022416),
  (0x232a320c, 1182799632),
  (0x23aa320c, 1199576848),
  (0x242a320c, 1216354064),
  (0x24aa320c, 1233131280),
  (0x252a320c, 1249908496),
  (0x25aa320c, 1266685712),
  (0x262a320c, 1283462928),
  (0x26aa320c, 1300240144),
  (0x272a320c, 1317017360),
  (0x27aa320c, 1333794576),
  (0x282a320c, 1350571792),
  (0x28aa320c, 1367349008),
  (0x292a320c, 1384126224),
  (0x29aa320c, 1400903440),
  (0x2a2a320c, 1417680656),
  (0x2aaa320c, 1434457872),
  (0x2b2a320c, 1451235088),
  (0x2baa320c, 1468012304),
  (0x2c2a320c, 1484789520),
  (0x2caa320c, 1501566736),
  (0x2d2a320c, 1518343952),
  (0x2daa320c, 1535121168),
  (0x2e2a320c, 1551898384),
  (0x2eaa320c, 1568675600),
  (0x2f2a320c, 1585452816),
  (0x2faa320c, 1602230032),
  (0x302a320c, 1619007248),
  (0x30aa320c, 1635784464),
  (0x312a320c, 1652561680),
  (0x31aa320c, 1669338896),
  (0x322a320c, 1686116112),
  (0x32aa320c, 1702893328),
  (0x332a320c, 1719670544),
  (0x33aa320c, 1736447761),
  (0x342ea3d2, 1753882303),
  (0x34cdc03c, 1775260801),
  (0x34cff91f, 1775589463),
  (0x35fd7677, 1813905544),
  (0x36326e1f, 1821551739),
  (0x375f6109, 1861754061),
  (0x386f7eff, 1896758796),
  (0x3b52df54, 1994122175),
  (0x3ba5434a, 2004153891),
  (0x3bed9608, 2014058372),
  (0x3c272039, 2021207296),
  (0x3c52c058, 2027660317),
  (0x3dfde647, 2082469936),
  (0x3e34d11a, 2090620742),
  (0x3f1ad070, 2123175007),
  (0x3f260032, 2125625740),
  (0x3f2cc11d, 2127173350),
  (0x3f304ebe, 2128009843),
  (0x3f330600, 2128660054),
  (0x3f8f066e, 2147972100),
  (0x3facb17c, 2158196574)
-- END erfifCellNear
]

/-- The statement of the axiom, for a list of near inputs. -/
def ErfifCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x → val x < 1254107 / 2 ^ 17 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Mathri.Special.Erfi.erfi (val x) ∧ Mathri.Special.Erfi.erfi (val x) < g25 (n + 1)
    | none => ∃ n : ℕ,
        g25 n < Mathri.Special.Erfi.erfi (val x) - 1 / 2 ^ 49 * Mathri.Special.Erfi.erfi (val x) ∧
        Mathri.Special.Erfi.erfi (val x) + 1 / 2 ^ 49 * Mathri.Special.Erfi.erfi (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_erfif_cell.c 49`. -/
axiom erfif_cell : ErfifCell erfifCellNear

end Mathri.TMD
