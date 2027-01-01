/-
The axioms of `mathri_logisticf_cr`, `mathri_log1pexpf_cr` and `mathri_logitf_cr`
(docs/logistic.md): the table-maker's dilemma on the 25-bit grid (binary32's values and their
midpoints, `Mathri.F32.g25`), decided by `tools/tmd/tmd_logisticf_cell.c` with MPFR for every binary32 `x` with

* `logistic`: `-104 < x < 18`, `2^-15 ≤ |x|` (341835776 inputs);
* `log1pexp`: `-104 < x < 24` (every one, those below `2^-30` by monotonicity);
* `logit`, its magnitude: `0 < x < 1`, `x ≠ 1/2` (1065353214 inputs).

Either `x` is listed (by its word, with its sign) with the cell `n` that holds the value `F x`, or the
cell of `F x` holds every real within `2^-50·F x` of it. A positive real in that cell rounds like
`F x` in every mode (`Mathri.F32.isRound_of_cell_signed`), and the programs' kernels lie within
`2^-50·F x` of `F x` (`Mathri.Special.Logistic.F64.Kernel`).

Audit: the lists between the markers are the tool's output, byte for byte,

    cc -O2 -o tmd_logisticf_cell tools/tmd/tmd_logisticf_cell.c -lmpfr -lgmp -lpthread
    for f in logistic log1pexp logit; do
      ./tmd_logisticf_cell $f 50 | diff - <(sed -n "/^-- BEGIN ${f}fCellNear/,/^-- END ${f}fCellNear/p" Mathri/Special/Logistic/F32/CR/TMD.lean)
    done
-/
module

public import Mathri.F32.Cell
public import Mathri.Special.Logistic.Real

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats

/-- For every finite binary32 `x` of `D`: `x` is listed in `near` (by its word) with the cell of the
25-bit grid that holds `F x`, or that cell holds every real within `2^-50·F x` of `F x`. -/
def FCell (D : ℝ → Prop) (F : ℝ → ℝ) (near : List (ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, Fin32 x → D (val x) →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < F (val x) ∧ F (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < F (val x) - 1 / 2 ^ 50 * F (val x) ∧
        F (val x) + 1 / 2 ^ 50 * F (val x) < g25 (n + 1)

/-- The range of the axiom of `logistic`. -/
def LgDom (x : ℝ) : Prop := -104 < x ∧ x < 18 ∧ 1 / 2 ^ 15 ≤ |x|
/-- The range of the axiom of `log1pexp`. -/
def SpDom (x : ℝ) : Prop := -104 < x ∧ x < 24
/-- The range of the axiom of `logit`, on its magnitude. -/
def LtDom (x : ℝ) : Prop := 0 < x ∧ x < 1 ∧ x ≠ 1 / 2

/-- The inputs whose `logistic x` lies within `2^-50·logistic x` of the grid. -/
def logisticfCellNear : List (Nat × Nat) := [
-- BEGIN logisticfCellNear
  (0x3a689801, 2113936658),
  (0x3b128604, 2113947970),
  (0x3be3a43c, 2113987491),
  (0x3d21bc81, 2114260408),
  (0x3d91300f, 2114523656),
  (0x4091c7e6, 2130357519),
  (0x40d715ff, 2130666053),
  (0x40d8e0a3, 2130668249),
  (0xba689801, 2113914330),
  (0xba928601, 2113910461),
  (0xbb128604, 2113891706),
  (0xbbe3a43c, 2113812664),
  (0xbd21bc81, 2113266830),
  (0xbd91300f, 2112740335),
  (0xbe104170, 2111569632),
  (0xbf1964d0, 2104166754),
  (0xc236bd8c, 1024494169)
-- END logisticfCellNear
]

/-- The inputs whose `log1pexp x` lies within `2^-50·log1pexp x` of the grid. -/
def log1pexpfCellNear : List (Nat × Nat) := [
-- BEGIN log1pexpfCellNear
  (0x3182e306, 2120410159),
  (0x3182e307, 2120410159),
  (0x3182e308, 2120410159),
  (0x3182e309, 2120410160),
  (0x3182e30a, 2120410160),
  (0x3182e30b, 2120410160),
  (0x34041718, 2120410162),
  (0x34c20b8b, 2120410166),
  (0x398b9622, 2120414626),
  (0x39ea41d0, 2120417657),
  (0x3a294d42, 2120420997),
  (0x3ad68ba7, 2120437633),
  (0x3aef7621, 2120440825),
  (0x3df75dd8, 2122497739),
  (0x3e4cf30b, 2123935788),
  (0x40a3f888, 2169000520),
  (0xb36fa39f, 2120410159),
  (0xb3f7d1d0, 2120410157),
  (0xb4bdf475, 2120410153),
  (0xb6a7df55, 2120410076),
  (0xbaf42cfc, 2120378920),
  (0xbb0fba1c, 2120373386),
  (0xbd8079eb, 2119374185),
  (0xbdf75dd8, 2118444885),
  (0xbe6064b3, 2116934706),
  (0xbee22485, 2113693983),
  (0xc0569697, 2048502568),
  (0xc090bb16, 2019680758),
  (0xc236bd8c, 1024494169)
-- END log1pexpfCellNear
]

/-- The inputs whose `|logit x|` lies within `2^-50·|logit x|` of the grid. -/
def logitfCellNear : List (Nat × Nat) := [
-- BEGIN logitfCellNear
  (0x01d5abc5, 2236989529),
  (0x0212e5b3, 2236906051),
  (0x02263f3b, 2236873614),
  (0x022ae487, 2236866388),
  (0x053143c8, 2235766565),
  (0x064cb44b, 2235365428),
  (0x07c060fa, 2234836595),
  (0x0bc682e6, 2233374733),
  (0x0dc8bba4, 2232644999),
  (0x0f61ff63, 2232068809),
  (0x111c87f8, 2231438269),
  (0x1232419f, 2230711851),
  (0x13cfa209, 2229541645),
  (0x145cb6d4, 2229146205),
  (0x14907055, 2229005100),
  (0x158772eb, 2228311975),
  (0x166e30c7, 2227652618),
  (0x16c5ee7a, 2227386280),
  (0x16f8b667, 2227266545),
  (0x18b06f2a, 2225992925),
  (0x1a7499e4, 2224731423),
  (0x1a8446cb, 2224690313),
  (0x1a9a75b2, 2224609027),
  (0x1aaa2b1e, 2224558248),
  (0x1aac80dc, 2224551103),
  (0x1b7679ff, 2224000601),
  (0x1b81ab52, 2223973932),
  (0x1bc5db4c, 2223752391),
  (0x1e88452d, 2221767447),
  (0x1f116ab8, 2221369979),
  (0x20428e11, 2220490536),
  (0x22925ad4, 2218822746),
  (0x22c096e2, 2218678815),
  (0x2423c085, 2217673633),
  (0x277a8e47, 2215270185),
  (0x28e3fa26, 2213866430),
  (0x2a341308, 2211933312),
  (0x2a77cbd2, 2211598568),
  (0x2f3e4465, 2204607403),
  (0x2fd6bbb7, 2203753742),
  (0x315f3a4e, 2201532608),
  (0x31c70b5f, 2200926025),
  (0x326168e8, 2200068773),
  (0x32adc5eb, 2199614764),
  (0x3489cc36, 2196086154),
  (0x371a7781, 2188578482),
  (0x39d41d52, 2180250664),
  (0x3a086c68, 2179194116),
  (0x3b4e9c2c, 2171627589),
  (0x3d4f94ab, 2155287047),
  (0x3de6f3cd, 2148010091)
-- END logitfCellNear
]

/-- **The axiom of `logistic`**, decided by `tools/tmd/tmd_logisticf_cell.c logistic 50`. -/
axiom logisticf_cell : FCell LgDom Mathri.Special.Logistic.logistic logisticfCellNear

/-- **The axiom of `log1pexp`**, decided by `tools/tmd/tmd_logisticf_cell.c log1pexp 50`. -/
axiom log1pexpf_cell : FCell SpDom Mathri.Special.Logistic.log1pexp log1pexpfCellNear

/-- **The axiom of `logit`**, decided by `tools/tmd/tmd_logisticf_cell.c logit 50`. -/
axiom logitf_cell : FCell LtDom (fun x => |Mathri.Special.Logistic.logit x|) logitfCellNear

end Mathri.TMD
