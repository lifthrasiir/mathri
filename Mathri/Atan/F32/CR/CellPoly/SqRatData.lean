/-
Two quartics for the FMA-free binary32 arcsine and arccosine.
The quotient approximates the same P as the FMA kernel. The coefficients come
from interpolation of (arcsin(√w)/√w - 1)/w at the nine Chebyshev nodes of
[0, 1/4], with denominator constant 1. The certificate uses only the words.
-/
module

public import Mathri.Atan.F64.P0.SqData
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Atan.SqRat

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

def n0 : Nat := 0x3fc5555555555557
def n1 : Nat := 0xbfd2f14a55c5f281
def n2 : Nat := 0x3fc4670648d19f65
def n3 : Nat := 0xbf99eff09a713555
def n4 : Nat := 0x3f30d8bf1d0016f2

theorem n0_spec : Fin64 (d64 n0) ∧ val (d64 n0) = ((6004799503160663 / 2 ^ 55 : ℚ) : ℝ) :=
  of_decodes (w := n0) (q := 6004799503160663 / 2 ^ 55) (by decide +kernel)
theorem n1_spec : Fin64 (d64 n1) ∧ val (d64 n1) = ((-5331851149701761 / 2 ^ 54 : ℚ) : ℝ) :=
  of_decodes (w := n1) (q := -5331851149701761 / 2 ^ 54) (by decide +kernel)
theorem n2_spec : Fin64 (d64 n2) ∧ val (d64 n2) = ((5742776223375205 / 2 ^ 55 : ℚ) : ℝ) :=
  of_decodes (w := n2) (q := 5742776223375205 / 2 ^ 55) (by decide +kernel)
theorem n3_spec : Fin64 (d64 n3) ∧ val (d64 n3) = ((-7300691080066389 / 2 ^ 58 : ℚ) : ℝ) :=
  of_decodes (w := n3) (q := -7300691080066389 / 2 ^ 58) (by decide +kernel)
theorem n4_spec : Fin64 (d64 n4) ∧ val (d64 n4) = ((2370957482134393 / 2 ^ 63 : ℚ) : ℝ) :=
  of_decodes (w := n4) (q := 2370957482134393 / 2 ^ 63) (by decide +kernel)

noncomputable def nVal (x : ℝ) : ℝ :=
  val (d64 n0) + x * (val (d64 n1) + x * (val (d64 n2) + x * (val (d64 n3) + x * (val (d64 n4)))))

def nEval (m : Mode) (w : Binary64) : Binary64 :=
  let h3 := add64M m (d64 n3) (mul64M m w (d64 n4))
  let h2 := add64M m (d64 n2) (mul64M m w h3)
  let h1 := add64M m (d64 n1) (mul64M m w h2)
  add64M m (d64 n0) (mul64M m w h1)

def d0 : Nat := 0x3ff0000000000000
def d1 : Nat := 0xc001ce9159ee0e08
def d2 : Nat := 0x3ffb0ad62875f141
def d3 : Nat := 0xbfdfe963efa29c19
def d4 : Nat := 0x3fa6e67939386a4c

theorem d0_spec : Fin64 (d64 d0) ∧ val (d64 d0) = ((1 / 2 ^ 0 : ℚ) : ℝ) :=
  of_decodes (w := d0) (q := 1 / 2 ^ 0) (by decide +kernel)
theorem d1_spec : Fin64 (d64 d1) ∧ val (d64 d1) = ((-626524784804289 / 2 ^ 48 : ℚ) : ℝ) :=
  of_decodes (w := d1) (q := -626524784804289 / 2 ^ 48) (by decide +kernel)
theorem d2_spec : Fin64 (d64 d2) ∧ val (d64 d2) = ((7611739289284929 / 2 ^ 52 : ℚ) : ℝ) :=
  of_decodes (w := d2) (q := 7611739289284929 / 2 ^ 52) (by decide +kernel)
theorem d3_spec : Fin64 (d64 d3) ∧ val (d64 d3) = ((-8982339709475865 / 2 ^ 54 : ℚ) : ℝ) :=
  of_decodes (w := d3) (q := -8982339709475865 / 2 ^ 54) (by decide +kernel)
theorem d4_spec : Fin64 (d64 d4) ∧ val (d64 d4) = ((1611464453266067 / 2 ^ 55 : ℚ) : ℝ) :=
  of_decodes (w := d4) (q := 1611464453266067 / 2 ^ 55) (by decide +kernel)

noncomputable def dVal (x : ℝ) : ℝ :=
  val (d64 d0) + x * (val (d64 d1) + x * (val (d64 d2) + x * (val (d64 d3) + x * (val (d64 d4)))))

def dEval (m : Mode) (w : Binary64) : Binary64 :=
  let h3 := add64M m (d64 d3) (mul64M m w (d64 d4))
  let h2 := add64M m (d64 d2) (mul64M m w h3)
  let h1 := add64M m (d64 d1) (mul64M m w h2)
  add64M m (d64 d0) (mul64M m w h1)

def eval (m : Mode) (w : Binary64) : Binary64 :=
  div64M m (nEval m w) (dEval m w)

end Mathri.Atan.SqRat
