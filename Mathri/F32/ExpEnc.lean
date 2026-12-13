/-
Enclosures of `e^q` and `2^q` for dyadic `q = ±n·2^-48`, checked by Lean's kernel.

`expBaseLo`: `2^Q·e^(2^-48)` within two units, from the Taylor series. `powLo` and
`powHi` raise it to the `n`-th power by squarings in fixed point with `Q` fraction bits, rounding
down and up; a negative exponent compares products. `exp2BaseLo` encloses `2^176·2^(2^-48)`
instead, checked by squarings (`exp2Base_ok`), for the `exp2…` checks. `expOK` asks that the given
`lo, hi` enclose `2^P·e^q·2^kn/2^kp`. The proofs are in `Mathri.F32.ExpEncReal`.
-/
module

public import Mathri.F32.LaneGeo

@[expose] public section

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed

/-! ## Kernel programs -/

/-- The working precision of the enclosures. -/
def expQ : ℕ := 176

/-- `2^176·e^(2^-48)` lies in `[expBaseLo, expBaseLo + 2]`. -/
def expBaseLo : ℕ := 2 ^ 176 + 2 ^ 128 + 2 ^ 79 + 2 ^ 32 / 6

/-- `acc·x^n` with `fl`, for `n < 2^f`. -/
def powLo (Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, n, x, acc => powLo Q f (n / 2) (fl Q x x) (if n % 2 = 1 then fl Q acc x else acc)

/-- `acc·x^n` with `cl`, for `n < 2^f`. -/
def powHi (Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, n, x, acc => powHi Q f (n / 2) (cl Q x x) (if n % 2 = 1 then cl Q acc x else acc)

/-- `lo ≤ 2^P·β^(±n)·2^kn/2^kp ≤ hi`, with `-` when `neg`, from `bLo ≤ 2^Q·β ≤ bLo + 2`. A negative
exponent is checked by products, `lo·β^n·2^kp ≤ 2^P·2^kn ≤ hi·β^n·2^kp`, which lose no precision. -/
def expOKQ (Q bLo P : ℕ) (neg : Bool) (n kp kn lo hi : ℕ) : Bool :=
  let L0 := powLo Q 64 n bLo (2 ^ Q)
  let U0 := powHi Q 64 n (bLo + 2) (2 ^ Q)
  Nat.blt n (2 ^ 64) && Nat.ble P Q &&
    if neg then
      Nat.ble (lo * U0 * 2 ^ kp) (2 ^ (P + Q) * 2 ^ kn) &&
        Nat.ble (2 ^ (P + Q) * 2 ^ kn) (hi * L0 * 2 ^ kp)
    else
      Nat.ble (lo * 2 ^ Q * 2 ^ kp) (L0 * 2 ^ P * 2 ^ kn) &&
        Nat.ble (U0 * 2 ^ P * 2 ^ kn) (hi * 2 ^ Q * 2 ^ kp)

/-- `lo ≤ 2^P·e^(±n·2^-48)·2^kn/2^kp ≤ hi`, with `-` when `neg`. -/
def expOK (P : ℕ) (neg : Bool) (n kp kn lo hi : ℕ) : Bool := expOKQ expQ expBaseLo P neg n kp kn lo hi

/-- `e^(±n·2^-48) < p/q`, from `bLo ≤ 2^Q·β ≤ bLo + 2`, `β = e^(2^-48)`. -/
def expLtQ (Q bLo : ℕ) (neg : Bool) (n p q : ℕ) : Bool :=
  Nat.blt n (2 ^ 64) && Nat.blt 0 q &&
    if neg then Nat.blt (q * 2 ^ Q) (p * powLo Q 64 n bLo (2 ^ Q))
    else Nat.blt (powHi Q 64 n (bLo + 2) (2 ^ Q) * q) (p * 2 ^ Q)

/-- `p/q < e^(±n·2^-48)`, from `bLo ≤ 2^Q·β ≤ bLo + 2`, `β = e^(2^-48)`. -/
def expGtQ (Q bLo : ℕ) (neg : Bool) (n p q : ℕ) : Bool :=
  Nat.blt n (2 ^ 64) && Nat.blt 0 q &&
    if neg then Nat.blt (p * powHi Q 64 n (bLo + 2) (2 ^ Q)) (q * 2 ^ Q)
    else Nat.blt (p * 2 ^ Q) (powLo Q 64 n bLo (2 ^ Q) * q)

/-- `e^(±n·2^-48) < p/q`. -/
def expLt (neg : Bool) (n p q : ℕ) : Bool := expLtQ expQ expBaseLo neg n p q

/-- `p/q < e^(±n·2^-48)`. -/
def expGt (neg : Bool) (n p q : ℕ) : Bool := expGtQ expQ expBaseLo neg n p q

/-- `expOK` for the list of `e^(2^i·n·2^-48)`, `i = 0, 1, …`. -/
def expListOK (P : ℕ) (n : ℕ) : List ℕ → List ℕ → Bool
  | c :: cs, d :: ds => expOK P false n 0 0 c d && expListOK P (2 * n) cs ds
  | [], [] => true
  | _, _ => false

/-- `expOK` for the list of `e^(-2^i·n·2^-48)`, `i = 0, 1, …`. -/
def expNListOK (P : ℕ) (n : ℕ) : List ℕ → List ℕ → Bool
  | c :: cs, d :: ds => expOK P true n 0 0 c d && expNListOK P (2 * n) cs ds
  | [], [] => true
  | _, _ => false

/-! ## Base 2 -/

/-- `2^176·2^(2^-48)` lies in `[exp2BaseLo, exp2BaseLo + 2]` (`exp2Base_ok`). -/
def exp2BaseLo : ℕ := 2 ^ 176 + 235865763225513584553970961454640748872

/-- `lo ≤ 2^P·2^(±n·2^-48)·2^kn/2^kp ≤ hi`, with `-` when `neg`. -/
def exp2OK (P : ℕ) (neg : Bool) (n kp kn lo hi : ℕ) : Bool :=
  expOKQ expQ exp2BaseLo P neg n kp kn lo hi

/-- `2^(±n·2^-48) < p/q`. -/
def exp2Lt (neg : Bool) (n p q : ℕ) : Bool := expLtQ expQ exp2BaseLo neg n p q

/-- `p/q < 2^(±n·2^-48)`. -/
def exp2Gt (neg : Bool) (n p q : ℕ) : Bool := expGtQ expQ exp2BaseLo neg n p q

/-- `exp2OK` for the list of `2^(2^i·n·2^-48)`, `i = 0, 1, …`. -/
def exp2ListOK (P : ℕ) (n : ℕ) : List ℕ → List ℕ → Bool
  | c :: cs, d :: ds => exp2OK P false n 0 0 c d && exp2ListOK P (2 * n) cs ds
  | [], [] => true
  | _, _ => false

/-- The enclosure of `exp2BaseLo`, by 48 squarings at 240 bits. -/
theorem exp2Base_ok : encOK 176 240 true 48 exp2BaseLo (exp2BaseLo + 2) = true := by
  decide +kernel

end Mathri.F32
