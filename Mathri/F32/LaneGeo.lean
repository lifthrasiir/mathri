/-
A geometric sequence on packed rows, checked by Lean's kernel.

A row holds natural numbers in lanes of `W` bits (`FloatLib.Numerics.Packed.lane`). One kernel
operation on a row acts on every lane at once, as long as no lane overflows into its neighbour,
so a check over millions of inputs takes a few hundred operations on rows of a few megabytes.

The sequence is `y_j = a · r^j` in fixed point with `P` fraction bits, enclosed from below by
`⌊·⌋` (`fl`) and from above by `⌈·⌉` (`cl`) at every step:

* `geo op x cs j`: the scalar that lane `j` of a base row holds, from `x` and the scaled powers
  `cs = [r, r^2, r^4, …]` (one per bit of `j`).
* `geoRows`: the base rows of `2^L` lanes, built by doubling: the upper half is the lower half
  times `r^(2^i)`.
* `check`: each block `b` scales the base rows by `a·r^(b·2^L)` (a scalar, carried from block to
  block) and asks that no lane's enclosure, widened by a margin, straddle a midpoint of the grid
  `2^s`, except at listed lanes.

`check_sound` states what a passing check means, lane by lane, about the scalars `blkLo` and
`blkHi`; the real enclosure of those scalars is `Mathri.F32.GeoReal`.
-/
module

public import FloatLib.Numerics.Packed.Lanes
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Kernel programs -/

/-- `⌊a·c / 2^P⌋`. -/
def fl (P a c : Nat) : Nat := (a * c) >>> P

/-- `⌈a·c / 2^P⌉`. -/
def cl (P a c : Nat) : Nat := (a * c + (pow2 P - 1)) >>> P

/-- The low `b` bits of each of `n` lanes. -/
def mask (W n b : Nat) : Nat := ones W n * (pow2 b - 1)

/-- `fl` on every lane of an `n`-lane row. -/
def rowFl (W P n row c : Nat) : Nat := ((row * c) >>> P) &&& mask W n (W - P)

/-- `cl` on every lane of an `n`-lane row. -/
def rowCl (W P n row c : Nat) : Nat := ((row * c + ones W n * (pow2 P - 1)) >>> P) &&& mask W n (W - P)

/-- Every lane of the `n`-lane row is below `2^B`. -/
def small (W B n row : Nat) : Bool := ((row >>> B) &&& mask W n (W - B)) == 0

/-- The base rows by doubling, with the check that every intermediate row and constant is small. -/
def geoRows (W P B : Nat) : List Nat → List Nat → Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | c :: cs, d :: ds, n, lo, hi, ok =>
    geoRows W P B cs ds (2 * n) (lo + (rowFl W P n lo c <<< (W * n)))
      (hi + (rowCl W P n hi d <<< (W * n)))
      (ok && small W B n lo && small W B n hi && Nat.blt c (pow2 B) && Nat.blt d (pow2 B))
  | _, _, n, lo, hi, ok => (lo, hi, ok && small W B n lo && small W B n hi)

/-- Lanes where `⌊(lo + c₁ - mg) / 2^s⌋ ≠ ⌊(hi + mg + c₂) / 2^s⌋` are nonzero, for the margin row
`mg`. -/
def flagsC (W s n lo hi mg c₁ c₂ : Nat) : Nat :=
  ((((lo + ones W n * c₁) - mg) >>> s) &&& mask W n (W - s)) ^^^
    (((hi + mg + ones W n * c₂) >>> s) &&& mask W n (W - s))

/-- Lanes where `⌊(lo + 2^(s-1) - 1 - mg) / 2^s⌋ ≠ ⌊(hi + mg + 2^(s-1)) / 2^s⌋` are nonzero: the
lanes that may straddle a midpoint of the grid `2^s`. -/
def flags (W s n lo hi mg : Nat) : Nat := flagsC W s n lo hi mg (pow2 (s - 1) - 1) (pow2 (s - 1))

/-- All lanes but the listed ones. -/
def allow (W n : Nat) (ks : List Nat) : Nat :=
  mask W n W ^^^ ks.foldl (fun acc k => acc ||| ((pow2 W - 1) <<< (W * k))) 0

/-- The lanes excepted in block `b`. -/
def excAt (exc : List (Nat × Nat)) (b : Nat) : List Nat :=
  (exc.filter fun e => e.1 == b).map (·.2)

/-- The parameters of a check: lane width `W`, fraction bits `P`, lane bound `2^B`, the grid
`2^s` whose midpoints are avoided, and the margin `⌈hi·K / 2^M⌉` of each lane. -/
structure Cfg where
  W : Nat
  P : Nat
  B : Nat
  s : Nat
  K : Nat
  M : Nat

/-- Blocks `b, b + 1, …` (`k` of them), with the scalars `aLo ≤ a·r^(b·2^L) ≤ aHi`. -/
def blocks (C : Cfg) (n bLo bHi rLo rHi : Nat) (exc : List (Nat × Nat)) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, b, aLo, aHi =>
    let lo := rowFl C.W C.P n bLo aLo
    let hi := rowCl C.W C.P n bHi aHi
    let mg := rowCl C.W C.M n hi C.K
    (Nat.blt aLo (pow2 C.B) && Nat.blt aHi (pow2 C.B) && small C.W C.B n lo &&
        small C.W C.B n hi && small C.W (C.s - 1) n mg &&
        Nat.beq (flags C.W C.s n lo hi mg &&& allow C.W n (excAt exc b)) 0) &&
      blocks C n bLo bHi rLo rHi exc k (b + 1) (fl C.P aLo rLo) (cl C.P aHi rHi)

/-- The scalar chain `a·r^(b·2^L)`, by `b` steps. -/
def chain (op : Nat → Nat → Nat) (r : Nat) : Nat → Nat → Nat
  | 0, a => a
  | b + 1, a => chain op r b (op a r)

/-- The geometric check of blocks `b0 … b0 + nb - 1`. -/
def check (C : Cfg) (cLo cHi : List Nat) (aLo aHi rLo rHi : Nat) (exc : List (Nat × Nat))
    (b0 nb : Nat) : Bool :=
  let rows := geoRows C.W C.P C.B cLo cHi 1 (pow2 C.P) (pow2 C.P) true
  rows.2.2 && Nat.beq cLo.length cHi.length && Nat.ble (C.P + 1) C.B &&
    Nat.ble (2 * C.B + 1) C.W && Nat.ble 1 C.s && Nat.ble C.s C.W &&
    Nat.ble (C.s + 1) C.B && Nat.ble C.M C.B && Nat.blt C.K (pow2 C.B) &&
    Nat.blt rLo (pow2 C.B) && Nat.blt rHi (pow2 C.B) &&
    blocks C (pow2 cLo.length) rows.1 rows.2.1 rLo rHi exc nb b0
      (chain (fl C.P) rLo b0 aLo) (chain (cl C.P) rHi b0 aHi)

/-! ## The scalars -/

/-- The multiple of `2^s` that a separated lane rounds to. -/
def sepN (s hi mg : ℕ) : ℕ := (hi + mg + 2 ^ (s - 1)) / 2 ^ s

/-- `n` squarings in fixed point with `Q` fraction bits, rounding up. -/
def sqUp (Q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => sqUp Q n (cl Q x x)

/-- `n` squarings in fixed point with `Q` fraction bits, rounding down. -/
def sqDn (Q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => sqDn Q n (fl Q x x)

/-- `lo ≤ 2^P·β^(1/2^s) ≤ hi` for `β = 2` (`up`) or `β = 1/2`, by squarings with `Q` bits. -/
def encOK (P Q : ℕ) (up : Bool) (s lo hi : ℕ) : Bool :=
  let T := if up then pow2 (Q + 1) else pow2 (Q - 1)
  Nat.ble P Q && Nat.ble 1 Q && Nat.ble (sqUp Q s (lo * pow2 (Q - P))) T &&
    Nat.ble T (sqDn Q s (hi * pow2 (Q - P)))

/-- `encOK` for the scaled powers `ρ^(2^i) = β^(1/2^(s0-i))` of a base row. -/
def encListOK (P Q : ℕ) (up : Bool) (s0 : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | i, c :: cs, d :: ds => Nat.ble i s0 && encOK P Q up (s0 - i) c d && encListOK P Q up s0 (i + 1) cs ds
  | _, [], [] => true
  | _, _, _ => false


/-- The scalar of lane `j` of a base row: `x` times `cs[i]` for every bit `i` of `j`. -/
def geo (op : Nat → Nat → Nat) : Nat → List Nat → Nat → Nat
  | x, [], _ => x
  | x, c :: cs, j => geo op (if j % 2 = 1 then op x c else x) cs (j / 2)

/-- The lower scalar of lane `j` of block `b`. -/
def blkLo (P : Nat) (cLo : List Nat) (aLo rLo b : Nat) (j : Nat) : Nat :=
  fl P (geo (fl P) (pow2 P) cLo j) (chain (fl P) rLo b aLo)

/-- The upper scalar of lane `j` of block `b`. -/
def blkHi (P : Nat) (cHi : List Nat) (aHi rHi b : Nat) (j : Nat) : Nat :=
  cl P (geo (cl P) (pow2 P) cHi j) (chain (cl P) rHi b aHi)

/-- No midpoint of the grid `2^s` in `[lo - mg - 1, hi + mg]`, in the form the lanes check. -/
def Sep (s lo hi mg : Nat) : Prop :=
  mg < 2 ^ (s - 1) ∧ (lo + (2 ^ (s - 1) - 1) - mg) / 2 ^ s = (hi + mg + 2 ^ (s - 1)) / 2 ^ s

instance (s lo hi mg : Nat) : Decidable (Sep s lo hi mg) := by unfold Sep; infer_instance

/-! ## Regions -/

/-- A geometric check over `nb` blocks of `2^L` lanes (`L = cLo.length`), cut into `parts`
(first block, number of blocks) that the kernel checks apart. The constants enclose
`2^P·β^(1/2^s)` for `β = 2` (`up`) or `1/2`: `ρ` with `s0`, `A` with `sa` (or `A = 1`). -/
structure Region where
  C : Cfg
  Q : Nat
  up : Bool
  s0 : Nat
  sa : Option Nat
  cLo : List Nat
  cHi : List Nat
  aLo : Nat
  aHi : Nat
  rLo : Nat
  rHi : Nat
  exc : List (Nat × Nat)
  nb : Nat
  parts : List (Nat × Nat)

/-- Every block is in a part. -/
def Region.covers (R : Region) : Bool :=
  (List.range R.nb).all fun b => R.parts.any fun p => Nat.ble p.1 b && Nat.blt b (p.1 + p.2)

/-- The constant `A`. -/
def Region.aOK (R : Region) : Bool :=
  match R.sa with
  | some sa => encOK R.C.P R.Q R.up sa R.aLo R.aHi
  | none => Nat.beq R.aLo (pow2 R.C.P) && Nat.beq R.aHi (pow2 R.C.P)

/-- A region whose constants and parts all pass. -/
structure Region.OK (R : Region) : Prop where
  cs : encListOK R.C.P R.Q R.up R.s0 0 R.cLo R.cHi = true
  r : encOK R.C.P R.Q R.up (R.s0 - R.cLo.length) R.rLo R.rHi = true
  a : R.aOK = true
  len : R.cLo.length ≤ R.s0
  s1 : 1 ≤ R.C.s
  cover : R.covers = true
  parts : ∀ p ∈ R.parts, check R.C R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi R.exc p.1 p.2 = true

/-- Lane `j` checked with no margin, rounding to `N·2^(s-P)`: the proof of a hard case. -/
def Region.hardOK (R : Region) (j N : Nat) : Bool :=
  let b := j / 2 ^ R.cLo.length
  let l := j % 2 ^ R.cLo.length
  decide (Sep R.C.s (blkLo R.C.P R.cLo R.aLo R.rLo b l) (blkHi R.C.P R.cHi R.aHi R.rHi b l) 0) &&
    sepN R.C.s (blkHi R.C.P R.cHi R.aHi R.rHi b l) 0 == N

theorem mem_excAt {exc : List (Nat × Nat)} {b j : Nat} : j ∈ excAt exc b ↔ (b, j) ∈ exc := by
  unfold excAt
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨b', j'⟩, ⟨h, hb⟩, rfl⟩
    simp only at hb; subst hb; exact h
  · intro h; exact ⟨(b, j), ⟨h, rfl⟩, rfl⟩

/-! ## Soundness -/

section Sound

variable {W : Nat}

theorem ite_pos' {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- `n` lanes of `u` hold `f`, and `u` has no lane from `n` on. -/
def Row (W n : Nat) (f : Nat → Nat) (u : Nat) : Prop :=
  u < 2 ^ (W * n) ∧ ∀ k < n, lane W k u = f k

theorem lane_eq_zero_of_lt {n k u : Nat} (hu : u < 2 ^ (W * n)) (hk : n ≤ k) : lane W k u = 0 := by
  rw [lane_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hu
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W hk))), Nat.zero_mod]

theorem lane_zero' (k : Nat) : lane W k 0 = 0 := by simp [lane_eq]

theorem ones_mul (W n : Nat) : ones W n * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
  change (pow2 (W * n) - 1) / (pow2 W - 1) * _ = _
  rw [pow2_eq, pow2_eq]
  have h : 2 ^ W - 1 ∣ 2 ^ (W * n) - 1 :=
    (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide)).2 (Dvd.intro n rfl)
  exact Nat.div_mul_cancel h

private theorem two_pow_sub_one_lt {b : Nat} (hb : b ≤ W) : 2 ^ b - 1 < 2 ^ W :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos) (Nat.pow_le_pow_right (by decide) hb)

theorem mask_lt {n b : Nat} (hb : b ≤ W) : mask W n b < 2 ^ (W * n) := by
  unfold mask; rw [pow2_eq]
  calc ones W n * (2 ^ b - 1) ≤ ones W n * (2 ^ W - 1) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hb) 1)
    _ = 2 ^ (W * n) - 1 := ones_mul W n
    _ < 2 ^ (W * n) := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

theorem lane_mask (hW : 1 ≤ W) {n b : Nat} (hb : b ≤ W) (k : Nat) :
    lane W k (mask W n b) = if k < n then 2 ^ b - 1 else 0 := by
  unfold mask; rw [pow2_eq]
  exact lane_const hW (two_pow_sub_one_lt hb) n k

/-- Lane `k < n` of `(X >>> s) &&& mask W n (W - s)` is lane `k` of `X` shifted. -/
theorem lane_shr_mask (hW : 1 ≤ W) {n s : Nat} (hs : s ≤ W) (X k : Nat) :
    lane W k ((X >>> s) &&& mask W n (W - s)) = if k < n then lane W k X >>> s else 0 := by
  rw [lane_land, lane_mask hW (Nat.sub_le W s)]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, lane_shiftRight_mod hs]
  · simp

theorem lane_mul_lt {n c u : Nat} {f : Nat → Nat} (hu : Row W n f u)
    (hc : ∀ k < n, f k * c < 2 ^ W) (j : Nat) : lane W j u * c < 2 ^ W := by
  rcases Nat.lt_or_ge j n with hj | hj
  · rw [hu.2 j hj]; exact hc j hj
  · rw [lane_eq_zero_of_lt hu.1 hj, Nat.zero_mul]; exact Nat.two_pow_pos W

theorem row_fl (hW : 1 ≤ W) {P n c u : Nat} {f : Nat → Nat} (hP : P ≤ W) (hu : Row W n f u)
    (hc : ∀ k < n, f k * c < 2 ^ W) : Row W n (fun k => fl P (f k) c) (rowFl W P n u c) := by
  refine ⟨lt_of_le_of_lt Nat.and_le_right (mask_lt (Nat.sub_le W P)), fun k hk => ?_⟩
  unfold rowFl
  rw [lane_shr_mask hW hP, ite_pos' hk, lane_mul c (lane_mul_lt hu hc), hu.2 k hk]
  rfl

theorem row_cl (hW : 1 ≤ W) {P n c u : Nat} {f : Nat → Nat} (hP : P ≤ W) (hu : Row W n f u)
    (hc : ∀ k < n, f k * c + (2 ^ P - 1) < 2 ^ W) :
    Row W n (fun k => cl P (f k) c) (rowCl W P n u c) := by
  have hPW := two_pow_sub_one_lt hP
  have hmul := lane_mul_lt hu (fun k hk => lt_of_le_of_lt (Nat.le_add_right _ _) (hc k hk))
  have hadd : ∀ j, lane W j (u * c) + lane W j (ones W n * (2 ^ P - 1)) < 2 ^ W := by
    intro j
    rw [lane_mul c hmul, lane_const hW hPW]
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [ite_pos' hj, hu.2 j hj]; exact hc j hj
    · rw [ite_neg' (by omega), lane_eq_zero_of_lt hu.1 hj]; simp
  refine ⟨lt_of_le_of_lt Nat.and_le_right (mask_lt (Nat.sub_le W P)), fun k hk => ?_⟩
  unfold rowCl
  rw [pow2_eq, lane_shr_mask hW hP, ite_pos' hk, lane_add hadd, lane_mul c hmul,
    lane_const hW hPW, ite_pos' hk, hu.2 k hk]
  unfold cl; rw [pow2_eq]

theorem small_sound (hW : 1 ≤ W) {B n u : Nat} (hB : B ≤ W) (h : small W B n u = true) :
    ∀ k < n, lane W k u < 2 ^ B := by
  intro k hk
  have h0 : (u >>> B) &&& mask W n (W - B) = 0 := by simpa [small] using h
  have := congrArg (lane W k) h0
  rw [lane_shr_mask hW hB, ite_pos' hk, lane_zero', Nat.shiftRight_eq_div_pow] at this
  exact Nat.lt_of_not_le fun hle => by
    have := Nat.div_pos hle (Nat.two_pow_pos B); omega

theorem lane_append {n lo Y : Nat} (hlo : lo < 2 ^ (W * n)) (k : Nat) :
    lane W k (lo + (Y <<< (W * n))) = if k < n then lane W k lo else lane W (k - n) Y := by
  rw [Nat.shiftLeft_eq, lane_eq, lane_eq]
  split
  · rename_i hk
    obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - k - 1, by omega⟩
    have hsplit : Y * 2 ^ (W * (k + 1 + d)) = 2 ^ W * (Y * 2 ^ (W * d)) * 2 ^ (W * k) := by
      rw [show W * (k + 1 + d) = W * k + W + W * d by ring, Nat.pow_add, Nat.pow_add]; ring
    rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
  · rename_i hk
    have hsplit : 2 ^ (W * k) = 2 ^ (W * n) * 2 ^ (W * (k - n)) := by
      rw [← Nat.pow_add, ← Nat.mul_add]; congr 2; omega
    rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo, Nat.zero_add, lane_eq]

theorem append_lt {n lo Y : Nat} (hlo : lo < 2 ^ (W * n)) (hY : Y < 2 ^ (W * n)) :
    lo + (Y <<< (W * n)) < 2 ^ (W * (2 * n)) := by
  rw [Nat.shiftLeft_eq, show W * (2 * n) = W * n + W * n by ring, Nat.pow_add]
  calc lo + Y * 2 ^ (W * n) < 2 ^ (W * n) + Y * 2 ^ (W * n) := by omega
    _ = (Y + 1) * 2 ^ (W * n) := by ring
    _ ≤ 2 ^ (W * n) * 2 ^ (W * n) := Nat.mul_le_mul_right _ hY

theorem row_append {n lo Y : Nat} {f g : Nat → Nat} (hlo : Row W n f lo) (hY : Row W n g Y) :
    Row W (2 * n) (fun k => if k < n then f k else g (k - n)) (lo + (Y <<< (W * n))) := by
  refine ⟨append_lt hlo.1 hY.1, fun k hk => ?_⟩
  rw [lane_append hlo.1]
  by_cases hk' : k < n
  · simp only [hk', ↓reduceIte]; exact hlo.2 k hk'
  · simp only [hk', ↓reduceIte]; exact hY.2 (k - n) (by omega)

/-- The lanes after doubling: the doubling counterpart of `geo`. -/
def G (op : Nat → Nat → Nat) : List Nat → (Nat → Nat) → Nat → Nat → Nat
  | [], f, _, j => f j
  | c :: cs, f, n, j => G op cs (fun j => if j < n then f j else op (f (j - n)) c) (2 * n) j

theorem G_eq (op : Nat → Nat → Nat) : ∀ (cs : List Nat) (f : Nat → Nat) (n j : Nat), 0 < n →
    j < n * 2 ^ cs.length → G op cs f n j = geo op (f (j % n)) cs (j / n)
  | [], f, n, j, _, hj => by
    simp only [List.length_nil, pow_zero, Nat.mul_one] at hj
    simp [G, geo, Nat.mod_eq_of_lt hj]
  | c :: cs, f, n, j, hn, hj => by
    simp only [List.length_cons, pow_succ] at hj
    rw [G, G_eq op cs _ (2 * n) j (by omega)
      (by rw [show 2 * n * 2 ^ cs.length = n * (2 ^ cs.length * 2) by ring]; exact hj)]
    rw [geo, Nat.div_div_eq_div_mul, Nat.mul_comm n 2]
    congr 1
    have hmod : j % (2 * n) = j % n + n * (j / n % 2) := by
      rw [Nat.mul_comm 2 n]; exact Nat.mod_mul
    have h2 : j / n % 2 < 2 := Nat.mod_lt _ (by decide)
    have hr : j % n < n := Nat.mod_lt _ hn
    rcases (by omega : j / n % 2 = 0 ∨ j / n % 2 = 1) with h | h
    · rw [hmod, h, Nat.mul_zero, Nat.add_zero, ite_pos' hr, ite_neg' (by omega)]
    · rw [hmod, h, Nat.mul_one, ite_neg' (by omega), ite_pos' rfl, Nat.add_sub_cancel]

private theorem geoRows_false (P B : Nat) : ∀ (cs ds : List Nat) (n lo hi : Nat),
    (geoRows W P B cs ds n lo hi false).2.2 = false
  | c :: cs, d :: ds, n, lo, hi => by simp [geoRows, geoRows_false P B cs ds]
  | [], _, _, _, _ => by simp [geoRows]
  | _ :: _, [], _, _, _ => by simp [geoRows]

private theorem geoRows_ok {P B : Nat} {cs ds : List Nat} {n lo hi : Nat} {ok : Bool}
    (h : (geoRows W P B cs ds n lo hi ok).2.2 = true) : ok = true := by
  cases ok
  · rw [geoRows_false] at h; exact h
  · rfl

theorem geoRows_spec (hW : 1 ≤ W) {P B : Nat} (hPB : P + 1 ≤ B) (hBW : 2 * B + 1 ≤ W) :
    ∀ (cs ds : List Nat) (n lo hi : Nat) (ok : Bool) (f g : Nat → Nat), 0 < n →
      cs.length = ds.length → Row W n f lo → Row W n g hi →
      (geoRows W P B cs ds n lo hi ok).2.2 = true →
      Row W (n * 2 ^ cs.length) (G (fl P) cs f n) (geoRows W P B cs ds n lo hi ok).1 ∧
      Row W (n * 2 ^ cs.length) (G (cl P) ds g n) (geoRows W P B cs ds n lo hi ok).2.1 ∧
      (∀ k < n * 2 ^ cs.length, G (fl P) cs f n k < 2 ^ B) ∧
      (∀ k < n * 2 ^ cs.length, G (cl P) ds g n k < 2 ^ B)
  | [], [], n, lo, hi, ok, f, g, _, _, hlo, hhi, h => by
    simp only [geoRows, Bool.and_eq_true] at h
    obtain ⟨⟨-, hsl⟩, hsh⟩ := h
    simp only [List.length_nil, pow_zero, Nat.mul_one, G]
    refine ⟨hlo, hhi, fun k hk => ?_, fun k hk => ?_⟩
    · rw [← hlo.2 k hk]; exact small_sound hW (by omega) hsl k hk
    · rw [← hhi.2 k hk]; exact small_sound hW (by omega) hsh k hk
  | c :: cs, d :: ds, n, lo, hi, ok, f, g, hn, hlen, hlo, hhi, h => by
    simp only [geoRows] at h ⊢
    have hok := geoRows_ok h
    simp only [Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨⟨⟨⟨-, hsl⟩, hsh⟩, hc⟩, hd⟩ := hok
    have hfB : ∀ k < n, f k < 2 ^ B := fun k hk => hlo.2 k hk ▸ small_sound hW (by omega) hsl k hk
    have hgB : ∀ k < n, g k < 2 ^ B := fun k hk => hhi.2 k hk ▸ small_sound hW (by omega) hsh k hk
    have hc' : c < 2 ^ B := by rwa [pow2_eq] at hc
    have hd' : d < 2 ^ B := by rwa [pow2_eq] at hd
    have h2B : 2 ^ (2 * B) * 2 ≤ 2 ^ W := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hBW
    have hBB : 2 ^ B * 2 ^ B = 2 ^ (2 * B) := by rw [← Nat.pow_add]; ring_nf
    have hPB' : 2 ^ P ≤ 2 ^ (2 * B) := Nat.pow_le_pow_right (by decide) (by omega)
    have rl := row_fl hW (P := P) (by omega) hlo (c := c) fun k hk => by
      have := Nat.mul_lt_mul'' (hfB k hk) hc'; omega
    have rh := row_cl hW (P := P) (by omega) hhi (c := d) fun k hk => by
      have := Nat.mul_lt_mul'' (hgB k hk) hd'; omega
    have IH := geoRows_spec hW hPB hBW cs ds (2 * n) _ _ _
      (fun k => if k < n then f k else fl P (f (k - n)) c)
      (fun k => if k < n then g k else cl P (g (k - n)) d) (by omega)
      (by simpa using hlen) (row_append hlo rl) (row_append hhi rh) h
    simp only [List.length_cons, pow_succ, G]
    rw [show n * (2 ^ cs.length * 2) = 2 * n * 2 ^ cs.length by ring]
    exact IH
  | [], _ :: _, _, _, _, _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, _, hlen, _, _, _ => by simp at hlen

private theorem lane_single_ne {k m : Nat} (h : k ≠ m) : lane W k ((pow2 W - 1) <<< (W * m)) = 0 := by
  rw [lane_eq, Nat.shiftLeft_eq, pow2_eq]
  rcases Nat.lt_or_gt_of_ne h with hk | hk
  · obtain ⟨d, rfl⟩ : ∃ d, m = k + 1 + d := ⟨m - k - 1, by omega⟩
    rw [show (2 ^ W - 1) * 2 ^ (W * (k + 1 + d)) = 2 ^ W * ((2 ^ W - 1) * 2 ^ (W * d)) * 2 ^ (W * k) by
      rw [show W * (k + 1 + d) = W * k + W + W * d by ring, Nat.pow_add, Nat.pow_add]; ring,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mul_mod_right]
  · rw [Nat.div_eq_of_lt, Nat.zero_mod]
    calc (2 ^ W - 1) * 2 ^ (W * m) < 2 ^ W * 2 ^ (W * m) :=
          Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos W) Nat.one_pos) (Nat.two_pow_pos _)
      _ = 2 ^ (W * (m + 1)) := by rw [← Nat.pow_add]; ring_nf
      _ ≤ 2 ^ (W * k) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W hk)

private theorem lane_foldl_single {k : Nat} : ∀ (ks : List Nat) (acc : Nat), k ∉ ks → lane W k acc = 0 →
    lane W k (ks.foldl (fun acc m => acc ||| ((pow2 W - 1) <<< (W * m))) acc) = 0
  | [], _, _, h => h
  | m :: ms, acc, hk, h => by
    rw [List.foldl_cons]
    apply lane_foldl_single ms _ (fun h' => hk (List.mem_cons_of_mem _ h'))
    rw [lane_lor, h, lane_single_ne (fun h' => hk (by rw [h']; exact List.mem_cons_self ..)),
      Nat.zero_or]

theorem lane_allow (hW : 1 ≤ W) {n : Nat} (ks : List Nat) {k : Nat} (hk : k < n) (hks : k ∉ ks) :
    lane W k (allow W n ks) = 2 ^ W - 1 := by
  unfold allow
  rw [lane_xor, lane_mask hW le_rfl, ite_pos' hk, lane_foldl_single ks 0 hks (lane_zero' k),
    Nat.xor_zero]

/-- Lane `k < n` of `(u + ones W n * h)` is the lane plus `h`, when nothing carries. -/
theorem lane_add_const (hW : 1 ≤ W) {n h u : Nat} {f : Nat → Nat} (hu : Row W n f u)
    (hb : ∀ k < n, f k + h < 2 ^ W) (hh : h < 2 ^ W) {k : Nat} (hk : k < n) :
    lane W k (u + ones W n * h) = f k + h := by
  have hadd : ∀ j, lane W j u + lane W j (ones W n * h) < 2 ^ W := by
    intro j
    rw [lane_const hW hh]
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [ite_pos' hj, hu.2 j hj]; exact hb j hj
    · rw [ite_neg' (by omega), lane_eq_zero_of_lt hu.1 hj]; simp
  rw [lane_add hadd, lane_const hW hh, ite_pos' hk, hu.2 k hk]

theorem eq_of_xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b :=
  Nat.eq_of_testBit_eq fun i => by
    have := congrArg (Nat.testBit · i) h
    simpa [Nat.testBit_xor] using this

theorem lane_row' {n u : Nat} {f : Nat → Nat} (hu : Row W n f u) (j : Nat) :
    lane W j u = if j < n then f j else 0 := by
  split
  · exact hu.2 j ‹_›
  · exact lane_eq_zero_of_lt hu.1 (by omega)

/-- A row of `flagsC` with no lane set but the listed ones: those lanes compare alike. -/
theorem flagsC_sound (hW : 1 ≤ W) {s n lo hi mg c₁ c₂ : Nat} {f g m : Nat → Nat} {ks : List Nat}
    (hs : s ≤ W) (hlo : Row W n f lo) (hhi : Row W n g hi) (hmg : Row W n m mg)
    (hc₁ : c₁ < 2 ^ W) (hc₂ : c₂ < 2 ^ W) (hm : ∀ k < n, m k ≤ c₁)
    (hf : ∀ k < n, f k + c₁ < 2 ^ W) (hg : ∀ k < n, g k + m k + c₂ < 2 ^ W)
    (h : Nat.beq (flagsC W s n lo hi mg c₁ c₂ &&& allow W n ks) 0 = true) {k : Nat} (hk : k < n)
    (hks : k ∉ ks) : (f k + c₁ - m k) / 2 ^ s = (g k + m k + c₂) / 2 ^ s := by
  -- lanes of `lo + c₁`, `(lo + c₁) - mg`, `hi + mg`, `hi + mg + c₂`
  have l1 : ∀ j, lane W j (lo + ones W n * c₁) = if j < n then f j + c₁ else 0 := by
    have := lane_add (w := W) (u := lo) (v := ones W n * c₁) (fun j => by
      rw [lane_row' hlo, lane_const hW hc₁]
      split
      · exact hf j ‹_›
      · simp only [Nat.zero_add]; omega)
    intro j; rw [this, lane_row' hlo, lane_const hW hc₁]; split <;> simp
  have l2 : ∀ j, lane W j (lo + ones W n * c₁ - mg) = if j < n then f j + c₁ - m j else 0 := by
    have := lane_sub (w := W) hW (u := lo + ones W n * c₁) (v := mg) (fun j => by
      rw [l1, lane_row' hmg]
      split
      · have := hm j ‹_›; omega
      · exact le_rfl)
    intro j; rw [this, l1, lane_row' hmg]; split <;> simp
  have l3 : ∀ j, lane W j (hi + mg) = if j < n then g j + m j else 0 := by
    have := lane_add (w := W) (u := hi) (v := mg) (fun j => by
      rw [lane_row' hhi, lane_row' hmg]
      split
      · have := hg j ‹_›; omega
      · simp)
    intro j; rw [this, lane_row' hhi, lane_row' hmg]; split <;> simp
  have l4 : ∀ j, lane W j (hi + mg + ones W n * c₂) = if j < n then g j + m j + c₂ else 0 := by
    have := lane_add (w := W) (u := hi + mg) (v := ones W n * c₂) (fun j => by
      rw [l3, lane_const hW hc₂]
      split
      · exact hg j ‹_›
      · simp)
    intro j; rw [this, l3, lane_const hW hc₂]; split <;> simp
  have h0 := congrArg (lane W k) (Nat.eq_of_beq_eq_true h)
  unfold flagsC at h0
  rw [lane_land, lane_allow hW ks hk hks, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (lane_lt W k _), lane_xor, lane_shr_mask hW hs, lane_shr_mask hW hs,
    ite_pos' hk, ite_pos' hk, lane_zero', l2, l4, ite_pos' hk, ite_pos' hk] at h0
  have := eq_of_xor_eq_zero h0
  simpa [Nat.shiftRight_eq_div_pow] using this

private theorem flags_sound (hW : 1 ≤ W) {s n lo hi mg : Nat} {f g m : Nat → Nat} {ks : List Nat}
    (hs : s ≤ W) (hlo : Row W n f lo) (hhi : Row W n g hi) (hmg : Row W n m mg)
    (hm : ∀ k < n, m k < 2 ^ (s - 1)) (hf : ∀ k < n, f k + 2 ^ (s - 1) < 2 ^ W)
    (hg : ∀ k < n, g k + 2 ^ (s - 1) + 2 ^ (s - 1) < 2 ^ W)
    (h : Nat.beq (flags W s n lo hi mg &&& allow W n ks) 0 = true) {k : Nat} (hk : k < n)
    (hks : k ∉ ks) : Sep s (f k) (g k) (m k) := by
  have hc2 : 2 ^ (s - 1) < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp := Nat.two_pow_pos (s - 1)
  unfold flags at h; rw [pow2_eq] at h
  refine ⟨hm k hk, flagsC_sound hW hs hlo hhi hmg (by omega) hc2 (fun k hk => ?_)
    (fun k hk => ?_) (fun k hk => ?_) h hk hks⟩
  · have := hm k hk; omega
  · have := hf k hk; omega
  · have := hg k hk; have := hm k hk; omega

theorem chain_succ (op : Nat → Nat → Nat) (r i a : Nat) :
    chain op r (i + 1) a = chain op r i (op a r) := rfl

private theorem chain_add (op : Nat → Nat → Nat) (r : Nat) :
    ∀ b i a, chain op r i (chain op r b a) = chain op r (b + i) a
  | 0, i, a => by simp [chain]
  | b + 1, i, a => by
    rw [show b + 1 + i = b + i + 1 by omega]; exact chain_add op r b i (op a r)

/-- The arithmetic room that a check's parameters give. -/
structure Room (C : Cfg) : Prop where
  hW : 1 ≤ C.W
  hPB : C.P + 1 ≤ C.B
  hBW : 2 * C.B + 1 ≤ C.W
  hs1 : 1 ≤ C.s
  hsB : C.s + 1 ≤ C.B
  hMB : C.M ≤ C.B
  hK : C.K < 2 ^ C.B

private theorem Room.sq {C : Cfg} (R : Room C) : 2 ^ C.B * 2 ^ C.B * 2 ≤ 2 ^ C.W := by
  rw [← Nat.pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by have := R.hBW; omega)

private theorem Room.lt {C : Cfg} (R : Room C) {x y : Nat} (hx : x < 2 ^ C.B) (hy : y < 2 ^ C.B) :
    x * y + 2 ^ C.B < 2 ^ C.W := by
  have h1 := Nat.mul_lt_mul'' hx hy
  have h2 := R.sq
  have h3 : 1 ≤ 2 ^ C.B := Nat.one_le_two_pow
  have h4 : 2 ^ C.B ≤ 2 ^ C.B * 2 ^ C.B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

private theorem blocks_spec {C : Cfg} (R : Room C) {n bLo bHi rLo rHi : Nat} {exc : List (Nat × Nat)}
    {f g : Nat → Nat} (hlo : Row C.W n f bLo) (hhi : Row C.W n g bHi) (hf : ∀ k < n, f k < 2 ^ C.B)
    (hg : ∀ k < n, g k < 2 ^ C.B) :
    ∀ (k b aLo aHi : Nat), blocks C n bLo bHi rLo rHi exc k b aLo aHi = true →
      ∀ i < k, ∀ j < n, j ∉ excAt exc (b + i) →
        Sep C.s (fl C.P (f j) (chain (fl C.P) rLo i aLo))
          (cl C.P (g j) (chain (cl C.P) rHi i aHi))
          (cl C.M (cl C.P (g j) (chain (cl C.P) rHi i aHi)) C.K)
  | 0, _, _, _, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, b, aLo, aHi, h, i, hi, j, hj, hexc => by
    simp only [blocks, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨haLo, haHi⟩, hsl⟩, hsh⟩, hsm⟩, hfl⟩, hrest⟩ := h
    cases i with
    | succ i =>
      have := blocks_spec R hlo hhi hf hg k (b + 1) _ _ hrest i (by omega) j hj
        (by rwa [show b + 1 + i = b + (i + 1) by omega])
      simpa only [chain_succ] using this
    | zero =>
      simp only [chain, Nat.add_zero] at hexc ⊢
      have hW := R.hW
      rw [pow2_eq] at haLo haHi
      have hPW : C.P ≤ C.W := by have := R.hPB; have := R.hBW; omega
      have rl := row_fl hW (P := C.P) hPW hlo (c := aLo) fun k hk => by
        have := R.lt (hf k hk) haLo; omega
      have rh := row_cl hW (P := C.P) hPW hhi (c := aHi) fun k hk => by
        have := R.lt (hg k hk) haHi
        have : 2 ^ C.P ≤ 2 ^ C.B := Nat.pow_le_pow_right (by decide) (by have := R.hPB; omega)
        omega
      have hlB := small_sound hW (by have := R.hBW; omega) hsl
      have hhB := small_sound hW (by have := R.hBW; omega) hsh
      have hlo' : ∀ k < n, fl C.P (f k) aLo < 2 ^ C.B := fun k hk => by
        have := hlB k hk; rw [rl.2 k hk] at this; exact this
      have hhi' : ∀ k < n, cl C.P (g k) aHi < 2 ^ C.B := fun k hk => by
        have := hhB k hk; rw [rh.2 k hk] at this; exact this
      have rm := row_cl hW (P := C.M) (by have := R.hMB; have := R.hBW; omega) rh (c := C.K)
        fun k hk => by
          show cl C.P (g k) aHi * C.K + (2 ^ C.M - 1) < 2 ^ C.W
          have := R.lt (hhi' k hk) R.hK
          have : 2 ^ C.M ≤ 2 ^ C.B := Nat.pow_le_pow_right (by decide) R.hMB
          omega
      have hmB := small_sound hW (by have := R.hsB; have := R.hBW; omega) hsm
      have hmg' : ∀ k < n, cl C.M (cl C.P (g k) aHi) C.K < 2 ^ (C.s - 1) := fun k hk => by
        have := hmB k hk; rw [rm.2 k hk] at this; exact this
      have hsB : 2 ^ (C.s - 1) * 2 ≤ 2 ^ C.B := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by have := R.hsB; omega)
      have hB2 : 2 ^ C.B * 2 ≤ 2 ^ C.W := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by have := R.hBW; omega)
      exact flags_sound hW (by have := R.hsB; have := R.hBW; omega) rl rh rm hmg'
        (fun k hk => by have := hlo' k hk; omega)
        (fun k hk => by have := hhi' k hk; omega) hfl hj hexc

theorem check_sound {C : Cfg} {cLo cHi : List Nat} {aLo aHi rLo rHi : Nat}
    {exc : List (Nat × Nat)} {b0 nb : Nat}
    (h : check C cLo cHi aLo aHi rLo rHi exc b0 nb = true) :
    ∀ i < nb, ∀ j < 2 ^ cLo.length, j ∉ excAt exc (b0 + i) →
      Sep C.s (blkLo C.P cLo aLo rLo (b0 + i) j) (blkHi C.P cHi aHi rHi (b0 + i) j)
        (cl C.M (blkHi C.P cHi aHi rHi (b0 + i) j) C.K) := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrows, hlen⟩, hPB⟩, hBW⟩, hs1⟩, hsW⟩, hsB⟩, hMB⟩, hK⟩, hrLo⟩, hrHi⟩, hblk⟩ := h
  have hlen' : cLo.length = cHi.length := Nat.eq_of_beq_eq_true hlen
  rw [pow2_eq] at hK
  have R : Room C := ⟨by omega, hPB, hBW, hs1, hsB, hMB, hK⟩
  have hW := R.hW
  have hPW : C.P < C.W := by omega
  have r0 : Row C.W 1 (fun _ => pow2 C.P) (pow2 C.P) := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [pow2_eq, Nat.mul_one]; exact Nat.pow_lt_pow_right (by decide) hPW
    · obtain rfl : k = 0 := by omega
      rw [lane_eq, pow2_eq, Nat.mul_zero, pow_zero, Nat.div_one,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hPW)]
  obtain ⟨rl, rh, hf, hg⟩ := geoRows_spec hW (by omega) hBW cLo cHi 1 _ _ true _ _ Nat.one_pos
    hlen' r0 r0 hrows
  rw [Nat.one_mul] at rl rh hf hg
  rw [pow2_eq] at hblk
  intro i hi j hj hexc
  have := blocks_spec R rl rh hf hg nb b0 _ _ hblk i hi j hj hexc
  rw [G_eq _ _ _ 1 j Nat.one_pos (by simpa using hj),
    G_eq _ _ _ 1 j Nat.one_pos (by simpa [← hlen'] using hj), chain_add, chain_add] at this
  simpa [blkLo, blkHi] using this

end Sound

end Mathri.LaneGeo
