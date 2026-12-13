/-
A rotation on packed rows, `α·cos(j·d) + β·sin(j·d)`, checked by Lean's kernel: the lanes of `sin`
at `μ_b + j·d`, with `α = sin μ_b`, `β = cos μ_b` the block scalars.

The base rows hold enclosures of `2^P·cos(j·d)` and `2^P·sin(j·d)`, built by doubling from those of
`2^i·d` (`rotRows`): lane `k + n` is lane `k` rotated by `n·d`, with a kernel check that no
difference of lanes borrows (`rowGe`). A block's lanes are those of `Mathri.LaneGeo.blockH` with
the sum (`sg`), and the block scalars rotate by `D = 2^L·d` from block to block (`stepR`), halved
as in `stepH` when the upper scalar of the first lane reaches `2·2^P`.

* `checkR_sound`: a passing check, lane by lane, as `LaneOK` of the lane scalars `lnLoR`, `lnHiR`.
* `laneR_sound`: one lane checked alone (`laneR`), with a margin of its own.
* `nearR`: in a check of points, an excepted lane with exactly one binary32 number within its
  margin.

The real enclosures are in `Mathri.F32.RotReal`.
-/
module

public import Mathri.F32.LaneHyp

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Kernel programs -/

/-- Enclosures `[cLo, cHi]` of `2^P·cos t` and `[sLo, sHi]` of `2^P·sin t`; or four rows of them. -/
structure RQ where
  cLo : Nat
  cHi : Nat
  sLo : Nat
  sHi : Nat

/-- `t = 0`. -/
def RQ.one (P : Nat) : RQ := ⟨pow2 P, pow2 P, 0, 0⟩

/-- The enclosures of `t + u` from those of `t` (`x`) and `u` (`c`). -/
def rotQ (P : Nat) (x c : RQ) : RQ :=
  ⟨fl P x.cLo c.cLo - cl P x.sHi c.sHi, cl P x.cHi c.cHi - fl P x.sLo c.sLo,
    fl P x.sLo c.cLo + fl P x.cLo c.sLo, cl P x.sHi c.cHi + cl P x.cHi c.sHi⟩

/-- `x` rotated by the `c_i` of the set bits `i` of `j`. -/
def rgeo (P : Nat) : RQ → List RQ → Nat → RQ
  | x, [], _ => x
  | x, c :: cs, j => rgeo P (if j % 2 = 1 then rotQ P x c else x) cs (j / 2)

/-- Every lane of the `n`-lane row `a` is at least that of `b`, both below `2^G`. -/
def rowGe (W G n a b : Nat) : Bool := allGe W G n (a + ones W n * pow2 G - b)

/-- The four rows are small. -/
def smallQ (W B n : Nat) (r : RQ) : Bool :=
  small W B n r.cLo && small W B n r.cHi && small W B n r.sLo && small W B n r.sHi

/-- The four enclosures are below `2^B`. -/
def bltQ (B : Nat) (c : RQ) : Bool :=
  Nat.blt c.cLo (pow2 B) && Nat.blt c.cHi (pow2 B) && Nat.blt c.sLo (pow2 B) && Nat.blt c.sHi (pow2 B)

/-- The base rows by doubling, with the checks that every intermediate row and constant is small
and that no difference borrows. -/
def rotRows (W P B : Nat) : List RQ → Nat → RQ → Bool → RQ × Bool
  | c :: cs, n, r, ok =>
    let a := rowFl W P n r.cLo c.cLo
    let b := rowCl W P n r.sHi c.sHi
    let a' := rowCl W P n r.cHi c.cHi
    let b' := rowFl W P n r.sLo c.sLo
    rotRows W P B cs (2 * n)
      ⟨r.cLo + ((a - b) <<< (W * n)), r.cHi + ((a' - b') <<< (W * n)),
        r.sLo + ((rowFl W P n r.sLo c.cLo + rowFl W P n r.cLo c.sLo) <<< (W * n)),
        r.sHi + ((rowCl W P n r.sHi c.cHi + rowCl W P n r.cHi c.sHi) <<< (W * n))⟩
      (ok && smallQ W B n r && bltQ B c && rowGe W (B + 3) n a b && rowGe W (B + 3) n a' b')
  | [], n, r, ok => (r, ok && smallQ W B n r)

/-- One block's step of the scalars `(aLo, aHi)` of `sin μ` and `(bLo, bHi)` of `cos μ`: rotated
by `c`, all halved when `aHi` reaches `2·2^P`. -/
def stepR (P : Nat) (c : RQ) (st : HSt) : HSt :=
  let n : HSt := ⟨fl P st.aLo c.cLo + fl P st.bLo c.sLo, cl P st.aHi c.cHi + cl P st.bHi c.sHi,
    fl P st.bLo c.cLo - cl P st.aHi c.sHi, cl P st.bHi c.cHi - fl P st.aLo c.sLo, st.E⟩
  if pow2 (P + 1) ≤ n.aHi then ⟨n.aLo / 2, (n.aHi + 1) / 2, n.bLo / 2, (n.bHi + 1) / 2, st.E + 1⟩
  else n

/-- `b` steps of the scalars. -/
def chainR (P : Nat) (c : RQ) : Nat → HSt → HSt
  | 0, st => st
  | b + 1, st => chainR P c b (stepR P c st)

/-- The lower scalar of lane `j` of a block. -/
def lnLoR (P : Nat) (cs : List RQ) (st : HSt) (j : Nat) : Nat :=
  hLo P true (rgeo P (RQ.one P) cs j).cLo (rgeo P (RQ.one P) cs j).sLo (rgeo P (RQ.one P) cs j).sHi st

/-- The upper scalar of lane `j` of a block. -/
def lnHiR (P : Nat) (cs : List RQ) (st : HSt) (j : Nat) : Nat :=
  hHi P true (rgeo P (RQ.one P) cs j).cHi (rgeo P (RQ.one P) cs j).sLo (rgeo P (RQ.one P) cs j).sHi st

/-- Blocks `b, b + 1, …` (`k` of them), from the scalars `st` of block `b`. -/
def blocksR (C : HCfg) (n : Nat) (r c : RQ) (exc : List (Nat × Nat)) : Nat → Nat → HSt → Bool
  | 0, _, _ => true
  | k + 1, b, st => blockH C n r.cLo r.cHi r.sLo r.sHi (excAt exc b) st &&
      blocksR C n r c exc k (b + 1) (stepR C.P c st)

/-- The check of blocks `b0 … b0 + nb - 1`, from the scalars `st0` of block 0: `cs` holds the
enclosures at `2^i·d` and `c` those at the step `2^L·d`. -/
def checkR (C : HCfg) (cs : List RQ) (st0 : HSt) (c : RQ) (exc : List (Nat × Nat)) (b0 nb : Nat) :
    Bool :=
  let rr := rotRows C.W C.P (C.P + 2) cs 1 (RQ.one C.P) true
  rr.2 && C.sg && Nat.ble (C.P + C.Q + 4) C.W && Nat.ble (2 * (C.P + 2) + 7) C.W &&
    Nat.ble 26 C.P && Nat.ble C.M (C.P + 2) && Nat.blt C.K (pow2 (C.P + 2)) &&
    blocksR C (pow2 cs.length) rr.1 c exc nb b0 (chainR C.P c b0 st0)

/-- Lane `j` checked alone, with the margin `⌈hi·K / 2^M⌉`. -/
def laneR (C : HCfg) (K M : Nat) (cs : List RQ) (st0 : HSt) (c : RQ) (j : Nat) : Bool :=
  let st := chainR C.P c (j / 2 ^ cs.length) st0
  let lo := lnLoR C.P cs st (j % 2 ^ cs.length)
  let hi := lnHiR C.P cs st (j % 2 ^ cs.length)
  let mg := cl M hi K
  Nat.ble (pow2 (C.P - 1)) lo && Nat.blt hi (pow2 (C.P + 2)) &&
    (Nat.ble (pow2 (C.P + 1)) lo || decide (SepG C.pt (gridS C.P st.E 1) lo hi mg)) &&
    (Nat.ble (pow2 C.P) lo || decide (SepG C.pt (gridS C.P st.E 0) lo hi mg)) &&
    (Nat.blt hi (pow2 (C.P + 1)) || decide (SepG C.pt (gridS C.P st.E 2) lo hi mg))

/-- Lane `j` of a check of points, near one point (as `nearH`). -/
def nearR (C : HCfg) (cs : List RQ) (st0 : HSt) (c : RQ) (j dd N E : Nat) : Bool :=
  let st := chainR C.P c (j / 2 ^ cs.length) st0
  let lo := lnLoR C.P cs st (j % 2 ^ cs.length)
  let hi := lnHiR C.P cs st (j % 2 ^ cs.length)
  let mg := cl C.M hi C.K
  let s := gridS C.P E dd
  Nat.beq st.E E && Nat.ble dd 2 && Nat.ble (pow2 (C.P + dd - 1) + mg) lo &&
    Nat.blt (hi + mg) (pow2 (C.P + dd)) &&
    (Nat.blt (E + dd) 25 || Nat.ble (pow2 23) N) && Nat.blt N (pow2 24) &&
    Nat.blt ((N - 1) * pow2 s + mg) lo && Nat.blt (hi + mg) ((N + 1) * pow2 s)

/-! ## Regions -/

/-- A check of a rotation over `nb` blocks of `2^L` lanes (`L = cs.length`), cut into `parts`. The
excepted lanes are skipped (`hard`), or each checked alone with the margin `⌈hi·Kx / 2^Mx⌉`. -/
structure RegionR where
  C : HCfg
  cs : List RQ
  st0 : HSt
  c : RQ
  exc : List (Nat × Nat)
  Kx : Nat
  Mx : Nat
  hard : List Nat
  nb : Nat
  parts : List (Nat × Nat)

/-- Every block is in a part. -/
def RegionR.covers (R : RegionR) : Bool :=
  (List.range R.nb).all fun b => R.parts.any fun p => Nat.ble p.1 b && Nat.blt b (p.1 + p.2)

/-- The excepted lanes: skipped, or each checked alone. -/
def RegionR.excOK (R : RegionR) : Bool :=
  R.exc.all fun p => R.hard.contains (p.1 * 2 ^ R.cs.length + p.2) ||
    laneR R.C R.Kx R.Mx R.cs R.st0 R.c (p.1 * 2 ^ R.cs.length + p.2)

/-- An excepted lane of a region of points, near the one point `N·2^s` (`nearR`). -/
def RegionR.nearOK (R : RegionR) (j dd N E : Nat) : Bool := nearR R.C R.cs R.st0 R.c j dd N E

/-- A region whose parts and excepted lanes all pass. -/
structure RegionR.OK (R : RegionR) : Prop where
  cover : R.covers = true
  parts : ∀ p ∈ R.parts, checkR R.C R.cs R.st0 R.c R.exc p.1 p.2 = true
  exc : R.excOK = true

/-! ## Soundness -/

section Sound

variable {W : Nat}

theorem chainR_succ (P : Nat) (c : RQ) (b : Nat) (st : HSt) :
    chainR P c (b + 1) st = chainR P c b (stepR P c st) := rfl

private theorem chainR_add (P : Nat) (c : RQ) :
    ∀ b i st, chainR P c i (chainR P c b st) = chainR P c (b + i) st
  | 0, i, st => by simp [chainR]
  | b + 1, i, st => by
    rw [show b + 1 + i = b + i + 1 by omega]; exact chainR_add P c b i _

/-- `x` rotated by the doubling: lanes `n …` are lanes `0 …` rotated by `c`. -/
def GQ (P : Nat) : List RQ → (Nat → RQ) → Nat → Nat → RQ
  | [], f, _, j => f j
  | c :: cs, f, n, j => GQ P cs (fun j => if j < n then f j else rotQ P (f (j - n)) c) (2 * n) j

private theorem GQ_eq (P : Nat) : ∀ (cs : List RQ) (f : Nat → RQ) (n j : Nat), 0 < n →
    j < n * 2 ^ cs.length → GQ P cs f n j = rgeo P (f (j % n)) cs (j / n)
  | [], f, n, j, _, hj => by
    simp only [List.length_nil, pow_zero, Nat.mul_one] at hj
    simp [GQ, rgeo, Nat.mod_eq_of_lt hj]
  | c :: cs, f, n, j, hn, hj => by
    simp only [List.length_cons, pow_succ] at hj
    rw [GQ, GQ_eq P cs _ (2 * n) j (by omega)
      (by rw [show 2 * n * 2 ^ cs.length = n * (2 ^ cs.length * 2) by ring]; exact hj)]
    rw [rgeo, Nat.div_div_eq_div_mul, Nat.mul_comm n 2]
    congr 1
    have hmod : j % (2 * n) = j % n + n * (j / n % 2) := by
      rw [Nat.mul_comm 2 n]; exact Nat.mod_mul
    have h2 : j / n % 2 < 2 := Nat.mod_lt _ (by decide)
    have hr : j % n < n := Nat.mod_lt _ hn
    rcases (by omega : j / n % 2 = 0 ∨ j / n % 2 = 1) with h | h
    · rw [hmod, h, Nat.mul_zero, Nat.add_zero, ite_pos' hr, ite_neg' (by omega)]
    · rw [hmod, h, Nat.mul_one, ite_neg' (by omega), ite_pos' rfl, Nat.add_sub_cancel]

/-- Four rows hold the four enclosures of `f`. -/
structure RowQ (W n : Nat) (f : Nat → RQ) (r : RQ) : Prop where
  cLo : Row W n (fun k => (f k).cLo) r.cLo
  cHi : Row W n (fun k => (f k).cHi) r.cHi
  sLo : Row W n (fun k => (f k).sLo) r.sLo
  sHi : Row W n (fun k => (f k).sHi) r.sHi

/-- The four enclosures are below `2^B`. -/
structure BndQ (B : Nat) (q : RQ) : Prop where
  cLo : q.cLo < 2 ^ B
  cHi : q.cHi < 2 ^ B
  sLo : q.sLo < 2 ^ B
  sHi : q.sHi < 2 ^ B

private theorem rotRows_false (P B : Nat) : ∀ (cs : List RQ) (n : Nat) (r : RQ),
    (rotRows W P B cs n r false).2 = false
  | c :: cs, n, r => by simp [rotRows, rotRows_false P B cs]
  | [], _, _ => by simp [rotRows]

private theorem rotRows_ok {P B : Nat} {cs : List RQ} {n : Nat} {r : RQ} {ok : Bool}
    (h : (rotRows W P B cs n r ok).2 = true) : ok = true := by
  cases ok
  · rw [rotRows_false] at h; exact h
  · rfl

theorem row_const (hW : 1 ≤ W) {h : Nat} (hh : h < 2 ^ W) (n : Nat) :
    Row W n (fun _ => h) (ones W n * h) := by
  refine ⟨?_, fun k hk => by rw [lane_const hW hh, ite_pos' hk]⟩
  calc ones W n * h ≤ ones W n * (2 ^ W - 1) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (W * n) - 1 := ones_mul W n
    _ < 2 ^ (W * n) := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

theorem rowGe_sound (hW : 1 ≤ W) {G n a b : Nat} {f g : Nat → Nat} (hGW : G + 4 ≤ W)
    (ha : Row W n f a) (hb : Row W n g b) (hf : ∀ k < n, f k < 2 ^ G) (hg : ∀ k < n, g k < 2 ^ G)
    (h : rowGe W G n a b = true) : ∀ k < n, g k ≤ f k := by
  have hGW' : 2 ^ G * 16 ≤ 2 ^ W := by
    rw [show 16 = 2 ^ 4 by rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hGW
  have hG0 := Nat.two_pow_pos G
  have r1 := row_add hW ha (row_const hW (h := 2 ^ G) (by omega) n) fun k hk => by
    have := hf k hk; omega
  have r2 := row_sub hW r1 hb fun k hk => by have := hg k hk; omega
  unfold rowGe at h
  rw [pow2_eq] at h
  have := allGe_sound hW (B := G) (by omega) r2 (fun k hk => by
    have := hf k hk
    show f k + 2 ^ G - g k < 2 ^ (G + 3)
    rw [Nat.pow_add]; omega) h
  intro k hk
  have := this k hk
  omega

theorem fl_lt_of {P B x c : Nat} (hx : x < 2 ^ B) (hc : c < 2 ^ B) (hB : B ≤ P + 2) :
    fl P x c < 2 ^ (B + 3) := by
  unfold fl; rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P)]
  have h1 := Nat.mul_lt_mul'' hx hc
  have h2 : 2 ^ B * 2 ^ B ≤ 2 ^ (B + 3) * 2 ^ P := by
    rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_lt_of_le h1 h2

theorem cl_lt_of {P B x c : Nat} (hx : x < 2 ^ B) (hc : c < 2 ^ B) (hB : B ≤ P + 2) :
    cl P x c < 2 ^ (B + 3) := by
  unfold cl; rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P), pow2_eq]
  have h1 := Nat.mul_lt_mul'' hx hc
  have h2 : 2 ^ B * 2 ^ B + 2 ^ P ≤ 2 ^ (B + 3) * 2 ^ P := by
    have : 2 ^ B * 2 ^ B ≤ 2 ^ (B + 2) * 2 ^ P := by
      rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have e : 2 ^ (B + 3) = 2 ^ (B + 2) * 2 := by rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ (B + 2) := Nat.one_le_two_pow
    rw [e, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc, Nat.mul_two]
    have : 2 ^ P ≤ 2 ^ (B + 2) * 2 ^ P := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 (Nat.sub_le _ _)) h2

theorem small_bnd (hW : 1 ≤ W) {B n : Nat} {f : Nat → RQ} {r : RQ} (hB : B ≤ W) (hr : RowQ W n f r)
    (h : smallQ W B n r = true) : ∀ k < n, BndQ B (f k) := by
  simp only [smallQ, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  intro k hk
  have a1 := small_sound hW hB h1 k hk; rw [hr.cLo.2 k hk] at a1
  have a2 := small_sound hW hB h2 k hk; rw [hr.cHi.2 k hk] at a2
  have a3 := small_sound hW hB h3 k hk; rw [hr.sLo.2 k hk] at a3
  have a4 := small_sound hW hB h4 k hk; rw [hr.sHi.2 k hk] at a4
  exact ⟨a1, a2, a3, a4⟩

theorem rowQ_append {n : Nat} {f g : Nat → RQ} {r s : RQ} (hr : RowQ W n f r) (hs : RowQ W n g s) :
    RowQ W (2 * n) (fun k => if k < n then f k else g (k - n))
      ⟨r.cLo + (s.cLo <<< (W * n)), r.cHi + (s.cHi <<< (W * n)), r.sLo + (s.sLo <<< (W * n)),
        r.sHi + (s.sHi <<< (W * n))⟩ := by
  have e : ∀ (p : RQ → Nat), (fun k => p (if k < n then f k else g (k - n))) =
      fun k => if k < n then p (f k) else p (g (k - n)) := fun p => funext fun k => by
    split <;> rfl
  exact ⟨by rw [e RQ.cLo]; exact row_append hr.cLo hs.cLo, by rw [e RQ.cHi]; exact row_append hr.cHi hs.cHi,
    by rw [e RQ.sLo]; exact row_append hr.sLo hs.sLo, by rw [e RQ.sHi]; exact row_append hr.sHi hs.sHi⟩

private theorem rotRows_spec (hW : 1 ≤ W) {P B : Nat} (hPB : P + 1 ≤ B) (hBP : B ≤ P + 2)
    (hBW : 2 * B + 7 ≤ W) :
    ∀ (cs : List RQ) (n : Nat) (r : RQ) (ok : Bool) (f : Nat → RQ), 0 < n → RowQ W n f r →
      (rotRows W P B cs n r ok).2 = true →
      RowQ W (n * 2 ^ cs.length) (GQ P cs f n) (rotRows W P B cs n r ok).1 ∧
        ∀ k < n * 2 ^ cs.length, BndQ B (GQ P cs f n k)
  | [], n, r, ok, f, _, hr, h => by
    simp only [rotRows, Bool.and_eq_true] at h
    simp only [List.length_nil, pow_zero, Nat.mul_one, GQ, rotRows]
    exact ⟨hr, small_bnd hW (by omega) hr h.2⟩
  | c :: cs, n, r, ok, f, hn, hr, h => by
    simp only [rotRows] at h ⊢
    have hok := rotRows_ok h
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨-, hsm⟩, hc⟩, hg1⟩, hg2⟩ := hok
    have hfB := small_bnd hW (by omega) hr hsm
    simp only [bltQ, Bool.and_eq_true, Nat.blt_eq, pow2_eq] at hc
    obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩ := hc
    have h2B : 2 ^ B * 2 ^ B * 2 ≤ 2 ^ W := by
      rw [← Nat.pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hPB' : 2 ^ P ≤ 2 ^ B * 2 ^ B := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : ∀ {x y : Nat}, x < 2 ^ B → y < 2 ^ B → x * y + (2 ^ P - 1) < 2 ^ W := fun hx hy => by
      have := Nat.mul_lt_mul'' hx hy; omega
    have hPW : P ≤ W := by omega
    have rFl := fun {g : Nat → Nat} {u : Nat} (hu : Row W n g u) (hgB : ∀ k < n, g k < 2 ^ B)
        {y : Nat} (hy : y < 2 ^ B) =>
      row_fl hW (P := P) hPW hu (c := y) fun k hk => by have := hmul (hgB k hk) hy; omega
    have rCl := fun {g : Nat → Nat} {u : Nat} (hu : Row W n g u) (hgB : ∀ k < n, g k < 2 ^ B)
        {y : Nat} (hy : y < 2 ^ B) =>
      row_cl hW (P := P) hPW hu (c := y) fun k hk => hmul (hgB k hk) hy
    have ra := rFl hr.cLo (fun k hk => (hfB k hk).cLo) hc1
    have rb := rCl hr.sHi (fun k hk => (hfB k hk).sHi) hc4
    have ra' := rCl hr.cHi (fun k hk => (hfB k hk).cHi) hc2
    have rb' := rFl hr.sLo (fun k hk => (hfB k hk).sLo) hc3
    have rs1 := rFl hr.sLo (fun k hk => (hfB k hk).sLo) hc1
    have rs2 := rFl hr.cLo (fun k hk => (hfB k hk).cLo) hc3
    have rt1 := rCl hr.sHi (fun k hk => (hfB k hk).sHi) hc2
    have rt2 := rCl hr.cHi (fun k hk => (hfB k hk).cHi) hc4
    have hB3 : 2 ^ (B + 3) * 2 ≤ 2 ^ W := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have ge1 := rowGe_sound hW (G := B + 3) (by omega) ra rb
      (fun k hk => fl_lt_of (hfB k hk).cLo hc1 hBP) (fun k hk => cl_lt_of (hfB k hk).sHi hc4 hBP) hg1
    have ge2 := rowGe_sound hW (G := B + 3) (by omega) ra' rb'
      (fun k hk => cl_lt_of (hfB k hk).cHi hc2 hBP) (fun k hk => fl_lt_of (hfB k hk).sLo hc3 hBP) hg2
    have nr : RowQ W n (fun k => rotQ P (f k) c)
        ⟨rowFl W P n r.cLo c.cLo - rowCl W P n r.sHi c.sHi,
          rowCl W P n r.cHi c.cHi - rowFl W P n r.sLo c.sLo,
          rowFl W P n r.sLo c.cLo + rowFl W P n r.cLo c.sLo,
          rowCl W P n r.sHi c.cHi + rowCl W P n r.cHi c.sHi⟩ :=
      ⟨row_sub hW ra rb ge1, row_sub hW ra' rb' ge2,
        row_add hW rs1 rs2 fun k hk => by
          have := fl_lt_of (hfB k hk).sLo hc1 hBP; have := fl_lt_of (hfB k hk).cLo hc3 hBP; omega,
        row_add hW rt1 rt2 fun k hk => by
          have := cl_lt_of (hfB k hk).sHi hc2 hBP; have := cl_lt_of (hfB k hk).cHi hc4 hBP; omega⟩
    have IH := rotRows_spec hW hPB hBP hBW cs (2 * n) _ _
      (fun k => if k < n then f k else rotQ P (f (k - n)) c) (by omega) (rowQ_append hr nr) h
    simp only [List.length_cons, pow_succ, GQ]
    rw [show n * (2 ^ cs.length * 2) = 2 * n * 2 ^ cs.length by ring]
    exact IH

private theorem blocksR_spec {C : HCfg} (hsg : C.sg = true) (hW1 : 2 * (C.P + 2) + 1 ≤ C.W)
    (hWQ : C.P + C.Q + 4 ≤ C.W) (hP : 26 ≤ C.P) (hMB : C.M ≤ C.P + 2) (hK : C.K < 2 ^ (C.P + 2))
    {n : Nat} {r c : RQ} {exc : List (Nat × Nat)} {f₁ g₁ f₂ g₂ : Nat → Nat}
    (hr : BaseRows C.W C.P n r.cLo r.cHi r.sLo r.sHi C.sg f₁ g₁ f₂ g₂) :
    ∀ (k b : Nat) (st : HSt), blocksR C n r c exc k b st = true →
      ∀ i < k, ∀ j < n, j ∉ excAt exc (b + i) →
        LaneOK C.pt C.P (chainR C.P c i st).E
          (hLo C.P true (f₁ j) (f₂ j) (g₂ j) (chainR C.P c i st))
          (hHi C.P true (g₁ j) (f₂ j) (g₂ j) (chainR C.P c i st))
          (cl C.M (hHi C.P true (g₁ j) (f₂ j) (g₂ j) (chainR C.P c i st)) C.K)
  | 0, _, _, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, b, st, h, i, hi, j, hj, hexc => by
    simp only [blocksR, Bool.and_eq_true] at h
    cases i with
    | succ i =>
      have := blocksR_spec hsg hW1 hWQ hP hMB hK hr k (b + 1) _ h.2 i (by omega) j hj
        (by rwa [show b + 1 + i = b + (i + 1) by omega])
      simpa only [chainR_succ] using this
    | zero =>
      simp only [chainR, Nat.add_zero] at hexc ⊢
      have := blockH_sound hW1 hWQ hP hMB hK hr h.1 hj hexc
      rwa [hsg] at this

/-- **A passing check of a rotation**, lane by lane. -/
theorem checkR_sound {C : HCfg} {cs : List RQ} {st0 : HSt} {c : RQ} {exc : List (Nat × Nat)}
    {b0 nb : Nat} (h : checkR C cs st0 c exc b0 nb = true) :
    ∀ i < nb, ∀ j < 2 ^ cs.length, j ∉ excAt exc (b0 + i) →
      LaneOK C.pt C.P (chainR C.P c (b0 + i) st0).E
        (lnLoR C.P cs (chainR C.P c (b0 + i) st0) j)
        (lnHiR C.P cs (chainR C.P c (b0 + i) st0) j)
        (cl C.M (lnHiR C.P cs (chainR C.P c (b0 + i) st0) j) C.K) := by
  simp only [checkR, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hrr, hsg⟩, hWQ⟩, hBW⟩, hP⟩, hMB⟩, hK⟩, hblk⟩ := h
  rw [pow2_eq] at hK hblk
  have hW : 1 ≤ C.W := by omega
  have hPW : C.P < C.W := by omega
  have r0 : RowQ C.W 1 (fun _ => RQ.one C.P) (RQ.one C.P) := by
    have hp : Row C.W 1 (fun _ => pow2 C.P) (pow2 C.P) := by
      refine ⟨?_, fun k hk => ?_⟩
      · rw [pow2_eq, Nat.mul_one]; exact Nat.pow_lt_pow_right (by decide) hPW
      · obtain rfl : k = 0 := by omega
        rw [lane_eq, pow2_eq, Nat.mul_zero, pow_zero, Nat.div_one,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hPW)]
    have hz : Row C.W 1 (fun _ => 0) 0 :=
      ⟨Nat.two_pow_pos _, fun k _ => lane_zero' k⟩
    exact ⟨hp, hp, hz, hz⟩
  obtain ⟨rr, hb⟩ := rotRows_spec hW (P := C.P) (B := C.P + 2) (by omega) le_rfl hBW cs 1 _ true _
    Nat.one_pos r0 hrr
  rw [Nat.one_mul] at rr hb
  have eG : ∀ j < 2 ^ cs.length, GQ C.P cs (fun _ => RQ.one C.P) 1 j = rgeo C.P (RQ.one C.P) cs j :=
    fun j hj => by rw [GQ_eq _ _ _ 1 j Nat.one_pos (by simpa using hj)]; simp
  have hr : BaseRows C.W C.P (2 ^ cs.length) _ _ _ _ C.sg
      (fun k => (GQ C.P cs (fun _ => RQ.one C.P) 1 k).cLo)
      (fun k => (GQ C.P cs (fun _ => RQ.one C.P) 1 k).cHi)
      (fun k => (GQ C.P cs (fun _ => RQ.one C.P) 1 k).sLo)
      (fun k => (GQ C.P cs (fun _ => RQ.one C.P) 1 k).sHi) :=
    { cL := rr.cLo, cH := rr.cHi, dL := rr.sLo, dH := rr.sHi
      f₁lt := fun k hk => (hb k hk).cLo, g₁lt := fun k hk => (hb k hk).cHi
      f₂lt := fun k hk => (hb k hk).sLo, g₂lt := fun k hk => (hb k hk).sHi
      f₁ge := fun h => by rw [hsg] at h; cases h
      g₁ge := fun h => by rw [hsg] at h; cases h
      f₂le := fun h => by rw [hsg] at h; cases h
      g₂le := fun h => by rw [hsg] at h; cases h }
  intro i hi j hj hexc
  have := blocksR_spec hsg (by omega) hWQ hP hMB hK hr nb b0 _ hblk i hi j hj hexc
  simp only [eG j hj, chainR_add] at this
  exact this

/-- **One lane checked alone.** -/
theorem laneR_sound {C : HCfg} {K M : Nat} {cs : List RQ} {st0 : HSt} {c : RQ} {j : Nat}
    (h : laneR C K M cs st0 c j = true) :
    LaneOK C.pt C.P (chainR C.P c (j / 2 ^ cs.length) st0).E
      (lnLoR C.P cs (chainR C.P c (j / 2 ^ cs.length) st0) (j % 2 ^ cs.length))
      (lnHiR C.P cs (chainR C.P c (j / 2 ^ cs.length) st0) (j % 2 ^ cs.length))
      (cl M (lnHiR C.P cs (chainR C.P c (j / 2 ^ cs.length) st0) (j % 2 ^ cs.length)) K) := by
  simp only [laneR, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq,
    pow2_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rcases h3 with h | h
    · omega
    · exact h
  · rcases h4 with h | h
    · omega
    · exact h
  · rcases h5 with h | h
    · omega
    · exact h

theorem checkR_facts {C : HCfg} {cs : List RQ} {st0 : HSt} {c : RQ} {exc : List (Nat × Nat)}
    {b0 nb : Nat} (h : checkR C cs st0 c exc b0 nb = true) : 26 ≤ C.P ∧ C.sg = true := by
  simp only [checkR, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hsg⟩, -⟩, -⟩, hP⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hP, hsg⟩

end Sound

end Mathri.LaneGeo
