/-
A geometric sequence on packed rows over many binades, checked by Lean's kernel.

`Mathri.LaneGeo.check` keeps one grid for every lane, so its sequence must stay in one binade.
Here the block scalars are renormalized: whenever the upper scalar reaches `2·2^P`, both are halved
and the block exponent `E` grows by one, so the lanes of block `b` hold `2^P·y·2^(150-E_b)` in
`[1/2, 4)`. Each lane is then checked against the binary32 grid of its own binade (`gridS`): one
block checks the grid of `[1, 2)` for every lane, and the grids of `[1/2, 1)` and `[2, 4)` when its
scalars say that some lane may lie there.

A check looks for the midpoints of the grid (`SCfg.pt = false`, the lanes are outputs of a function)
or for its points (`SCfg.pt = true`, the lanes are inverse images of the output midpoints, compared
with the inputs).

`checkS_sound` states what a passing check means lane by lane; the real enclosures are in
`Mathri.F32.ScaleReal`.
-/
module

public import Mathri.F32.LaneGeo

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Kernel programs -/

/-- The grid exponent, in lane units, of the binary32 binade `[2^(dd-1), 2^dd)·2^(E-150)` of a
lane with `P` fraction bits (`dd ≤ 2`): `2^(max(K, -126) - 23)` for the binade `2^K`. -/
def gridS (P E dd : Nat) : Nat := P - 24 + max dd (25 - E)

/-- The parameters of a scaled check: lane width `W`, fraction bits `P` (lanes below `2^(P+2)`),
the margin `⌈hi·K / 2^M⌉` of each lane, and whether the lanes must avoid the points of the grid
(`pt`) or its midpoints. -/
structure SCfg where
  W : Nat
  P : Nat
  K : Nat
  M : Nat
  pt : Bool

/-- One block's step of the scalars `(lo, hi, E)`: times `r`, halved when `hi` reaches `2·2^P`. -/
def stepS (P rLo rHi : Nat) (st : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if pow2 (P + 1) ≤ cl P st.2.1 rHi then
    (fl P st.1 rLo / 2, (cl P st.2.1 rHi + 1) / 2, st.2.2 + 1)
  else (fl P st.1 rLo, cl P st.2.1 rHi, st.2.2)

/-- `b` steps of the scalars. -/
def chainS (P rLo rHi : Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, st => st
  | b + 1, st => chainS P rLo rHi b (stepS P rLo rHi st)

/-- The constants of `flagsC` for the midpoints (`pt = false`) or the points (`pt = true`) of the
grid `2^s`. -/
def sepC₁ (pt : Bool) (s : Nat) : Nat := if pt then pow2 s - 1 else pow2 (s - 1) - 1

def sepC₂ (pt : Bool) (s : Nat) : Nat := if pt then pow2 s else pow2 (s - 1)

/-- No lane but the listed ones straddles a midpoint (or a point, `pt`) of the grid `2^s`, and the
margins fit. -/
def sepRow (W : Nat) (pt : Bool) (s n lo hi mg : Nat) (ks : List Nat) : Bool :=
  small W (s - 1) n mg && Nat.beq (flagsC W s n lo hi mg (sepC₁ pt s) (sepC₂ pt s) &&& allow W n ks) 0

/-- The check of one block with scalars `st`. -/
def blockOK (C : SCfg) (n bLo bHi : Nat) (ks : List Nat) (st : Nat × Nat × Nat) : Bool :=
  let lo := rowFl C.W C.P n bLo st.1
  let hi := rowCl C.W C.P n bHi st.2.1
  let mg := rowCl C.W C.M n hi C.K
  Nat.blt st.1 (pow2 (C.P + 2)) && Nat.blt st.2.1 (pow2 (C.P + 2)) &&
    Nat.ble (pow2 (C.P - 1)) st.1 &&
    small C.W (C.P + 2) n lo && small C.W (C.P + 2) n hi &&
    sepRow C.W C.pt (gridS C.P st.2.2 1) n lo hi mg ks &&
    (Nat.ble (pow2 C.P) st.1 || sepRow C.W C.pt (gridS C.P st.2.2 0) n lo hi mg ks) &&
    (small C.W (C.P + 1) n hi || sepRow C.W C.pt (gridS C.P st.2.2 2) n lo hi mg ks)

/-- Blocks `b, b + 1, …` (`k` of them), from the scalars `st` of block `b`. -/
def blocksS (C : SCfg) (n bLo bHi rLo rHi : Nat) (exc : List (Nat × Nat)) :
    Nat → Nat → Nat × Nat × Nat → Bool
  | 0, _, _ => true
  | k + 1, b, st => blockOK C n bLo bHi (excAt exc b) st &&
      blocksS C n bLo bHi rLo rHi exc k (b + 1) (stepS C.P rLo rHi st)

/-- The scaled check of blocks `b0 … b0 + nb - 1`, from the scalars `(aLo, aHi, E0)` of block 0. -/
def checkS (C : SCfg) (cLo cHi : List Nat) (aLo aHi E0 rLo rHi : Nat) (exc : List (Nat × Nat))
    (b0 nb : Nat) : Bool :=
  let rows := geoRows C.W C.P (C.P + 2) cLo cHi 1 (pow2 C.P) (pow2 C.P) true
  rows.2.2 && Nat.beq cLo.length cHi.length && Nat.ble (2 * (C.P + 2) + 1) C.W &&
    Nat.ble 26 C.P && Nat.ble C.M (C.P + 2) && Nat.blt C.K (pow2 (C.P + 2)) &&
    Nat.blt rLo (pow2 (C.P + 2)) && Nat.blt rHi (pow2 (C.P + 2)) &&
    cLo.all (Nat.ble (pow2 C.P)) &&
    blocksS C (pow2 cLo.length) rows.1 rows.2.1 rLo rHi exc nb b0
      (chainS C.P rLo rHi b0 (aLo, aHi, E0))

/-- The lower scalar of lane `j` from the block scalars `st`. -/
def laneLo (P : Nat) (cLo : List Nat) (st : Nat × Nat × Nat) (j : Nat) : Nat :=
  fl P (geo (fl P) (pow2 P) cLo j) st.1

/-- The upper scalar of lane `j` from the block scalars `st`. -/
def laneHi (P : Nat) (cHi : List Nat) (st : Nat × Nat × Nat) (j : Nat) : Nat :=
  cl P (geo (cl P) (pow2 P) cHi j) st.2.1

/-- Lane `j` checked with no margin against the grid of binade `dd`, which holds it, rounding to
`N`, with block exponent `E`: the proof of a hard case. -/
def hardS (P L : Nat) (cLo cHi : List Nat) (aLo aHi E0 rLo rHi : Nat) (j dd N E : Nat) : Bool :=
  let st := chainS P rLo rHi (j / 2 ^ L) (aLo, aHi, E0)
  let lo := laneLo P cLo st (j % 2 ^ L)
  let hi := laneHi P cHi st (j % 2 ^ L)
  Nat.beq st.2.2 E && Nat.ble 1 dd && Nat.ble dd 2 && Nat.ble (pow2 (P + dd - 1)) lo &&
    Nat.blt hi (pow2 (P + dd)) && decide (Sep (gridS P E dd) lo hi 0) &&
    sepN (gridS P E dd) hi 0 == N

/-- Lane `j` of a check of points (`pt`), excepted: within the margin `mg`, the only point of
the grid of binade `dd` (block exponent `E`) near it is `N·2^s`, `N < 2^24`, with `2^23 ≤ N` when
the binade is normal (`25 ≤ E + dd`). Its binary32 word is `nearWord E dd N`. -/
def nearS (P L K M : Nat) (cLo cHi : List Nat) (aLo aHi E0 rLo rHi : Nat) (j dd N E : Nat) : Bool :=
  let st := chainS P rLo rHi (j / 2 ^ L) (aLo, aHi, E0)
  let lo := laneLo P cLo st (j % 2 ^ L)
  let hi := laneHi P cHi st (j % 2 ^ L)
  let mg := cl M hi K
  let s := gridS P E dd
  Nat.beq st.2.2 E && Nat.ble dd 2 && Nat.ble 26 P &&
    Nat.ble (pow2 (P + dd - 1) + mg) lo && Nat.blt (hi + mg) (pow2 (P + dd)) &&
    (Nat.blt (E + dd) 25 || Nat.ble (pow2 23) N) && Nat.blt N (pow2 24) &&
    Nat.blt ((N - 1) * pow2 s + mg) lo && Nat.blt (hi + mg) ((N + 1) * pow2 s)

/-- The binary32 word of the point `N·2^s` of `nearS`: normal with biased exponent `E + dd - 24`, or
`N·2^-149` (subnormal, or the least normal binade). -/
def nearWord (E dd N : Nat) : Nat :=
  if 25 ≤ E + dd then (E + dd - 24) * 2 ^ 23 + (N - 2 ^ 23) else N

/-- Whether `N·2^s` of `nearS` lies within the margin of lane `j` at all: a lane of the binade
`[2, 4)` may be flagged by a point of the finer grid of `[1, 2)` that is no binary32 number. -/
def nearHit (P L K M : Nat) (cLo cHi : List Nat) (aLo aHi E0 rLo rHi : Nat) (j dd N E : Nat) : Bool :=
  let st := chainS P rLo rHi (j / 2 ^ L) (aLo, aHi, E0)
  let lo := laneLo P cLo st (j % 2 ^ L)
  let hi := laneHi P cHi st (j % 2 ^ L)
  let mg := cl M hi K
  Nat.ble lo (N * pow2 (gridS P E dd) + mg) && Nat.ble (N * pow2 (gridS P E dd)) (hi + mg)

/-! ## Regions -/

/-- A scaled check over `nb` blocks of `2^L` lanes (`L = cLo.length`), cut into `parts` (first
block, number of blocks) that the kernel checks apart. -/
structure RegionS where
  C : SCfg
  cLo : List Nat
  cHi : List Nat
  aLo : Nat
  aHi : Nat
  E0 : Nat
  rLo : Nat
  rHi : Nat
  exc : List (Nat × Nat)
  nb : Nat
  parts : List (Nat × Nat)

/-- Every block is in a part. -/
def RegionS.covers (R : RegionS) : Bool :=
  (List.range R.nb).all fun b => R.parts.any fun p => Nat.ble p.1 b && Nat.blt b (p.1 + p.2)

/-- A region whose parts all pass. -/
structure RegionS.OK (R : RegionS) : Prop where
  cover : R.covers = true
  parts : ∀ p ∈ R.parts, checkS R.C R.cLo R.cHi R.aLo R.aHi R.E0 R.rLo R.rHi R.exc p.1 p.2 = true

/-- A hard case of a region: lane `j`, in binade `dd` of block exponent `E`, rounds to `N`. -/
def RegionS.hardOK (R : RegionS) (j dd N E : Nat) : Bool :=
  hardS R.C.P R.cLo.length R.cLo R.cHi R.aLo R.aHi R.E0 R.rLo R.rHi j dd N E

/-- An excepted lane of a region of points: the only point near lane `j` is `N·2^s` in binade
`dd` of block exponent `E`. -/
def RegionS.nearOK (R : RegionS) (j dd N E : Nat) : Bool :=
  nearS R.C.P R.cLo.length R.C.K R.C.M R.cLo R.cHi R.aLo R.aHi R.E0 R.rLo R.rHi j dd N E

/-- `nearHit` of a region. -/
def RegionS.nearHit (R : RegionS) (j dd N E : Nat) : Bool :=
  Mathri.LaneGeo.nearHit R.C.P R.cLo.length R.C.K R.C.M R.cLo R.cHi R.aLo R.aHi R.E0 R.rLo R.rHi j dd N E

/-! ## Soundness -/

section Sound

variable {W : Nat}

theorem chainS_succ (P rLo rHi b : Nat) (st : Nat × Nat × Nat) :
    chainS P rLo rHi (b + 1) st = chainS P rLo rHi b (stepS P rLo rHi st) := rfl

private theorem chainS_add (P rLo rHi : Nat) :
    ∀ b i st, chainS P rLo rHi i (chainS P rLo rHi b st) = chainS P rLo rHi (b + i) st
  | 0, i, st => by simp [chainS]
  | b + 1, i, st => by
    rw [show b + 1 + i = b + i + 1 by omega]; exact chainS_add P rLo rHi b i _

theorem le_fl_of_le {P x c : Nat} (hc : 2 ^ P ≤ c) : x ≤ fl P x c := by
  unfold fl; rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos P)).2 (Nat.mul_le_mul_left x hc)

private theorem fl_mono {P x y c : Nat} (h : x ≤ y) : fl P x c ≤ fl P y c := by
  unfold fl; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem le_geo_fl {P : Nat} : ∀ (cs : List Nat) (x j : Nat), (∀ c ∈ cs, 2 ^ P ≤ c) →
    x ≤ geo (fl P) x cs j
  | [], x, j, _ => by simp [geo]
  | c :: cs, x, j, h => by
    rw [geo]
    refine le_trans ?_ (le_geo_fl cs _ _ fun d hd => h d (List.mem_cons_of_mem _ hd))
    split
    · exact le_fl_of_le (h c List.mem_cons_self)
    · exact le_rfl

/-- No point of the grid `2^s` in `[lo - mg, hi + mg]`, in the form the lanes check. -/
def SepPt (s lo hi mg : Nat) : Prop :=
  mg < 2 ^ (s - 1) ∧ (lo + (2 ^ s - 1) - mg) / 2 ^ s = (hi + mg + 2 ^ s) / 2 ^ s

/-- `Sep` for the midpoints, `SepPt` for the points of the grid. -/
def SepG : Bool → Nat → Nat → Nat → Nat → Prop
  | false, s, lo, hi, mg => Sep s lo hi mg
  | true, s, lo, hi, mg => SepPt s lo hi mg

/-- A passing `sepRow`: the lanes it does not list are separated. -/
theorem sepRow_sound (hW : 1 ≤ W) {pt : Bool} {s n lo hi mg B : Nat} {f g m : Nat → Nat}
    {ks : List Nat} (hs : s ≤ W) (hsB : s ≤ B + 1) (hB : B + 2 ≤ W) (hB1 : 1 ≤ B)
    (hlo : Row W n f lo) (hhi : Row W n g hi)
    (hmg : Row W n m mg) (hf : ∀ k < n, f k < 2 ^ B) (hg : ∀ k < n, g k < 2 ^ B)
    (h : sepRow W pt s n lo hi mg ks = true) {k : Nat} (hk : k < n) (hks : k ∉ ks) :
    SepG pt s (f k) (g k) (m k) := by
  simp only [sepRow, Bool.and_eq_true] at h
  obtain ⟨hsm, hfl⟩ := h
  have hm : ∀ k < n, m k < 2 ^ (s - 1) := fun k hk => by
    have := small_sound hW (by omega) hsm k hk; rwa [hmg.2 k hk] at this
  have hp : 2 ^ (s - 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
  have hp' : 2 ^ s ≤ 2 ^ B * 2 := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp0 := Nat.two_pow_pos (s - 1)
  have hps : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
  have hBW : 2 ^ B * 4 ≤ 2 ^ W := by
    rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  cases pt with
  | false =>
    simp only [sepC₁, sepC₂, Bool.false_eq_true, ↓reduceIte, pow2_eq] at hfl
    exact ⟨hm k hk, flagsC_sound hW hs hlo hhi hmg (by omega) (by omega)
      (fun k hk => by have := hm k hk; omega) (fun k hk => by have := hf k hk; omega)
      (fun k hk => by have := hg k hk; have := hm k hk; omega) hfl hk hks⟩
  | true =>
    simp only [sepC₁, sepC₂, ↓reduceIte, pow2_eq] at hfl
    exact ⟨hm k hk, flagsC_sound hW hs hlo hhi hmg (by omega) (by omega)
      (fun k hk => by have := hm k hk; omega) (fun k hk => by have := hf k hk; omega)
      (fun k hk => by have := hg k hk; have := hm k hk; omega) hfl hk hks⟩

/-- What one block's check says about lane `j`: it is separated against the grid of each binade
`[2^(P+dd-1), 2^(P+dd))` that it meets. -/
structure LaneOK (pt : Bool) (P E lo hi mg : Nat) : Prop where
  lo_ge : 2 ^ (P - 1) ≤ lo
  hi_lt : hi < 2 ^ (P + 2)
  sep1 : lo < 2 ^ (P + 1) → SepG pt (gridS P E 1) lo hi mg
  sep0 : lo < 2 ^ P → SepG pt (gridS P E 0) lo hi mg
  sep2 : 2 ^ (P + 1) ≤ hi → SepG pt (gridS P E 2) lo hi mg

theorem gridS_le (P E dd : Nat) (hdd : dd ≤ 2) (hP : 26 ≤ P) : gridS P E dd ≤ P + 1 := by
  unfold gridS; omega

private theorem blockOK_sound {C : SCfg} (hW1 : 2 * (C.P + 2) + 1 ≤ C.W) (hP : 26 ≤ C.P)
    (hMB : C.M ≤ C.P + 2) (hK : C.K < 2 ^ (C.P + 2)) {n bLo bHi : Nat} {ks : List Nat}
    {st : Nat × Nat × Nat} {f g : Nat → Nat} (hlo : Row C.W n f bLo) (hhi : Row C.W n g bHi)
    (hf : ∀ k < n, f k < 2 ^ (C.P + 2)) (hg : ∀ k < n, g k < 2 ^ (C.P + 2))
    (hf1 : ∀ k < n, 2 ^ C.P ≤ f k)
    (h : blockOK C n bLo bHi ks st = true) {j : Nat} (hj : j < n) (hks : j ∉ ks) :
    LaneOK C.pt C.P st.2.2 (fl C.P (f j) st.1) (cl C.P (g j) st.2.1)
      (cl C.M (cl C.P (g j) st.2.1) C.K) := by
  simp only [blockOK, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, pow2_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨haLo, haHi⟩, ha1⟩, hsl⟩, hsh⟩, hs1⟩, hs0⟩, hs2⟩ := h
  have hW : 1 ≤ C.W := by omega
  set B := C.P + 2
  have hPW : C.P ≤ C.W := by omega
  have hBB : 2 ^ B * 2 ^ B * 2 ≤ 2 ^ C.W := by
    rw [← Nat.pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hPB : 2 ^ C.P ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : ∀ {x y : Nat}, x < 2 ^ B → y < 2 ^ B → x * y + 2 ^ B < 2 ^ C.W := fun hx hy => by
    have h1 := Nat.mul_lt_mul'' hx hy
    have h4 : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have rl := row_fl hW (P := C.P) hPW hlo (c := st.1) fun k hk => by
    have := hlt (hf k hk) haLo; omega
  have rh := row_cl hW (P := C.P) hPW hhi (c := st.2.1) fun k hk => by
    have := hlt (hg k hk) haHi; omega
  have hlB := small_sound hW (by omega) hsl
  have hhB := small_sound hW (by omega) hsh
  have hlo' : ∀ k < n, fl C.P (f k) st.1 < 2 ^ B := fun k hk => by
    have := hlB k hk; rwa [rl.2 k hk] at this
  have hhi' : ∀ k < n, cl C.P (g k) st.2.1 < 2 ^ B := fun k hk => by
    have := hhB k hk; rwa [rh.2 k hk] at this
  have hMB' : 2 ^ C.M ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hMB
  have rm := row_cl hW (P := C.M) (by omega) rh (c := C.K) fun k hk => by
    show cl C.P (g k) st.2.1 * C.K + (2 ^ C.M - 1) < 2 ^ C.W
    have := hlt (hhi' k hk) hK; omega
  have hge : st.1 ≤ fl C.P (f j) st.1 := by
    have := fl_mono (P := C.P) (c := st.1) (hf1 j hj)
    unfold fl at this ⊢
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at this
    exact this
  have sep := fun {s : Nat} (hs : s ≤ C.P + 1) (hr : sepRow C.W C.pt s n _ _ _ ks = true) =>
    sepRow_sound hW (by omega) (B := B) (by omega) (by omega) (by omega) rl rh rm hlo' hhi' hr hj hks
  refine ⟨le_trans ha1 hge, hhi' j hj, fun _ => sep (gridS_le _ _ _ (by decide) hP) hs1,
    fun h0 => ?_, fun h2 => ?_⟩
  · rcases hs0 with h | h
    · omega
    · exact sep (gridS_le _ _ _ (by decide) hP) h
  · rcases hs2 with h | h
    · have := small_sound hW (by omega) h j hj; rw [rh.2 j hj] at this; dsimp only at this; omega
    · exact sep (gridS_le _ _ _ (by decide) hP) h

private theorem blocksS_spec {C : SCfg} (hW1 : 2 * (C.P + 2) + 1 ≤ C.W) (hP : 26 ≤ C.P)
    (hMB : C.M ≤ C.P + 2) (hK : C.K < 2 ^ (C.P + 2)) {n bLo bHi rLo rHi : Nat}
    {exc : List (Nat × Nat)} {f g : Nat → Nat} (hlo : Row C.W n f bLo) (hhi : Row C.W n g bHi)
    (hf : ∀ k < n, f k < 2 ^ (C.P + 2)) (hg : ∀ k < n, g k < 2 ^ (C.P + 2))
    (hf1 : ∀ k < n, 2 ^ C.P ≤ f k) :
    ∀ (k b : Nat) (st : Nat × Nat × Nat), blocksS C n bLo bHi rLo rHi exc k b st = true →
      ∀ i < k, ∀ j < n, j ∉ excAt exc (b + i) →
        LaneOK C.pt C.P (chainS C.P rLo rHi i st).2.2 (fl C.P (f j) (chainS C.P rLo rHi i st).1)
          (cl C.P (g j) (chainS C.P rLo rHi i st).2.1)
          (cl C.M (cl C.P (g j) (chainS C.P rLo rHi i st).2.1) C.K)
  | 0, _, _, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, b, st, h, i, hi, j, hj, hexc => by
    simp only [blocksS, Bool.and_eq_true] at h
    cases i with
    | succ i =>
      have := blocksS_spec hW1 hP hMB hK hlo hhi hf hg hf1 k (b + 1) _ h.2 i (by omega) j hj
        (by rwa [show b + 1 + i = b + (i + 1) by omega])
      simpa only [chainS_succ] using this
    | zero =>
      simp only [chainS, Nat.add_zero] at hexc ⊢
      exact blockOK_sound hW1 hP hMB hK hlo hhi hf hg hf1 h.1 hj hexc

private theorem geo_fl_ge {P : Nat} {cs : List Nat} (h : cs.all (Nat.ble (pow2 P)) = true) (j : Nat) :
    2 ^ P ≤ geo (fl P) (pow2 P) cs j := by
  have := le_geo_fl (P := P) cs (pow2 P) j fun c hc => by
    have := List.all_eq_true.1 h c hc; simpa [pow2_eq] using this
  rw [pow2_eq] at this ⊢; exact this

/-- **A passing scaled check**, lane by lane. -/
theorem checkS_sound {C : SCfg} {cLo cHi : List Nat} {aLo aHi E0 rLo rHi : Nat}
    {exc : List (Nat × Nat)} {b0 nb : Nat}
    (h : checkS C cLo cHi aLo aHi E0 rLo rHi exc b0 nb = true) :
    ∀ i < nb, ∀ j < 2 ^ cLo.length, j ∉ excAt exc (b0 + i) →
      LaneOK C.pt C.P (chainS C.P rLo rHi (b0 + i) (aLo, aHi, E0)).2.2
        (laneLo C.P cLo (chainS C.P rLo rHi (b0 + i) (aLo, aHi, E0)) j)
        (laneHi C.P cHi (chainS C.P rLo rHi (b0 + i) (aLo, aHi, E0)) j)
        (cl C.M (laneHi C.P cHi (chainS C.P rLo rHi (b0 + i) (aLo, aHi, E0)) j) C.K) := by
  simp only [checkS, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrows, hlen⟩, hBW⟩, hP⟩, hMB⟩, hK⟩, -⟩, -⟩, hc1⟩, hblk⟩ := h
  have hlen' : cLo.length = cHi.length := Nat.eq_of_beq_eq_true hlen
  rw [pow2_eq] at hK
  have hW : 1 ≤ C.W := by omega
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
  have hGl : ∀ j < 2 ^ cLo.length, G (fl C.P) cLo (fun _ => pow2 C.P) 1 j =
      geo (fl C.P) (pow2 C.P) cLo j := fun j hj => by
    rw [G_eq _ _ _ 1 j Nat.one_pos (by simpa using hj)]; simp
  have hGh : ∀ j < 2 ^ cLo.length, G (cl C.P) cHi (fun _ => pow2 C.P) 1 j =
      geo (cl C.P) (pow2 C.P) cHi j := fun j hj => by
    rw [G_eq _ _ _ 1 j Nat.one_pos (by simpa [← hlen'] using hj)]; simp
  have hf1 : ∀ k < 2 ^ cLo.length, 2 ^ C.P ≤ G (fl C.P) cLo (fun _ => pow2 C.P) 1 k :=
    fun k hk => by rw [hGl k hk]; exact geo_fl_ge hc1 k
  intro i hi j hj hexc
  have := blocksS_spec hBW hP hMB hK rl rh hf hg hf1 nb b0 _ hblk i hi j hj hexc
  rw [hGl j hj, hGh j hj, chainS_add] at this
  exact this

end Sound

end Mathri.LaneGeo
