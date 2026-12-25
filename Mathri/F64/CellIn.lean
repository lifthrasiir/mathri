/-
The ends of a binary64 interval version from the cell `n` of the 54-bit grid
(`Mathri.F64.g54`) that holds `|v|`, with the sign word `sg` of `v`:

- `cellInW sg n`: the words `⌊n/2⌋` and `⌊n/2⌋ + 1`, with the sign bit, swapped for a negative
  `v` (`cellInIR`, `cellInIR_eval`);
- `cellIn_enclX`: for `g54 n < |v| < g54 (n + 1)` they are a strict enclosure of `v`
  (`EnclX`), for any `n` with `⌊n/2⌋ + 1 < 0x7fd0000000000000` (`|v| < 2^1022`);
- `cellEx_enclX`: for `|v| = g54 n`, `n` even, the single word `n/2` with the sign bit
  (`cellExW`), as `[w, w]` (`cellExIR`, `cellExIR_eval`).
`val_cellWord` is the value of such a word: `±g54 (2k)`.
-/
module

public import Mathri.F64.CellRound
public import Mathri.F64.Directed
public import Mathri.IR
public import Mathri.IR.LinWord
import Mathri.F64.Bits
import Mathri.F64.EndsS
import Mathri.F64.EndsX
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open Mathri.IR
open Mathri.IR.Lin (ow ow_toNat ow_add ow_shr ow_sub)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The end words of `v` in the cell `n`, from the sign word `sg` (`0` or `2^63`): the magnitudes
`⌊n/2⌋` and `⌊n/2⌋ + 1`, swapped for a negative `v`. -/
def cellInW (sg n : BitVec 64) : BitVec 64 × BitVec 64 :=
  let k := n >>> 1
  let s1 := sg >>> 63
  (k + s1 + sg, k + (1#64 - s1) + sg)

/-- The word of an exact grid point `n` (even): `n/2` with the sign bit. -/
def cellExW (sg n : BitVec 64) : BitVec 64 := (n >>> 1) + sg

/-- The ends as a program, from `[sg, n, …]`. -/
def cellInIR {Γ : List Ty} : Exp (.u64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  -- k: [k, sg, n]
  .note (.rem "Ends of the cell n (grid of 54-bit points) holding |v|: magnitudes n/2 and") <|
  .note (.rem "n/2 + 1, with the sign sg, swapped for a negative v.") <|
  .let_ "k" (.shr (v# 1) 1)
  -- s1: [s1, k, sg, n]
  (.let_ "s1" (.shr (v# 1) 63)
    (.tcons (.ofBits64 (.iadd (.iadd (v# 1) (v# 0)) (v# 2)))
      (.tcons (.ofBits64 (.iadd (.iadd (v# 1) (.isub (.word 1#64) (v# 0))) (v# 2))) .tnil)))

theorem cellInIR_eval {Γ : List Ty} (sg n : BitVec 64) (ρ : Env Γ) :
    cellInIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons sg (.cons n ρ)) =
      (ExecFloat.Binary.ofNatBits (cellInW sg n).1.toNat,
        ExecFloat.Binary.ofNatBits (cellInW sg n).2.toNat, ()) := by
  simp only [cellInIR, cellInW, Exp.evalP, Env.get]

theorem cellInIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (sg n : BitVec 64)
    (ρ : Env Γ) :
    cellInIR.evalM m pool (.cons sg (.cons n ρ)) =
      (ExecFloat.Binary.ofNatBits (cellInW sg n).1.toNat,
        ExecFloat.Binary.ofNatBits (cellInW sg n).2.toNat, ()) := by
  simp only [cellInIR, cellInW, Exp.evalM, Env.get]

/-- The exact ends from `[sg, n, …]`. -/
def cellExIR {Γ : List Ty} : Exp (.u64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "v is the grid point n (even) itself: both ends are n/2 with the sign sg.") <|
  .let_ "w" (.ofBits64 (.iadd (.shr (v# 1) 1) (v# 0)))
    (.tcons (v# 0) (.tcons (v# 0) .tnil))

theorem cellExIR_eval {Γ : List Ty} (sg n : BitVec 64) (ρ : Env Γ) :
    cellExIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons sg (.cons n ρ)) =
      (ExecFloat.Binary.ofNatBits (cellExW sg n).toNat,
        ExecFloat.Binary.ofNatBits (cellExW sg n).toNat, ()) := by
  simp only [cellExIR, cellExW, Exp.evalP, Env.get]

theorem cellExIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (sg n : BitVec 64)
    (ρ : Env Γ) :
    cellExIR.evalM m pool (.cons sg (.cons n ρ)) =
      (ExecFloat.Binary.ofNatBits (cellExW sg n).toNat,
        ExecFloat.Binary.ofNatBits (cellExW sg n).toNat, ()) := by
  simp only [cellExIR, cellExW, Exp.evalM, Env.get]

/-! ## The words -/

/-- The value of the word `k` with a sign: `±g54 (2k)`. -/
theorem val_cellWord (b : Bool) {k : ℕ} (hk : k < 0x7fd0000000000000) :
    Fin64 (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + k) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + k) : Binary64) =
        (if b then -1 else 1) * g54 (2 * k) := by
  rcases Nat.lt_or_ge k (2 ^ 52) with h | h
  · obtain ⟨f, v⟩ := val_ofNatBits_grid b 0 k (by omega) (by norm_num) (Or.inl rfl)
    simp only [Nat.zero_mul, Nat.add_zero] at f v
    have hg : g54 (2 * k) = (k : ℝ) * 2 ^ (-1074 : ℤ) := by
      unfold g54
      rw [ite_eq_left (by omega)]
      push_cast
      rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ two_ne_zero]
      ring
    refine ⟨f, ?_⟩
    rw [v, hg, show ((0 : ℕ) : ℤ) - 1074 = -1074 by norm_num]
    ring
  · set E := k / 2 ^ 52
    set f := k % 2 ^ 52
    have hk' : k = (E - 1) * 2 ^ 52 + (2 ^ 52 + f) := by omega
    obtain ⟨fi, v⟩ := val_ofNatBits_grid b (E - 1) (2 ^ 52 + f) (by omega) (by omega)
      (Or.inr (by omega))
    have e : (if b then 2 ^ 63 else 0) + (E - 1) * 2 ^ 52 + (2 ^ 52 + f) =
        (if b then 2 ^ 63 else 0) + k := by rw [add_assoc, ← hk']
    simp only [e] at fi v
    have hE : 1 ≤ E := by omega
    have hg : g54 (2 * k) = ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ (((E - 1 : ℕ) : ℤ) - 1074) := by
      unfold g54
      rw [ite_eq_right (by omega), show 2 * k % 2 ^ 53 = 2 * f by omega,
        show 2 * k / 2 ^ 53 = E by omega, show ((E - 1 : ℕ) : ℤ) = (E : ℤ) - 1 by omega]
      push_cast
      rw [show ((E : ℤ) - 1076) = ((E : ℤ) - 1 - 1074) - 1 by ring, zpow_sub₀ (by norm_num)]
      ring
    refine ⟨fi, ?_⟩
    rw [v, hg]
    ring

private theorem g54_nonneg' (n : ℕ) : 0 ≤ g54 n := by
  unfold g54; split_ifs <;> positivity

/-- The end words by sign. -/
private theorem cellInW_toNat (b : Bool) {n : ℕ} (hn : n / 2 + 1 < 2 ^ 63) :
    (cellInW (sgw b) (ow n)).1.toNat = (if b then 2 ^ 63 + (n / 2 + 1) else n / 2) ∧
      (cellInW (sgw b) (ow n)).2.toNat = (if b then 2 ^ 63 + n / 2 else n / 2 + 1) := by
  have h1 : ow n >>> 1 = ow (n / 2) := by rw [ow_shr (by omega)]; rfl
  cases b
  · have e : cellInW (sgw false) (ow n) =
        (ow (n / 2) + ow 0 + ow 0, ow (n / 2) + (ow 1 - ow 0) + ow 0) := by
      simp only [cellInW]; rw [h1]; rfl
    rw [e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ow_sub (by omega) (by omega), ow_add, ow_add, ow_add, ow_add, ow_toNat (by omega),
      ow_toNat (by omega)]
    omega
  · have e : cellInW (sgw true) (ow n) =
        (ow (n / 2) + ow 1 + ow (2 ^ 63), ow (n / 2) + (ow 1 - ow 1) + ow (2 ^ 63)) := by
      simp only [cellInW]; rw [h1]; rfl
    rw [e]
    simp only [↓reduceIte]
    rw [ow_sub (by omega) (by omega), ow_add, ow_add, ow_add, ow_add, ow_toNat (by omega),
      ow_toNat (by omega)]
    omega

/-! ## The enclosure -/

/-- A strict enclosure from an enclosure with finite ends strictly around `v`, and the signs of
its zero ends. -/
private theorem enclX_of_strict {lo hi : Binary64} {v : ℝ} (E : Encl lo hi v) (fl : Fin64 lo)
    (fh : Fin64 hi) (h1 : val lo < v) (h2 : v < val hi)
    (z1 : 0 < v → val lo = 0 → signBit lo = false)
    (z2 : v < 0 → val hi = 0 → signBit hi = true) : EnclX lo hi v :=
  ⟨E, fun _ z fz ev => E.2.2 z fz (.inr ⟨fl, by rw [ev]; exact h1⟩)
    (.inr ⟨fh, by rw [ev]; exact h2⟩) |>.elim, fun h f e => z1 h e, fun h f e => z2 h e⟩

/-- **The ends around a positive value**: the words `k` and `k + 1`. -/
private theorem enclX_pos {k : ℕ} (hk : k + 1 < 0x7fd0000000000000) {v : ℝ}
    (h1 : g54 (2 * k) < v) (h2 : v < g54 (2 * k + 2)) :
    EnclX (ExecFloat.Binary.ofNatBits k : Binary64) (ExecFloat.Binary.ofNatBits (k + 1)) v := by
  obtain ⟨fl, vl⟩ := val_cellWord false (k := k) (by omega)
  obtain ⟨fh, vh⟩ := val_cellWord false (k := k + 1) (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul] at fl vl fh vh
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at vh
  have bl := bits_lt64 k (by omega)
  have bh := bits_lt64 (k + 1) (by omega)
  have g0 := g54_nonneg' (2 * k)
  have E : Encl (ExecFloat.Binary.ofNatBits k : Binary64) (ExecFloat.Binary.ofNatBits (k + 1))
      v := by
    refine ⟨.inr ⟨fl, by rw [vl]; exact h1.le⟩, .inr ⟨fh, by rw [vh]; exact h2.le⟩,
      fun z fz hl hg => ?_⟩
    rcases hl with hl | ⟨-, hl⟩
    · have := congrArg ExecFloat.Binary.toNatBits hl
      rw [bl, show ExecFloat.Binary.toNatBits ninf = 0xfff0000000000000 from
        bits_lt64 _ (by norm_num)] at this
      omega
    rcases hg with hg | ⟨-, hg⟩
    · have := congrArg ExecFloat.Binary.toNatBits hg
      rw [bh, pinf_bits] at this
      omega
    have hz := toNatBits_lt64 z
    by_cases zs : ExecFloat.Binary.toNatBits z < 2 ^ 63
    · have a1 := word_lt_of_val fl fz (by rw [bl]; omega) zs hl
      have a2 := word_lt_of_val fz fh zs (by rw [bh]; omega) hg
      rw [bl] at a1
      rw [bh] at a2
      omega
    · have := (val_word_sign z fz).2.1 (by omega)
      linarith only [this, hl, vl, g0]
  refine enclX_of_strict E fl fh (by rw [vl]; exact h1) (by rw [vh]; exact h2) (fun _ _ => ?_)
    (fun hv => absurd hv (by linarith only [h1, g0, not_lt.2 g0]))
  unfold signBit
  rw [bl]
  simp only [decide_eq_false_iff_not]
  omega

/-- **The ends around a negative value**: the words `k + 1` and `k`, with the sign bit. -/
private theorem enclX_neg {k : ℕ} (hk : k + 1 < 0x7fd0000000000000) {v : ℝ}
    (h1 : g54 (2 * k) < -v) (h2 : -v < g54 (2 * k + 2)) :
    EnclX (ExecFloat.Binary.ofNatBits (2 ^ 63 + (k + 1)) : Binary64)
      (ExecFloat.Binary.ofNatBits (2 ^ 63 + k)) v := by
  have P := enclX_pos hk h1 h2
  obtain ⟨fl, vl⟩ := val_cellWord true (k := k + 1) (by omega)
  obtain ⟨fh, vh⟩ := val_cellWord true (k := k) (by omega)
  simp only [↓reduceIte] at fl vl fh vh
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at vl
  have g0 := g54_nonneg' (2 * k)
  have E := encl_neg_word (a := k) (b := k + 1) (by omega) (by omega) (v := v)
    P.1
  rw [show k + 1 + 2 ^ 63 = 2 ^ 63 + (k + 1) by ring, show k + 2 ^ 63 = 2 ^ 63 + k by ring] at E
  refine enclX_of_strict E fl fh (by rw [vl]; linarith only [h2]) (by rw [vh]; linarith only [h1])
    (fun hv => absurd hv (by linarith only [h1, g0])) (fun _ _ => ?_)
  have bh := bits_lt64 (2 ^ 63 + k) (by omega)
  unfold signBit
  rw [bh]
  simp only [decide_eq_true_eq]
  omega

/-- **The ends of `v` in the cell `n`**: `g54 n < |v| < g54 (n + 1)`, with the sign word `sgw b`
of `v`, and `⌊n/2⌋ + 1` the word of a binary64 below `2^1022`. -/
theorem cellIn_enclX (b : Bool) {n : ℕ} (hn : n / 2 + 1 < 0x7fd0000000000000) {v : ℝ}
    (h1 : g54 n < |v|) (h2 : |v| < g54 (n + 1)) (hs : v < 0 ↔ b = true) :
    EnclX (ExecFloat.Binary.ofNatBits (cellInW (sgw b) (ow n)).1.toNat : Binary64)
      (ExecFloat.Binary.ofNatBits (cellInW (sgw b) (ow n)).2.toNat) v := by
  obtain ⟨o1, -, o3⟩ := g54_order n
  obtain ⟨c1, c2⟩ := cellInW_toNat b (n := n) (by omega)
  rw [c1, c2]
  have e1 : n - n % 2 = 2 * (n / 2) := by omega
  rw [e1] at o1 o3
  cases b
  · have v0 : 0 ≤ v := not_lt.1 fun h => absurd (hs.1 h) Bool.false_ne_true
    rw [abs_of_nonneg v0] at h1 h2
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact enclX_pos hn (by linarith only [o1, h1]) (by linarith only [o3, h2])
  · have v0 : v < 0 := hs.2 rfl
    rw [abs_of_neg v0] at h1 h2
    simp only [↓reduceIte]
    exact enclX_neg hn (by linarith only [o1, h1]) (by linarith only [o3, h2])

/-- **An exact grid point**: `|v| = g54 n` with `n` even and `n/2` the word of a binary64 below
`2^1022`; the end word is `n/2` with the sign bit, for both ends. -/
theorem cellEx_enclX (b : Bool) {n : ℕ} (hn : n / 2 < 0x7fd0000000000000) (he : n % 2 = 0)
    {v : ℝ} (h : |v| = g54 n) (hs : v < 0 ↔ b = true) :
    EnclX (ExecFloat.Binary.ofNatBits (cellExW (sgw b) (ow n)).toNat : Binary64)
      (ExecFloat.Binary.ofNatBits (cellExW (sgw b) (ow n)).toNat) v := by
  have h1 : ow n >>> 1 = ow (n / 2) := by rw [ow_shr (by omega)]; rfl
  obtain ⟨f, hv⟩ := val_cellWord b hn
  have e : cellExW (sgw b) (ow n) = ow ((if b then 2 ^ 63 else 0) + n / 2) := by
    unfold cellExW
    rw [h1]
    cases b
    · rw [show sgw false = ow 0 from rfl, ow_add]; simp
    · rw [show sgw true = ow (2 ^ 63) from rfl, ow_add]; simp [Nat.add_comm]
  rw [e, ow_toNat (by split_ifs <;> omega)]
  have h2 : |v| = g54 (2 * (n / 2)) := by rw [h]; congr 1; omega
  have h' : val (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + n / 2) : Binary64) =
      v := by
    rw [hv]
    cases b
    · have v0 : 0 ≤ v := not_lt.1 fun h' => absurd (hs.1 h') Bool.false_ne_true
      rw [abs_of_nonneg v0] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; rw [← h2]
    · have v0 : v < 0 := hs.2 rfl
      rw [abs_of_neg v0] at h2
      simp only [↓reduceIte]; linarith only [h2]
  rw [← h']
  exact enclX_self f

end Mathri.F64
