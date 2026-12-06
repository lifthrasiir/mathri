/-
The 192-bit Payne–Hanek reduction of the faithful binary64 `sin`, for `|x| ≥ 2^30`: the integer
part.

`|x| = m·2^(e-1075)` (`m` the 53-bit significand, `e` the biased exponent, `1053 ≤ e ≤ 2046`;
the integer part holds down to `e = 997`, `|x| ≥ 2^-26`, for `Mathri.NoFma`).
The window `W_e = ⌊B / 2^(2046-e)⌋ mod 2^192`, `B = ⌊2^1162/π⌋`, is cut at run time from the
32-bit limbs of `B` (`d1PB`, least significant first): with `sft = 2046 - e`, `q = sft >> 5`,
`pw = 2^(32 - (sft & 31))` (`d1PW`), `D_j = PB[q+j]·pw` and `w_i = (D_i >> 32) + (D_(i+1) & M)`.
The kernel checks the cut for every `e` (`d1Win_ok`).

The product `F = m·W_e mod 2^192` is exact in 64-bit arithmetic with 32-bit limbs: `m = mh·2^32 + ml`,
two carry chains `ml·W` and `mh·W·2^32`, and their column sums. `G = F + 2^183 mod 2^192` rounds:
the index `k = G >> 184`, and the fraction `G mod 2^184` in three chunks of 53, 52 and 52 bits
(`d1PH_int`). Then `|x|·128/π = K + (G mod 2^184)/2^184 - 1/2 + ε`, `K ≡ k (mod 256)`.
-/
import Mathri.Real.PiBounds

namespace Mathri.Sin

/-- `B = ⌊2^1162/π⌋` in 32-bit limbs, least significant first. -/
def d1PB : List (BitVec 64) := [
  0x1aba10ac#64, 0xf6bf623f#64, 0xa525d4d7#64, 0x0e73ef14#64,
  0xcbe2f67a#64, 0x4f758fd7#64, 0xbfd45aea#64, 0x8c7ecd3c#64,
  0x96136e9e#64, 0x6cfd9e4f#64, 0x14da3eda#64, 0x5e2316b4#64,
  0x0b301fde#64, 0xf12fffbc#64, 0xf250763f#64, 0x08bf177b#64,
  0xa673e939#64, 0x23ac7306#64, 0xbefc8273#64, 0x38e04d68#64,
  0x768909d3#64, 0x046bea5d#64, 0x534e7dd1#64, 0x3bd63962#64,
  0xa32439fc#64, 0x925dd413#64, 0x9ba5c00c#64, 0x48dc7484#64,
  0x778ac36e#64, 0xa2c757bd#64, 0x872083fc#64, 0xc52b3278#64,
  0x69bb81b6#64, 0x4eafa3ea#64, 0x882a53f8#64, 0xf306dc9c#64,
  0x00000145#64, 0x00000000#64, 0x00000000#64, 0x00000000#64,
  0x00000000#64, 0x00000000#64, 0x00000000#64, 0x00000000#64,
  0x00000000#64, 0x00000000#64, 0x00000000#64, 0x00000000#64,
  0x00000000#64, 0x00000000#64, 0x00000000#64, 0x00000000#64,
  0x00000000#64, 0x00000000#64, 0x00000000#64, 0x00000000#64,
  0x00000000#64, 0x00000000#64, 0x00000000#64, 0x00000000#64,
  0x00000000#64, 0x00000000#64, 0x00000000#64, 0x00000000#64]

/-- `2^(32 - s)`, `s < 32`. -/
def d1PW : List (BitVec 64) := [
  0x100000000#64, 0x80000000#64, 0x40000000#64, 0x20000000#64, 0x10000000#64, 0x8000000#64, 0x4000000#64, 0x2000000#64,
  0x1000000#64, 0x800000#64, 0x400000#64, 0x200000#64, 0x100000#64, 0x80000#64, 0x40000#64, 0x20000#64,
  0x10000#64, 0x8000#64, 0x4000#64, 0x2000#64, 0x1000#64, 0x800#64, 0x400#64, 0x200#64,
  0x100#64, 0x80#64, 0x40#64, 0x20#64, 0x10#64, 0x8#64, 0x4#64, 0x2#64]

/-- The value of `B`. -/
def d1Bn : ℕ := 19939078760290016920079680811807982216395860045469566323179246489262601524328468905490081268697087249175186335717102840833361301307087426624394065748971020043969376653161970231517312612283928184097737299405646073185239073755912921881715497423607492303244379611818623371230588940975958298197258981729706001788378950359025974038187844344087915253076140

/-- The six limbs of the window, least significant first, from `sft = 2046 - e`. -/
def d1Win (sft : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let q : BitVec 32 := (sft >>> 5).setWidth 32
  let pw := d1PW.getD (((sft &&& 31#64).setWidth 32).toNat % 32) 0
  let D0 := d1PB.getD (q.toNat % 64) 0 * pw
  let D1 := d1PB.getD ((q + 1#32).toNat % 64) 0 * pw
  let D2 := d1PB.getD ((q + 2#32).toNat % 64) 0 * pw
  let D3 := d1PB.getD ((q + 3#32).toNat % 64) 0 * pw
  let D4 := d1PB.getD ((q + 4#32).toNat % 64) 0 * pw
  let D5 := d1PB.getD ((q + 5#32).toNat % 64) 0 * pw
  let D6 := d1PB.getD ((q + 6#32).toNat % 64) 0 * pw
  ((D0 >>> 32) + (D1 &&& 0xffffffff#64), (D1 >>> 32) + (D2 &&& 0xffffffff#64),
    (D2 >>> 32) + (D3 &&& 0xffffffff#64), (D3 >>> 32) + (D4 &&& 0xffffffff#64),
    (D4 >>> 32) + (D5 &&& 0xffffffff#64), (D5 >>> 32) + (D6 &&& 0xffffffff#64))

/-- The cut is right for one `sft`: limbs below `2^32` holding `⌊B/2^sft⌋ mod 2^192`. -/
def d1WinOK (s : ℕ) : Bool :=
  let w := d1Win (BitVec.ofNat 64 s)
  decide (w.1.toNat < 2 ^ 32) && decide (w.2.1.toNat < 2 ^ 32) && decide (w.2.2.1.toNat < 2 ^ 32) &&
  decide (w.2.2.2.1.toNat < 2 ^ 32) && decide (w.2.2.2.2.1.toNat < 2 ^ 32) &&
  decide (w.2.2.2.2.2.toNat < 2 ^ 32) &&
  decide (w.1.toNat + w.2.1.toNat * 2 ^ 32 + w.2.2.1.toNat * 2 ^ 64 + w.2.2.2.1.toNat * 2 ^ 96 +
    w.2.2.2.2.1.toNat * 2 ^ 128 + w.2.2.2.2.2.toNat * 2 ^ 160 = d1Bn / 2 ^ s % 2 ^ 192)

set_option maxRecDepth 100000 in
theorem d1Win_all : (List.range 994).all d1WinOK = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The cut for `994 ≤ sft < 1050` too, down to `e = 997` (`|x| ≥ 2^-26`), for the reduction
without Cody–Waite (`Mathri.NoFma`). -/
theorem d1Win_ext : ((List.range 56).map (· + 994)).all d1WinOK = true := by decide +kernel

theorem d1WinOK_of {s : ℕ} (hs : s < 1050) : d1WinOK s = true := by
  by_cases h : s < 994
  · exact List.all_eq_true.1 d1Win_all _ (List.mem_range.2 h)
  · exact List.all_eq_true.1 d1Win_ext _ (List.mem_map.2 ⟨s - 994, List.mem_range.2 (by omega), by omega⟩)

set_option maxRecDepth 100000 in
/-- `B` is `⌊2^1162/π⌋`. -/
theorem d1Bn_bounds : (d1Bn : ℝ) ≤ 2 ^ 1162 / Real.pi ∧ 2 ^ 1162 / Real.pi < d1Bn + 1 := by
  have h1 := Mathri.Real.piLo1300_lt
  have h2 := Mathri.Real.lt_piHi1300
  have hp := Real.pi_pos
  have c1 : ((d1Bn : ℚ) * Mathri.Real.piHi1300 ≤ 2 ^ 1162) := by
    decide +kernel
  have c2 : ((2 : ℚ) ^ 1162 < (d1Bn + 1) * Mathri.Real.piLo1300) := by
    decide +kernel
  have c1' : (d1Bn : ℝ) * Mathri.Real.piHi1300 ≤ 2 ^ 1162 := by exact_mod_cast c1
  have c2' : (2 : ℝ) ^ 1162 < (d1Bn + 1) * Mathri.Real.piLo1300 := by
    have := (Rat.cast_lt (K := ℝ)).2 c2
    rwa [Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at this
  have hB : (0 : ℝ) ≤ d1Bn := Nat.cast_nonneg _
  generalize (2 : ℝ) ^ 1162 = T at c1' c2' ⊢
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-! ## The product and the chunks -/

/-- `m·W mod 2^192` as `(P0, P1, P2)`, `m = mh·2^32 + ml`: two carry chains and their columns. -/
def d1Prod (m w0 w1 w2 w3 w4 w5 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let mh := m >>> 32
  let ml := m &&& 0xffffffff#64
  let t0 := ml * w0
  let t1 := ml * w1 + (t0 >>> 32)
  let t2 := ml * w2 + (t1 >>> 32)
  let t3 := ml * w3 + (t2 >>> 32)
  let t4 := ml * w4 + (t3 >>> 32)
  let t5 := ml * w5 + (t4 >>> 32)
  let u0 := mh * w0
  let u1 := mh * w1 + (u0 >>> 32)
  let u2 := mh * w2 + (u1 >>> 32)
  let u3 := mh * w3 + (u2 >>> 32)
  let u4 := mh * w4 + (u3 >>> 32)
  let c1 := (t1 &&& 0xffffffff#64) + (u0 &&& 0xffffffff#64)
  let c2 := (t2 &&& 0xffffffff#64) + (u1 &&& 0xffffffff#64) + (c1 >>> 32)
  let c3 := (t3 &&& 0xffffffff#64) + (u2 &&& 0xffffffff#64) + (c2 >>> 32)
  let c4 := (t4 &&& 0xffffffff#64) + (u3 &&& 0xffffffff#64) + (c3 >>> 32)
  let c5 := (t5 &&& 0xffffffff#64) + (u4 &&& 0xffffffff#64) + (c4 >>> 32)
  ((t0 &&& 0xffffffff#64) + ((c1 &&& 0xffffffff#64) <<< 32),
    (c2 &&& 0xffffffff#64) + ((c3 &&& 0xffffffff#64) <<< 32),
    (c4 &&& 0xffffffff#64) + (c5 <<< 32))

/-- `G = F + 2^183 mod 2^192` from `F = (P0, P1, P2)`: the index and the three chunks. -/
def d1Chunks (P0 P1 P2 : BitVec 64) : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let G2 := P2 + 0x80000000000000#64
  ((G2 >>> 56).setWidth 32, (G2 <<< 8) >>> 11, ((G2 &&& 7#64) <<< 49) + (P1 >>> 15),
    ((P1 &&& 0x7fff#64) <<< 37) + (P0 >>> 27))

/-- The integer part of the reduction, from the word `ax = |x|`. -/
def d1PHI (ax : BitVec 64) : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let w := d1Win (2046#64 - (ax >>> 52))
  let P := d1Prod ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64)
    w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2
  d1Chunks P.1 P.2.1 P.2.2

/-- The carry chains, on natural numbers. -/
theorem d1_limbs (ml mh w0 w1 w2 w3 w4 w5 : ℕ) :
    let t0 := ml * w0
    let t1 := ml * w1 + t0 / 2 ^ 32
    let t2 := ml * w2 + t1 / 2 ^ 32
    let t3 := ml * w3 + t2 / 2 ^ 32
    let t4 := ml * w4 + t3 / 2 ^ 32
    let t5 := ml * w5 + t4 / 2 ^ 32
    let u0 := mh * w0
    let u1 := mh * w1 + u0 / 2 ^ 32
    let u2 := mh * w2 + u1 / 2 ^ 32
    let u3 := mh * w3 + u2 / 2 ^ 32
    let u4 := mh * w4 + u3 / 2 ^ 32
    let c0 := t0 % 2 ^ 32
    let c1 := t1 % 2 ^ 32 + u0 % 2 ^ 32
    let c2 := t2 % 2 ^ 32 + u1 % 2 ^ 32 + c1 / 2 ^ 32
    let c3 := t3 % 2 ^ 32 + u2 % 2 ^ 32 + c2 / 2 ^ 32
    let c4 := t4 % 2 ^ 32 + u3 % 2 ^ 32 + c3 / 2 ^ 32
    let c5 := t5 % 2 ^ 32 + u4 % 2 ^ 32 + c4 / 2 ^ 32
    (c0 + c1 % 2 ^ 32 * 2 ^ 32 + c2 % 2 ^ 32 * 2 ^ 64 + c3 % 2 ^ 32 * 2 ^ 96 + c4 % 2 ^ 32 * 2 ^ 128 +
      c5 * 2 ^ 160) % 2 ^ 192 =
    (ml * w0 + ml * w1 * 2 ^ 32 + ml * w2 * 2 ^ 64 + ml * w3 * 2 ^ 96 + ml * w4 * 2 ^ 128 +
      ml * w5 * 2 ^ 160 + mh * w0 * 2 ^ 32 + mh * w1 * 2 ^ 64 + mh * w2 * 2 ^ 96 + mh * w3 * 2 ^ 128 +
      mh * w4 * 2 ^ 160) % 2 ^ 192 := by
  intros
  omega

private theorem mac_toNat {a b c : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a * b + (c >>> 32)).toNat = a.toNat * b.toNat + c.toNat / 2 ^ 32 := by
  have hc := c.isLt
  have : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mul_toNat' {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a * b).toNat = a.toNat * b.toNat := by
  have : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha hb
  rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)

private theorem lo32 (a : BitVec 64) : (a &&& 0xffffffff#64).toNat = a.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem col_toNat (a b c : BitVec 64) :
    ((a &&& 0xffffffff#64) + (b &&& 0xffffffff#64) + (c >>> 32)).toNat =
      a.toNat % 2 ^ 32 + b.toNat % 2 ^ 32 + c.toNat / 2 ^ 32 := by
  have hc := c.isLt
  have ha : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hb : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.toNat_add, BitVec.toNat_add, lo32, lo32, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat % 2 ^ 32 + b.toNat % 2 ^ 32 < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem d1_words (t0 c1 c2 c3 c4 c5 : ℕ) :
    (t0 % 2 ^ 32 + c1 % 2 ^ 32 * 2 ^ 32 + (c2 % 2 ^ 32 + c3 % 2 ^ 32 * 2 ^ 32) * 2 ^ 64 +
      (c4 % 2 ^ 32 + c5 * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 * 2 ^ 128) % 2 ^ 192 =
    (t0 % 2 ^ 32 + c1 % 2 ^ 32 * 2 ^ 32 + c2 % 2 ^ 32 * 2 ^ 64 + c3 % 2 ^ 32 * 2 ^ 96 +
      c4 % 2 ^ 32 * 2 ^ 128 + c5 * 2 ^ 160) % 2 ^ 192 := by
  omega

/-- The product, on natural numbers. -/
theorem d1Prod_spec (m w0 w1 w2 w3 w4 w5 : BitVec 64) (hm : m.toNat < 2 ^ 53)
    (h0 : w0.toNat < 2 ^ 32) (h1 : w1.toNat < 2 ^ 32) (h2 : w2.toNat < 2 ^ 32)
    (h3 : w3.toNat < 2 ^ 32) (h4 : w4.toNat < 2 ^ 32) (h5 : w5.toNat < 2 ^ 32) :
    ((d1Prod m w0 w1 w2 w3 w4 w5).1.toNat + (d1Prod m w0 w1 w2 w3 w4 w5).2.1.toNat * 2 ^ 64 +
      (d1Prod m w0 w1 w2 w3 w4 w5).2.2.toNat * 2 ^ 128) % 2 ^ 192 =
    m.toNat * (w0.toNat + w1.toNat * 2 ^ 32 + w2.toNat * 2 ^ 64 + w3.toNat * 2 ^ 96 +
      w4.toNat * 2 ^ 128 + w5.toNat * 2 ^ 160) % 2 ^ 192 := by
  have hmh : (m >>> 32).toNat = m.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hml : (m &&& 0xffffffff#64).toNat = m.toNat % 2 ^ 32 := lo32 m
  have bmh : m.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have bml : m.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hsplit : m.toNat = m.toNat % 2 ^ 32 + m.toNat / 2 ^ 32 * 2 ^ 32 := by omega
  generalize m.toNat / 2 ^ 32 = MH at hmh bmh hsplit
  generalize m.toNat % 2 ^ 32 = ML at hml bml hsplit
  unfold d1Prod
  simp only []
  generalize m >>> 32 = mh at hmh ⊢
  generalize m &&& 0xffffffff#64 = ml at hml ⊢
  rw [← hmh] at bmh; rw [← hml] at bml
  -- chain A
  have e0 := mul_toNat' bml h0
  generalize ml * w0 = t0 at e0 ⊢
  have e1 : (ml * w1 + (t0 >>> 32)).toNat = ml.toNat * w1.toNat + t0.toNat / 2 ^ 32 := mac_toNat bml h1
  generalize ml * w1 + (t0 >>> 32) = t1 at e1 ⊢
  have e2 : (ml * w2 + (t1 >>> 32)).toNat = ml.toNat * w2.toNat + t1.toNat / 2 ^ 32 := mac_toNat bml h2
  generalize ml * w2 + (t1 >>> 32) = t2 at e2 ⊢
  have e3 : (ml * w3 + (t2 >>> 32)).toNat = ml.toNat * w3.toNat + t2.toNat / 2 ^ 32 := mac_toNat bml h3
  generalize ml * w3 + (t2 >>> 32) = t3 at e3 ⊢
  have e4 : (ml * w4 + (t3 >>> 32)).toNat = ml.toNat * w4.toNat + t3.toNat / 2 ^ 32 := mac_toNat bml h4
  generalize ml * w4 + (t3 >>> 32) = t4 at e4 ⊢
  have e5 : (ml * w5 + (t4 >>> 32)).toNat = ml.toNat * w5.toNat + t4.toNat / 2 ^ 32 := mac_toNat bml h5
  generalize ml * w5 + (t4 >>> 32) = t5 at e5 ⊢
  -- chain B
  have f0 := mul_toNat' bmh h0
  generalize mh * w0 = u0 at f0 ⊢
  have f1 : (mh * w1 + (u0 >>> 32)).toNat = mh.toNat * w1.toNat + u0.toNat / 2 ^ 32 := mac_toNat bmh h1
  generalize mh * w1 + (u0 >>> 32) = u1 at f1 ⊢
  have f2 : (mh * w2 + (u1 >>> 32)).toNat = mh.toNat * w2.toNat + u1.toNat / 2 ^ 32 := mac_toNat bmh h2
  generalize mh * w2 + (u1 >>> 32) = u2 at f2 ⊢
  have f3 : (mh * w3 + (u2 >>> 32)).toNat = mh.toNat * w3.toNat + u2.toNat / 2 ^ 32 := mac_toNat bmh h3
  generalize mh * w3 + (u2 >>> 32) = u3 at f3 ⊢
  have f4 : (mh * w4 + (u3 >>> 32)).toNat = mh.toNat * w4.toNat + u3.toNat / 2 ^ 32 := mac_toNat bmh h4
  generalize mh * w4 + (u3 >>> 32) = u4 at f4 ⊢
  -- the columns
  have g1 : ((t1 &&& 0xffffffff#64) + (u0 &&& 0xffffffff#64)).toNat =
      t1.toNat % 2 ^ 32 + u0.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_add, lo32, lo32]; exact Nat.mod_eq_of_lt (by omega)
  generalize (t1 &&& 0xffffffff#64) + (u0 &&& 0xffffffff#64) = c1 at g1 ⊢
  have g2 := col_toNat t2 u1 c1
  generalize (t2 &&& 0xffffffff#64) + (u1 &&& 0xffffffff#64) + (c1 >>> 32) = c2 at g2 ⊢
  have g3 := col_toNat t3 u2 c2
  generalize (t3 &&& 0xffffffff#64) + (u2 &&& 0xffffffff#64) + (c2 >>> 32) = c3 at g3 ⊢
  have g4 := col_toNat t4 u3 c3
  generalize (t4 &&& 0xffffffff#64) + (u3 &&& 0xffffffff#64) + (c3 >>> 32) = c4 at g4 ⊢
  have g5 := col_toNat t5 u4 c4
  generalize (t5 &&& 0xffffffff#64) + (u4 &&& 0xffffffff#64) + (c4 >>> 32) = c5 at g5 ⊢
  -- the words
  have hP0 : ((t0 &&& 0xffffffff#64) + ((c1 &&& 0xffffffff#64) <<< 32)).toNat =
      t0.toNat % 2 ^ 32 + c1.toNat % 2 ^ 32 * 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, lo32, lo32, Nat.shiftLeft_eq]
    have := Nat.mod_lt t0.toNat (show 2 ^ 32 > 0 by norm_num)
    have := Nat.mod_lt c1.toNat (show 2 ^ 32 > 0 by norm_num)
    rw [Nat.mod_eq_of_lt (by omega : c1.toNat % 2 ^ 32 * 2 ^ 32 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hP1 : ((c2 &&& 0xffffffff#64) + ((c3 &&& 0xffffffff#64) <<< 32)).toNat =
      c2.toNat % 2 ^ 32 + c3.toNat % 2 ^ 32 * 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, lo32, lo32, Nat.shiftLeft_eq]
    have := Nat.mod_lt c2.toNat (show 2 ^ 32 > 0 by norm_num)
    have := Nat.mod_lt c3.toNat (show 2 ^ 32 > 0 by norm_num)
    rw [Nat.mod_eq_of_lt (by omega : c3.toNat % 2 ^ 32 * 2 ^ 32 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hP2 : ((c4 &&& 0xffffffff#64) + (c5 <<< 32)).toNat =
      (c4.toNat % 2 ^ 32 + c5.toNat * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, lo32, Nat.shiftLeft_eq]
  rw [hP0, hP1, hP2]
  have key := d1_limbs ML MH w0.toNat w1.toNat w2.toNat w3.toNat w4.toNat w5.toNat
  simp only [] at key
  rw [← hml, ← hmh] at hsplit
  rw [hml] at e0 e1 e2 e3 e4 e5; rw [hmh] at f0 f1 f2 f3 f4
  -- `m·W = (expanded) + mh·w5·2^192`
  have hexp : m.toNat * (w0.toNat + w1.toNat * 2 ^ 32 + w2.toNat * 2 ^ 64 + w3.toNat * 2 ^ 96 +
      w4.toNat * 2 ^ 128 + w5.toNat * 2 ^ 160) =
      (ML * w0.toNat + ML * w1.toNat * 2 ^ 32 + ML * w2.toNat * 2 ^ 64 + ML * w3.toNat * 2 ^ 96 +
        ML * w4.toNat * 2 ^ 128 + ML * w5.toNat * 2 ^ 160 + MH * w0.toNat * 2 ^ 32 +
        MH * w1.toNat * 2 ^ 64 + MH * w2.toNat * 2 ^ 96 + MH * w3.toNat * 2 ^ 128 +
        MH * w4.toNat * 2 ^ 160) + MH * w5.toNat * 2 ^ 192 := by
    rw [hsplit, hml, hmh]; ring
  rw [hexp, Nat.add_mul_mod_self_right]
  have hL := d1_words t0.toNat c1.toNat c2.toNat c3.toNat c4.toNat c5.toNat
  rw [hL, g5, g4, g3, g2, g1, e5, e4, e3, e2, e1, e0, f4, f3, f2, f1, f0]
  exact key

private theorem d1_chunks_nat (a b c : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let G2 := (c + 2 ^ 55) % 2 ^ 64
    let G := (c * 2 ^ 128 + b * 2 ^ 64 + a + 2 ^ 183) % 2 ^ 192
    G2 / 2 ^ 56 = G / 2 ^ 184 ∧ G2 * 2 ^ 8 % 2 ^ 64 / 2 ^ 11 = G % 2 ^ 184 / 2 ^ 131 ∧
      G2 % 8 * 2 ^ 49 + b / 2 ^ 15 = G % 2 ^ 184 / 2 ^ 79 % 2 ^ 52 ∧
      b % 2 ^ 15 * 2 ^ 37 + a / 2 ^ 27 = G % 2 ^ 184 / 2 ^ 27 % 2 ^ 52 := by
  intro G2 G
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The index and the chunks, on natural numbers: `G = F + 2^183 mod 2^192`. -/
theorem d1Chunks_spec (P0 P1 P2 : BitVec 64) :
    let G := (P2.toNat * 2 ^ 128 + P1.toNat * 2 ^ 64 + P0.toNat + 2 ^ 183) % 2 ^ 192
    (d1Chunks P0 P1 P2).1.toNat = G / 2 ^ 184 ∧
      (d1Chunks P0 P1 P2).2.1.toNat = G % 2 ^ 184 / 2 ^ 131 ∧
      (d1Chunks P0 P1 P2).2.2.1.toNat = G % 2 ^ 184 / 2 ^ 79 % 2 ^ 52 ∧
      (d1Chunks P0 P1 P2).2.2.2.toNat = G % 2 ^ 184 / 2 ^ 27 % 2 ^ 52 := by
  intro G
  obtain ⟨k1, k2, k3, k4⟩ := d1_chunks_nat P0.toNat P1.toNat P2.toNat P0.isLt P1.isLt
  have hG2 : (P2 + 0x80000000000000#64).toNat = (P2.toNat + 2 ^ 55) % 2 ^ 64 := by
    rw [BitVec.toNat_add]; rfl
  unfold d1Chunks
  simp only []
  generalize P2 + 0x80000000000000#64 = G2 at hG2 ⊢
  have hG2l := G2.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hG2, k1]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, hG2, k2]
  · rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (7#64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hG2, ← k3]
    have := Nat.mod_lt ((P2.toNat + 2 ^ 55) % 2 ^ 64) (show 2 ^ 3 > 0 by norm_num)
    have := P1.isLt
    rw [Nat.mod_eq_of_lt (by omega : (P2.toNat + 2 ^ 55) % 2 ^ 64 % 2 ^ 3 * 2 ^ 49 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x7fff#64).toNat = 2 ^ 15 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, ← k4]
    have := Nat.mod_lt P1.toNat (show 2 ^ 15 > 0 by norm_num)
    have := P0.isLt
    rw [Nat.mod_eq_of_lt (by omega : P1.toNat % 2 ^ 15 * 2 ^ 37 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)

private theorem d1_addmod {X Y : ℕ} (h : X % 2 ^ 192 = Y % 2 ^ 192) :
    (X + 2 ^ 183) % 2 ^ 192 = (Y + 2 ^ 183) % 2 ^ 192 := by
  omega

/-- **The integer part.** For `997 ≤ e ≤ 2046`, with `m` the significand and `G = m·W_e + 2^183
mod 2^192`: the index and the chunks. -/
theorem d1PH_int (ax : BitVec 64) (he1 : 997 ≤ ax.toNat / 2 ^ 52) (he2 : ax.toNat / 2 ^ 52 ≤ 2046) :
    let G := ((ax.toNat % 2 ^ 52 + 2 ^ 52) * (d1Bn / 2 ^ (2046 - ax.toNat / 2 ^ 52) % 2 ^ 192) +
      2 ^ 183) % 2 ^ 192
    (d1PHI ax).1.toNat = G / 2 ^ 184 ∧ (d1PHI ax).2.1.toNat = G % 2 ^ 184 / 2 ^ 131 ∧
      (d1PHI ax).2.2.1.toNat = G % 2 ^ 184 / 2 ^ 79 % 2 ^ 52 ∧
      (d1PHI ax).2.2.2.toNat = G % 2 ^ 184 / 2 ^ 27 % 2 ^ 52 := by
  intro G
  have hax := ax.isLt
  -- the shift
  have hsft : 2046#64 - (ax >>> 52) = BitVec.ofNat 64 (2046 - ax.toNat / 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  -- the window
  have hw := d1WinOK_of (s := 2046 - ax.toNat / 2 ^ 52) (by omega)
  simp only [d1WinOK, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, hsum⟩ := hw
  -- the significand
  have hm : ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat = ax.toNat % 2 ^ 52 + 2 ^ 52 := by
    rw [BitVec.toNat_add, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl]
    have := Nat.mod_lt ax.toNat (show 2 ^ 52 > 0 by norm_num)
    exact Nat.mod_eq_of_lt (by omega)
  unfold d1PHI
  simp only []
  rw [hsft]
  generalize d1Win (BitVec.ofNat 64 (2046 - ax.toNat / 2 ^ 52)) = w at b0 b1 b2 b3 b4 b5 hsum ⊢
  have hP := d1Prod_spec ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) w.1 w.2.1 w.2.2.1
    w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 (by rw [hm]; omega) b0 b1 b2 b3 b4 b5
  rw [hm, hsum] at hP
  generalize d1Prod ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) w.1 w.2.1 w.2.2.1
    w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 = P at hP ⊢
  have hG := d1_addmod hP
  obtain ⟨k1, k2, k3, k4⟩ := d1Chunks_spec P.1 P.2.1 P.2.2
  have e : (P.2.2.toNat * 2 ^ 128 + P.2.1.toNat * 2 ^ 64 + P.1.toNat + 2 ^ 183) % 2 ^ 192 = G := by
    simp only [G]; rw [← hG]; ring_nf
  rw [e] at k1 k2 k3 k4
  exact ⟨k1, k2, k3, k4⟩

end Mathri.Sin
