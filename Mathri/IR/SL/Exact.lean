/-
The bounds of `Mathri.IR.SL.Bound` under exact operations: sums, products and quotients of reals.
-/
module

public import Mathri.IR.SL.Bound

@[expose] public section

namespace Mathri.IR.SL

open Mathri.F64

theorem up_spec (n k : Nat) : (n : ℝ) ≤ up n k * 2 ^ k := by
  have h : n ≤ up n k * 2 ^ k := by
    unfold up
    rw [Nat.shiftRight_eq_div_pow]
    have h1 := Nat.div_add_mod (n + (2 ^ k - 1)) (2 ^ k)
    have h2 := Nat.mod_lt (n + (2 ^ k - 1)) (Nat.two_pow_pos k)
    rw [mul_comm] at h1
    generalize (n + (2 ^ k - 1)) / 2 ^ k * 2 ^ k = q at h1 ⊢
    omega
  exact_mod_cast h

theorem dn_spec (n k : Nat) : ((n >>> k : ℕ) : ℝ) * 2 ^ k ≤ n := by
  rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_le_self n (2 ^ k)

theorem div_le (n d : Nat) : ((n / d : ℕ) : ℝ) * d ≤ n := by
  exact_mod_cast Nat.div_mul_le_self n d

theorem le_div (n : Nat) {d : Nat} (hd : 0 < d) : (n : ℝ) ≤ ((n / d + 1 : ℕ) : ℝ) * d := by
  have := (Nat.lt_div_mul_add (a := n) hd).le
  have h : n ≤ (n / d + 1) * d := by rw [Nat.add_mul, one_mul]; exact this
  exact_mod_cast h

theorem sub_mul_le {x y : Nat} {r v : ℝ} (h : x * r - y * r ≤ v) (hv : 0 ≤ v) :
    ((x - y : ℕ) : ℝ) * r ≤ v := by
  rcases le_total y x with hxy | hxy
  · rw [Nat.cast_sub hxy, sub_mul]; exact h
  · rw [Nat.sub_eq_zero_of_le hxy]; simpa using hv

theorem zero_iff (a : AV) : a.zero = true ↔ a.m = 0 ∧ a.e = 0 := by
  simp [AV.zero]


variable {c : Cfg} {ρ : ℝ} {a b r : AV} {z w Z W : ℝ}

/-- The size of the value. -/
theorem AV.Holds.val_le (h : a.Holds ρ z Z) : |z| * S ≤ (a.m + a.e) * ρ ^ a.p := by
  have h1 : |z| ≤ |z - Z| + |Z| := by simpa using abs_add_le (z - Z) Z
  have h2 := mul_le_mul_of_nonneg_right h1 S_pos.le
  linarith only [h2, h.m, h.e]

theorem AV.Holds.le_val (h : a.Holds ρ z Z) : (a.l - a.e) * ρ ^ a.p ≤ |z| * S := by
  have h1 : |Z| ≤ |z - Z| + |z| := by
    have := abs_add_le (Z - z) z
    rwa [sub_add_cancel, abs_sub_comm] at this
  have h2 := mul_le_mul_of_nonneg_right h1 S_pos.le
  linarith only [h2, h.l, h.e]

theorem AV.Holds.of_zero (h : a.Holds ρ z Z) (h0 : a.zero = true) : z = 0 ∧ Z = 0 := by
  obtain ⟨hm, he⟩ := (zero_iff a).1 h0
  have h1 := h.m
  have h2 := h.val_le
  rw [hm] at h1 h2
  rw [he] at h2
  have hS := S_pos
  constructor
  · by_contra hz
    have := mul_pos (abs_pos.2 hz) hS
    norm_num at h2; linarith only [this, h2]
  · by_contra hz
    have := mul_pos (abs_pos.2 hz) hS
    norm_num at h1; linarith only [this, h1]

theorem AV.Holds.neg (h : a.Holds ρ z Z) : a.Holds ρ (-z) (-Z) := by
  refine ⟨by rw [abs_neg]; exact h.m, by rw [abs_neg]; exact h.l, ?_, fun hg => ?_⟩
  · rw [show -z - -Z = -(z - Z) by ring, abs_neg]; exact h.e
  · obtain ⟨k, hk⟩ := h.g hg
    exact ⟨-k, by rw [neg_mul, hk]; push_cast; rfl⟩

private theorem lower_le (ok : c.Ok ρ) (n : Nat) {p q : Nat} (hq : q ≤ p) :
    (n : ℝ) * ρ ^ p ≤ up (n * c.R ^ (p - q)) (256 * (p - q)) * ρ ^ q := by
  have hS := S_pos
  have h1 := up_spec (n * c.R ^ (p - q)) (256 * (p - q))
  rw [pow_mul, ← S_eq] at h1
  push_cast at h1
  have h2 : (ρ * S) ^ (p - q) ≤ (c.R : ℝ) ^ (p - q) :=
    pow_le_pow_left₀ (mul_nonneg ok.nonneg hS.le) ok.le _
  rw [mul_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
  have h4 : (n : ℝ) * ρ ^ (p - q) ≤ up (n * c.R ^ (p - q)) (256 * (p - q)) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hS (p - q))
    rw [mul_assoc]; exact h3.trans h1
  calc (n : ℝ) * ρ ^ p = n * ρ ^ (p - q) * ρ ^ q := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (pow_nonneg ok.nonneg _)

theorem lower_holds (ok : c.Ok ρ) {q : Nat} (hq : a.zero = true ∨ q ≤ a.p)
    (h : a.Holds ρ z Z) : (a.lower c q).Holds ρ z Z := by
  unfold AV.lower
  split_ifs with hp
  · exact h
  rcases hq with h0 | hq
  · obtain ⟨rfl, rfl⟩ := h.of_zero h0
    have hr := pow_nonneg ok.nonneg q
    refine ⟨?_, by simp, ?_, h.g⟩
    · rw [abs_zero, zero_mul]; exact mul_nonneg (Nat.cast_nonneg _) hr
    · rw [sub_zero, abs_zero, zero_mul]; exact mul_nonneg (Nat.cast_nonneg _) hr
  · refine ⟨h.m.trans (lower_le ok a.m hq), ?_, h.e.trans (lower_le ok a.e hq), h.g⟩
    rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) S_pos.le

theorem com_left (a b : AV) : a.zero = true ∨ a.com b ≤ a.p := by
  unfold AV.com; split_ifs with h1 h2
  · exact .inl h1
  · exact .inr le_rfl
  · exact .inr (min_le_left _ _)

theorem com_right (a b : AV) : b.zero = true ∨ a.com b ≤ b.p := by
  unfold AV.com; split_ifs with h1 h2
  · exact .inr le_rfl
  · exact .inl h2
  · exact .inr (min_le_right _ _)

theorem lower_p (a : AV) (q : Nat) : (a.lower c q).p = q := by
  unfold AV.lower; split_ifs with h
  · exact h
  · rfl

theorem lower_g (a : AV) (q : Nat) : (a.lower c q).g = a.g := by
  unfold AV.lower; split_ifs <;> rfl

theorem addX_holds (ok : c.Ok ρ) (ha : a.Holds ρ z Z) (hb : b.Holds ρ w W) :
    (a.addX c b).Holds ρ (z + w) (Z + W) := by
  have h1 := lower_holds ok (com_left a b) ha
  have h2 := lower_holds ok (com_right a b) hb
  have hS := S_pos
  obtain ⟨m1, l1, e1, -⟩ := h1
  obtain ⟨m2, l2, e2, -⟩ := h2
  rw [lower_p] at m1 l1 e1 m2 l2 e2
  have t0 := mul_le_mul_of_nonneg_right (abs_add_le Z W) hS.le
  have t1 : |Z| * S ≤ |Z + W| * S + |W| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    have := abs_add_le (Z + W) (-W)
    rwa [abs_neg, add_neg_cancel_right] at this
  have t2 : |W| * S ≤ |Z + W| * S + |Z| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    have := abs_add_le (Z + W) (-Z)
    rwa [abs_neg, show Z + W + -Z = W by ring] at this
  have t3 := mul_le_mul_of_nonneg_right (abs_add_le (z - Z) (w - W)) hS.le
  have n0 : 0 ≤ |Z + W| * S := mul_nonneg (abs_nonneg _) hS.le
  refine ⟨?_, ?_, ?_, fun hg => ?_⟩
  · simp only [AV.addX]; push_cast; linarith only [t0, m1, m2]
  · simp only [AV.addX]
    rcases max_choice ((a.lower c (a.com b)).l - (b.lower c (a.com b)).m)
      ((b.lower c (a.com b)).l - (a.lower c (a.com b)).m) with h | h <;> rw [h]
    · exact sub_mul_le (by linarith only [t1, l1, m2]) n0
    · exact sub_mul_le (by linarith only [t2, l2, m1]) n0
  · simp only [AV.addX]; push_cast
    rw [show z + w - (Z + W) = z - Z + (w - W) by ring]; linarith only [t3, e1, e2]
  · simp only [AV.addX] at hg ⊢
    obtain ⟨i, hi⟩ := ha.g (lt_of_le_of_lt (le_max_left _ _) hg)
    obtain ⟨j, hj⟩ := hb.g (lt_of_le_of_lt (le_max_right _ _) hg)
    refine ⟨i * 2 ^ (max a.g b.g - a.g) + j * 2 ^ (max a.g b.g - b.g), ?_⟩
    push_cast
    rw [← hi, ← hj, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
      Nat.add_sub_cancel' (le_max_left _ _), Nat.add_sub_cancel' (le_max_right _ _), add_mul]

theorem mulX_holds (ok : c.Ok ρ) (ha : a.Holds ρ z Z) (hb : b.Holds ρ w W) :
    (a.mulX b).Holds ρ (z * w) (Z * W) := by
  have hS := S_pos
  have ra := pow_nonneg ok.nonneg a.p
  have rb := pow_nonneg ok.nonneg b.p
  have hw := hb.val_le
  have hrr : 0 ≤ ρ ^ a.p * ρ ^ b.p := mul_nonneg ra rb
  have n1 : 0 ≤ |W| * S := mul_nonneg (abs_nonneg _) hS.le
  have n2 : 0 ≤ |w| * S := mul_nonneg (abs_nonneg _) hS.le
  have n3 : 0 ≤ |w - W| * S := mul_nonneg (abs_nonneg _) hS.le
  refine ⟨?_, ?_, ?_, fun hg => ?_⟩
  · simp only [AV.mulX]
    refine le_of_mul_le_mul_right ?_ hS
    have u := mul_le_mul_of_nonneg_right (up_spec (a.m * b.m) 256) hrr
    have t := mul_le_mul ha.m hb.m n1 (mul_nonneg (Nat.cast_nonneg _) ra)
    rw [← S_eq] at u; push_cast at u
    rw [abs_mul, pow_add]; linarith only [u, t]
  · simp only [AV.mulX]
    refine le_of_mul_le_mul_right ?_ hS
    have u := mul_le_mul_of_nonneg_right (dn_spec (a.l * b.l) 256) hrr
    have t := mul_le_mul ha.l hb.l (mul_nonneg (Nat.cast_nonneg _) rb)
      (mul_nonneg (abs_nonneg Z) hS.le)
    rw [← S_eq] at u; push_cast at u
    rw [abs_mul, pow_add]; linarith only [u, t]
  · simp only [AV.mulX]
    refine le_of_mul_le_mul_right ?_ hS
    have u := mul_le_mul_of_nonneg_right (up_spec (a.e * (b.m + b.e) + a.m * b.e) 256) hrr
    have t1 := mul_le_mul ha.e hw n2 (mul_nonneg (Nat.cast_nonneg _) ra)
    have t2 := mul_le_mul ha.m hb.e n3 (mul_nonneg (Nat.cast_nonneg _) ra)
    rw [← S_eq] at u; push_cast at u
    have t3 : |z * w - Z * W| ≤ |z - Z| * |w| + |Z| * |w - W| := by
      rw [← abs_mul, ← abs_mul, show z * w - Z * W = (z - Z) * w + Z * (w - W) by ring]
      exact abs_add_le _ _
    have t4 := mul_le_mul_of_nonneg_right t3 (mul_nonneg hS.le hS.le)
    rw [pow_add]; linarith only [u, t1, t2, t4]
  · simp only [AV.mulX] at hg ⊢
    obtain ⟨i, hi⟩ := ha.g (by omega)
    obtain ⟨j, hj⟩ := hb.g (by omega)
    exact ⟨i * j, by push_cast; rw [← hi, ← hj, pow_add]; ring⟩

theorem divX_holds (ok : c.Ok ρ) (ha : a.Holds ρ z Z) (hb : b.Holds ρ w W)
    (h : a.divX b = some r) : w ≠ 0 ∧ r.Holds ρ (z / w) (Z / W) := by
  unfold AV.divX at h
  split_ifs at h with hc
  obtain ⟨hp, hlt⟩ := hc
  obtain rfl := Option.some.inj h
  have hS := S_pos
  have ra := pow_nonneg ok.nonneg a.p
  have hl := hb.l
  have hm := hb.m
  have he := hb.e
  have hw := hb.le_val
  rw [hp, pow_zero, mul_one] at hl hm he hw
  have hlt' : (b.e : ℝ) < b.l := by exact_mod_cast hlt
  have hbl : (0 : ℝ) < b.l := lt_of_le_of_lt (Nat.cast_nonneg _) hlt'
  have hWp : 0 < |W| := pos_of_mul_pos_left (hbl.trans_le hl) hS.le
  have hwp : 0 < |w| := pos_of_mul_pos_left ((sub_pos.2 hlt').trans_le hw) hS.le
  have hW0 := abs_pos.1 hWp
  have hw0 := abs_pos.1 hwp
  have sh : ∀ n : ℕ, ((n <<< 256 : ℕ) : ℝ) = n * S := fun n => by
    rw [Nat.shiftLeft_eq, S_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have nZ : 0 ≤ |Z| * S := mul_nonneg (abs_nonneg _) hS.le
  refine ⟨hw0, ?_, ?_, ?_, fun hg => absurd hg (lt_irrefl _)⟩
  · have u := le_div (a.m <<< 256) (d := b.l) (by exact_mod_cast hbl)
    rw [sh] at u
    rw [abs_div, div_mul_eq_mul_div, div_le_iff₀ hWp]
    refine le_of_mul_le_mul_right ?_ hS
    set q : ℝ := ((a.m <<< 256 / b.l + 1 : ℕ) : ℝ)
    have q0 : 0 ≤ q * ρ ^ a.p := mul_nonneg (Nat.cast_nonneg _) ra
    calc |Z| * S * S ≤ a.m * ρ ^ a.p * S := mul_le_mul_of_nonneg_right ha.m hS.le
      _ = a.m * S * ρ ^ a.p := by ring
      _ ≤ q * b.l * ρ ^ a.p := mul_le_mul_of_nonneg_right u ra
      _ = q * ρ ^ a.p * b.l := by ring
      _ ≤ q * ρ ^ a.p * (|W| * S) := mul_le_mul_of_nonneg_left hl q0
      _ = _ := by ring
  · have u := div_le (a.l <<< 256) (b.m + 1)
    rw [sh] at u
    rw [abs_div, div_mul_eq_mul_div, le_div_iff₀ hWp]
    refine le_of_mul_le_mul_right ?_ hS
    dsimp only
    set q : ℝ := ((a.l <<< 256 / (b.m + 1) : ℕ) : ℝ)
    have q0 : 0 ≤ q * ρ ^ a.p := mul_nonneg (Nat.cast_nonneg _) ra
    calc q * ρ ^ a.p * |W| * S = q * ρ ^ a.p * (|W| * S) := by ring
      _ ≤ q * ρ ^ a.p * ((b.m + 1 : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ q0
        push_cast; linarith only [hm]
      _ = q * ((b.m + 1 : ℕ) : ℝ) * ρ ^ a.p := by ring
      _ ≤ a.l * S * ρ ^ a.p := mul_le_mul_of_nonneg_right u ra
      _ = a.l * ρ ^ a.p * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha.l hS.le
  · have hD : 0 < b.l * (b.l - b.e) := Nat.mul_pos (by exact_mod_cast hbl) (Nat.sub_pos_of_lt hlt)
    have u := le_div ((a.e * b.l + a.m * b.e) <<< 256) hD
    rw [sh] at u
    dsimp only
    set q : ℝ := (((a.e * b.l + a.m * b.e) <<< 256 / (b.l * (b.l - b.e)) + 1 : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_sub hlt.le] at u
    push_cast at u
    have q0 : 0 ≤ q * ρ ^ a.p := mul_nonneg (Nat.cast_nonneg _) ra
    have t : |z / w - Z / W| = |(z - Z) * W + Z * (W - w)| / (|w| * |W|) := by
      rw [← abs_mul, ← abs_div]; congr 1; field_simp; ring
    rw [t, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hwp hWp)]
    have t1 : |(z - Z) * W + Z * (W - w)| ≤ |z - Z| * |W| + |Z| * |w - W| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_sub_comm W w]
    -- with `x = |W|·S ≥ b.l` and `y = |w|·S ≥ b.l - b.e`
    set x := |W| * S with hx
    set y := |w| * S with hy
    have x0 : 0 < x := mul_pos hWp hS
    have k1 : |z - Z| * S * x ≤ a.e * ρ ^ a.p * x := mul_le_mul_of_nonneg_right ha.e x0.le
    have k2 : |Z| * S * (|w - W| * S) ≤ a.m * ρ ^ a.p * b.e :=
      mul_le_mul ha.m he (mul_nonneg (abs_nonneg _) hS.le) (mul_nonneg (Nat.cast_nonneg _) ra)
    -- `(ae·x + am·be)·S ≤ q·x·(bl - be)`
    have k3 : (a.e * x + a.m * b.e) * S ≤ q * (x * (b.l - b.e)) := by
      have c0 : (0 : ℝ) ≤ a.m * b.e * S :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hS.le
      refine le_of_mul_le_mul_right ?_ hbl
      have v := mul_le_mul_of_nonneg_right u x0.le
      have v2 := mul_le_mul_of_nonneg_left hl c0
      linarith only [v, v2]
    have k4 := mul_le_mul_of_nonneg_right k3 ra
    have k5 : q * ρ ^ a.p * x * (b.l - b.e) ≤ q * ρ ^ a.p * x * y :=
      mul_le_mul_of_nonneg_left hw (mul_nonneg q0 x0.le)
    refine le_of_mul_le_mul_right ?_ (mul_pos hS hS)
    have t2 := mul_le_mul_of_nonneg_right t1 (mul_nonneg hS.le (mul_nonneg hS.le hS.le))
    have k6 := mul_le_mul_of_nonneg_right k1 hS.le
    have k7 := mul_le_mul_of_nonneg_right k2 hS.le
    rw [hx, hy] at *
    linarith only [t2, k6, k7, k4, k5]

end Mathri.IR.SL
