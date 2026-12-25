/-
The middle path of the lgamma fast model (`lgFastMid`, `-17.5 < x < 8.5` off the zero cells):
`log Γ(1 + t)` from its cell, plus or minus `lnDD` of the chain of factors, `lgFastMid_spec`.
-/
module

public import Mathri.Lgamma.F64.CR.FastPCell
import Mathri.Lgamma.F64.CR.FastPHalf
import Mathri.Lgamma.F64.CR.FastLn
import Mathri.Lgamma.F64.Chain
import Mathri.Tgamma.F64.Red
import Mathri.Tgamma.F64.CR.FastSlots
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Tgamma (DDR ddChain sub_rint_exact)
open Finset (range Ico mem_range mem_Ico prod_range_mul_prod_Ico prod_nonneg prod_pos
  sum_range_succ sum_range_reflect sum_congr prod_range_succ prod_le_prod₀)

set_option exponentiation.threshold 2000

private theorem fw0' : Fin64 (fw 0) ∧ val (fw 0) = 0 := by
  have := val_sub_word (n := 0) (by norm_num)
  exact ⟨this.1, by rw [fw, this.2]; simp⟩

private theorem one_val : Fin64 (fw 0x3ff0000000000000) ∧ val (fw 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [fw, this.2]; norm_num⟩

private theorem two52 : Fin64 (fw 0x4330000000000000) ∧ val (fw 0x4330000000000000) = 2 ^ 52 := by
  have := of_decodes (w := 0x4330000000000000) (q := 2 ^ 52) (by decide +kernel)
  exact ⟨this.1, by rw [fw, this.2]; norm_num⟩

private theorem ofSmall_val {j : ℕ} (hj : j < 2 ^ 20) :
    Fin64 (ofSmall j) ∧ val (ofSmall j) = j := by
  have h := val_ofNatBits_normal false 1075 j (by norm_num) (by norm_num)
    (lt_of_lt_of_le hj (by norm_num))
  have e : (if false = true then 2 ^ 63 else 0) + 1075 * 2 ^ 52 + j = 0x4330000000000000 + j := by
    norm_num
  rw [e] at h
  obtain ⟨f, v⟩ := h
  have v' : val (fw (0x4330000000000000 + j)) = 2 ^ 52 + (j : ℝ) := by
    change val (fw (0x4330000000000000 + j)) = _ at v
    rw [v]; push_cast; norm_num
  obtain ⟨f52, v52⟩ := two52
  have hjr : (j : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hj.le
  have ed : val (fw (0x4330000000000000 + j)) - val (fw 0x4330000000000000) = (j : ℝ) := by
    rw [v', v52]; ring
  have fd : Fin64 (fw (0x4330000000000000 + j) - fw 0x4330000000000000) :=
    sub_fin f f52 (by
      rw [ed, abs_of_nonneg (Nat.cast_nonneg _)]
      have n : (2 : ℝ) ^ 20 ≤ 2 ^ (1023 : ℤ) := by norm_num
      exact hjr.trans n)
  refine ⟨fd, ?_⟩
  unfold ofSmall
  rw [sub_val fd, ed]
  exact roundAt_of_onGrid (by
    have := onGrid_int (j : ℤ) (by rw [abs_of_nonneg (by positivity)]; omega)
    simpa using this)

/-- `x - J` is exact when it is no larger than `|x| ≥ 1`. -/
private theorem sub_int_grid_le {x : ℝ} (hx : OnGrid x) {J : ℤ} (h1 : 1 ≤ |x|) (h2 : |x| ≤ 2 ^ 20)
    (h : |x - J| ≤ |x|) : OnGrid (x - J) := by
  set E := Nat.log 2 ⌊|x|⌋₊ with hE
  have hfl : ⌊|x|⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊|x|⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  have lo : (2 : ℝ) ^ E ≤ |x| := by
    have a : 2 ^ E ≤ ⌊|x|⌋₊ := Nat.pow_log_le_self 2 hfl
    have b : ((2 ^ E : ℕ) : ℝ) ≤ (⌊|x|⌋₊ : ℝ) := by exact_mod_cast a
    push_cast at b
    exact b.trans (Nat.floor_le (abs_nonneg _))
  have hi : |x| < 2 ^ (E + 1) := by
    have a : ⌊|x|⌋₊ < 2 ^ (E + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have b : ((⌊|x|⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (E + 1) : ℕ) : ℝ) := by exact_mod_cast a
    push_cast at b
    exact lt_of_lt_of_le (Nat.lt_floor_add_one _) b
  have hE20 : E ≤ 20 := by
    have : (2 : ℝ) ^ E ≤ 2 ^ 20 := lo.trans h2
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  obtain ⟨n, hn⟩ := exists_int_of_le hx (E : ℤ) (by rwa [zpow_natCast])
  have p0 : (0 : ℝ) < 2 ^ ((E : ℤ) - 52) := two_zpow_pos _
  have eJ : (J : ℝ) = (J * 2 ^ (52 - E) : ℤ) * 2 ^ ((E : ℤ) - 52) := by
    push_cast
    have : (2 : ℝ) ^ (52 - E) * 2 ^ ((E : ℤ) - 52) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      rw [show ((52 - E : ℕ) : ℤ) + ((E : ℤ) - 52) = 0 by omega, zpow_zero]
    linear_combination (-(J : ℝ)) * this
  have ed : x - J = ((n - J * 2 ^ (52 - E) : ℤ) : ℝ) * 2 ^ ((E : ℤ) - 52) := by
    conv_lhs => rw [hn, eJ]
    push_cast; ring
  have hb : |n - J * 2 ^ (52 - E)| ≤ 2 ^ 53 := by
    have a : |((n - J * 2 ^ (52 - E) : ℤ) : ℝ)| * 2 ^ ((E : ℤ) - 52) ≤ 2 ^ (E + 1) := by
      have : |((n - J * 2 ^ (52 - E) : ℤ) : ℝ)| * 2 ^ ((E : ℤ) - 52) = |x - J| := by
        rw [ed, abs_mul, abs_of_pos p0]
      rw [this]; exact h.trans hi.le
    have e2 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ ((E : ℤ) - 52) := by
      rw [← zpow_natCast, ← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ two_ne_zero]
      congr 1; omega
    rw [e2] at a
    have b := le_of_mul_le_mul_right a p0
    rw [← Int.cast_abs] at b
    exact_mod_cast b
  rw [ed]
  exact onGrid_of_int_le _ _ hb (by omega)

/-- The chain's prefix products, factors in `[1/2, 18 - j]`. -/
private theorem prod_bd (f : ℕ → ℝ) : ∀ n : ℕ, n ≤ 17 → (∀ j < n, 1 / 2 ≤ f j ∧ f j ≤ 18 - j) →
    (1 / 2) ^ n ≤ ∏ j ∈ range n, f j ∧ ∏ j ∈ range n, f j ≤ ∏ j ∈ range n, (18 - (j : ℝ)) := by
  intro n hn h
  have h18 : ∀ j ∈ range n, (0 : ℝ) ≤ f j := fun j hj =>
    le_trans (by norm_num) (h j (mem_range.1 hj)).1
  refine ⟨?_, prod_le_prod₀ h18 fun j hj => (h j (mem_range.1 hj)).2⟩
  have := prod_le_prod₀ (s := range n) (f := fun _ => (1 / 2 : ℝ)) (g := f)
    (fun _ _ => by norm_num) fun j hj => (h j (mem_range.1 hj)).1
  simpa using this

private theorem prod18 {n : ℕ} (hn : n ≤ 17) : ∏ j ∈ range n, (18 - (j : ℝ)) ≤ 2 ^ 53 := by
  have h1 : ∀ j : ℕ, j < 17 → (1 : ℝ) ≤ 18 - j := fun j hj => by
    have : (j : ℝ) ≤ 17 := by exact_mod_cast (by omega : j ≤ 17)
    linarith only [this]
  have : ∏ j ∈ range n, (18 - (j : ℝ)) ≤ ∏ j ∈ range 17, (18 - (j : ℝ)) := by
    rw [← prod_range_mul_prod_Ico _ hn]
    refine le_mul_of_one_le_right (prod_nonneg fun j hj => ?_) ?_
    · exact le_trans zero_le_one (h1 j (lt_of_lt_of_le (mem_range.1 hj) hn))
    · have := prod_le_prod₀ (s := Ico n 17) (f := fun _ => (1 : ℝ))
        (g := fun j : ℕ => 18 - (j : ℝ)) (fun _ _ => zero_le_one)
        fun j hj => h1 j (mem_Ico.1 hj).2
      simpa using this
  refine this.trans ?_
  norm_num [prod_range_succ]

/-- **The chain and its logarithm**: from `h₀` (with `l₀ = 0`) times the factors `fs`. -/
private theorem chain_ln (nf : Bool) {h0 : Binary64} (fh : Fin64 h0) (fs : List Binary64)
    {a : ℕ → ℝ} (hlen : fs.length ≤ 17) (hf : ∀ f ∈ fs, Fin64 f)
    (hv : fs.map val = (List.range fs.length).map a)
    (ha : ∀ j < fs.length, 1 / 2 ≤ a j ∧ a j ≤ 18 - j)
    (h0lo : 1 / 2 ^ 57 ≤ val h0)
    (hbig : ∀ i ≤ fs.length, val h0 * ∏ j ∈ range i, a j ≤ 2 ^ 58) :
    let P := ddChain nf (h0, fw 0) fs
    let s := f2s P.1 P.2
    let L := lnDD nf s
    Fin64 L.1 ∧ Fin64 L.2 ∧
      |val L.1 + val L.2 - Real.log (val h0 * ∏ j ∈ range fs.length, a j)| ≤
        1 / 2 ^ 78 + 1 / 2 ^ 86 ∧ |val L.1| ≤ 60 ∧ |val L.2| ≤ 60 / 2 ^ 50 := by
  intro P s L
  obtain ⟨fz, vz⟩ := fw0'
  have h00 : 0 < val h0 := lt_of_lt_of_le (by positivity) h0lo
  set n := fs.length with hn
  have take : ∀ i ≤ n, ((fs.take i).map val).prod = ∏ j ∈ range i, a j := by
    intro i hi
    have hmin : min i n = i := min_eq_left hi
    rw [List.map_take, hv, ← List.map_take, List.take_range, hmin,
      ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  have hpos : ∀ i ≤ n, (1 / 2 : ℝ) ^ i ≤ ∏ j ∈ range i, a j := fun i hi =>
    (prod_bd a i (le_trans hi hlen) fun j hj => ha j (lt_of_lt_of_le hj hi)).1
  have hfs : ∀ f ∈ fs, Fin64 f ∧ 1 / 2 ^ 400 ≤ |val f| ∧ |val f| ≤ 2 ^ 5 := by
    intro f hm
    refine ⟨hf f hm, ?_⟩
    have : val f ∈ fs.map val := List.mem_map_of_mem hm
    rw [hv] at this
    obtain ⟨j, hj, e⟩ := List.mem_map.1 this
    obtain ⟨a1, a2⟩ := ha j (List.mem_range.1 hj)
    have j0 := Nat.cast_nonneg (α := ℝ) j
    have v0 : (0 : ℝ) ≤ val f := by rw [← e]; exact le_trans (by norm_num) a1
    rw [abs_of_nonneg v0, ← e]
    have c : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact le_of_eq_of_le (pow_one (2 : ℝ)).symm
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 400))
    exact ⟨c.trans a1, a2.trans (by
      have : (18 : ℝ) ≤ 2 ^ 5 := by norm_num
      linarith only [this, j0])⟩
  have dd0 : DDR h0 (fw 0) (val h0) 0 0 := by
    refine ⟨fh, fz, ?_, ?_⟩
    · rw [vz, add_zero, sub_self, abs_zero, zero_mul]
    · rw [vz, abs_zero, zero_mul]
  have hnr : (n : ℝ) ≤ 17 := by exact_mod_cast hlen
  have c := ddChain_spec' nf fs dd0 hfs le_rfl le_rfl (by
      have := div_le_div_of_nonneg_right hnr (show (0 : ℝ) ≤ 2 ^ 93 by positivity)
      have k : (17 : ℝ) / 2 ^ 93 ≤ 1 / 2 ^ 50 := by norm_num
      rw [zero_add]; exact this.trans k) (by
      have := div_le_div_of_nonneg_right hnr (show (0 : ℝ) ≤ 2 ^ 51 by positivity)
      have k : (17 : ℝ) / 2 ^ 51 ≤ 1 / 2 ^ 46 := by norm_num
      rw [zero_add]; exact this.trans k) (fun i hi => by
      rw [take i hi]
      have p := hpos i hi
      have q : (1 / 2 : ℝ) ^ 17 ≤ (1 / 2) ^ i :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans hi hlen)
      have r := mul_le_mul h0lo (q.trans p) (by positivity) h00.le
      have k : (1 : ℝ) / 2 ^ 98 ≤ 1 / 2 ^ 57 * (1 / 2) ^ 17 := by norm_num
      have pp : (0 : ℝ) ≤ ∏ j ∈ range i, a j := le_trans (by positivity) p
      rw [abs_of_nonneg (mul_nonneg h00.le pp)]
      exact ⟨k.trans r, hbig i hi⟩)
  have eall : (fs.map val).prod = ∏ j ∈ range n, a j := by
    have := take n le_rfl
    rwa [hn, List.take_length] at this
  rw [eall] at c
  simp only [zero_add, ← hn] at c
  obtain ⟨f1, f2, e1, e2⟩ := c
  change Fin64 P.1 at f1
  change Fin64 P.2 at f2
  change |val P.1 + val P.2 - _| ≤ _ at e1
  change |val P.2| ≤ _ at e2
  set V := val h0 * ∏ j ∈ range n, a j with hV
  have Vlo : 1 / 2 ^ 74 ≤ V := by
    have p := hpos n le_rfl
    have q : (1 / 2 : ℝ) ^ 17 ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
    have r := mul_le_mul h0lo (q.trans p) (by positivity) h00.le
    have k : (1 : ℝ) / 2 ^ 74 ≤ 1 / 2 ^ 57 * (1 / 2) ^ 17 := by norm_num
    exact k.trans r
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) Vlo
  have Vhi : V ≤ 2 ^ 58 := hbig n le_rfl
  rw [abs_of_pos V0] at e1
  have eps : |val P.1 + val P.2 - V| ≤ V / 2 ^ 88 := by
    refine e1.trans ?_
    have := div_le_div_of_nonneg_right hnr (show (0 : ℝ) ≤ 2 ^ 93 by positivity)
    have k : (17 : ℝ) / 2 ^ 93 ≤ 1 / 2 ^ 88 := by norm_num
    have m := mul_le_mul_of_nonneg_right (this.trans k) V0.le
    exact m.trans (le_of_eq (by ring))
  set S := val P.1 + val P.2 with hS
  have Sb := abs_le.1 eps
  have V88 : V / 2 ^ 88 ≤ V / 4 := div_le_div_of_nonneg_left V0.le (by norm_num) (by norm_num)
  have Slo : V / 2 ≤ S := by linarith only [Sb.1, V88, V0]
  have Shi : S ≤ 2 * V := by linarith only [Sb.2, V88, V0]
  have S0 : 0 < S := lt_of_lt_of_le (by positivity) Slo
  have P1 : V / 4 ≤ |val P.1| ∧ |val P.1| ≤ 3 * V := by
    have k : (n : ℝ) / 2 ^ 51 ≤ 1 / 4 := by
      have := div_le_div_of_nonneg_right hnr (show (0 : ℝ) ≤ 2 ^ 51 by positivity)
      have k : (17 : ℝ) / 2 ^ 51 ≤ 1 / 4 := by norm_num
      exact this.trans k
    have m := mul_le_mul_of_nonneg_right k (abs_nonneg (val P.1))
    have l := e2.trans m
    have t1 := abs_add_le (val P.1) (val P.2)
    have t2 : |val P.1| ≤ |S| + |val P.2| := by
      have := abs_sub S (val P.2)
      rwa [hS, add_sub_cancel_right] at this
    rw [abs_of_pos S0] at t2
    rw [← hS, abs_of_pos S0] at t1
    have := abs_nonneg (val P.1)
    constructor
    · linarith only [t1, l, Slo, this]
    · linarith only [t2, l, Shi, this, V0]
  have P2 : |val P.2| ≤ |val P.1| := by
    have k : (n : ℝ) / 2 ^ 51 ≤ 1 := by
      have := div_le_div_of_nonneg_right hnr (show (0 : ℝ) ≤ 2 ^ 51 by positivity)
      have k : (17 : ℝ) / 2 ^ 51 ≤ 1 := by norm_num
      exact this.trans k
    have m := mul_le_mul_of_nonneg_right k (abs_nonneg (val P.1))
    rw [one_mul] at m
    exact e2.trans m
  have big : (3 : ℝ) * 2 ^ 58 ≤ 2 ^ 60 := by norm_num
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 74 / 4 := by norm_num
  obtain ⟨s1, s2, s3, s4⟩ := f2s_exact f1 f2 (by linarith only [P1.2, Vhi, big]) P2
    (by linarith only [P1.1, Vlo, tiny])
  change Fin64 s.1 at s1
  change Fin64 s.2 at s2
  change val s.1 = Model.roundAt fmt S at s3
  change val s.1 + val s.2 = S at s4
  have s1e : |val s.1 - S| ≤ 1 / 2 ^ 53 * S + 1 / 2 ^ 1000 := by
    rw [s3]
    have := rerr S
    rwa [abs_of_pos S0] at this
  have s1a := abs_le.1 s1e
  have tiny2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 75 / 2 ^ 53 := by norm_num
  have S75 : 1 / 2 ^ 75 ≤ S := by
    refine le_trans ?_ Slo
    have : (1 : ℝ) / 2 ^ 75 = 1 / 2 ^ 74 / 2 := by norm_num
    rw [this]; exact div_le_div_of_nonneg_right Vlo (by norm_num)
  have t53 : S / 2 ^ 53 ≤ S / 4 := div_le_div_of_nonneg_left S0.le (by norm_num) (by norm_num)
  have tS : (1 : ℝ) / 2 ^ 1000 ≤ S / 2 ^ 53 :=
    tiny2.trans (div_le_div_of_nonneg_right S75 (by positivity))
  have s1lo : S / 2 ≤ val s.1 := by linarith only [s1a.1, t53, tS, S0]
  have s2b : |val s.2| ≤ val s.1 / 2 ^ 50 := by
    have e : val s.2 = -(val s.1 - S) := by linarith only [s4]
    rw [e, abs_neg]
    refine s1e.trans ?_
    have a := div_le_div_of_nonneg_right s1lo (show (0 : ℝ) ≤ 2 ^ 50 by positivity)
    have b : 1 / 2 ^ 53 * S + 1 / 2 ^ 53 * S ≤ S / 2 / 2 ^ 50 := by
      have e : S / 2 / 2 ^ 50 = 1 / 2 ^ 51 * S := by ring
      rw [e, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) S0.le
    have tS' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * S := tS.trans (le_of_eq (by ring))
    linarith only [a, b, tS']
  have p1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val s.1 := by
    have k : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 75 / 2 := by norm_num
    exact k.trans (le_trans (div_le_div_of_nonneg_right S75 (by norm_num)) s1lo)
  obtain ⟨g1, g2, g3, g4⟩ := lnDD_spec nf (a := s) s1 s2 p1022 s2b
  change Fin64 L.1 at g1
  change Fin64 L.2 at g2
  rw [s4] at g3 g4
  change |val L.1 + val L.2 - _| ≤ _ at g3
  change |val L.2| ≤ _ at g4
  have lS : |Real.log S - Real.log V| ≤ 1 / 2 ^ 86 := by
    rw [← Real.log_div S0.ne' V0.ne']
    have d : |S / V - 1| ≤ 1 / 2 ^ 88 := by
      have e : S / V - 1 = (S - V) / V := by field_simp
      rw [e, abs_div, abs_of_pos V0, div_le_iff₀ V0]
      exact eps.trans (le_of_eq (by ring))
    have d' := abs_le.1 d
    have h88 : (1 : ℝ) / 2 ^ 88 ≤ 1 / 2 := by norm_num
    have q0 : 0 < S / V := div_pos S0 V0
    have up := Real.log_le_sub_one_of_pos q0
    have low := Real.one_sub_inv_le_log_of_pos q0
    have inv : -(1 / 2 ^ 87) ≤ 1 - (S / V)⁻¹ := by
      have a : (S / V)⁻¹ ≤ 1 + 1 / 2 ^ 87 := by
        refine inv_le_of_inv_le₀ (by positivity) ?_
        have b : (1 + 1 / 2 ^ 87 : ℝ)⁻¹ ≤ 1 - 1 / 2 ^ 88 := by
          have e : (1 + 1 / 2 ^ 87 : ℝ)⁻¹ = 2 ^ 87 / (2 ^ 87 + 1) := by norm_num
          rw [e]; norm_num
        linarith only [b, d'.1]
      linarith only [a]
    have k : (1 : ℝ) / 2 ^ 87 ≤ 1 / 2 ^ 86 := by norm_num
    have k' : (1 : ℝ) / 2 ^ 88 ≤ 1 / 2 ^ 86 := by norm_num
    rw [abs_le]
    exact ⟨by linarith only [inv, low, k], by linarith only [up, d'.2, k']⟩
  have lV : |Real.log V| ≤ 52 := by
    have a := Real.log_le_log (show (0 : ℝ) < 1 / 2 ^ 74 by positivity) Vlo
    have b := Real.log_le_log V0 Vhi
    rw [one_div, Real.log_inv, Real.log_pow] at a
    rw [Real.log_pow] at b
    have l2 := Real.log_two_lt_d9
    have l0 := Real.log_two_gt_d9
    push_cast at a b
    rw [abs_le]
    exact ⟨by linarith only [a, l2], by linarith only [b, l2]⟩
  have lSb : |Real.log S| ≤ 53 := by
    have a := abs_le_of_sub lS
    have k : (1 : ℝ) / 2 ^ 86 ≤ 1 := by norm_num
    linarith only [a, lV, k]
  have L2 : |val L.2| ≤ 54 / 2 ^ 50 := by
    refine g4.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith only [lSb]
  have tot : |val L.1 + val L.2 - Real.log V| ≤ 1 / 2 ^ 78 + 1 / 2 ^ 86 :=
    (abs_sub_le _ (Real.log S) _).trans (add_le_add g3 lS)
  have L1 : |val L.1| ≤ 60 := by
    have a : |val L.1| ≤ |val L.1 + val L.2| + |val L.2| := by
      have := abs_sub (val L.1 + val L.2) (val L.2)
      rwa [add_sub_cancel_right] at this
    have b := abs_le_of_sub tot
    have k : (1 : ℝ) / 2 ^ 78 + 1 / 2 ^ 86 + 54 / 2 ^ 50 ≤ 1 := by norm_num
    linarith only [a, b, lV, L2, k]
  exact ⟨g1, g2, tot, L1, L2.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩

/-- Adding `log Γ(1 + t)` from its cell and a logarithm. -/
private theorem add_ln {G : Binary64 × Binary64} {i : ℕ} (G1 : Fin64 G.1) (G2 : Fin64 G.2) {g : ℝ}
    (ge : |val G.1 + val G.2 - g| ≤ (lgBud i : ℝ) / 2 ^ 72 - 1 / 2 ^ 77)
    (gh : |val G.1| ≤ 1) (gl : |val G.2| ≤ 1 / 2 ^ 49) {L : Binary64 × Binary64} (l1 : Fin64 L.1)
    (l2 : Fin64 L.2) {l : ℝ} (le : |val L.1 + val L.2 - l| ≤ 1 / 2 ^ 78 + 1 / 2 ^ 86)
    (lh : |val L.1| ≤ 60) (ll : |val L.2| ≤ 60 / 2 ^ 50) :
    Fin64 (ddAdd G L).1 ∧ Fin64 (ddAdd G L).2 ∧
      |val (ddAdd G L).1 + val (ddAdd G L).2 - (g + l)| ≤ (lgBud i : ℝ) / 2 ^ 72 := by
  have big : (60 : ℝ) ≤ 2 ^ 400 :=
    le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 10 ≤ 400))
  have small : ∀ q : ℝ, q ≤ 60 → q ≤ 2 ^ 400 := fun q h => h.trans big
  have k49 : (1 : ℝ) / 2 ^ 49 ≤ 60 := by norm_num
  have k50 : (60 : ℝ) / 2 ^ 50 ≤ 60 := by norm_num
  obtain ⟨s1, s2, s3, -, -⟩ := ddAdd_spec (a := G) (b := L) (A := 1) (α := 1 / 2 ^ 49) (B := 60)
    (β := 60 / 2 ^ 50) G1 G2 l1 l2 gh gl lh ll (small _ (by norm_num)) (small _ k49) big
    (small _ k50)
  refine ⟨s1, s2, ?_⟩
  have t1 := abs_sub_le (val (ddAdd G L).1 + val (ddAdd G L).2)
    (val G.1 + val G.2 + (val L.1 + val L.2)) (g + l)
  have t2 : |val G.1 + val G.2 + (val L.1 + val L.2) - (g + l)| ≤
      ((lgBud i : ℝ) / 2 ^ 72 - 1 / 2 ^ 77) + (1 / 2 ^ 78 + 1 / 2 ^ 86) := by
    rw [show val G.1 + val G.2 + (val L.1 + val L.2) - (g + l) =
      (val G.1 + val G.2 - g) + (val L.1 + val L.2 - l) by ring]
    exact (abs_add_le _ _).trans (add_le_add ge le)
  have c : (1 : ℝ) / 2 ^ 102 * (1 + 60) + 1 / 2 ^ 50 * (1 / 2 ^ 49 + 60 / 2 ^ 50) + 1 / 2 ^ 280 +
      (1 / 2 ^ 78 + 1 / 2 ^ 86) ≤ 1 / 2 ^ 77 := by norm_num
  linarith only [t1, t2, s3, c]

private theorem final {S L : ℝ} {i : ℕ} (h : |S - L| ≤ (lgBud i : ℝ) / 2 ^ 72)
    (far : 1 / 64 ≤ |L|) (half : i = 0 → 1 / 50 ≤ |L|) : |S - L| ≤ |L| / 2 ^ 66 := by
  refine h.trans ?_
  unfold lgBud
  split_ifs with h0
  · have := div_le_div_of_nonneg_right (half h0) (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
    have k : (((5 / 4 : ℚ)) : ℝ) / 2 ^ 72 ≤ 1 / 50 / 2 ^ 66 := by push_cast; norm_num
    exact k.trans this
  · have := div_le_div_of_nonneg_right far (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
    have k : ((1 : ℚ) : ℝ) / 2 ^ 72 ≤ 1 / 64 / 2 ^ 66 := by push_cast; norm_num
    exact k.trans this

private theorem lg_words :
    ((List.range 6).all fun k =>
      decodes (lfPC.getD k 0) (k + 2) && decodes (lfPA.getD k 0) (k + 5 / 2)) = true ∧
    ((List.range 17).all fun k =>
      decodes (lfNC.getD k 0) (-k) && decodes (lfNA.getD k 0) (-1 / 2 - k)) = true := by
  constructor <;> decide +kernel

private theorem pos_vals {k : ℕ} (hk : k < 6) :
    (Fin64 (fw (lfPC.getD k 0)) ∧ val (fw (lfPC.getD k 0)) = k + 2) ∧
    (Fin64 (fw (lfPA.getD k 0)) ∧ val (fw (lfPA.getD k 0)) = k + 5 / 2) := by
  have h := List.all_eq_true.1 lg_words.1 k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at h
  obtain ⟨f1, v1⟩ := of_decodes h.1
  obtain ⟨f2, v2⟩ := of_decodes h.2
  push_cast at v1 v2
  exact ⟨⟨f1, v1⟩, ⟨f2, v2⟩⟩

private theorem neg_vals {k : ℕ} (hk : k < 17) :
    (Fin64 (fw (lfNC.getD k 0)) ∧ val (fw (lfNC.getD k 0)) = -k) ∧
    (Fin64 (fw (lfNA.getD k 0)) ∧ val (fw (lfNA.getD k 0)) = -1 / 2 - k) := by
  have h := List.all_eq_true.1 lg_words.2 k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at h
  obtain ⟨f1, v1⟩ := of_decodes h.1
  obtain ⟨f2, v2⟩ := of_decodes h.2
  push_cast at v1 v2
  exact ⟨⟨f1, v1⟩, ⟨f2, v2⟩⟩

/-- A comparison of `n = M` with a constant. -/
private theorem lt_int {w : ℕ} {q : ℚ} (h : decodes w q = true) {r : Binary64} (fr : Fin64 r)
    {M : ℤ} (vr : val r = M) : fw w < r ↔ (q : ℝ) < M := by
  obtain ⟨fa, va⟩ := of_decodes h
  change Fin64 (fw w) at fa
  change val (fw w) = _ at va
  rw [lt_iff fa fr, va, vr]

/-- The slots for `n ≥ 3`. -/
private theorem slot_pos6 {x r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) :
    (List.range 6).map (lgSlotP x r) = (List.range 6).map fun j =>
      if j < M.toNat - 2 then x - fw (lfPC.getD j 0) else fw 0x3ff0000000000000 := by
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨-, ⟨fa, va⟩⟩ := pos_vals (List.mem_range.1 hj)
  have e : fw (lfPA.getD j 0) < r ↔ j < M.toNat - 2 := by
    rw [lt_iff fa fr, va, vr]
    constructor
    · intro h
      have h1 : ((j : ℤ) + 2 : ℝ) < (M : ℝ) := by push_cast; linarith only [h]
      have h2 : (j : ℤ) + 2 < M := by exact_mod_cast h1
      omega
    · intro h
      have h2 : (j : ℤ) + 3 ≤ M := by omega
      have h1 : (j : ℝ) + 3 ≤ M := by exact_mod_cast h2
      linarith only [h1]
  unfold lgSlotP
  simp only [decide_eq_true_eq, e]

/-- The slots for `n ≤ 0`. -/
private theorem slot_neg17 {x r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) :
    (List.range 17).map (lgSlotN x r) =
      (List.range 17).map fun j =>
        if j < (-M).toNat then ExecFloat.Binary.abs (x - fw (lfNC.getD j 0))
        else ExecFloat.Binary.abs (fw 0x3ff0000000000000) := by
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨-, ⟨fa, va⟩⟩ := neg_vals (List.mem_range.1 hj)
  have e : r < fw (lfNA.getD j 0) ↔ j < (-M).toNat := by
    rw [lt_iff fr fa, va, vr]
    constructor
    · intro h
      have h1 : (M : ℝ) < ((-j : ℤ) : ℝ) := by push_cast; linarith only [h]
      have h2 : M < -(j : ℤ) := by exact_mod_cast h1
      omega
    · intro h
      have h2 : M + 1 ≤ -(j : ℤ) := by omega
      have h1 : (M : ℝ) + 1 ≤ -(j : ℝ) := by exact_mod_cast h2
      linarith only [h1]
  unfold lgSlotN
  simp only [decide_eq_true_eq, e]
  split_ifs <;> rfl

private theorem big1023 (q : ℝ) (h : |q| ≤ 100) : |q| ≤ 2 ^ (1023 : ℤ) := by
  have n : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  exact h.trans n

/-- The middle path for `n ≥ 2`: up from `1 + t`. -/
private theorem mid_up (nf : Bool) {x t : Binary64} (fx : Fin64 x) (hx1 : val x < 17 / 2)
    (hxa : |val x| ≤ 18) {M : ℤ} (c2 : 2 ≤ M) (hM2 : M ≤ 8) (htb : |val t| ≤ 1 / 2)
    (xt : val x = M + val t) (ht1 : 0 < 1 + val t)
    {G : Binary64 × Binary64} {i : ℕ} (G1 : Fin64 G.1) (G2 : Fin64 G.2)
    (Ge : |val G.1 + val G.2 - lgam (1 + val t)| ≤ (lgBud i : ℝ) / 2 ^ 72 - 1 / 2 ^ 77)
    (Gh : |val G.1| ≤ 1) (Gl : |val G.2| ≤ 1 / 2 ^ 49)
    (hfar : 1 / 64 ≤ |lgam (val x)|) (half : i = 0 → 1 / 50 ≤ |lgam (val x)|)
    {kp : ℕ} (hkp : kp = if 3 ≤ M then 6 else 0) {fsp : List Binary64}
    (hfsp : fsp = (List.range kp).map fun j => if j < M.toNat - 2 then
      x - fw (lfPC.getD j 0) else fw 0x3ff0000000000000) :
    Fin64 (ddAdd G (lnDD nf (f2s (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).1
        (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).2))).1 ∧
      Fin64 (ddAdd G (lnDD nf (f2s (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).1
        (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).2))).2 ∧
      |val (ddAdd G (lnDD nf (f2s (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).1
        (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).2))).1 +
        val (ddAdd G (lnDD nf (f2s (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).1
        (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).2))).2 - lgam (val x)| ≤
        |lgam (val x)| / 2 ^ 66 := by
  set m := M.toNat - 2 with hm
  have hmM : (m : ℤ) = M - 2 := by omega
  have hmr : (m : ℝ) = M - 2 := by exact_mod_cast hmM
  have hm6 : m ≤ 6 := by omega
  have hmk : m ≤ kp := by rw [hkp]; split_ifs <;> omega
  have hk6 : kp ≤ 6 := by rw [hkp]; split_ifs <;> omega
  have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast c2
  have htl := (abs_le.1 htb).1
  have x32 : 3 / 2 ≤ val x := by linarith only [xt, hM2r, htl]
  have xab : |val x| = val x := abs_of_pos (by linarith only [x32])
  have subJ : ∀ (J : ℕ), J ≤ M.toNat - 1 → 1 ≤ J → ∀ f : Binary64, Fin64 f → val f = J →
      Fin64 (x - f) ∧ val (x - f) = val x - J := by
    intro J hJ hJ1 f ff vf
    have hJr : (J : ℝ) ≤ M - 1 := by
      have : (J : ℤ) ≤ M - 1 := by omega
      exact_mod_cast this
    have J0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have dlo : 1 / 2 ≤ val x - J := by linarith only [xt, hJr, htl]
    have dhi : val x - J ≤ val x := by linarith only [J0]
    have g : OnGrid (val x - J) := by
      have := sub_int_grid_le (onGrid_val fx) (J := (J : ℤ)) (by rw [xab]; linarith only [x32])
        (hxa.trans (by norm_num)) (by
          rw [xab]; push_cast
          rw [abs_of_nonneg (by linarith only [dlo])]; exact dhi)
      simpa using this
    have fd : Fin64 (x - f) := sub_fin fx ff (big1023 _ (by
      rw [vf, abs_of_nonneg (by linarith only [dlo])]
      linarith only [dhi, hx1]))
    exact ⟨fd, by rw [sub_val fd, vf, roundAt_of_onGrid g]⟩
  obtain ⟨f1, v1⟩ := one_val
  have h0 := subJ 1 (by omega) le_rfl _ f1 (by rw [v1]; norm_num)
  simp only [Nat.cast_one] at h0
  have fac : ∀ j < m, Fin64 (x - fw (lfPC.getD j 0)) ∧
      val (x - fw (lfPC.getD j 0)) = val x - (j + 2) := by
    intro j hj
    obtain ⟨⟨fo, ov⟩, -⟩ := pos_vals (show j < 6 by omega)
    have ov' : val (fw (lfPC.getD j 0)) = ((j + 2 : ℕ) : ℝ) := by
      rw [ov]; push_cast; ring
    have := subJ (j + 2) (by omega) (by omega) _ fo ov'
    exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
  have len : fsp.length = kp := by rw [hfsp, List.length_map, List.length_range]
  set a : ℕ → ℝ := fun j => if j < m then val x - (j + 2) else 1 with ha
  have hv : fsp.map val = (List.range fsp.length).map a := by
    rw [len, hfsp, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, ha]
    split_ifs with hj
    · exact (fac j hj).2
    · exact one_val.2
  have ab : ∀ j < fsp.length, 1 / 2 ≤ a j ∧ a j ≤ 18 - j := by
    intro j hj
    rw [len] at hj
    have j0 := Nat.cast_nonneg (α := ℝ) j
    have j5 : (j : ℝ) ≤ 5 := by exact_mod_cast (show j ≤ 5 by omega)
    show 1 / 2 ≤ (if j < m then val x - (j + 2) else 1) ∧
      (if j < m then val x - (j + 2) else 1) ≤ 18 - j
    split_ifs with hjm
    · have : (j : ℝ) + 2 ≤ M - 1 + 0 := by
        have : (j : ℤ) + 2 ≤ M - 1 + 0 := by omega
        exact_mod_cast this
      exact ⟨by linarith only [this, xt, htl], by linarith only [hx1]⟩
    · exact ⟨by norm_num, by linarith only [j5]⟩
  have pr : ∀ i' ≤ fsp.length,
      val (x - fw 0x3ff0000000000000) * ∏ j ∈ range i', a j ≤ 2 ^ 58 := by
    intro i' hi'
    rw [len] at hi'
    have p := (prod_bd a i' (by omega) fun j hj => ab j (by rw [len]; omega)).2
    have p' := p.trans (prod18 (by omega))
    have p0 := (prod_bd a i' (by omega) fun j hj => ab j (by rw [len]; omega)).1
    have q : val (x - fw 0x3ff0000000000000) ≤ 8 := by rw [h0.2]; linarith only [hx1]
    have := mul_le_mul q p' (le_trans (by positivity) p0) (by norm_num)
    exact this.trans (by norm_num)
  have cl := chain_ln nf h0.1 fsp (a := a) (by rw [len]; omega) (fun f hf => by
      rw [hfsp] at hf
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hf
      split_ifs with hj
      · exact (fac j hj).1
      · exact one_val.1) hv ab
    (by rw [h0.2]; have k : (1 : ℝ) / 2 ^ 57 ≤ 1 / 2 := by norm_num
        linarith only [k, x32])
    pr
  simp only at cl
  obtain ⟨l1, l2, le, lh, ll⟩ := cl
  have s := add_ln G1 G2 Ge Gh Gl l1 l2 le lh ll
  refine ⟨s.1, s.2.1, final ?_ hfar half⟩
  have eL : lgam (val x) = lgam (1 + val t) +
      Real.log (val (x - fw 0x3ff0000000000000) * ∏ j ∈ range fsp.length, a j) := by
    have u := lgam_up (x := val x) (t := val t) (k := m + 1) ht1 (by
      push_cast; rw [hmr, xt]; ring)
    have pm : ∏ j ∈ range fsp.length, a j = ∏ j ∈ range m, a j := by
      have e1 : ∏ j ∈ range m, a j = ∏ j ∈ range m, (val x - (j + 2)) :=
        Finset.prod_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)
      rw [len, e1]
      exact Mathri.Tgamma.prod_pad (fun j : ℕ => val x - (j + 2)) hmk
    rw [u, pm, h0.2]
    have pa : ∏ j ∈ range m, a j ≠ 0 := by
      refine (prod_pos fun j hj => ?_).ne'
      exact lt_of_lt_of_le (by norm_num)
        (ab j (by rw [len]; exact lt_of_lt_of_le (mem_range.1 hj) hmk)).1
    have x1 : val x - 1 ≠ 0 := by
      intro h; linarith only [h, x32]
    rw [Real.log_mul x1 pa, Real.log_prod (fun j hj => by
      exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (ab j (by rw [len]; exact lt_of_lt_of_le (mem_range.1 hj) hmk)).1).ne')]
    congr 1
    rw [sum_range_succ, add_comm (∑ i ∈ range m, _)]
    congr 1
    · congr 1; rw [xt, hmr]; ring
    · rw [← sum_range_reflect (fun i : ℕ => Real.log (1 + val t + i)) m]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have c : ((m - 1 - j : ℕ) : ℝ) = m - 1 - j := by
        have : ((m - 1 - j : ℕ) : ℤ) = (m : ℤ) - 1 - j := by omega
        exact_mod_cast this
      congr 1
      show _ = if j < m then val x - (j + 2) else 1
      rw [ite_eq_left hj', c, hmr, xt]; ring
  rw [eL]; exact s.2.2

/-- The middle path for `n ≤ 0`: down from `1 + t`. -/
private theorem mid_down (nf : Bool) {x t : Binary64} (fx : Fin64 x) (ft : Fin64 t)
    (hx0 : -35 / 2 < val x) (hx2 : (2 : ℝ) ^ (-56 : ℤ) ≤ |val x|)
    (hint : ∀ n : ℕ, val x ≠ -n) (hxa : |val x| ≤ 18) {M : ℤ} (hM0 : M ≤ 0) (hM1 : -17 ≤ M)
    (htb : |val t| ≤ 1 / 2) (xt : val x = M + val t) (ht1 : 0 < 1 + val t)
    {G : Binary64 × Binary64} {i : ℕ} (G1 : Fin64 G.1) (G2 : Fin64 G.2)
    (Ge : |val G.1 + val G.2 - lgam (1 + val t)| ≤ (lgBud i : ℝ) / 2 ^ 72 - 1 / 2 ^ 77)
    (Gh : |val G.1| ≤ 1) (Gl : |val G.2| ≤ 1 / 2 ^ 49)
    (hfar : 1 / 64 ≤ |lgam (val x)|) (half : i = 0 → 1 / 50 ≤ |lgam (val x)|)
    {kn : ℕ} (hkn : kn = if 0 ≤ M then 0 else if -1 ≤ M then 1 else 17)
    {F : ℕ → Binary64} (hF : F = fun j => if kn = 1 then ExecFloat.Binary.abs x
      else ExecFloat.Binary.abs (x - fw (lfNC.getD j 0))) {fsn : List Binary64}
    (hfsn : fsn = (List.range kn).map fun j => if j < (-M).toNat then F j
      else ExecFloat.Binary.abs (fw 0x3ff0000000000000)) :
    Fin64 (ddAdd G (ddNeg (lnDD nf (f2s (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).1
        (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).2)))).1 ∧
      Fin64 (ddAdd G (ddNeg (lnDD nf (f2s (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).1
        (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).2)))).2 ∧
      |val (ddAdd G (ddNeg (lnDD nf (f2s (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).1
        (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).2)))).1 +
        val (ddAdd G (ddNeg (lnDD nf (f2s (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).1
        (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).2)))).2 - lgam (val x)| ≤
        |lgam (val x)| / 2 ^ 66 := by
  have vt : val t = val x - M := by linarith only [xt]
  have hM : |val x - M| ≤ 1 / 2 := by rwa [← vt]
  set m := (-M).toNat with hm
  have hmM : (m : ℤ) = -M := by omega
  have hmr : (m : ℝ) = -M := by exact_mod_cast hmM
  have hmk : m ≤ kn := by rw [hkn]; split_ifs <;> omega
  have hk17 : kn ≤ 17 := by rw [hkn]; split_ifs <;> omega
  have et : M = 0 → val t = val x := fun h => by rw [vt, h]; simp
  -- `|t| ≥ 2^-56`
  have tlo : (2 : ℝ) ^ (-56 : ℤ) ≤ |val t| := by
    by_cases h : M = 0
    · rw [et h]; exact hx2
    have x12 : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
      have : (M : ℝ) ≤ -1 := by exact_mod_cast (show M ≤ -1 by omega)
      have h' := (abs_le.1 hM).2
      have : val x ≤ -(1 / 2) := by linarith only [this, h']
      rw [abs_of_neg (by linarith only [this]), show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
      linarith only [this]
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (-1) x12
    have en : val t = ((n - M * 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
      rw [vt, hn]; push_cast
      have : (2 : ℝ) ^ 53 * 2 ^ (-53 : ℤ) = 1 := by norm_num
      linear_combination (M : ℝ) * this
    have n0 : n - M * 2 ^ 53 ≠ 0 := by
      intro h0
      have : val t = 0 := by rw [en, h0]; simp
      have : val x = M := by rw [xt, this, add_zero]
      refine hint m ?_
      rw [this, hmr]; ring
    have h1 : (1 : ℝ) ≤ |((n - M * 2 ^ 53 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
    rw [en, abs_mul, abs_of_pos (two_zpow_pos _)]
    refine le_trans ?_ (le_mul_of_one_le_left (two_zpow_pos _).le h1)
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h56 : (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 := by norm_num
  rw [h56] at tlo
  have fat : Fin64 (ExecFloat.Binary.abs t) := abs_fin ft
  have vat : val (ExecFloat.Binary.abs t) = |val t| := val_abs ft
  have htl := abs_le.1 htb
  have fac : ∀ j < m, Fin64 (F j) ∧ val (F j) = -(val x + j) ∧ 1 / 2 ≤ -(val x + j) := by
    intro j hj
    obtain ⟨⟨fo, ov⟩, -⟩ := neg_vals (show j < 17 by omega)
    have hjr : (j : ℝ) + 1 ≤ -M := by
      have : (j : ℤ) + 1 ≤ -M := by omega
      exact_mod_cast this
    have j0 := Nat.cast_nonneg (α := ℝ) j
    have neg : 1 / 2 ≤ -(val x + j) := by linarith only [hjr, xt, htl.2]
    have xneg : val x < 0 := by linarith only [neg, j0]
    by_cases k1 : kn = 1
    · have j00 : j = 0 := by omega
      have Fx : F j = ExecFloat.Binary.abs x := by simp only [hF, k1, ↓reduceIte]
      rw [Fx]
      refine ⟨abs_fin fx, ?_, neg⟩
      rw [val_abs fx, abs_of_neg xneg, j00, Nat.cast_zero, add_zero]
    have Fx : F j = ExecFloat.Binary.abs (x - fw (lfNC.getD j 0)) := by
      simp only [hF, k1, ↓reduceIte]
    rw [Fx]
    have g : OnGrid (val x + j) := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h]; simpa using onGrid_val fx
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h
      have := sub_int_grid_le (onGrid_val fx) (J := -(j : ℤ)) (by
          rw [abs_of_neg xneg]; linarith only [neg, hj1])
        (hxa.trans (by norm_num)) (by
          push_cast
          rw [sub_neg_eq_add, abs_of_neg (by linarith only [neg] : val x + j < 0),
            abs_of_neg xneg]
          linarith only [j0])
      push_cast at this
      rwa [sub_neg_eq_add] at this
    have dv : val x - val (fw (lfNC.getD j 0)) = val x + j := by rw [ov, sub_neg_eq_add]
    have fa : Fin64 (x - fw (lfNC.getD j 0)) := sub_fin fx fo (big1023 _ (by
      rw [dv, abs_of_neg (by linarith only [neg] : val x + j < 0)]
      linarith only [hx0, j0]))
    have va : val (x - fw (lfNC.getD j 0)) = val x + j := by
      rw [sub_val fa, dv, roundAt_of_onGrid g]
    refine ⟨abs_fin fa, ?_, neg⟩
    rw [val_abs fa, va, abs_of_neg (by linarith only [neg])]
  have len : fsn.length = kn := by rw [hfsn, List.length_map, List.length_range]
  set a : ℕ → ℝ := fun j => if j < m then -(val x + j) else 1 with ha
  have hv : fsn.map val = (List.range fsn.length).map a := by
    rw [len, hfsn, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, ha]
    split_ifs with hj
    · exact (fac j hj).2.1
    · rw [val_abs one_val.1, one_val.2, abs_one]
  have ab : ∀ j < fsn.length, 1 / 2 ≤ a j ∧ a j ≤ 18 - j := by
    intro j hj
    rw [len] at hj
    have j16 : (j : ℝ) ≤ 16 := by exact_mod_cast (show j ≤ 16 by omega)
    show 1 / 2 ≤ (if j < m then -(val x + j) else 1) ∧
      (if j < m then -(val x + j) else 1) ≤ 18 - j
    split_ifs with hjm
    · exact ⟨(fac j hjm).2.2, by linarith only [hx0]⟩
    · exact ⟨by norm_num, by linarith only [j16]⟩
  have pr : ∀ i' ≤ fsn.length, val (ExecFloat.Binary.abs t) * ∏ j ∈ range i', a j ≤ 2 ^ 58 := by
    intro i' hi'
    rw [len] at hi'
    have p := (prod_bd a i' (by omega) fun j hj => ab j (by rw [len]; omega)).2
    have p' := p.trans (prod18 (by omega))
    have p0 := (prod_bd a i' (by omega) fun j hj => ab j (by rw [len]; omega)).1
    have q : val (ExecFloat.Binary.abs t) ≤ 1 := by
      rw [vat]; exact htb.trans (by norm_num)
    have := mul_le_mul q p' (le_trans (by positivity) p0) zero_le_one
    exact this.trans (by norm_num)
  have cl := chain_ln nf fat fsn (a := a) (by rw [len]; exact hk17) (fun f hf => by
      rw [hfsn] at hf
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hf
      split_ifs with hj
      · exact (fac j hj).1
      · exact abs_fin one_val.1) hv ab
    (by
      rw [vat]
      have k : (1 : ℝ) / 2 ^ 57 ≤ 1 / 2 ^ 56 := by norm_num
      exact k.trans tlo)
    pr
  simp only at cl
  obtain ⟨l1, l2, le, lh, ll⟩ := cl
  set L := lnDD nf (f2s (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).1
    (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).2) with hL
  have n1 : Fin64 (ddNeg L).1 := neg_fin l1
  have n2 : Fin64 (ddNeg L).2 := neg_fin l2
  have v1 : val (ddNeg L).1 = -val L.1 := val_neg l1
  have v2 : val (ddNeg L).2 = -val L.2 := val_neg l2
  set V := val (ExecFloat.Binary.abs t) * ∏ j ∈ range fsn.length, a j with hV
  have le' : |val (ddNeg L).1 + val (ddNeg L).2 - -Real.log V| ≤ 1 / 2 ^ 78 + 1 / 2 ^ 86 := by
    rw [v1, v2,
      show -val L.1 + -val L.2 - -Real.log V = -(val L.1 + val L.2 - Real.log V) by ring,
      abs_neg]
    exact le
  have s := add_ln G1 G2 Ge Gh Gl n1 n2 le' (by rw [v1, abs_neg]; exact lh)
    (by rw [v2, abs_neg]; exact ll)
  refine ⟨s.1, s.2.1, final ?_ hfar half⟩
  have eL : lgam (val x) = lgam (1 + val t) + -Real.log V := by
    have hne : ∀ j : ℕ, j < m + 1 → val x + j ≠ 0 := fun j _ h => hint j (by linarith only [h])
    have d := lgam_down (x := val x) (t := val t) (m := m + 1) ht1 (by
      push_cast; rw [hmr, xt]; ring) hne
    have last : |val x + m| = |val t| := by rw [hmr, xt]; congr 1; ring
    have pm : ∏ j ∈ range fsn.length, a j = ∏ j ∈ range m, a j := by
      have e1 : ∏ j ∈ range m, a j = ∏ j ∈ range m, -(val x + j) :=
        Finset.prod_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)
      rw [len, e1]
      exact Mathri.Tgamma.prod_pad (fun j : ℕ => -(val x + j)) hmk
    have each : ∑ j ∈ range m, Real.log (|val x + j|) = ∑ j ∈ range m, Real.log (a j) := by
      refine sum_congr rfl fun j hj => ?_
      have h := (fac j (mem_range.1 hj)).2.2
      have aj : a j = -(val x + j) := ite_eq_left (mem_range.1 hj)
      rw [aj, abs_of_neg (by linarith only [h])]
    have t0 : |val t| ≠ 0 := (lt_of_lt_of_le (by positivity) tlo).ne'
    have pa : ∏ j ∈ range m, a j ≠ 0 := by
      refine (prod_pos fun j hj => ?_).ne'
      exact lt_of_lt_of_le (by norm_num)
        (ab j (by rw [len]; exact lt_of_lt_of_le (mem_range.1 hj) hmk)).1
    have lp : Real.log (∏ j ∈ range m, a j) = ∑ j ∈ range m, Real.log (a j) :=
      Real.log_prod fun j hj => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (ab j (by rw [len]; exact lt_of_lt_of_le (mem_range.1 hj) hmk)).1).ne'
    rw [d, sum_range_succ, last, each, hV, pm, vat, Real.log_mul t0 pa, lp]
    ring
  rw [eL]; exact s.2.2

/-- **The middle path**: within `2^-66·|L|` off the zero cells (measured `2^-70.1`): absolute
`2^-72`, and `|L| ≥ 1/64` there (`Mathri.Lgamma.F64.Lower`). -/
theorem lgFastMid_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx0 : -35 / 2 < val x)
    (hx1 : val x < 17 / 2) (hx2 : (2 : ℝ) ^ (-56 : ℤ) ≤ |val x|) (hint : ∀ n : ℕ, val x ≠ -n)
    (hfar : 1 / 64 ≤ |lgam (val x)|) :
    Fin64 (lgFastMid nf x).1 ∧ Fin64 (lgFastMid nf x).2 ∧
      |val (lgFastMid nf x).1 + val (lgFastMid nf x).2 - lgam (val x)| ≤
        |lgam (val x)| / 2 ^ 66 := by
  have hxa : |val x| ≤ 18 := by rw [abs_le]; constructor <;> linarith only [hx0, hx1]
  obtain ⟨M, hM, hk, fn, vn⟩ := lgRnd52_spec fx (hxa.trans (by norm_num))
  obtain ⟨ft, vt⟩ := sub_rint_exact fx fn vn hM
  have hM1 : -17 ≤ M := by
    have h := (abs_le.1 hM).2
    have : (-18 : ℝ) < M := by linarith only [hx0, h]
    have : (-18 : ℤ) < M := by exact_mod_cast this
    omega
  have hM2 : M ≤ 8 := by
    have h := (abs_le.1 hM).1
    have : (M : ℝ) < 9 := by linarith only [hx1, h]
    have : M < 9 := by exact_mod_cast this
    omega
  set t := x - (rnd52 x).1 with ht
  have htb : |val t| ≤ 1 / 2 := by rw [vt]; exact hM
  have xt : val x = M + val t := by rw [vt]; ring
  have ht1 : 0 < 1 + val t := by
    have := (abs_le.1 htb).1; linarith only [this]
  obtain ⟨i, hi, hi0, G1, G2, Ge, Gh, Gl⟩ := lgFCell_spec nf ft htb
  have half : i = 0 → 1 / 50 ≤ |lgam (val x)| := fun h =>
    lgam_half xt (by
      have := (abs_le.1 htb).1; linarith only [this]) (hi0 h) hint
  have lgG : Real.log (Real.Gamma (1 + val t)) = lgam (1 + val t) := by
    unfold lgam; rw [abs_of_pos (Real.Gamma_pos_of_pos ht1)]
  rw [lgG] at Ge
  set G := lgFCell nf t with hG
  have c15 : (fw 0x3ff8000000000000 < (rnd52 x).1) ↔ 2 ≤ M := by
    have h15 : decodes 0x3ff8000000000000 (3 / 2) = true := by decide +kernel
    obtain ⟨fa, va⟩ := of_decodes h15
    change Fin64 (fw 0x3ff8000000000000) at fa
    change val (fw 0x3ff8000000000000) = _ at va
    rw [lt_iff fa fn, va, vn]
    constructor
    · intro h
      have : (1 : ℝ) < M := by push_cast at h; linarith only [h]
      have : 1 < M := by exact_mod_cast this
      omega
    · intro h
      have : (2 : ℝ) ≤ M := by exact_mod_cast h
      push_cast; linarith only [this]
  have c05 : (fw 0x3fe0000000000000 < (rnd52 x).1) ↔ 1 ≤ M := by
    have h05 : decodes 0x3fe0000000000000 (1 / 2) = true := by decide +kernel
    obtain ⟨fh, vh⟩ := of_decodes h05
    change Fin64 (fw 0x3fe0000000000000) at fh
    change val (fw 0x3fe0000000000000) = _ at vh
    rw [lt_iff fh fn, vh, vn]
    constructor
    · intro h
      have : (0 : ℝ) < M := by linarith only [h]
      have : 0 < M := by exact_mod_cast this
      omega
    · intro h
      have : (1 : ℝ) ≤ M := by exact_mod_cast h
      linarith only [this]
  have c25 : (fw 0x4004000000000000 < (rnd52 x).1) ↔ 3 ≤ M := by
    have h : decodes 0x4004000000000000 (5 / 2) = true := by decide +kernel
    rw [lt_int h fn vn]
    constructor
    · intro h
      have : (2 : ℝ) < M := by push_cast at h; linarith only [h]
      have : 2 < M := by exact_mod_cast this
      omega
    · intro h
      have : (3 : ℝ) ≤ M := by exact_mod_cast h
      push_cast; linarith only [this]
  have cm05 : (fw 0xbfe0000000000000 < (rnd52 x).1) ↔ 0 ≤ M := by
    have h : decodes 0xbfe0000000000000 (-1 / 2) = true := by decide +kernel
    rw [lt_int h fn vn]
    constructor
    · intro h
      have : (-1 : ℝ) < M := by push_cast at h; linarith only [h]
      have : -1 < M := by exact_mod_cast this
      omega
    · intro h
      have : (0 : ℝ) ≤ M := by exact_mod_cast h
      push_cast; linarith only [this]
  have cm15 : (fw 0xbff8000000000000 < (rnd52 x).1) ↔ -1 ≤ M := by
    have h : decodes 0xbff8000000000000 (-3 / 2) = true := by decide +kernel
    rw [lt_int h fn vn]
    constructor
    · intro h
      have : (-2 : ℝ) < M := by push_cast at h; linarith only [h]
      have : -2 < M := by exact_mod_cast this
      omega
    · intro h
      have : (-1 : ℝ) ≤ M := by exact_mod_cast h
      push_cast; linarith only [this]
  -- the slots of each sign: as many as the branch multiplies
  set kp : ℕ := if 3 ≤ M then 6 else 0 with hkp
  set kn : ℕ := if 0 ≤ M then 0 else if -1 ≤ M then 1 else 17 with hkn
  set F : ℕ → Binary64 := fun j => if kn = 1 then ExecFloat.Binary.abs x
    else ExecFloat.Binary.abs (x - fw (lfNC.getD j 0)) with hF
  set fsp := (List.range kp).map fun j => if j < M.toNat - 2 then
    x - fw (lfPC.getD j 0) else fw 0x3ff0000000000000 with hfsp
  set fsn := (List.range kn).map fun j => if j < (-M).toNat then F j
    else ExecFloat.Binary.abs (fw 0x3ff0000000000000) with hfsn
  have e : lgFastMid nf x =
      if 2 ≤ M then
        ddAdd G (lnDD nf (f2s (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).1
          (ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp).2))
      else if M = 1 then G
      else ddAdd G (ddNeg (lnDD nf (f2s (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).1
        (ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn).2))) := by
    have ep : (if fw 0x4004000000000000 < (rnd52 x).1 then
          ddChain nf (x - fw 0x3ff0000000000000, fw 0)
            ((List.range 6).map (lgSlotP x (rnd52 x).1))
        else (x - fw 0x3ff0000000000000, fw 0)) =
        ddChain nf (x - fw 0x3ff0000000000000, fw 0) fsp := by
      simp only [c25, hfsp, hkp]
      by_cases h : 3 ≤ M
      · simp only [h, ↓reduceIte, slot_pos6 fn vn]
      · simp only [h, ↓reduceIte, List.range_zero, List.map_nil, ddChain]
    have en : M ≤ 0 → lgNegChain nf x (rnd52 x).1 t =
        ddChain nf (ExecFloat.Binary.abs t, fw 0) fsn := by
      intro hM0
      unfold lgNegChain
      simp only [cm05, cm15, decide_eq_true_eq]
      by_cases h0 : 0 ≤ M
      · have k0 : kn = 0 := by rw [hkn, ite_eq_left h0]
        simp only [h0, ↓reduceIte, hfsn, k0, List.range_zero, List.map_nil, ddChain]
      by_cases h1 : -1 ≤ M
      · have k1 : kn = 1 := by rw [hkn, ite_eq_right h0, ite_eq_left h1]
        have m1 : 0 < (-M).toNat := by omega
        have r1 : List.range 1 = [0] := rfl
        simp only [h0, h1, ↓reduceIte, hfsn, hF, k1, r1, List.map_cons, List.map_nil, m1,
          ddChain]
      · have k17 : kn = 17 := by rw [hkn, ite_eq_right h0, ite_eq_right h1]
        have k1 : ¬ (17 : ℕ) = 1 := by omega
        simp only [h0, h1, ↓reduceIte, hfsn, hF, k17, k1, slot_neg17 fn vn]
    unfold lgFastMid
    simp only [← ht, ← hG, c15, c05, decide_eq_true_eq, ep]
    by_cases h2 : 2 ≤ M
    · simp only [h2, ↓reduceIte]
    by_cases h1 : M = 1
    · have h3 : 1 ≤ M := by omega
      have h4 : ¬ (2 : ℤ) ≤ 1 := by omega
      simp only [h1, h4, le_refl, ↓reduceIte]
    · have h3 : ¬ 1 ≤ M := by omega
      simp only [h2, h1, h3, ↓reduceIte, en (by omega)]
  by_cases c2 : 2 ≤ M
  · rw [e, ite_eq_left c2]
    exact mid_up nf fx hx1 hxa c2 hM2 htb xt ht1 G1 G2 Ge Gh Gl hfar half hkp hfsp
  by_cases c1 : M = 1
  · rw [e, ite_eq_right c2, ite_eq_left c1]
    refine ⟨G1, G2, final ?_ hfar half⟩
    have eL : lgam (val x) = lgam (1 + val t) := by rw [xt, c1]; norm_num
    rw [eL]
    have k : (0 : ℝ) ≤ 1 / 2 ^ 77 := by positivity
    linarith only [Ge, k]
  · rw [e, ite_eq_right c2, ite_eq_right c1]
    exact mid_down nf fx ft hx0 hx2 hint hxa (by omega) hM1 htb xt ht1 G1 G2 Ge Gh Gl hfar half
      hkn hF hfsn

end Mathri.Lgamma
