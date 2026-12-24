/-
`absRun_good`: the bounds that `Mathri.IR.SL.absRun` computes hold.
-/
module

public import Mathri.IR.SL.Bound
import Mathri.IR.SL.Exact
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.IR.SL

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64

set_option exponentiation.threshold 2000

variable {c : Cfg} {ρ : ℝ} {a b r : AV} {z w Z W : ℝ}

/-! ## Rounding -/

private theorem S_zpow : S = 2 ^ (256 : ℤ) := by rw [S_eq]; norm_cast

/-- `ρ^p` is `0` with `p > 0`, or not tiny. -/
private theorem pow_low (ok : c.Ok ρ) {p : Nat} (hp : 256 + c.L * p ≤ 900) :
    (ρ ^ p = 0) ∨ (2 : ℝ) ^ (-644 : ℤ) ≤ ρ ^ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · right; rw [pow_zero]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  rcases ok.low with h | h
  · left; rw [h, zero_pow hp0.ne']
  · right
    have h1 := one_le_pow₀ (n := p) h
    rw [mul_pow, ← pow_mul] at h1
    have h2 : (2 : ℝ) ^ (c.L * p) ≤ 2 ^ (644 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg ok.nonneg p))
    rw [zpow_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    exact_mod_cast h3

/-- A rounded multiple of `2^-g` is a multiple of `2^-g`. -/
private theorem rn_grid {z : ℝ} {g : Nat} (hg : g < 1074) (h : ∃ k : ℤ, z * 2 ^ g = k) :
    ∃ k : ℤ, Model.roundAt fmt z * 2 ^ g = k := by
  obtain ⟨k, hk⟩ := h
  have hg0 : (0 : ℝ) < 2 ^ g := by positivity
  have hz : z = k * 2 ^ (-(g : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, eq_div_iff hg0.ne', hk]
  rcases eq_or_ne z 0 with h0 | h0
  · refine ⟨0, ?_⟩
    rw [h0, roundAt_of_onGrid onGrid_zero]; simp
  obtain ⟨E, h1, h2⟩ := exists_binade h0
  by_cases hE : -(g : ℤ) ≤ E - 52
  · obtain ⟨-, n, hn⟩ := round_near z E (by omega) h1 h2
    refine ⟨n * 2 ^ (E - 52 + g).toNat, ?_⟩
    rw [hn, mul_assoc]; push_cast
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 2; omega
  · refine ⟨k, ?_⟩
    have hk' : |k| < 2 ^ 53 := by
      have h3 : |(k : ℝ)| < 2 ^ (53 : ℤ) := by
        rw [← hk, abs_mul, abs_of_pos hg0]
        calc |z| * 2 ^ g < 2 ^ (E + 1) * 2 ^ g := mul_lt_mul_of_pos_right h2 hg0
          _ = 2 ^ (E + 1 + g) := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    rw [hz, roundAt_int_mul k _ hk' (by omega), ← hz, hk]

/-- A real below `2^(k-255)` moves by at most `2^(k-53)` units. -/
private theorem rn_abs {z : ℝ} {k : Nat} (h : |z| * S < 2 ^ (k + 1)) :
    |Model.roundAt fmt z - z| * S ≤ 2 ^ ((k : ℤ) - 53) + 1 := by
  have hS := S_pos
  have p0 := two_zpow_pos ((k : ℤ) - 53)
  rcases eq_or_ne z 0 with h0 | h0
  · rw [h0, roundAt_of_onGrid onGrid_zero, sub_zero, abs_zero, zero_mul]; linarith only [p0]
  obtain ⟨E, h1, h2⟩ := exists_binade h0
  have hE : E ≤ (k : ℤ) - 256 := by
    have h3 : (2 : ℝ) ^ (E + 256) < 2 ^ ((k : ℤ) + 1) := by
      rw [zpow_add₀ (by norm_num), ← S_zpow]
      refine (mul_le_mul_of_nonneg_right h1 hS.le).trans_lt ?_
      exact_mod_cast h
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega
  by_cases hE' : -1021 ≤ E
  · obtain ⟨h3, -⟩ := round_near z E hE' h1 h2
    have h4 := mul_le_mul_of_nonneg_right h3 hS.le
    have h5 : (2 : ℝ) ^ (E - 53) * S ≤ 2 ^ ((k : ℤ) - 53) := by
      rw [S_zpow, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [h4, h5]
  · have h3 := roundAt_err z
    have h4 : |z| ≤ 2 ^ (-1021 : ℤ) :=
      h2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have h5 : |Model.roundAt fmt z - z| ≤ 2 ^ (-256 : ℤ) := by
      have a1 : u * |z| ≤ 2 ^ (-1021 : ℤ) := by
        have : u ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
        exact (mul_le_of_le_one_left (abs_nonneg z) this).trans h4
      have a2 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-257 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have a3 : η ≤ 2 ^ (-257 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have a4 : (2 : ℝ) ^ (-256 : ℤ) = 2 ^ (-257 : ℤ) + 2 ^ (-257 : ℤ) := by
        rw [show (-256 : ℤ) = -257 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
      linarith only [h3, a1, a2, a3, a4]
    have h6 := mul_le_mul_of_nonneg_right h5 hS.le
    rw [S_zpow, ← zpow_add₀ (by norm_num), show (-256 : ℤ) + 256 = 0 by norm_num, zpow_zero,
      ← S_zpow] at h6
    linarith only [h6, p0]

private theorem two_pow_1200 : (2 : ℝ) ^ (1200 : ℕ) = 2 ^ (944 : ℤ) * S := by
  rw [S_zpow, ← zpow_add₀ (by norm_num), ← zpow_natCast]; norm_num

/-- The value is below `2^944`. -/
private theorem size_le (ok : c.Ok ρ) (h : a.Holds ρ z Z) (hB : a.m + a.e ≤ 2 ^ 1200) :
    |z| ≤ 2 ^ (944 : ℤ) := by
  have h1 := h.val_le
  have h2 : ((a.m : ℝ) + a.e) ≤ 2 ^ (1200 : ℕ) := by exact_mod_cast hB
  have h3 : ((a.m : ℝ) + a.e) * ρ ^ a.p ≤ (a.m + a.e) * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ ok.nonneg ok.le_one)
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [two_pow_1200] at h2
  exact le_of_mul_le_mul_right (by linarith only [h1, h2, h3]) S_pos

private theorem pow944 : (2 : ℝ) ^ (944 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
  zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem delta_spec (ok : c.Ok ρ) (h : a.Holds ρ z Z) (hL : 256 + c.L * a.p ≤ 900) :
    |Model.roundAt fmt z - z| * S ≤ a.delta * ρ ^ a.p := by
  have hS := S_pos
  have hv := h.val_le
  unfold AV.delta
  split_ifs with hp
  · rw [hp, pow_zero, mul_one] at hv ⊢
    have h3 : |z| * S < 2 ^ (Nat.log2 (a.m + a.e) + 1) := by
      have : a.m + a.e < 2 ^ (Nat.log2 (a.m + a.e) + 1) := Nat.lt_log2_self
      exact hv.trans_lt (by exact_mod_cast this)
    have h4 := rn_abs h3
    have h5 := le_div (2 ^ Nat.log2 (a.m + a.e)) (d := 2 ^ 53) (by norm_num)
    rw [← Nat.shiftRight_eq_div_pow] at h5
    have h6 : (2 : ℝ) ^ ((Nat.log2 (a.m + a.e) : ℤ) - 53) =
        ((2 ^ Nat.log2 (a.m + a.e) : ℕ) : ℝ) / 2 ^ 53 := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast]; push_cast; norm_num
    rw [h6] at h4
    generalize ((2 ^ Nat.log2 (a.m + a.e) : ℕ) : ℝ) = A at h4 h5
    push_cast at h5 ⊢
    linarith only [h4, h5]
  · rcases pow_low ok hL with h0 | h0
    · rw [h0, mul_zero] at hv ⊢
      have hz : z = 0 := by
        by_contra hz
        exact absurd (mul_pos (abs_pos.2 hz) hS) (not_lt.2 hv)
      rw [hz, roundAt_of_onGrid onGrid_zero]; simp
    · have h1 := mul_le_mul_of_nonneg_right (roundAt_err z) hS.le
      have h2 : η * S ≤ 2 ^ (-644 : ℤ) := by
        rw [S_zpow, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h5 := le_div (a.m + a.e) (d := 2 ^ 53) (by norm_num)
      rw [← Nat.shiftRight_eq_div_pow] at h5
      have h7 := mul_le_mul_of_nonneg_right h5 (pow_nonneg ok.nonneg a.p)
      rw [u_eq] at h1
      push_cast at h7 ⊢
      generalize η = t at h1 h2
      generalize (2 : ℝ) ^ (-644 : ℤ) = t' at h0 h2
      generalize (((a.m + a.e) >>> 53 : ℕ) : ℝ) = q at h7 ⊢
      generalize ρ ^ a.p = y at *
      have h8 : |z| * S ≤ (q + 1) * 9007199254740992 * y := hv.trans h7
      linarith only [h0, h1, h2, h8]

private theorem rnd_holds (ok : c.Ok ρ) (h : a.Holds ρ z Z) (hr : a.rnd c = some r) :
    |z| ≤ 2 ^ (944 : ℤ) ∧ r.Holds ρ (Model.roundAt fmt z) Z ∧
      r.p = a.p ∧ r.m = a.m ∧ r.l = a.l ∧ r.g = min a.g 1074 := by
  have hS := S_pos
  have hrp := pow_nonneg ok.nonneg a.p
  have grid : min a.g 1074 < 1074 → ∃ k : ℤ, Model.roundAt fmt z * 2 ^ (min a.g 1074) = k :=
    fun hg => by
      have hg' : a.g < 1074 := by omega
      rw [min_eq_left hg'.le]; exact rn_grid hg' (h.g hg')
  have p944 : (1 : ℝ) ≤ 2 ^ (944 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  unfold AV.rnd at hr
  split_ifs at hr with h1 h2
  · -- exact
    obtain rfl := Option.some.inj hr
    have key : |z| ≤ 2 ^ (944 : ℤ) ∧ Model.roundAt fmt z = z := by
      rcases h1 with h1 | ⟨hg, h1⟩
      · obtain ⟨rfl, -⟩ := h.of_zero h1
        exact ⟨by rw [abs_zero]; linarith only [p944], roundAt_of_onGrid onGrid_zero⟩
      · obtain ⟨k, hk⟩ := h.g hg
        have h3 := (lower_holds ok (.inr (Nat.zero_le _)) h).val_le
        rw [lower_p, pow_zero, mul_one] at h3
        have h4 : (((a.lower c 0).m : ℝ) + (a.lower c 0).e) * 2 ^ a.g ≤ 2 ^ 53 * S := by
          rw [Nat.shiftLeft_eq] at h1
          have : (((a.lower c 0).m : ℝ) + (a.lower c 0).e) * 2 ^ a.g ≤ 2 ^ (53 + 256) := by
            exact_mod_cast h1
          rwa [pow_add, ← S_eq] at this
        have hg0 : (0 : ℝ) < 2 ^ a.g := by positivity
        have h5 : |z| * 2 ^ a.g ≤ 2 ^ 53 := by
          refine le_of_mul_le_mul_right ?_ hS
          have := mul_le_mul_of_nonneg_right h3 hg0.le
          linarith only [this, h4]
        have hz : z = k * 2 ^ (-(a.g : ℤ)) := by
          rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, eq_div_iff hg0.ne', hk]
        have hk' : |k| ≤ 2 ^ 53 := by
          have : |(k : ℝ)| ≤ 2 ^ 53 := by rw [← hk, abs_mul, abs_of_pos hg0]; exact h5
          rw [← Int.cast_abs] at this; exact_mod_cast this
        refine ⟨?_, ?_⟩
        · have : |z| * 1 ≤ |z| * 2 ^ a.g :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (abs_nonneg _)
          have h6 : (2 : ℝ) ^ (53 : ℕ) ≤ 2 ^ (944 : ℤ) := by
            rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          linarith only [this, h5, h6]
        · rw [hz]; exact roundAt_of_onGrid (onGrid_of_int_le k _ hk' (by omega))
    refine ⟨key.1, ⟨h.m, h.l, ?_, grid⟩, rfl, rfl, rfl, rfl⟩
    rw [key.2]; exact h.e
  · obtain rfl := Option.some.inj hr
    obtain ⟨hB, hL⟩ := h2
    refine ⟨size_le ok h hB, ⟨h.m, h.l, ?_, grid⟩, rfl, rfl, rfl, rfl⟩
    have he := h.e
    have tri : |Model.roundAt fmt z - Z| * S ≤
        |Model.roundAt fmt z - z| * S + |z - Z| * S := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hS.le
      simpa using abs_add_le (Model.roundAt fmt z - z) (z - Z)
    have := delta_spec ok h hL
    dsimp only
    push_cast
    linarith only [he, tri, this]

/-! ## Error-free transformations -/

/-- Fast2Sum of values of any signs. -/
private theorem fast2sum {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (h : val x = 0 ∨ val y = 0 ∨ (|val y| ≤ |val x| ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val x|))
    (hx : |val x| ≤ 2 ^ (944 : ℤ)) (hy : |val y| ≤ 2 ^ (944 : ℤ)) :
    Fin64 (x + y) ∧ Fin64 (y - ((x + y) - x)) ∧
      val (y - ((x + y) - x)) = val x + val y - val (x + y) := by
  have big : 8 * (2 : ℝ) ^ (944 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have one : (1 : ℝ) ≤ 2 ^ (944 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ (944 : ℤ) = T at hx hy big one
  have t0 := abs_add_le (val x) (val y)
  have fs : Fin64 (x + y) := add_fin fx fy (by linarith only [t0, hx, hy, big, one])
  have vs := add_val fs
  have hs : |val (x + y) - (val x + val y)| ≤ T := by
    have h1 := roundAt_err (val x + val y)
    rw [← vs] at h1
    have h2 := η_le
    rw [u_eq] at h1
    linarith only [h1, h2, t0, hx, hy, one]
  have gx := onGrid_val fx
  have gy := onGrid_val fy
  have g1 : OnGrid (val (x + y) - val x) := by
    rcases h with h | h | ⟨h1, h2⟩
    · rw [h, sub_zero]; exact onGrid_val fs
    · rw [vs, h, add_zero, roundAt_of_onGrid gx, sub_self]; exact onGrid_zero
    · have := onGrid_neg (f2s_first_onGrid .nearest gx gy h1 h2)
      rw [neg_sub] at this; rw [vs]; exact this
  have a1 := abs_le.1 hs
  have a2 := abs_le.1 hx
  have a3 := abs_le.1 hy
  have f1 : Fin64 (x + y - x) := sub_fin fs fx (by
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a3.1, a3.2, big, one])
  have v1 := sub_exact f1 g1
  have g2 : OnGrid (val y - val (x + y - x)) := by
    rw [v1, show val y - (val (x + y) - val x) = val x + val y - val (x + y) by ring, vs]
    exact add_err_onGrid gx gy
  have f2 : Fin64 (y - (x + y - x)) := sub_fin fy f1 (by
    rw [v1, abs_le]; constructor <;> linarith only [a1.1, a1.2, big, one])
  exact ⟨fs, f2, by rw [sub_exact f2 g2, v1]; ring⟩

/-- TwoProd of zeros or of values whose exponents add up to at least `-900`. -/
private theorem twoProd {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {i j : Nat} (hij : i + j ≤ 900)
    (hx : val x = 0 ∨ (2 : ℝ) ^ (-(i : ℤ)) ≤ |val x|) (hy : val y = 0 ∨ (2 : ℝ) ^ (-(j : ℤ)) ≤ |val y|)
    (hp : |val x * val y| ≤ 2 ^ (944 : ℤ)) :
    Fin64 (x * y) ∧ Fin64 (ExecFloat.Binary.fma x y (-(x * y))) ∧
      val (ExecFloat.Binary.fma x y (-(x * y))) = val x * val y - val (x * y) := by
  have big : 8 * (2 : ℝ) ^ (944 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have one : (1 : ℝ) ≤ 2 ^ (944 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ (944 : ℤ) = T at hp big one
  have fp : Fin64 (x * y) := mul_fin fx fy (by linarith only [hp, big, one])
  have vp := mul_val fp
  have nf := neg_fin fp
  have nv := val_neg fp
  have hs : |val (x * y) - val x * val y| ≤ T := by
    have h1 := roundAt_err (val x * val y)
    rw [← vp] at h1
    have h2 := η_le
    rw [u_eq] at h1
    linarith only [h1, h2, hp, one]
  have g : OnGrid (val x * val y + val (-(x * y))) := by
    rw [nv, vp, ← sub_eq_add_neg]
    by_cases h0 : val x * val y = 0
    · rw [h0, roundAt_of_onGrid onGrid_zero, sub_zero]; exact onGrid_zero
    · have := onGrid_neg (mul_err_onGrid (onGrid_val fx) (onGrid_val fy)
        (hx.resolve_left (left_ne_zero_of_mul h0)) (hy.resolve_left (right_ne_zero_of_mul h0))
        (by omega))
      rwa [neg_sub] at this
  have ff : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy nf (by
    rw [nv, ← sub_eq_add_neg, abs_sub_comm]; linarith only [hs, big, one])
  exact ⟨fp, ff, by rw [fma_exact ff g, nv]; ring⟩

private theorem twoProd0 {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x * val y = 0) :
    Fin64 (x * y) ∧ Fin64 (ExecFloat.Binary.fma x y (-(x * y))) ∧
      val (ExecFloat.Binary.fma x y (-(x * y))) = val x * val y - val (x * y) := by
  have p : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := (two_zpow_pos _).le
  have fp : Fin64 (x * y) := mul_fin fx fy (by rw [h, abs_zero]; exact p)
  have vp : val (x * y) = 0 := by rw [mul_val fp, h, roundAt_of_onGrid onGrid_zero]
  have e : val x * val y + val (-(x * y)) = 0 := by rw [val_neg fp, vp, h]; ring
  have ff : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) :=
    fma_fin fx fy (neg_fin fp) (by rw [e, abs_zero]; exact p)
  exact ⟨fp, ff, by rw [fma_exact ff (by rw [e]; exact onGrid_zero), e, h, vp, sub_zero]⟩

/-- The two values of an error-free transformation. -/
private theorem split_holds (ok : c.Ok ρ) (h : a.Holds ρ z Z) (hr : a.rnd c = some r) {s : ℝ}
    (hs : s = Model.roundAt fmt z) :
    (AV.mk r.e 0 a.e a.p r.g).Holds ρ (z - s) (Z - s) ∧
      (AV.mk (a.m + r.e) (a.l - r.e) 0 a.p r.g).Holds ρ s s := by
  obtain ⟨-, hR, hp, -, -, hg⟩ := rnd_holds ok h hr
  rw [← hs] at hR
  have hS := S_pos
  have he := hR.e
  rw [hp] at he
  have tri1 : |s| * S ≤ |s - Z| * S + |Z| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    simpa using abs_add_le (s - Z) Z
  have tri2 : |Z| * S ≤ |s - Z| * S + |s| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    have := abs_add_le (Z - s) s
    rwa [sub_add_cancel, abs_sub_comm] at this
  refine ⟨⟨?_, ?_, ?_, fun hg' => ?_⟩, ⟨?_, ?_, ?_, hR.g⟩⟩
  · rw [abs_sub_comm]; exact he
  · dsimp only; rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) hS.le
  · rw [sub_sub_sub_cancel_right]; exact h.e
  · obtain ⟨i, hi⟩ := hR.g hg'
    dsimp only at hg' ⊢
    have ha : a.g < 1074 := by omega
    have e : r.g = a.g := by omega
    obtain ⟨j, hj⟩ := h.g ha
    exact ⟨j - i, by rw [sub_mul, hi, e, hj]; push_cast; rfl⟩
  · dsimp only; push_cast; linarith only [tri1, he, h.m]
  · exact sub_mul_le (by linarith only [tri2, he, h.l]) (mul_nonneg (abs_nonneg _) hS.le)
  · simp

/-- A value is zero or at least `2^-low`. -/
private theorem low_holds (ok : c.Ok ρ) (h : a.Holds ρ z Z) (hl : a.low c ≤ 900) :
    z = 0 ∨ (2 : ℝ) ^ (-(a.low c : ℤ)) ≤ |z| := by
  have hS := S_pos
  have grid : a.g < 1074 → z = 0 ∨ (2 : ℝ) ^ (-(a.g : ℤ)) ≤ |z| := fun hg => by
    obtain ⟨k, hk⟩ := h.g hg
    have hg0 : (0 : ℝ) < 2 ^ a.g := by positivity
    rcases eq_or_ne k 0 with rfl | hk0
    · left; simpa [hg0.ne'] using hk
    · right
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [← hk, abs_mul, abs_of_pos hg0] at h1
      rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ hg0]; exact h1
  unfold AV.low at hl ⊢
  split_ifs at hl ⊢ with he
  · rcases min_choice a.g (256 + c.L * a.p) with hm | hm <;> rw [hm] at hl ⊢
    · exact grid (by omega)
    · have h1 := h.le_val
      have h2 := h.val_le
      have he' : (a.e : ℝ) + 1 ≤ a.l := by exact_mod_cast he
      have r0 := pow_nonneg ok.nonneg a.p
      have key : ρ ^ a.p = 0 ∨ (2 : ℝ) ^ (-(c.L * a.p : ℕ) : ℤ) ≤ ρ ^ a.p := by
        rcases ok.low with h0 | h0
        · rcases Nat.eq_zero_or_pos a.p with hp | hp
          · right; rw [hp]; simp
          · left; rw [h0, zero_pow hp.ne']
        · right
          have := one_le_pow₀ (n := a.p) h0
          rw [mul_pow, ← pow_mul] at this
          rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]; exact this
      rcases key with h0 | h0
      · left
        rw [h0, mul_zero] at h2
        by_contra hz
        exact absurd (mul_pos (abs_pos.2 hz) hS) (not_lt.2 h2)
      · right
        refine le_of_mul_le_mul_right ?_ hS
        have h3 := mul_le_mul_of_nonneg_right he' r0
        have e : (2 : ℝ) ^ (-((256 + c.L * a.p : ℕ) : ℤ)) * S = 2 ^ (-(c.L * a.p : ℕ) : ℤ) := by
          rw [S_zpow, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
        rw [e]; linarith only [h0, h1, h3]
  · exact grid (by omega)

/-! ## Operands -/

private theorem goods_get : ∀ {as : List AV} {xs : List Binary64} {Xs : List ℝ}, Goods ρ as xs Xs →
    ∀ {i : Nat} {a : AV}, as[i]? = some a → a.Good ρ (xs.getD i (word 0)) (Xs.getD i 0)
  | a :: as, x :: xs, X :: Xs, h, 0, _, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact h.1
  | a :: as, x :: xs, X :: Xs, h, i + 1, _, hi => by
    simp only [List.getElem?_cons_succ] at hi
    exact goods_get h.2 hi
  | [], _, _, _, _, _, hi => by simp at hi

private theorem word_zero : Fin64 (word 0) ∧ val (word 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem cst_good (w : Nat) (h : cst w = some a) : a.Good ρ (word w) (val (word w)) := by
  have hS := S_pos
  unfold cst at h
  split_ifs at h with h0
  · obtain rfl := Option.some.inj h
    subst h0
    obtain ⟨f, v⟩ := word_zero
    refine ⟨f, ?_⟩
    rw [v]
    exact ⟨by simp, by simp, by simp, fun _ => ⟨0, by simp⟩⟩
  · dsimp only at h
    split_ifs at h with hc
    obtain ⟨hw, hE0, hE, ht⟩ := hc
    obtain rfl := Option.some.inj h
    set E := w / 2 ^ 52 % 2048 with hEd
    set M := 2 ^ 52 + w % 2 ^ 52 with hMd
    set t := Nat.log2 (Nat.gcd M (2 ^ 52))
    have hsplit : (if decide (2 ^ 63 ≤ w) then 2 ^ 63 else 0) + E * 2 ^ 52 + w % 2 ^ 52 = w := by
      by_cases hs : 2 ^ 63 ≤ w <;> simp only [hs, decide_true, decide_false, ite_true] <;>
        simp <;> omega
    obtain ⟨f, v⟩ := val_ofNatBits_normal (decide (2 ^ 63 ≤ w)) E (w % 2 ^ 52) hE0 hE
      (Nat.mod_lt _ (by norm_num))
    rw [hsplit, ← hMd] at v
    rw [hsplit] at f
    have hav : |val (word w)| * S * 2 ^ 819 = ((M * 2 ^ E : ℕ) : ℝ) := by
      rw [v, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
      have : |(if decide (2 ^ 63 ≤ w) = true then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
      rw [this, one_mul, S_zpow]; push_cast
      rw [mul_assoc, mul_assoc, ← zpow_natCast (2 : ℝ) 819, ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num), ← zpow_natCast]
      congr 2; push_cast; ring
    refine ⟨f, ⟨?_, ?_, by simp, fun _ => ?_⟩⟩
    · dsimp only; rw [pow_zero, mul_one]
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 819)
      rw [hav]; exact up_spec _ _
    · dsimp only; rw [pow_zero, mul_one]
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 819)
      rw [hav]; exact dn_spec _ _
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ht
      refine ⟨(if decide (2 ^ 63 ≤ w) = true then (-1 : ℤ) else 1) * q *
        2 ^ (E + t + (1075 - (E + t)) - 1075), ?_⟩
      dsimp only
      rw [v, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat]
      rw [← zpow_natCast (2 : ℝ) t, ← zpow_natCast (2 : ℝ) (1075 - (E + t)),
        ← zpow_natCast (2 : ℝ) (E + t + (1075 - (E + t)) - 1075)]
      have e : ((E + t + (1075 - (E + t)) - 1075 : ℕ) : ℤ) =
          (t : ℤ) + ((E : ℤ) - 1075) + ((1075 - (E + t) : ℕ) : ℤ) := by omega
      rw [e, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
      split_ifs <;> push_cast <;> ring

/-- A constant that stands for a real close to it. -/
theorem cstE_good {w e : Nat} (h : cstE w e = some a) {X : ℝ} (hX : |val (word w) - X| * S ≤ e) :
    a.Good ρ (word w) X := by
  unfold cstE at h
  obtain ⟨a', h', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨f, H⟩ := cst_good (ρ := ρ) w h'
  have hS := S_pos
  have hp : a'.p = 0 := by
    unfold cst at h'; split_ifs at h'
    · obtain rfl := Option.some.inj h'; rfl
    · dsimp only at h'; split_ifs at h'; obtain rfl := Option.some.inj h'; rfl
  obtain ⟨m, l, -, g⟩ := H
  rw [hp, pow_zero, mul_one] at m l
  have tri1 : |X| * S ≤ |val (word w) - X| * S + |val (word w)| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    have := abs_add_le (X - val (word w)) (val (word w))
    rwa [sub_add_cancel, abs_sub_comm] at this
  have tri2 : |val (word w)| * S ≤ |val (word w) - X| * S + |X| * S := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hS.le
    simpa using abs_add_le (val (word w) - X) X
  refine ⟨f, ⟨?_, ?_, ?_, g⟩⟩ <;> dsimp only <;> rw [hp, pow_zero, mul_one]
  · push_cast; linarith only [tri1, m, hX]
  · have := sub_mul_le (x := a'.l) (y := e) (r := 1) (v := |X| * S)
      (by linarith only [tri2, l, hX]) (mul_nonneg (abs_nonneg _) hS.le)
    rwa [mul_one] at this
  · exact hX

private theorem arg_good {as : List AV} {xs : List Binary64} {Xs : List ℝ} (h : Goods ρ as xs Xs)
    {x : Arg} (hx : x.av as = some a) : a.Good ρ (x.get xs) (x.ideal Xs) := by
  cases x with
  | v i => exact goods_get h hx
  | n i =>
    obtain ⟨f, H⟩ := goods_get h (i := i) hx
    refine ⟨neg_fin f, ?_⟩
    rw [show val ((Arg.n i).get xs) = -val (xs.getD i (word 0)) from val_neg f]
    exact H.neg
  | c w => exact cst_good w hx

/-! ## Operations -/

private theorem sum2_cond (ok : c.Ok ρ) (ha : a.Holds ρ z Z) (hb : b.Holds ρ w W)
    (h : a.zero ∨ b.zero ∨ (b.lower c (a.com b)).m + (b.lower c (a.com b)).e +
      (a.lower c (a.com b)).e + 1 ≤ (a.lower c (a.com b)).l) (hL : 256 + c.L * a.com b ≤ 900) :
    z = 0 ∨ w = 0 ∨ (|w| ≤ |z| ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |z|) := by
  have hS := S_pos
  rcases h with h | h | h
  · exact .inl (ha.of_zero h).1
  · exact .inr (.inl (hb.of_zero h).1)
  have La := lower_holds ok (com_left a b) ha
  have Lb := lower_holds ok (com_right a b) hb
  have h1 := La.le_val
  have h2 := Lb.val_le
  have h3 := La.val_le
  rw [lower_p] at h1 h2 h3
  have r0 := pow_nonneg ok.nonneg (a.com b)
  have h' : (((b.lower c (a.com b)).m : ℝ) + (b.lower c (a.com b)).e +
      (a.lower c (a.com b)).e + 1) * ρ ^ a.com b ≤ (a.lower c (a.com b)).l * ρ ^ a.com b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) r0
  rcases pow_low ok hL with h0 | h0
  · left
    rw [h0, mul_zero] at h3
    by_contra hz
    exact absurd (mul_pos (abs_pos.2 hz) hS) (not_lt.2 h3)
  · right; right
    refine ⟨le_of_mul_le_mul_right (by linarith only [h1, h2, h', r0]) hS, ?_⟩
    refine le_of_mul_le_mul_right ?_ hS
    have h4 : (0 : ℝ) ≤ ((b.lower c (a.com b)).m + (b.lower c (a.com b)).e) * ρ ^ a.com b :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) r0
    have h5 : (2 : ℝ) ^ (-1000 : ℤ) * S ≤ 2 ^ (-644 : ℤ) := by
      rw [S_zpow, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h0, h1, h', h4, h5]

private theorem op_good (ok : c.Ok ρ) {as rs : List AV} {xs : List Binary64} {Xs : List ℝ}
    (h : Goods ρ as xs Xs) (o : Op) (hr : o.av c as = some rs) :
    Goods ρ rs (o.eval xs) (o.ideal xs Xs) := by
  cases o <;> simp only [Op.av, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hr
  case mul x y =>
    obtain ⟨a, ha, b, hb, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨hz, H, -⟩ := rnd_holds ok (mulX_holds ok Ha Hb) hr
    have f := mul_fin fa fb (hz.trans pow944)
    exact ⟨⟨f, by rw [mul_val f]; exact H⟩, trivial⟩
  case add x y =>
    obtain ⟨a, ha, b, hb, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨hz, H, -⟩ := rnd_holds ok (addX_holds ok Ha Hb) hr
    have f := add_fin fa fb (hz.trans pow944)
    exact ⟨⟨f, by rw [add_val f]; exact H⟩, trivial⟩
  case sub x y =>
    obtain ⟨a, ha, b, hb, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨hz, H, -⟩ := rnd_holds ok (addX_holds ok Ha Hb.neg) hr
    rw [← sub_eq_add_neg] at hz
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at H
    have f := sub_fin fa fb (hz.trans pow944)
    exact ⟨⟨f, by rw [sub_val f]; exact H⟩, trivial⟩
  case fma x y z =>
    obtain ⟨a, ha, b, hb, d, hd, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨fd, Hd⟩ := arg_good h hd
    obtain ⟨hz, H, -⟩ := rnd_holds ok (addX_holds ok (mulX_holds ok Ha Hb) Hd) hr
    have f := fma_fin fa fb fd (hz.trans pow944)
    exact ⟨⟨f, by rw [fma_val f]; exact H⟩, trivial⟩
  case div x y =>
    obtain ⟨a, ha, b, hb, q, hq, r, hr, rfl⟩ := hr
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    obtain ⟨h0, Hq⟩ := divX_holds ok Ha Hb hq
    obtain ⟨hz, H, -⟩ := rnd_holds ok Hq hr
    have f := div_fin fa fb h0 (hz.trans pow944)
    exact ⟨⟨f, by rw [div_val fb f]; exact H⟩, trivial⟩
  case sum2 x y =>
    obtain ⟨a, ha, b, hb, r, hr, hc⟩ := hr
    split_ifs at hc with hc'
    obtain rfl := Option.some.inj hc
    obtain ⟨hc, hB, hL⟩ := hc'
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    have La := lower_holds ok (com_left a b) Ha
    have Lb := lower_holds ok (com_right a b) Hb
    obtain ⟨fs, ft, vt⟩ := fast2sum fa fb (sum2_cond ok Ha Hb hc hL)
      (size_le ok La (by omega)) (size_le ok Lb (by omega))
    obtain ⟨H1, H2⟩ := split_holds ok (addX_holds ok Ha Hb) hr (add_val fs)
    exact ⟨⟨ft, by rw [vt]; exact H1⟩, ⟨fs, H2⟩, trivial⟩
  case prod2 x y =>
    obtain ⟨a, ha, b, hb, r, hr, hc⟩ := hr
    split_ifs at hc with hc'
    obtain rfl := Option.some.inj hc
    obtain ⟨hB, hc⟩ := hc'
    obtain ⟨fa, Ha⟩ := arg_good h ha
    obtain ⟨fb, Hb⟩ := arg_good h hb
    have Hp := mulX_holds ok Ha Hb
    have hz := size_le ok Hp hB
    obtain ⟨fs, ft, vt⟩ : Fin64 (x.get xs * y.get xs) ∧
        Fin64 (ExecFloat.Binary.fma (x.get xs) (y.get xs) (-(x.get xs * y.get xs))) ∧
        val (ExecFloat.Binary.fma (x.get xs) (y.get xs) (-(x.get xs * y.get xs))) =
          val (x.get xs) * val (y.get xs) - val (x.get xs * y.get xs) := by
      rcases hc with h0 | h0 | hl
      · exact twoProd0 fa fb (by rw [(Ha.of_zero h0).1, zero_mul])
      · exact twoProd0 fa fb (by rw [(Hb.of_zero h0).1, mul_zero])
      · exact twoProd fa fb hl (low_holds ok Ha (by omega)) (low_holds ok Hb (by omega)) hz
    obtain ⟨H1, H2⟩ := split_holds ok Hp hr (mul_val fs)
    exact ⟨⟨ft, by rw [vt]; exact H1⟩, ⟨fs, H2⟩, trivial⟩

private theorem goods_append : ∀ {as bs : List AV} {xs ys : List Binary64} {Xs Ys : List ℝ},
    Goods ρ as xs Xs → Goods ρ bs ys Ys → Goods ρ (as ++ bs) (xs ++ ys) (Xs ++ Ys)
  | [], _, [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, _ :: _, _, h, h' => ⟨h.1, goods_append h.2 h'⟩

/-- **The computed bounds hold.** -/
theorem absRun_good (ok : c.Ok ρ) : ∀ (os : List Op) {as rs : List AV} {xs : List Binary64}
    {Xs : List ℝ}, Goods ρ as xs Xs → absRun c os as = some rs →
      Goods ρ rs (run os xs) (irun os xs Xs)
  | [], _, _, _, _, h, hr => by
    obtain rfl := Option.some.inj hr; exact h
  | o :: os, as, rs, xs, Xs, h, hr => by
    simp only [absRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨bs, hb, hr⟩ := hr
    exact absRun_good ok os (goods_append (op_good ok h o hb) h) hr

/-- The bounds of the latest value. -/
theorem absRun_last (ok : c.Ok ρ) {os : List Op} {as rs : List AV} {xs : List Binary64}
    {Xs : List ℝ} (h : Goods ρ as xs Xs) (hr : absRun c os as = some (a :: rs)) :
    a.Good ρ ((run os xs).getD 0 (word 0)) ((irun os xs Xs).getD 0 0) :=
  goods_get (absRun_good ok os h hr) (i := 0) rfl

end Mathri.IR.SL
