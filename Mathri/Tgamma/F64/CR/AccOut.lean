/-
The output cell of the accurate path of `tgamma`: `tgCellA_spec`, `tgCellA_ne_und`.

`|Γ(x)| = G ≈ N·c` with `N = 2^256 + R`, `c = 2^(ie' - 2304)`, within `2^-127·G`, far closer than
the TMD axiom's `2^-121·G`, so the cell of `N·c` found by the margin test is that of `G`.
-/
module

public import Mathri.Tgamma.F64.CR.Acc
public import Mathri.Lgamma.F64.CR.AccOut
import Mathri.Log2.F64.CR.AccKernel
import Mathri.Pow.F64.CR.AccExp

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Lgamma

set_option exponentiation.threshold 2500
set_option maxRecDepth 20000

private theorem iln2W_eq : iln2W =
    83526336458424194121492813280623765993638341316565525075423201372268130284103 := by
  decide +kernel

/-- `iln2W·log 2` is `2^255` within `2`. -/
private theorem iln2W_log2 : |(iln2W : ℝ) * Real.log 2 - 2 ^ 255| ≤ 2 := by
  obtain ⟨h1, h2⟩ := Mathri.Log2.ln2_mem3
  have e := iln2W_eq
  have w0 : (0 : ℝ) ≤ (iln2W : ℝ) := by rw [e]; norm_num
  have l1 := mul_le_mul_of_nonneg_left h1 w0
  have l2 := mul_le_mul_of_nonneg_left h2 w0
  have q1 : (2 : ℝ) ^ 255 - 2 ≤ (iln2W : ℝ) * (Mathri.Log2.ln2L3 : ℝ) := by
    rw [e]; unfold Mathri.Log2.ln2L3; push_cast; norm_num
  have q2 : (iln2W : ℝ) * (Mathri.Log2.ln2H3 : ℝ) ≤ 2 ^ 255 + 2 := by
    rw [e]; unfold Mathri.Log2.ln2H3; push_cast; norm_num
  rw [abs_le]
  constructor <;> linarith only [l1, l2, q1, q2]

/-- The exponent `W = 2^(Toff/2^256 - 2048)` of `tgToff` is `G` within `2^-128·G`. -/
private theorem tg_W {V : ℤ} {G : ℝ} (hG : 0 < G)
    (hV : |(V : ℝ) / 2 ^ 192 - Real.log G| ≤ 1 / 2 ^ 130) (hL : |(V : ℝ)| < 2 ^ 202) :
    |(2 : ℝ) ^ ((tgToff V : ℝ) / 2 ^ 256 - 2048) - G| ≤ G / 2 ^ 128 := by
  set q : ℤ := V * iln2W / 2 ^ 191 with hq
  set y : ℝ := (V : ℝ) * (iln2W : ℝ) / 2 ^ 191 / 2 ^ 256 with hy
  have hVz : |V| < 2 ^ 202 := by exact_mod_cast hL
  have hi0 : 0 ≤ iln2W := by rw [iln2W_eq]; norm_num
  have hi2 : iln2W ≤ 2 ^ 256 := by rw [iln2W_eq]; norm_num
  have hfl : (q : ℝ) / 2 ^ 256 ≤ y ∧ y - 1 / 2 ^ 256 ≤ (q : ℝ) / 2 ^ 256 := by
    have d1 := Int.ediv_mul_le (V * iln2W) (show (2 : ℤ) ^ 191 ≠ 0 by positivity)
    have d2 := Int.lt_ediv_add_one_mul_self (V * iln2W) (show (0 : ℤ) < 2 ^ 191 by positivity)
    have d1' : (q : ℝ) * 2 ^ 191 ≤ (V : ℝ) * (iln2W : ℝ) := by
      rw [← hq] at d1; exact_mod_cast d1
    have d2' : (V : ℝ) * (iln2W : ℝ) < ((q : ℝ) + 1) * 2 ^ 191 := by
      rw [← hq] at d2; exact_mod_cast d2
    have u1 : (q : ℝ) ≤ (V : ℝ) * (iln2W : ℝ) / 2 ^ 191 := by
      rw [le_div_iff₀ (by positivity)]; exact d1'
    have u2 : (V : ℝ) * (iln2W : ℝ) / 2 ^ 191 ≤ (q : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]; exact d2'.le
    constructor
    · exact div_le_div_of_nonneg_right u1 (by positivity)
    · rw [hy, div_sub_div_same]
      exact div_le_div_of_nonneg_right (by linarith only [u2]) (by positivity)
  have hqb : -(2048 * 2 ^ 256) ≤ q := by
    have h1 := abs_lt.1 hVz
    have h2 : -(2 ^ 202 * 2 ^ 256) ≤ V * iln2W := by
      have := mul_le_mul_of_nonneg_left hi2 (show (0 : ℤ) ≤ 2 ^ 202 by positivity)
      have h3 := mul_le_mul_of_nonneg_right h1.1.le hi0
      linarith only [this, h3]
    rw [hq, Int.le_ediv_iff_mul_le (by positivity)]
    have : (2 : ℤ) ^ 202 * 2 ^ 256 ≤ 2048 * 2 ^ 256 * 2 ^ 191 := by norm_num
    omega
  have hT : ((tgToff V : ℕ) : ℝ) / 2 ^ 256 - 2048 = (q : ℝ) / 2 ^ 256 := by
    have e : (((tgToff V : ℕ) : ℤ)) = q + 2048 * 2 ^ 256 := by
      unfold tgToff
      rw [← hq]
      exact Int.toNat_of_nonneg (by omega)
    have e' : ((tgToff V : ℕ) : ℝ) = (q : ℝ) + 2048 * 2 ^ 256 := by exact_mod_cast e
    rw [e']; field_simp; ring
  rw [hT]
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  set d : ℝ := (q : ℝ) / 2 ^ 256 * Real.log 2 - Real.log G with hd
  have hWG : (2 : ℝ) ^ ((q : ℝ) / 2 ^ 256) = G * Real.exp d := by
    rw [Real.rpow_def_of_pos (by norm_num), hd, Real.exp_sub, Real.exp_log hG]
    rw [mul_comm (Real.log 2)]
    field_simp
  have hVb : |(V : ℝ) / 2 ^ 192| ≤ 2 ^ 10 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192), div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 202 = 2 ^ 10 * 2 ^ 192 := by norm_num
    linarith only [hL, this]
  have e1 : |y * Real.log 2 - (V : ℝ) / 2 ^ 192| ≤ 1 / 2 ^ 243 := by
    have e : y * Real.log 2 - (V : ℝ) / 2 ^ 192 =
        (V : ℝ) / 2 ^ 192 * ((iln2W : ℝ) * Real.log 2 - 2 ^ 255) / 2 ^ 255 := by
      rw [hy]; field_simp
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 255),
      div_le_iff₀ (by positivity)]
    have m := mul_le_mul hVb iln2W_log2 (abs_nonneg _) (by positivity)
    have n : (2 : ℝ) ^ 10 * 2 ≤ 1 / 2 ^ 243 * 2 ^ 255 := by norm_num
    linarith only [m, n]
  have e2 : |(q : ℝ) / 2 ^ 256 * Real.log 2 - y * Real.log 2| ≤ 1 / 2 ^ 256 := by
    have h1 : |(q : ℝ) / 2 ^ 256 - y| ≤ 1 / 2 ^ 256 :=
      abs_le.2 ⟨by linarith only [hfl.2], by
        have : (0 : ℝ) ≤ 1 / 2 ^ 256 := by positivity
        linarith only [hfl.1, this]⟩
    rw [← sub_mul, abs_mul, abs_of_pos hl2]
    exact (mul_le_mul h1 hl21.le hl2.le (by positivity)).trans_eq (mul_one _)
  have hd1 : |d| ≤ 1 / 2 ^ 129 := by
    have a1 := abs_sub_le ((q : ℝ) / 2 ^ 256 * Real.log 2) (y * Real.log 2) (Real.log G)
    have a2 := abs_sub_le (y * Real.log 2) ((V : ℝ) / 2 ^ 192) (Real.log G)
    have n : (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 243 + 1 / 2 ^ 130 ≤ 1 / 2 ^ 129 := by norm_num
    rw [hd]
    linarith only [a1, a2, e1, e2, hV, n]
  have he := Real.abs_exp_sub_one_le (x := d) (hd1.trans (by norm_num))
  rw [hWG, show G * Real.exp d - G = G * (Real.exp d - 1) by ring, abs_mul, abs_of_pos hG]
  have : |Real.exp d - 1| ≤ 1 / 2 ^ 128 := by
    have n : (2 : ℝ) * (1 / 2 ^ 129) = 1 / 2 ^ 128 := by norm_num
    linarith only [he, hd1, n]
  exact (mul_le_mul_of_nonneg_left this hG.le).trans_eq (by ring)

/-- `N·c` is `G` within `2^-127·G`, `N = 2^256 + paExp D T`, `c = 2^(T/2^256 - 2304)`. -/
private theorem tg_Nc {D : Pow.PAccData} (hD : Pow.PAccOK D) {V : ℤ} {G : ℝ} (hG : 0 < G)
    (hV : |(V : ℝ) / 2 ^ 192 - Real.log G| ≤ 1 / 2 ^ 130) (hL : |(V : ℝ)| < 2 ^ 202) :
    |((2 ^ 256 + Pow.paExp D (tgToff V) : ℕ) : ℝ) *
        2 ^ (((tgToff V / 2 ^ 256 : ℕ) : ℤ) - 2304) - G| ≤ G / 2 ^ 127 ∧
      2 ^ 256 + Pow.paExp D (tgToff V) < 2 ^ 257 := by
  have hW := tg_W hG hV hL
  set T := tgToff V with hTd
  obtain ⟨p1, p2⟩ := Pow.paExp_spec hD T
  set R := Pow.paExp D T with hR
  set ie := T / 2 ^ 256 with hie
  set f : ℝ := ((T % 2 ^ 256 : ℕ) : ℝ) / 2 ^ 256 with hf
  have hf1 : f < 1 := by
    rw [hf, div_lt_one (by positivity)]
    exact_mod_cast Nat.mod_lt _ (by positivity : 0 < 2 ^ 256)
  have hf0 : 0 ≤ f := by rw [hf]; positivity
  have h2f : (2 : ℝ) ^ f < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hf1
    rwa [Real.rpow_one] at this
  have hN : ((2 ^ 256 + R : ℕ) : ℝ) = 2 ^ 256 + (R : ℝ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  swap
  · have h1 : (2 : ℝ) ^ 256 + (R : ℝ) < 2 ^ 257 := by
      have := mul_lt_mul_of_pos_left h2f (by positivity : (0 : ℝ) < 2 ^ 256)
      have n : (2 : ℝ) ^ 256 * 2 = 2 ^ 257 := by norm_num
      linarith only [this, n, p2]
    exact_mod_cast h1
  set c : ℝ := (2 : ℝ) ^ ((ie : ℤ) - 2304) with hc
  have hc0 : 0 < c := zpow_pos (by norm_num) _
  set W : ℝ := (2 : ℝ) ^ ((T : ℝ) / 2 ^ 256 - 2048) with hWd
  have hW0 : 0 < W := Real.rpow_pos_of_pos (by norm_num) _
  have hsplit : (T : ℝ) / 2 ^ 256 - 2048 = (((ie : ℤ) - 2048 : ℤ) : ℝ) + f := by
    have h : (T : ℝ) = 2 ^ 256 * (ie : ℝ) + ((T % 2 ^ 256 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod T (2 ^ 256)).symm
    rw [hf, h]; push_cast; field_simp; ring
  have hWc : W = 2 ^ 256 * (2 : ℝ) ^ f * c := by
    have h1 : (2 : ℝ) ^ ((ie : ℤ) - 2048) = 2 ^ 256 * c := by
      rw [hc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    rw [hWd, hsplit, Real.rpow_add (by norm_num), Real.rpow_intCast, h1]
    ring
  have hcW : 2 ^ 256 * c ≤ W := by
    have : (1 : ℝ) ≤ 2 ^ f := Real.one_le_rpow (by norm_num) hf0
    have h2 : (2 : ℝ) ^ 256 * 1 ≤ 2 ^ 256 * 2 ^ f :=
      mul_le_mul_of_nonneg_left this (by positivity)
    rw [mul_one] at h2
    rw [hWc]
    exact mul_le_mul_of_nonneg_right h2 hc0.le
  have u1 : ((2 ^ 256 + R : ℕ) : ℝ) * c ≤ W := by
    rw [hN, hWc]
    exact mul_le_mul_of_nonneg_right p2 hc0.le
  have u2 : W - 19 * c ≤ ((2 ^ 256 + R : ℕ) : ℝ) * c := by
    have := mul_le_mul_of_nonneg_right p1 hc0.le
    rw [hN, hWc]
    linarith only [this]
  have h19 : 19 * c ≤ W / 2 ^ 250 := by
    rw [le_div_iff₀ (by positivity)]
    have n : (19 : ℝ) * 2 ^ 250 ≤ 2 ^ 256 := by norm_num
    have := mul_le_mul_of_nonneg_right n hc0.le
    linarith only [this, hcW]
  have hWG := (abs_le.1 hW)
  have h1 : |((2 ^ 256 + R : ℕ) : ℝ) * c - W| ≤ W / 2 ^ 250 := by
    have z : (0 : ℝ) ≤ W / 2 ^ 250 := div_nonneg hW0.le (pow_nonneg (by norm_num) _)
    rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_comm]
    exact ⟨le_trans u1 (le_add_of_nonneg_right z), le_trans (sub_le_sub_left h19 W) u2⟩
  have hW2 : W ≤ 2 * G := by
    have : G / 2 ^ 128 ≤ G := div_le_self hG.le (by norm_num)
    linarith only [hWG.2, this]
  have h2 : W / 2 ^ 250 ≤ G / 2 ^ 128 := by
    have a := div_le_div_of_nonneg_right hW2 (by positivity : (0 : ℝ) ≤ 2 ^ 250)
    have b : 2 * G / 2 ^ 250 = G * (2 / 2 ^ 250) := by ring
    have d : G / 2 ^ 128 = G * (1 / 2 ^ 128) := by ring
    have n : (2 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 128 := by norm_num
    have := mul_le_mul_of_nonneg_left n hG.le
    linarith only [a, b, d, this]
  refine le_trans (abs_sub_le _ W _) (le_trans (add_le_add (le_trans h1 h2) hW) (le_of_eq ?_))
  ring

/-- The shift of the cut: `203` for a normal result, `203 + (1026 - ie')` below. -/
private def tgSh (ie : ℕ) : ℕ := if 1026 ≤ ie then 203 else 203 + (1026 - ie)

private theorem tgOut_eq (R ie : ℕ) : tgOut R ie =
    if 3072 ≤ ie then 2047 * 2 ^ 53
    else if (2 ^ 256 + R + tgEU) / 2 ^ tgSh ie ≠ (2 ^ 256 + R - tgEU) / 2 ^ tgSh ie then und
    else (if 1026 ≤ ie then (ie - 1026) * 2 ^ 53 else 0) +
      (2 ^ 256 + R - tgEU) / 2 ^ tgSh ie := rfl

/-- The points of the binade of `ie'` or below `2^-1022`, `b` in units of `2^(sh + ie' - 2304)`. -/
private theorem tg_point {ie b : ℕ} (h1 : 1026 ≤ ie → 2 ^ 53 ≤ b ∧ b ≤ 2 ^ 54)
    (h2 : ¬1026 ≤ ie → b ≤ 2 ^ 53) :
    g54 ((if 1026 ≤ ie then (ie - 1026) * 2 ^ 53 else 0) + b) =
      ((b * 2 ^ tgSh ie : ℕ) : ℝ) * 2 ^ ((ie : ℤ) - 2304) := by
  have key : ∀ k : ℤ, (k = (tgSh ie : ℤ) + (ie - 2304)) →
      ((b * 2 ^ tgSh ie : ℕ) : ℝ) * 2 ^ ((ie : ℤ) - 2304) = (b : ℝ) * 2 ^ k := by
    intro k hk
    rw [hk, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    push_cast; ring
  by_cases h : 1026 ≤ ie
  · rw [ite_eq_left h]
    obtain ⟨b1, b2⟩ := h1 h
    have g := g54_binade (B := (ie : ℤ) - 2048) (b := b) (by omega) b1 b2
    rw [show ((ie : ℤ) - 2048 + 1022).toNat = ie - 1026 by omega] at g
    rw [g, key ((ie : ℤ) - 2048 - 53) (by unfold tgSh; rw [ite_eq_left h]; omega)]
  · rw [ite_eq_right h, Nat.zero_add, key (-1075)
      (by unfold tgSh; rw [ite_eq_right h]; omega)]
    have hb := h2 h
    unfold g54
    by_cases hb' : b < 2 ^ 53
    · rw [ite_eq_left hb']
    · rw [ite_eq_right hb', show b = 2 ^ 53 by omega]
      norm_num

/-- **The output**: from `L` within `2^-130` of `log |Γ(x)|` and the TMD axiom's distance
`2^-121`, `tgCellA` is `und` or the cell of `|Γ(x)|` (overflow: `2047·2^53`). -/
theorem tgCellA_spec {D : Pow.PAccData} (hD : Pow.PAccOK D) {V : ℤ} {G : ℝ} (hG : 0 < G)
    (hV : |(V : ℝ) / 2 ^ 192 - Real.log G| ≤ 1 / 2 ^ 130) (hL : |(V : ℝ)| < 2 ^ 202)
    (htmd : ∀ n : ℕ, G / 2 ^ 121 < abs (F64.g54 n - G)) (hn : tgCellA D V ≠ und) :
    (G < 2 ^ 1024 → F64.g54 (tgCellA D V) < G ∧ G < F64.g54 (tgCellA D V + 1)) ∧
    (2 ^ 1024 ≤ G ↔ tgCellA D V = 2047 * 2 ^ 53) := by
  obtain ⟨hNc, hN7⟩ := tg_Nc hD hG hV hL
  set R := Pow.paExp D (tgToff V) with hR
  set ie := tgToff V / 2 ^ 256 with hie
  have hcell : tgCellA D V = tgOut R ie := rfl
  rw [hcell, tgOut_eq] at hn ⊢
  set N := 2 ^ 256 + R with hNd
  have hN6 : 2 ^ 256 ≤ N := by omega
  set c : ℝ := (2 : ℝ) ^ ((ie : ℤ) - 2304) with hc
  have hc0 : 0 < c := zpow_pos (by norm_num) _
  have hd : ∀ m : ℕ, |(N : ℝ) * c - G| < abs (F64.g54 m - G) := by
    intro m
    have h1 : G / 2 ^ 127 ≤ G / 2 ^ 121 :=
      div_le_div_of_nonneg_left hG.le (by positivity) (by norm_num)
    exact lt_of_le_of_lt (le_trans hNc h1) (htmd m)
  by_cases hov : 3072 ≤ ie
  · rw [ite_eq_left hov]
    have hge : F64.g54 (2047 * 2 ^ 53) ≤ (N : ℝ) * c := by
      rw [g54_ovf]
      have h1 : (2 : ℝ) ^ (768 : ℤ) ≤ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : ((2 ^ 256 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hN6
      have h3 := mul_le_mul h2 h1 (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le (Nat.cast_nonneg _)
      refine le_trans (le_of_eq ?_) h3
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have hG' := g54_lt_of_near (hd _) hge
    rw [g54_ovf] at hG'
    refine ⟨fun h => absurd h (not_lt.2 (by exact_mod_cast hG'.le)), fun _ => rfl, fun _ => ?_⟩
    exact_mod_cast hG'.le
  rw [ite_eq_right hov] at hn ⊢
  have hhl : (N + tgEU) / 2 ^ tgSh ie = (N - tgEU) / 2 ^ tgSh ie := by
    by_contra h
    exact hn (by rw [ite_eq_left h])
  rw [ite_eq_right (fun h => h hhl)]
  set sh := tgSh ie with hsh
  set lo := (N - tgEU) / 2 ^ sh with hlod
  set H := 2 ^ sh with hHd
  have hH0 : 0 < H := by positivity
  have hb1 : lo * H ≤ N - tgEU := by rw [hlod]; exact Nat.div_mul_le_self _ _
  have hb2 : N + tgEU < (lo + 1) * H := by
    rw [← hhl, add_mul, one_mul]
    exact Nat.lt_div_mul_add hH0
  have hE : tgEU = 2 ^ 133 := rfl
  have hshN : 1026 ≤ ie → sh = 203 := fun h => by rw [hsh, tgSh, ite_eq_left h]
  have hshS : ¬1026 ≤ ie → 204 ≤ sh := fun h => by
    rw [hsh, tgSh, ite_eq_right h]; omega
  have hlo_n : 1026 ≤ ie → 2 ^ 53 ≤ lo ∧ lo < 2 ^ 54 := by
    intro h
    have e : H = 2 ^ 203 := by rw [hHd, hshN h]
    constructor
    · rw [← hhl, e, Nat.le_div_iff_mul_le (by positivity)]
      have : 2 ^ 53 * 2 ^ 203 = (2 : ℕ) ^ 256 := by norm_num
      omega
    · rw [hlod, e, Nat.div_lt_iff_lt_mul (by positivity)]
      have : 2 ^ 54 * 2 ^ 203 = (2 : ℕ) ^ 257 := by norm_num
      omega
  have hlo_s : ¬1026 ≤ ie → lo < 2 ^ 53 := by
    intro h
    rw [hlod, Nat.div_lt_iff_lt_mul (by positivity)]
    have h1 : 2 ^ 204 ≤ H := Nat.pow_le_pow_right (by norm_num) (hshS h)
    have h2 := Nat.mul_le_mul_left (2 ^ 53) h1
    have : 2 ^ 53 * 2 ^ 204 = (2 : ℕ) ^ 257 := by norm_num
    omega
  have g0 := tg_point (ie := ie) (b := lo) (fun h => ⟨(hlo_n h).1, (hlo_n h).2.le⟩)
    (fun h => (hlo_s h).le)
  have g1 := tg_point (ie := ie) (b := lo + 1)
    (fun h => ⟨by have := hlo_n h; omega, by have := hlo_n h; omega⟩)
    (fun h => by have := hlo_s h; omega)
  rw [← hsh, ← hHd, ← hc] at g0 g1
  rw [← add_assoc] at g1
  set n := (if 1026 ≤ ie then (ie - 1026) * 2 ^ 53 else 0) + lo with hnd
  have hlow : F64.g54 n ≤ (N : ℝ) * c := by
    rw [g0]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans hb1 (Nat.sub_le _ _)) hc0.le
  have hupp : (N : ℝ) * c < F64.g54 (n + 1) := by
    rw [g1]
    exact mul_lt_mul_of_pos_right
      (by exact_mod_cast lt_of_le_of_lt (Nat.le_add_right _ _) hb2) hc0
  have hL0 := g54_lt_of_near (hd _) hlow
  have hL1 := lt_g54_of_near (hd _) hupp
  have hn47 : n < 2047 * 2 ^ 53 := by
    rw [hnd]
    split_ifs with h
    · have := hlo_n h; omega
    · have := hlo_s h; omega
  have htop : F64.g54 (n + 1) ≤ 2 ^ (1024 : ℤ) := by
    rw [g1]
    by_cases h : 1026 ≤ ie
    · have h1 : (lo + 1) * H ≤ 2 ^ 257 := by
        have := Nat.mul_le_mul_right H (show lo + 1 ≤ 2 ^ 54 by have := hlo_n h; omega)
        have e : 2 ^ 54 * H = 2 ^ 257 := by rw [hHd, hshN h, ← pow_add]
        omega
      have h2 : (((lo + 1) * H : ℕ) : ℝ) * c ≤ ((2 ^ 257 : ℕ) : ℝ) * 2 ^ (767 : ℤ) :=
        mul_le_mul (Nat.cast_le.2 h1) (zpow_le_zpow_right₀ (by norm_num) (by omega)) hc0.le
          (Nat.cast_nonneg _)
      refine le_trans h2 (le_of_eq ?_)
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    · have e : (((lo + 1) * H : ℕ) : ℝ) * c = ((lo + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ) := by
        have hk : (-1075 : ℤ) = (sh : ℤ) + ((ie : ℤ) - 2304) := by
          rw [hsh, tgSh, ite_eq_right h]; omega
        rw [hk, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, Nat.cast_mul, hHd,
          Nat.cast_pow, Nat.cast_ofNat, hc, mul_assoc]
      rw [e]
      have h1 : ((lo + 1 : ℕ) : ℝ) ≤ 2 ^ (53 : ℤ) := by
        exact_mod_cast (show lo + 1 ≤ 2 ^ 53 by have := hlo_s h; omega)
      have h2 := mul_le_mul_of_nonneg_right h1
        (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1075 : ℤ)).le
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h2
      exact le_trans h2 (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hLt : G < 2 ^ (1024 : ℤ) := lt_of_lt_of_le hL1 htop
  refine ⟨fun _ => ⟨hL0, hL1⟩, fun h => absurd hLt (not_lt.2 (by exact_mod_cast h)), fun h => ?_⟩
  omega

/-- **The accurate path of `tgamma` decides**: with the TMD axiom's distance, `tgCellA` is not
`und`. -/
theorem tgCellA_ne_und {D : Pow.PAccData} (hD : Pow.PAccOK D) {V : ℤ} {G : ℝ} (hG : 0 < G)
    (hV : |(V : ℝ) / 2 ^ 192 - Real.log G| ≤ 1 / 2 ^ 130) (hL : |(V : ℝ)| < 2 ^ 202)
    (htmd : ∀ n : ℕ, G / 2 ^ 121 < abs (F64.g54 n - G)) : tgCellA D V ≠ und := by
  obtain ⟨hNc, hN7⟩ := tg_Nc hD hG hV hL
  set R := Pow.paExp D (tgToff V) with hR
  set ie := tgToff V / 2 ^ 256 with hie
  have hcell : tgCellA D V = tgOut R ie := rfl
  rw [hcell, tgOut_eq]
  set N := 2 ^ 256 + R with hNd
  have hN6 : 2 ^ 256 ≤ N := by omega
  set c : ℝ := (2 : ℝ) ^ ((ie : ℤ) - 2304) with hc
  have hc0 : 0 < c := zpow_pos (by norm_num) _
  have hund : (2 : ℕ) ^ 64 - 1 = und := rfl
  by_cases hov : 3072 ≤ ie
  · rw [ite_eq_left hov]; decide
  rw [ite_eq_right hov]
  set sh := tgSh ie with hsh
  set lo := (N - tgEU) / 2 ^ sh with hlod
  set hi := (N + tgEU) / 2 ^ sh with hhid
  set H := 2 ^ sh with hHd
  have hH0 : 0 < H := by positivity
  have hE : tgEU = 2 ^ 133 := rfl
  have hshN : 1026 ≤ ie → sh = 203 := fun h => by rw [hsh, tgSh, ite_eq_left h]
  have hshS : ¬1026 ≤ ie → 204 ≤ sh := fun h => by
    rw [hsh, tgSh, ite_eq_right h]; omega
  have hhi_n : 1026 ≤ ie → 2 ^ 53 ≤ hi ∧ hi ≤ 2 ^ 54 := by
    intro h
    have e : H = 2 ^ 203 := by rw [hHd, hshN h]
    constructor
    · rw [hhid, e, Nat.le_div_iff_mul_le (by positivity)]
      have : 2 ^ 53 * 2 ^ 203 = (2 : ℕ) ^ 256 := by norm_num
      omega
    · rw [hhid, e]
      refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_)
      have : (2 ^ 54 + 1) * 2 ^ 203 = (2 : ℕ) ^ 257 + 2 ^ 203 := by norm_num
      omega
  have hhi_s : ¬1026 ≤ ie → hi ≤ 2 ^ 53 := by
    intro h
    refine Nat.lt_succ_iff.1 ?_
    rw [hhid, Nat.div_lt_iff_lt_mul hH0]
    have h1 : 2 ^ 204 ≤ H := Nat.pow_le_pow_right (by norm_num) (hshS h)
    have h2 := Nat.mul_le_mul_left (2 ^ 53 + 1) h1
    have : (2 ^ 53 + 1) * 2 ^ 204 = (2 : ℕ) ^ 257 + 2 ^ 204 := by norm_num
    show N + tgEU < (2 ^ 53 + 1) * H
    omega
  by_cases hhl : hi = lo
  · rw [ite_eq_right (fun h => h hhl)]
    unfold und
    split_ifs with h
    · have := hhi_n h; omega
    · have := hhi_s h; omega
  exfalso
  have hlohi : lo < hi :=
    lt_of_le_of_ne (Nat.div_le_div_right (by omega)) (Ne.symm hhl)
  have hhiH : hi * H ≤ N + tgEU := Nat.div_mul_le_self _ _
  have hloH : N - tgEU < hi * H := by
    have h1 : N - tgEU < (lo + 1) * H := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hH0
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hlohi)
  have g0 := tg_point (ie := ie) (b := hi) (fun h => hhi_n h) (fun h => hhi_s h)
  rw [← hsh, ← hHd, ← hc] at g0
  set n := (if 1026 ≤ ie then (ie - 1026) * 2 ^ 53 else 0) + hi with hnd
  have hEc : (tgEU : ℝ) * c ≤ (N : ℝ) * c / 2 ^ 123 := by
    have h1 : tgEU * 2 ^ 123 ≤ N := by
      have : tgEU * 2 ^ 123 = 2 ^ 256 := by rw [hE, ← pow_add]
      exact le_trans (le_of_eq this) hN6
    have h2 : (tgEU : ℝ) * 2 ^ 123 ≤ N := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right h2 hc0.le
    rw [le_div_iff₀ (by positivity)]
    linarith only [h3]
  have hgw : |F64.g54 n - (N : ℝ) * c| ≤ tgEU * c := by
    rw [g0, ← sub_mul, abs_mul, abs_of_pos hc0]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hc0.le
    · have h1 : N ≤ hi * H + tgEU := by omega
      have h2 : (N : ℝ) ≤ ((hi * H : ℕ) : ℝ) + tgEU := by exact_mod_cast h1
      linarith only [h2]
    · have h2 : ((hi * H : ℕ) : ℝ) ≤ N + tgEU := by exact_mod_cast hhiH
      linarith only [h2]
  have hNc2 : (N : ℝ) * c ≤ 2 * G := by
    have h1 := (abs_le.1 hNc).2
    have h2 : G / 2 ^ 127 ≤ G := div_le_self hG.le (by norm_num)
    linarith only [h1, h2]
  have htri : |F64.g54 n - G| ≤ tgEU * c + G / 2 ^ 127 :=
    le_trans (abs_sub_le _ ((N : ℝ) * c) _) (add_le_add hgw hNc)
  have h4 : G / 2 ^ 121 < tgEU * c + G / 2 ^ 127 := lt_of_lt_of_le (htmd n) htri
  have h5 : (N : ℝ) * c / 2 ^ 123 ≤ 2 * G / 2 ^ 123 :=
    div_le_div_of_nonneg_right hNc2 (by positivity)
  have h6 : G / 2 ^ 121 = 4 * (G / 2 ^ 123) := by ring
  have h7 : G / 2 ^ 127 ≤ G / 2 ^ 123 :=
    div_le_div_of_nonneg_left hG.le (by positivity) (by norm_num)
  have h8 : 2 * G / 2 ^ 123 = 2 * (G / 2 ^ 123) := by ring
  have h9 : 0 < G / 2 ^ 123 := by positivity
  linarith only [h4, h5, h6, h7, h8, h9, hEc]

end Mathri.Tgamma
