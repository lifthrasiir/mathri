/-
`Mathri.Special.RiemannZeta.est_spec` for an argument `|h| ≤ ρ` far below 1: Estrin's scheme loses `k·2^-48` of
`Σ |c_i|·ρ^i` (`absR`) alone, in any rounding mode, however large the coefficients are.
-/
module

public import Mathri.Special.F64.MaTight
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `Σ_i |cs[i]|·ρ^i`. -/
noncomputable def absR (ρ : ℝ) (cs : List Binary64) : ℝ := cs.foldr (fun c s => |val c| + ρ * s) 0

theorem absR_nonneg {ρ : ℝ} (h : 0 ≤ ρ) : ∀ cs : List Binary64, 0 ≤ absR ρ cs
  | [] => le_rfl
  | _ :: cs => add_nonneg (abs_nonneg _) (mul_nonneg h (absR_nonneg h cs))

theorem absR_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : ∀ cs : List Binary64, absR ρ cs ≤ absF cs
  | [] => le_rfl
  | c :: cs => by
    have ih := absR_le h0 h1 cs
    have a := mul_le_mul h1 ih (absR_nonneg h0 cs) zero_le_one
    rw [one_mul] at a
    exact add_le_add le_rfl a

theorem abs_pvF_leW {ρ h : ℝ} (hh : |h| ≤ ρ) : ∀ cs : List Binary64, |pvF cs h| ≤ absR ρ cs
  | [] => by simp [pvF, absR]
  | c :: cs => by
    have ih := abs_pvF_leW hh cs
    have a := mul_le_mul hh ih (abs_nonneg _) ((abs_nonneg _).trans hh)
    rw [← abs_mul] at a
    exact (abs_add_le _ _).trans (add_le_add le_rfl a)

theorem absR_split (ρ : ℝ) : ∀ (n : ℕ) (cs : List Binary64), n ≤ cs.length →
    absR ρ cs = ρ ^ n * absR ρ (cs.drop n) + absR ρ (cs.take n)
  | 0, cs, _ => by simp [absR]
  | n + 1, [], hn => by simp at hn
  | n + 1, c :: cs, hn => by
    have ih := absR_split ρ n cs (by simpa using hn)
    simp only [absR, List.foldr_cons, List.drop_succ_cons, List.take_succ_cons] at ih ⊢
    rw [ih]; ring

/-- A polynomial at two points of `[-ρ, ρ]`. -/
theorem pvF_lipW {ρ x y : ℝ} (hx : |x| ≤ ρ) (hy : |y| ≤ ρ) : ∀ cs : List Binary64,
    ρ * |pvF cs x - pvF cs y| ≤ cs.length * absR ρ cs * |x - y|
  | [] => by simp [pvF, absR]
  | c :: cs => by
    have ih := pvF_lipW hx hy cs
    have hP := abs_pvF_leW hx cs
    have r0 := (abs_nonneg _).trans hx
    have A0 := absR_nonneg r0 cs
    have d0 := abs_nonneg (x - y)
    have e : pvF (c :: cs) x - pvF (c :: cs) y = (x - y) * pvF cs x + y * (pvF cs x - pvF cs y) := by
      simp only [pvF, List.foldr_cons]; ring
    have e' : absR ρ (c :: cs) = |val c| + ρ * absR ρ cs := rfl
    rw [e, e', List.length_cons]
    have a1 : |(x - y) * pvF cs x| ≤ |x - y| * absR ρ cs := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP d0
    have a2 : |y * (pvF cs x - pvF cs y)| ≤ cs.length * absR ρ cs * |x - y| := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans ih
    have a4 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a1 a2)) r0
    refine a4.trans ?_
    have a3 : 0 ≤ ((cs.length : ℝ) + 1) * |val c| * |x - y| := by positivity
    push_cast
    linarith only [a3]

/-- **Estrin's scheme** with the powers of an argument below `ρ`. -/
theorem est_specW (m : Mode) (fma : Bool) {P : ℕ → Binary64} {h ρ : ℝ} (r1 : ρ ≤ 1) (hh : |h| ≤ ρ) :
    ∀ (k : ℕ), k ≤ 16 → (∀ j < k, Fin64 (P j) ∧ |val (P j)| ≤ ρ ^ 2 ^ j ∧ |val (P j) - h ^ 2 ^ j| ≤ ρ ^ 2 ^ j / 2 ^ 49) →
    ∀ cs : List Binary64, (∀ c ∈ cs, Fin64 c) → cs.length ≤ 2 ^ k → absF cs ≤ 2 ^ 800 →
    Fin64 (est m fma P k cs) ∧
      |val (est m fma P k cs) - pvF cs h| ≤ k * (1 / 2 ^ 48 * absR ρ cs) + 4 ^ k * (1 / 2 ^ 240)
  | 0, _, _, cs, hf, hl, _ => by
    rcases cs with _ | ⟨c, _ | ⟨d, cs⟩⟩
    · obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      refine ⟨f0, ?_⟩
      show |val (ExecFloat.Binary.ofNatBits 0 : Binary64) - 0| ≤ _
      rw [v0]; simp
    · refine ⟨hf c (by simp), ?_⟩
      show |val c - (val c + h * 0)| ≤ _
      simp
    · simp at hl
  | k + 1, hk, hP, cs, hf, hl, hA => by
    have hP' := fun j hj => hP j (Nat.lt_succ_of_lt hj)
    have r0 := (abs_nonneg _).trans hh
    unfold est
    have kR : (k : ℝ) ≤ 15 := by exact_mod_cast (by omega : k ≤ 15)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have A0 := absR_nonneg r0 cs
    split_ifs with hc
    · obtain ⟨f, e⟩ := est_specW m fma r1 hh k (by omega) hP' cs hf hc hA
      refine ⟨f, e.trans (add_le_add (mul_le_mul_of_nonneg_right (by push_cast; linarith only []) (by positivity))
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by positivity)))⟩
    · rw [not_le] at hc
      have eF := absF_split (2 ^ k) cs
      have eA := absR_split ρ (2 ^ k) cs hc.le
      have d0 := absF_nonneg (cs.drop (2 ^ k))
      have t0 := absF_nonneg (cs.take (2 ^ k))
      obtain ⟨f1, e1⟩ := est_specW m fma r1 hh k (by omega) hP' (cs.drop (2 ^ k))
        (fun c hc => hf c (List.mem_of_mem_drop hc))
        (by rw [List.length_drop]; have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega)
        (by linarith only [eF, hA, t0])
      obtain ⟨f2, e2⟩ := est_specW m fma r1 hh k (by omega) hP' (cs.take (2 ^ k))
        (fun c hc => hf c (List.mem_of_mem_take hc)) (by rw [List.length_take]; exact min_le_left _ _)
        (by linarith only [eF, hA, d0])
      obtain ⟨fp, p1, p2⟩ := hP k (Nat.lt_succ_self k)
      have b1 := abs_pvF_leW hh (cs.drop (2 ^ k))
      have b2 := abs_pvF_leW hh (cs.take (2 ^ k))
      have c1 := absR_le r0 r1 (cs.drop (2 ^ k))
      have c2 := absR_le r0 r1 (cs.take (2 ^ k))
      have d0' := absR_nonneg r0 (cs.drop (2 ^ k))
      have t0' := absR_nonneg r0 (cs.take (2 ^ k))
      rw [pvF_split h (2 ^ k) cs hc.le, eA]
      have q0 : 0 ≤ ρ ^ 2 ^ k := pow_nonneg r0 _
      have q1 : ρ ^ 2 ^ k ≤ 1 := pow_le_one₀ r0 r1
      rw [eF] at hA
      have c3 := add_le_add c1 c2
      generalize pvF (cs.drop (2 ^ k)) h = X at *
      generalize pvF (cs.take (2 ^ k)) h = Y at *
      generalize absR ρ (cs.drop (2 ^ k)) = AX at *
      generalize absR ρ (cs.take (2 ^ k)) = AY at *
      generalize absF (cs.drop (2 ^ k)) = FX at *
      generalize absF (cs.take (2 ^ k)) = FY at *
      generalize est m fma P k (cs.drop (2 ^ k)) = x at *
      generalize est m fma P k (cs.take (2 ^ k)) = y at *
      generalize ρ ^ 2 ^ k = q at *
      generalize h ^ 2 ^ k = H at *
      have g : ∀ {r : ℝ}, 0 ≤ r → (k : ℝ) * r ≤ 15 * r := fun hr => mul_le_mul_of_nonneg_right kR hr
      have g1 := g (by positivity : 0 ≤ 1 / 2 ^ 48 * AX)
      have g2 := g (by positivity : 0 ≤ 1 / 2 ^ 48 * AY)
      have f0 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
      have f16 : (4 : ℝ) ^ k ≤ 2 ^ 32 := (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 16)).trans (by norm_num)
      have g3 := mul_le_mul_of_nonneg_right f16 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 240)
      have g4 := mul_le_mul_of_nonneg_right f0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 240)
      have hx : |val x| ≤ (1 + 1 / 2 ^ 44) * AX + 2 ^ 32 * (1 / 2 ^ 240) := by
        have := abs_le_of_sub e1; linarith only [this, b1, g1, g3, d0']
      have hy : |val y| ≤ (1 + 1 / 2 ^ 44) * AY + 2 ^ 32 * (1 / 2 ^ 240) := by
        have := abs_le_of_sub e2; linarith only [this, b2, g2, g3, t0']
      have hpx : |val (P k) * val x| ≤ q * ((1 + 1 / 2 ^ 44) * AX + 2 ^ 32 * (1 / 2 ^ 240)) := by
        rw [abs_mul]; exact mul_le_mul p1 hx (abs_nonneg _) q0
      have qa : q * AX ≤ AX := mul_le_of_le_one_left d0' q1
      have qa0 := mul_nonneg q0 d0'
      have big : |val (P k) * val x| + |val y| ≤ 2 ^ 900 := by
        have T1 : (2 : ℝ) ^ 900 = 2 ^ 100 * 2 ^ 800 := by norm_num
        have T0 : (1 : ℝ) ≤ 2 ^ 800 := one_le_pow₀ (by norm_num)
        have z1 : 2 ^ 32 * ((1 : ℝ) / 2 ^ 240) ≤ 1 := by norm_num
        have z0 : (0 : ℝ) ≤ 2 ^ 32 * (1 / 2 ^ 240) := by positivity
        rw [T1]
        generalize (2 : ℝ) ^ 800 = T at *
        generalize 2 ^ 32 * ((1 : ℝ) / 2 ^ 240) = n at *
        have qn := mul_le_mul q1 z1 z0 zero_le_one
        linarith only [hpx, hy, qa, qn, z1, T0, hA, c3, d0', t0']
      obtain ⟨f, e⟩ := ma_tight m fma fp f1 f2 big
      refine ⟨f, ?_⟩
      have s1 : |val (P k) * val x - H * X| ≤ q * (k * (1 / 2 ^ 48 * AX) + 4 ^ k * (1 / 2 ^ 240)) + q / 2 ^ 49 * AX := by
        have : val (P k) * val x - H * X = val (P k) * (val x - X) + (val (P k) - H) * X := by ring
        rw [this]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul p1 e1 (abs_nonneg _) q0
        · rw [abs_mul]; exact mul_le_mul p2 b1 (abs_nonneg _) (by positivity)
      have s2 := abs_sub_le (val (maM m fma (P k) x y)) (val (P k) * val x + val y) (H * X + Y)
      have s3 := abs_add_le (val (P k) * val x - H * X) (val y - Y)
      rw [show val (P k) * val x + val y - (H * X + Y) =
        (val (P k) * val x - H * X) + (val y - Y) by ring] at s2
      have qk : q * (4 ^ k * (1 / 2 ^ 240)) ≤ 4 ^ k * (1 / 2 ^ 240) := mul_le_of_le_one_left (by positivity) q1
      rw [pow_succ (4 : ℝ) k]
      have qn : q * (1 / 2 ^ 240) ≤ 1 / 2 ^ 240 := mul_le_of_le_one_left (by positivity) q1
      push_cast
      refine (s2.trans (add_le_add e (s3.trans (add_le_add s1 e2)))).trans ?_
      have w1 : ((k : ℝ) + 1) * (1 / 2 ^ 48 * (q * AX + AY)) =
        q * (k * (1 / 2 ^ 48 * AX)) + k * (1 / 2 ^ 48 * AY) + 1 / 2 ^ 48 * (q * AX + AY) := by ring
      rw [w1]
      have n3 : (1 : ℝ) / 2 ^ 250 = 1 / 1024 * (1 / 2 ^ 240) := by norm_num
      have n4 : (0 : ℝ) ≤ 1 / 2 ^ 240 := by positivity
      rw [n3]
      generalize (1 : ℝ) / 2 ^ 240 = n at *
      generalize (k : ℝ) * (1 / 2 ^ 48 * AX) = kx at *
      generalize (k : ℝ) * (1 / 2 ^ 48 * AY) = ky at *
      generalize (4 : ℝ) ^ k = f4 at *
      norm_num [-abs_mul] at hpx hy ⊢
      have hpx' : q * (17592186044417 / 17592186044416 * AX + 4294967296 * n) = 17592186044417 / 17592186044416 * (q * AX) + 4294967296 * (q * n) := by ring
      rw [hpx'] at hpx
      have e9 : q * (kx + f4 * n) = q * kx + q * (f4 * n) := by ring
      rw [e9]
      linarith only [hpx, hy, qa0, t0', n4, qk, qn, g4]

end Mathri.Special.F64
