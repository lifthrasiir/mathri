/-
The binary32 `dilog` in binary64: `S(z) = z·Σ_{k<30} zᵏ/(k+1)²` on `|z| ≤ 1/2`, and elsewhere
`c + L·(h·L - K) + s·S(n/d)`, `L = log p`, `K = log q` (`core`), with the constants and arguments of
the functional equations (`Mathri.Special.Dilog.Real`) for each range of `x` (`mainF`).

This module holds the program and the error of `S` and of `core` (`core_spec`).
-/
module

public import Mathri.F64.Cvt
public import Mathri.IR
public import Mathri.Special.Dilog.Real
public import Mathri.F64.Err
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Dilog

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The series -/

/-- `RN(1/(k+1)²)`, `k < 30`. -/
def serW : List Nat :=
  [0x3ff0000000000000, 0x3fd0000000000000, 0x3fbc71c71c71c71c, 0x3fb0000000000000,
   0x3fa47ae147ae147b, 0x3f9c71c71c71c71c, 0x3f94e5e0a72f0539, 0x3f90000000000000,
   0x3f8948b0fcd6e9e0, 0x3f847ae147ae147b, 0x3f80ecf56be69c90, 0x3f7c71c71c71c71c,
   0x3f783c977ab2bedd, 0x3f74e5e0a72f0539, 0x3f723456789abcdf, 0x3f70000000000000,
   0x3f6c5894d10d4986, 0x3f6948b0fcd6e9e0, 0x3f66b1490aa31a3d, 0x3f647ae147ae147b,
   0x3f6293725bb804a5, 0x3f60ecf56be69c90, 0x3f5ef8bdb389ebad, 0x3f5c71c71c71c71c,
   0x3f5a36e2eb1c432d, 0x3f583c977ab2bedd, 0x3f567980e0bf08c7, 0x3f54e5e0a72f0539,
   0x3f537b4824872744, 0x3f523456789abcdf]

/-- Horner's scheme. -/
def horF : List Nat → Binary64 → Binary64
  | [], _ => ExecFloat.Binary.ofNatBits 0
  | [w], _ => ExecFloat.Binary.ofNatBits w
  | w :: v :: ws, z => ExecFloat.Binary.ofNatBits w + z * horF (v :: ws) z

def horIR {Γ : List Ty} : List Nat → Exp Γ .f64 → Exp Γ .f64
  | [], _ => .f64 0
  | [w], _ => .f64 w
  | w :: v :: ws, z => .add64 (.f64 w) (.mul64 z (horIR (v :: ws) z))

theorem horIR_eval {Γ : List Ty} (pool : Nat → Binary32) (ρ : Env Γ) (z : Exp Γ .f64) :
    ∀ ws : List Nat, (horIR ws z).evalP pool ρ = horF ws (z.evalP pool ρ)
  | [] => rfl
  | [_] => rfl
  | w :: v :: ws => by
    unfold horIR horF
    simp only [Exp.evalP]
    rw [horIR_eval pool ρ z (v :: ws)]

/-- The series, `z·Σ zᵏ/(k+1)²`. -/
def serF (z : Binary64) : Binary64 := z * horF serW z

def serIR : Exp [.f64] .f64 := .mul64 (v# 0) (horIR serW (v# 0))

/-- `Σ_{i<n} zⁱ/(k+i+1)²`. -/
noncomputable def rsum (k n : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, z ^ i / ((k : ℝ) + i + 1) ^ 2

private theorem rsum_succ (k n : ℕ) (z : ℝ) :
    rsum k (n + 1) z = 1 / ((k : ℝ) + 1) ^ 2 + z * rsum (k + 1) n z := by
  unfold rsum
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rw [pow_succ]; ring

private theorem psum_eq (n : ℕ) (z : ℝ) : psum n z = z * rsum 0 n z := by
  unfold psum rsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; rw [pow_succ, zero_add]; ring

/-- The words `ws` are the `1/(k+i+1)²` within `2^-55`. -/
def serOK : ℕ → List Nat → Bool
  | _, [] => true
  | k, w :: ws => (match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64) with
      | some q => decide (|q - 1 / ((k : ℚ) + 1) ^ 2| ≤ 1 / 2 ^ 55)
      | none => false) && serOK (k + 1) ws

private theorem serW_ok : serOK 0 serW = true := by decide +kernel

private theorem word_ok {k w : ℕ} {ws : List Nat} (h : serOK k (w :: ws) = true) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits w : Binary64) - 1 / ((k : ℝ) + 1) ^ 2| ≤ 1 / 2 ^ 55 ∧
      serOK (k + 1) ws = true := by
  unfold serOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  cases hq : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64) with
  | none => rw [hq] at h1; exact absurd h1 (by simp)
  | some q =>
    rw [hq] at h1
    have hd : decodes w q = true := by simp [decodes, hq]
    obtain ⟨a, b⟩ := of_decodes hd
    refine ⟨a, ?_, h2⟩
    rw [b]
    have h3 : (((|q - 1 / ((k : ℚ) + 1) ^ 2| : ℚ)) : ℝ) ≤ ((1 / 2 ^ 55 : ℚ) : ℝ) :=
      Rat.cast_le.2 (of_decide_eq_true h1)
    push_cast at h3
    exact h3

private theorem inv_sq_le (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) ^ 2 ∧ 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 := by
  have h : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact one_le_pow₀ h⟩

private theorem hor_spec {z : Binary64} (hz : Fin64 z) (hr : |val z| ≤ 51 / 100) :
    ∀ (ws : List Nat) (k : ℕ), ws ≠ [] → serOK k ws = true →
      Fin64 (horF ws z) ∧ |val (horF ws z) - rsum k ws.length (val z)| ≤ 8 / 2 ^ 53 ∧
        |rsum k ws.length (val z)| ≤ 21 / 10
  | [], _, h, _ => absurd rfl h
  | [w], k, _, h => by
    obtain ⟨a, b, -⟩ := word_ok h
    have e : rsum k [w].length (val z) = 1 / ((k : ℝ) + 1) ^ 2 := by simp [rsum]
    obtain ⟨p, q⟩ := inv_sq_le k
    refine ⟨a, ?_, ?_⟩
    · rw [e]; exact b.trans (by norm_num)
    · rw [e, abs_of_pos p]; linarith only [q]
  | w :: v :: ws, k, _, h => by
    obtain ⟨a, b, h'⟩ := word_ok h
    obtain ⟨ih1, ih2, ih3⟩ := hor_spec hz hr (v :: ws) (k + 1) (by simp) h'
    obtain ⟨p, q⟩ := inv_sq_le k
    rw [show (w :: v :: ws).length = (v :: ws).length + 1 from rfl, rsum_succ]
    rw [show horF (w :: v :: ws) z = ExecFloat.Binary.ofNatBits w + z * horF (v :: ws) z from rfl]
    set H := horF (v :: ws) z
    set R := rsum (k + 1) (v :: ws).length (val z)
    set c := 1 / ((k : ℝ) + 1) ^ 2
    have hH : |val H| ≤ 211 / 100 := by
      have := abs_sub_abs_le_abs_sub (val H) R
      norm_num [-abs_mul] at ih2; linarith only [this, ih2, ih3]
    obtain ⟨m1, m2, m3⟩ := rn_mul hz ih1 hr hH (by norm_num)
    have hzH := pm hr hH
    have hw1 : |val (ExecFloat.Binary.ofNatBits w : Binary64)| ≤ 11 / 10 := by
      have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.ofNatBits w : Binary64)) c
      rw [abs_of_pos p] at this
      norm_num [-abs_mul] at b; linarith only [this, b, q]
    obtain ⟨s1, s2, -⟩ := rn_add a m1 hw1 m3 (by norm_num)
    have m2' := weaken_η m2
    have s2' := weaken_η s2
    have hd := pm hr ih2
    have hzR := pm hr ih3
    rw [mul_sub] at hd
    set W := val (ExecFloat.Binary.ofNatBits w : Binary64)
    set M := val (z * H)
    have hM : |M| ≤ 108 / 100 := by
      have := abs_sub_abs_le_abs_sub M (val z * val H)
      norm_num [-abs_mul] at m2' hzH; linarith only [this, m2', hzH]
    have hs : |W + M| ≤ 219 / 100 := (abs_add_le _ _).trans (by linarith only [hM, hw1])
    refine ⟨s1, ?_, ?_⟩
    · have t1 := abs_add_le (val (ExecFloat.Binary.ofNatBits w + z * H) - (W + M)) ((W - c) + (M - val z * R))
      have t2 := abs_add_le (W - c) (M - val z * R)
      have t3 := abs_add_le (M - val z * val H) (val z * val H - val z * R)
      rw [sub_add_sub_cancel] at t3
      rw [show val (ExecFloat.Binary.ofNatBits w + z * H) - (W + M) + ((W - c) + (M - val z * R)) =
        val (ExecFloat.Binary.ofNatBits w + z * H) - (c + val z * R) by ring] at t1
      norm_num [-abs_mul] at m2' s2' hzH hd b ⊢
      linarith only [t1, t2, t3, m2', s2', hzH, hd, b, hs]
    · refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos p]
      norm_num [-abs_mul] at hzR ⊢; linarith only [hzR, q]

/-- **The series**: `S(z)` for `|z| ≤ r ≤ 0.51`. -/
theorem ser_spec {z : Binary64} (hz : Fin64 z) {r : ℝ} (hr : |val z| ≤ r) (hr1 : r ≤ 51 / 100) :
    Fin64 (serF z) ∧ |val (serF z) - dilog (val z)| ≤
      (11 / 2 ^ 53 + r ^ 30 / (1 - r)) * |val z| + 1 / 2 ^ 200 := by
  have hz1 := hr.trans hr1
  obtain ⟨h1, h2, h3⟩ := hor_spec hz hz1 serW 0 (by simp [serW]) serW_ok
  rw [show serW.length = 30 from rfl] at h2 h3
  set H := horF serW z with hHd
  set R := rsum 0 30 (val z)
  have hH : |val H| ≤ 211 / 100 := by
    have := abs_sub_abs_le_abs_sub (val H) R
    norm_num [-abs_mul] at h2; linarith only [this, h2, h3]
  obtain ⟨m1, m2, -⟩ := rn_mul hz h1 hz1 hH (by norm_num)
  have m2' := weaken_η m2
  have hs := dilog_series 30 hr (by linarith)
  rw [psum_eq] at hs
  refine ⟨m1, ?_⟩
  rw [show serF z = z * H from rfl]
  have a0 := abs_nonneg (val z)
  have p1 : |val z * val H| ≤ |val z| * (211 / 100) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hH a0
  have p2 : |val z * val H - val z * R| ≤ |val z| * (8 / 2 ^ 53) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left h2 a0
  have t1 := abs_add_le (val (z * H) - val z * val H) (val z * val H - val z * R)
  have t2 := abs_add_le (val (z * H) - val z * R) (val z * R - dilog (val z))
  rw [sub_add_sub_cancel] at t1 t2
  rw [abs_sub_comm (val z * R)] at t2
  rw [add_mul]
  generalize r ^ 30 / (1 - r) * |val z| = T at *
  norm_num [-abs_mul] at m2' p1 p2 ⊢
  linarith only [t1, t2, hs, m2', p1, p2, a0]

/-! ## The main formula -/

/-- `c + L·(h·L - K) + s·S(n/d)`, `L = log p`, `K = log q`, with the program `g` of `log`. -/
def core (g : Binary64 → Binary64) (c n d p q h s : Binary64) : Binary64 :=
  (c + g p * (h * g p - g q)) + s * serF (n / d)

/-- The error of `log`, in the form used below. -/
def LogOK (g : Binary64 → Binary64) : Prop :=
  ∀ p, Fin64 p → 0 < val p → Fin64 (g p) ∧
    |val (g p) - Real.log (val p)| ≤ 2 / 2 ^ 53 * |Real.log (val p)| + 1 / 2 ^ 190

private theorem log_part {g : Binary64 → Binary64} (hg : LogOK g) {p q h : Binary64}
    (hp : Fin64 p) (hq : Fin64 q) (hh : Fin64 h) (hp0 : 0 < val p) (hq0 : 0 < val q)
    (hh1 : |val h| ≤ 1 / 2) {L K : ℝ} (hL : Real.log (val p) = L) (hK : Real.log (val q) = K)
    (hL1 : |L| ≤ 100) (hK1 : |K| ≤ 100) :
    Fin64 (g p * (h * g p - g q)) ∧
      |val (g p * (h * g p - g q)) - L * (val h * L - K)| ≤
        705 / 100 / 2 ^ 53 * (|L| * (1 / 2 * |L| + |K|)) + 1 / 2 ^ 150 := by
  obtain ⟨l1, l2⟩ := hg p hp hp0
  obtain ⟨k1, k2⟩ := hg q hq hq0
  rw [hL] at l2
  rw [hK] at k2
  have a0 := abs_nonneg L
  have b0 := abs_nonneg K
  have hLv : |val (g p)| ≤ 101 := by
    have := abs_sub_abs_le_abs_sub (val (g p)) L
    norm_num [-abs_mul] at l2; linarith only [this, l2, hL1]
  have hKv : |val (g q)| ≤ 101 := by
    have := abs_sub_abs_le_abs_sub (val (g q)) K
    norm_num [-abs_mul] at k2; linarith only [this, k2, hK1]
  obtain ⟨m1, m2, m3⟩ := rn_mul hh l1 hh1 hLv (by norm_num)
  obtain ⟨s1, s2, s3⟩ := rn_sub m1 k1 m3 hKv (by norm_num)
  obtain ⟨r1, r2, -⟩ := rn_mul l1 s1 hLv s3 (by norm_num)
  have m2' := weaken_η m2
  have s2' := weaken_η s2
  have r2' := weaken_η r2
  refine ⟨r1, ?_⟩
  set L1 := val (g p)
  set K1 := val (g q)
  set m := val (h * g p)
  set M := val (h * g p - g q)
  set w := 1 / 2 * |L| + |K| with hw
  have w0 : 0 ≤ w := by positivity
  have hLa : |L1| ≤ (1 + 2 / 2 ^ 53) * |L| + 1 / 2 ^ 190 := by
    have := abs_sub_abs_le_abs_sub L1 L; linarith only [this, l2]
  have hKa : |K1| ≤ (1 + 2 / 2 ^ 53) * |K| + 1 / 2 ^ 190 := by
    have := abs_sub_abs_le_abs_sub K1 K; linarith only [this, k2]
  have e1 : |val h * L1| ≤ 1 / 2 * |L1| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hh1 (abs_nonneg _)
  have e2 : |val h * L1 - val h * L| ≤ 1 / 2 * |L1 - L| := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right hh1 (abs_nonneg _)
  have hm : |m - val h * L| ≤ 151 / 100 / 2 ^ 53 * |L| + 1 / 2 ^ 188 := by
    have t := abs_add_le (m - val h * L1) (val h * L1 - val h * L)
    rw [sub_add_sub_cancel] at t
    norm_num [-abs_mul] at m2' l2 hLa ⊢
    linarith only [t, m2', e1, e2, l2, hLa, a0]
  have hhL : |val h * L| ≤ 1 / 2 * |L| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hh1 a0
  have hma : |m| ≤ (1 / 2 + 2 / 2 ^ 53) * |L| + 1 / 2 ^ 188 := by
    have := abs_sub_abs_le_abs_sub m (val h * L)
    norm_num [-abs_mul] at hm ⊢; linarith only [this, hm, hhL, a0]
  have hM : |M - (val h * L - K)| ≤ 403 / 100 / 2 ^ 53 * w + 1 / 2 ^ 185 := by
    have t1 := abs_add_le (M - (m - K1)) ((m - val h * L) + (K - K1))
    have t2 := abs_add_le (m - val h * L) (K - K1)
    have t3 := abs_sub m K1
    rw [show M - (m - K1) + (m - val h * L + (K - K1)) = M - (val h * L - K) by ring] at t1
    rw [abs_sub_comm K K1] at t2
    rw [hw]
    norm_num [-abs_mul] at hm hma s2' k2 hKa ⊢
    linarith only [t1, t2, t3, hm, hma, s2', k2, hKa, a0, b0]
  have hMe : |val h * L - K| ≤ w := (abs_sub _ _).trans (by rw [hw]; linarith only [hhL])
  have hMa : |M| ≤ 1001 / 1000 * w + 1 / 2 ^ 185 := by
    have := abs_sub_abs_le_abs_sub M (val h * L - K)
    norm_num [-abs_mul] at hM ⊢; linarith only [this, hM, hMe, w0]
  have q1 : |(L1 - L) * M| ≤ (2 / 2 ^ 53 * |L| + 1 / 2 ^ 190) * (1001 / 1000 * w + 1 / 2 ^ 185) :=
    pm l2 hMa
  have q2 : |L * (M - (val h * L - K))| ≤ |L| * (403 / 100 / 2 ^ 53 * w + 1 / 2 ^ 185) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hM a0
  have q3 : |L1 * M| ≤ ((1 + 2 / 2 ^ 53) * |L| + 1 / 2 ^ 190) * (1001 / 1000 * w + 1 / 2 ^ 185) :=
    pm hLa hMa
  have t1 := abs_add_le (val (g p * (h * g p - g q)) - L1 * M)
    ((L1 - L) * M + L * (M - (val h * L - K)))
  have t2 := abs_add_le ((L1 - L) * M) (L * (M - (val h * L - K)))
  rw [show val (g p * (h * g p - g q)) - L1 * M + ((L1 - L) * M + L * (M - (val h * L - K))) =
    val (g p * (h * g p - g q)) - L * (val h * L - K) by ring] at t1
  have hw1 : w ≤ 150 := by rw [hw]; linarith only [hL1, hK1]
  have hA : 0 ≤ |L| * w := mul_nonneg a0 w0
  have q1' := q1.trans (le_of_eq (show _ = 2 / 2 ^ 53 * (1001 / 1000) * (|L| * w) +
    2 / 2 ^ 53 / 2 ^ 185 * |L| + 1 / 2 ^ 190 * (1001 / 1000) * w + 1 / 2 ^ 190 / 2 ^ 185 by ring))
  have q2' := q2.trans (le_of_eq (show _ = 403 / 100 / 2 ^ 53 * (|L| * w) + 1 / 2 ^ 185 * |L| by ring))
  have q3' := q3.trans (le_of_eq (show _ = (1 + 2 / 2 ^ 53) * (1001 / 1000) * (|L| * w) +
    (1 + 2 / 2 ^ 53) / 2 ^ 185 * |L| + 1 / 2 ^ 190 * (1001 / 1000) * w + 1 / 2 ^ 190 / 2 ^ 185 by ring))
  clear q1 q2 q3
  generalize |L| * w = A at *
  norm_num [-abs_mul] at q1' q2' q3' r2' ⊢
  linarith only [t1, t2, q1', q2', q3', r2', hw1, hL1, hA]

/-- **The main formula**: with `c` a constant within `0.6·2^-53` of `C`, `s = ±1` and
`|n/d| ≤ 100/102·r`. -/
theorem core_spec {g : Binary64 → Binary64} (hg : LogOK g) {c n d p q h s : Binary64}
    (hc : Fin64 c) (hn : Fin64 n) (hd : Fin64 d) (hp : Fin64 p) (hq : Fin64 q) (hh : Fin64 h)
    (hs : Fin64 s) {C z L K r : ℝ} (hC : |val c - C| ≤ 6 / 10 / 2 ^ 53) (hC1 : |C| ≤ 4)
    (hd0 : val d ≠ 0) (hz : val n / val d = z) (hzr : |z| ≤ 100 / 102 * r) (hr : r ≤ 51 / 100)
    (hs1 : |val s| = 1) (hp0 : 0 < val p) (hq0 : 0 < val q) (hh1 : |val h| ≤ 1 / 2)
    (hL : Real.log (val p) = L) (hK : Real.log (val q) = K) (hL1 : |L| ≤ 100) (hK1 : |K| ≤ 100)
    (hrz : 1 / 2 ^ 100 ≤ r) :
    Fin64 (core g c n d p q h s) ∧
      |val (core g c n d p q h s) - (C + L * (val h * L - K) + val s * dilog z)| ≤
        (705 / 100 * (|L| * (1 / 2 * |L| + |K|)) + 2 * |C + L * (val h * L - K)| + 21 * |z| + 7 / 10) / 2 ^ 53 +
          r ^ 30 / (1 - r) * (101 / 100 * |z| + 1 / 2 ^ 190) := by
  obtain ⟨p1, p2⟩ := log_part hg hp hq hh hp0 hq0 hh1 hL hK hL1 hK1
  have z0 := abs_nonneg z
  have hzb : |z| ≤ 1 / 2 := by linarith only [hzr, hr]
  have zf : Fin64 (n / d) := div_fin hn hd hd0 (by
    rw [hz]; exact hzb.trans (le_trans (by norm_num) two64_le))
  have ze := weaken_η (roundAt_err (val n / val d))
  rw [← div_val hd zf, hz] at ze
  have hz1 : |val (n / d)| ≤ 101 / 100 * |z| + 1 / 2 ^ 190 := by
    have := abs_sub_abs_le_abs_sub (val (n / d)) z
    norm_num [-abs_mul] at ze ⊢; linarith only [this, ze, z0]
  have hz2 : |val (n / d)| ≤ r := by
    have := abs_sub_abs_le_abs_sub (val (n / d)) z
    norm_num [-abs_mul] at ze hrz ⊢; linarith only [this, ze, z0, hzr, hrz, hr]
  obtain ⟨s1, s2⟩ := ser_spec zf hz2 hr
  have hlip := dilog_lip (hz2.trans hr) (hzb.trans (by norm_num))
  have hDz := dilog_lip (hzb.trans (by norm_num)) (y := 0) (by norm_num)
  rw [dilog_zero, sub_zero, sub_zero] at hDz
  have hT0 : 0 ≤ r ^ 30 / (1 - r) := by
    have : 0 ≤ r := le_trans (by norm_num) hrz
    exact div_nonneg (pow_nonneg this _) (by linarith only [hr])
  have hT1 : r ^ 30 / (1 - r) ≤ 1 / 10 := by
    have h0 : 0 ≤ r := le_trans (by norm_num) hrz
    rw [div_le_iff₀ (by linarith only [hr])]
    refine (pow_le_pow_left₀ h0 hr 30).trans ?_
    norm_num; linarith only [hr]
  have hTz := mul_le_mul_of_nonneg_left hz1 hT0
  have hTz' := mul_le_mul_of_nonneg_right hT1 (show 0 ≤ 101 / 100 * |z| + 1 / 2 ^ 190 by positivity)
  rw [add_mul] at s2
  set S := val (serF (n / d))
  set T := r ^ 30 / (1 - r) * |val (n / d)|
  set T' := r ^ 30 / (1 - r) * (101 / 100 * |z| + 1 / 2 ^ 190)
  have hS : |S - dilog z| ≤ 143 / 10 / 2 ^ 53 * |z| + T' + 1 / 2 ^ 180 := by
    have t := abs_add_le (S - dilog (val (n / d))) (dilog (val (n / d)) - dilog z)
    rw [sub_add_sub_cancel] at t
    norm_num [-abs_mul] at s2 ze hz1 hTz hlip ⊢
    linarith only [t, s2, ze, hz1, hTz, hlip, z0]
  have hSb : |S| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub S (dilog z)
    norm_num [-abs_mul] at hS hTz'; linarith only [this, hS, hTz', hDz, hzb]
  obtain ⟨m1, m2, m3⟩ := rn_mul hs s1 hs1.le hSb (by norm_num)
  have hA0 : 0 ≤ |L| := abs_nonneg L
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hAb : |L| * (1 / 2 * |L| + |K|) ≤ 15000 :=
    (mul_le_mul hL1 (by linarith only [hL1, hK1] : _ ≤ (150 : ℝ)) (by positivity)
      (by norm_num)).trans (by norm_num)
  set A := |L| * (1 / 2 * |L| + |K|)
  have hM : |L * (val h * L - K)| ≤ 15000 := by
    rw [abs_mul]
    have h1 : |val h * L - K| ≤ 1 / 2 * |L| + |K| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [mul_le_mul_of_nonneg_right hh1 hA0]
    exact (mul_le_mul_of_nonneg_left h1 hA0).trans hAb
  set P := val (g p * (h * g p - g q))
  set M := L * (val h * L - K)
  have hPb : |P| ≤ 15001 := by
    have := abs_sub_abs_le_abs_sub P M
    norm_num [-abs_mul] at p2; linarith only [this, p2, hM, hAb]
  have hcb : |val c| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val c) C
    norm_num [-abs_mul] at hC; linarith only [this, hC, hC1]
  obtain ⟨a1, a2, a3⟩ := rn_add hc p1 hcb hPb (by norm_num)
  obtain ⟨r1, r2, -⟩ := rn_add a1 m1 a3 m3 (by norm_num)
  have m2' := weaken_η m2
  have a2' := weaken_η a2
  have r2' := weaken_η r2
  refine ⟨r1, ?_⟩
  unfold core
  set V := val (c + g p * (h * g p - g q) + s * serF (n / d))
  set B := val (c + g p * (h * g p - g q))
  set Q := val (s * serF (n / d))
  have e1 : |val s * S| = |S| := by rw [abs_mul, hs1, one_mul]
  have e2 : |val s * S - val s * dilog z| = |S - dilog z| := by rw [← mul_sub, abs_mul, hs1, one_mul]
  have hSb' : |S| ≤ 3 * |z| + |S - dilog z| := by
    have := abs_sub_abs_le_abs_sub S (dilog z); linarith only [this, hDz]
  have t1 := abs_add_le (V - (B + Q)) ((B - (val c + P)) + ((val c - C) + (P - M)) + ((Q - val s * S) + (val s * S - val s * dilog z)))
  have t2 := abs_add_le ((B - (val c + P)) + ((val c - C) + (P - M))) ((Q - val s * S) + (val s * S - val s * dilog z))
  have t3 := abs_add_le (B - (val c + P)) ((val c - C) + (P - M))
  have t4 := abs_add_le (val c - C) (P - M)
  have t5 := abs_add_le (Q - val s * S) (val s * S - val s * dilog z)
  rw [show V - (B + Q) + ((B - (val c + P)) + ((val c - C) + (P - M)) + ((Q - val s * S) + (val s * S - val s * dilog z))) = V - (C + M + val s * dilog z) by ring] at t1
  have t6 := abs_add_le (C + M) ((val c - C) + (P - M))
  rw [show C + M + ((val c - C) + (P - M)) = val c + P by ring] at t6
  have t7 := abs_add_le B Q
  have t8 := abs_sub_abs_le_abs_sub B (val c + P)
  have t9 := abs_sub_abs_le_abs_sub Q (val s * S)
  rw [e1] at t9 m2'
  rw [e2] at t5
  have m3' : |Q - val s * S| ≤ 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 := m2'
  have a3' : |B - (val c + P)| ≤ 1 / 9007199254740992 * |val c + P| + 1 / 2 ^ 200 := a2'
  have hT0' : 0 ≤ T' := by positivity
  have hAn : 0 ≤ A := by positivity
  clear_value T' A M S V B Q P T
  norm_num [-abs_mul] at p2 hC hS hTz' m3' a3' r2' ⊢
  linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, p2, hC, hS, hTz', m3', a3', r2', hSb', hT0',
    hAn, hAb, z0, hzb, hC1, hM, abs_add_le C M]

/-! ## The program -/

/-- `RN(π²/6)` and `RN(π²/3)`. -/
def wC6 : Nat := 0x3ffa51a6625307d3
def wC3 : Nat := 0x400a51a6625307d3

/-- A constant. -/
abbrev k64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- `S`, or `core` with the constants of the range of the finite `X`. -/
def mainF (g : Binary64 → Binary64) (X : Binary64) : Binary64 :=
  if X < k64 0xbfe0000000000000 then
    if X < k64 0xc000000000000000 then
      core g (k64 0xbffa51a6625307d3) (k64 0x3ff0000000000000) X (-X) (k64 0x3ff0000000000000)
        (k64 0xbfe0000000000000) (k64 0xbff0000000000000)
    else if X < k64 0xbff0000000000000 then
      core g (k64 0xbffa51a6625307d3) (k64 0x3ff0000000000000) (k64 0x3ff0000000000000 - X)
        (k64 0x3ff0000000000000 - X) (-X) (k64 0x3fe0000000000000) (k64 0x3ff0000000000000)
    else
      core g (k64 0) X (X - k64 0x3ff0000000000000) (k64 0x3ff0000000000000 - X)
        (k64 0x3ff0000000000000) (k64 0xbfe0000000000000) (k64 0xbff0000000000000)
  else if k64 0x3fe0000000000000 < X then
    if X < k64 0x3ff0000000000000 then
      core g (k64 wC6) (k64 0x3ff0000000000000 - X) (k64 0x3ff0000000000000) X
        (k64 0x3ff0000000000000 - X) (k64 0) (k64 0xbff0000000000000)
    else if k64 0x3ff0000000000000 < X then
      if X < k64 0x4000000000000000 then
        core g (k64 wC6) (X - k64 0x3ff0000000000000) X X (X - k64 0x3ff0000000000000)
          (k64 0x3fe0000000000000) (k64 0x3ff0000000000000)
      else
        core g (k64 wC3) (k64 0x3ff0000000000000) X X (k64 0x3ff0000000000000)
          (k64 0xbfe0000000000000) (k64 0xbff0000000000000)
    else k64 wC6
  else serF X

/-- The whole function: `-∞` at both infinities and NaN at a NaN. -/
def dilogF (g : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then rndF (mainF g (extF x))
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0x7f800000#32 then
    ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- `core`, in the context `[s, h, q, p, d, n, c]`. -/
def coreIR (body : Exp [.f64] .f64) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  .let_ "" (.call (ps := [.f64]) "log_p0_kernel" .hot body (.tcons (v# 3) .tnil))
    (.add64
      (.add64 (v# 7) (.mul64 (v# 0) (.sub64 (.mul64 (v# 2) (v# 0))
        (.call (ps := [.f64]) "log_p0_kernel" .hot body (.tcons (v# 3) .tnil)))))
      (.mul64 (v# 1) (.call (ps := [.f64]) "dilogf_p0_series" .hot serIR
        (.tcons (.div64 (v# 6) (v# 5)) .tnil))))

/-- A call of `core`. -/
def coreCall {Γ : List Ty} (body : Exp [.f64] .f64) (c n d p q h s : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) "dilogf_p0_core" .dontCare (coreIR body)
    (.tcons c (.tcons n (.tcons d (.tcons p (.tcons q (.tcons h (.tcons s .tnil)))))))

/-- `mainF`, in the context `[X, …]`. -/
def mainIR {Γ : List Ty} (body : Exp [.f64] .f64) : Exp (.f64 :: Γ) .f64 :=
  .ite (.lt64 (v# 0) (.f64 0xbfe0000000000000))
    (.ite (.lt64 (v# 0) (.f64 0xc000000000000000))
      (coreCall body (.f64 0xbffa51a6625307d3) (.f64 0x3ff0000000000000) (v# 0) (.neg64 (v# 0))
        (.f64 0x3ff0000000000000) (.f64 0xbfe0000000000000) (.f64 0xbff0000000000000))
      (.ite (.lt64 (v# 0) (.f64 0xbff0000000000000))
        (coreCall body (.f64 0xbffa51a6625307d3) (.f64 0x3ff0000000000000)
          (.sub64 (.f64 0x3ff0000000000000) (v# 0)) (.sub64 (.f64 0x3ff0000000000000) (v# 0))
          (.neg64 (v# 0)) (.f64 0x3fe0000000000000) (.f64 0x3ff0000000000000))
        (coreCall body (.f64 0) (v# 0) (.sub64 (v# 0) (.f64 0x3ff0000000000000))
          (.sub64 (.f64 0x3ff0000000000000) (v# 0)) (.f64 0x3ff0000000000000)
          (.f64 0xbfe0000000000000) (.f64 0xbff0000000000000))))
    (.ite (.lt64 (.f64 0x3fe0000000000000) (v# 0))
      (.ite (.lt64 (v# 0) (.f64 0x3ff0000000000000))
        (coreCall body (.f64 wC6) (.sub64 (.f64 0x3ff0000000000000) (v# 0)) (.f64 0x3ff0000000000000)
          (v# 0) (.sub64 (.f64 0x3ff0000000000000) (v# 0)) (.f64 0) (.f64 0xbff0000000000000))
        (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 0))
          (.ite (.lt64 (v# 0) (.f64 0x4000000000000000))
            (coreCall body (.f64 wC6) (.sub64 (v# 0) (.f64 0x3ff0000000000000)) (v# 0) (v# 0)
              (.sub64 (v# 0) (.f64 0x3ff0000000000000)) (.f64 0x3fe0000000000000)
              (.f64 0x3ff0000000000000))
            (coreCall body (.f64 wC3) (.f64 0x3ff0000000000000) (v# 0) (v# 0)
              (.f64 0x3ff0000000000000) (.f64 0xbfe0000000000000) (.f64 0xbff0000000000000)))
          (.f64 wC6)))
      (.call (ps := [.f64]) "dilogf_p0_series" .hot serIR (.tcons (v# 0) .tnil)))

/-- The program, on the binary64 program `body` of `log`. -/
def dilogFn (body : Exp [.f64] .f64) (name : String) : Fn1 :=
  ⟨name, .let_ "" (.bits (v# 0))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.rnd (.let_ "" (.ext (v# 1)) (mainIR body)))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
        (.ofBits (.word 0xff800000#32)) (.ofBits (.word 0x7fc00000#32))))⟩

private theorem ser_eval (pool : Nat → Binary32) (z : Binary64) :
    serIR.evalP pool (.cons z .nil) = serF z := by
  unfold serIR serF
  simp only [Exp.evalP]
  rw [horIR_eval]
  rfl

private theorem core_eval {Γ : List Ty} (pool : Nat → Binary32) (ρ : Env Γ) (n64 : String)
    (body : Exp [.f64] .f64) (hpool : pool = fun w => ExecFloat.Binary.ofNatBits w)
    (c n d p q h s : Exp Γ .f64) :
    (coreCall body c n d p q h s).evalP pool ρ =
      core (Fn1D.run ⟨n64, body⟩) (c.evalP pool ρ) (n.evalP pool ρ) (d.evalP pool ρ) (p.evalP pool ρ)
        (q.evalP pool ρ) (h.evalP pool ρ) (s.evalP pool ρ) := by
  subst hpool
  unfold coreCall coreIR core
  rw [← ser_eval (fun w => ExecFloat.Binary.ofNatBits w)]
  rfl

theorem dilogFn_run (n64 : String) (body : Exp [.f64] .f64) (name : String) (x : Binary32) :
    (dilogFn body name).run x = dilogF (Fn1D.run ⟨n64, body⟩) x := by
  unfold dilogFn Fn1.run Exp.eval mainIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, core_eval _ _ n64 body rfl]
  unfold dilogF mainF
  rfl

end Mathri.Special.Dilog
