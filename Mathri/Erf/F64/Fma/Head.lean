/-
The head of a polynomial as a double-double with FMA, in any rounding mode (`hddF`), the FMA variant
of `Mathri.F64.hddM`: for words `c0h`, `c0l`, `c1h`, an argument `z` and a binary64 `r ≈ ρ` (the
program's tail), the pair `(s, l)` with `s + l ≈ c0h + c0l + z·c1h + z·ρ`:

    p1 = z·c1h,  pe = fma(z, c1h, -p1)             p1 + pe = z·c1h exactly (`twoProd400`)
    s  = c0h + p1
    e  = (c0h - s) + p1                            c0h - s exact (`Mathri.F64.f2s_first_onGrid`)
    l  = ((e + c0l) + pe) + z·r

It takes the place of the split of `z` (`zh = hi(z, 26)`) and of its three operations. Every
operation rounds in the caller's mode. `hddF_spec` has the statement of `Mathri.F64.hddM_spec`
(without the 26-bit hypothesis on `c1h`), with the same bounds `hddE` and `hddL`, so the
certificates of the cells apply unchanged.
-/
module

public import Mathri.F64.HornerDD
public import Mathri.Erf.F64.Poly
public import Mathri.Erf.F64.Fma.TwoProd
import Mathri.F64.ModeDD
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The pair `(s, l)` in the mode `m`. -/
noncomputable def hddF (m : Mode) (c0h c0l c1h z r : Binary64) : Binary64 × Binary64 :=
  let p1 := mul64M m z c1h
  let pe := fma64M m z c1h (-p1)
  let s := add64M m c0h p1
  let e := add64M m (sub64M m c0h s) p1
  (s, add64M m (add64M m (add64M m e c0l) pe) (mul64M m z r))

/-- The bound on the error, with `P = R·A1`, `Q = R·Br`, `T = R·Er`, and `Ep` the error
of `p1`. -/
noncomputable def hfE (A0 A0l P Q T Ep : ℝ) : ℝ :=
  let Es := (A0 + P + Ep) / 2 ^ 52 + 1 / 2 ^ 1074
  let Ee := Es / 2 ^ 52 + 1 / 2 ^ 1074
  let E1 := (Es + Ee + A0l) / 2 ^ 52 + 1 / 2 ^ 1074
  let E2 := (Es + Ee + A0l + E1 + Ep) / 2 ^ 52 + 1 / 2 ^ 1074
  let Et := Q / 2 ^ 52 + 1 / 2 ^ 1074
  let El := (Es + Ee + A0l + E1 + Ep + E2 + (Q + Et)) / 2 ^ 52 + 1 / 2 ^ 1074
  Ee + E1 + E2 + Et + T + El

/-- The bound on `|l|`. -/
noncomputable def hfL (A0 A0l P Q Ep : ℝ) : ℝ :=
  let Es := (A0 + P + Ep) / 2 ^ 52 + 1 / 2 ^ 1074
  let Ee := Es / 2 ^ 52 + 1 / 2 ^ 1074
  let E1 := (Es + Ee + A0l) / 2 ^ 52 + 1 / 2 ^ 1074
  let E2 := (Es + Ee + A0l + E1 + Ep) / 2 ^ 52 + 1 / 2 ^ 1074
  let Et := Q / 2 ^ 52 + 1 / 2 ^ 1074
  let El := (Es + Ee + A0l + E1 + Ep + E2 + (Q + Et)) / 2 ^ 52 + 1 / 2 ^ 1074
  Es + Ee + A0l + E1 + Ep + E2 + (Q + Et) + El

private theorem onGrid_abs' {v : ℝ} (h : OnGrid v) : OnGrid |v| := by
  rcases abs_choice v with e | e <;> rw [e]
  · exact h
  · exact onGrid_neg h

private theorem rnd' {v z B : ℝ} (he : |v - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |v - z| ≤ B / 2 ^ 52 + 1 / 2 ^ 1074 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have h2 : 2 * η = 1 / 2 ^ 1074 := by unfold η; norm_num
  rw [hu, h2] at he
  have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  linarith only [he, this]

private theorem abs_le_add' {v z : ℝ} {B E : ℝ} (he : |v - z| ≤ E) (hz : |z| ≤ B) : |v| ≤
    B + E :=
  by
  have := abs_sub_abs_le_abs_sub v z; linarith only [this, he, hz]

private theorem small' {B : ℝ} (_h0 : 0 ≤ B) (h : B ≤ 64) : B / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 1 :=
    by
  have : B / 2 ^ 52 ≤ 64 / 2 ^ 52 := by gcongr
  linarith only [this, show (64 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 1 by norm_num]

private theorem nn' {B : ℝ} (h0 : 0 ≤ B) : 0 ≤ B / 2 ^ 52 + 1 / 2 ^ 1074 := by positivity

private theorem big64' {x : ℝ} (h : |x| ≤ 2 ^ 64) : |x| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
              exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

set_option maxHeartbeats 1000000 in
/-- **The double-double head with FMA in any mode**, with the error `Ep` of `p1` as a parameter. -/
theorem hddF_core (m : Mode) {c0h c0l c1h z r : Binary64} {A0 A0l A1 R Br Er ρ : ℝ}
    (f0 : Fin64 c0h) (f0l : Fin64 c0l) (f1 : Fin64 c1h) (fz : Fin64 z) (fr : Fin64 r)
    (h0 : |val c0h| ≤ A0) (h0l : |val c0l| ≤ A0l) (h1 : |val c1h| ≤ A1) (hz : |val z| ≤ R)
    (hr : |val r| ≤ Br) (hρ : |val r - ρ| ≤ Er)
    (hA0 : A0 ≤ 4) (hA0l : A0l ≤ 1) (hA1 : A1 ≤ 4) (hR1 : R ≤ 1) (hBr : Br ≤ 4)
    (hc1n : (2 : ℝ) ^ (-400 : ℤ) ≤ |val c1h|)
    (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|)
    (hc0 : val c0h = 0 ∨ (R * A1 ≤ |val c0h| ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val c0h|))
    {Ep : ℝ} (hEp0 : 0 ≤ Ep) (hEp1 : Ep ≤ 1)
    (hEp : |val (mul64M m z c1h) - val z * val c1h| ≤ Ep) :
    Fin64 (hddF m c0h c0l c1h z r).1 ∧ Fin64 (hddF m c0h c0l c1h z r).2 ∧
      |val (hddF m c0h c0l c1h z r).1 + val (hddF m c0h c0l c1h z r).2 -
        (val c0h + val c0l + val z * val c1h + val z * ρ)| ≤
          hfE A0 A0l (R * A1) (R * Br) (R * Er) Ep ∧
      |val (hddF m c0h c0l c1h z r).2| ≤ hfL A0 A0l (R * A1) (R * Br) Ep := by
  unfold hddF
  dsimp only [add64M, sub64M, mul64M, fma64M] at *
  have hR0 : (0 : ℝ) ≤ R := (abs_nonneg _).trans hz
  have hA10 : (0 : ℝ) ≤ A1 := (abs_nonneg _).trans h1
  have hA00 : (0 : ℝ) ≤ A0 := (abs_nonneg _).trans h0
  have hA0l0 : (0 : ℝ) ≤ A0l := (abs_nonneg _).trans h0l
  have hBr0 : (0 : ℝ) ≤ Br := (abs_nonneg _).trans hr
  have hRA0 : (0 : ℝ) ≤ R * A1 := mul_nonneg hR0 hA10
  have hRB0 : (0 : ℝ) ≤ R * Br := mul_nonneg hR0 hBr0
  have hRA : R * A1 ≤ 4 := by
    have := mul_le_mul hR1 hA1 hA10 zero_le_one; linarith only [this]
  have hRB : R * Br ≤ 4 := by
    have := mul_le_mul hR1 hBr hBr0 zero_le_one; linarith only [this]
  have hpb : |val z * val c1h| ≤ R * A1 := by
    rw [abs_mul]; exact mul_le_mul hz h1 (abs_nonneg _) hR0
  -- `p1 = z·c1h` and its exact error
  obtain ⟨fp1, fpe, vpe⟩ := twoProd400 m fz f1 (hpb.trans (hRA.trans (by norm_num))) (by
    rcases hz0 with h | h
    · exact Or.inl (by rw [h, zero_mul])
    · exact Or.inr ⟨by rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by norm_num]; exact h,
        by rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by norm_num]; exact hc1n⟩)
  have h4 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨-, vp1⟩ := mulM_spec m fz f1 (by linarith only [hpb, hRA, h4, (abs_le.1 hpb).1])
  generalize hp1d : (ExecFloat.Binary.mul z c1h m) = p1 at *
  generalize hped : (ExecFloat.Binary.fma z c1h (-p1) m) = pe at *
  have hp1v : |val p1| ≤ R * A1 + Ep := abs_le_add' hEp hpb
  have hpev : |val pe| ≤ Ep := by
    rw [vpe, abs_sub_comm]; exact hEp
  -- `|p1| ≤ |c0h|`
  have hp1c : val c0h = 0 ∨ |val p1| ≤ |val c0h| := by
    rcases hc0 with h | ⟨h, -⟩
    · exact Or.inl h
    · refine Or.inr ?_
      have hb := roundAtM_between m (onGrid_neg (onGrid_abs' (onGrid_val f0))) (onGrid_abs'
        (onGrid_val f0))
        (z := val z * val c1h) (by linarith only [(abs_le.1 hpb).1,
          h]) (by linarith only [(abs_le.1 hpb).2, h])
      rw [← vp1] at hb
      exact abs_le.2 hb
  -- s = c0h + p1
  have hsb : |val c0h + val p1| ≤ A0 + (R * A1 + Ep) :=
    (abs_add_le _ _).trans (add_le_add h0 hp1v)
  have hsz : A0 + (R * A1 + Ep) ≤ 2 ^ 64 := by linarith only [hA0, hRA, hEp1]
  obtain ⟨fs, es, -⟩ := rm_add m f0 fp1 h0 hp1v hsz
  generalize hsd : (ExecFloat.Binary.add c0h p1 m) = s at *
  set Es : ℝ := (A0 + R * A1 + Ep) / 2 ^ 52 + 1 / 2 ^ 1074 with hEsd
  have es' : |val s - (val c0h + val p1)| ≤ Es := by
    have := rnd' es hsb; rw [hEsd]; rwa [← add_assoc] at this
  -- d = c0h - s, exactly
  have gd : OnGrid (val c0h - val s) := by
    obtain ⟨-, vs⟩ := addM_spec m f0 fp1 (big64' (hsb.trans (by linarith only [hsz])))
    rw [← hsd, vs]
    rcases hc0 with hc0 | ⟨hc0, hc0b⟩
    · rw [hc0, zero_add, roundAtM_of_onGrid m (onGrid_val fp1), zero_sub]
      exact onGrid_neg (onGrid_val fp1)
    · refine f2s_first_onGrid m (onGrid_val f0) (onGrid_val fp1) ?_ hc0b
      rcases hp1c with h | h
      · rw [hc0 |> fun _ => h] at hc0b; simp at hc0b; linarith only [hc0b,
          two_zpow_pos (-1000 : ℤ)]
      · exact h
  have hEs0 : 0 ≤ Es := by rw [hEsd]; positivity
  have hEs1 : Es ≤ 1 := by
    rw [hEsd]
    have := small' (B := A0 + R * A1 + Ep) (by linarith only [hA00, hRA0,
      hEp0]) (by linarith only [hA0, hRA, hEp1])
    exact this
  have hdb : |val c0h - val s| ≤ 2 * A0 + R * A1 + Ep + 1 := by
    have a1 := abs_sub (val c0h) (val s)
    have a2 := abs_sub_abs_le_abs_sub (val s) (val c0h + val p1)
    have a3 := abs_add_le (val c0h) (val p1)
    linarith only [a1, a2, a3, es', h0, hp1v, hEs1, hEsd]
  obtain ⟨fd, vd⟩ := subM_exact m f0 fs (big64' (hdb.trans (by linarith only [hA0, hRA,
      hEp1]))) gd
  generalize hdd : (ExecFloat.Binary.sub c0h s m) = d at *
  -- e = d + p1
  have hdp' : |val d + val p1| ≤ Es := by
    rw [vd, show val c0h - val s + val p1 = -(val s - (val c0h + val p1)) by ring,
      abs_neg]; exact es'
  have hdv : |val d| ≤ 2 * A0 + R * A1 + Ep + 1 := by rw [vd]; exact hdb
  obtain ⟨fe, ee, -⟩ := rm_add m fd fp1 hdv hp1v (by linarith only [hRA, hA0, hEp1])
  generalize hed : (ExecFloat.Binary.add d p1 m) = e at *
  set Ee : ℝ := Es / 2 ^ 52 + 1 / 2 ^ 1074 with hEed
  have ee' : |val e - (val d + val p1)| ≤ Ee := rnd' ee hdp'
  have hEe1 : Ee ≤ 1 := small' hEs0 (by linarith only [hEs1])
  have hEe0 : 0 ≤ Ee := nn' hEs0
  have heb : |val e| ≤ Es + Ee := abs_le_add' ee' hdp'
  -- a1 = e + c0l
  have ha1b : |val e + val c0l| ≤ Es + Ee + A0l := (abs_add_le _ _).trans (add_le_add heb h0l)
  obtain ⟨fa1, ea1, -⟩ := rm_add m fe f0l heb h0l (by linarith only [hEs1, hEe1, hA0l])
  generalize ha1d : (ExecFloat.Binary.add e c0l m) = a1 at *
  set E1 : ℝ := (Es + Ee + A0l) / 2 ^ 52 + 1 / 2 ^ 1074 with hE1d
  have ea1' : |val a1 - (val e + val c0l)| ≤ E1 := rnd' ea1 ha1b
  have hE11 : E1 ≤ 1 := small' (by linarith only [hEs0, hEe0, hA0l0]) (by linarith only [hEs1,
      hEe1,
    hA0l])
  have hE10 : 0 ≤ E1 := nn' (by linarith only [hEs0, hEe0, hA0l0])
  have ha1 : |val a1| ≤ Es + Ee + A0l + E1 := abs_le_add' ea1' ha1b
  -- a2 = a1 + pe
  have ha2b : |val a1 + val pe| ≤ Es + Ee + A0l + E1 + Ep :=
      (abs_add_le _ _).trans (add_le_add ha1
    hpev)
  obtain ⟨fa2, ea2, -⟩ := rm_add m fa1 fpe ha1 hpev (by linarith only [hEs1, hEe1, hA0l, hE11,
    hEp1])
  generalize ha2d : (ExecFloat.Binary.add a1 pe m) = a2 at *
  set E2 : ℝ := (Es + Ee + A0l + E1 + Ep) / 2 ^ 52 + 1 / 2 ^ 1074 with hE2d
  have ea2' : |val a2 - (val a1 + val pe)| ≤ E2 := rnd' ea2 ha2b
  have ha2 : |val a2| ≤ Es + Ee + A0l + E1 + Ep + E2 := abs_le_add' ea2' ha2b
  have hE21 : E2 ≤ 1 := small' (by linarith only [hEs0, hEe0, hA0l0, hE10, hEp0])
    (by linarith only [hEs1, hEe1, hA0l, hE11, hEp1])
  have hE20 : 0 ≤ E2 := nn' (by linarith only [hEs0, hEe0, hA0l0, hE10, hEp0])
  -- t = z·r
  have htb : |val z * val r| ≤ R * Br := by
    rw [abs_mul]; exact mul_le_mul hz hr (abs_nonneg _) hR0
  obtain ⟨ft, et, -⟩ := rm_mul m fz fr hz hr (by linarith only [hRB])
  generalize htd : (ExecFloat.Binary.mul z r m) = t at *
  set Et : ℝ := (R * Br) / 2 ^ 52 + 1 / 2 ^ 1074 with hEtd
  have et' : |val t - val z * val r| ≤ Et := rnd' et htb
  have ht : |val t| ≤ R * Br + Et := abs_le_add' et' htb
  have hEt1 : Et ≤ 1 := small' hRB0 (by linarith only [hRB])
  -- l = a2 + t
  have hlb : |val a2 + val t| ≤ Es + Ee + A0l + E1 + Ep + E2 + (R * Br + Et) :=
    (abs_add_le _ _).trans (add_le_add ha2 ht)
  obtain ⟨fl, el, -⟩ := rm_add m fa2 ft ha2 ht (by
    linarith only [hEs1, hEe1, hA0l, hE11, hEp1, hE21, hRB, hEt1])
  generalize hld : (ExecFloat.Binary.add a2 t m) = l at *
  set El : ℝ := (Es + Ee + A0l + E1 + Ep + E2 + (R * Br + Et)) / 2 ^ 52 + 1 / 2 ^ 1074 with hEld
  have el' : |val l - (val a2 + val t)| ≤ El := rnd' el hlb
  have hl : |val l| ≤ Es + Ee + A0l + E1 + Ep + E2 + (R * Br + Et) + El := abs_le_add' el' hlb
  -- the sum
  have hzr : |val z * (val r - ρ)| ≤ R * Er := by
    rw [abs_mul]; exact mul_le_mul hz hρ (abs_nonneg _) hR0
  have hz1 : val z * val c1h = val p1 + val pe := by rw [vpe]; ring
  have key : val s + val l - (val c0h + val c0l + val z * val c1h + val z * ρ) =
      (val e - (val d + val p1)) + (val a1 - (val e + val c0l)) +
        (val a2 - (val a1 + val pe)) +
        (val t - val z * val r) + val z * (val r - ρ) + (val l - (val a2 + val t)) := by
    rw [hz1, vd]; ring
  refine ⟨fs, fl, ?_, ?_⟩
  · rw [key]
    unfold hfE
    dsimp only
    have t1 := abs_add_le ((val e - (val d + val p1)) + (val a1 - (val e + val c0l)) +
        (val a2 - (val a1 + val pe)) +
        (val t - val z * val r) + val z * (val r - ρ)) (val l - (val a2 + val t))
    have t2 := abs_add_le ((val e - (val d + val p1)) + (val a1 - (val e + val c0l)) +
        (val a2 - (val a1 + val pe)) +
        (val t - val z * val r)) (val z * (val r - ρ))
    have t3 := abs_add_le ((val e - (val d + val p1)) + (val a1 - (val e + val c0l)) +
        (val a2 - (val a1 + val pe))) (val t - val z * val r)
    have t4 := abs_add_le ((val e - (val d + val p1)) + (val a1 - (val e + val c0l)))
        (val a2 - (val a1 + val pe))
    have t5 := abs_add_le (val e - (val d + val p1)) (val a1 - (val e + val c0l))
    linarith only [t1, t2, t3, t4, t5, ee', ea1', ea2', et', hzr, el', hEsd, hEed, hE1d, hE2d, hEtd,
      hEld]
  · unfold hfL
    dsimp only
    linarith only [hl, hEsd, hEed, hE1d, hE2d, hEtd, hEld]

/-- The bound `hfE` is within `hddE`, for `Ep` zero or within `P/2^52 + 2^-1074` with
`P ≥ 2^-800`. -/
private theorem hf_le {A0 A0l A1 R Br Er : ℚ} (hA0 : 0 ≤ A0) (hA0l : 0 ≤ A0l) (hA1 : 0 ≤ A1)
    (hR : 0 ≤ R)
    (hBr : 0 ≤ Br) (hEr : 0 ≤ Er) {Ep : ℝ} (hEp0 : 0 ≤ Ep)
    (hEp : Ep = 0 ∨ (Ep ≤ (R : ℝ) * A1 / 2 ^ 52 + 1 / 2 ^ 1074 ∧
    1 / 2 ^ 800 ≤ (R : ℝ) * A1)) :
    hfE A0 A0l (R * A1) (R * Br) (R * Er) Ep ≤ (hddE A0 A0l A1 R Br Er : ℚ) ∧
      hfL A0 A0l (R * A1) (R * Br) Ep ≤ (hddL A0 A0l A1 R Br : ℚ) := by
  have p0 : (0 : ℝ) ≤ (R : ℝ) * A1 :=
      mul_nonneg (by exact_mod_cast hR) (by exact_mod_cast hA1)
  have q0 : (0 : ℝ) ≤ (R : ℝ) * Br :=
      mul_nonneg (by exact_mod_cast hR) (by exact_mod_cast hBr)
  have t0 : (0 : ℝ) ≤ (R : ℝ) * Er :=
      mul_nonneg (by exact_mod_cast hR) (by exact_mod_cast hEr)
  have a0 : (0 : ℝ) ≤ A0 := by exact_mod_cast hA0
  have a0l : (0 : ℝ) ≤ A0l := by exact_mod_cast hA0l
  unfold hfE hfL hddE hddL ddU ddH
  push_cast
  rcases hEp with h | ⟨h, hP⟩
  · subst h
    constructor <;> nlinarith [p0, q0, t0, a0, a0l]
  · constructor <;> nlinarith [p0, q0, t0, a0, a0l, hEp0, h, hP]

set_option maxHeartbeats 1000000 in
/-- **The double-double head with FMA in any mode**: the statement of `Mathri.F64.hddM_spec`, with
the bounds `hddE` and `hddL`. -/
theorem hddF_spec (m : Mode) {c0h c0l c1h z r : Binary64} {A0 A0l A1 R Br Er : ℚ} {ρ : ℝ}
    (f0 : Fin64 c0h) (f0l : Fin64 c0l) (f1 : Fin64 c1h) (fz : Fin64 z) (fr : Fin64 r)
    (h0 : |val c0h| ≤ A0) (h0l : |val c0l| ≤ A0l) (h1 : |val c1h| ≤ A1) (hz : |val z| ≤ R)
    (hr : |val r| ≤ Br) (hρ : |val r - ρ| ≤ Er)
    (hA0 : A0 ≤ 4) (hA0l : A0l ≤ 1) (hA1 : A1 ≤ 4) (hR1 : R ≤ 1) (hBr : Br ≤ 4)
    (hc1n : (2 : ℝ) ^ (-400 : ℤ) ≤ |val c1h|)
    (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|)
    (hc0 : val c0h = 0 ∨ (R * A1 ≤ |val c0h| ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val c0h|)) :
    Fin64 (hddF m c0h c0l c1h z r).1 ∧ Fin64 (hddF m c0h c0l c1h z r).2 ∧
      |val (hddF m c0h c0l c1h z r).1 + val (hddF m c0h c0l c1h z r).2 -
        (val c0h + val c0l + val z * val c1h + val z * ρ)| ≤ hddE A0 A0l A1 R Br Er ∧
      |val (hddF m c0h c0l c1h z r).2| ≤ hddL A0 A0l A1 R Br := by
  have hA00 : (0 : ℚ) ≤ A0 := by exact_mod_cast (abs_nonneg _).trans h0
  have hA0l0 : (0 : ℚ) ≤ A0l := by exact_mod_cast (abs_nonneg _).trans h0l
  have hA10 : (0 : ℚ) ≤ A1 := by exact_mod_cast (abs_nonneg _).trans h1
  have hR0 : (0 : ℚ) ≤ R := by exact_mod_cast (abs_nonneg _).trans hz
  have hBr0 : (0 : ℚ) ≤ Br := by exact_mod_cast (abs_nonneg _).trans hr
  have hEr0 : (0 : ℚ) ≤ Er := by exact_mod_cast (abs_nonneg _).trans hρ
  have hR1' : (R : ℝ) ≤ 1 := by exact_mod_cast hR1
  have hA1' : (A1 : ℝ) ≤ 4 := by exact_mod_cast hA1
  have hRA : (R : ℝ) * A1 ≤ 4 := by
    have := mul_le_mul hR1' hA1' (by exact_mod_cast hA10) zero_le_one; linarith only [this]
  have hpb : |val z * val c1h| ≤ (R : ℝ) * A1 := by
    rw [abs_mul]; exact mul_le_mul hz h1 (abs_nonneg _) (by exact_mod_cast hR0)
  have hz' : |val z| ≤ (R : ℝ) := hz
  -- the rounding of `p1`
  have hmul : |val (ExecFloat.Binary.mul z c1h m) - val z * val c1h| ≤
      (R : ℝ) * A1 / 2 ^ 52 + 1 / 2 ^ 1074 ∧
      (val z = 0 → val (ExecFloat.Binary.mul z c1h m) = val z * val c1h) := by
    obtain ⟨-, vp1⟩ := mulM_spec m fz f1 (by
      linarith only [hpb, hRA, show (4 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num, (abs_le.1 hpb).1])
    refine ⟨?_, fun h => ?_⟩
    · have := roundAtM_err m (val z * val c1h)
      rw [← vp1] at this
      exact rnd' this hpb
    · rw [vp1, h, zero_mul]; exact roundAtM_of_onGrid m onGrid_zero
  have hEp1 : (R : ℝ) * A1 / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 1 :=
      small' (by positivity) (by linarith only
    [hRA])
  have hEp0 : (0 : ℝ) ≤ (R : ℝ) * A1 / 2 ^ 52 + 1 / 2 ^ 1074 := nn' (by positivity)
  have hcore := fun {Ep : ℝ} (e0 : 0 ≤ Ep) (e1 : Ep ≤ 1)
      (hEp : |val (mul64M m z c1h) - val z * val c1h| ≤ Ep) =>
    hddF_core m (A0 := (A0 : ℝ)) (A0l := (A0l : ℝ)) (A1 := (A1 : ℝ)) (R := (R : ℝ)) (Br :=
    (Br : ℝ))
      (Er := (Er : ℝ)) (ρ := ρ) f0 f0l f1 fz fr h0 h0l h1 hz hr hρ (by exact_mod_cast hA0)
      (by exact_mod_cast hA0l) hA1' hR1' (by exact_mod_cast hBr) hc1n hz0 hc0 e0 e1 hEp
  rcases hz0 with hz0 | hz0'
  · -- `z = 0`: the product is exact
    obtain ⟨fa, fb, hs, hl⟩ := hcore (Ep := 0) le_rfl zero_le_one (by
      rw [hmul.2 hz0, sub_self, abs_zero])
    have hh := hf_le hA00 hA0l0 hA10 hR0 hBr0 hEr0 (Ep := 0) le_rfl (Or.inl rfl)
    refine ⟨fa, fb, ?_, ?_⟩
    · exact hs.trans hh.1
    · exact hl.trans hh.2
  · -- `2^-400 ≤ |z|`: `R·A1 ≥ 2^-800`
    obtain ⟨fa, fb, hs, hl⟩ := hcore hEp0 hEp1 hmul.1
    have hP : 1 / 2 ^ 800 ≤ (R : ℝ) * A1 := by
      have a1 : (2 : ℝ) ^ (-400 : ℤ) ≤ R := hz0'.trans hz
      have a2 : (2 : ℝ) ^ (-400 : ℤ) ≤ A1 := hc1n.trans h1
      have := mul_le_mul a1 a2 (by positivity) (le_trans (by positivity) a1)
      refine le_trans ?_ this
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have hh := hf_le hA00 hA0l0 hA10 hR0 hBr0 hEr0 hEp0 (Or.inr ⟨le_rfl, hP⟩)
    refine ⟨fa, fb, ?_, ?_⟩
    · exact hs.trans hh.1
    · exact hl.trans hh.2

private theorem fin_zero64' : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  have h := val_ofNatBits_grid false 0 0 (by norm_num) (by norm_num) (Or.inl rfl)
  simpa using h

set_option maxHeartbeats 1000000 in
/-- **The head with `c0 = 0` and FMA**, relative to `z` (the small path of `erf`): `s = z·c1h`
rounded, `l = pe + z·r` with the exact error `pe` of `s`. -/
theorem hddF_spec0 (m : Mode) {c1h z r : Binary64} {A1 Br Er ρ : ℝ}
    (f1 : Fin64 c1h) (fz : Fin64 z) (fr : Fin64 r)
    (h1 : |val c1h| ≤ A1) (hz : |val z| ≤ 1) (hr : |val r| ≤ Br) (hρ : |val r - ρ| ≤ Er)
    (hA1 : A1 ≤ 4) (hBr : Br ≤ 4)
    (hc1n : (2 : ℝ) ^ (-400 : ℤ) ≤ |val c1h|) (hz0 : (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    Fin64 (hddF m (f64w 0) (f64w 0) c1h z r).1 ∧ Fin64 (hddF m (f64w 0) (f64w 0) c1h z r).2 ∧
      |val (hddF m (f64w 0) (f64w 0) c1h z r).1 - val z * val c1h| ≤
        |val z| * |val c1h| / 2 ^ 52 + 1 / 2 ^ 1074 ∧
      |val (hddF m (f64w 0) (f64w 0) c1h z r).1 + val (hddF m (f64w 0) (f64w 0) c1h z r).2 -
        (val z * val c1h + val z * ρ)| ≤
          |val z| * (Er + 3 / 2 ^ 52 * (A1 / 2 ^ 26 + Br) + 1 / 2 ^ 600) ∧
      |val (hddF m (f64w 0) (f64w 0) c1h z r).2| ≤
        |val z| * (2 * (A1 / 2 ^ 26 + Br) + 1 / 2 ^ 600) := by
  unfold hddF
  dsimp only [add64M, sub64M, mul64M, fma64M]
  obtain ⟨fo, vo⟩ := fin_zero64'
  have hza := abs_nonneg (val z)
  have hA10 : 0 ≤ A1 := (abs_nonneg _).trans h1
  have hBr0 : 0 ≤ Br := (abs_nonneg _).trans hr
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have h2η : 2 * η = 1 / 2 ^ 1074 := by unfold η; norm_num
  have h8η : 8 * η ≤ |val z| * (1 / 2 ^ 600) := by
    have : 8 * η ≤ (2 : ℝ) ^ (-400 : ℤ) * (1 / 2 ^ 600) := by unfold η; norm_num
    exact this.trans (mul_le_mul_of_nonneg_right hz0 (by norm_num))
  have hp1b : |val z * val c1h| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul hz (h1.trans hA1) (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨-, fpe, vpe⟩ := twoProd400 m fz f1 (hp1b.trans (by norm_num)) (Or.inr
    ⟨by rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by norm_num]; exact hz0,
     by rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by norm_num]; exact hc1n⟩)
  obtain ⟨fp1, ep1, -⟩ := rm_mul (m := m) fz f1 hz (h1.trans hA1) (A := 1) (B :=
      4) (by norm_num)
  generalize hp1d : (ExecFloat.Binary.mul z c1h m) = p1 at *
  generalize hped : (ExecFloat.Binary.fma z c1h (-p1) m) = pe at *
  rw [hu, h2η, abs_mul] at ep1
  have hac : |val z| * |val c1h| ≤ |val z| * A1 := mul_le_mul_of_nonneg_left h1 hza
  have hZA : |val z| * A1 ≤ 4 := by
    have := mul_le_mul hz hA1 hA10 zero_le_one; linarith only [this]
  have hp1 : |val p1| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val p1) (val z * val c1h)
    rw [abs_mul] at hp1b
    have h5 : (1 : ℝ) / 2 ^ 52 * (|val z| * |val c1h|) + 1 / 2 ^ 1074 ≤ 1 := by
      linarith only [hac, hZA, show (1 : ℝ) / 2 ^ 52 * 4 + 1 / 2 ^ 1074 ≤ 1 by norm_num,
        mul_le_mul_of_nonneg_left (hac.trans hZA) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)]
    rw [abs_mul] at this
    linarith only [this, ep1, h5, hp1b]
  have hpe : |val pe| ≤ |val z| * A1 / 2 ^ 52 + 1 / 2 ^ 1074 := by
    rw [vpe, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left hac (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [ep1, this]
  have hpe2 : |val pe| ≤ 2 := by
    linarith only [hpe, hZA, show (4 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 2 by norm_num,
      mul_le_mul_of_nonneg_left (hZA) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)]
  -- s = 0 + p1
  obtain ⟨fs, vs⟩ := addM_exact m fo fp1 (by rw [vo, zero_add]; exact big64' (hp1.trans (by
    norm_num)))
    (by rw [vo, zero_add]; exact onGrid_val fp1)
  rw [vo, zero_add] at vs
  generalize hsd : (ExecFloat.Binary.add (f64w 0) p1 m) = s at *
  obtain ⟨fd, vd⟩ := subM_exact m fo fs (by
      rw [vo, zero_sub, abs_neg, vs]; exact big64' (hp1.trans (by norm_num)))
    (by rw [vo, zero_sub]; exact onGrid_neg (onGrid_val fs))
  generalize hdd : (ExecFloat.Binary.sub (f64w 0) s m) = d at *
  have hde : val d + val p1 = 0 := by rw [vd, vo, vs]; ring
  obtain ⟨fe, ve⟩ := addM_exact m fd fp1 (by rw [hde, abs_zero]; positivity)
    (by rw [hde]; exact onGrid_zero)
  rw [hde] at ve
  generalize hed : (ExecFloat.Binary.add d p1 m) = e at *
  obtain ⟨fa1, va1⟩ := addM_exact m fe fo (by rw [ve, vo, add_zero, abs_zero]; positivity)
    (by rw [ve, vo, add_zero]; exact onGrid_zero)
  rw [ve, vo, add_zero] at va1
  generalize ha1d : (ExecFloat.Binary.add e (f64w 0) m) = a1 at *
  obtain ⟨fa2, va2⟩ := addM_exact m fa1 fpe (by rw [va1, zero_add]; exact big64' (hpe2.trans (by
    norm_num)))
    (by rw [va1, zero_add]; exact onGrid_val fpe)
  rw [va1, zero_add] at va2
  generalize ha2d : (ExecFloat.Binary.add a1 pe m) = a2 at *
  -- t = z·r, l = a2 + t
  obtain ⟨ft, et, bt⟩ := rm_mul (m := m) fz fr hz (hr.trans hBr) (A := 1) (B := 4) (by norm_num)
  generalize htd : (ExecFloat.Binary.mul z r m) = t at *
  have hzr : |val z * val r| ≤ |val z| * Br := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr hza
  have hzB : |val z| * Br ≤ 4 := by
    have := mul_le_mul hz hBr hBr0 zero_le_one; linarith only [this]
  rw [hu, h2η] at et
  have et' : |val t - val z * val r| ≤ 1 / 2 ^ 52 * (|val z| * Br) + 1 / 2 ^ 1074 := by
    have := mul_le_mul_of_nonneg_left hzr (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [et, this]
  have htb : |val t| ≤ |val z| * Br * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 := by
    have := abs_sub_abs_le_abs_sub (val t) (val z * val r); linarith only [this, et', hzr]
  have htb4 : |val t| ≤ 5 := by
    linarith only [htb, hzB, show (4 : ℝ) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074 ≤ 5 by norm_num,
      mul_le_mul_of_nonneg_left hzB (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 52)]
  obtain ⟨fl, el, -⟩ := rm_add (m := m) fa2 ft (A := 2) (B := 5) (by rw [va2]; exact hpe2) htb4
    (by norm_num)
  generalize hld : (ExecFloat.Binary.add a2 t m) = l at *
  rw [hu, h2η] at el
  have hat : |val a2 + val t| ≤ |val z| * A1 / 2 ^ 52 + (|val z| * Br * (1 + 1 / 2 ^ 52) + 1 / 2 ^
    1074) +
      (1 / 2 ^ 1074) := by
    rw [va2]; have := abs_add_le (val pe) (val t); linarith only [this, hpe, htb]
  have el' : |val l - (val a2 + val t)| ≤ 1 / 2 ^ 52 * (|val z| * A1 / 2 ^ 52 +
      (|val z| * Br * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074) + 1 / 2 ^ 1074) + 1 / 2 ^ 1074 := by
    have := mul_le_mul_of_nonneg_left hat (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [el, this]
  have hzE : |val z * (val r - ρ)| ≤ |val z| * Er := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hρ hza
  have hZA0 : 0 ≤ |val z| * A1 := mul_nonneg hza hA10
  have hZB0 : 0 ≤ |val z| * Br := mul_nonneg hza hBr0
  refine ⟨fs, fl, ?_, ?_, ?_⟩
  · rw [vs]
    linarith only [ep1]
  · have key : val s + val l - (val z * val c1h + val z * ρ) =
        (val l - (val a2 + val t)) + (val t - val z * val r) + val z * (val r - ρ) := by
      rw [vs, va2, vpe]; ring
    rw [key]
    have a1 := abs_add_le ((val l - (val a2 + val t)) + (val t - val z * val r)) (val z * (val r -
      ρ))
    have a2' := abs_add_le (val l - (val a2 + val t)) (val t - val z * val r)
    linarith only [a1, a2', el', et', hzE, h8η, hZA0, hZB0]
  · have a1 := abs_sub_abs_le_abs_sub (val l) (val a2 + val t)
    have := mul_le_mul_of_nonneg_left (abs_nonneg (val a2 + val t)) (by norm_num : (0 : ℝ) ≤
        1 / 2 ^
      52)
    linarith only [a1, el', hat, h8η, hZA0, hZB0]

/-- The head with FMA keeps the promise of `Mathri.F64.hddM_spec`, for any `c1h`. -/
theorem hddF_headSpec : HeadSpec (fun _ => True) hddF := by
  intro m c0h c0l c1h z r A0 A0l A1 R Br Er ρ f0 f0l f1 fz fr h0 h0l h1 hz hr hρ hA0 hA0l hA1 hR1
    hBr _ hc1n hz0 hc0
  exact hddF_spec m f0 f0l f1 fz fr h0 h0l h1 hz hr hρ hA0 hA0l hA1 hR1 hBr hc1n hz0 hc0

/-- The head with FMA and `c0 = 0` keeps the promise of `HeadSpec0`. -/
theorem hddF_headSpec0 : HeadSpec0 (fun _ => True) hddF := by
  intro m c1h z r A1 Br Er ρ f1 fz fr h1 hz hr hρ hA1 hBr _ hc1n hz0
  obtain ⟨fs, fl, hsb, hsl, hl⟩ := hddF_spec0 m f1 fz fr h1 hz hr hρ hA1 hBr hc1n hz0
  have hP : (2 : ℝ) ^ (-800 : ℤ) ≤ |val z| * |val c1h| := by
    have := mul_le_mul hz0 hc1n (by positivity) (abs_nonneg _)
    rw [← zpow_add₀ (by norm_num)] at this
    norm_num at this ⊢
    exact this
  have hP4 : |val z| * |val c1h| ≤ 1 * 4 :=
    mul_le_mul hz (h1.trans hA1) (abs_nonneg _) (by norm_num)
  have hty : (1 : ℝ) / 2 ^ 1074 ≤ (1 / 2 ^ 26 - 1 / 2 ^ 52) * 2 ^ (-800 : ℤ) := by norm_num
  have hty2 := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 26 - 1 / 2 ^ 52)
  have a1 := abs_sub_abs_le_abs_sub (val z * val c1h) (val (hddF m (f64w 0) (f64w 0) c1h z r).1)
  have a2 := abs_sub_abs_le_abs_sub (val (hddF m (f64w 0) (f64w 0) c1h z r).1) (val z * val c1h)
  rw [abs_mul, abs_sub_comm] at a1
  rw [abs_mul] at a2
  refine ⟨fs, fl, ?_, ?_, hsl, hl⟩
  · linarith only [a1, hsb, hty, hty2]
  · linarith only [a2, hsb, hP4]

end Mathri.Erf
