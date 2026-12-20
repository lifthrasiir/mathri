/-
The product chain of the binary64 `lgamma` (`Mathri.Tgamma.ddChain`) with factors up to `2^5` and
the products bounded per prefix (`ddChain_spec'`), not uniformly as in the binary64 `tgamma`
(`Mathri.Tgamma.ddChain_spec`): its chain runs up to 17 factors up to `17.5`.
-/
module

public import Mathri.Tgamma.F64.Chain

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Tgamma FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **One step**, for `|V|` and `|V·f|` from `2^-98` to `2^58`, `|f|` from `2^-400` to `2^5`. -/
theorem ddr_step' (nf : Bool) {h l f : Binary64} {V ε c : ℝ} (hd : DDR h l V ε c)
    (hε : ε ≤ 1 / 2 ^ 50) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2 ^ 46) (ff : Fin64 f)
    (hf0 : 1 / 2 ^ 400 ≤ |val f|) (hf : |val f| ≤ 2 ^ 5) (hV0 : 1 / 2 ^ 98 ≤ |V|) (hV : |V| ≤ 2 ^ 58)
    (hVf0 : 1 / 2 ^ 98 ≤ |V * val f|) (hVf : |V * val f| ≤ 2 ^ 58) :
    DDR (ddMD nf h l f).1 (ddMD nf h l f).2 (V * val f) (ε + 1 / 2 ^ 93) (c + 1 / 2 ^ 51) := by
  obtain ⟨hh1, hh2⟩ := ddr_h hd hε hc
  obtain ⟨fh, fl, he, hl⟩ := hd
  have hF := abs_nonneg (val f)
  have hhf : |val h * val f| = |val h| * |val f| := abs_mul _ _
  rw [abs_mul] at hVf0 hVf
  have k1 : |V| / 2 * |val f| ≤ |val h| * |val f| := mul_le_mul_of_nonneg_right hh1 hF
  have k2 : |val h| * |val f| ≤ 2 * |V| * |val f| := mul_le_mul_of_nonneg_right hh2 hF
  obtain ⟨fp, fq, -, hpq, hq⟩ := tg_step nf fh fl ff (by linarith only [hh1, hV0])
    (by linarith only [hh2, hV]) hf0 hf (by rw [hhf]; linarith only [k1, hVf0])
    (by rw [hhf]; linarith only [k2, hVf]) hc0 (hc.trans (by norm_num)) hl
  refine ⟨fp, fq, ?_, hq⟩
  have e : val (ddMD nf h l f).1 + val (ddMD nf h l f).2 - V * val f =
      (val (ddMD nf h l f).1 + val (ddMD nf h l f).2 - (val h + val l) * val f) +
        (val h + val l - V) * val f := by ring
  rw [e, abs_mul V]
  have g1 := abs_add_le (val (ddMD nf h l f).1 + val (ddMD nf h l f).2 - (val h + val l) * val f)
    ((val h + val l - V) * val f)
  have g2 : |(val h + val l - V) * val f| ≤ ε * |V| * |val f| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right he hF
  have g4 : 0 ≤ |V| * |val f| := by positivity
  rw [hhf] at hpq
  linarith only [g1, g2, k2, g4, hpq]

/-- **The chain**, with every prefix product of `V` from `2^-98` to `2^58`. -/
theorem ddChain_spec' (nf : Bool) : ∀ (fs : List Binary64) {h l : Binary64} {V ε c : ℝ},
    DDR h l V ε c → (∀ f ∈ fs, Fin64 f ∧ 1 / 2 ^ 400 ≤ |val f| ∧ |val f| ≤ 2 ^ 5) → 0 ≤ ε → 0 ≤ c →
    ε + fs.length / 2 ^ 93 ≤ 1 / 2 ^ 50 → c + fs.length / 2 ^ 51 ≤ 1 / 2 ^ 46 →
    (∀ i ≤ fs.length, 1 / 2 ^ 98 ≤ |V * ((fs.take i).map val).prod| ∧
      |V * ((fs.take i).map val).prod| ≤ 2 ^ 58) →
    DDR (ddChain nf (h, l) fs).1 (ddChain nf (h, l) fs).2 (V * (fs.map val).prod)
      (ε + fs.length / 2 ^ 93) (c + fs.length / 2 ^ 51)
  | [], h, l, V, ε, c, hd, _, _, _, _, _, _ => by
    simpa [ddChain] using hd
  | f :: fs, h, l, V, ε, c, hd, hf, hε0, hc0, hε, hc, hP => by
    obtain ⟨ff, hf0, hf5⟩ := hf f (by simp)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hε hc
    have hfl : (0 : ℝ) ≤ fs.length := Nat.cast_nonneg _
    have p0 := hP 0 (by simp)
    have p1 := hP 1 (by simp)
    simp only [List.take_zero, List.map_nil, List.prod_nil, mul_one, List.take_succ_cons,
      List.map_cons, List.prod_cons] at p0 p1
    have step := ddr_step' nf hd (by linarith only [hε, hfl]) hc0 (by linarith only [hc, hfl])
      ff hf0 hf5 p0.1 p0.2 p1.1 p1.2
    have ih := ddChain_spec' nf fs step (fun g hg => hf g (by simp [hg])) (by positivity)
      (by positivity) (by linarith only [hε]) (by linarith only [hc]) (fun i hi => by
        have := hP (i + 1) (by simp; omega)
        simp only [List.take_succ_cons, List.map_cons, List.prod_cons] at this
        rwa [← mul_assoc] at this)
    simp only [ddChain, List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e1 : V * (val f * (fs.map val).prod) = V * val f * (fs.map val).prod := by ring
    have e2 : ε + (fs.length + 1) / 2 ^ 93 = ε + 1 / 2 ^ 93 + fs.length / 2 ^ 93 := by ring
    have e3 : c + (fs.length + 1) / 2 ^ 51 = c + 1 / 2 ^ 51 + fs.length / 2 ^ 51 := by ring
    rw [e1, e2, e3]
    exact ih

end Mathri.Lgamma
