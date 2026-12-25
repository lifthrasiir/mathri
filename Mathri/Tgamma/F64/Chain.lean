/-
The product chain of the binary64 `tgamma` kernel: a double-double times doubles from `1/2` to `9`
(`ddChain`), each step `Mathri.Tgamma.ddMD`. `DDR h l V ε c`: `h + l` within `ε·|V|` of `V`, with
`|l| ≤ c·|h|`; a step keeps it with `ε + 2^-93` and `c + 2^-51` (`ddr_step`, `ddChain_spec`).
-/
module

public import Mathri.Tgamma.F64.DD

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `h + l` within `ε·|V|` of `V`, with `|l| ≤ c·|h|`. -/
def DDR (h l : Binary64) (V ε c : ℝ) : Prop :=
  Fin64 h ∧ Fin64 l ∧ |val h + val l - V| ≤ ε * |V| ∧ |val l| ≤ c * |val h|

/-- The chain of products. -/
noncomputable def ddChain (nf : Bool) : Binary64 × Binary64 → List Binary64 → Binary64 × Binary64
  | p, [] => p
  | p, f :: fs => ddChain nf (ddMD nf p.1 p.2 f) fs

theorem ddChain_append (nf : Bool) : ∀ (fs gs : List Binary64) (p : Binary64 × Binary64),
    ddChain nf p (fs ++ gs) = ddChain nf (ddChain nf p fs) gs
  | [], _, _ => rfl
  | f :: fs, gs, p => ddChain_append nf fs gs (ddMD nf p.1 p.2 f)

/-- `|h|` within a factor `2` of `|V|`. -/
theorem ddr_h {h l : Binary64} {V ε c : ℝ} (hd : DDR h l V ε c) (hε : ε ≤ 1 / 2 ^ 50)
    (hc : c ≤ 1 / 2 ^ 46) : |V| / 2 ≤ |val h| ∧ |val h| ≤ 2 * |V| := by
  obtain ⟨-, -, he, hl⟩ := hd
  have hV := abs_nonneg V
  have hh := abs_nonneg (val h)
  have h1 := abs_sub_abs_le_abs_sub (val h + val l) V
  have h2 := abs_sub_abs_le_abs_sub V (val h + val l)
  have h3 := abs_add_le (val h) (val l)
  have h4 : |val h| ≤ |val h + val l| + |val l| := by
    have := abs_sub (val h + val l) (val l); rwa [add_sub_cancel_right] at this
  have h5 : c * |val h| ≤ 1 / 2 ^ 46 * |val h| := mul_le_mul_of_nonneg_right hc hh
  have h6 : ε * |V| ≤ 1 / 2 ^ 50 * |V| := mul_le_mul_of_nonneg_right hε hV
  rw [abs_sub_comm V] at h2
  constructor <;> linarith only [h1, h2, h3, h4, h5, h6, he, hl]

/-- **One step of the chain.** -/
theorem ddr_step (nf : Bool) {h l f : Binary64} {V ε c : ℝ} (hd : DDR h l V ε c)
    (hε : ε ≤ 1 / 2 ^ 50) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2 ^ 46) (ff : Fin64 f)
    (hf0 : 1 / 2 ≤ |val f|) (hf : |val f| ≤ 9) (hV0 : 1 / 2 ^ 66 ≤ |V|) (hV : |V| ≤ 2 ^ 40) :
    DDR (ddMD nf h l f).1 (ddMD nf h l f).2 (V * val f) (ε + 1 / 2 ^ 93) (c + 1 / 2 ^ 51) := by
  obtain ⟨hh1, hh2⟩ := ddr_h hd hε hc
  obtain ⟨fh, fl, he, hl⟩ := hd
  have hF := abs_nonneg (val f)
  have hhf : |val h * val f| = |val h| * |val f| := abs_mul _ _
  have k1 : |V| / 2 * (1 / 2) ≤ |val h| * |val f| := mul_le_mul hh1 hf0 (by norm_num) (abs_nonneg _)
  have k2 : |val h| * |val f| ≤ 2 * |V| * 9 := mul_le_mul hh2 hf hF (by positivity)
  obtain ⟨fp, fq, -, hpq, hq⟩ := tg_step nf fh fl ff (by linarith only [hh1, hV0])
    (by linarith only [hh2, hV]) (by linarith only [hf0]) (by linarith only [hf])
    (by rw [hhf]; linarith only [k1, hV0]) (by rw [hhf]; linarith only [k2, hV])
    hc0 (hc.trans (by norm_num)) hl
  refine ⟨fp, fq, ?_, hq⟩
  have e : val (ddMD nf h l f).1 + val (ddMD nf h l f).2 - V * val f =
      (val (ddMD nf h l f).1 + val (ddMD nf h l f).2 - (val h + val l) * val f) +
        (val h + val l - V) * val f := by ring
  rw [e, abs_mul V]
  have g1 := abs_add_le (val (ddMD nf h l f).1 + val (ddMD nf h l f).2 - (val h + val l) * val f)
    ((val h + val l - V) * val f)
  have g2 : |(val h + val l - V) * val f| ≤ ε * |V| * |val f| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right he hF
  have g3 : |val h| * |val f| ≤ 2 * |V| * |val f| := mul_le_mul_of_nonneg_right hh2 hF
  have g4 : 0 ≤ |V| * |val f| := by positivity
  rw [hhf] at hpq
  linarith only [g1, g2, g3, g4, hpq]

/-- **The chain**: `len` steps add `len·2^-93` to `ε` and `len·2^-51` to `c`. -/
theorem ddChain_spec (nf : Bool) : ∀ (fs : List Binary64) {h l : Binary64} {V ε c : ℝ},
    DDR h l V ε c → (∀ f ∈ fs, Fin64 f ∧ 1 / 2 ≤ |val f| ∧ |val f| ≤ 9) → 0 ≤ ε → 0 ≤ c →
    ε + fs.length / 2 ^ 93 ≤ 1 / 2 ^ 50 → c + fs.length / 2 ^ 51 ≤ 1 / 2 ^ 46 →
    1 / 2 ^ 66 ≤ |V| * (1 / 2) ^ fs.length → |V| * 9 ^ fs.length ≤ 2 ^ 40 →
    DDR (ddChain nf (h, l) fs).1 (ddChain nf (h, l) fs).2 (V * (fs.map val).prod)
      (ε + fs.length / 2 ^ 93) (c + fs.length / 2 ^ 51)
  | [], h, l, V, ε, c, hd, _, _, _, _, _, _, _ => by
    simpa [ddChain] using hd
  | f :: fs, h, l, V, ε, c, hd, hf, hε0, hc0, hε, hc, hV0, hV => by
    obtain ⟨ff, hf0, hf9⟩ := hf f (by simp)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hε hc hV0 hV
    have hpow : (0 : ℝ) < (1 / 2) ^ fs.length := by positivity
    have hpow9 : (1 : ℝ) ≤ 9 ^ fs.length := one_le_pow₀ (by norm_num)
    have hfl : (0 : ℝ) ≤ fs.length := Nat.cast_nonneg _
    have hVa := abs_nonneg V
    have hV0' : 1 / 2 ^ 66 ≤ |V| := by
      have : |V| * (1 / 2) ^ (fs.length + 1) ≤ |V| := by
        have : (1 / 2 : ℝ) ^ (fs.length + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact mul_le_of_le_one_right hVa this
      linarith only [hV0, this]
    have hV' : |V| ≤ 2 ^ 40 := by
      have : |V| ≤ |V| * 9 ^ (fs.length + 1) := le_mul_of_one_le_right hVa (one_le_pow₀ (by norm_num))
      linarith only [hV, this]
    have step := ddr_step nf hd (by linarith only [hε, hfl]) hc0 (by linarith only [hc, hfl])
      ff hf0 hf9 hV0' hV'
    have ih := ddChain_spec nf fs step (fun g hg => hf g (by simp [hg])) (by positivity)
      (by positivity) (by linarith only [hε]) (by linarith only [hc])
      (by
        rw [abs_mul]
        have e : |V| * (1 / 2) ^ (fs.length + 1) = |V| * (1 / 2) ^ fs.length * (1 / 2) := by
          rw [pow_succ]; ring
        have e2 : |V| * |val f| * (1 / 2) ^ fs.length = |V| * (1 / 2) ^ fs.length * |val f| := by ring
        have := mul_le_mul_of_nonneg_left hf0 (mul_nonneg hVa hpow.le)
        linarith only [hV0, e, e2, this])
      (by
        rw [abs_mul]
        have e : |V| * 9 ^ (fs.length + 1) = |V| * 9 ^ fs.length * 9 := by rw [pow_succ]; ring
        have e2 : |V| * |val f| * 9 ^ fs.length = |V| * 9 ^ fs.length * |val f| := by ring
        have := mul_le_mul_of_nonneg_left hf9 (mul_nonneg hVa (by positivity : (0 : ℝ) ≤ 9 ^ fs.length))
        linarith only [hV, e, e2, this])
    simp only [ddChain, List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e1 : V * (val f * (fs.map val).prod) = V * val f * (fs.map val).prod := by ring
    have e2 : ε + (fs.length + 1) / 2 ^ 93 = ε + 1 / 2 ^ 93 + fs.length / 2 ^ 93 := by ring
    have e3 : c + (fs.length + 1) / 2 ^ 51 = c + 1 / 2 ^ 51 + fs.length / 2 ^ 51 := by ring
    rw [e1, e2, e3]
    exact ih

end Mathri.Tgamma
