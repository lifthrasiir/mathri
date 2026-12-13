/-
The table of the faithful binary64 `sin`: entry `i < 256` is the double-double pair
`sh + sl ≈ sin(iπ/128)`, `ch + cl ≈ cos(iπ/128)`, stored as words `4i .. 4i+3` of one table.

By symmetry every entry is `±` an entry `j ≤ 64` (`crRefl`), so the enclosures of
`sin(jπ/128)`, `j = 0..64` (`Sin.TableEncl`) and one Boolean check (`D1Tab.ok`, decided by the
kernel) give every entry the facts `d1_core` asks of it (`d1Tab_spec`), for any `k : ℤ` at the
entry `k mod 256` (`d1Tab_spec_int`).
-/
module

public import Mathri.Sin.F32.CR.Table
public import Mathri.Sin.TableEncl
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.NativeDispatch
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Operations.Proof
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats

/-- The words of the table and their values. -/
structure D1Tab where
  ws : List (BitVec 64)
  qs : List ℚ

/-- The relative accuracy of the table. -/
def d1εt : ℚ := 1 / 2 ^ 60

/-- The symmetry, walking the table four values at a time from entry `i`: each entry is `±` the
entry `crRefl i ≤ 64` of `base` (the first quadrant). The kernel never indexes deep into the
table, which keeps its check cheap. -/
def d1Sym (base : List ℚ) : ℕ → List ℚ → Bool
  | i, a :: b :: c :: d :: rest =>
    decide (a = (crRefl i).2.1 * base.getD (4 * (crRefl i).1) 0) &&
    decide (b = (crRefl i).2.1 * base.getD (4 * (crRefl i).1 + 1) 0) &&
    decide (c = (crRefl i).2.2 * base.getD (4 * (crRefl i).1 + 2) 0) &&
    decide (d = (crRefl i).2.2 * base.getD (4 * (crRefl i).1 + 3) 0) && d1Sym base (i + 1) rest
  | _, _ => true

def D1Tab.ok (T : D1Tab) : Bool :=
  let q := fun n => T.qs.getD n 0
  let sLo := fun n => Mathri.Sin.TableEncl.sLo.getD n 0
  let sHi := fun n => Mathri.Sin.TableEncl.sHi.getD n 0
  decide (T.ws.length = 1024) && decide (T.qs.length = 1024) &&
  (T.ws.zip T.qs).all (fun p => F64.decodes p.1.toNat p.2) &&
  d1Sym (T.qs.take 260) 0 T.qs &&
  decide (q 0 = 0) && decide (q 1 = 0) && decide (q 258 = 0) && decide (q 259 = 0) &&
  -- the sines `j + 1 = 1..64`, the cosines `j = 0..63`
  (List.range 64).all (fun j =>
    decide (0 < sLo (j + 1)) && decide (1 / 64 ≤ q (4 * (j + 1))) && decide (q (4 * (j + 1)) ≤ 1) &&
    decide (|q (4 * (j + 1) + 1)| ≤ q (4 * (j + 1)) / 2 ^ 52) &&
    encOK (q (4 * (j + 1)) + q (4 * (j + 1) + 1)) (sLo (j + 1)) (sHi (j + 1)) (d1εt * sLo (j + 1)) &&
    decide (1 / 256 ≤ q (4 * j + 2)) && decide (q (4 * j + 2) ≤ 1) &&
    decide (|q (4 * j + 3)| ≤ 1 / 2 ^ 52) &&
    encOK (q (4 * j + 2) + q (4 * j + 3)) (sLo (64 - j)) (sHi (64 - j)) d1εt)

theorem d1Sym_spec {base : List ℚ} : ∀ {i0 : ℕ} {l : List ℚ}, d1Sym base i0 l = true →
    ∀ i, 4 * i + 3 < l.length →
      l.getD (4 * i) 0 = (crRefl (i0 + i)).2.1 * base.getD (4 * (crRefl (i0 + i)).1) 0 ∧
      l.getD (4 * i + 1) 0 = (crRefl (i0 + i)).2.1 * base.getD (4 * (crRefl (i0 + i)).1 + 1) 0 ∧
      l.getD (4 * i + 2) 0 = (crRefl (i0 + i)).2.2 * base.getD (4 * (crRefl (i0 + i)).1 + 2) 0 ∧
      l.getD (4 * i + 3) 0 = (crRefl (i0 + i)).2.2 * base.getD (4 * (crRefl (i0 + i)).1 + 3) 0
  | i0, a :: b :: c :: d :: rest, h, i, hi => by
    simp only [d1Sym, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hr⟩ := h
    rcases i with _ | i
    · simpa using ⟨ha, hb, hc, hd⟩
    · have := d1Sym_spec hr i (by simp at hi; omega)
      rw [show i0 + (i + 1) = i0 + 1 + i by ring]
      simpa [show 4 * (i + 1) = 4 * i + 4 by ring, show 4 * (i + 1) + 1 = 4 * i + 1 + 4 by ring,
        show 4 * (i + 1) + 2 = 4 * i + 2 + 4 by ring, show 4 * (i + 1) + 3 = 4 * i + 3 + 4 by ring]
        using this
  | _, [], _, i, hi => by simp at hi
  | _, [_], _, i, hi => by simp at hi
  | _, [_, _], _, i, hi => by simp at hi
  | _, [_, _, _], _, i, hi => by simp at hi

/-- The facts of a sine pair against the value `s`. -/
def SinOK (sh sl s : ℝ) : Prop :=
  |sh| ≤ 1 ∧ |sl| ≤ 1 / 2 ^ 52 * |sh| ∧ (sh = 0 ∨ 1 / 64 ≤ |sh|) ∧
    |sh + sl - s| ≤ 1 / 2 ^ 60 * |s|

/-- The facts of a cosine pair against the value `c`. -/
def CosOK (ch cl c : ℝ) : Prop :=
  |ch| ≤ 1 ∧ |cl| ≤ 1 / 2 ^ 52 ∧ (ch = 0 ∨ 1 / 256 ≤ |ch|) ∧ |ch + cl - c| ≤ 1 / 2 ^ 60

private theorem SinOK.sign {sh sl s σ : ℝ} (h : SinOK sh sl s) (hσ : |σ| = 1) :
    SinOK (σ * sh) (σ * sl) (σ * s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [abs_mul, hσ, one_mul]; exact h1, by rw [abs_mul, abs_mul, hσ, one_mul, one_mul]; exact h2,
    ?_, ?_⟩
  · rcases h3 with h | h
    · left; rw [h, mul_zero]
    · right; rw [abs_mul, hσ, one_mul]; exact h
  · rw [show σ * sh + σ * sl - σ * s = σ * (sh + sl - s) by ring, abs_mul, abs_mul, hσ, one_mul,
      one_mul]
    exact h4

private theorem CosOK.sign {ch cl c τ : ℝ} (h : CosOK ch cl c) (hτ : |τ| = 1) :
    CosOK (τ * ch) (τ * cl) (τ * c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [abs_mul, hτ, one_mul]; exact h1, by rw [abs_mul, hτ, one_mul]; exact h2, ?_, ?_⟩
  · rcases h3 with h | h
    · left; rw [h, mul_zero]
    · right; rw [abs_mul, hτ, one_mul]; exact h
  · rw [show τ * ch + τ * cl - τ * c = τ * (ch + cl - c) by ring, abs_mul, hτ, one_mul]
    exact h4

/-- The value of word `n` of the table. -/
noncomputable def D1Tab.v (T : D1Tab) (n : ℕ) : ℝ := ((T.qs.getD n 0 : ℚ) : ℝ)

theorem D1Tab.decodes_all {T : D1Tab} (hok : T.ok = true) {n : ℕ} (hn : n < 1024) :
    Fin64 (ExecFloat.Binary.ofNatBits (T.ws.getD n 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (T.ws.getD n 0).toNat : Binary64) = T.v n := by
  simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hok
  obtain ⟨hl1, hl2, hdec, -⟩ := hok
  have hm : (T.ws.getD n 0, T.qs.getD n 0) ∈ T.ws.zip T.qs := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have h := List.getElem_mem (l := T.ws.zip T.qs) (n := n) (by simp; omega)
    rwa [List.getElem_zip] at h
  have h2 := hdec _ hm
  dsimp only at h2
  exact of_decodes h2

private theorem D1Tab.entries {T : D1Tab} (hok : T.ok = true) {i : ℕ} (hi : i < 256) :
    SinOK (T.v (4 * i)) (T.v (4 * i + 1)) (Real.sin (i * Real.pi / 128)) ∧
      CosOK (T.v (4 * i + 2)) (T.v (4 * i + 3)) (Real.cos (i * Real.pi / 128)) := by
  simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc] at hok
  obtain ⟨-, hl2, -, hsym, hq0, hq1, hq258, hq259, hjs⟩ := hok
  obtain ⟨hj64, hsinr, hcosr⟩ := crRefl_spec hi
  have htake : ∀ n, n < 260 → (T.qs.take 260).getD n 0 = T.qs.getD n 0 := by
    intro n hn
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_take]
  obtain ⟨e0, e1, e2, e3⟩ := d1Sym_spec hsym i (by omega)
  simp only [zero_add] at e0 e1 e2 e3
  rw [htake _ (by omega)] at e0 e1 e2 e3
  have hσ : (crRefl i).2.1 = 1 ∨ (crRefl i).2.1 = -1 := by unfold crRefl; split_ifs <;> simp
  have hτ : (crRefl i).2.2 = 1 ∨ (crRefl i).2.2 = -1 := by unfold crRefl; split_ifs <;> simp
  generalize (crRefl i).1 = j at hj64 hsinr hcosr e0 e1 e2 e3
  generalize (crRefl i).2.1 = σ at hσ hsinr e0 e1
  generalize (crRefl i).2.2 = τ at hτ hcosr e2 e3
  have hσa : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  have hτa : |(τ : ℝ)| = 1 := by rcases hτ with h | h <;> simp [h]
  have cast : ∀ {a b : ℚ} {z : ℤ}, a = z * b → (a : ℝ) = (z : ℝ) * (b : ℝ) := by
    intro a b z h; rw [h]; push_cast; ring
  unfold D1Tab.v
  rw [cast e0, cast e1, cast e2, cast e3, hsinr, hcosr]
  refine ⟨SinOK.sign ?_ hσa, CosOK.sign ?_ hτa⟩
  · -- the sine at `j ≤ 64`
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp only [Nat.mul_zero, zero_add, CharP.cast_eq_zero, zero_mul, zero_div, Real.sin_zero]
      rw [hq0, hq1]
      refine ⟨by simp, by simp, by simp, by simp⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨hL0, hsh1, hsh2, hsl, hsn, -⟩ := hjs j' (by omega)
    obtain ⟨h1, h2⟩ := encOK_spec hsn
    obtain ⟨f1, f2⟩ := Mathri.Sin.TableEncl.encl (j' + 1) (by omega)
    have hL0R : (0 : ℝ) < Mathri.Sin.TableEncl.sLo.getD (j' + 1) 0 := by exact_mod_cast hL0
    have hsh1R : (1 / 64 : ℝ) ≤ (T.qs.getD (4 * (j' + 1)) 0 : ℚ) := by
      have := (Rat.cast_le (K := ℝ)).2 hsh1; push_cast at this; exact this
    have hsh2R : ((T.qs.getD (4 * (j' + 1)) 0 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hsh2
    have hslR : |((T.qs.getD (4 * (j' + 1) + 1) 0 : ℚ) : ℝ)| ≤
        ((T.qs.getD (4 * (j' + 1)) 0 : ℚ) : ℝ) / 2 ^ 52 := by exact_mod_cast hsl
    have hpos' : (0 : ℝ) < Real.sin (((j' + 1 : ℕ) : ℝ) * Real.pi / 128) := lt_of_lt_of_le hL0R f1
    have hshp : (0 : ℝ) < (T.qs.getD (4 * (j' + 1)) 0 : ℚ) := by linarith
    refine ⟨by rw [abs_of_pos hshp]; exact hsh2R, by rw [abs_of_pos hshp]; linarith,
      Or.inr (by rw [abs_of_pos hshp]; exact hsh1R), ?_⟩
    rw [abs_of_pos hpos']
    rw [Rat.cast_add] at h1 h2
    rw [Rat.cast_mul] at h1 h2
    refine (enc_between f1 f2 h1 h2).trans ?_
    have : ((d1εt : ℚ) : ℝ) = 1 / 2 ^ 60 := by unfold d1εt; norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left f1 (by norm_num)
  · -- the cosine at `j ≤ 64`
    rw [cos_refl hj64]
    rcases Nat.lt_or_ge j 64 with hlt | hge
    · obtain ⟨-, -, -, -, -, hch1, hch2, hcl, hcs⟩ := hjs j hlt
      obtain ⟨h1, h2⟩ := encOK_spec hcs
      obtain ⟨f1, f2⟩ := Mathri.Sin.TableEncl.encl (64 - j) (by omega)
      have hch1R : (1 / 256 : ℝ) ≤ (T.qs.getD (4 * j + 2) 0 : ℚ) := by
        have := (Rat.cast_le (K := ℝ)).2 hch1; push_cast at this; exact this
      have hch2R : ((T.qs.getD (4 * j + 2) 0 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hch2
      have hclR : |((T.qs.getD (4 * j + 3) 0 : ℚ) : ℝ)| ≤ 1 / 2 ^ 52 := by
        have := (Rat.cast_le (K := ℝ)).2 hcl; push_cast at this; exact this
      have hchp : (0 : ℝ) < (T.qs.getD (4 * j + 2) 0 : ℚ) := by linarith
      refine ⟨by rw [abs_of_pos hchp]; exact hch2R, hclR,
        Or.inr (by rw [abs_of_pos hchp]; exact hch1R), ?_⟩
      rw [Rat.cast_add] at h1 h2
      refine (enc_between f1 f2 h1 h2).trans ?_
      unfold d1εt; norm_num
    · have hj : j = 64 := by omega
      subst hj
      rw [hq258, hq259]
      refine ⟨by simp, by simp, by simp, by simp⟩

/-- Every entry of a checked table, as binary64 values: the facts `d1_core` asks of it. -/
theorem d1Tab_spec {T : D1Tab} (hok : T.ok = true) {i : ℕ} (hi : i < 256) :
    let w := fun c => (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * i + c) 0).toNat : Binary64)
    (Fin64 (w 0) ∧ Fin64 (w 1) ∧ Fin64 (w 2) ∧ Fin64 (w 3)) ∧
      SinOK (val (w 0)) (val (w 1)) (Real.sin (i * Real.pi / 128)) ∧
      CosOK (val (w 2)) (val (w 3)) (Real.cos (i * Real.pi / 128)) := by
  intro w
  obtain ⟨f0, v0⟩ := T.decodes_all hok (n := 4 * i + 0) (by omega)
  obtain ⟨f1, v1⟩ := T.decodes_all hok (n := 4 * i + 1) (by omega)
  obtain ⟨f2, v2⟩ := T.decodes_all hok (n := 4 * i + 2) (by omega)
  obtain ⟨f3, v3⟩ := T.decodes_all hok (n := 4 * i + 3) (by omega)
  refine ⟨⟨f0, f1, f2, f3⟩, ?_⟩
  show SinOK (val (w 0)) _ _ ∧ CosOK _ _ _
  simp only [w]
  rw [v0, v1, v2, v3]
  exact T.entries hok hi

/-- `sin`, `cos` at `kπ/128` are those at the entry `k mod 256`. -/
theorem sincos_mod256 (k : ℤ) :
    Real.sin (k * Real.pi / 128) = Real.sin (((k % 256).toNat : ℕ) * Real.pi / 128) ∧
      Real.cos (k * Real.pi / 128) = Real.cos (((k % 256).toNat : ℕ) * Real.pi / 128) := by
  have h0 : 0 ≤ k % 256 := Int.emod_nonneg k (by norm_num)
  have hk : (((k % 256).toNat : ℕ) : ℝ) = (k : ℝ) - 256 * (k / 256 : ℤ) := by
    rw [show ((k % 256).toNat : ℝ) = ((k % 256 : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h0,
      Int.emod_def]
    push_cast; ring
  have e : ((((k % 256).toNat : ℕ) : ℝ)) * Real.pi / 128 =
      (k : ℝ) * Real.pi / 128 + ((-(k / 256) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hk]; push_cast; ring
  rw [e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

end Mathri.Sin
