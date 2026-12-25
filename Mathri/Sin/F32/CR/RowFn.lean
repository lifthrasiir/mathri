/-
`sinf` and `cosf` in round-to-nearest on the row kernel (`Mathri.Sin.Row`), for `2^-12 ≤ |x| < 2^10`:

    kf = fma(x, RN32(1/π), C)       -- C = 1.5·2^17 (+ 1/2 for cos), in binary32
    r  = x/π - (kf - C)             -- in binary64 (`Mathri.Sin.Row.red_err`)
    RN32(ksin(bits(kf) mod 128, r))

Everything else runs another program `g` (`Fn1.cold`), as do the other rounding modes.

The value before the last rounding is within `9·2^-53` of the function, relative, and `|x|·2^-81`,
inside the axioms `sinf_tmd` and `cosf_tmd` (`12.5·2^-53`, `|x|·2^-80`). Their hard cases are not in
the program: it is evaluated at each of them in its range (`scHardOK`).
-/
module

public import Mathri.IR.Cold
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec
public import Mathri.Sin.F32.CR.TMD
public import Mathri.Cos.F32.CR.TMD
public import Mathri.Sin.F32.CR.Row
public import Mathri.Sin.F32.CR.RowRed
import Mathri.F32.Hard
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F64.Err
import Mathri.Pi.F32.Spec
import Mathri.F32.EFT
import Mathri.Tan.F32.Lower

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program (`c`: the cosine) -/

/-- `1.5·2^17`, plus `1/2` for the cosine. -/
def scC (c : Bool) : Nat := if c then 0x48400020 else 0x48400000

/-- The first entry of the row, `8j`. -/
def scI (c : Bool) (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (redK (scC c) x)) &&& 127#32) <<< 3

/-- The fast path. -/
def scF (c : Bool) (x : Binary32) : Binary32 := rndF (ksin (scI c x) (redR (scC c) x))

/-- `2^-12 ≤ |x| < 2^10`, on the word. -/
def inRange (x : Binary32) : Bool :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x39800000#32).ult 0x0b000000#32

/-- The whole function in round-to-nearest, with `g` as its slow path. -/
def scFn (c : Bool) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if inRange x then scF c x else g x

/-- `inRange` of variable `x`. -/
def inRangeIR {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .bool :=
  .ult (.isub (.and (.bits x) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x0b000000#32)

/-- `redR` in the context `[kf, x]`. -/
def redIR {Γ : List Ty} (w : Nat) : Exp (.f32 :: .f32 :: Γ) .f64 :=
  .let_ (.ext (v# 1))
    (.fma64 (v# 0) (.f64 0xbdeb1bbead603d8b)
      (.fma64 (v# 0) (.f64 0x3fd45f306e000000) (.ext (.sub (.f32 w) (v# 1)))))

/-- The program in round-to-nearest. -/
def scIR (c : Bool) (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .ite (.expect (inRangeIR (v# 0)) true)
    (.let_ (.fma (v# 0) (.f32 0x3ea2f983) (.f32 (scC c)))
    (.let_ (redIR (scC c))
    (.let_ (.shl (.and (.bits (v# 1)) (.word 127#32)) 3)
    (.rnd ksinIR))))
    (g.cold cold (v# 0))

theorem scIR_eval (c : Bool) (g : Fn1) (cold : String) (x : Binary32) :
    (scIR c g cold).eval (.cons x .nil) = scFn c g.run x := by
  unfold Exp.eval scIR scFn
  simp only [Exp.evalP, Env.get, ksinIR_eval, inRangeIR, redIR]
  rfl

/-! ## The value -/

theorem inRange_spec {x : Binary32} (h : inRange x = true) :
    F32.Fin32 x ∧ 1 / 4096 ≤ |F32.val x| ∧ |F32.val x| < 1024 := by
  have hw := F32.bits32_lt x
  have h' : (ExecFloat.Binary.toNatBits x % 2 ^ 31 + (2 ^ 32 - 0x39800000)) % 2 ^ 32 < 0x0b000000 := by
    unfold inRange at h
    have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_and, e, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h
    simpa [Nat.add_comm] using h
  have h1 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x44800000 := by omega
  have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
  have a := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have b := F32.word_cmp32 hx (c := 0x44800000) (by norm_num)
  have e1 : F32.wordAbs32 0x39800000 = 1 / 4096 := by norm_num [F32.wordAbs32]
  have e2 : F32.wordAbs32 0x44800000 = 1024 := by norm_num [F32.wordAbs32]
  rw [e1] at a; rw [e2] at b
  refine ⟨hx, ?_, b.1 h2⟩
  rcases h1.lt_or_eq with h | h
  · exact (a.2.2 h).le
  · exact (a.2.1 h.symm).ge

/-- The function. -/
noncomputable def scR (c : Bool) (X : ℝ) : ℝ := if c then Real.cos X else Real.sin X

/-- What the axioms allow below `2^20`. -/
noncomputable def scB (c : Bool) (X : ℝ) : ℝ := 25 / 2 ^ 54 * |scR c X| + |X| / 2 ^ 80

theorem scC_dec (c : Bool) : F32.Fin32 (ExecFloat.Binary.ofNatBits (scC c) : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits (scC c) : Binary32) =
      ((12582912 + if c then 32 else 0 : ℤ) : ℝ) * 2 ^ (-((6 : ℕ) : ℤ)) := by
  cases c
  · obtain ⟨a, b⟩ := F32.of_decodes (w := 0x48400000) (q := 196608) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := F32.of_decodes (w := 0x48400020) (q := 393217 / 2) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩

/-- The errors added up: `V` the function, `S` the sine at the rounded `r`, `y` the kernel's value. -/
private theorem budget {y S V ρ R X p e : ℝ} (hp0 : 0 < p) (hp : p ≤ 4)
    (h1 : |y - S| ≤ 7 / 2 ^ 53 * |S| + e) (h2 : |S - V| ≤ p * |R - ρ|)
    (h3 : |R - ρ| ≤ 1 / 2 ^ 53 * |ρ| + |X| / 2 ^ 84) (h4 : p * |ρ| ≤ 2 * |V|)
    (h5 : 1 / 4096 ≤ |X|) (he : e ≤ 1 / 2 ^ 190) : |y - V| ≤ 25 / 2 ^ 54 * |V| + |X| / 2 ^ 80 := by
  have a := mul_le_mul_of_nonneg_left h3 hp0.le
  have b : p * (|X| / 2 ^ 84) ≤ 4 * (|X| / 2 ^ 84) := mul_le_mul_of_nonneg_right hp (by positivity)
  have c := abs_sub_abs_le_abs_sub S V
  have d := abs_sub_le y S V
  have e0 := abs_nonneg V
  linarith only [a, b, c, d, e0, h1, h2, h4, h5, he]

/-- **The value before the last rounding.** -/
theorem ksin_sc {c : Bool} {x : Binary32} (h : inRange x = true) :
    Fin64 (ksin (scI c x) (redR (scC c) x)) ∧
      |val (ksin (scI c x) (redR (scC c) x)) - scR c (F32.val x)| ≤ scB c (F32.val x) := by
  obtain ⟨hx, hlo, hhi⟩ := inRange_spec h
  obtain ⟨hC, vC⟩ := scC_dec c
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := red_err (.inl rfl) hC vC (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num) hx hlo hhi
  set X := F32.val x
  set ρ := X / Real.pi - K * 2 ^ (-((6 : ℕ) : ℤ)) with hρd
  set j := ExecFloat.Binary.toNatBits (redK (scC c) x) % 128 with hj
  have hp := Real.pi_pos
  have hj128 : j < 128 := Nat.mod_lt _ (by norm_num)
  have hi : (scI c x).toNat = 8 * j := by
    have hw32 := F32.bits32_lt (redK (scC c) x)
    rw [scI, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw32,
      show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  have hρ' : |ρ| ≤ 1 / 2 ^ 7 + 1 / 70000 := hρ.trans (by norm_num)
  have hRb : |val (redR (scC c) x)| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub (val (redR (scC c) x)) ρ
    linarith only [a, hRρ, hρ', hhi]
  obtain ⟨kf, ke⟩ := ksin_err hi hj128 hR hRb
  have hV : Real.sin (Real.pi * (j / 64 + ρ)) = scR c X := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + (if c then 32 else 0) - 128 * t :=
      ⟨(K + (if c then 32 else 0)) / 128, by
        rw [hj]; push_cast; rw [hw]; cases c <;> simp <;> omega⟩
    have hjr : (j : ℝ) = K + (if c then 32 else 0 : ℤ) - 128 * t := by exact_mod_cast ht
    have e : Real.pi * (j / 64 + ρ) =
        X + (if c then Real.pi / 2 else 0) - t * (2 * Real.pi) := by
      rw [hjr, hρd]
      cases c <;> norm_num <;> field_simp <;> ring
    rw [e, Real.sin_sub_int_mul_two_pi, scR]
    cases c
    · simp
    · simp [Real.sin_add_pi_div_two]
  have hφ := phi_le_sin hj128 (hρ'.trans (by norm_num))
  rw [hV] at hφ
  have hLip := Real.abs_sin_sub_sin_le (Real.pi * (j / 64 + val (redR (scC c) x)))
    (Real.pi * (j / 64 + ρ))
  rw [hV, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos hp] at hLip
  have hη : 100 * η ≤ 1 / 2 ^ 190 := by have := η_le; linarith only [this]
  exact ⟨kf, budget hp Real.pi_le_four ke hLip hRρ hφ hlo hη⟩

private theorem scF_val {c : Bool} {x : Binary32} (h : inRange x = true) :
    ∃ v : ℝ, F32.Fin32 (scF c x) ∧ F32.val (scF c x) = Model.roundAt F32.fmt v ∧
      |v - scR c (F32.val x)| ≤ scB c (F32.val x) := by
  obtain ⟨kf, hb⟩ := ksin_sc (c := c) h
  obtain ⟨-, -, hhi⟩ := inRange_spec h
  have h1 : |scR c (F32.val x)| ≤ 1 := by
    cases c
    exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
  have hv : |val (ksin (scI c x) (redR (scC c) x))| ≤ 2 ^ (127 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (val (ksin (scI c x) (redR (scC c) x))) (scR c (F32.val x))
    refine le_trans ?_ (by norm_num : (2 : ℝ) ≤ 2 ^ (127 : ℤ))
    unfold scB at hb
    linarith only [a, hb, h1, hhi]
  obtain ⟨f, v⟩ := rnd_spec kf hv
  exact ⟨_, f, v, hb⟩

/-- The error against `|sin x|` or `|cos x|`, which is at least `2^-32`. -/
theorem scB_rel {c : Bool} {x : Binary32} (h : inRange x = true) :
    1 / 2 ^ 32 ≤ |scR c (F32.val x)| ∧
      scB c (F32.val x) ≤ 1 / 2 ^ 37 * |scR c (F32.val x)| := by
  obtain ⟨hx, hlo, hhi⟩ := inRange_spec h
  obtain ⟨l1, l2, -⟩ := Mathri.Tan.f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact hlo)
    (hhi.trans (by norm_num))
  have hl : 1 / 2 ^ 32 ≤ |scR c (F32.val x)| := by cases c <;> [exact l1; exact l2]
  refine ⟨hl, ?_⟩
  unfold scB
  linarith only [hl, hhi]

/-- **Faithful rounding** of the fast path, without the axioms. -/
theorem scF_faithful {c : Bool} {x : Binary32} (h : inRange x = true) :
    F32.Fin32 (scF c x) ∧
      |F32.val (scF c x) - scR c (F32.val x)| ≤ F32.ulp (scR c (F32.val x)) := by
  obtain ⟨v, hf, hv, he⟩ := scF_val (c := c) h
  refine ⟨hf, F32.faithful_of_le (z := v) (by rw [hv]) (le_trans ?_ (F32.half_ulp_rel _))⟩
  refine (he.trans (scB_rel h).2).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

/-! ## The hard cases -/

/-- The sign that the function gives to the value at `-a`. -/
def scNeg (c : Bool) (d : Binary32) : Binary32 := if c then d else -d

/-- The fast path at the hard cases in its range, and at their negatives. -/
def scHardOK (c : Bool) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p => decide (0x44800000 ≤ p.1 % 2 ^ 31) ||
    (ExecFloat.Binary.toNatBits (scF c (ExecFloat.Binary.ofNatBits p.1)) == p.2 &&
    ExecFloat.Binary.toNatBits (scNeg c (scF c (-ExecFloat.Binary.ofNatBits p.1))) == p.2)

/-- The axiom for either function, below `2^10`. -/
private theorem tmd_at {c : Bool} {hard : List (ℕ × ℕ)}
    (hT : if c then CosfTMD hard else SinfTMD hard) {a : Binary32} (ha : F32.Fin32 a)
    (h1 : 1 / 4096 ≤ F32.val a) (h2 : F32.val a < 1024) :
    match hard.lookup (ExecFloat.Binary.toNatBits a) with
    | some y => Model.roundAt F32.fmt (scR c (F32.val a)) =
        F32.val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt F32.fmt (scR c (F32.val a) - scB c (F32.val a)) =
        Model.roundAt F32.fmt (scR c (F32.val a) + scB c (F32.val a)) := by
  have h20 : F32.val a < 2 ^ 20 := h2.trans (by norm_num)
  have h0 : |F32.val a| = F32.val a := abs_of_nonneg (by linarith only [h1])
  cases c
  · have h := hT a ha h1
    revert h
    cases hard.lookup (ExecFloat.Binary.toNatBits a) <;> intro h <;>
      simpa only [scR, scB, sinfB, h20, ite_true, h0, Bool.false_eq_true, ite_false] using h
  · have h := hT a ha h1
    revert h
    cases hard.lookup (ExecFloat.Binary.toNatBits a) <;> intro h <;>
      simpa only [scR, scB, cosfB, h20, ite_true, h0] using h

private theorem scB_nonneg (c : Bool) (X : ℝ) : 0 ≤ scB c X := by unfold scB; positivity

/-- **Correct rounding** of the fast path. -/
theorem scF_cr {c : Bool} {hard : List (ℕ × ℕ)} (hT : if c then CosfTMD hard else SinfTMD hard)
    (hH : scHardOK c hard = true) {x : Binary32} (h : inRange x = true) :
    F32.Fin32 (scF c x) ∧ F32.val (scF c x) = Model.roundAt F32.fmt (scR c (F32.val x)) := by
  obtain ⟨hx, hlo, hhi⟩ := inRange_spec h
  obtain ⟨v, hf, hv, he⟩ := scF_val (c := c) h
  refine ⟨hf, ?_⟩
  have av := F32.val_abs hx
  have hA := tmd_at hT (F32.abs_fin hx) (by rwa [av]) (by rwa [av])
  rw [av] at hA
  have hneg : ∀ X : ℝ, scR c (-X) = if c then scR c X else -scR c X := by
    intro X; cases c <;> simp [scR]
  have hBn : ∀ X : ℝ, scB c (-X) = scB c X := by
    intro X; unfold scB; rw [hneg]; cases c <;> simp
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) with
  | none =>
    rw [hl] at hA
    rw [hv]
    refine F32.round_eq_of_tmd32 (scB_nonneg c _) ?_ he
    rcases abs_choice (F32.val x) with e | e <;> rw [e] at hA
    · exact hA
    · simp only [hneg, hBn] at hA
      cases c
      · simp only [Bool.false_eq_true, ite_false] at hA
        rw [show -scR false (F32.val x) - scB false (F32.val x) =
            -(scR false (F32.val x) + scB false (F32.val x)) by ring,
          show -scR false (F32.val x) + scB false (F32.val x) =
            -(scR false (F32.val x) - scB false (F32.val x)) by ring,
          Model.roundAt_neg_nearest, Model.roundAt_neg_nearest] at hA
        exact (neg_injective hA).symm
      · simpa only [ite_true] using hA
  | some y =>
    rw [hl] at hA
    simp only at hA
    have hm := List.all_eq_true.1 hH _ (F32.lookup_mem hl)
    have hw : ¬ 0x44800000 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) % 2 ^ 31 := by
      intro hge
      rw [F32.toNatBits_abs32, Nat.mod_mod] at hge
      have b := F32.word_cmp32 hx (c := 0x44800000) (by norm_num)
      have e2 : F32.wordAbs32 0x44800000 = 1024 := by norm_num [F32.wordAbs32]
      rw [e2] at b
      rcases hge.lt_or_eq with q | q
      · linarith only [b.2.2 q, hhi]
      · linarith only [b.2.1 q.symm, hhi]
    simp only [hw, decide_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
    have e1 : scF c (ExecFloat.Binary.abs x) = ExecFloat.Binary.ofNatBits y := by
      rw [← hm.1, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits]
    have e2 : scNeg c (scF c (-ExecFloat.Binary.abs x)) = ExecFloat.Binary.ofNatBits y := by
      rw [← hm.2, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits]
    rcases Mathri.Pi.sign_facts hx with ⟨-, hax, -, hs⟩ | ⟨-, hax, -, hs⟩
    · rw [hax] at e1
      rw [abs_of_nonneg hs] at hA
      rw [e1, hA]
    · rw [← hax] at e2
      rw [abs_of_nonpos hs, hneg] at hA
      cases c
      · simp only [scNeg, Bool.false_eq_true, ite_false] at e2 hA
        rw [Model.roundAt_neg_nearest, ← e2, F32.val_neg hf] at hA
        exact (neg_injective hA).symm
      · simp only [scNeg, ite_true] at e2 hA
        rw [e2, ← hA]

/-! ## The promises -/

private theorem range_not_nan {x : Binary32} (hx : ¬ F32.Fin32 x) : inRange x = false :=
  Bool.eq_false_iff.2 fun h => hx (inRange_spec h).1

/-- **`sinf`.** -/
theorem scFn_sin {g : Binary32 → Binary32} (hg : Mathri.Sin.SinSpecCR g) {hard : List (ℕ × ℕ)}
    (hT : SinfTMD hard) (hH : scHardOK false hard = true) : Mathri.Sin.SinSpecCR (scFn false g) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold scFn
  · split_ifs with h
    · exact scF_cr (c := false) hT hH h
    · exact hg.1 x hx
  · rw [range_not_nan hx]; exact hg.2.1 x hx
  · split_ifs with h
    · have := (inRange_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this
    · exact hg.2.2 x hx h0

/-- **`cosf`.** -/
theorem scFn_cos {g : Binary32 → Binary32} (hg : Mathri.Cos.CosSpecCR g) {hard : List (ℕ × ℕ)}
    (hT : CosfTMD hard) (hH : scHardOK true hard = true) : Mathri.Cos.CosSpecCR (scFn true g) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> unfold scFn
  · split_ifs with h
    · exact scF_cr (c := true) hT hH h
    · exact hg.1 x hx
  · rw [range_not_nan hx]; exact hg.2 x hx

end Mathri.Sin.Row
