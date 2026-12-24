/-
`tanpif` in round-to-nearest on the row kernel of `tanf` (`Mathri.Tan.Row`), for `|x| < 2^15`:

    kf = x + C                      -- C = 1.5·2^16, all three in binary32
    r  = x - (kf - C)               -- exact, |r| ≤ 2^-8
    j  = bits(kf) mod 128           -- x = j/128 + r modulo 1
    RN32(ktan(j, r))

`r = 0` (the multiples of `1/128`: the signed zeros and the poles among them) runs another program `g`
(`Fn1.cold`), as does everything else, the other rounding modes included.

The kernel is within `22.1·2^-53` of the value, relative (`Tan.Row.ktan_err`), inside the `32·2^-53`
of the axiom `tanpif_tmd`. Its hard cases are not in the program: it is evaluated at each of them
(`trHardOK`).
-/
module

public import Mathri.IR.Cold
public import Mathri.Pi.F32.Spec
public import Mathri.Tan.F32.CR.Row
import Mathri.F32.Step
import Mathri.F32.Hard
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.Pi.F32.Red

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Tan.Row Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- `x + 1.5·2^16`. -/
def trK (x : Binary32) : Binary32 := x + ExecFloat.Binary.ofNatBits 0x47c00000

/-- The remainder `x - (kf - C)`. -/
def trR (x : Binary32) : Binary32 := x - (trK x - ExecFloat.Binary.ofNatBits 0x47c00000)

/-- The first entry of the row, `4j`. -/
def trI (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (trK x)) &&& 127#32) <<< 2

/-- The fast path. -/
def trF (x : Binary32) : Binary32 := rndF (ktan (trI x) (extF (trR x)))

/-- The whole function in round-to-nearest, with `g` as its slow path. -/
def trFn (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x47000000 : Binary32) then
    if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (trR x) then trF x else g x
  else g x

/-- The program in round-to-nearest. -/
def trIR (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .ite (.expect (.lt (.abs (v# 0)) (.f32 0x47000000)) true)
    (.let_ (.add (v# 0) (.f32 0x47c00000))
    (.let_ (.sub (v# 1) (.sub (v# 0) (.f32 0x47c00000)))
    (.ite (.expect (.lt (.f32 0) (.abs (v# 0))) true)
      (.let_ (.ext (v# 0))
      (.let_ (.shl (.and (.bits (v# 2)) (.word 127#32)) 2)
        (.rnd ktanIR)))
      (g.cold cold (v# 2)))))
    (g.cold cold (v# 0))

theorem trIR_eval (g : Fn1) (cold : String) (x : Binary32) :
    (trIR g cold).eval (.cons x .nil) = trFn g.run x := by
  unfold Exp.eval trIR trFn
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ktanIR_eval]
  rfl

/-! ## The reduction -/

private theorem c_dec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x47c00000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x47c00000 : Binary32) =
      ((12582912 : ℤ) : ℝ) * 2 ^ (-((7 : ℕ) : ℤ)) := by
  obtain ⟨a, b⟩ := F32.of_decodes (w := 0x47c00000) (q := 98304) (by decide +kernel)
  exact ⟨a, b.trans (by norm_num)⟩

private theorem end_dec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x47000000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x47000000 : Binary32) = 32768 := by
  obtain ⟨a, b⟩ := F32.of_decodes (w := 0x47000000) (q := 32768) (by decide +kernel)
  exact ⟨a, b.trans (by norm_num)⟩

private theorem lt_end {x : Binary32} (hx : F32.Fin32 x) :
    ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x47000000 : Binary32) ↔
      |F32.val x| < 32768 := by
  rw [F32.lt_iff (F32.abs_fin hx) end_dec.1, F32.val_abs hx, end_dec.2]

private theorem not_lt_end {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x47000000 : Binary32) := by
  have hw := F32.toNatBits_abs32 x
  cases hn : ExecFloat.Binary.isNaN x
  · rw [F32.word_inf (Bool.eq_false_iff.2 hx) hn] at hw
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x), hw]
    decide +kernel
  · refine ExecFloat.Binary.not_lt_of_isNaN (.inl (F32.nan_of_word ?_))
    have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0x7f800000 := fun h => by
      rw [(F32.inf_of_magword h).2] at hn; exact Bool.noConfusion hn
    have h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 :=
      fun h => hx (F32.fin_of_magword h)
    omega

/-- **The reduction**: `r = x - K/128` exactly, `|r| ≤ 1/256`, and the row is `K` modulo 128. -/
private theorem red_spec {x : Binary32} (hx : F32.Fin32 x) (hb : |F32.val x| < 32768) :
    ∃ (K : ℤ) (j : ℕ), F32.Fin32 (trR x) ∧ F32.val (trR x) = F32.val x - K / 128 ∧
      |F32.val (trR x)| ≤ 1 / 256 ∧ |F32.val x * 128 - K| ≤ 1 / 2 ∧
      (trI x).toNat = 4 * j ∧ j < 128 ∧ (j : ℤ) = K % 128 := by
  obtain ⟨hC, vC⟩ := c_dec
  have hs : (2 : ℝ) ^ (-((7 : ℕ) : ℤ)) = 1 / 128 := by norm_num
  obtain ⟨b1, b2⟩ := abs_le.1 (le_refl |F32.val x|)
  have hkf : F32.Fin32 (trK x) := F32.add_fin hx hC (by
    rw [vC, hs]; push_cast
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_num, abs_le]
    constructor <;> linarith only [b1, b2, hb])
  have hkv := F32.add_val hkf
  rw [vC] at hkv
  obtain ⟨K, df, dv, hK, hw, -⟩ := F32.step_spec (s := 7) (by norm_num) hC vC hkf hkv
    (by push_cast; linarith only [b1, hb]) (by push_cast; linarith only [b2, hb])
    (by omega) (by omega)
  obtain ⟨rf, rv, rb⟩ := F32.step_sub (s := 7) (by norm_num) hx df dv hK
  refine ⟨K, ExecFloat.Binary.toNatBits (trK x) % 128, rf, ?_, ?_, ?_, ?_,
    Nat.mod_lt _ (by norm_num), ?_⟩
  · rw [trR, rv, hs]; ring
  · rw [trR]; refine rb.trans ?_; norm_num
  · convert hK using 2; norm_num
  · have hw32 := F32.bits32_lt (trK x)
    rw [trI, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw32,
      show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  · change (ExecFloat.Binary.toNatBits (trK x) : ℤ) % 128 = _ at hw
    push_cast; rw [hw]; omega

/-- At the multiples of `1/2` the remainder is zero. -/
private theorem zero_of_half {x : Binary32} (hx : F32.Fin32 x) (hb : |F32.val x| < 32768) {n : ℤ}
    (hn : 2 * F32.val x = n) :
    ¬ (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (trR x) := by
  intro h
  obtain ⟨K, j, rf, rv, -, hK, -⟩ := red_spec hx hb
  have hx2 : F32.val x = n / 2 := by linarith only [hn]
  have e : K = n * 64 := by
    have a : |((n * 64 - K : ℤ) : ℝ)| ≤ 1 / 2 := by
      push_cast; rw [show (n : ℝ) * 64 - K = F32.val x * 128 - K by rw [hx2]; ring]; exact hK
    have b : ((|n * 64 - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith only [a]
    have c : |n * 64 - K| < 1 := by exact_mod_cast b
    have := abs_lt.1 c; omega
  obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [F32.lt_iff zf (F32.abs_fin rf), zv, F32.val_abs rf, rv, hx2, e] at h
  push_cast at h
  rw [show (n : ℝ) / 2 - n * 64 / 128 = 0 by ring, abs_zero] at h
  exact lt_irrefl _ h

/-- **The fast path**: finite, and `RN` of a value within the axiom's `pifB`. -/
private theorem trF_val {x : Binary32} (hx : F32.Fin32 x) (hb : |F32.val x| < 32768)
    (hns : ∀ n : ℤ, 2 * F32.val x ≠ n) :
    ∃ v : ℝ, F32.Fin32 (trF x) ∧ F32.val (trF x) = Model.roundAt F32.fmt v ∧
      |v - pifR .tan (F32.val x)| ≤ pifB .tan (F32.val x) := by
  obtain ⟨K, j, rf, rv, rb, -, hi, hj, hjK⟩ := red_spec hx hb
  obtain ⟨ef, ev⟩ := ext_spec rf
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K - 128 * t := ⟨K / 128, by omega⟩
  have hjr : (j : ℝ) = K - 128 * t := by exact_mod_cast ht
  obtain ⟨eT, eC⟩ := tan_shift (A := j / 128 + val (extF (trR x))) (B := F32.val x) (t := t)
    (by rw [ev, rv, hjr]; ring)
  have hC : 1 / 2 ^ 24 ≤ |Real.cos (Real.pi * F32.val x)| := by
    have h := cos_pi_lower (F32.val_abs hx ▸ F32.onGrid_val (F32.abs_fin hx)) (abs_nonneg _)
      (fun n hn => by
        rcases abs_choice (F32.val x) with e | e <;> rw [e] at hn
        · exact hns n hn
        · exact hns (-n) (by push_cast; linarith only [hn]))
    rcases abs_choice (F32.val x) with e | e <;> rw [e] at h
    · exact h
    · rwa [mul_neg, Real.cos_neg] at h
  have hCp : 0 < |Real.cos (Real.pi * F32.val x)| := lt_of_lt_of_le (by positivity) hC
  have hTb : |Real.tan (Real.pi * F32.val x)| ≤ 2 ^ 24 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ hCp]
    linarith only [Real.abs_sin_le_one (Real.pi * F32.val x), hC]
  obtain ⟨kf, ke⟩ := ktan_err hi hj ef (by rw [ev]; exact rb.trans (by norm_num)) rfl rfl
    (by rw [eC]; exact le_trans (by norm_num) hC) (by rw [eT]; exact hTb.trans (by norm_num))
  rw [eT, eC] at ke
  have hW : 0 ≤ (1 + |Real.tan (Real.pi * F32.val x)|) / |Real.cos (Real.pi * F32.val x)| := by
    positivity
  have h0 := abs_nonneg (Real.tan (Real.pi * F32.val x))
  have hfin : |val (ktan (trI x) (extF (trR x))) - pifR .tan (F32.val x)| ≤
      pifB .tan (F32.val x) := by
    simp only [pifR, pifB]
    rw [mul_div_assoc (1 / 2 ^ 190 : ℝ)]
    linarith only [ke, hW, h0]
  have hWb : (1 + |Real.tan (Real.pi * F32.val x)|) / |Real.cos (Real.pi * F32.val x)| ≤ 2 ^ 50 := by
    rw [div_le_iff₀ hCp]; linarith only [hTb, hC]
  have hv : |val (ktan (trI x) (extF (trR x)))| ≤ 2 ^ (127 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (val (ktan (trI x) (extF (trR x))))
      (Real.tan (Real.pi * F32.val x))
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_num]
    linarith only [a, ke, hTb, hWb]
  obtain ⟨f, v⟩ := rnd_spec kf hv
  exact ⟨_, f, v, hfin⟩

/-! ## The hard cases -/

/-- The fast path at the hard cases and their negatives. -/
def trHardOK (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.toNatBits (trF (ExecFloat.Binary.ofNatBits p.1)) == p.2 &&
    ExecFloat.Binary.toNatBits (-(trF (-ExecFloat.Binary.ofNatBits p.1))) == p.2

/-- **Correct rounding** of the fast path off the multiples of `1/2`. -/
private theorem trF_acc {hard : List (ℕ × ℕ)} (hT : PifTMD .tan hard) (hH : trHardOK hard = true)
    {x : Binary32} (hx : F32.Fin32 x) (hb : |F32.val x| < 32768)
    (hns : ∀ n : ℤ, 2 * F32.val x ≠ n) : Acc32 none (trF x) (pifR .tan (F32.val x)) := by
  obtain ⟨v, hf, hv, he⟩ := trF_val hx hb hns
  refine ⟨hf, ?_⟩
  have h24 : |F32.val x| < 2 ^ 24 := hb.trans (by norm_num)
  obtain ⟨af, -, av, -, a24⟩ := abs_facts hx h24
  have hT := hT _ af (by rw [av]; exact abs_pos.2 fun h => hns 0 (by rw [h]; simp)) a24
    (by rw [av]; exact pifSpecial_abs fun ⟨n, h⟩ => hns n h)
  have hBn : ∀ X : ℝ, pifB .tan (-X) = pifB .tan X := by
    intro X; simp only [pifB, mul_neg, Real.tan_neg, Real.cos_neg, abs_neg]
  have hRn : ∀ X : ℝ, pifR .tan (-X) = -pifR .tan X := pifR_neg (by decide)
  rw [av] at hT
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) with
  | none =>
    rw [hl] at hT
    have hB : 0 ≤ pifB .tan (F32.val x) := by simp only [pifB]; positivity
    rw [hv]
    refine F32.round_eq_of_tmd32 hB ?_ he
    rcases abs_choice (F32.val x) with e | e <;> rw [e] at hT
    · exact hT
    · simp only [hBn, hRn] at hT
      rw [show -pifR .tan (F32.val x) - pifB .tan (F32.val x) =
          -(pifR .tan (F32.val x) + pifB .tan (F32.val x)) by ring,
        show -pifR .tan (F32.val x) + pifB .tan (F32.val x) =
          -(pifR .tan (F32.val x) - pifB .tan (F32.val x)) by ring,
        Model.roundAt_neg_nearest, Model.roundAt_neg_nearest] at hT
      exact (neg_injective hT).symm
  | some y =>
    rw [hl] at hT
    simp only at hT
    have hm := List.all_eq_true.1 hH _ (F32.lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    have e1 : trF (ExecFloat.Binary.abs x) = ExecFloat.Binary.ofNatBits y := by
      rw [← hm.1, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits]
    have e2 : -(trF (-ExecFloat.Binary.abs x)) = ExecFloat.Binary.ofNatBits y := by
      rw [← hm.2, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits]
    rcases sign_facts hx with ⟨-, hax, -, hs⟩ | ⟨-, hax, -, hs⟩
    · rw [hax] at e1
      rw [abs_of_nonneg hs] at hT
      rw [e1, hT]
    · rw [← hax] at e2
      rw [abs_of_nonpos hs, hRn, Model.roundAt_neg_nearest, ← e2, F32.val_neg hf] at hT
      exact (neg_injective hT).symm

/-! ## The promise -/

/-- **`tanpi`.** -/
theorem trFn_tan {g : Binary32 → Binary32} (hg : TanPiSpec32 g none) {hard : List (ℕ × ℕ)}
    (hT : PifTMD .tan hard) (hH : trHardOK hard = true) : TanPiSpec32 (trFn g) none := by
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · unfold trFn
    split_ifs with h1 h2
    · exact trF_acc hT hH hx ((lt_end hx).1 h1) hn
    · exact hg.1 x hx hn
    · exact hg.1 x hx hn
  · unfold trFn
    split_ifs with h1 h2
    · exact absurd h2 (zero_of_half hx ((lt_end hx).1 h1) (n := 2 * n) (by rw [hn]; push_cast; ring))
    · exact hg.2.1 x hx n hn
    · exact hg.2.1 x hx n hn
  · unfold trFn
    split_ifs with h1 h2
    · exact absurd h2 (zero_of_half hx ((lt_end hx).1 h1) (n := 2 * n + 1)
        (by rw [hn]; push_cast; ring))
    · exact hg.2.2.1 x hx n hn
    · exact hg.2.2.1 x hx n hn
  · unfold trFn
    rw [ite_eq_right (not_lt_end hx)]
    exact hg.2.2.2 x hx

end Mathri.Pi
