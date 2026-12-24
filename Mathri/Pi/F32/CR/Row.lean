/-
`sinpif` and `cospif` in round-to-nearest on the row kernel of `sinf` (`Mathri.Sin.Row`), for
`|x| < 2^16` (`2^15` for `cospi`):

    kf = x + C                      -- C = 1.5·2^17 (+ 1/2 for cospi), all three in binary32
    r  = x - (kf - C)               -- exact, |r| ≤ 2^-7
    j  = bits(kf) mod 128           -- x (+ 1/2) = j/64 + r modulo 2
    RN32(ksin(j, r))

The index is there one addition after `x`, and as `j` is in two's complement `x` keeps its sign: no
`|x|`, no sign to put back. `sinpi` leaves `r = 0` (the multiples of `1/64`, where a zero has a sign to
keep) to the slow path; at the half-integers of `cospi` the kernel gives `+0` by itself.

Everything else runs another program `g` (`Fn1.cold`), as do the other rounding modes.

The kernel is within `7·2^-53` of the value, relative (`Sin.Row.ksin_err`), inside the `12.5·2^-53`
of the axioms `sinpif_tmd` and `cospif_tmd`. Their hard cases are not in the program: it is evaluated
at each of them (`rowHardOK`).
-/
module

public import Mathri.IR.Cold
public import Mathri.Pi.F32.Spec
public import Mathri.Sin.F32.CR.Row
import Mathri.F32.Step
import Mathri.F32.Hard
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.Pi.F32.Red
import Mathri.Pi.F32.Mod1.Words

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin.Row Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- `1.5·2^17`, plus `1/2` for `cospi`. -/
def rowC : PiFn → Nat
  | .cos => 0x48400020
  | _ => 0x48400000

/-- The end of the fast range: `2^16`, `2^15` for `cospi`. -/
def rowEnd : PiFn → Nat
  | .cos => 0x47000000
  | _ => 0x47800000

/-- `x + C`. -/
def rowK (fn : PiFn) (x : Binary32) : Binary32 := x + ExecFloat.Binary.ofNatBits (rowC fn)

/-- The remainder `x - (kf - C)`. -/
def rowR (fn : PiFn) (x : Binary32) : Binary32 :=
  x - (rowK fn x - ExecFloat.Binary.ofNatBits (rowC fn))

/-- The first entry of the row, `8j`. -/
def rowI (fn : PiFn) (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rowK fn x)) &&& 127#32) <<< 3

/-- The fast path. -/
def rowF (fn : PiFn) (x : Binary32) : Binary32 := rndF (ksin (rowI fn x) (extF (rowR fn x)))

/-- The whole function in round-to-nearest, with `g` as its slow path. -/
def rowFn (fn : PiFn) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits (rowEnd fn) : Binary32) then
    if fn = .cos ∨ (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (rowR fn x) then
      rowF fn x
    else g x
  else g x

/-- The kernel's arm, in the context `[r, kf, x]`. -/
def rowMainIR : Exp [.f32, .f32, .f32] .f32 :=
  .let_ (.ext (v# 0))
  (.let_ (.shl (.and (.bits (v# 2)) (.word 127#32)) 3)
    (.rnd ksinIR))

/-- The program in round-to-nearest. -/
def rowIR (fn : PiFn) (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .ite (.expect (.lt (.abs (v# 0)) (.f32 (rowEnd fn))) true)
    (.let_ (.add (v# 0) (.f32 (rowC fn)))
    (.let_ (.sub (v# 1) (.sub (v# 0) (.f32 (rowC fn))))
      (match fn with
        | .cos => rowMainIR
        | _ => .ite (.expect (.lt (.f32 0) (.abs (v# 0))) true) rowMainIR (g.cold cold (v# 2)))))
    (g.cold cold (v# 0))

theorem rowIR_eval (fn : PiFn) (g : Fn1) (cold : String) (x : Binary32) :
    (rowIR fn g cold).eval (.cons x .nil) = rowFn fn g.run x := by
  cases fn <;>
  · unfold Exp.eval rowIR rowFn
    simp only [Exp.evalP, Env.get, decide_eq_true_eq, rowMainIR, ksinIR_eval, reduceCtorEq,
      false_or, true_or, ite_true]
    rfl

/-! ## The reduction -/

private theorem c_dec (fn : PiFn) : F32.Fin32 (ExecFloat.Binary.ofNatBits (rowC fn) : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits (rowC fn) : Binary32) =
      ((12582912 + if fn = .cos then 32 else 0 : ℤ) : ℝ) * 2 ^ (-((6 : ℕ) : ℤ)) := by
  cases fn
  · obtain ⟨a, b⟩ := F32.of_decodes (w := 0x48400000) (q := 196608) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := F32.of_decodes (w := 0x48400020) (q := 393217 / 2) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := F32.of_decodes (w := 0x48400000) (q := 196608) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩

private theorem end_dec (fn : PiFn) : F32.Fin32 (ExecFloat.Binary.ofNatBits (rowEnd fn) : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits (rowEnd fn) : Binary32) =
      if fn = .cos then 32768 else 65536 := by
  cases fn
  · obtain ⟨a, b⟩ := F32.of_decodes (w := 0x47800000) (q := 65536) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := F32.of_decodes (w := 0x47000000) (q := 32768) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := F32.of_decodes (w := 0x47800000) (q := 65536) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩

private theorem lt_end {fn : PiFn} {x : Binary32} (hx : F32.Fin32 x) :
    ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits (rowEnd fn) : Binary32) ↔
      |F32.val x| < if fn = .cos then 32768 else 65536 := by
  rw [F32.lt_iff (F32.abs_fin hx) (end_dec fn).1, F32.val_abs hx, (end_dec fn).2]

private theorem not_lt_end {fn : PiFn} {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits (rowEnd fn) : Binary32) := by
  have hw := F32.toNatBits_abs32 x
  cases hn : ExecFloat.Binary.isNaN x
  · rw [F32.word_inf (Bool.eq_false_iff.2 hx) hn] at hw
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x), hw]
    cases fn <;> decide +kernel
  · refine ExecFloat.Binary.not_lt_of_isNaN (.inl (F32.nan_of_word ?_))
    have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0x7f800000 := fun h => by
      rw [(F32.inf_of_magword h).2] at hn; exact Bool.noConfusion hn
    have h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 :=
      fun h => hx (F32.fin_of_magword h)
    omega

/-- **The reduction**: `r = x - K/64` exactly, `|r| ≤ 1/128`, and the row is `K` (plus 32 for
`cospi`) modulo 128. -/
private theorem red_spec {fn : PiFn} {x : Binary32} (hx : F32.Fin32 x)
    (hb : |F32.val x| < if fn = .cos then 32768 else 65536) :
    ∃ (K : ℤ) (j : ℕ), F32.Fin32 (rowR fn x) ∧ F32.val (rowR fn x) = F32.val x - K / 64 ∧
      |F32.val (rowR fn x)| ≤ 1 / 128 ∧ |F32.val x * 64 - K| ≤ 1 / 2 ∧
      (rowI fn x).toNat = 8 * j ∧ j < 128 ∧ (j : ℤ) = (K + if fn = .cos then 32 else 0) % 128 := by
  obtain ⟨hC, vC⟩ := c_dec fn
  set h : ℤ := if fn = .cos then 32 else 0 with hh
  have hbr : |F32.val x| * 64 + h ≤ 4194304 := by
    rw [hh]; split_ifs at hb ⊢ <;> push_cast <;> linarith only [hb]
  have h01 : 0 ≤ h ∧ h ≤ 32 := by rw [hh]; split_ifs <;> norm_num
  have h0r : (0 : ℝ) ≤ h := by exact_mod_cast h01.1
  have h1r : (h : ℝ) ≤ 32 := by exact_mod_cast h01.2
  have hs : (2 : ℝ) ^ (-((6 : ℕ) : ℤ)) = 1 / 64 := by norm_num
  obtain ⟨b1, b2⟩ := abs_le.1 (le_refl |F32.val x|)
  have hkf : F32.Fin32 (rowK fn x) := F32.add_fin hx hC (by
    rw [vC, hs]; push_cast
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_num, abs_le]
    constructor <;> linarith only [b1, b2, hbr, h0r, h1r])
  have hkv := F32.add_val hkf
  rw [vC] at hkv
  obtain ⟨K, df, dv, hK, hw, -⟩ := F32.step_spec (s := 6) (by norm_num) hC vC hkf hkv
    (by push_cast; linarith only [b1, hbr, h0r]) (by push_cast; linarith only [b2, hbr])
    (by omega) (by omega)
  obtain ⟨rf, rv, rb⟩ := F32.step_sub (s := 6) (by norm_num) hx df dv hK
  refine ⟨K, ExecFloat.Binary.toNatBits (rowK fn x) % 128, rf, ?_, ?_, ?_, ?_, Nat.mod_lt _ (by norm_num), ?_⟩
  · rw [rowR, rv, hs]; ring
  · rw [rowR]; refine rb.trans ?_; norm_num
  · convert hK using 2; norm_num
  · have hw32 := F32.bits32_lt (rowK fn x)
    rw [rowI, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw32,
      show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  · change (ExecFloat.Binary.toNatBits (rowK fn x) : ℤ) % 128 = _ at hw
    push_cast; rw [hw]; omega

/-- The exact value of the fast path. -/
private noncomputable def rowV (fn : PiFn) (X : ℝ) : ℝ :=
  Real.sin (Real.pi * (X + if fn = .cos then 1 / 2 else 0))

/-- **The value before the last rounding**: finite and within `7·2^-53` (and `100η`). -/
private theorem ker_spec {fn : PiFn} {x : Binary32} (hx : F32.Fin32 x)
    (hb : |F32.val x| < if fn = .cos then 32768 else 65536) :
    Fin64 (ksin (rowI fn x) (extF (rowR fn x))) ∧
      |val (ksin (rowI fn x) (extF (rowR fn x))) - rowV fn (F32.val x)| ≤
        25 / 2 ^ 54 * |rowV fn (F32.val x)| + 1 / 2 ^ 190 := by
  obtain ⟨K, j, rf, rv, rb, -, hi, hj, hjK⟩ := red_spec hx hb
  obtain ⟨ef, ev⟩ := ext_spec rf
  obtain ⟨kf, ke⟩ := ksin_err hi hj ef (by rw [ev]; exact rb.trans (by norm_num))
  refine ⟨kf, ?_⟩
  have e : Real.sin (Real.pi * (j / 64 + val (extF (rowR fn x)))) = rowV fn (F32.val x) := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + (if fn = .cos then 32 else 0) - 128 * t :=
      ⟨(K + (if fn = .cos then 32 else 0)) / 128, by omega⟩
    have hjr : (j : ℝ) = K + (if fn = .cos then 32 else 0 : ℤ) - 128 * t := by exact_mod_cast ht
    rw [ev, rv, rowV, hjr]
    rw [← Real.sin_sub_int_mul_two_pi (Real.pi * (F32.val x + if fn = .cos then 1 / 2 else 0)) t]
    congr 1
    split_ifs <;> push_cast <;> ring
  rw [e] at ke
  have hη : η ≤ 1 / 2 ^ 200 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -200)).trans (by norm_num)
  have h0 := abs_nonneg (rowV fn (F32.val x))
  linarith only [ke, hη, h0]

private theorem rowV_eq {fn : PiFn} (hfn : fn ≠ .tan) (X : ℝ) : rowV fn X = pifR fn X := by
  cases fn
  · simp [rowV, pifR]
  · simp only [rowV, pifR, ite_true]
    rw [show Real.pi * (X + 1 / 2) = Real.pi * X + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  · exact absurd rfl hfn

/-- **The fast path**: finite, and `RN` of a value within the axiom's `pifB`. -/
private theorem rowF_val {fn : PiFn} (hfn : fn ≠ .tan) {x : Binary32} (hx : F32.Fin32 x)
    (hb : |F32.val x| < if fn = .cos then 32768 else 65536) :
    ∃ v : ℝ, F32.Fin32 (rowF fn x) ∧ F32.val (rowF fn x) = Model.roundAt F32.fmt v ∧
      |v - pifR fn (F32.val x)| ≤ pifB fn (F32.val x) := by
  obtain ⟨kf, ke⟩ := ker_spec hx hb
  rw [rowV_eq hfn] at ke
  have h1 : |pifR fn (F32.val x)| ≤ 1 := by
    cases fn
    exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _, absurd rfl hfn]
  have hv : |val (ksin (rowI fn x) (extF (rowR fn x)))| ≤ 2 ^ (127 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (val (ksin (rowI fn x) (extF (rowR fn x)))) (pifR fn (F32.val x))
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_num]
    linarith only [a, ke, h1]
  obtain ⟨f, v⟩ := rnd_spec kf hv
  refine ⟨_, f, v, ke.trans (le_of_eq ?_)⟩
  cases fn
  exacts [rfl, rfl, absurd rfl hfn]

/-! ## The hard cases -/

/-- The sign that the function gives to the value at `-a`. -/
def rowNeg (fn : PiFn) (d : Binary32) : Binary32 := if fn = .cos then d else -d

/-- The fast path at the hard cases and their negatives. -/
def rowHardOK (fn : PiFn) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.toNatBits (rowF fn (ExecFloat.Binary.ofNatBits p.1)) == p.2 &&
    ExecFloat.Binary.toNatBits (rowNeg fn (rowF fn (-ExecFloat.Binary.ofNatBits p.1))) == p.2

private theorem hard_spec {fn : PiFn} {hard : List (ℕ × ℕ)} (h : rowHardOK fn hard = true) {w y : ℕ}
    (hm : (w, y) ∈ hard) : rowF fn (ExecFloat.Binary.ofNatBits w) = ExecFloat.Binary.ofNatBits y ∧
      rowNeg fn (rowF fn (-ExecFloat.Binary.ofNatBits w)) = ExecFloat.Binary.ofNatBits y := by
  have := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨by rw [← this.1, ExecFloat.Binary.ofNatBits_toNatBits],
    by rw [← this.2, ExecFloat.Binary.ofNatBits_toNatBits]⟩

private theorem pifR_abs {fn : PiFn} (hfn : fn ≠ .tan) (X : ℝ) : pifB fn |X| = pifB fn X := by
  cases fn
  · rcases abs_choice X with e | e <;> rw [e]
    simp [pifB]
  · rcases abs_choice X with e | e <;> rw [e]
    simp [pifB]
  · exact absurd rfl hfn

/-- **Correct rounding** of the fast path at a nonzero argument off the zeros of the function. -/
private theorem rowF_acc {fn : PiFn} (hfn : fn ≠ .tan) {hard : List (ℕ × ℕ)} (hT : PifTMD fn hard)
    (hH : rowHardOK fn hard = true) {x : Binary32} (hx : F32.Fin32 x)
    (hb : |F32.val x| < if fn = .cos then 32768 else 65536) (h0 : F32.val x ≠ 0)
    (hns : ¬ pifSpecial fn (F32.val x)) : Acc32 none (rowF fn x) (pifR fn (F32.val x)) := by
  obtain ⟨v, hf, hv, he⟩ := rowF_val hfn hx hb
  refine ⟨hf, ?_⟩
  have h24 : |F32.val x| < 2 ^ 24 := hb.trans_le (by split_ifs <;> norm_num)
  obtain ⟨af, -, av, -, a24⟩ := abs_facts hx h24
  have hT := hT _ af (by rw [av]; exact abs_pos.2 h0) a24 (by rw [av]; exact pifSpecial_abs hns)
  rw [av, pifR_abs hfn] at hT
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) with
  | none =>
    rw [hl] at hT
    have hB : 0 ≤ pifB fn (F32.val x) := by
      cases fn <;> simp only [pifB] <;> positivity
    rw [hv]
    refine F32.round_eq_of_tmd32 hB ?_ he
    rcases abs_choice (F32.val x) with e | e <;> rw [e] at hT
    · exact hT
    · by_cases hc : fn = .cos
      · subst hc; simpa [pifR] using hT
      · rw [pifR_neg hc] at hT
        simp only at hT
        rw [show -pifR fn (F32.val x) - pifB fn (F32.val x) =
            -(pifR fn (F32.val x) + pifB fn (F32.val x)) by ring,
          show -pifR fn (F32.val x) + pifB fn (F32.val x) =
            -(pifR fn (F32.val x) - pifB fn (F32.val x)) by ring,
          Model.roundAt_neg_nearest, Model.roundAt_neg_nearest] at hT
        exact (neg_injective hT).symm
  | some y =>
    rw [hl] at hT
    simp only at hT
    obtain ⟨e1, e2⟩ := hard_spec hH (F32.lookup_mem hl)
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at e1 e2
    rcases sign_facts hx with ⟨-, hax, -, hs⟩ | ⟨-, hax, -, hs⟩
    · rw [hax] at e1
      rw [abs_of_nonneg hs] at hT
      rw [e1, hT]
    · rw [← hax] at e2
      rw [abs_of_nonpos hs] at hT
      unfold rowNeg at e2
      split_ifs at e2 with hc
      · subst hc; rw [e2, ← hT]; simp [pifR]
      · rw [pifR_neg hc, Model.roundAt_neg_nearest, ← e2, F32.val_neg hf] at hT
        exact (neg_injective hT).symm

/-! ## The promises -/

/-- **`sinpi`.** -/
theorem rowFn_sin {g : Binary32 → Binary32} (hg : SinPiSpec32 g none) {hard : List (ℕ × ℕ)}
    (hT : PifTMD .sin hard) (hH : rowHardOK .sin hard = true) : SinPiSpec32 (rowFn .sin g) none := by
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · unfold rowFn
    split_ifs with h1 h2
    · rw [lt_end hx] at h1
      exact rowF_acc (by decide) hT hH hx h1 (fun h => hn 0 (by rw [h]; simp))
        (fun ⟨n, h⟩ => hn n h)
    · exact hg.1 x hx hn
    · exact hg.1 x hx hn
  · unfold rowFn
    split_ifs with h1 h2
    · exfalso
      rw [lt_end hx] at h1
      obtain ⟨K, j, rf, rv, -, hK, -⟩ := red_spec hx h1
      have e : K = n * 64 := by
        have a : |((n * 64 - K : ℤ) : ℝ)| ≤ 1 / 2 := by push_cast; rw [← hn]; exact hK
        have b : ((|n * 64 - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith only [a]
        have c : |n * 64 - K| < 1 := by exact_mod_cast b
        have := abs_lt.1 c; omega
      obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      have h3 := h2.resolve_left (by decide)
      rw [F32.lt_iff zf (F32.abs_fin rf), zv, F32.val_abs rf, rv, hn, e] at h3
      push_cast at h3
      rw [show (n : ℝ) - n * 64 / 64 = 0 by ring, abs_zero] at h3
      exact lt_irrefl _ h3
    · exact hg.2.1 x hx n hn
    · exact hg.2.1 x hx n hn
  · unfold rowFn
    rw [ite_eq_right (not_lt_end hx)]
    exact hg.2.2 x hx

/-- The kernel at the exact points of `cospi`: `±0` at the zeros (rows 0 and 64), `1` at `x = ±0`. -/
def rowZeroOK : Bool :=
  [0, 2 ^ 63].all (fun z => [0#32, 512#32].all fun i =>
    ExecFloat.Binary.toNatBits (rndF (ksin i (ExecFloat.Binary.ofNatBits z))) == 0) &&
  [0, 0x80000000].all fun z =>
    ExecFloat.Binary.toNatBits (rowF .cos (ExecFloat.Binary.ofNatBits z)) == 0x3f800000

/-- **`cospi`.** -/
theorem rowFn_cos {g : Binary32 → Binary32} (hg : CosPiSpec32 g none) {hard : List (ℕ × ℕ)}
    (hT : PifTMD .cos hard) (hH : rowHardOK .cos hard = true) (hZ : rowZeroOK = true) :
    CosPiSpec32 (rowFn .cos g) none := by
  simp only [rowZeroOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hZ
  obtain ⟨⟨⟨z1, z2⟩, z3, z4⟩, o1, o2⟩ := hZ
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · unfold rowFn
    simp only [true_or, ite_true]
    split_ifs with h1
    · rw [lt_end hx] at h1
      by_cases h0 : F32.val x = 0
      · have e : rowF .cos x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
          rcases Mod1.eq_zero_word hx h0 with e | e <;> rw [e]
          · rw [← o1, ExecFloat.Binary.ofNatBits_toNatBits]
          · rw [← o2, ExecFloat.Binary.ofNatBits_toNatBits]
        rw [e]
        exact acc_one none (by rw [h0, mul_zero, Real.cos_zero])
      · exact rowF_acc (by decide) hT hH hx h1 h0 (fun ⟨n, h⟩ => hn n h)
    · exact hg.1 x hx hn
  · unfold rowFn
    simp only [true_or, ite_true]
    split_ifs with h1
    · rw [lt_end hx] at h1
      obtain ⟨K, j, rf, rv, -, hK, hi, hj, hjK⟩ := red_spec hx h1
      have e : K = n * 64 + 32 := by
        have a : |((n * 64 + 32 - K : ℤ) : ℝ)| ≤ 1 / 2 := by
          push_cast
          rw [show (n : ℝ) * 64 + 32 - K = F32.val x * 64 - K by rw [hn]; ring]; exact hK
        have b : ((|n * 64 + 32 - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith only [a]
        have c : |n * 64 + 32 - K| < 1 := by exact_mod_cast b
        have := abs_lt.1 c; omega
      have hr0 : F32.val (rowR .cos x) = 0 := by rw [rv, hn, e]; push_cast; ring
      obtain ⟨ef, ev⟩ := ext_spec rf
      rw [hr0] at ev
      have hI : rowI .cos x = 0#32 ∨ rowI .cos x = 512#32 := by
        simp only [ite_true] at hjK
        have : (rowI .cos x).toNat = 0 ∨ (rowI .cos x).toNat = 512 := by omega
        rcases this with h | h
        · exact .inl (BitVec.eq_of_toNat_eq h)
        · exact .inr (BitVec.eq_of_toNat_eq h)
      unfold rowF
      rcases eq_zero_word ef ev with e | e <;> rcases hI with i | i <;> rw [e, i]
      exacts [z1, z2, z3, z4]
    · exact hg.2.1 x hx n hn
  · unfold rowFn
    rw [ite_eq_right (not_lt_end hx)]
    exact hg.2.2 x hx

end Mathri.Pi
