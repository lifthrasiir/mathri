/-
The promise of the binary64 `sinpi_in`, `cospi_in` and `tanpi_in` (`Mathri.Pi.inFnG`): they meet
`PiSpec64In` for a rest that is a strict truncation of `f(x)` off the exact points (`RestZOK`), as
the rests of `Mathri.Pi.F64.IN.Fn` are under the axioms `Mathri.TMD.sinpi_in_tmd`,
`cospi_in_tmd`, `tanpi_in_tmd`, and below `2^-60` under `Mathri.TMD.pix_in_tmd`.

At the special points (zeros and poles) both ends are the faithful program's word
(`in_special`), whose IEEE value `Mathri.Pi.F64.Spec` proves.
-/
module

public import Mathri.Pi.F64.IN.Fn
public import Mathri.Pi.F64.IN.Promise
public import Mathri.Pi.F64.IN.Tiny
import Mathri.Pi.F32.Spec
import Mathri.Cos.F64.CR.Acc
import Mathri.Cos.F64.Fn
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Ends
import Mathri.Pi.F64.Spec

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.TMD FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The exact points -/

private theorem t_zero_word {t : Binary64} (ht : Fin64 t) (h0 : val t = 0) :
    ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 := by
  rcases eq_zero_word ht h0 with e | e <;> rw [e,
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; norm_num)] <;> norm_num

set_option maxHeartbeats 1000000 in
/-- The reduction at `4a ∈ ℤ`: `t = ±0`, `i ≡ 0 (mod 32)`, and conversely; the entry is `n mod 8`. -/
private theorem red_exact32 {a : Binary64} (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a)
    (hhi : val a < 2 ^ 52) :
    ((ExecFloat.Binary.toNatBits (ppRed a).1 % 2 ^ 63 = 0 ∧ (ppIdx (ppRed a).2).toNat % 32 = 0) ↔
      ∃ n : ℤ, 4 * val a = n) ∧
    ∀ n : ℤ, 4 * val a = n → (ppIdx (ppRed a).2).toNat / 32 % 8 = (n % 8).toNat := by
  obtain ⟨K, m, hidx, hft, htv, hT, -, -⟩ := ppRed_spec ha hlo hhi
  set t := (ppRed a).1
  set i := ppIdx (ppRed a).2
  have hi32 := i.isLt
  -- at `4a = n`, `K = 32n - 256m`
  have hK : ∀ n : ℤ, 4 * val a = n → K = 32 * n - 256 * m := by
    intro n hn
    have hL : 128 * (val a - 2 * m) = ((32 * n - 256 * m : ℤ) : ℝ) := by
      push_cast; linear_combination (32 : ℝ) * hn
    rw [hL] at hT
    have h1 : |((32 * n - 256 * m - K : ℤ) : ℝ)| < 1 := by push_cast at hT ⊢; linarith
    have h2 : |(32 * n - 256 * m - K : ℤ)| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2; omega
  refine ⟨⟨fun ⟨h0, hi⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩, fun n hn => ?_⟩
  · have hv : val t = 0 := (val_word_sign t hft).2.2.2 h0
    rw [hv] at htv
    obtain ⟨j, hj⟩ : ∃ j : ℤ, K = 32 * j := ⟨K / 32, by omega⟩
    refine ⟨j + 8 * m, ?_⟩
    rw [hj] at htv; push_cast at htv ⊢; linear_combination (-1 / 32 : ℝ) * htv
  · have hk := hK n hn
    have hv : val t = 0 := by
      rw [htv]
      have hL : 128 * (val a - 2 * m) = ((32 * n - 256 * m : ℤ) : ℝ) := by
        push_cast; linear_combination (32 : ℝ) * hn
      rw [hL, hk]; ring
    refine ⟨t_zero_word hft hv, ?_⟩
    rw [hk] at hidx; omega
  · have hk := hK n hn
    rw [hk] at hidx; omega

set_option maxHeartbeats 1000000 in
/-- The reduction at `2a ∈ ℤ`: `t = ±0`, `i ≡ 0 (mod 64)`, and conversely; the entry is `n mod 4`. -/
private theorem red_exact64 {a : Binary64} (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a)
    (hhi : val a < 2 ^ 52) :
    ((ExecFloat.Binary.toNatBits (ppRed a).1 % 2 ^ 63 = 0 ∧ (ppIdx (ppRed a).2).toNat % 64 = 0) ↔
      ∃ n : ℤ, 2 * val a = n) ∧
    ∀ n : ℤ, 2 * val a = n → (ppIdx (ppRed a).2).toNat / 64 % 4 = (n % 4).toNat := by
  obtain ⟨K, m, hidx, hft, htv, hT, -, -⟩ := ppRed_spec ha hlo hhi
  set t := (ppRed a).1
  set i := ppIdx (ppRed a).2
  have hi32 := i.isLt
  -- at `2a = n`, `K = 64n - 256m`
  have hK : ∀ n : ℤ, 2 * val a = n → K = 64 * n - 256 * m := by
    intro n hn
    have hL : 128 * (val a - 2 * m) = ((64 * n - 256 * m : ℤ) : ℝ) := by
      push_cast; linear_combination (64 : ℝ) * hn
    rw [hL] at hT
    have h1 : |((64 * n - 256 * m - K : ℤ) : ℝ)| < 1 := by push_cast at hT ⊢; linarith
    have h2 : |(64 * n - 256 * m - K : ℤ)| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2; omega
  refine ⟨⟨fun ⟨h0, hi⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩, fun n hn => ?_⟩
  · have hv : val t = 0 := (val_word_sign t hft).2.2.2 h0
    rw [hv] at htv
    obtain ⟨j, hj⟩ : ∃ j : ℤ, K = 64 * j := ⟨K / 64, by omega⟩
    refine ⟨j + 4 * m, ?_⟩
    rw [hj] at htv; push_cast at htv ⊢; linear_combination (-1 / 64 : ℝ) * htv
  · have hk := hK n hn
    have hv : val t = 0 := by
      rw [htv]
      have hL : 128 * (val a - 2 * m) = ((64 * n - 256 * m : ℤ) : ℝ) := by
        push_cast; linear_combination (64 : ℝ) * hn
      rw [hL, hk]; ring
    refine ⟨t_zero_word hft hv, ?_⟩
    rw [hk] at hidx; omega
  · have hk := hK n hn
    rw [hk] at hidx; omega

private theorem inExact_tan (t : Binary64) (i : BitVec 32) :
    inExact .tan t i ↔ ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 ∧ i.toNat % 32 = 0 := by
  unfold inExact inMask
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, show (31#32).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, show (1#64).toNat = 1 from rfl,
    Nat.lt_one_iff, Nat.or_eq_zero_iff]
  omega

private theorem inExact_sc {fn : PiFn} (hfn : fn ≠ .tan) (t : Binary64) (i : BitVec 32) :
    inExact fn t i ↔ ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 ∧ i.toNat % 64 = 0 := by
  have hm : inMask fn = 63#32 := by cases fn <;> first | rfl | exact absurd rfl hfn
  unfold inExact
  rw [hm, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, show (63#32).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, show (1#64).toNat = 1 from rfl,
    Nat.lt_one_iff, Nat.or_eq_zero_iff]
  omega

private theorem inIdx_tan (i : BitVec 32) : inIdx .tan i = i.toNat / 32 % 8 := by
  show ((i >>> 5) &&& 7#32).toNat % 8 = _
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (7#32).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem inIdx_sc {fn : PiFn} (hfn : fn ≠ .tan) (i : BitVec 32) : inIdx fn i = i.toNat / 64 % 4 := by
  have : inIdx fn i = ((i >>> 6) &&& 3#32).toNat % 4 := by
    cases fn <;> first | rfl | exact absurd rfl hfn
  rw [this, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (3#32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem inTab_sc {fn : PiFn} (hfn : fn ≠ .tan) : inTab fn = ppTab fn := by
  cases fn <;> first | rfl | exact absurd rfl hfn

/-- **At `4a = n`** the main path of `tanpi_in` is `[r, r]` with `r` from the table at `n mod 8`. -/
theorem inMain_tan_exact (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64) (ux : BitVec 64)
    {a : Binary64} (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52) {n : ℤ}
    (hn : 4 * val a = n) :
    inMainG .tan rest ux a =
      (ExecFloat.Binary.ofNatBits (((inTab .tan).getD (n % 8).toNat 0 ^^^ ppSgn .tan ux).toNat),
        ExecFloat.Binary.ofNatBits (((inTab .tan).getD (n % 8).toNat 0 ^^^ ppSgn .tan ux).toNat)) := by
  obtain ⟨hiff, hidx⟩ := red_exact32 ha hlo hhi
  have hex := (inExact_tan _ _).2 (hiff.2 ⟨n, hn⟩)
  unfold inMainG
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hex), inIdx_tan, hidx n hn]

/-- **At `2a = n`** the main path of `sinpi_in` or `cospi_in` is `[r, r]` with `r` from the
faithful program's table at `n mod 4`. -/
theorem inMain_sc_exact {fn : PiFn} (hfn : fn ≠ .tan) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    (ux : BitVec 64) {a : Binary64} (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a)
    (hhi : val a < 2 ^ 52) {n : ℤ} (hn : 2 * val a = n) :
    inMainG fn rest ux a =
      (ExecFloat.Binary.ofNatBits (((ppTab fn).getD (n % 4).toNat 0 ^^^ ppSgn fn ux).toNat),
        ExecFloat.Binary.ofNatBits (((ppTab fn).getD (n % 4).toNat 0 ^^^ ppSgn fn ux).toNat)) := by
  obtain ⟨hiff, hidx⟩ := red_exact64 ha hlo hhi
  have hex := (inExact_sc hfn _ _).2 (hiff.2 ⟨n, hn⟩)
  unfold inMainG
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hex), inIdx_sc hfn, hidx n hn, inTab_sc hfn]

/-- **Off the exact points** the main path is the ends around the rest. -/
theorem inMain_rest (fn : PiFn) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64) (ux : BitVec 64)
    {a : Binary64} (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52)
    (hne : ¬ pifExactPt fn (val a)) :
    inMainG fn rest ux a =
      endsSF (rest ux (ppIdx (ppRed a).2) (ppRed a).1)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rest ux (ppIdx (ppRed a).2) (ppRed a).1))) := by
  have hnex : ¬ inExact fn (ppRed a).1 (ppIdx (ppRed a).2) := by
    intro h
    cases fn
    · exact hne ((red_exact64 ha hlo hhi).1.1 ((inExact_sc (by decide) _ _).1 h))
    · exact hne ((red_exact64 ha hlo hhi).1.1 ((inExact_sc (by decide) _ _).1 h))
    · exact hne ((red_exact32 ha hlo hhi).1.1 ((inExact_tan _ _).1 h))
  unfold inMainG
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnex)]

/-- The table of `tanpi_in` at `2m` is the faithful one's at `m`. -/
private theorem tanTab_even (m : ℤ) :
    (inTab .tan).getD ((2 * m) % 8).toNat 0 = (ppTab .tan).getD (m % 4).toNat 0 := by
  have h : (2 * m) % 8 = 2 * (m % 4) := by omega
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with e | e | e | e <;>
    rw [h, e] <;> rfl

/-- At the odd multiples of `1/4`, the table of `tanpi_in` holds `tan(πn/4) = ±1`. -/
private theorem tanTab_odd {n : ℤ} (ho : n % 2 = 1) :
    Fin64 (ExecFloat.Binary.ofNatBits ((inTab .tan).getD (n % 8).toNat 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((inTab .tan).getD (n % 8).toNat 0).toNat : Binary64) =
        Real.tan (Real.pi * (n / 4)) := by
  have t1 : n % 4 = 1 → Real.tan (Real.pi * (n / 4)) = 1 := fun h => by
    have e : (n : ℝ) = 4 * ((n / 4 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : n = 4 * (n / 4) + 1)
    rw [show Real.pi * ((n : ℝ) / 4) = Real.pi / 4 + ((n / 4 : ℤ) : ℝ) * Real.pi by rw [e]; ring,
      Real.tan_add_int_mul_pi, Real.tan_pi_div_four]
  have t3 : n % 4 = 3 → Real.tan (Real.pi * (n / 4)) = -1 := fun h => by
    have e : (n : ℝ) = 4 * ((n / 4 + 1 : ℤ) : ℝ) - 1 := by
      exact_mod_cast (by omega : n = 4 * (n / 4 + 1) - 1)
    rw [show Real.pi * ((n : ℝ) / 4) = -(Real.pi / 4) + ((n / 4 + 1 : ℤ) : ℝ) * Real.pi by rw [e]; ring,
      Real.tan_add_int_mul_pi, Real.tan_neg, Real.tan_pi_div_four]
  rcases (by omega : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) with e | e | e | e <;> rw [e]
  · rw [t1 (by omega)]; exact one_decodes64
  · rw [t3 (by omega)]; exact mone_decodes64
  · rw [t1 (by omega)]; exact one_decodes64
  · rw [t3 (by omega)]; exact mone_decodes64

/-! ## Signs -/

private theorem enclX_exact {r : Binary64} {v : ℝ} (hf : Fin64 r) (hv : val r = v) : EnclX r r v :=
  ⟨by rw [← hv]; exact encl_self hf, fun h => absurd rfl h,
    fun h _ h0 => by rw [← hv, h0] at h; exact absurd h (lt_irrefl 0),
    fun h _ h0 => by rw [← hv, h0] at h; exact absurd h (lt_irrefl 0)⟩

/-- An exact value from a table word with the sign `ppSgn`. -/
private theorem enclX_tab (fn : PiFn) {x : Binary64} (hx : Fin64 x)
    (h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) {tab : BitVec 64}
    (hd : Fin64 (ExecFloat.Binary.ofNatBits tab.toNat : Binary64))
    (hv : val (ExecFloat.Binary.ofNatBits tab.toNat : Binary64) = pifR fn |val x|) :
    EnclX (ExecFloat.Binary.ofNatBits ((tab ^^^ ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat))
      (ExecFloat.Binary.ofNatBits ((tab ^^^ ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat))
      (pifR fn (val x)) := by
  have htab : tab = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits tab.toNat : Binary64)) := by
    rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact BitVec.isLt _),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [htab]
  obtain ⟨f, v⟩ := sgn_val fn (R := fun v => v) (fun _ => rfl) hx h1 hd hv
  exact enclX_exact f v

private theorem pifR_cos_abs' (X : ℝ) : pifR .cos |X| = pifR .cos X := by
  rcases abs_choice X with h | h <;> rw [h]
  simp [pifR, mul_neg, Real.cos_neg]

/-- **A truncation with the sign `ppSgn`.** -/
private theorem truncOK_sgn (fn : PiFn) {x k : Binary64} (hx : Fin64 x)
    (h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (hk : TruncOK k (pifR fn |val x|)) :
    TruncOK (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) ^^^
      ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat)) (pifR fn (val x)) := by
  obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 963) (by norm_num) (by omega)
  have odd : fn ≠ .cos → TruncOK (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) ^^^
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64)).toNat)) (pifR fn (val x)) := by
    intro hfn
    rw [xor_sign_eq]
    split_ifs with hs
    · rwa [abs_of_nonneg (hpos hs)] at hk
    · have := truncOK_neg hk
      rwa [abs_of_nonpos (hneg (by omega)), pifR_neg hfn, neg_neg] at this
  cases fn with
  | cos =>
    rw [show ppSgn .cos (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) = 0#64 from rfl, BitVec.xor_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 k), ExecFloat.Binary.ofNatBits_toNatBits,
      ← pifR_cos_abs']
    exact hk
  | sin => exact odd (by decide)
  | tan => exact odd (by decide)

/-! ## The rests -/

/-- **A rest's promise**: on a finite `x` with `2^-60 ≤ |x| < 2^52` off the exact points, a strict
truncation of `f(x)`. -/
def RestZOK (fn : PiFn) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52 → ¬ pifExactPt fn |val x| →
    TruncOK (rest (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (ppIdx (ppRed (absW x)).2)
      (ppRed (absW x)).1) (pifR fn (val x))

private theorem fin_of_test' {k : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat) : Fin64 k := by
  rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl] at h
  exact (fin_iff_word64 k).2 (by omega)

private theorem hlo60 {x : Binary64} (h : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|) : 1 / 2 ^ 60 ≤ |val x| := by
  rwa [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]

/-- The accurate path alone, from its promise on the word of `x`. Stated for any `acc`, so that
`ppRestAcc acc ux i t` unfolds to `acc ux` without unfolding the program behind `acc`. -/
private theorem restAcc_of {fn : PiFn} {acc : BitVec 64 → Binary64}
    (h : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 60 ≤ |val x| → |val x| < 2 ^ 52 →
      ¬ pifExactPt fn |val x| →
      TruncOK (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) (pifR fn (val x))) :
    RestZOK fn (ppRestAcc acc) := by
  intro x hx h1 h2 hne
  obtain ⟨-, -, -, hlo, hhi⟩ := ppFG_main fn (fun _ _ => x) (fun _ => x) hx h1 h2
  exact h hx (hlo60 hlo) hhi hne

/-- The accurate path alone keeps the promise (axioms `Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd`). -/
theorem restAccZ_ok (cos : Bool) : RestZOK (ppFnOf cos) (ppRestAcc (accZF cos)) :=
  restAcc_of (acc := accZF cos) fun {x} hx hlo hhi hne =>
    accZCallP_eval cos (fun w => ExecFloat.Binary.ofNatBits w) (Γ := [])
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil) rfl hx hlo hhi hne

/-- The accurate path of `tanpi_in` alone keeps the promise (axiom `Mathri.TMD.tanpi_in_tmd`). -/
theorem restAccZT_ok : RestZOK .tan (ppRestAcc accZFT) :=
  restAcc_of (acc := accZFT) fun {x} hx hlo hhi hne =>
    accZCallTP_eval (fun w => ExecFloat.Binary.ofNatBits w) (Γ := [])
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil) rfl hx hlo hhi hne

set_option maxHeartbeats 1000000 in
/-- **The rest of `sinpi_in` or `cospi_in` keeps the promise**, on a table whose kernel keeps
`C64KerZOK` (axioms `Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd`). -/
theorem inRest_ok {ws : List (BitVec 64)} (hk : C64KerZOK (c64FKerZ ws)) (cos : Bool) :
    RestZOK (ppFnOf cos) (inRest ws cos) := by
  intro x hx h1 h2 hne
  obtain ⟨-, haf, hav, hlo, hhi⟩ := ppFG_main (ppFnOf cos) (fun _ _ => x) (fun _ => x) hx h1 h2
  set a := absW x
  rw [← hav] at hlo hhi
  have hn2 : ∀ n : ℤ, 2 * val a ≠ n := fun n h => by
    rw [hav] at h
    cases cos
    · exact hne ⟨n, h⟩
    · exact hne ⟨n, h⟩
  obtain ⟨-, K, m, r, hidx, frh, frl, hh, hl, hrh0, hrb, hred, hX⟩ := pp_ker_in haf hlo hhi hn2
  have hgA := onGrid_val haf
  have hA0 : 0 ≤ val a := le_trans (two_zpow_pos _).le hlo
  set t := (ppRed a).1
  set i := ppIdx (ppRed a).2
  have hk' : ¬ Fin64 (inKer ws cos i (ppRH t) (ppRL t)) ∨
      TruncOK (inKer ws cos i (ppRH t) (ppRL t)) (pifR (ppFnOf cos) |val x|) := by
    rw [← hav]
    cases cos
    · have hS : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val a)| :=
        sin_pi_lower64 hgA hlo (fun n h => hn2 (2 * n) (by rw [h]; push_cast; ring))
      have hsX : Real.sin (Real.pi * val a) = Real.sin (K * Real.pi / 128 + r) := by
        rw [hX, Real.sin_add_int_mul_two_pi]
      exact hk hidx frh frl hh hl hrh0 hsX hrb hred hS
    · have hC : 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * val a)| :=
        cos_pi_lower64 hgA hA0 (fun n h => hn2 (2 * n + 1) (by rw [h]; push_cast; ring))
      have hS' : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val a + Real.pi / 2)| := by
        rw [Real.sin_add_pi_div_two]; exact hC
      have hsX : Real.sin (Real.pi * val a + Real.pi / 2) =
          Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + r) := by
        rw [hX]; push_cast
        rw [show K * Real.pi / 128 + r + m * (2 * Real.pi) + Real.pi / 2 =
          (K + 64) * Real.pi / 128 + r + m * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
      have := hk (Mathri.Cos.idx_add64 hidx) frh frl hh hl hrh0 hsX hrb hred hS'
      rwa [Real.sin_add_pi_div_two] at this
  unfold inRest ppRestCRK ppKt
  simp only
  split_ifs with hf
  · rcases hk' with h | h
    · exact absurd (fin_of_test' hf) h
    · exact truncOK_sgn _ hx h1 h
  · rw [hav] at hlo hhi
    exact accZCallP_eval cos _ (.cons _ .nil) rfl hx (hlo60 hlo) hhi hne

set_option maxHeartbeats 1000000 in
/-- **The rest of `tanpi_in` keeps the promise**, on a table whose fast kernel keeps `C64KerPOK`
(axiom `Mathri.TMD.tanpi_in_tmd`). -/
theorem inTanRest_ok {ws : List (BitVec 64)} (hk : C64KerPOK (c64FKP ws)) :
    RestZOK .tan (inTanRest ws) := by
  intro x hx h1 h2 hne
  obtain ⟨-, haf, hav, hlo, hhi⟩ := ppFG_main .tan (fun _ _ => x) (fun _ => x) hx h1 h2
  set a := absW x
  rw [← hav] at hlo hhi
  have hn2 : ∀ n : ℤ, 2 * val a ≠ n := fun n h => hne ⟨2 * n, by rw [← hav]; push_cast; linarith⟩
  obtain ⟨-, K, m, r, hidx, frh, frl, hh, hl, hrh0, hrb, hred, hX⟩ := pp_ker_in haf hlo hhi hn2
  have hgA := onGrid_val haf
  have hA0 : 0 ≤ val a := le_trans (two_zpow_pos _).le hlo
  set t := (ppRed a).1
  set i := ppIdx (ppRed a).2
  have hS : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val a)| :=
    sin_pi_lower64 hgA hlo (fun n h => hn2 (2 * n) (by rw [h]; push_cast; ring))
  have hC : 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * val a)| :=
    cos_pi_lower64 hgA hA0 (fun n h => hn2 (2 * n + 1) (by rw [h]; push_cast; ring))
  set y := Real.pi * val a - m * (2 * Real.pi) with hy
  have hyr : y - K * Real.pi / 128 = r := by rw [hy, hX]; ring
  have hsy : Real.sin y = Real.sin (Real.pi * val a) := by rw [hy, Real.sin_sub_int_mul_two_pi]
  have hcy : Real.cos y = Real.cos (Real.pi * val a) := by rw [hy, Real.cos_sub_int_mul_two_pi]
  have hty : Real.tan y = pifR .tan |val x| := by
    show _ = Real.tan (Real.pi * |val x|)
    rw [← hav, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsy, hcy]
  have hk' := Mathri.Tan.tanKerZIn_ok hk (i := i) (K := K) (x := y) hidx frh frl hh hl
    hrh0 (by rw [hyr]; exact hrb) (by rw [hyr]; exact hred) (by rw [hsy]; exact hS)
    (by rw [hcy]; exact hC)
  rw [hty] at hk'
  unfold inTanRest ppRestCRK ppKt
  simp only
  split_ifs with hf
  · rcases hk' with h | h
    · exact absurd (fin_of_test' hf) h
    · exact truncOK_sgn _ hx h1 h
  · rw [hav] at hlo hhi
    exact accZCallTP_eval _ (.cons _ .nil) rfl hx (hlo60 hlo) hhi hne

/-! ## The branches -/

theorem inFG_nan (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64 × Binary64)
    (tiny : Binary64 → Binary64 × Binary64) {x : Binary64} (hx : ¬ Fin64 x) :
    ExecFloat.Binary.isNaN (inFG fn main tiny x).1 = true ∧
      ExecFloat.Binary.isNaN (inFG fn main tiny x).2 = true := by
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; exact hx ((fin_iff_word64 x).2 h)
  have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
    have := toNatBits_lt64 x; omega
  unfold inFG; dsimp only
  rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]
  simp only [hf1, ↓reduceIte]
  exact ⟨by decide, by decide⟩

theorem inFG_tiny (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64 × Binary64)
    (tiny : Binary64 → Binary64 × Binary64) {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) :
    inFG fn main tiny x = tiny x := by
  have hfw := (fin_iff_word64 x).1 hx
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  have hf2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52 := by omega
  unfold inFG; dsimp only
  rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
    show (0x4330000000000000#64).toNat = 1075 * 2 ^ 52 from rfl,
    show (0x3c30000000000000#64).toNat = 963 * 2 ^ 52 from rfl]
  simp only [hf1, hf2, h, ↓reduceIte]

theorem inFG_main (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64 × Binary64)
    (tiny : Binary64 → Binary64 × Binary64) {x : Binary64} (hx : Fin64 x)
    (h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52) :
    inFG fn main tiny x = main (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (absW x) := by
  have hfw := (fin_iff_word64 x).1 hx
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  have hh : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52 := by omega
  unfold inFG; dsimp only
  rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
    show (0x4330000000000000#64).toNat = 1075 * 2 ^ 52 from rfl,
    show (0x3c30000000000000#64).toNat = 963 * 2 ^ 52 from rfl]
  simp only [hf1, h2, hh, ↓reduceIte]
  rfl

theorem inFG_big (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64 × Binary64)
    (tiny : Binary64 → Binary64 × Binary64) {x : Binary64} (hx : Fin64 x)
    (h : 1075 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    inFG fn main tiny x =
      (ppBig fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)),
       ppBig fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) := by
  have hfw := (fin_iff_word64 x).1 hx
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  have hh : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52 := by omega
  unfold inFG; dsimp only
  rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
    show (0x4330000000000000#64).toNat = 1075 * 2 ^ 52 from rfl]
  simp only [hf1, hh, ↓reduceIte]

/-! ## Below `2^-60` -/

theorem tinyZF_eq {x : Binary64} (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) :
    tinyZF x = ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) := by
  unfold tinyZF
  rw [tinyZCallP_eval _ _ (by rw [F64.word64_toNat]; exact ht), F64.word64_toNat]

private theorem tinyZF_zero {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits (tinyZF x) = ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := t_zero_word hx h0
  rw [tinyZF_eq (by omega), tinyWordZ_zero hw,
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; have := toNatBits_lt64 x; omega)]

/-- At `±0` the ends of `sinpi_in` and `tanpi_in` are both `±0`. -/
private theorem inTiny_zero {fn : PiFn} (hfn : fn ≠ .cos) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    inTiny fn x = (tinyZF x, tinyZF x) ∧
      ExecFloat.Binary.toNatBits (tinyZF x) = ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
  have hz := tinyZF_zero hx h0
  have hm : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tinyZF x)) &&& 0x7fffffffffffffff#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [F64.word64_abs_toNat, hz, show (0 : BitVec 64).toNat = 0 from rfl]
    omega
  refine ⟨?_, hz⟩
  have e : inTiny fn x = endsSF (tinyZF x) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tinyZF x))) := by
    cases fn <;> first | exact absurd rfl hfn | rfl
  rw [e, endsSF_zero_mag _ hm]

private theorem or_sign_mask' (u : BitVec 64) :
    ((u &&& 0x7fffffffffffffff#64) ||| 0x8000000000000000#64) &&& 0x7fffffffffffffff#64 =
      u &&& 0x7fffffffffffffff#64 := by bv_decide

private theorem or_sign_ge' (u : BitVec 64) :
    ¬ ((u &&& 0x7fffffffffffffff#64) ||| 0x8000000000000000#64) < 0x8000000000000000#64 := by
  bv_decide

private theorem cos_lt_one_tiny' {y : ℝ} (h0 : y ≠ 0) (hy : |y| < 1 / 2 ^ 27) : Real.cos y < 1 := by
  have hpi := Real.pi_gt_three
  have h1 := abs_lt.1 hy
  refine lt_of_le_of_ne (Real.cos_le_one y) fun h => h0 ?_
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith only [hpi, h1.1])
    (by linarith only [hpi, h1.2])).1 h

private theorem pix_small {x : Binary64} (hs : |val x| < 1 / 2 ^ 60) : |Real.pi * val x| < 1 / 2 ^ 27 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have := Real.pi_lt_four
  have := abs_nonneg (val x)
  calc Real.pi * |val x| ≤ 4 * |val x| := by gcongr
    _ < 4 * (1 / 2 ^ 60) := by gcongr
    _ ≤ 1 / 2 ^ 27 := by norm_num

set_option maxHeartbeats 1000000 in
/-- **`cospi_in` below `2^-60`**: `[1, 1]` at zero, else `[1⁻, 1]`. -/
private theorem inTiny_cos {x : Binary64} (hx : Fin64 x) (hs : |val x| < 1 / 2 ^ 60) :
    EnclX (inTiny .cos x).1 (inTiny .cos x).2 (pifR .cos (val x)) := by
  show EnclX (endsSF _ _).1 (endsSF _ _).2 (Real.cos (Real.pi * val x))
  obtain ⟨f1, v1⟩ := one_decodes64
  set e := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) |||
    0x8000000000000000#64 with he
  have hem : (e &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [he, or_sign_mask', F64.word64_abs_toNat]
  have hsx := val_word_sign x hx
  by_cases h0 : val x = 0
  · have hz : e &&& 0x7fffffffffffffff#64 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [hem, show (0 : BitVec 64).toNat = 0 from rfl]
      by_contra hc
      exact hsx.2.2.1 hc h0
    rw [endsSF_zero_mag _ hz, h0, mul_zero, Real.cos_zero]
    exact enclX_exact f1 v1
  have hpx : Real.pi * val x ≠ 0 := mul_ne_zero Real.pi_ne_zero h0
  have hlt := pix_small hs
  have hcos := cos_lt_one_tiny' hpx hlt
  have hn : Nearest (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (Real.cos (Real.pi * val x)) :=
    nearest_of_rn (by rw [v1, Mathri.Cos.roundAt_cos_tiny64 hlt])
  refine enclX_ends (endsOK_of_near f1 (by rw [v1]; norm_num) hn
    (by rw [sub_self, abs_zero, v1]; exact abs_pos.2 (by linarith only [hcos])) ⟨fun h => ?_,
      fun _ h => ?_, fun _ _ => by rw [v1]; linarith only [hcos]⟩)
  · exact absurd (by rw [← hem, h]; rfl) (fun h' => h0 (hsx.2.2.2 h'))
  · exact absurd h (by rw [he]; exact or_sign_ge' _)

/-! ## The enclosure -/

set_option maxHeartbeats 1000000 in
/-- **The strict enclosure off the special points**, for a rest that keeps `RestZOK` (and, below
`2^-60`, axiom `Mathri.TMD.pix_in_tmd`). -/
theorem inFG_encl (fn : PiFn) {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hz : RestZOK fn rest)
    {x : Binary64} (hx : Fin64 x) (hns : ¬ pifSpecial fn (val x)) :
    EnclX (inFG fn (inMainG fn rest) (inTiny fn) x).1 (inFG fn (inMainG fn rest) (inTiny fn) x).2
      (pifR fn (val x)) := by
  have hfw := (fin_iff_word64 x).1 hx
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · rw [inFG_tiny fn _ _ hx ht]
    have hs := abs_lt_of_word hx (T := 963) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((963 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 60 by norm_num] at hs
    have odd : ∀ F : ℝ → ℝ, inTiny fn x =
          endsSF (tinyZF x) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tinyZF x))) →
        TruncOK (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64)
          (F (Real.pi * val x)) →
        pifR fn (val x) = F (Real.pi * val x) →
        EnclX (inTiny fn x).1 (inTiny fn x).2 (pifR fn (val x)) := by
      intro F e htr hF
      rw [e, hF, tinyZF_eq ht]
      exact enclX_trunc htr
    cases fn
    · have h0 : val x ≠ 0 := fun h => hns ⟨0, by rw [h]; simp⟩
      exact odd Real.sin rfl (tinyZ_sin hx ht hs h0) rfl
    · exact inTiny_cos hx hs
    · have h0 : val x ≠ 0 := fun h => hns ⟨0, by rw [h]; simp⟩
      exact odd Real.tan rfl (tinyZ_tan hx ht hs h0) rfl
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · have h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, haf, hav, hlo, hhi⟩ := ppFG_main fn (fun _ _ => x) (fun _ => x) hx h1 hm
    rw [inFG_main fn _ _ hx h1 hm]
    have hnsA := pifSpecial_abs hns
    rw [← hav] at hlo hhi hnsA
    by_cases hex : pifExactPt fn (val (absW x))
    · cases fn with
      | tan =>
        obtain ⟨n, hn⟩ := hex
        have ho : n % 2 = 1 := by
          by_contra hc
          exact hnsA ⟨n / 2, by
            have : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
            linarith⟩
        rw [inMain_tan_exact rest _ haf hlo hhi hn]
        obtain ⟨hd, hv⟩ := tanTab_odd ho
        refine enclX_tab .tan hx h1 hd ?_
        rw [hv, ← hav]
        show _ = Real.tan (Real.pi * val (absW x))
        rw [show (n : ℝ) / 4 = val (absW x) by linarith]
      | sin =>
        obtain ⟨n, hn⟩ := hex
        rw [inMain_sc_exact (by decide) rest _ haf hlo hhi hn]
        have hd := ppPos_exact_acc (fun _ t => t) .sin haf hlo hhi hn hnsA
        rw [ppPos_exact (fun _ t => t) .sin haf hlo hhi hn] at hd
        exact enclX_tab .sin hx h1 hd.1 (by rw [hd.2, hav])
      | cos =>
        obtain ⟨n, hn⟩ := hex
        rw [inMain_sc_exact (by decide) rest _ haf hlo hhi hn]
        have hd := ppPos_exact_acc (fun _ t => t) .cos haf hlo hhi hn hnsA
        rw [ppPos_exact (fun _ t => t) .cos haf hlo hhi hn] at hd
        exact enclX_tab .cos hx h1 hd.1 (by rw [hd.2, hav])
    · rw [inMain_rest fn rest _ haf hlo hhi hex]
      rw [hav] at hex
      exact enclX_trunc (hz hx h1 hm hex)
  · rw [inFG_big fn _ _ hx (by omega)]
    obtain ⟨-, hb⟩ := ppFG_big fn (fun _ _ => x) (fun _ => x) hx (by omega)
    obtain ⟨N, hN, -⟩ := big_int hx hb
    cases fn
    · exact absurd ⟨N, hN⟩ hns
    · obtain ⟨hf, hv⟩ := ppBig_cos hx hb
      exact enclX_exact hf hv
    · exact absurd ⟨2 * N, by rw [hN]; push_cast; ring⟩ hns

/-! ## The special points -/

private theorem spec2 {fn : PiFn} {X : ℝ} (h : pifSpecial fn X) : ∃ m : ℤ, 2 * |X| = m := by
  cases fn <;> obtain ⟨n, hn⟩ := h
  · rcases abs_choice X with e | e <;> rw [e]
    · exact ⟨2 * n, by push_cast; linarith⟩
    · exact ⟨-(2 * n), by push_cast; linarith⟩
  · rcases abs_choice X with e | e <;> rw [e]
    · exact ⟨2 * n + 1, by push_cast; linarith⟩
    · exact ⟨-(2 * n + 1), by push_cast; linarith⟩
  · rcases abs_choice X with e | e <;> rw [e]
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩

set_option maxHeartbeats 1000000 in
/-- **At the special points** both ends are the faithful program's word, on the same rest and the
lower end of the path below `2^-60`. -/
theorem in_special (fn : PiFn) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64) {x : Binary64}
    (hx : Fin64 x) (hs : pifSpecial fn (val x)) :
    inFG fn (inMainG fn rest) (inTiny fn) x =
      (ppFG fn (ppMainG fn rest) (fun y => (inTiny fn y).1) x,
        ppFG fn (ppMainG fn rest) (fun y => (inTiny fn y).1) x) := by
  have hfw := (fin_iff_word64 x).1 hx
  obtain ⟨m, hm2⟩ := spec2 hs
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · rw [inFG_tiny fn _ _ hx ht, (ppFG_tiny fn _ _ hx ht).1]
    have hsm := (ppFG_tiny fn (ppMainG fn rest) (fun y => (inTiny fn y).1) hx ht).2
    have h0 : val x = 0 := by
      have hm : m = 0 := by
        have h2 : |(m : ℝ)| < 1 := by
          rw [← hm2, abs_mul, abs_abs, abs_two]
          have : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
          linarith
        have : |m| < 1 := by exact_mod_cast h2
        rw [abs_lt] at this; omega
      rw [hm] at hm2
      have : |val x| = 0 := by push_cast at hm2; linarith
      exact abs_eq_zero.1 this
    cases fn
    · rw [(inTiny_zero (by decide) hx h0).1]
    · obtain ⟨n, hn⟩ := hs
      rw [h0] at hn
      have h3 : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      have : 2 * n + 1 = 0 := by exact_mod_cast h3
      omega
    · rw [(inTiny_zero (by decide) hx h0).1]
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · have h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨eG, haf, hav, hlo, hhi⟩ :=
      ppFG_main fn (ppMainG fn rest) (fun y => (inTiny fn y).1) hx h1 hm
    rw [inFG_main fn _ _ hx h1 hm, eG]
    rw [← hav] at hlo hhi hm2
    rw [ppMainG_exact fn rest _ haf hlo hhi hm2]
    cases fn
    · rw [inMain_sc_exact (by decide) rest _ haf hlo hhi hm2]
    · rw [inMain_sc_exact (by decide) rest _ haf hlo hhi hm2]
    · rw [inMain_tan_exact rest _ haf hlo hhi (n := 2 * m) (by push_cast; linarith), tanTab_even]
  · rw [inFG_big fn _ _ hx (by omega), (ppFG_big fn _ _ hx (by omega)).1]

/-! ## The promise -/

/-- **The binary64 interval versions** of `sinpi`, `cospi` and `tanpi`, for a rest that keeps
`RestZOK` (axiom `Mathri.TMD.pix_in_tmd` below `2^-60`). -/
theorem inFnG_spec (fn : PiFn) {restIR : Exp RestCtx .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : RestIROK restIR rest)
    (hz : RestZOK fn rest) (name : String) : PiSpec64In fn (inFnG fn restIR name).run := by
  have e : (inFnG fn restIR name).run = inFG fn (inMainG fn rest) (inTiny fn) :=
    funext (inIRG_run fn hr name)
  rw [e]
  have htz : ∀ {f : PiFn}, f ≠ .cos → ∀ x : Binary64, Fin64 x → val x = 0 →
      ExecFloat.Binary.toNatBits (inTiny f x).1 = ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
    intro f hf x hx h0
    obtain ⟨e1, e2⟩ := inTiny_zero hf hx h0
    rw [e1]; exact e2
  cases fn
  · show SinPiSpec64In _
    refine ⟨fun x hx hn => inFG_encl .sin hz hx (fun ⟨n, h⟩ => hn n h), fun x hx n hN => ?_,
      fun x hx => inFG_nan _ _ _ hx⟩
    rw [in_special .sin rest hx ⟨n, hN⟩]
    exact ⟨ppFG_sin_int rest _ (htz (by decide)) hx hN, ppFG_sin_int rest _ (htz (by decide)) hx hN⟩
  · show CosPiSpec64In _
    refine ⟨fun x hx hn => inFG_encl .cos hz hx (fun ⟨n, h⟩ => hn n h), fun x hx n hN => ?_,
      fun x hx => inFG_nan _ _ _ hx⟩
    rw [in_special .cos rest hx ⟨n, hN⟩]
    exact ⟨ppFG_cos_half rest _ hx hN, ppFG_cos_half rest _ hx hN⟩
  · show TanPiSpec64In _
    refine ⟨fun x hx hn => inFG_encl .tan hz hx (fun ⟨n, h⟩ => hn n h), fun x hx n hN => ?_,
      fun x hx n hN => ?_, fun x hx => inFG_nan _ _ _ hx⟩
    · rw [in_special .tan rest hx ⟨2 * n, by rw [hN]; push_cast; ring⟩]
      exact ⟨ppFG_tan_int rest _ (htz (by decide)) hx hN, ppFG_tan_int rest _ (htz (by decide)) hx hN⟩
    · rw [in_special .tan rest hx ⟨2 * n + 1, by rw [hN]; push_cast; ring⟩]
      exact ⟨ppFG_tan_half rest _ hx hN, ppFG_tan_half rest _ hx hN⟩

/-- **`sinpi_in` and `cospi_in`** (axioms `Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd`,
`pix_in_tmd`), on a table whose `sin_in` kernel keeps its promise. -/
theorem inFn_spec {ws : List (BitVec 64)} (hk : C64KerZOK (c64FKerZ ws)) (cos : Bool) (name : String) :
    PiSpec64In (ppFnOf cos) (inFn ws cos name).run :=
  inFnG_spec _ (inRestIR_ok ws cos) (inRest_ok hk cos) name

/-- **`tanpi_in`** (axioms `Mathri.TMD.tanpi_in_tmd`, `pix_in_tmd`), on a table whose fast kernel
keeps its promise. -/
theorem inTanFn_spec {ws : List (BitVec 64)} (hk : C64KerPOK (c64FKP ws)) (name : String) :
    PiSpec64In .tan (inTanFn ws name).run :=
  inFnG_spec _ (inTanRestIR_ok ws) (inTanRest_ok hk) name

/-- **`sinpi_in` and `cospi_in` without FMA**: the accurate path alone. -/
theorem inNfFn_spec (cos : Bool) (name : String) : PiSpec64In (ppFnOf cos) (inNfFn cos name).run :=
  inFnG_spec _ (inRestAccIR_ok cos) (restAccZ_ok cos) name

/-- **`tanpi_in` without FMA**: the accurate path alone. -/
theorem inTanNfFn_spec (name : String) : PiSpec64In .tan (inTanNfFn name).run :=
  inFnG_spec _ inTanRestAccIR_ok restAccZT_ok name

end Mathri.Pi
