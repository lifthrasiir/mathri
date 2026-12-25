/-
The shell of the scalar `sinf` and `cosf` at the `pN` tiers, around a kernel on the rows of `mathri_sinf_cr`
(`Mathri.Sin.F32.CR.Row`), for `2^-12 ≤ |x| < 2^20`:

    k0, r = the reduction in binary64 (`Mathri.Sin.Row.RedOK`: `r20` with FMA, `r20N` without)
    y = (float)ker(bits(k0) mod 128, r)

and another whole program `g` elsewhere, by a call that is not cold: the tiny inputs return sooner there. `RowKerOK` is what it asks of a kernel;
`rwFn_sin` and `rwFn_cos` are the promises.
-/
module

public import Mathri.IR
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec
public import Mathri.Sin.F32.Red20
public import Mathri.Sin.F32.NoFma.Red20
public import Mathri.Sin.F32.CR.RowFn
import Mathri.Sin.F32.P0.Row
import Mathri.F32.EFT
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.Real.PiBounds
import Mathri.Sin.F32.CR.RowKernel
import Mathri.Tan.F32.Lower

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program (`c`: the cosine) -/

/-- `1.5·2^46`, plus `1/2` for the cosine. -/
def rwC (c : Bool) : Nat := if c then 0x42d8000000000020 else 0x42d8000000000000

/-- The first entry of the row, `8j`. -/
def rwI (red : Nat → Binary32 → Binary64 × Binary64) (c : Bool) (x : Binary32) :
    BitVec 32 :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (red (rwC c) x).1)).setWidth 32 &&& 127#32) <<< 3

/-- The word of `|x|`. -/
def rwW (x : Binary32) : BitVec 32 :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32

/-- The fast path. -/
def rwY (red : Nat → Binary32 → Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64) (c : Bool) (x : Binary32) : Binary32 :=
  rndF (ker (rwI red c x) (red (rwC c) x).2)

/-- `2^-12`, or 0 where the fast path takes the tiny inputs too (`z`, for the cosine). -/
def rwLo (z : Bool) : BitVec 32 := if z then 0#32 else 0x39800000#32

/-- `|x| < 2^20`, and `2^-12 ≤ |x|` without `z`, on the word. -/
def rwIn (z : Bool) (x : Binary32) : Prop := (rwW x - rwLo z).toNat < (0x49800000#32 - rwLo z).toNat

instance (z : Bool) (x : Binary32) : Decidable (rwIn z x) := by unfold rwIn; infer_instance

/-- The whole function in round-to-nearest, with `g` out of that range. -/
def rwFn (red : Nat → Binary32 → Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64) (c z : Bool) (g : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  if rwIn z x then rwY red ker c x else g x

/-- `r20` as a program, in the context `[xd, x]` (`xd` the binary64 of `x`), adding `[r, k0]`. -/
def r20IR {t : Ty} (w : Nat) (body : Exp [.f64, .f64, .f64, .f32] t) : Exp [.f64, .f32] t :=
  .note (.rem "x/pi (+ 1/2 for cos) = (k0 - C) + r, k0 - C in steps of 1/64.") <|
  .let_ "k0" (.fma64 (v# 0) (.f64 0x3fd45f306dc9c883) (.f64 w))
  (.let_ "r" (.fma64 (v# 1) (.f64 0xbc76b01ec5417056)
    (.fma64 (v# 1) (.f64 0x3fd45f306dc9c883) (.sub64 (.f64 w) (v# 0)))) body)

/-- `r20N` as a program, in the same context. -/
def r20NIR {t : Ty} (w : Nat) (body : Exp [.f64, .f64, .f64, .f32] t) : Exp [.f64, .f32] t :=
  .note (.rem "The same without FMA: 1/pi in three parts, the first two short enough for exact products.") <|
  .let_ "k0" (.add64 (.mul64 (v# 0) (.f64 0x3fd45f306dc9c883)) (.f64 w))
  (.let_ "r" (.add64 (.add64 (.add64 (.mul64 (v# 1) (.f64 0x3fd45f306e000000)) (.sub64 (.f64 w) (v# 0)))
    (.mul64 (v# 1) (.f64 0xbdeb1bbead000000))) (.mul64 (v# 1) (.f64 0xbc080f62a0b82b2d))) body)

/-- The program in round-to-nearest, on a kernel with the row's first entry at variable 0 and `r` at 1;
`nf`: without FMA. -/
def rwIR (nf : Bool) (kerIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) (c z : Bool) (g : Fn1)
    (name : String) : Exp [.f32] .f32 :=
  .ite (.expect (.ult (if z then .and (.bits (v# 0)) (.word 0x7fffffff#32)
      else .isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (rwLo z)))
      (.word (0x49800000#32 - rwLo z))) true)
    (.let_ "xd" (.ext (v# 0))
      ((if nf then r20NIR (rwC c) else r20IR (rwC c))
        (.note (.rem "The kernel on row k0 mod 128, eight words each.") <|
         .let_ "i8" (.shl (.and (.trunc (.bits64 (v# 1))) (.word 127#32)) 3)
          (.rnd kerIR))))
    (.call (ps := [.f32]) name .dontCare g.body (.tcons (v# 0) .tnil) (params := ["x"]))

/-- The reduction of `rwIR`. -/
def rwRed (nf : Bool) : Nat → Binary32 → Binary64 × Binary64 := if nf then r20N else r20

theorem rwRed_ok (nf : Bool) : RedOK (rwRed nf) := by
  cases nf
  exacts [r20_ok, r20N_ok]

/-- A kernel's term against its model. -/
def RowKerIR (kerIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64)
    (ker : BitVec 32 → Binary64 → Binary64) : Prop :=
  ∀ {Γ : List Ty} (pool : Nat → Binary32) (i : BitVec 32) (r : Binary64) (ρ : Env Γ),
    kerIR.evalP pool (.cons i (.cons r ρ)) = ker i r

theorem rwIR_eval {kerIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64} (hk : RowKerIR kerIR ker) (nf c z : Bool) (g : Fn1) (name : String)
    (x : Binary32) : (rwIR nf kerIR c z g name).eval (.cons x .nil) =
      rwFn (rwRed nf) ker c z g.run x := by
  unfold Exp.eval rwIR rwFn rwIn
  cases nf <;> cases z <;>
    simp only [r20IR, r20NIR, Exp.evalP, Env.get, hk _ _ _ _, decide_eq_true_eq, Bool.false_eq_true,
      ite_false, ite_true, rwLo, BitVec.sub_zero] <;> rfl

/-! ## The value -/

private theorem rwW_toNat (x : Binary32) : (rwW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  rw [rwW, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x),
    show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem rwW_lo {x : Binary32} (hx : F32.Fin32 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 → |F32.val x| < 1 / 4096) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 → 1 / 4096 ≤ |F32.val x|) := by
  have a := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have e1 : F32.wordAbs32 0x39800000 = 1 / 4096 := by norm_num [F32.wordAbs32]
  rw [e1] at a
  refine ⟨a.1, fun h => ?_⟩
  rcases (not_lt.1 h).lt_or_eq with h | h
  · exact (a.2.2 h).le
  · exact (a.2.1 h.symm).ge

private theorem rwW_in {z : Bool} {x : Binary32} (h : rwIn z x) :
    F32.Fin32 x ∧ (z = false → 1 / 4096 ≤ |F32.val x|) ∧ |F32.val x| < 1048576 := by
  have h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x49800000 ∧
      (z = false → 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    unfold rwIn rwLo at h
    cases z
    · have h : (rwW x - 0x39800000#32).toNat < (0x10000000#32).toNat := h
      rw [BitVec.toNat_sub, rwW_toNat, show (0x39800000#32).toNat = 0x39800000 from rfl,
        show (0x10000000#32).toNat = 0x10000000 from rfl] at h
      omega
    · have h : (rwW x - 0#32).toNat < (0x49800000#32).toNat := h
      rw [BitVec.sub_zero, rwW_toNat, show (0x49800000#32).toNat = 0x49800000 from rfl] at h
      exact ⟨h, fun h => absurd h (by decide)⟩
  have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
  have b := F32.word_cmp32 hx (c := 0x49800000) (by norm_num)
  have e2 : F32.wordAbs32 0x49800000 = 1048576 := by norm_num [F32.wordAbs32]
  rw [e2] at b
  exact ⟨hx, fun hz => (rwW_lo hx).2 (not_lt.2 (h'.2 hz)), b.1 h'.1⟩

private theorem rwC_dec (c : Bool) : Fin64 (ExecFloat.Binary.ofNatBits (rwC c) : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits (rwC c) : Binary64) =
      ((6755399441055744 + if c then 32 else 0 : ℤ) : ℝ) / 64 := by
  cases c
  · obtain ⟨a, b⟩ := of_decodes (w := 0x42d8000000000000) (q := 105553116266496) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := of_decodes (w := 0x42d8000000000020) (q := 211106232532993 / 2) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩

/-- **What the shell asks of a kernel**: for the function `V = sin(π(j/64 + ρ))` and `R` close to `ρ`, the
rounded value within `2^p` ulp. -/
def RowKerOK (ker : BitVec 32 → Binary64 → Binary64) (p : ℕ) : Prop :=
  ∀ {i : BitVec 32} {j : ℕ} {R : Binary64} {ρ V : ℝ}, j < 128 → i.toNat = 8 * j → Fin64 R →
    |val R| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 → |ρ| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 →
    Real.sin (Real.pi * (j / 64 + ρ)) = V →
    |Real.sin (Real.pi * (j / 64 + val R)) - V| ≤ 1 / 2 ^ 35 * |V| → 1 / 2 ^ 32 ≤ |V| → |V| ≤ 1 →
    F32.Fin32 (rndF (ker i R)) ∧ |F32.val (rndF (ker i R)) - V| ≤ 2 ^ (p : ℤ) * F32.ulp V

theorem RowKerOK.mono {ker : BitVec 32 → Binary64 → Binary64} {p q : ℕ} (h : RowKerOK ker p) (hq : p ≤ q) :
    RowKerOK ker q := by
  intro i j R ρ V h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨a, b⟩ := h h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨a, b.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hq)) ?_)⟩
  exact (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (-24 : ℤ)) (abs_nonneg _)).trans (F32.ulp_ge V)

/-- `π|ρ|` against the result. -/
theorem rho_le {j : ℕ} (hj : j < 128) {ρ V : ℝ} (hφ : |Real.pi * ρ| ≤ 0.02599)
    (hV : Real.sin (Real.pi * (j / 64 + ρ)) = V) : |Real.pi * ρ| ≤ 60 * |V| := by
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * (j / 64))
  have hS0 : Real.sin (Real.pi * (j / 64)) = 0 ∨ 0.04906 ≤ |Real.sin (Real.pi * (j / 64))| := by
    rcases sin_rows hj with ⟨-, -, a⟩ | ⟨a, -⟩ | a
    exacts [.inl a, .inr a, .inr (by linarith only [a])]
  have q2 := parts_le15 hsq hS0 hφ
  rw [← Real.sin_add, ← mul_add, hV] at q2
  rcases hS0 with a | a
  · have hC1 : |Real.cos (Real.pi * (j / 64))| = 1 := by
      rw [a] at hsq; rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith only [hsq]
    have := q2.2
    rw [abs_mul, hC1, one_mul] at this
    linarith only [this, abs_nonneg V]
  · linarith only [q2.1, a, hφ]

/-- **The fast path**, where the result is not tiny. -/
theorem rwY_spec {red : Nat → Binary32 → Binary64 × Binary64} (hd : RedOK red)
    {ker : BitVec 32 → Binary64 → Binary64} {p : ℕ} (hk : RowKerOK ker p) {c z : Bool}
    {x : Binary32} (h : rwIn z x)
    (hl : 1 / 2 ^ 32 ≤ |scR c (F32.val x)|) :
    F32.Fin32 (rwY red ker c x) ∧
      |F32.val (rwY red ker c x) - scR c (F32.val x)| ≤ 2 ^ (p : ℤ) * F32.ulp (scR c (F32.val x)) := by
  obtain ⟨hx, -, hhi⟩ := rwW_in h
  obtain ⟨hC, vC⟩ := rwC_dec c
  obtain ⟨K, hw, hR, hρ, hRρ⟩   := hd hC vC (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) hx hhi
  set X := F32.val x
  set ρ := X / Real.pi - K / 64 with hρd
  set j := ExecFloat.Binary.toNatBits ((red (rwC c) x).1) % 128 with hj
  have hp := Real.pi_pos
  have hj128 : j < 128 := Nat.mod_lt _ (by norm_num)
  have hi : (rwI red c x).toNat = 8 * j := by
    have hw64 := toNatBits_lt64 ((red (rwC c) x).1)
    rw [rwI, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw64, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftLeft_eq]
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + (if c then 32 else 0) - 128 * t :=
    ⟨(K + (if c then 32 else 0)) / 128, by
      rw [hj]; push_cast; rw [hw]; cases c <;> simp <;> omega⟩
  have hV : Real.sin (Real.pi * (j / 64 + ρ)) = scR c X := by
    have hjr : (j : ℝ) = K + (if c then 32 else 0 : ℤ) - 128 * t := by exact_mod_cast ht
    have e : Real.pi * (j / 64 + ρ) =
        X + (if c then Real.pi / 2 else 0) - t * (2 * Real.pi) := by
      rw [hjr, hρd]
      cases c <;> norm_num <;> field_simp <;> ring
    rw [e, Real.sin_sub_int_mul_two_pi, scR]
    cases c
    · simp
    · simp [Real.sin_add_pi_div_two]
  have hLip := Real.abs_sin_sub_sin_le (Real.pi * (j / 64 + val (red (rwC c) x).2))
    (Real.pi * (j / 64 + ρ))
  rw [hV, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos hp] at hLip
  have hρ' : |ρ| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := hρ.trans (by norm_num)
  have hRb : |val (red (rwC c) x).2| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub (val (red (rwC c) x).2) ρ
    linarith only [a, hRρ, hρ, hhi]
  have h1 : |scR c X| ≤ 1 := by
    cases c
    exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
  refine hk hj128 hi hR hRb hρ' hV ?_ hl h1
  have a := rho_le hj128 ((phi_le hρ').trans (by norm_num)) hV
  rw [abs_mul, abs_of_pos hp] at a
  have b := mul_le_mul_of_nonneg_left hRρ hp.le
  have d := mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : 0 ≤ |X| / 2 ^ 100)
  linarith only [hLip, a, b, d, hl, hhi]

/-! ## The promises -/

private theorem rw_lower {z : Bool} {x : Binary32} (h : rwIn z x) :
    (z = false → 1 / 2 ^ 32 ≤ |Real.sin (F32.val x)|) ∧ 1 / 2 ^ 32 ≤ |Real.cos (F32.val x)| := by
  obtain ⟨hx, h1, h2⟩ := rwW_in h
  have key : 1 / 4096 ≤ |F32.val x| →
      1 / 2 ^ 32 ≤ |Real.sin (F32.val x)| ∧ 1 / 2 ^ 32 ≤ |Real.cos (F32.val x)| := fun h1 => by
    have := Mathri.Tan.f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact h1)
      (h2.trans_le (by norm_num))
    exact ⟨this.1, this.2.1⟩
  refine ⟨fun hz => (key (h1 hz)).1, ?_⟩
  by_cases h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · have a := (rwW_lo hx).1 h'
    have b := Real.one_sub_sq_div_two_le_cos (x := F32.val x)
    have d : F32.val x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by linarith only [a])
    exact le_trans (by linarith only [b, d]) (le_abs_self _)
  · exact (key ((rwW_lo hx).2 h')).2

private theorem ulp_mono {p q : ℕ} (hq : q ≤ p) (y V : ℝ) (h : |y - V| ≤ 2 ^ (q : ℤ) * F32.ulp V) :
    |y - V| ≤ 2 ^ (p : ℤ) * F32.ulp V :=
  h.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hq))
    ((mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (-24 : ℤ)) (abs_nonneg _)).trans (F32.ulp_ge V)))

/-- **`sinf`**, over another program within `2^p` ulp. -/
theorem rwFn_sin {red : Nat → Binary32 → Binary64 × Binary64} (hd : RedOK red)
    {ker : BitVec 32 → Binary64 → Binary64} {p q : ℕ} (hk : RowKerOK ker p)
    {g : Binary32 → Binary32} (hg : SinSpecFull g q) (hq : q ≤ p) : SinSpecFull (rwFn red ker false false g) p := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold rwFn <;> split_ifs with h
  · exact rwY_spec hd (c := false) hk h ((rw_lower h).1 rfl)
  · exact ⟨(hg.1 x hx).1, ulp_mono hq _ _ (hg.1 x hx).2⟩
  · exact absurd (rwW_in h).1 hx
  · exact hg.2.1 x hx
  · have := (rwW_in h).2.1 rfl; rw [h0, abs_zero] at this; norm_num at this
  · exact hg.2.2 x hx h0

/-- **`cosf`**, over another program within `2^p` ulp. -/
theorem rwFn_cos {red : Nat → Binary32 → Binary64 × Binary64} (hd : RedOK red)
    {ker : BitVec 32 → Binary64 → Binary64} {p q : ℕ} (hk : RowKerOK ker p) (z : Bool)
    {g : Binary32 → Binary32} (hg : Mathri.Cos.CosSpecFull g q) (hq : q ≤ p) :
    Mathri.Cos.CosSpecFull (rwFn red ker true z g) p := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> unfold rwFn <;> split_ifs with h
  · exact rwY_spec hd (c := true) hk h (rw_lower h).2
  · exact ⟨(hg.1 x hx).1, ulp_mono hq _ _ (hg.1 x hx).2⟩
  · exact absurd (rwW_in h).1 hx
  · exact hg.2 x hx

end Mathri.Sin.Row
