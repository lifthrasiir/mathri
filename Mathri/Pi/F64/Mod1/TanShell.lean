/-
The table-free binary64 `tanpi` around a kernel on `t`, `|t| ≤ 1/4`, and the word of the shifted sum
`kf`, whose two low bits are those of `K`, the integer nearest to `2x`:

    2^-60 ≤ |x| < 2^43:  kf = x + 1.5·2^51;  t = x - (kf - 1.5·2^51) = x - K/2
      t ≠ 0:  k(t, kf) ≈ tan(πt) for even K, -1/tan(πt) for odd K          (`TanKer`)
      t = 0:  x = K/2, a zero (K even) or an infinity (K odd), with the signs of IEEE 754
    otherwise: another program for every argument (`Mathri.Pi.F64.Mod1.Far`), called, by all lanes at once.

The kernels divide two values, `n ≈ λ·sin(πt)` and `d ≈ λ·cos(πt)`: `n/d` or `-d/n` (`quot_ok`).
-/
module

public import Mathri.Pi.F64.Mod1.Ker
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.SignBit
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Pi.Mod1D

open Mathri.IR Mathri.F64 Mathri.Pi Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- What `tan(π(t + K/2))` is, from `V = tan(πt)`. -/
noncomputable def tanV (K : ℤ) (V : ℝ) : ℝ := if K % 2 = 1 then -1 / V else V

/-- The kernel within `ε`. -/
def TanKer (k : Binary64 → Binary64 → Binary64) (ε : ℝ) : Prop :=
  ∀ {t kf : Binary64} {K : ℤ}, Fin64 t → |val t| ≤ 1 / 4 → (2 : ℝ) ^ (-150 : ℤ) ≤ |val t| →
    (ExecFloat.Binary.toNatBits kf : ℤ) % 4 = K % 4 →
    Fin64 (k t kf) ∧ |val (k t kf) - tanV K (Real.tan (Real.pi * val t))| ≤
      ε * |tanV K (Real.tan (Real.pi * val t))|

/-- The second bit of `kf`'s word. -/
def bit1 (kf : Binary64) : BitVec 64 := (bits64 kf >>> 1) &&& 1#64

/-- `tanpi` at `x = K/2`. -/
def exactT (ux : BitVec 64) (kf : Binary64) : Binary64 :=
  if bits64 kf &&& 1#64 = 0#64 then
    ExecFloat.Binary.ofNatBits (((ux >>> 63) + bit1 kf) <<< 63).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64 + (bit1 kf <<< 63)).toNat

/-- `tanpi` around the kernel `k`, off the range test, in the context `[ax, ux, x]`; the kernel's is
`[t, kf, ax, ux, x]`. -/
def tanMainIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64) :
    Exp (.u64 :: .u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Reduction: x = K/2 + t, exactly, with |t| <= 1/4; K is in the low bits of kf.") <|
  .let_ "kf" (.add64 (v# 2) (.f64 (wShift true))) <|
  .let_ "t" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 (wShift true)))) <|
  .let_ "y" k <|
  .note (.rem "\nt = 0: a zero at an integer, a pole at a half-integer, with the signs of IEEE 754.") <|
    .ite (.expect (.ult (.word 0#64) (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))) true)
    (v# 0)
    (.ite (.eq (.and (.bits64 (v# 2)) (.word 1#64)) (.word 0#64))
      (.ofBits64 (.shl (.iadd (.shr (v# 4) 63) (.and (.shr (.bits64 (v# 2)) 1) (.word 1#64))) 63))
      (.flag .divByZero (.f64 0)
        (.ofBits64 (.iadd (.word 0x7ff0000000000000#64)
          (.shl (.and (.shr (.bits64 (v# 2)) 1) (.word 1#64)) 63)))))

/-- What `tanMainIR` computes; `ux` has the sign of a zero. -/
def tanMainU (k : Binary64 → Binary64 → Binary64) (ux : BitVec 64) (x : Binary64) : Binary64 :=
  let kf := x + f64w (wShift true)
  let t := x - (kf - f64w (wShift true))
  if (0#64).toNat < (bits64 t &&& 0x7fffffffffffffff#64).toNat then k t kf
  else exactT ux kf
def tanMainF (k : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 := tanMainU k (bits64 x) x

theorem tanMainU_eval {Γ : List Ty} {e : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64}
    {k : Binary64 → Binary64 → Binary64} (hk : KerIR e k) (ax ux : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (tanMainIR e).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x ρ))) =
      tanMainU k ux x := by
  unfold tanMainIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hk]; rfl

theorem tanMainIR_eval {e : Exp [.f64, .f64, .u64, .u64, .f64] .f64} {k : Binary64 → Binary64 → Binary64}
    (hk : KerIR e k) (ax : BitVec 64) (x : Binary64) :
    (tanMainIR e).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons (bits64 x) (.cons x .nil))) =
      tanMainF k x := tanMainU_eval hk ax _ x .nil

/-- `tanpi` around the kernel `k`, in the context `[t, kf, ax, ux, x]`. -/
def tanIR (k : Exp [.f64, .f64, .u64, .u64, .f64] .f64) (slowName : String) (slow : Exp [.f64] .f64) :
    Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "2^-60 <= |x| < 2^43; all other arguments take the slow path.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi)) true)
    (tanMainIR k)
    (.call (ps := [.f64]) (params := ["x"]) slowName .dontCare slow (.tcons (v# 2) .tnil))

private theorem tanIR_run {e : Exp [.f64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64} (hk : KerIR e k) (name slowName : String) (slow : Fn1D)
    (x : Binary64) : (Fn1D.mk name (tanIR e slowName slow.body)).run x =
      if ((bits64 x &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat then
        tanMainF k x
      else slow.run x := by
  unfold Fn1D.run Exp.eval tanIR tanMainIR
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  rw [hk]; rfl

/-! ## The exact points -/

private theorem exactT_spec {ux : BitVec 64} {kf : Binary64} {K : ℤ}
    (hw : (ExecFloat.Binary.toNatBits kf : ℤ) % 4 = K % 4) :
    (∀ n : ℤ, K = 2 * n → ExecFloat.Binary.toNatBits (exactT ux kf) =
      (ux.toNat / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
    (∀ n : ℤ, K = 2 * n + 1 → ExecFloat.Binary.toNatBits (exactT ux kf) =
      0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) := by
  have hx := ux.isLt
  have hk := toNatBits_lt64 kf
  have hb : (bits64 kf).toNat = ExecFloat.Binary.toNatBits kf := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have h0 : (bits64 kf &&& 1#64).toNat = ExecFloat.Binary.toNatBits kf % 2 := by
    rw [BitVec.toNat_and, hb, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h1 : (bit1 kf).toNat = ExecFloat.Binary.toNatBits kf / 2 % 2 := by
    unfold bit1
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow,
      show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hux : (ux >>> 63).toNat = ux.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have habs : ∀ n : ℤ, ((n.natAbs % 2 : ℕ) : ℤ) = n % 2 := by
    intro n; rcases Int.natAbs_eq n with h | h <;> omega
  constructor
  · intro n hn
    have hn2 := habs n
    have he : bits64 kf &&& 1#64 = 0#64 := by
      rw [← BitVec.toNat_inj, h0, show (0#64).toNat = 0 from rfl]; omega
    unfold exactT
    rw [ite_eq_left he, BitVec.toNat_shiftLeft, BitVec.toNat_add, hux, h1, Nat.shiftLeft_eq,
      toNatBits_ofNatBits64 _ (Nat.mod_lt _ (by norm_num))]
    omega
  · intro n hn
    have hn2 := habs n
    have he : ¬ bits64 kf &&& 1#64 = 0#64 := by
      rw [← BitVec.toNat_inj, h0, show (0#64).toNat = 0 from rfl]; omega
    unfold exactT
    rw [ite_eq_right he, BitVec.toNat_add, BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq,
      show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl,
      toNatBits_ofNatBits64 _ (Nat.mod_lt _ (by norm_num))]
    omega

/-! ## Correctness -/

/-- `tan(π(r + K/2))`. -/
theorem tan_shift (K : ℤ) (r : ℝ) :
    Real.tan (Real.pi * (r + K * (1 / 2))) = tanV K (Real.tan (Real.pi * r)) := by
  unfold tanV
  split_ifs with h
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, K = 2 * m + 1 := ⟨K / 2, by omega⟩
    rw [hm, show Real.pi * (r + ((2 * m + 1 : ℤ) : ℝ) * (1 / 2)) = (Real.pi * r + Real.pi / 2) + m * Real.pi by
      push_cast; ring, Real.tan_add_int_mul_pi, Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two, Real.tan_eq_sin_div_cos, neg_div, one_div_div, div_neg]
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, K = 2 * m := ⟨K / 2, by omega⟩
    rw [hm, show Real.pi * (r + ((2 * m : ℤ) : ℝ) * (1 / 2)) = Real.pi * r + m * Real.pi by
      push_cast; ring, Real.tan_add_int_mul_pi]

/-- **`tanpi`** around a kernel, off the range test. -/
theorem tanMainU_spec {k : Binary64 → Binary64 → Binary64} {ε : ℝ} (hk : TanKer k ε) {p : ℤ}
    (hp : ε * 2 ^ 53 ≤ 2 ^ p) {x : Binary64} (hx : Fin64 x) (hd : val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|)
    (hhi : |val x| < 2 ^ 43) (ux : BitVec 64) :
    ((∀ n : ℤ, 2 * val x ≠ n) → Acc64 (some p) (tanMainU k ux x) (Real.tan (Real.pi * val x))) ∧
      (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (tanMainU k ux x) =
        (ux.toNat / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
      ∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (tanMainU k ux x) =
        0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63 := by
  -- at `2x = N`: `t = 0` and `K = N`
  have hex : ∀ N : ℤ, 2 * val x = N → tanMainU k ux x = exactT ux (x + f64w (wShift true)) ∧
      (ExecFloat.Binary.toNatBits (x + f64w (wShift true)) : ℤ) % 4 = N % 4 := by
    intro N hN
    obtain ⟨K, hw, ft, vt, htb, -⟩ := red_exact true hx hd hhi
    simp only [stepE, ↓reduceIte, zpow_neg, zpow_one] at vt htb
    have hKN : N = K := by
      have h1 : |((N - K : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [show (N : ℝ) - K = 2 * (val x - K * 2⁻¹) by rw [← hN]; ring, abs_mul, abs_two]
        norm_num at htb ⊢; linarith only [htb]
      have h2 : |N - K| < 1 := by rw [← Int.cast_abs] at h1; exact_mod_cast h1
      have := Int.abs_lt_one_iff.1 h2; omega
    refine ⟨?_, hKN ▸ hw⟩
    unfold tanMainU; dsimp only
    rw [ite_eq_right (by rw [mag_pos_iff ft, vt, ← hKN, ← hN]; ring_nf; simp)]
  refine ⟨fun hn2 => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨K, hw, ft, vt, htb, ht0⟩ := red_exact true hx hd hhi
    simp only [stepE, ↓reduceIte] at vt htb ht0
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at vt htb ht0
    have hne : val x - K * (1 / 2) ≠ 0 := fun h => hn2 K (by linarith only [h])
    unfold tanMainU; dsimp only
    rw [ite_eq_left ((mag_pos_iff ft).2 (by rw [vt]; exact hne))]
    obtain ⟨fy, hy⟩ := hk ft (by rw [vt]; exact htb.trans (by norm_num)) (vt ▸ ht0.resolve_left hne) hw
    have hv : Real.tan (Real.pi * val x) = tanV K (Real.tan (Real.pi * (val x - K * (1 / 2)))) := by
      rw [← tan_shift, sub_add_cancel]
    rw [vt, ← hv] at hy
    exact acc_rel fy hy hp
  · obtain ⟨e1, e2⟩ := hex (2 * n) (by rw [hn]; push_cast; ring)
    rw [e1]; exact (exactT_spec e2).1 n rfl
  · obtain ⟨e1, e2⟩ := hex (2 * n + 1) (by rw [hn]; push_cast; ring)
    rw [e1]; exact (exactT_spec e2).2 n rfl

theorem tanMain_spec {k : Binary64 → Binary64 → Binary64} {ε : ℝ} (hk : TanKer k ε) {p : ℤ}
    (hp : ε * 2 ^ 53 ≤ 2 ^ p) {x : Binary64} (hx : Fin64 x) (hd : val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|)
    (hhi : |val x| < 2 ^ 43) :
    ((∀ n : ℤ, 2 * val x ≠ n) → Acc64 (some p) (tanMainF k x) (Real.tan (Real.pi * val x))) ∧
      (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (tanMainF k x) =
        (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
      ∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (tanMainF k x) =
        0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63 := by
  have h := tanMainU_spec hk hp hx hd hhi (bits64 x)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)] at h

/-- **`tanpi`** around a kernel. -/
theorem tanIR_spec {e : Exp [.f64, .f64, .u64, .u64, .f64] .f64} {k : Binary64 → Binary64 → Binary64}
    (he : KerIR e k) {ε : ℝ} (hk : TanKer k ε) {p : ℤ} (hp : ε * 2 ^ 53 ≤ 2 ^ p) (slow : Fn1D)
    (hslow : PiSpec64 .tan slow.run (some p)) (name slowName : String) :
    PiSpec64 .tan (Fn1D.mk name (tanIR e slowName slow.body)).run (some p) := by
  have hrun := tanIR_run he name slowName slow
  have main := fun (x : Binary64) (hx : Fin64 x)
      (hf : ((bits64 x &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat) =>
    tanMain_spec hk hp hx (red_dom ((ax_fast_iff hx).1 hf).1) ((ax_fast_iff hx).1 hf).2
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
  · rw [hrun x]; split_ifs with hf
    exacts [(main x hx hf).1 hn, hslow.1 x hx hn]
  · rw [hrun x]; split_ifs with hf
    exacts [(main x hx hf).2.1 n hn, hslow.2.1 x hx n hn]
  · rw [hrun x]; split_ifs with hf
    exacts [(main x hx hf).2.2 n hn, hslow.2.2.1 x hx n hn]
  · rw [hrun x, ite_eq_right (fast_nan hnf)]; exact hslow.2.2.2 x hnf

/-! ## The quotient -/

/-- `n/d` for even `K`, `-d/n` for odd: the words of `n` and `-d` selected by the parity. -/
def quotF (n d kf : Binary64) : Binary64 :=
  (if bits64 kf &&& 1#64 = 0#64 then n else ExecFloat.Binary.ofNatBits (bits64 d ^^^ 0x8000000000000000#64).toNat) /
    (if bits64 kf &&& 1#64 = 0#64 then d else n)

/-- `quotF` of `n` (variable 1) and `d` (variable 0). -/
def quotIR {Γ : List Ty} (n d kf : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "n/d for even K, -d/n for odd K.") <|
  .div64
    (.ite (.eq (.and (.bits64 kf) (.word 1#64)) (.word 0#64)) n
      (.ofBits64 (.xor (.bits64 d) (.word 0x8000000000000000#64))))
    (.ite (.eq (.and (.bits64 kf) (.word 1#64)) (.word 0#64)) d n)

/-- A quotient of two perturbed reals, `n = N(1 + a)`, `d = D(1 + b)`. -/
private theorem quot_real {n d N D a b e : ℝ} (hN : N ≠ 0) (hD : D ≠ 0) (hn : |n - N| ≤ a * |N|)
    (hd : |d - D| ≤ b * |D|) (hb : b ≤ 1 / 2 ^ 20) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (he : (a + b) * (1 + 1 / 2 ^ 19) ≤ e) : d ≠ 0 ∧ |n / d - N / D| ≤ e * |N / D| := by
  have hDp := abs_pos.2 hD
  have h1 : (1 - b) * |D| ≤ |d| := by
    have := abs_sub_abs_le_abs_sub D d
    rw [abs_sub_comm] at this; linarith only [this, hd]
  have hb1 : (1 - 1 / 2 ^ 20) * |D| ≤ |d| := le_trans (mul_le_mul_of_nonneg_right (by linarith only [hb]) hDp.le) h1
  have hd0 : d ≠ 0 := by
    intro h; rw [h, abs_zero] at hb1
    have : 0 < (1 - 1 / 2 ^ 20 : ℝ) * |D| := mul_pos (by norm_num) hDp
    linarith only [this, hb1]
  refine ⟨hd0, ?_⟩
  have e1 : (n / d - N / D) = ((n - N) - N / D * (d - D)) / d := by field_simp; ring
  rw [e1, abs_div, div_le_iff₀ (abs_pos.2 hd0)]
  have hNN : |N| = |N / D| * |D| := by rw [← abs_mul, div_mul_cancel₀ _ hD]
  have h2 : |n - N - N / D * (d - D)| ≤ (a + b) * (|N / D| * |D|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hd (abs_nonneg (N / D))
    rw [hNN] at hn
    linarith only [hn, this]
  refine h2.trans ?_
  have h0 := abs_nonneg (N / D)
  have h3 : (a + b) ≤ e * (1 - 1 / 2 ^ 20) := by
    have h4 : (1 + 1 / 2 ^ 19) * (1 - 1 / 2 ^ 20 : ℝ) ≥ 1 := by norm_num
    have h5 := mul_le_mul_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 20)
    nlinarith only [h4, h5, ha0, hb0]
  have he0 : 0 ≤ e := le_trans (mul_nonneg (add_nonneg ha0 hb0) (by norm_num)) he
  calc (a + b) * (|N / D| * |D|) ≤ e * (1 - 1 / 2 ^ 20) * (|N / D| * |D|) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = e * |N / D| * ((1 - 1 / 2 ^ 20) * |D|) := by ring
    _ ≤ e * |N / D| * |d| := mul_le_mul_of_nonneg_left hb1 (mul_nonneg he0 h0)

/-- **The quotient**: `n` and `d` within `a` and `b` relative of `V·D` and `D` give `tanV K V` within
`(a + b)(1 + 2^-18) + 2^-53`. -/
theorem quot_ok {n d kf : Binary64} {K : ℤ} {V D a b ε : ℝ} (fn : Fin64 n) (fd : Fin64 d)
    (hw : (ExecFloat.Binary.toNatBits kf : ℤ) % 4 = K % 4)
    (hV0 : (2 : ℝ) ^ (-160 : ℤ) ≤ |V|) (hV1 : |V| ≤ 2) (hD0 : 1 / 2 ≤ |D|) (_hD1 : |D| ≤ 2)
    (hn : |val n - V * D| ≤ a * |V * D|) (hd : |val d - D| ≤ b * |D|) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ 1 / 2 ^ 20) (hb : b ≤ 1 / 2 ^ 20) (hε : (a + b) * (1 + 1 / 2 ^ 18) + 101 / 100 / 2 ^ 53 ≤ ε) :
    Fin64 (quotF n d kf) ∧ |val (quotF n d kf) - tanV K V| ≤ ε * |tanV K V| := by
  have hk := toNatBits_lt64 kf
  have hV : V ≠ 0 := by
    intro h; rw [h, abs_zero] at hV0; exact absurd hV0 (not_le.2 (by positivity))
  have hD : D ≠ 0 := by intro h; rw [h, abs_zero] at hD0; norm_num at hD0
  have h0 : (bits64 kf &&& 1#64).toNat = ExecFloat.Binary.toNatBits kf % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have key : ∀ {p q : Binary64} {W : ℝ}, Fin64 p → Fin64 q → val q ≠ 0 → (2 : ℝ) ^ (-160 : ℤ) ≤ |W| →
      |W| ≤ 2 ^ (160 : ℤ) → |val p / val q - W| ≤ (a + b) * (1 + 1 / 2 ^ 19) * |W| →
      Fin64 (p / q) ∧ |val (p / q) - W| ≤ ε * |W| := by
    intro p q W fp fq hq0 hW0 hW1 h
    have hab : (a + b) * (1 + 1 / 2 ^ 19) ≤ 1 / 2 ^ 18 := by
      have := mul_le_mul_of_nonneg_right (add_le_add ha hb) (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 19)
      refine this.trans ?_; norm_num
    have hW := abs_nonneg W
    have hz : |val p / val q| ≤ (1 + 1 / 2 ^ 18) * |W| := by
      have h1 := abs_le_of_sub h
      have := mul_le_mul_of_nonneg_right hab hW
      linarith only [h1, this]
    have fr : Fin64 (p / q) := div_fin fp fq hq0 (by
      refine hz.trans ?_
      have := mul_le_mul_of_nonneg_left hW1 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 18)
      refine this.trans ?_; norm_num)
    refine ⟨fr, ?_⟩
    have hr := roundAt_err (val p / val q)
    rw [← div_val fq fr, u_val] at hr
    have hη : η ≤ 1 / 2 ^ 70 * |W| := by
      have h1 := mul_le_mul_of_nonneg_left hW0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 70)
      have h2 : η ≤ 1 / 2 ^ 300 := Mod1D.η_tiny
      refine h2.trans (le_trans ?_ h1); norm_num
    have h3 := abs_sub_le (val (p / q)) (val p / val q) W
    have h4 := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have h5 : ((a + b) * (1 + 1 / 2 ^ 19) + (1 / 2 ^ 53 * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 70)) * |W| ≤ ε * |W| := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hε) hW
      have := mul_nonneg (add_nonneg ha0 hb0) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 18 - 1 / 2 ^ 19)
      norm_num at this ⊢; linarith only [this]
    linarith only [h3, hr, h4, h, hη, h5]
  have hVa := abs_pos.2 hV
  unfold quotF tanV
  by_cases hp : K % 2 = 1
  · have he : ¬ bits64 kf &&& 1#64 = 0#64 := by
      rw [← BitVec.toNat_inj, h0, show (0#64).toNat = 0 from rfl]; omega
    simp only [he, hp, ↓reduceIte]
    have ed : (ExecFloat.Binary.ofNatBits (bits64 d).toNat : Binary64) = d := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 d), ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨fm, vm⟩ := val_xor_sign (bits64 d) (by rw [ed]; exact fd)
    rw [ed] at vm
    obtain ⟨n0, hq⟩ := quot_real (n := -val d) (N := -D) (neg_ne_zero.2 hD) (mul_ne_zero hV hD)
      (by rw [show -val d - -D = -(val d - D) by ring, abs_neg, abs_neg]; exact hd) hn ha hb0 ha0
      (le_of_eq (by ring) : (b + a) * (1 + 1 / 2 ^ 19) ≤ (a + b) * (1 + 1 / 2 ^ 19))
    have eW : -D / (V * D) = -1 / V := by field_simp
    rw [eW] at hq
    have hinv : |-1 / V| = 1 / |V| := by rw [abs_div, abs_neg, abs_one]
    refine key fm fn n0 ?_ ?_ (by rw [vm]; exact hq)
    · rw [hinv, le_div_iff₀ hVa]
      have := mul_le_mul_of_nonneg_left hV1 (by positivity : (0 : ℝ) ≤ 2 ^ (-160 : ℤ))
      refine this.trans ?_; norm_num
    · rw [hinv, div_le_iff₀ hVa]
      have := mul_le_mul_of_nonneg_left hV0 (by positivity : (0 : ℝ) ≤ 2 ^ (160 : ℤ))
      refine le_trans ?_ this; norm_num
  · have he : bits64 kf &&& 1#64 = 0#64 := by
      rw [← BitVec.toNat_inj, h0, show (0#64).toNat = 0 from rfl]; omega
    simp only [he, hp, ↓reduceIte]
    obtain ⟨d0, hq⟩ := quot_real (mul_ne_zero hV hD) hD hn hd hb ha0 hb0
      (le_refl ((a + b) * (1 + 1 / 2 ^ 19)))
    rw [mul_div_assoc, div_self hD, mul_one] at hq
    exact key fn fd d0 hV0 (hV1.trans (by norm_num)) hq

/-- **The numerator**: `n` near `T·P`, for `P/D` near `tan(πT)/T`, against `tan(πT)·D`, with
`X = cos(πT)`, `Y = sin(πT)`. -/
theorem num_ok {n T P D X Y α ρ r a Dl : ℝ} (hX : 0 < X) (h1 : |n - T * P| ≤ |T| * α)
    (h2 : |T * P * X - D * Y| ≤ |T| * ρ) (h3 : X * |T| ≤ r * |Y|) (h4 : 28 / 10 * |T| ≤ |Y|)
    (hD0 : 0 < Dl) (hD : Dl ≤ D) (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (ha0 : 0 ≤ a)
    (ha : r * α + ρ * (10 / 28) ≤ a * Dl) :
    |n - Y / X * D| ≤ a * |Y / X * D| := by
  have hD' : 0 < D := hD0.trans_le hD
  have e1 : n - Y / X * D = ((n - T * P) * X + (T * P * X - D * Y)) / X := by field_simp; ring
  have e2 : |Y / X * D| = |Y| * D / X := by
    rw [abs_mul, abs_div, abs_of_pos hX, abs_of_pos hD']; ring
  rw [e1, e2, abs_div, abs_of_pos hX, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hX.le
  have hY := abs_nonneg Y
  have k1 : |(n - T * P) * X| ≤ r * |Y| * α := by
    rw [abs_mul, abs_of_pos hX]
    have s1 := mul_le_mul_of_nonneg_right h1 hX.le
    have s2 := mul_le_mul_of_nonneg_right h3 hα
    linarith only [s1, s2]
  have k2 : |T| * ρ ≤ |Y| * (ρ * (10 / 28)) := by
    have := mul_le_mul_of_nonneg_right h4 hρ; linarith only [this]
  have k3 := mul_le_mul_of_nonneg_left ha hY
  have k4 := mul_le_mul_of_nonneg_left hD (mul_nonneg ha0 hY)
  refine (abs_add_le _ _).trans ?_
  linarith only [k1, h2, k2, k3, k4]

end Mathri.Pi.Mod1D
