/-
The main path of the binary64 `sinpi` and `cospi` with a result of any type: the exact reduction and
the table of exact results of `Mathri.Pi.F64.Fast`, the rest any program of `(i, t, x)`, and a whole
program `slow` of the same function, called (cold, by default) outside `2^-60 ≤ |x| < 2^43`. `rowShell_cases` is
all a caller needs of it; from it, `rowShell_acc` (one double, any accuracy) and `rowShell_encl`
(strict enclosures).
-/
module

public import Mathri.Pi.F64.Spec
public import Mathri.Pi.F64.IN.Promise
public import Mathri.Pi.F64.FastRed
import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of the exact result, in the context `[i, t, kf, ax, ux, x]`. -/
def rowExactIR (cos : Bool) : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  if cos then
    .note (.rem "cospi at a multiple of 1/2: +-1 or 0 from a table.") <|
    .ofBits64 (.table "" (ppTab .cos) (.and (.shr (v# 0) 6) (.word 3#32)))
  else
    .note (.rem "sinpi at a multiple of 1/2: at an integer a zero with the sign of x (IEEE), at a") <|
    .note (.rem "half-integer +-1 from a table.") <|
    .ite (.eq (.and (v# 0) (.word 64#32)) (.word 0#32))
      (.ofBits64 (.and (v# 4) (.word 0x8000000000000000#64)))
      (.ofBits64 (.table "" (ppTab .sin) (.and (.shr (v# 0) 6) (.word 3#32))))

theorem rowExactIR_eval (cos : Bool) (i : BitVec 32) (t kf : Binary64) (ax ux : BitVec 64)
    (x : Binary64) :
    (rowExactIR cos).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = ppExactVal cos ux i := by
  cases cos <;>
    simp only [rowExactIR, ppExactVal, Exp.evalP, Env.get, decide_eq_true_eq,
      Bool.false_eq_true, ↓reduceIte, ppTab, List.length_cons, List.length_nil]

/-- The call of an enclosure's `slow` from its rest, with the names of `rowShellIR`'s. -/
def rowSlowI {Γ : List Ty} (slow : Fn1DI) (sname : String) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) sname .cold slow.body (.tcons x .tnil)

/-- The program: `ex` and `rest` in the context `[i, t, kf, ax, ux, x]`. -/
def rowShellIR {τ : Ty} (ex rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] τ) (sname : String)
    (slow : Exp [.f64] τ) (hint : Inline := .cold) : Exp [.f64] τ :=
  .note (.rem "For 2^-60 <= |x| < 2^43: x = K/128 + t with |t| <= 1/256, computed exactly") <|
  .note (.rem "(i = K mod 2^32).") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi))
    (.let_ "kf" (.add64 (v# 2) (.f64 wC45)) <|
     .let_ "t" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC45))) <|
     .let_ "i" (.trunc (.bits64 (v# 1))) <|
     .note (.rem "\nt = 0 and i a multiple of 64: 2*x is an integer, and the result is exact.") <|
     .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
         (.zext (.and (v# 0) (.word 63#32)))) (.word 1#64)) ex rest)
    (.call (ps := [.f64]) (params := ["x"]) sname hint slow (.tcons (v# 2) .tnil))

/-- **The three ways out**: `slow`; an exact result, `V` of the word of `x` and the index, where `2x` is
an integer; the rest `R x i t`. -/
theorem rowShell_out {τ : Ty} {ex rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] τ}
    {V : BitVec 64 → BitVec 32 → τ.denote} {R : Binary64 → BitVec 32 → Binary64 → τ.denote}
    (h : ∀ (i : BitVec 32) (t kf : Binary64) (ax ux : BitVec 64) (x : Binary64),
      ex.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = V ux i ∧
      rest.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = R x i t)
    (sname : String) (slow : Exp [.f64] τ) (x : Binary64) (hint : Inline := .cold) :
    let y := (rowShellIR ex rest sname slow hint).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    y = slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) ∨
    (Fin64 x ∧ ∃ (i : BitVec 32) (K : ℤ) (t : Binary64), (i.toNat : ℤ) % 256 = K % 256 ∧ Fin64 t ∧
      val t = val x - (K : ℝ) / 128 ∧ |val t| ≤ 1 / 256 ∧ ppExact t i ∧ (∃ n : ℤ, 2 * val x = n) ∧
      y = V (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) i) ∨
    (Fin64 x ∧ (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| ∧ |val x| < 2 ^ 43 ∧ (∀ n : ℤ, 2 * val x ≠ n) ∧
      ∃ (i : BitVec 32) (K : ℤ) (t : Binary64), (i.toNat : ℤ) % 256 = K % 256 ∧ Fin64 t ∧
        val t = val x - (K : ℝ) / 128 ∧ |val t| ≤ 1 / 256 ∧
        (∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) ∧ y = R x i t) := by
  intro y
  have hy : y = if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
        wLoPi).toNat < wSpanPi.toNat then
      if ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) then
        V (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (ppIdx (ppRed45 x).2)
      else R x (ppIdx (ppRed45 x).2) (ppRed45 x).1
      else slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
    simp only [y, rowShellIR, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
    simp only [(h _ _ _ _ _ _).1, (h _ _ _ _ _ _).2]
    rfl
  by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      wLoPi).toNat < wSpanPi.toNat
  · right
    rw [ite_eq_left hfast] at hy
    have hx : Fin64 x := by
      by_contra hnf
      have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
      have hlt := toNatBits_lt64 x
      rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        show wLoPi.toNat = 0x3c30000000000000 from rfl,
        show wSpanPi.toNat = 0x0670000000000000 from rfl] at hfast
      omega
    obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
    obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
    by_cases hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2)
    · left
      rw [ite_eq_left hex] at hy
      exact ⟨hx, _, K, _, hidx, ft, vt, htb, hex, (ppExact45_iff ft vt hidx htb).1 hex, hy⟩
    · right
      rw [ite_eq_right hex] at hy
      exact ⟨hx, hlo, hhi, fun n h => hex ((ppExact45_iff ft vt hidx htb).2 ⟨n, h⟩), _, K, _, hidx, ft,
        vt, htb, hz, hy⟩
  · left; rw [hy, ite_eq_right hfast]

/-- `rowShell_out` for `sinpi` and `cospi`: the exact result is `E` of a double that is it. -/
theorem rowShell_cases {τ : Ty} {cos : Bool} {ex rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] τ}
    {E : Binary64 → τ.denote} {R : Binary64 → BitVec 32 → Binary64 → τ.denote}
    (h : ∀ (i : BitVec 32) (t kf : Binary64) (ax ux : BitVec 64) (x : Binary64),
      ex.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = E (ppExactVal cos ux i) ∧
      rest.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = R x i t)
    (sname : String) (slow : Exp [.f64] τ) (x : Binary64) (hint : Inline := .cold) :
    let y := (rowShellIR ex rest sname slow hint).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    y = slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) ∨
    (Fin64 x ∧ ∃ v, y = E v ∧
      (cos = false → ((∀ n : ℤ, val x ≠ n) → Fin64 v ∧ val v = Real.sin (Real.pi * val x)) ∧
        (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits v = zeroOf64 x)) ∧
      (cos = true → ((∀ n : ℤ, val x ≠ n + 1 / 2) → Fin64 v ∧ val v = Real.cos (Real.pi * val x)) ∧
        (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits v = 0))) ∨
    (Fin64 x ∧ (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| ∧ |val x| < 2 ^ 43 ∧ (∀ n : ℤ, 2 * val x ≠ n) ∧
      ∃ (i : BitVec 32) (K : ℤ) (t : Binary64), (i.toNat : ℤ) % 256 = K % 256 ∧ Fin64 t ∧
        val t = val x - (K : ℝ) / 128 ∧ |val t| ≤ 1 / 256 ∧
        (∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) ∧ y = R x i t) := by
  rcases rowShell_out (V := fun ux i => E (ppExactVal cos ux i)) h sname slow x (hint := hint) with
    h1 | ⟨hx, i, K, t, hidx, ft, vt, htb, hex, -, h1⟩ | h1
  · exact .inl h1
  · exact .inr (.inl ⟨hx, _, h1, ppExactVal_spec cos hx ft vt hidx htb hex⟩)
  · exact .inr (.inr h1)

/-- What a rest is asked: `P y v` of its result `y` at the value `v = sin(πx)` or `cos(πx)`, given
`v = sin X`, `X` at the row `i` or `i + 64`. -/
def RestGood {α : Type} (cos : Bool) (R : Binary64 → BitVec 32 → Binary64 → α) (P : α → ℝ → Prop) : Prop :=
  ∀ {x t : Binary64} {i : BitVec 32} {K : ℤ} {v : ℝ}, Fin64 x →
    (if cos then ∀ n : ℤ, val x ≠ n + 1 / 2 else ∀ n : ℤ, val x ≠ n) →
    v = (if cos then Real.cos (Real.pi * val x) else Real.sin (Real.pi * val x)) →
    ((if cos then i + 64#32 else i).toNat : ℤ) % 256 = K % 256 → Fin64 t → |val t| ≤ 1 / 256 →
    (∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) → v = Real.sin (K * Real.pi / 128 + val t * Real.pi) →
    1 / 2 ^ 61 ≤ |v| → P (R x i t) v

/-- The rest at a point off the exact results. -/
private theorem rest_at {α : Type} {cos : Bool} {R : Binary64 → BitVec 32 → Binary64 → α}
    {P : α → ℝ → Prop} (hR : RestGood cos R P) {x t : Binary64} {i : BitVec 32} {K : ℤ} (hx : Fin64 x)
    (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|) (hn2 : ∀ n : ℤ, 2 * val x ≠ n)
    (hidx : (i.toNat : ℤ) % 256 = K % 256) (ft : Fin64 t) (vt : val t = val x - (K : ℝ) / 128)
    (htb : |val t| ≤ 1 / 256) (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) :
    P (R x i t) (if cos then Real.cos (Real.pi * val x) else Real.sin (Real.pi * val x)) := by
  cases cos
  · have hni : ∀ n : ℤ, val x ≠ n := fun n h => hn2 (2 * n) (by push_cast; linarith only [h])
    exact hR hx (by simpa using hni) rfl (by simpa using hidx) ft htb hz
      (by simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; rw [vt]; ring)
      (by simpa using sin_pi_lower64_signed (onGrid_val hx) hlo hni)
  · have hnh : ∀ n : ℤ, val x ≠ n + 1 / 2 := fun n h =>
      hn2 (2 * n + 1) (by push_cast; linarith only [h])
    exact hR hx (by simpa using hnh) rfl (by simpa using Mathri.Cos.idx_add64 hidx) ft htb hz
      (by simp only [↓reduceIte]; rw [← Real.sin_add_pi_div_two]; congr 1; rw [vt]; push_cast; ring)
      (by simpa using cos_pi_lower64_signed (onGrid_val hx) hnh)

/-! ## One double -/

/-- The program of one double. -/
def rowShellFn (cos : Bool) (rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64) (slow : Fn1D)
    (sname name : String) (hint : Inline := .cold) : Fn1D :=
  ⟨name, rowShellIR (rowExactIR cos) rest sname slow.body hint⟩

/-- **The accuracy of the rest and of `slow` is the program's.** -/
theorem rowFn_spec {cos : Bool} {rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {R : Binary64 → BitVec 32 → Binary64 → Binary64} {p : Option ℤ}
    (hr : ∀ (i : BitVec 32) (t kf : Binary64) (ax ux : BitVec 64) (x : Binary64),
      rest.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = R x i t)
    (hR : RestGood cos R (Acc64 p)) {slow : Fn1D} (hs : PiSpec64 (ppFnOf cos) slow.run p)
    (sname name : String) {hint : Inline} : PiSpec64 (ppFnOf cos) (rowShellFn cos rest slow sname name hint).run p := by
  have key := fun x => rowShell_cases (cos := cos) (ex := rowExactIR cos) (rest := rest) (E := fun v => v) (R := R)
    (fun i t kf ax ux x => ⟨rowExactIR_eval cos i t kf ax ux x, hr i t kf ax ux x⟩) sname slow.body x (hint := hint)
  change ∀ x, (rowShellFn cos rest slow sname name hint).run x = slow.run x ∨ _ at key
  have exact_acc : ∀ {r : Binary64} {v : ℝ}, Fin64 r → val r = v → Acc64 p r v := by
    intro r v f e
    rcases p with _ | p
    · exact ⟨f, by rw [← e, roundAt_of_onGrid (onGrid_val f)]⟩
    · exact ⟨f, by
        rw [e, sub_self, abs_zero]
        exact mul_nonneg (two_zpow_pos p).le (le_trans (mul_nonneg (two_zpow_pos _).le (abs_nonneg v)) (ulp_ge v))⟩
  cases cos
  · refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rcases key x with h | ⟨-, v, h, hv, -⟩ | ⟨-, hlo, -, hn2, i, K, t, a1, a2, a3, a4, a5, h⟩
      · rw [h]; exact hs.1 x hx hn
      · obtain ⟨f, e⟩ := (hv rfl).1 hn
        rw [show (rowShellFn false rest slow sname name hint).run x = v from h]; exact exact_acc f e
      · rw [show (rowShellFn false rest slow sname name hint).run x = R x i t from h]
        exact rest_at hR hx hlo hn2 a1 a2 a3 a4 a5
    · rcases key x with h | ⟨-, v, h, hv, -⟩ | ⟨-, -, -, hn2, -⟩
      · rw [h]; exact hs.2.1 x hx n hn
      · rw [show (rowShellFn false rest slow sname name hint).run x = v from h]; exact (hv rfl).2 n hn
      · exact absurd (by rw [hn]; push_cast; ring) (hn2 (2 * n))
    · rcases key x with h | ⟨hx, -⟩ | ⟨hx, -⟩
      · rw [h]; exact hs.2.2 x hnf
      · exact absurd hx hnf
      · exact absurd hx hnf
  · refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rcases key x with h | ⟨-, v, h, -, hv⟩ | ⟨-, hlo, -, hn2, i, K, t, a1, a2, a3, a4, a5, h⟩
      · rw [h]; exact hs.1 x hx hn
      · obtain ⟨f, e⟩ := (hv rfl).1 hn
        rw [show (rowShellFn true rest slow sname name hint).run x = v from h]; exact exact_acc f e
      · rw [show (rowShellFn true rest slow sname name hint).run x = R x i t from h]
        exact rest_at hR hx hlo hn2 a1 a2 a3 a4 a5
    · rcases key x with h | ⟨-, v, h, -, hv⟩ | ⟨-, -, -, hn2, -⟩
      · rw [h]; exact hs.2.1 x hx n hn
      · rw [show (rowShellFn true rest slow sname name hint).run x = v from h]; exact (hv rfl).2 n hn
      · exact absurd (by rw [hn]; push_cast; ring) (hn2 (2 * n + 1))
    · rcases key x with h | ⟨hx, -⟩ | ⟨hx, -⟩
      · rw [h]; exact hs.2.2 x hnf
      · exact absurd hx hnf
      · exact absurd hx hnf

/-! ## Two ends -/

/-- The program of an enclosure. -/
def rowFnI (cos : Bool) (rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] (.tup [.f64, .f64]))
    (slow : Fn1DI) (sname name : String) (hint : Inline := .cold) : Fn1DI :=
  ⟨name, rowShellIR (.let_ "y" (rowExactIR cos) (.tcons (v# 0) (.tcons (v# 0) .tnil))) rest sname slow.body hint⟩

private theorem enclX_point {r : Binary64} {v : ℝ} (hf : Fin64 r) (hv : val r = v) : EnclX r r v :=
  ⟨by rw [← hv]; exact encl_self hf, fun h => absurd rfl h,
    fun h _ h0 => by rw [← hv, h0] at h; exact absurd h (lt_irrefl 0),
    fun h _ h0 => by rw [← hv, h0] at h; exact absurd h (lt_irrefl 0)⟩

/-- **Strict enclosures** from a rest and a `slow` that enclose strictly. -/
theorem rowFnI_spec {cos : Bool} {rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] (.tup [.f64, .f64])}
    {R : Binary64 → BitVec 32 → Binary64 → Binary64 × Binary64}
    (hr : ∀ (i : BitVec 32) (t kf : Binary64) (ax ux : BitVec 64) (x : Binary64),
      rest.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
        ((R x i t).1, (R x i t).2, ()))
    (hR : RestGood cos R (fun y v => EnclX y.1 y.2 v)) {slow : Fn1DI}
    (hs : PiSpec64In (ppFnOf cos) slow.run) (sname name : String)
    {hint : Inline} : PiSpec64In (ppFnOf cos) (rowFnI cos rest slow sname name hint).run := by
  have key : ∀ x, _ := fun x => rowShell_cases (cos := cos)
    (ex := .let_ "y" (rowExactIR cos) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
    (rest := rest) (E := fun v => (v, v, ())) (R := fun x i t => ((R x i t).1, (R x i t).2, ()))
    (fun i t kf ax ux x => ⟨by simp only [Exp.evalP, Env.get, rowExactIR_eval], hr i t kf ax ux x⟩)
    sname slow.body x (hint := hint)
  have run_eq : ∀ {x a b : Binary64}, (rowShellIR (.let_ "y" (rowExactIR cos) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
      rest sname slow.body hint).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (a, b, ()) →
      (rowFnI cos rest slow sname name hint).run x = (a, b) := by
    intro x a b h; unfold Fn1DI.run Exp.eval rowFnI; rw [h]
  have run_slow : ∀ {x : Binary64}, (rowShellIR (.let_ "y" (rowExactIR cos) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
      rest sname slow.body hint).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        slow.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) →
      (rowFnI cos rest slow sname name hint).run x = slow.run x := by
    intro x h; unfold Fn1DI.run Exp.eval rowFnI; rw [h]
  cases cos
  · refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rcases key x with h | ⟨-, v, h, hv, -⟩ | ⟨-, hlo, -, hn2, i, K, t, a1, a2, a3, a4, a5, h⟩
      · rw [run_slow h]; exact hs.1 x hx hn
      · obtain ⟨f, e⟩ := (hv rfl).1 hn
        rw [run_eq h]; exact enclX_point f e
      · rw [run_eq h]; exact rest_at (cos := false) (P := fun (y : Binary64 × Binary64) v => EnclX y.1 y.2 v) hR hx hlo hn2 a1 a2 a3 a4 a5
    · rcases key x with h | ⟨-, v, h, hv, -⟩ | ⟨-, -, -, hn2, -⟩
      · rw [run_slow h]; exact hs.2.1 x hx n hn
      · rw [run_eq h]; exact ⟨(hv rfl).2 n hn, (hv rfl).2 n hn⟩
      · exact absurd (by rw [hn]; push_cast; ring) (hn2 (2 * n))
    · rcases key x with h | ⟨hx, -⟩ | ⟨hx, -⟩
      · rw [run_slow h]; exact hs.2.2 x hnf
      · exact absurd hx hnf
      · exact absurd hx hnf
  · refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
    · rcases key x with h | ⟨-, v, h, -, hv⟩ | ⟨-, hlo, -, hn2, i, K, t, a1, a2, a3, a4, a5, h⟩
      · rw [run_slow h]; exact hs.1 x hx hn
      · obtain ⟨f, e⟩ := (hv rfl).1 hn
        rw [run_eq h]; exact enclX_point f e
      · rw [run_eq h]; exact rest_at (cos := true) (P := fun (y : Binary64 × Binary64) v => EnclX y.1 y.2 v) hR hx hlo hn2 a1 a2 a3 a4 a5
    · rcases key x with h | ⟨-, v, h, -, hv⟩ | ⟨-, -, -, hn2, -⟩
      · rw [run_slow h]; exact hs.2.1 x hx n hn
      · rw [run_eq h]; exact ⟨(hv rfl).2 n hn, (hv rfl).2 n hn⟩
      · exact absurd (by rw [hn]; push_cast; ring) (hn2 (2 * n + 1))
    · rcases key x with h | ⟨hx, -⟩ | ⟨hx, -⟩
      · rw [run_slow h]; exact hs.2.2 x hnf
      · exact absurd hx hnf
      · exact absurd hx hnf

end Mathri.Pi
