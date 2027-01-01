/-
The binary64 `tanpi` on the kernel of `Mathri.Pi.F64.TauKernel`, whose value `q0 + rr·inv` is within
`47·2^-69` of the function, relatively, in the shell of `Mathri.Pi.F64.RowShell`:

* `p0` returns `RN(rr·inv + q0)`;
* `cr` returns it where the ends `q0 + (rr·inv ∓ 1.0625·2^-63·q0)` agree, else a correctly rounded
  program;
* `in` returns the ends `q0 + (rr·inv ∓ w)`, `w` a little less than half a unit, where they are
  neighbours (`Mathri.F64.NbrS`), else a program of enclosures.
-/
module

public import Mathri.Pi.F64.TauKernel
public import Mathri.Pi.F64.RowShell
public import Mathri.Pi.F64.FastTan
public import Mathri.Tan.F64.CR.QuickFn
public import Mathri.F64.NbrIR
public import Mathri.IR.Cold
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The shell -/

/-- What a rest is asked: `P y v` of its result `y` at `v = tan(πx) = tan(Kπ/128 + πt)`. -/
def TanGood {α : Type} (R : Binary64 → BitVec 32 → Binary64 → α) (P : α → ℝ → Prop) : Prop :=
  ∀ {x t : Binary64} {i : BitVec 32} {K : ℤ} {v : ℝ}, Fin64 x → (∀ n : ℤ, 2 * val x ≠ n) →
    v = Real.tan (Real.pi * val x) → (i.toNat : ℤ) % 256 = K % 256 → Fin64 t → |val t| ≤ 1 / 256 →
    (∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) → v = Real.tan (K * Real.pi / 128 + val t * Real.pi) →
    1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + val t * Real.pi)| →
    1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + val t * Real.pi)| → P (R x i t) v

private theorem tan_at {α : Type} {R : Binary64 → BitVec 32 → Binary64 → α} {P : α → ℝ → Prop}
    (hR : TanGood R P) {x t : Binary64} {i : BitVec 32} {K : ℤ} (hx : Fin64 x)
    (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|) (hn2 : ∀ n : ℤ, 2 * val x ≠ n)
    (hidx : (i.toNat : ℤ) % 256 = K % 256) (ft : Fin64 t) (vt : val t = val x - (K : ℝ) / 128)
    (htb : |val t| ≤ 1 / 256) (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) :
    P (R x i t) (Real.tan (Real.pi * val x)) := by
  have e : Real.pi * val x = K * Real.pi / 128 + val t * Real.pi := by rw [vt]; ring
  exact hR hx hn2 rfl hidx ft htb hz (by rw [e])
    (by rw [← e]; exact (sin_pi_lower64_signed (onGrid_val hx) hlo
      (fun n h => hn2 (2 * n) (by rw [h]; push_cast; ring))))
    (by rw [← e]; exact (cos_pi_lower64_signed (onGrid_val hx)
      (fun n h => hn2 (2 * n + 1) (by rw [h]; push_cast; ring))))

/-- The program of one double. -/
def tauFn (rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64) (slow : Fn1D)
    (sname name : String) (hint : Inline := .cold) : Fn1D := ⟨name, rowShellIR ppExactTanIR rest sname slow.body hint⟩

/-- **The accuracy of the rest and of `slow` is the program's.** -/
theorem tauFn_spec {rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {R : Binary64 → BitVec 32 → Binary64 → Binary64} {p : Option ℤ}
    (hr : ∀ (i : BitVec 32) (t kf : Binary64) (ax ux : BitVec 64) (x : Binary64),
      rest.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = R x i t)
    (hR : TanGood R (Acc64 p)) {slow : Fn1D} (hs : PiSpec64 .tan slow.run p)
    (sname name : String) (hint : Inline := .cold) : PiSpec64 .tan (tauFn rest slow sname name hint).run p := by
  have key := fun x => rowShell_out (ex := ppExactTanIR) (rest := rest) (V := ppExactTan) (R := R)
    (fun i t kf ax ux x => ⟨ppExactTanIR_eval i t kf ax ux x, hr i t kf ax ux x⟩) sname slow.body x (hint := hint)
  change ∀ x, (tauFn rest slow sname name hint).run x = slow.run x ∨ _ at key
  have run : ∀ {x y : Binary64}, (rowShellIR ppExactTanIR rest sname slow.body hint).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = y → (tauFn rest slow sname name hint).run x = y := fun h => h
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
  · rcases key x with h | ⟨-, i, K, t, -, -, -, -, -, ⟨n, h2⟩, -⟩ | ⟨-, hlo, -, hn2, i, K, t, a1, a2, a3, a4, a5, h⟩
    · rw [h]; exact hs.1 x hx hn
    · exact absurd h2 (hn n)
    · rw [run h]; exact tan_at hR hx hlo hn2 a1 a2 a3 a4 a5
  · rcases key x with h | ⟨-, i, K, t, a1, a2, a3, a4, -, -, h⟩ | ⟨-, -, -, hn2, -⟩
    · rw [h]; exact hs.2.1 x hx n hn
    · rw [run h]; exact (ppExactTan_spec a3 a1 a4).1 n hn
    · exact absurd (by rw [hn]; push_cast; ring) (hn2 (2 * n))
  · rcases key x with h | ⟨-, i, K, t, a1, a2, a3, a4, -, -, h⟩ | ⟨-, -, -, hn2, -⟩
    · rw [h]; exact hs.2.2.1 x hx n hn
    · rw [run h]; exact (ppExactTan_spec a3 a1 a4).2 n hn
    · exact absurd (by rw [hn]; push_cast; ring) (hn2 (2 * n + 1))
  · rcases key x with h | ⟨hx, -⟩ | ⟨hx, -⟩
    · rw [h]; exact hs.2.2.2 x hnf
    · exact absurd hx hnf
    · exact absurd hx hnf

/-- The program of an enclosure. -/
def tauFnI (rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] (.tup [.f64, .f64]))
    (slow : Fn1DI) (sname name : String) : Fn1DI :=
  ⟨name, rowShellIR (.let_ "y" ppExactTanIR (.tcons (v# 0) (.tcons (v# 0) .tnil))) rest sname slow.body⟩

/-- **Strict enclosures** from a rest and a `slow` that enclose strictly. -/
theorem tauFnI_spec {rest : Exp [.u32, .f64, .f64, .u64, .u64, .f64] (.tup [.f64, .f64])}
    {R : Binary64 → BitVec 32 → Binary64 → Binary64 × Binary64}
    (hr : ∀ (i : BitVec 32) (t kf : Binary64) (ax ux : BitVec 64) (x : Binary64),
      rest.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
        ((R x i t).1, (R x i t).2, ()))
    (hR : TanGood R (fun y v => EnclX y.1 y.2 v)) {slow : Fn1DI}
    (hs : PiSpec64In .tan slow.run) (sname name : String) :
    PiSpec64In .tan (tauFnI rest slow sname name).run := by
  have key : ∀ x, _ := fun x => rowShell_out
    (ex := .let_ "y" ppExactTanIR (.tcons (v# 0) (.tcons (v# 0) .tnil))) (rest := rest)
    (V := fun ux i => (ppExactTan ux i, ppExactTan ux i, ())) (R := fun x i t => ((R x i t).1, (R x i t).2, ()))
    (fun i t kf ax ux x => ⟨by simp only [Exp.evalP, Env.get, ppExactTanIR_eval], hr i t kf ax ux x⟩)
    sname slow.body x
  have run_eq : ∀ {x a b : Binary64}, (rowShellIR (.let_ "y" ppExactTanIR (.tcons (v# 0) (.tcons (v# 0) .tnil)))
      rest sname slow.body).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (a, b, ()) →
      (tauFnI rest slow sname name).run x = (a, b) := by
    intro x a b h; unfold Fn1DI.run Exp.eval tauFnI; rw [h]
  have run_slow : ∀ {x : Binary64}, (rowShellIR (.let_ "y" ppExactTanIR (.tcons (v# 0) (.tcons (v# 0) .tnil)))
      rest sname slow.body).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        slow.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) →
      (tauFnI rest slow sname name).run x = slow.run x := by
    intro x h; unfold Fn1DI.run Exp.eval tauFnI; rw [h]
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
  · rcases key x with h | ⟨-, i, K, t, -, -, -, -, -, ⟨n, h2⟩, -⟩ | ⟨-, hlo, -, hn2, i, K, t, a1, a2, a3, a4, a5, h⟩
    · rw [run_slow h]; exact hs.1 x hx hn
    · exact absurd h2 (hn n)
    · rw [run_eq h]
      exact tan_at (P := fun (y : Binary64 × Binary64) v => EnclX y.1 y.2 v) hR hx hlo hn2 a1 a2 a3 a4 a5
  · rcases key x with h | ⟨-, i, K, t, a1, a2, a3, a4, -, -, h⟩ | ⟨-, -, -, hn2, -⟩
    · rw [run_slow h]; exact hs.2.1 x hx n hn
    · have k := (ppExactTan_spec a3 a1 a4).1 n hn
      rw [run_eq h]; exact ⟨k, k⟩
    · exact absurd (by rw [hn]; push_cast; ring) (hn2 (2 * n))
  · rcases key x with h | ⟨-, i, K, t, a1, a2, a3, a4, -, -, h⟩ | ⟨-, -, -, hn2, -⟩
    · rw [run_slow h]; exact hs.2.2.1 x hx n hn
    · have k := (ppExactTan_spec a3 a1 a4).2 n hn
      rw [run_eq h]; exact ⟨k, k⟩
    · exact absurd (by rw [hn]; push_cast; ring) (hn2 (2 * n + 1))
  · rcases key x with h | ⟨hx, -⟩ | ⟨hx, -⟩
    · rw [run_slow h]; exact hs.2.2.2 x hnf
    · exact absurd hx hnf
    · exact absurd hx hnf

/-! ## The kernel as a term -/

/-- `tauSide` on variables, its two values bound on top (`l`, then `h`). -/
def tauSideIR {Γ : List Ty} {τ : Ty} (a0 a1 b0 b1 rh tl : Var Γ .f64) (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) :
    Exp Γ τ :=
  .note (.rem "\ns + c*tan(r), then c - s*tan(r), as h + l: u + up and h + hp are the leading product") <|
  .note (.rem "and sum, exactly; the rest goes to l.") <|
  .let_ "u" (.mul64 (.var b0) (.var rh)) <|
  .let_ "up" (.fma64 (.var b0.succ) (.var rh.succ) (.neg64 (v# 0))) <|
  .let_ "h" (.add64 (.var a0.succ.succ) (v# 1)) <|
  .let_ "hp" (.add64 (.sub64 (.var a0.succ.succ.succ) (v# 0)) (v# 2)) <|
  .let_ "l" (.fma64 (.var b0.succ.succ.succ.succ) (.var tl.succ.succ.succ.succ)
    (.add64 (.add64 (v# 0) (.var a1.succ.succ.succ.succ))
      (.fma64 (.var b1.succ.succ.succ.succ) (.var rh.succ.succ.succ.succ) (v# 2)))) k

/-- The kernel, in the context `[t, i]`: `(q0, rr, inv)`. -/
def tauKerIR (ws : List (BitVec 64)) : Exp [.f64, .u32] (.tup [.f64, .f64, .f64]) :=
  .note (.rem "The rows of i: s0 + s1 = sin(i*pi/128) and c0 + c1 = cos(i*pi/128).") <|
  .let_ "j" (.shl (v# 1) 2) <|
  .let_ "s0" (.ofBits64 (.table "" ws (v# 0))) <|
  .let_ "s1" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word 1#32)))) <|
  .let_ "c0" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word 2#32)))) <|
  .let_ "c1" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word 3#32)))) <|
  -- [rh, c1, c0, s1, s0, j, t, i]
  .note (.rem "\nr = t*pi as rh + rl, and ra near tan(r).") <|
  .let_ "rh" (.mul64 (v# 5) (.f64 wPI)) <|
  -- [rl, rh, c1, …]
  .let_ "rl" (.fma64 (v# 6) (.f64 wPI2) (.fma64 (v# 6) (.f64 wPI) (.neg64 (v# 0)))) <|
  -- [s, rl, rh, c1, …]
  .let_ "s" (.mul64 (v# 7) (v# 7)) <|
  -- [w, s, rl, rh, c1, …]
  .let_ "w" (.mul64 (v# 2) (v# 0)) <|
  -- [ra, w, s, rl, rh, c1, c0, s1, s0, …]
  .let_ "ra" (.fma64 (v# 0) (.fma64 (v# 1) (.f64 wtE1) (.f64 wtE0)) (v# 3)) <|
  -- [ns0, ra, …], [cA, ns0, ra, …], [inv, cA, ns0, ra, …]
  .note (.rem "\ntan = (s + c*tan(r))/(c - s*tan(r)): the quotient q0 of the leading parts, by the") <|
  .note (.rem "reciprocal inv of the denominator cA.") <|
  .let_ "ns0" (.neg64 (v# 8)) <|
  .let_ "cA" (.fma64 (v# 0) (v# 1) (v# 7)) <|
  .let_ "inv" (.div64 (.f64 wtOne) (v# 0)) <|
  -- [q0, inv, cA, ns0, ra, w, s, rl, rh, c1, c0, s1, s0, …]
  .let_ "q0" (.mul64 (.fma64 (v# 9) (v# 3) (v# 11)) (v# 0)) <|
  -- [tl, q0, inv, cA, ns0, ra, w, s, rl, rh, c1, c0, s1, s0, …]
  .note (.rem "\nThe correction rr*inv: rr is the numerator less q0 times the denominator, both as") <|
  .note (.rem "double-doubles; rh + tl is tan(r).") <|
  .let_ "tl" (.fma64 (v# 5) (.fma64 (v# 6) (.fma64 (v# 6) (.fma64 (v# 6) (.f64 wtE3) (.f64 wtE2)) (.f64 wtE1))
    (.f64 wtE0)) (v# 7)) <|
  -- [ns1, tl, q0, inv, cA, ns0, ra, w, s, rl, rh, c1, c0, s1, s0, …]
  .let_ "ns1" (.neg64 (v# 12)) <|
  tauSideIR (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.succ .zero) <|
  -- five more on top
  tauSideIR (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.succ (.succ (.succ (.succ (.succ .zero)))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) <|
  -- [d2, _, d1, _, _, n2, _, n1, _, _, ns1, tl, q0, inv, …]
  .let_ "d2" (.neg64 (v# 12)) <|
  .tcons (v# 13) (.tcons (.add64 (.fma64 (v# 0) (v# 3) (v# 8)) (.fma64 (v# 0) (v# 1) (v# 6)))
    (.tcons (v# 14) .tnil))

theorem tauKerIR_eval (ws : List (BitVec 64)) (i : BitVec 32) (t : Binary64) :
    (tauKerIR ws).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons i .nil)) =
      ((tauKer ws i t).1, (tauKer ws i t).2.1, (tauKer ws i t).2.2, ()) := by
  simp only [tauKerIR, tauSideIR, Exp.evalP, Env.get, tauKer, tauQ, tauSide, tauPoly, tauLow, rowW, ppRH128, ppRL128,
    BitVec.add_zero]

/-- `[inv, rr, q0]` on top of `[i, t, kf, ax, ux, x]`, from a call of `pi64_tan`. -/
def tauRestIR {τ : Ty} (ws : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] τ) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] τ :=
  unpack3 (.call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_tan" .hot (tauKerIR ws) (.tcons (v# 0) (.tcons (v# 1) .tnil))) k

theorem tauRestIR_eval {τ : Ty} (ws : List (BitVec 64))
    (k : Exp [.f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] τ) (i : BitVec 32) (t kf : Binary64)
    (ax ux : BitVec 64) (x : Binary64) :
    (tauRestIR ws k).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
    k.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (tauKer ws i t).2.2 (.cons (tauKer ws i t).2.1
      (.cons (tauKer ws i t).1 (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil))))))))) := by
  have h : (Exp.call (Γ := [.u32, .f64, .f64, .u64, .u64, .f64]) (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_tan" .hot (tauKerIR ws)
      (.tcons (v# 0) (.tcons (v# 1) .tnil))).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
      ((tauKer ws i t).1, (tauKer ws i t).2.1, (tauKer ws i t).2.2, ()) := tauKerIR_eval ws i t
  rw [tauRestIR, unpack3_eval, h]

variable {T : D1Tab}

/-- The facts of the kernel's value `(q0, rr, inv)`. -/
private structure TauOK (y : Binary64 × Binary64 × Binary64) (v : ℝ) : Prop where
  fq : Fin64 y.1
  fr : Fin64 y.2.1
  fi : Fin64 y.2.2
  h1 : |val y.1 + val y.2.1 * val y.2.2 - v| ≤ 47 / 2 ^ 69 * |v|
  h2 : |val y.2.1 * val y.2.2| ≤ 1 / 2 ^ 42 * |v|
  lo : 1 / 2 ^ 61 ≤ |v|
  hi : |v| ≤ 2 ^ 61

private theorem tau_ok (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {i : BitVec 32} {K : ℤ} {t : Binary64} {v : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (ft : Fin64 t)
    (ht : |val t| ≤ 1 / 256) (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ))
    (hv : v = Real.tan (K * Real.pi / 128 + val t * Real.pi))
    (h0 : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + val t * Real.pi)|)
    (h1 : 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + val t * Real.pi)|) : TauOK (tauKer T.ws i t) v := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := tauKer_spec hok hcr hw hi ft ht hz h0 h1
  rw [← hv] at a4 a5
  have hcp : 0 < |Real.cos (K * Real.pi / 128 + val t * Real.pi)| := lt_of_lt_of_le (by norm_num) h1
  have hm : |v| * |Real.cos (K * Real.pi / 128 + val t * Real.pi)| =
      |Real.sin (K * Real.pi / 128 + val t * Real.pi)| := by
    rw [hv, Real.tan_eq_sin_div_cos, abs_div, div_mul_cancel₀ _ hcp.ne']
  refine ⟨a1, a2, a3, a4, a5, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (K * Real.pi / 128 + val t * Real.pi)) (abs_nonneg v)
    linarith only [this, hm, h0]
  · have := mul_le_mul_of_nonneg_left h1 (abs_nonneg v)
    linarith only [this, hm, Real.abs_sin_le_one (K * Real.pi / 128 + val t * Real.pi)]

private theorem TauOK.fin {y : Binary64 × Binary64 × Binary64} {v : ℝ} (h : TauOK y v) :
    Fin64 (ExecFloat.Binary.fma y.2.1 y.2.2 y.1) :=
  fma_fin h.fr h.fi h.fq (fin_le (by
    have a := abs_le_of_sub h.h1; have b := h.hi
    rw [add_comm]; linarith only [a, b, abs_nonneg v]))

/-- The rounded correction `RN(rr·inv)`. -/
private theorem TauOK.prod {y : Binary64 × Binary64 × Binary64} {v : ℝ} (h : TauOK y v) :
    Fin64 (y.2.1 * y.2.2) ∧ |val (y.2.1 * y.2.2) - val y.2.1 * val y.2.2| ≤ 1 / 2 ^ 80 * |v| ∧
      |val (y.2.1 * y.2.2)| ≤ 1 / 2 ^ 41 * |v| := by
  have hv0 := abs_nonneg v
  have f : Fin64 (y.2.1 * y.2.2) := mul_fin h.fr h.fi (fin_le (by linarith only [h.h2, h.hi]))
  have e : |val (y.2.1 * y.2.2) - val y.2.1 * val y.2.2| ≤
      1 / 9007199254740992 * |val y.2.1 * val y.2.2| + 1 / 2 ^ 200 := by
    rw [mul_val f]; exact weaken_η (roundAt_err _)
  have e' : |val (y.2.1 * y.2.2) - val y.2.1 * val y.2.2| ≤ 1 / 2 ^ 80 * |v| := by
    linarith only [e, h.h2, h.lo, hv0]
  refine ⟨f, e', ?_⟩
  have := abs_le_of_sub e'; linarith only [this, h.h2, hv0]

/-! ## `p0` -/

/-- The faithful program. -/
def tauP0Fn (ws : List (BitVec 64)) (slow : Fn1D) (sname name : String) (hint : Inline := .cold) : Fn1D :=
  tauFn (tauRestIR ws (.fma64 (v# 1) (v# 0) (v# 2))) slow sname name hint

theorem tauP0Fn_spec (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {slow : Fn1D} (hs : PiSpec64 .tan slow.run (some 0)) (sname name : String) (hint : Inline := .cold) :
    PiSpec64 .tan (tauP0Fn T.ws slow sname name hint).run (some 0) := by
  refine tauFn_spec (R := fun _ i t => ExecFloat.Binary.fma (tauKer T.ws i t).2.1 (tauKer T.ws i t).2.2 (tauKer T.ws i t).1)
    (fun i t kf ax ux x => by rw [tauRestIR_eval]; rfl) ?_ hs sname name hint
  intro x t i K v hx hn hvd hi ft ht hz hv h0 h1
  have H := tau_ok hok hcr hw hi ft ht hz hv h0 h1
  dsimp only
  generalize tauKer T.ws i t = y at H ⊢
  refine ⟨H.fin, ?_⟩
  change |val _ - v| ≤ (2 : ℝ) ^ (0 : ℤ) * ulp v
  rw [fma_val H.fin, zpow_zero, one_mul, add_comm]
  refine faithful (H.h1.trans ?_)
  have := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this, abs_nonneg v]

/-! ## `cr` -/

/-- The width of the test, `68·2^-69`. -/
def wtauE : Nat := 0x3c01000000000000

/-- The result where the test passes, else the second stage's, in the context of `tauRestIR`. -/
def tauSelIR (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "\nThe quotient is q0 + p with p = rr*inv. Rounding test: lo and hi are q0 + p with") <|
  .note (.rem "the error bound taken off and added. If they agree, v is correctly rounded.") <|
  .let_ "v" (.fma64 (v# 1) (v# 0) (v# 2))
  (.let_ "p" (.mul64 (v# 2) (v# 1))
  (.let_ "lo" (.add64 (v# 4) (.fma64 (v# 4) (.neg64 (.f64 wtauE)) (v# 0)))
  (.let_ "hi" (.add64 (v# 5) (.fma64 (v# 5) (.f64 wtauE) (v# 1)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      (v# 3) (qkSlow sname slow (v# 12))))))

/-- Its value. -/
def tauSel (y : Binary64 × Binary64 × Binary64) (s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wtauE) y.1 (y.2.1 * y.2.2))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wtauE) y.1 (y.2.1 * y.2.2))) then
    ExecFloat.Binary.fma y.2.1 y.2.2 y.1
  else s

/-- The correctly rounded program: `slow` where the rounding test fails, `far` outside `2^-60 ≤ |x| < 2^43`. -/
def tauCRFn (ws : List (BitVec 64)) (slow : Fn1D) (sname : String) (far : Fn1D) (fname name : String)
    (hint : Inline := .cold) : Fn1D :=
  tauFn (tauRestIR ws (tauSelIR sname slow.body)) far fname name hint

private theorem wtauE_val : Fin64 (ExecFloat.Binary.ofNatBits wtauE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wtauE : Binary64) = 68 / 2 ^ 69 := by
  have := of_decodes (w := wtauE) (q := 68 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

theorem tauCRFn_spec (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {slow : Fn1D} (hs : PiSpec64 .tan slow.run none) (sname : String) {far : Fn1D}
    (hf : PiSpec64 .tan far.run none) (fname name : String) (hint : Inline := .cold) :
    PiSpec64 .tan (tauCRFn T.ws slow sname far fname name hint).run none := by
  refine tauFn_spec (R := fun x i t => tauSel (tauKer T.ws i t) (slow.run x))
    (fun i t kf ax ux x => by
      rw [tauRestIR_eval]
      simp only [tauSelIR, Exp.evalP, Env.get, qkSlow_eval, decide_eq_true_eq]; rfl) ?_ hf fname name hint
  intro x t i K v hx hn hvd hi ft ht hz hv h0 h1
  have H := tau_ok hok hcr hw hi ft ht hz hv h0 h1
  dsimp only
  generalize tauKer T.ws i t = y at H ⊢
  unfold tauSel
  split_ifs with h
  · obtain ⟨fw, ew, bw⟩ := H.prod
    obtain ⟨fE, vE⟩ := wtauE_val
    have hv0 := abs_nonneg v
    have e1 : |val y.1 + val (y.2.1 * y.2.2) - v| ≤ 48 / 2 ^ 69 * |v| := by
      rw [show val y.1 + val (y.2.1 * y.2.2) - v = (val y.1 + val y.2.1 * val y.2.2 - v) +
        (val (y.2.1 * y.2.2) - val y.2.1 * val y.2.2) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [H.h1, ew, hv0]
    have key := qk_ends H.fq fw fE vE (by norm_num) (B := 48 / 2 ^ 69) (by norm_num) (by norm_num) e1
      (bw.trans (mul_le_mul_of_nonneg_right (by norm_num) hv0)) (le_trans (by norm_num) H.lo) H.hi
      (by rw [qk_eq_of_bits h])
    refine ⟨H.fin, ?_⟩
    change val _ = Model.roundAt fmt v
    rw [fma_val H.fin, add_comm, key v e1, key]
    rw [show val y.1 + val (y.2.1 * y.2.2) - (val y.1 + val y.2.1 * val y.2.2) =
      val (y.2.1 * y.2.2) - val y.2.1 * val y.2.2 by ring]
    linarith only [ew, hv0]
  · rw [hvd]; exact hs.1 x hx hn

/-! ## `in` -/

/-- `53·2^52 + δ·2^53` for `δ = 25/2^14`. -/
def wNbrTau : BitVec 64 := 0x03500c8000000000#64

/-- The program of strict enclosures. -/
def tauInFn (ws : List (BitVec 64)) (slow : Fn1DI) (sname name : String) : Fn1DI :=
  tauFnI (tauRestIR ws (.let_ "p" (.mul64 (v# 1) (v# 0)) (nbrABIR wNbrTau (.succ (.succ (.succ .zero)))
    (.succ (.succ (.succ .zero))) .zero (rowSlowI slow sname (v# 12))))) slow sname name

theorem tauInFn_spec (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {slow : Fn1DI} (hs : PiSpec64In .tan slow.run) (sname name : String) :
    PiSpec64In .tan (tauInFn T.ws slow sname name).run := by
  refine tauFnI_spec (R := fun x i t => nbrSelS (nbrAB wNbrTau (tauKer T.ws i t).1 (tauKer T.ws i t).1
      ((tauKer T.ws i t).2.1 * (tauKer T.ws i t).2.2)) (slow.run x))
    (fun i t kf ax ux x => by
      rw [tauRestIR_eval, Exp.evalP, nbrABIR_eval (z := slow.run x) wNbrTau _ _ _ _ (fun a b c => rfl)]
      rfl)
    ?_ hs sname name
  intro x t i K v hx hn hvd hi ft ht hz hv h0 h1
  have H := tau_ok hok hcr hw hi ft ht hz hv h0 h1
  dsimp only
  generalize tauKer T.ws i t = y at H ⊢
  obtain ⟨fw, ew, bw⟩ := H.prod
  have hv0 := abs_nonneg v
  have e1 : |val y.1 + val (y.2.1 * y.2.2) - v| ≤ 48 / 2 ^ 69 * |v| := by
    rw [show val y.1 + val (y.2.1 * y.2.2) - v = (val y.1 + val y.2.1 * val y.2.2 - v) +
      (val (y.2.1 * y.2.2) - val y.2.1 * val y.2.2) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [H.h1, ew, hv0]
  have hlo : 9999 / 10000 * |v| ≤ |val y.1| := by
    have a := abs_sub_abs_le_abs_sub v (val y.1 + val (y.2.1 * y.2.2))
    rw [abs_sub_comm] at a
    have b := abs_add_le (val y.1) (val (y.2.1 * y.2.2))
    linarith only [a, b, e1, bw, hv0]
  have hhi : |val y.1| ≤ 2 ^ 62 := by
    have a := abs_le_of_sub e1
    have b : |val y.1| ≤ |val y.1 + val (y.2.1 * y.2.2)| + |val (y.2.1 * y.2.2)| := by
      have := abs_sub (val y.1 + val (y.2.1 * y.2.2)) (val (y.2.1 * y.2.2)); rwa [add_sub_cancel_right] at this
    linarith only [a, b, bw, H.hi]
  refine nbrSelS_enclX (fun h' => ?_) (by rw [hvd]; exact hs.1 x hx hn)
  refine nbr_ab (D := 25 * 2 ^ 39) (ε := 49 / 2 ^ 69) (κ := 1 / 2 ^ 40) (by decide) (by norm_num)
    (by norm_num) H.fq H.fq fw ?_ (by linarith only [abs_nonneg (val y.1)]) (hhi.trans ?_) (by norm_num) ?_ ?_ ?_ h'
  · have h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-62 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine h1.trans ?_
    rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]
    linarith only [hlo, H.lo]
  · rw [show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · linarith only [bw, hlo, hv0]
  · linarith only [e1, hlo, hv0]
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    norm_num

end Mathri.Pi
