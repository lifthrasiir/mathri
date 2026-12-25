/-
`erfcf` within `2^p` ulp by binary32 rows (`Mathri.Erf.Row32`, docs/erfcf.md): `N` cells from
`x = -3.90625` on, as `erff`'s, and a whole program of the family elsewhere, a function of its own.
`erfcfRow_spec`: `ErfcSpec32 _ p` from the checks of a table (`ErfcfRowOK`) and that program's promise,
with no axiom.
-/
module

public import Mathri.Erf.F32.Row.Spec
public import Mathri.Erfc.Spec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F32 Mathri.Erf FloatLib.Floats FloatLib.Numerics

/-- The program `g` as a function `name`, not a cold one: the SPMD versions run it on all lanes. -/
def dirCall32 {Γ : List Ty} (g : Fn1) (name : String) (x : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32]) name .dontCare g.body (.tcons x .tnil)

/-- The program of degree 3, on rows of 4 words. -/
def erfcfQuadFn (T : List (BitVec 32)) (N : ℕ) (g : Fn1) (slowName name : String) : Fn1 :=
  ⟨name, row32IR (magW 4) (magW 4 - 62) N (quadIR 2 T) (dirCall32 g slowName (v# 2))⟩

/-- The program of degree 1, on rows of 2 words. -/
def erfcfLinFn (T : List (BitVec 32)) (N : ℕ) (g : Fn1) (slowName name : String) : Fn1 :=
  ⟨name, row32IR (magW 4) (magW 4 - 62) N (linIR 1 T) (dirCall32 g slowName (v# 2))⟩

theorem erfcfQuadFn_run (T : List (BitVec 32)) {N : ℕ} (hN : N < 2 ^ 32) (g : Fn1)
    (slowName name : String) (x : Binary32) :
    (erfcfQuadFn T N g slowName name).run x = Row32.fn ⟨62, N, 2, T⟩ (Tr.quad 0) 4 g.run x :=
  row32IR_eval ⟨62, N, 2, T⟩ hN (Tr.quad 0) 4
    (fun h i ρ => quadIR_eval ⟨62, N, 2, T⟩ h i ρ) (fun _ _ => rfl)

theorem erfcfLinFn_run (T : List (BitVec 32)) {N : ℕ} (hN : N < 2 ^ 32) (g : Fn1)
    (slowName name : String) (x : Binary32) :
    (erfcfLinFn T N g slowName name).run x = Row32.fn ⟨62, N, 1, T⟩ Tr.lin 2 g.run x :=
  row32IR_eval ⟨62, N, 1, T⟩ hN Tr.lin 2
    (fun h i ρ => linIR_eval ⟨62, N, 1, T⟩ h i ρ) (fun _ _ => rfl)

/-- A lower bound of `erfc` on `[c + a, c + b]`. -/
def erfcLow32 (c _a b : ℚ) : ℚ := 1 - (Enclosure.erf (c + b) 60).hi

private theorem erfcLow32_le {c a b : ℚ} {x : ℝ} (h2 : x - c ≤ b) :
    (erfcLow32 c a b : ℝ) ≤ erfc x := by
  unfold erfcLow32 erfc
  have h1 := ((Enclosure.converges_erf (c + b)).contains 60).2
  have h3 : erf x ≤ erf ((c + b : ℚ) : ℝ) :=
    strictMono_erf.monotone (by push_cast; linarith only [h2])
  push_cast at h1 h3 ⊢
  linarith only [h1, h3]

/-- `±0` lie in a cell and give `1`. -/
def onesOK (W : Row32) (t : Tr) (n : ℕ) : Bool :=
  [0, 2 ^ 31].all fun w =>
    decide ((magI 4 W.J (ExecFloat.Binary.ofNatBits w)).toNat < W.N) &&
      decide (ExecFloat.Binary.toNatBits (W.ker t n (ExecFloat.Binary.ofNatBits w)) = 0x3f800000)

/-- **The checks of a table** for the scheme `t` on `n` words. -/
structure ErfcfRowOK (W : Row32) (t : Tr) (n : ℕ) (ρ : ℚ) (p : ℕ) : Prop where
  real : ∀ (h : ℝ) (ws : List ℕ), ws.length = n →
    t.real h (ws.map dq32) = Mathri.Real.pv (ws.map dq32) h
  J : W.J ≤ 2 ^ 10
  N : W.N ≤ 2 ^ 11
  cells : ∀ i < W.N, ∃ C, row32OK W t n 1 (-1) ρ erfcLow32 i C = true
  ones : onesOK W t n = true
  nonneg : 0 ≤ ρ
  bound : ρ * 2 ^ 24 ≤ 2 ^ p

/-- **`erfcf` by binary32 rows** keeps `2^p` ulp. -/
theorem erfcfRow_spec {W : Row32} {t : Tr} {n : ℕ} {ρ : ℚ} {p : ℕ} (h : ErfcfRowOK W t n ρ p)
    {g : Binary32 → Binary32} (hg : ErfcSpec32 g p) : ErfcSpec32 (W.fn t n g) p := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have off : ∀ x : Binary32, ¬ Fin32 x → W.fn t n g x = g x := fun x hx =>
    ite_eq_right fun hi => hx (magic_red (Or.inr (Or.inl rfl)) h.J h.N hi).1
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · unfold Row32.fn
    split_ifs with hi
    swap
    · exact g1 x hx
    obtain ⟨C, hC⟩ := h.cells _ hi
    obtain ⟨yf, a, b, -, hb, hy⟩ := row32_cell h.real h.J h.N hi hC
    push_cast at hy
    rw [neg_one_mul, ← sub_eq_add_neg] at hy
    have hl := (erfcLow32_le (a := a) hb).trans (le_abs_self _)
    exact ⟨yf, to_ulp32 h.nonneg h.bound (hy.trans (mul_le_mul_of_nonneg_left hl
      (by exact_mod_cast h.nonneg)))⟩
  · rw [off x (nan_not_fin hx)]; exact g2 x hx
  · rw [off _ (by decide)]; exact g3
  · rw [off _ (by decide)]; exact g4
  · have hz := h.ones
    simp only [onesOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hz
    have hwz := word_zero hx h0
    have hb := bits32_lt x
    have key : ∀ w, ExecFloat.Binary.toNatBits x = w →
        (magI 4 W.J (ExecFloat.Binary.ofNatBits w)).toNat < W.N ∧
          ExecFloat.Binary.toNatBits (W.ker t n (ExecFloat.Binary.ofNatBits w)) = 0x3f800000 →
        W.fn t n g x = one32 := by
      intro w hw ⟨h1, h2⟩
      rw [← hw, ExecFloat.Binary.ofNatBits_toNatBits] at h1 h2
      unfold Row32.fn one32
      rw [ite_eq_left h1, ← ExecFloat.Binary.ofNatBits_toNatBits (W.ker t n x), h2]
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
      ExecFloat.Binary.toNatBits x = 2 ^ 31) with e | e
    · exact key _ e hz.1
    · exact key _ e hz.2

end Mathri.Erfc
