/-
`erfcf` within `2^p` ulp by binary32 rows (`Mathri.Erf.Row32`, docs/erfcf.md): cells of width `1/64` from
`x = -3.9140625` on, the first cell centred on `-250/64`, and a whole program of the family elsewhere, a
function of its own. `erfcfRow_spec`: `ErfcSpec32 _ p` from the checks of a table (`ErfcfRowOK`) and that
program's promise, with no axiom.
-/
module

public import Mathri.Erf.F32.Row.Fn
public import Mathri.Erfc.F32.Row.Cell
public import Mathri.Erfc.Spec
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F32 Mathri.Erf FloatLib.Floats FloatLib.Numerics

/-- The program `g` as a function `name`, not a cold one: the SPMD versions run it on all lanes. -/
def dirCall32 {Γ : List Ty} (g : Fn1) (name : String) (x : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32]) (params := ["x"]) name .dontCare g.body (.tcons x .tnil)

/-- The rows of `erfcf`, 4 words each: `p5` uses all of them, `p16` the first three. -/
def erfcfW (N : ℕ) (T : List (BitVec 32)) : Row32 := ⟨250, N, 2, T, 6⟩

/-- The program of degree 3. -/
def erfcfCubFn (f : Bool) (T : List (BitVec 32)) (N : ℕ) (g : Fn1) (slowName name : String) : Fn1 :=
  ⟨name, row32IR (magW 6) (magW 6 - 250) N (cubIR f 2 T) (dirCall32 g slowName (v# 2))⟩

/-- The program of degree 2. -/
def erfcfSqFn (f : Bool) (T : List (BitVec 32)) (N : ℕ) (g : Fn1) (slowName name : String) : Fn1 :=
  ⟨name, row32IR (magW 6) (magW 6 - 250) N (sqIR f 2 T) (dirCall32 g slowName (v# 2))⟩

theorem erfcfCubFn_run (f : Bool) (T : List (BitVec 32)) {N : ℕ} (hN : N < 2 ^ 32) (g : Fn1)
    (slowName name : String) (x : Binary32) :
    (erfcfCubFn f T N g slowName name).run x = (erfcfW N T).fn f Tr.cub 4 g.run x :=
  row32IR_eval (erfcfW N T) f hN Tr.cub 4 (fun h i ρ => cubIR_eval (erfcfW N T) f h i ρ) (fun _ _ => rfl)

theorem erfcfSqFn_run (f : Bool) (T : List (BitVec 32)) {N : ℕ} (hN : N < 2 ^ 32) (g : Fn1)
    (slowName name : String) (x : Binary32) :
    (erfcfSqFn f T N g slowName name).run x = (erfcfW N T).fn f Tr.sq 3 g.run x :=
  row32IR_eval (erfcfW N T) f hN Tr.sq 3 (fun h i ρ => sqIR_eval (erfcfW N T) f h i ρ) (fun _ _ => rfl)

/-- `±0` lie in a cell and give `1`. -/
def onesOK (W : Row32) (f : Bool) (t : Tr) (n : ℕ) : Bool :=
  [0, 2 ^ 31].all fun w =>
    decide ((magI W.w W.J (ExecFloat.Binary.ofNatBits w)).toNat < W.N) &&
      decide (ExecFloat.Binary.toNatBits (W.ker f t n (ExecFloat.Binary.ofNatBits w)) = 0x3f800000)

/-- The check of the cell `i` for both tiers, from one polynomial of `erf`. -/
def erfcfCellOK (T : List (BitVec 32)) (i : ℕ) (C : CellR) (s q : ℕ) : Bool :=
  C.tay (((i : ℤ) - 250 : ℤ) / 64) (1 / 128) &&
    C.part Tr.cub ((erfcfW 0 T).row 4 (BitVec.ofNat 32 i)) (1 / 128) (1 / 2 ^ 19) s q &&
    C.part Tr.sq ((erfcfW 0 T).row 3 (BitVec.ofNat 32 i)) (1 / 128) (1 / 2 ^ 8) s q

/-- **The checks of a table.** -/
structure ErfcfRowOK (T : List (BitVec 32)) (N : ℕ) : Prop where
  le : N ≤ 2 ^ 11
  cells : ∀ i < N, ∃ C s q, erfcfCellOK T i C s q = true
  ones5 : ∀ f, onesOK (erfcfW N T) f Tr.cub 4 = true
  ones16 : ∀ f, onesOK (erfcfW N T) f Tr.sq 3 = true

private theorem ulp_of_rel {ρ : ℝ} {p : ℕ} (h : ρ * 2 ^ 24 ≤ 2 ^ p) (h0 : 0 ≤ ρ) {E d : ℝ} (hE : 0 ≤ E)
    (hd : d ≤ ρ * E) : d ≤ 2 ^ (p : ℤ) * ulp E := by
  have u1 := ulp_ge E
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num, abs_of_nonneg hE] at u1
  have hu : 0 ≤ ulp E := le_trans (by positivity) u1
  have e1 : E ≤ 2 ^ 24 * ulp E := by linarith only [u1]
  have e2 := mul_le_mul_of_nonneg_left e1 h0
  have e3 := mul_le_mul_of_nonneg_right h hu
  rw [zpow_natCast]
  linarith only [hd, e2, e3]

/-- A program by rows keeps `2^p` ulp when its kernel is within `ρ·erfc x` and `g` keeps them. -/
private theorem row_spec {f : Bool} {T : List (BitVec 32)} {N : ℕ} (hN : N ≤ 2 ^ 11) {t : Tr} {n p : ℕ} {ρ : ℚ}
    (hρ : 0 ≤ ρ) (hp : ρ * 2 ^ 24 ≤ 2 ^ p) (hones : onesOK (erfcfW N T) f t n = true)
    (cell : ∀ i < N, ∀ h : Binary32, Fin32 h → |val h| ≤ ((1 / 128 : ℚ) : ℝ) →
      Fin32 (t.flt32 f h ((erfcfW N T).row n (BitVec.ofNat 32 i))) ∧
        |val (t.flt32 f h ((erfcfW N T).row n (BitVec.ofNat 32 i))) -
          erfc (((((i : ℤ) - 250 : ℤ) / 64 : ℚ) : ℝ) + val h)| ≤
          ρ * erfc (((((i : ℤ) - 250 : ℤ) / 64 : ℚ) : ℝ) + val h))
    {g : Binary32 → Binary32} (hg : ErfcSpec32 g p) : ErfcSpec32 ((erfcfW N T).fn f t n g) p := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have hk : (erfcfW N T).w = 3 ∨ (erfcfW N T).w = 4 ∨ (erfcfW N T).w = 5 ∨ (erfcfW N T).w = 6 :=
    .inr (.inr (.inr rfl))
  have hJ : (erfcfW N T).J ≤ 2 ^ 10 := by unfold erfcfW; norm_num
  have off : ∀ x : Binary32, ¬ Fin32 x → (erfcfW N T).fn f t n g x = g x := fun x hx =>
    ite_eq_right fun hi => hx (magic_red' hk hJ hN hi).1
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · unfold Row32.fn
    split_ifs with hi
    swap
    · exact g1 x hx
    obtain ⟨-, -, -, hd, hf, hv⟩ := magic_red' hk hJ hN hi
    have hc : ((((magI (erfcfW N T).w (erfcfW N T).J x).toNat : ℤ) - (erfcfW N T).J : ℤ) : ℝ) /
        2 ^ (erfcfW N T).w =
        ((((((magI (erfcfW N T).w (erfcfW N T).J x).toNat : ℤ) - 250 : ℤ) / 64 : ℚ)) : ℝ) := by
      unfold erfcfW; push_cast; norm_num
    rw [hc] at hd hv
    have hib : magI (erfcfW N T).w (erfcfW N T).J x =
        BitVec.ofNat 32 (magI (erfcfW N T).w (erfcfW N T).J x).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨yf, ye⟩ := cell _ hi _ hf (by
      rw [hv]; refine hd.trans (le_of_eq ?_); unfold erfcfW; norm_num)
    rw [← hib, hv, add_sub_cancel] at ye
    rw [← hib] at yf
    exact ⟨yf, ulp_of_rel (by exact_mod_cast hp) (by exact_mod_cast hρ) (erfc_pos _).le ye⟩
  · rw [off x (nan_not_fin hx)]; exact g2 x hx
  · rw [off _ (by decide)]; exact g3
  · rw [off _ (by decide)]; exact g4
  · have hz := hones
    simp only [onesOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hz
    have hwz := word_zero hx h0
    have hb := bits32_lt x
    have key : ∀ w, ExecFloat.Binary.toNatBits x = w →
        (magI (erfcfW N T).w (erfcfW N T).J (ExecFloat.Binary.ofNatBits w)).toNat < (erfcfW N T).N ∧
          ExecFloat.Binary.toNatBits ((erfcfW N T).ker f t n (ExecFloat.Binary.ofNatBits w)) = 0x3f800000 →
        (erfcfW N T).fn f t n g x = one32 := by
      intro w hw ⟨h1, h2⟩
      rw [← hw, ExecFloat.Binary.ofNatBits_toNatBits] at h1 h2
      unfold Row32.fn one32
      rw [ite_eq_left h1, ← ExecFloat.Binary.ofNatBits_toNatBits ((erfcfW N T).ker f t n x), h2]
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
      ExecFloat.Binary.toNatBits x = 2 ^ 31) with e | e
    · exact key _ e hz.1
    · exact key _ e hz.2

private theorem row_eq (T : List (BitVec 32)) (N n : ℕ) (i : BitVec 32) :
    (erfcfW N T).row n i = (erfcfW 0 T).row n i := rfl

/-- **`erfcf` by rows of degree 3** keeps `2^5` ulp. -/
theorem erfcfCub_spec {f : Bool} {T : List (BitVec 32)} {N : ℕ} (h : ErfcfRowOK T N) {g : Binary32 → Binary32}
    (hg : ErfcSpec32 g 5) : ErfcSpec32 ((erfcfW N T).fn f Tr.cub 4 g) 5 := by
  refine row_spec (p := 5) h.le (ρ := 1 / 2 ^ 19) (by norm_num) (by norm_num) (h.ones5 f) (fun i hi x hf hx => ?_) hg
  obtain ⟨C, s, q, hC⟩ := h.cells i hi
  simp only [erfcfCellOK, Bool.and_eq_true] at hC
  exact CellR.spec f hC.1.1 hC.1.2 (fun v => Tr.cub_real v (by simp [Row32.row])) hf hx

/-- **`erfcf` by rows of degree 2** keeps `2^16` ulp. -/
theorem erfcfSq_spec {f : Bool} {T : List (BitVec 32)} {N : ℕ} (h : ErfcfRowOK T N) {g : Binary32 → Binary32}
    (hg : ErfcSpec32 g 16) : ErfcSpec32 ((erfcfW N T).fn f Tr.sq 3 g) 16 := by
  refine row_spec (p := 16) h.le (ρ := 1 / 2 ^ 8) (by norm_num) (by norm_num) (h.ones16 f) (fun i hi x hf hx => ?_) hg
  obtain ⟨C, s, q, hC⟩ := h.cells i hi
  simp only [erfcfCellOK, Bool.and_eq_true] at hC
  exact CellR.spec f hC.1.1 hC.2 (fun v => Tr.sq_real v (by simp [Row32.row])) hf hx

end Mathri.Erfc
