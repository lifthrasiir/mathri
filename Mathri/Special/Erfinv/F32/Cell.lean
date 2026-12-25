/-
The correctly rounded binary32 inverses and their interval versions, from a binary64 program `B`
within `2^-50` relatively, a cell axiom and its exceptions (as `mathri_erff_cr`,
`Mathri.Erf.F32.CR.Spec`), for any of the functions:

    ux = bits(x)
    _cr:   rnd(z) for a listed input (`Mathri.CellPoly.cpExcIR`), else rnd(B(x))
    _in:   the ends of z or B(x) on the inputs of `dom` (`Mathri.F32.cpTail2IR`),
           [rnd(B(x)), rnd(B(x))] elsewhere: at the zeros, the poles and off the domain

`InCell a F`: the binary64 `a` has the sign of `F` and lies in the cell of `|F|` on the 25-bit grid.
Then `rnd a` is `F` rounded (`InCell.rn`) and the ends of `a` enclose `F` (`InCell.ends`);
`inCell_main` is this for the binary64 that the programs take.
-/
module

public import Mathri.Special.Erfinv.F64.Cast
public import Mathri.Special.Erfinv.Inv
public import Mathri.F32.EndsSel
public import Mathri.F32.CellSign
public import Mathri.F32.Cell
public import Mathri.IR.ModeIn
import Mathri.F32.CellNeg
import Mathri.F32.CellInX
import Mathri.F32.CellInSigned
import Mathri.F32.EndsX
import Mathri.F32.Word
import Mathri.F64.EFT
import Mathri.F32.Bits
import Mathri.F32.Dual
import Mathri.F32.Grid
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (cpTail2FM cpTail2IR cpTail2IR_evalM tail2FM cpLook_some' cpLook_none' g25)

set_option exponentiation.threshold 2000

/-- A cell axiom's statement for the function `f` on `D`: for every finite binary32 `x` in `D`
either `x` is listed in `near` with the cell of `|f x|`, or the cell of `|f x|` holds every real
within `2^-50·|f x|` of it. -/
def InvCell (f : ℝ → ℝ) (D : ℝ → Prop) (near : List (ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → D (F32.val x) →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < |f (F32.val x)| ∧ |f (F32.val x)| < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < |f (F32.val x)| - 1 / 2 ^ 50 * |f (F32.val x)| ∧
        |f (F32.val x)| + 1 / 2 ^ 50 * |f (F32.val x)| < g25 (n + 1)

/-- `a` lies in the cell of `F`, with its sign. -/
def InCell (a : Binary64) (F : ℝ) : Prop :=
  Fin64 a ∧ (val a < 0 ↔ F < 0) ∧ |val a| ≤ F32.maxR ∧
    ∃ n : ℕ, g25 n < |val a| ∧ |val a| < g25 (n + 1) ∧ g25 n < |F| ∧ |F| < g25 (n + 1)

theorem InCell.rn {a : Binary64} {F : ℝ} (h : InCell a F) :
    F32.Fin32 (rndF a) ∧ F32.val (rndF a) = Model.roundAt F32.fmt F := by
  obtain ⟨fa, hs, hm, n, a1, a2, b1, b2⟩ := h
  have g0 : 0 ≤ g25 n := by unfold F32.g25; split_ifs <;> positivity
  have ha0 : val a ≠ 0 := abs_pos.1 (g0.trans_lt a1)
  have h := F32.isRound_of_cell_signed .nearest n fa ha0 hs hm a1 a2 b1 b2
  have hr : F64.rndM .nearest a = rndF a := rfl
  obtain ⟨fr, vr⟩ := rnd_spec_max fa hm
  refine ⟨fr, ?_⟩
  unfold F32.IsRound at h
  rw [hr] at h
  split_ifs at h with h1 h2 h3 h3
  · exact h.2.1
  · exact absurd h3 (by simp)
  · rw [h] at fr; exact absurd fr (by decide)
  · exact absurd h3 (by simp)
  · rw [h] at fr; exact absurd fr (by decide)

theorem InCell.ends {a : Binary64} {F : ℝ} (h : InCell a F) (hF : (2 : ℝ) ^ (-149 : ℤ) ≤ |F|) :
    F32.EnclX (tail2FM .nearest a).1 (tail2FM .nearest a).2.1 F := by
  obtain ⟨fa, hs, hm, n, a1, a2, b1, b2⟩ := h
  exact F32.tail2M_enclX_cell_signed .nearest fa hm hF hs a1 a2 b1 b2

/-- The binary64 the programs take: the listed one, else `g`. -/
def pickZ (X : List (ℕ × ℕ)) (w : ℕ) (g : Binary64) : Binary64 :=
  match cpLook X (BitVec.ofNat 32 w) with
  | some z => f64w z
  | none => g

/-- The checks of the exceptions `X` against the axiom's list `near`: `z` in the listed cell with
the sign `sg w` of the result, and every listed input there. -/
def excOK (sg : ℕ → Bool) (X near : List (ℕ × ℕ)) : Bool :=
  (X.all fun p => decide (p.1 < 2 ^ 32) && match near.lookup p.1 with
    | some n => cpInCellS (sg p.1) n (f64w p.2)
    | none => false) &&
  near.all fun p => X.any fun q => decide (q.1 = p.1)

private theorem mem_lookup {l : List (ℕ × ℕ)} {a b : ℕ} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨c, d⟩ := p
    rw [List.lookup_cons] at h
    by_cases e : a = c
    · subst e; simp at h; subst h; simp
    · have : (a == c) = false := by simpa using e
      rw [this] at h; exact List.mem_cons_of_mem _ (ih h)

/-- `ulp y ≤ 2^-52·|y|` for `|y| ≥ 2^-150`. -/
theorem ulp_le_rel {y : ℝ} (h : (2 : ℝ) ^ (-150 : ℤ) ≤ |y|) : ulp y ≤ 1 / 2 ^ 52 * |y| := by
  have hy : y ≠ 0 := by
    intro e; rw [e, abs_zero] at h; exact absurd h (not_le.2 (by positivity))
  obtain ⟨E, h1, h2⟩ := exists_binade hy
  have hE : -151 < E := by
    have := h.trans_lt h2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have h3 := ulp_le_of_lt hy (E := E + 1) (by omega) h2
  have e : (2 : ℝ) ^ (E + 1 - 53) = 1 / 2 ^ 52 * 2 ^ E := by
    rw [show E + 1 - 53 = -52 + E by ring, zpow_add₀ (by norm_num)]; norm_num
  rw [e] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))

/-- **The binary64 the programs round lies in the cell of the result.** -/
theorem inCell_main {f : ℝ → ℝ} {D : ℝ → Prop} {X near : List (ℕ × ℕ)} {sg : ℕ → Bool}
    (hax : InvCell f D near) (hX : excOK sg X near = true) {x : Binary32} (fx : F32.Fin32 x)
    (hd : D (F32.val x)) (h0 : f (F32.val x) ≠ 0) (h1 : |f (F32.val x)| ≤ 100)
    (hs : f (F32.val x) < 0 ↔ sg (ExecFloat.Binary.toNatBits x) = true) {g : Binary64}
    (fg : Fin64 g) (hg : |val g - f (F32.val x)| ≤ 1 / 2 ^ 50 * |f (F32.val x)|) :
    InCell (pickZ X (ExecFloat.Binary.toNatBits x) g) (f (F32.val x)) := by
  simp only [excOK, Bool.and_eq_true] at hX
  obtain ⟨hX1, hX2⟩ := hX
  have hc := hax x fx hd
  have hw := F32.bits32_lt x
  set w := ExecFloat.Binary.toNatBits x
  set F := f (F32.val x)
  have hFp : 0 < |F| := abs_pos.2 h0
  have hmax : (200 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  unfold pickZ
  cases hL : cpLook X (BitVec.ofNat 32 w) with
  | some z =>
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some' hL
    have hp := List.all_eq_true.1 hX1 p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : p.1 = w := by
      have := congrArg BitVec.toNat hp1
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32, Nat.mod_eq_of_lt hw] at this
    rw [hpx] at hpc
    cases hl : near.lookup w with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc hc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      rw [hp2] at zf zs z1 z2 zmax
      exact ⟨zf, zs.trans hs.symm, zmax, n, z1, z2, hc.1, hc.2⟩
  | none =>
    have hnone := cpLook_none' hL
    have hl : near.lookup w = none := by
      cases hl : near.lookup w with
      | none => rfl
      | some v =>
        exfalso
        have := List.all_eq_true.1 hX2 _ (mem_lookup hl)
        simp only [List.any_eq_true, decide_eq_true_eq] at this
        obtain ⟨q, hq, hq1⟩ := this
        exact hnone q hq (by rw [hq1])
    rw [hl] at hc
    obtain ⟨n, c1, c2⟩ := hc
    have hsm : 1 / 2 ^ 50 * |F| ≤ 1 / 2 * |F| := mul_le_mul_of_nonneg_right (by norm_num) hFp.le
    have hsm0 : 0 < 1 / 2 ^ 50 * |F| := by positivity
    have a1 := abs_sub_abs_le_abs_sub (val g) F
    have a2 := abs_sub_abs_le_abs_sub F (val g)
    rw [abs_sub_comm F] at a2
    obtain ⟨g1, g2⟩ := abs_le.1 hg
    refine ⟨fg, ?_, by linarith only [a1, hg, hsm, h1, hmax], n, by linarith only [a2, hg, c1],
      by linarith only [a1, hg, c2], by linarith only [c1, hsm0], by linarith only [c2, hsm0]⟩
    rcases lt_or_gt_of_ne h0 with hn | hp
    · have : |F| = -F := abs_of_neg hn
      constructor
      · intro _; exact hn
      · intro _; linarith only [g2, hsm, this, hn]
    · have : |F| = F := abs_of_pos hp
      constructor
      · intro h; linarith only [g1, hsm, this, hp, h]
      · intro h; linarith only [h, hp]

/-- Outside `d`, which holds of every exception, the programs take `g`. -/
theorem pickZ_none {X : List (ℕ × ℕ)} {d : ℕ → Bool}
    (hX : (X.all fun p => decide (p.1 < 2 ^ 32) && d p.1) = true) {w : ℕ} (hw : w < 2 ^ 32)
    (h : d w = false) (g : Binary64) : pickZ X w g = g := by
  unfold pickZ
  cases hL : cpLook X (BitVec.ofNat 32 w) with
  | none => rfl
  | some z =>
    obtain ⟨p, hpE, hp1, -⟩ := cpLook_some' hL
    have hp := List.all_eq_true.1 hX p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have := congrArg BitVec.toNat hp1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hw] at this
    rw [this, h] at hp; exact absurd hp.2 (by simp)

/-- `4` and `8` binary64 ulp are within `2^-50` relatively, away from the subnormals. -/
theorem rel_of_ulp {z y : ℝ} (hy : (2 : ℝ) ^ (-150 : ℤ) ≤ |y|)
    (h : |z - y| ≤ 2 ^ (2 : ℤ) * ulp y) : |z - y| ≤ 1 / 2 ^ 50 * |y| := by
  have := ulp_le_rel hy
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at h
  linarith only [h, this]

/-- The binary32 values next to a zero: no other between them. -/
private theorem no_between {z : Binary32} (fz : F32.Fin32 z) (h0 : 0 < |F32.val z|)
    (h1 : |F32.val z| < 2 ^ (-149 : ℤ)) : False :=
  absurd (F32.min_le_abs_val fz (abs_pos.1 h0)) (not_le.2 h1)

/-- `[+0, 2^-149]` for a real strictly between. -/
theorem enclX_min {F : ℝ} (h0 : 0 < F) (h1 : F < 2 ^ (-149 : ℤ)) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) F := by
  obtain ⟨f0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
  have v1' : F32.val (ExecFloat.Binary.ofNatBits 1 : Binary32) = 2 ^ (-149 : ℤ) := by
    rw [v1]; push_cast; norm_num
  rw [Rat.cast_zero] at v0
  refine ⟨⟨Or.inr ⟨f0, by rw [v0]; exact h0.le⟩, Or.inr ⟨f1, by rw [v1']; exact h1.le⟩,
    fun z fz hl hh => ?_⟩, fun _ z fz hz => ?_, fun _ _ _ => by decide, fun h => absurd h (not_lt.2 h0.le)⟩
  · have a : 0 < F32.val z := by
      rcases hl with h | h
      · exact absurd h (by decide)
      · rw [v0] at h; exact h.2
    have b : F32.val z < 2 ^ (-149 : ℤ) := by
      rcases hh with h | h
      · exact absurd h (by decide)
      · rw [v1'] at h; exact h.2
    exact no_between fz (by rwa [abs_of_pos a]) (by rwa [abs_of_pos a])
  · exact no_between fz (by rwa [hz, abs_of_pos h0]) (by rwa [hz, abs_of_pos h0])

/-- `[-2^-149, -0]` for a real strictly between. -/
theorem enclX_min_neg {F : ℝ} (h0 : F < 0) (h1 : -2 ^ (-149 : ℤ) < F) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x80000001) (ExecFloat.Binary.ofNatBits 0x80000000) F := by
  obtain ⟨f0, v0⟩ := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x80000001) (q := -(1 / 2 ^ 149)) (by decide +kernel)
  have v1' : F32.val (ExecFloat.Binary.ofNatBits 0x80000001 : Binary32) = -2 ^ (-149 : ℤ) := by
    rw [v1]; push_cast; norm_num
  rw [Rat.cast_zero] at v0
  refine ⟨⟨Or.inr ⟨f1, by rw [v1']; exact h1.le⟩, Or.inr ⟨f0, by rw [v0]; exact h0.le⟩,
    fun z fz hl hh => ?_⟩, fun _ z fz hz => ?_, fun h => absurd h (not_lt.2 h0.le), fun _ _ _ => by decide⟩
  · have a : F32.val z < 0 := by
      rcases hh with h | h
      · exact absurd h (by decide)
      · rw [v0] at h; exact h.2
    have b : -2 ^ (-149 : ℤ) < F32.val z := by
      rcases hl with h | h
      · exact absurd h (by decide)
      · rw [v1'] at h; exact h.2
    exact no_between fz (by rw [abs_of_neg a]; linarith only [a])
      (by rw [abs_of_neg a]; linarith only [b])
  · exact no_between fz (by rw [hz, abs_of_neg h0]; linarith only [h0])
      (by rw [hz, abs_of_neg h0]; linarith only [h1])

/-- `k - x` is `0` or at least `2^-24` for a binary32 `x ≥ 1/2` and an integer `k`. -/
theorem sub_int_ge {x : Binary32} (fx : F32.Fin32 x) (h : 1 / 2 ≤ |F32.val x|) (k : ℤ)
    (hk : (k : ℝ) - F32.val x ≠ 0) : 1 / 2 ^ 24 ≤ |(k : ℝ) - F32.val x| := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val fx) (-1) (by norm_num; exact h)
  have e : (k : ℝ) - F32.val x = ((k * 2 ^ 24 - n : ℤ) : ℝ) * (1 / 2 ^ 24) := by
    rw [hn]; push_cast; norm_num; ring
  rw [e] at hk ⊢
  have h0 : k * 2 ^ 24 - n ≠ 0 := by
    intro h; rw [h] at hk; exact hk (by simp)
  have h1 : (1 : ℝ) ≤ |((k * 2 ^ 24 - n : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 24)]
  calc (1 : ℝ) / 2 ^ 24 = 1 * (1 / 2 ^ 24) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- `7/8·|t| ≤ |erf⁻¹ t|`. -/
theorem erfInv_ge {t : ℝ} (h : |t| < 1) : 7 / 8 * |t| ≤ |FloatLib.Numerics.erfInv t| := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    exact (FloatLib.Numerics.mul_le_erfInv h0 h).trans (le_abs_self _)
  · rw [abs_of_nonpos h0] at h ⊢
    have := FloatLib.Numerics.mul_le_erfInv (y := -t) (by linarith only [h0]) h
    rw [FloatLib.Numerics.erfInv_neg (abs_lt.2 ⟨by linarith only [h], by linarith only [h0]⟩)] at this
    exact this.trans (neg_le_abs _)

/-! ## The programs -/

set_option linter.unusedTactic false in
/-- In round-to-nearest, `evalM` is `evalP` (as `Mathri.Lgamma.evalM_nearest`). -/
theorem evalM_rn (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) :
    e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

/-- The binary64 program `B` on `x`, in the context `[ux, x]`. -/
def coreIR (nm : String) (B : Exp [.f64] .f64) : Exp [.u32, .f32] .f64 :=
  .call (ps := [.f64]) nm .dontCare B (.tcons (.ext (v# 1)) .tnil)

/-- `_cr`. -/
def crIR (nm : String) (B : Exp [.f64] .f64) (H : ExHash) (X : List (ℕ × ℕ)) : Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0)) (cpExcIR H X (.rnd (coreIR nm B)))

/-- `_in`, with the test `dom` of `ux`. -/
def inIR (nm : String) (B : Exp [.f64] .f64) (H : ExHash) (X : List (ℕ × ℕ))
    (dom : Exp [.u32, .f32] .bool) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.bits (v# 0)) (.ite dom (cpTail2IR H X (coreIR nm B))
    (.let_ "" (.rnd (coreIR nm B)) (.tcons (v# 0) (.tcons (v# 0) .tnil))))

variable {nm : String} {B : Exp [.f64] .f64} {G : Binary64 → Binary64}

theorem crIR_run (hB : ∀ u, B.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons u .nil) = G u)
    {H : ExHash} {X : List (ℕ × ℕ)} (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (⟨name, crIR nm B H X⟩ : Fn1).run x =
      rndF (pickZ X (ExecFloat.Binary.toNatBits x) (G (extF x))) := by
  rw [← Fn1.runM_nearest]
  unfold Fn1.runM crIR
  have hk : ∀ ux : BitVec 32, (Exp.rnd (coreIR nm B)).evalM .nearest
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = rndF (G (extF x)) := by
    intro ux; rw [evalM_rn]; exact congrArg rndF (hB (extF x))
  simp only [Exp.evalM, Env.get]
  rw [cpExcIR_evalM .nearest hok, hk, cpExc_look]
  unfold pickZ
  cases cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) <;> rfl

theorem inIR_run (hB : ∀ u, B.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons u .nil) = G u)
    {H : ExHash} {X : List (ℕ × ℕ)} (hok : cpHashOK H X = true) {dom : Exp [.u32, .f32] .bool}
    {d : ℕ → Bool} (hd : ∀ x : Binary32, dom.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        d (ExecFloat.Binary.toNatBits x)) (name : String) (x : Binary32) :
    (⟨name, inIR nm B H X dom⟩ : Fn1I).run x =
      if d (ExecFloat.Binary.toNatBits x) = true then
        ((tail2FM .nearest (pickZ X (ExecFloat.Binary.toNatBits x) (G (extF x)))).1,
          (tail2FM .nearest (pickZ X (ExecFloat.Binary.toNatBits x) (G (extF x)))).2.1)
      else (rndF (G (extF x)), rndF (G (extF x))) := by
  rw [← Fn1I.runM_nearest]
  unfold Fn1I.runM inIR
  have hk : ∀ ux : BitVec 32, (coreIR nm B).evalM .nearest
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = G (extF x) := by
    intro ux; rw [evalM_rn]; exact hB (extF x)
  have hr : ∀ a : Binary64, F64.rndM .nearest a = rndF a := fun _ => rfl
  simp only [Exp.evalM, Env.get, cpTail2IR_evalM .nearest hok, hk, evalM_rn _ dom, hd]
  split_ifs with h
  · unfold cpTail2FM pickZ
    cases cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) <;> rfl
  · rfl

end Mathri.Special.Erfinv
