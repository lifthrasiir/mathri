/-
The inverse from its parts (`inv_of`): a comparison, two steps and a limit (`Parts`), each right where the program uses it.
-/
module

public import Mathri.Special.BetaincInv.F64.Side
import Mathri.F64.Word
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv

/-- What the parts are given: the parameters, the pairs of `P` and `1 - P`, and `y` next to the root `x`. -/
structure Giv (a b ph pl qh ql : Binary64) (P x y : ℝ) : Prop where
  fa : Fin64 a
  fb : Fin64 b
  dom : IDom (val a) (val b)
  rt : Root (val a) (val b) P x
  pq : PQ P ph pl qh ql
  nx : Nx (1 / 2 ^ 60) x y

theorem IDom.symm {a b : ℝ} (h : IDom a b) : IDom b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h2, h1, by rwa [max_comm], by rwa [max_comm b a, min_comm b a], by rwa [max_comm], by rwa [max_comm b a, min_comm b a], by rwa [min_comm]⟩

theorem Giv.symm {a b ph pl qh ql : Binary64} {P x y : ℝ} (h : Giv a b ph pl qh ql P x y) : Giv b a qh ql ph pl (1 - P) (1 - x) (1 - y) :=
  ⟨h.fb, h.fa, h.dom.symm, h.rt.symm h.dom.a0 h.dom.b0, h.pq.symm, h.nx.symm⟩

theorem Giv.y0 {a b ph pl qh ql : Binary64} {P x y : ℝ} (h : Giv a b ph pl qh ql P x y) : 0 < y ∧ y < 1 := by
  obtain ⟨x0, x1, -⟩ := h.rt
  obtain ⟨n1, n2⟩ := h.nx
  have k1 := abs_le.1 n1
  have k2 := abs_le.1 n2
  exact ⟨by linarith only [k1.1, x0], by linarith only [k2.2, x1]⟩

/-- A step from `z` with the result `o`. -/
def StepTo (z o : Binary64) (y : ℝ) : Prop := SideOk o y ∧ |y - val z| ≤ 1 / 2 ^ 20 * val z

/-- **The parts of the inverse.** -/
structure Parts (f : Bool) : Prop where
  ab : ∀ {a b ph pl qh ql : Binary64} {P x y : ℝ}, Giv a b ph pl qh ql P x y → AbvOk f a b ph pl qh ql y
  is : ∀ {a b ph pl qh ql z : Binary64} {P x y : ℝ}, Giv a b ph pl qh ql P x y → Fin64 z → 1 / 2 ^ 1000 ≤ val z → val z < 1 / 2 + 1 / 2 ^ 10 →
    (1 < val a ∨ decide (d64 0x3ff0000000000000 < z * (a + b)) = true) → (istepT f a b z ph pl qh ql).2.1 = true → StepTo z (istepT f a b z ph pl qh ql).1 y
  ls : ∀ {a b ph pl qh ql z : Binary64} {P x y : ℝ}, Giv a b ph pl qh ql P x y → Fin64 z → 1 / 2 ^ 1000 ≤ val z → val z < 1 / 2 + 1 / 2 ^ 10 →
    val a ≤ 1 → decide (d64 0x3ff0000000000000 < z * (a + b)) = false → ∀ R0 R1 l0 l1 : Binary64, preT f a b ph pl qh ql = (R0, R1, l0, l1, ()) →
    decide (R0 < d64 0xc04e000000000000) = false → (lstepT f a b z R0 R1 l0 l1).2.1 = true → StepTo z (lstepT f a b z R0 R1 l0 l1).1 y
  ti : ∀ {a b ph pl qh ql : Binary64} {P x y : ℝ}, Giv a b ph pl qh ql P x y → val a ≤ 1 → ∀ R0 R1 l0 l1 : Binary64, preT f a b ph pl qh ql = (R0, R1, l0, l1, ()) →
    decide (R0 < d64 0xc04e000000000000) = true → SideOk (tinyT f R0 R1 l0 l1) y ∧ y < 1 / 2

variable {f : Bool} {a b ph pl qh ql : Binary64} {P x y : ℝ}

/-- What a step leaves to the check. -/
private theorem step_s {z o : Binary64} {s : Bool} (h : StepTo z o y) (z1 : val z < 1 / 2 + 1 / 2 ^ 10) (fz : Fin64 z)
    (hs : s = true → decide (z < d64 0x3fdff80000000000) = true) : SideOk o y ∧ y ≤ 5 / 8 ∧ (s = true → y < 1 / 2) := by
  obtain ⟨h1, h2⟩ := h
  have h2 := (abs_le.1 h2).2
  refine ⟨h1, by norm_num at z1 h2; linarith only [h2, z1], fun k => ?_⟩
  obtain ⟨g, v⟩ := of_decodes (w := 0x3fdff80000000000) (q := 1023 / 2048) (by decide +kernel)
  have := of_decide_eq_true (hs k)
  rw [lt_iff fz g, show val (d64 0x3fdff80000000000) = _ from v] at this
  push_cast at this
  norm_num at h2
  linarith only [this, h2]

theorem one_num : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩

/-- **The step, twice at most**: nothing is asked of the start `z`, nor of the result of the first step, from which the second one starts. -/
theorem mainIT_ok (H : Parts f) (G : Giv a b ph pl qh ql P x y) (z : Binary64) (s : Bool) (hs : s = true → decide (z < d64 0x3fdff80000000000) = true)
    (c : 1 < val a ∨ decide (d64 0x3ff0000000000000 < z * (a + b)) = true) : EncI (mainIT f a b ph pl qh ql z s) (onS s y) := by
  obtain ⟨y0, y1⟩ := G.y0
  have A := H.ab G
  have B := H.ab G.symm
  refine chk_of y0 z _ s _ ?_ fun u fz z0 z1 => step_s (H.is G fz z0 z1 c u) z1 fz hs
  generalize (istepT f a b z ph pl qh ql).1 = o
  have E : ∀ k l m n : Bool, decide (d64 0x3ff0000000000000 < a) = k → decide (d64 0x170000000000000 < o) = l → decide (o < d64 0x3fdff80000000000) = m →
      decide (d64 0x3ff0000000000000 < o * (a + b)) = n → againT f a b ph pl qh ql z o s =
        if (if l = true then (if m = true then (if k = true then true else n) else false) else false) = true then two2T f a b ph pl qh ql o s
        else coldT f a b ph pl qh ql z s := by rintro _ _ _ _ rfl rfl rfl rfl; rfl
  have C := coldT_ok A B y0 y1 z s
  have T : decide (o < d64 0x3fdff80000000000) = true → (1 < val a ∨ decide (d64 0x3ff0000000000000 < o * (a + b)) = true) →
      EncI (two2T f a b ph pl qh ql o s) (onS s y) := fun h d =>
    chkT_ok A B y0 y1 o _ s _ fun u fz z0 z1 => step_s (H.is G fz z0 z1 d u) z1 fz fun _ => h
  rw [E _ _ _ _ rfl rfl rfl rfl]
  cases l : decide (d64 0x170000000000000 < o) with
  | false => exact C
  | true =>
    cases m : decide (o < d64 0x3fdff80000000000) with
    | false => exact C
    | true =>
      cases k : decide (d64 0x3ff0000000000000 < a) with
      | true =>
        have := of_decide_eq_true k
        rw [lt_iff one_num.1 G.fa, one_num.2] at this
        exact T m (.inl this)
      | false =>
        cases n : decide (d64 0x3ff0000000000000 < o * (a + b)) with
        | true => exact T m (.inr n)
        | false => exact C

theorem mainT_ok (H : Parts f) (G : Giv a b ph pl qh ql P x y) (z : Binary64) (s : Bool) (hs : s = true → decide (z < d64 0x3fdff80000000000) = true) :
    EncI (mainT f a b ph pl qh ql z s) (onS s y) := by
  obtain ⟨y0, y1⟩ := G.y0
  have A := H.ab G
  have B := H.ab G.symm
  have I : (1 < val a ∨ decide (d64 0x3ff0000000000000 < z * (a + b)) = true) → EncI (mainIT f a b ph pl qh ql z s) (onS s y) := mainIT_ok H G z s hs
  have E : ∀ t : Bool, decide (d64 0x3ff0000000000000 < a) = t → mainT f a b ph pl qh ql z s =
      if t = true then mainIT f a b ph pl qh ql z s else mainLT f a b ph pl qh ql z s := by rintro _ rfl; rfl
  cases c : decide (d64 0x3ff0000000000000 < a) with
  | true =>
    rw [E true c]
    have := of_decide_eq_true c
    rw [lt_iff one_num.1 G.fa, one_num.2] at this
    exact I (.inl this)
  | false =>
    rw [E false c]
    have a1 := of_decide_eq_false c
    rw [lt_iff one_num.1 G.fa, one_num.2, not_lt] at a1
    change EncI (mainLT f a b ph pl qh ql z s) _
    obtain ⟨R0, R1, l0, l1, hp⟩ : ∃ R0 R1 l0 l1, preT f a b ph pl qh ql = (R0, R1, l0, l1, ()) := ⟨_, _, _, _, rfl⟩
    have F : ∀ t r : Bool, decide (R0 < d64 0xc04e000000000000) = t → decide (d64 0x3ff0000000000000 < z * (a + b)) = r → mainLT f a b ph pl qh ql z s =
        if t = true then sgnT f (tinyT f R0 R1 l0 l1) s else if r = true then mainIT f a b ph pl qh ql z s else logIT f a b ph pl qh ql z s R0 R1 l0 l1 := by
      rintro _ _ rfl rfl
      unfold mainLT
      rw [hp]; rfl
    cases t : decide (R0 < d64 0xc04e000000000000) with
    | true =>
      rw [F true _ t rfl]
      obtain ⟨g1, g2⟩ := H.ti G a1 R0 R1 l0 l1 hp t
      exact sgn_ok f s y0 (by linarith only [g2]) g1 fun _ k => absurd g2 (not_lt.2 k)
    | false =>
      cases r : decide (d64 0x3ff0000000000000 < z * (a + b)) with
      | true => rw [F false true t r]; exact I (.inr r)
      | false =>
        rw [F false false t r]
        exact chkT_ok A B y0 y1 z _ s _ fun u fz z0 z1 => step_s (H.ls G fz z0 z1 a1 r R0 R1 l0 l1 hp t u) z1 fz hs

/-- **The inverse, from its parts.** -/
theorem inv_of (H : Parts f) : InvOk f := by
  intro a b ph pl qh ql P x y fa fb dom rt pq nx
  have G : Giv a b ph pl qh ql P x y := ⟨fa, fb, dom, rt, pq, nx⟩
  obtain ⟨u, v, -⟩ : ∃ u v : Binary64, st0T f a b ph qh = (u, v, ()) := ⟨_, _, rfl⟩
  have E : ∀ s : Bool, decide ((st0T f a b ph qh).2.1 < d64 0x3fdff80000000000) = s → invT f a b ph pl qh ql =
      mainT f (if s = true then b else a) (if s = true then a else b) (if s = true then qh else ph) (if s = true then ql else pl) (if s = true then ph else qh)
        (if s = true then pl else ql) (if s = true then (st0T f a b ph qh).2.1 else (st0T f a b ph qh).1) s := by rintro _ rfl; rfl
  cases c : decide ((st0T f a b ph qh).2.1 < d64 0x3fdff80000000000) with
  | false => rw [E false c]; exact mainT_ok H G _ false (fun h => absurd h (by decide))
  | true =>
    rw [E true c]
    have := mainT_ok H G.symm (st0T f a b ph qh).2.1 true (fun _ => c)
    rw [show onS true (1 - y) = y by simp [onS]] at this
    exact this

end Mathri.Special.BetaincInv.F64
