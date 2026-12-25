/-
Stirling's value as the C function `lg_stirling` (`gStirC`), and its specification.
-/
module

public import Mathri.Lgamma.F64.CR.LinStir

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- Stirling's value as the C function `lg_stirling`. -/
def gStirC (a r plus : ℕ) (ly : List ℕ) : Gen (List ℕ) :=
  Gen.call "lg_stirling" .dontCare (3 + 8)
    (do
      let c ⇐ gCst
      gStir c 0 1 2 (List.range' 3 8)) ([a, r, plus] ++ ly)
    (params := ["a", "r", "plus", "ly0", "ly1", "ly2", "ly3", "ly4", "ly5", "ly6", "ly7"])

theorem gStirC_spec (ρ₀ : Env Γ₀) {a r plus : ℕ} {lyl : List ℕ} {A R : ℕ} {ly : ℤ} {pl : Bool}
    (h : StirPre A R ly) (hl : lyl.length = 8) :
    Spec ρ₀ (gStirC a r plus lyl)
      (fun vs => Has vs a (ow A) ∧ Has vs r (ow R) ∧ Has vs plus (ow (if pl then 1 else 0)) ∧
        SV vs lyl ly)
      (fun o vs => SV vs (o.take 8) (stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl).1 ∧
        Has vs (o.getD 8 0) (ow (stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl).2) ∧
        ((wE A : ℤ) - 1075 < 0 →
          |(stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl).1| ≤ 2 ^ 254 + 2 ^ 248)) := by
  set v := stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl with hv
  unfold gStirC
  have hbody : Spec (Γ₀ := []) .nil (do
      let c ← gCst
      gStir c 0 1 2 (List.range' 3 8))
      (fun vs => Has vs 0 (ow A) ∧ Has vs 1 (ow R) ∧ Has vs 2 (ow (if pl then 1 else 0)) ∧
        SV vs (List.range' 3 8) ly)
      (fun o vs => ∃ (V : List ℕ) (e : ℕ), o = V ++ [e] ∧ SV vs V v.1 ∧ Has vs e (ow v.2) ∧
        ((wE A : ℤ) - 1075 < 0 → |v.1| ≤ 2 ^ 254 + 2 ^ 248)) := by
    refine Spec.start fun vs0 ⟨h0, h1, h2, h3⟩ => ?_
    refine Spec.gen_step (gCst_spec (Γ₀ := []) .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    exact Spec.last (gStir_spec (Γ₀ := []) .nil (c := c) (pl := pl) h)
      (fun vs hx => ⟨hc.mono hx, h0.mono (by ext_tac), h1.mono (by ext_tac), h2.mono (by ext_tac),
        h3.mono (by ext_tac)⟩) fun _ _ _ h => h
  have hal : ([a, r, plus] ++ lyl).length = 3 + 8 := by simp [hl]
  refine Spec.intro fun vs0 ⟨ha, hr, hp, hly⟩ => ?_
  refine Spec.conseq ((Spec.call (ρ₀ := ρ₀) (name := "lg_stirling") (hint := .dontCare)
      (args := [a, r, plus] ++ lyl) (n := 3 + 8) hbody hal).frame (ext_stable vs0))
    (fun vs h => ?_) (fun o vs h => ?_)
  · subst h
    have aL := lval_args (vs := vs) (a := [a, r, plus] ++ lyl) (s := 3) (k := 8) (by omega)
    have tL : (([a, r, plus] ++ lyl).drop 3).take 8 = lyl := by
      simpa using List.take_of_length_le (l := lyl) (by omega)
    rw [tL] at aL
    refine ⟨⟨fun ix hix => ?_, ?_, ?_, ?_, ⟨⟨limbs_args (by omega) (by rw [tL]; exact hly.1.1),
      by simp, by rw [aL, hly.1.2.2]⟩, hly.2⟩⟩, [], by simp⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at hix
      rcases hix with h | h | h | h
      · rw [h]; exact ha.1
      · rw [h]; exact hr.1
      · rw [h]; exact hp.1
      · exact (hly.1.1 ix h).1
    · exact ⟨by simp, by simpa using ha.2⟩
    · exact ⟨by simp, by simpa using hr.2⟩
    · exact ⟨by simp, by simpa using hp.2⟩
  · obtain ⟨⟨cw, ⟨us, rfl⟩, ⟨V, e, hg, hV, he, hb⟩, hol, hok⟩, -⟩ := h
    rw [hg] at hol hok
    have hVl : V.length = 8 := hV.1.2.1
    have ho : o.length = 9 := by rw [hol]; simp [hVl]
    have htl : (o.take 8).length = V.length := by rw [List.length_take]; omega
    have hk : ∀ k < (o.take 8).length, Has vs ((o.take 8).getD k 0)
        ((([a, r, plus] ++ lyl).map (vs.getD · 0) ++ us).getD (V.getD k 0) 0) := by
      intro k hk
      have h8 : k < 8 := by rw [htl, hVl] at hk; exact hk
      have e1 : (o.take 8).getD k 0 = o.getD k 0 := by
        rw [List.getD_eq_getElem _ _ hk, List.getElem_take, List.getD_eq_getElem]
      have e2 : (V ++ [e]).getD k 0 = V.getD k 0 := List.getD_append _ _ _ _ (by omega)
      rw [e1, ← e2]
      exact hok k (by omega)
    refine ⟨⟨⟨Limbs.reidx htl hV.1.1 hk, by rw [htl, hVl],
      by rw [lval_reidx htl (fun k x => (hk k x).2), hV.1.2.2]⟩, hV.2⟩, ?_, hb⟩
    have h8 := hok 8 (by omega)
    have e3 : (V ++ [e]).getD 8 0 = e := by
      rw [List.getD_append_right _ _ _ _ (by omega), hVl]; rfl
    rw [e3] at h8
    exact ⟨h8.1, h8.2.trans he.2⟩

end Mathri.Lgamma
