/-
The ideals of a straight-line kernel (`Mathri.IR.SL.irunG`) as polynomials in two inputs `s`, `y`, by computation: a value is
`(P(s, y) + Σ L_n·π_n)/2^k`, with `π_n` the first value of the operation `n`, if it is a `sum2`, `prod2` or `dek2`. In the sum of the two
values of a kernel the `π_n` cancel, so `symRun` gives the polynomial that a form of Estrin with a double-double head stands for.
`psub` writes it in other variables, and `poly_near` compares two polynomials.
-/
module

public import Mathri.Special.GammaInc.Cheb
public import Mathri.Pow.F64.CR.DdSL
import Mathri.F64.Bits
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc.Cheb

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## Products -/

def pprod : Poly → Poly → Poly
  | [], _ => []
  | r :: p, q => padd (pmap (rprod r) q) ([] :: pprod p q)

theorem ev_pprod (t z : ℝ) : ∀ p q : Poly, ev (pprod p q) t z = ev p t z * ev q t z
  | [], q => by simp [pprod, ev]
  | r :: p, q => by
    simp only [pprod, ev_padd, ev_pmap t z (fun q => rv_rprod z r q) q, ev, ev_pprod t z p q, rv]; ring

/-! ## Values -/

structure Sy where
  k : ℕ
  P : Poly
  L : Row

/-- `Σ L_n·π_n`. -/
noncomputable def dot : Row → (ℕ → ℝ) → ℕ → ℝ
  | [], _, _ => 0
  | a :: L, π, n => a * π n + dot L π (n + 1)

theorem dot_radd (π : ℕ → ℝ) : ∀ (n : ℕ) (p q : Row), dot (radd p q) π n = dot p π n + dot q π n
  | n, [], q => by simp [radd, dot]
  | n, a :: p, [] => by simp [radd, dot]
  | n, a :: p, b :: q => by simp only [radd, dot, dot_radd π (n + 1) p q]; push_cast; ring

theorem dot_rsc (π : ℕ → ℝ) (c : Int) : ∀ (n : ℕ) (p : Row), dot (rsc c p) π n = c * dot p π n
  | n, [] => by simp [rsc, dot]
  | n, a :: p => by simp only [rsc, dot, dot_rsc π c (n + 1) p]; push_cast; ring

/-- `π_n`. -/
def atom : ℕ → Row
  | 0 => [1]
  | n + 1 => 0 :: atom n

theorem dot_atom (π : ℕ → ℝ) : ∀ n m : ℕ, dot (atom n) π m = π (m + n)
  | 0, m => by simp [atom, dot]
  | n + 1, m => by simp only [atom, dot, dot_atom π n (m + 1)]; push_cast; rw [zero_mul, zero_add]; congr 1; omega

noncomputable def Sy.val (v : Sy) (s y : ℝ) (π : ℕ → ℝ) : ℝ := (ev v.P s y + dot v.L π 0) / 2 ^ v.k

def Sy.sc (v : Sy) (c : Int) : Sy := ⟨v.k, pmap (rsc c) v.P, rsc c v.L⟩

/-- With the denominator `2^m`, `m ≥ k`. -/
def Sy.al (v : Sy) (m : ℕ) : Sy := if v.k = m then v else ⟨m, pmap (rsc (2 ^ (m - v.k))) v.P, rsc (2 ^ (m - v.k)) v.L⟩

def Sy.add (v w : Sy) : Sy :=
  let m := max v.k w.k
  ⟨m, padd (v.al m).P (w.al m).P, radd (v.al m).L (w.al m).L⟩

/-- A product of polynomials, or with a constant. -/
def Sy.mul (v w : Sy) : Option Sy :=
  match v.L, w.L with
  | [], [] => some ⟨v.k + w.k, pprod v.P w.P, []⟩
  | _ :: _, [] => match w.P with
    | [[c]] => some ⟨v.k + w.k, pmap (rsc c) v.P, rsc c v.L⟩
    | _ => none
  | [], _ :: _ => match v.P with
    | [[c]] => some ⟨v.k + w.k, pmap (rsc c) w.P, rsc c w.L⟩
    | _ => none
  | _, _ => none

section
variable {s y : ℝ} {π : ℕ → ℝ}

theorem Sy.val_sc (v : Sy) (c : Int) : (v.sc c).val s y π = c * v.val s y π := by
  simp only [Sy.val, Sy.sc, ev_sc, dot_rsc]; ring

theorem Sy.al_k (v : Sy) (m : ℕ) : (v.al m).k = m := by unfold Sy.al; split_ifs with h <;> simp [h]

theorem Sy.val_al (v : Sy) {m : ℕ} (h : v.k ≤ m) : (v.al m).val s y π = v.val s y π := by
  unfold Sy.al
  split_ifs with e
  · rfl
  · simp only [Sy.val, ev_sc, dot_rsc]
    have : (2 : ℝ) ^ m = 2 ^ (m - v.k) * 2 ^ v.k := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; field_simp

theorem Sy.val_add (v w : Sy) : (v.add w).val s y π = v.val s y π + w.val s y π := by
  rw [← v.val_al (le_max_left v.k w.k), ← w.val_al (le_max_right v.k w.k)]
  simp only [Sy.val, Sy.add, Sy.al_k, ev_padd, dot_radd]; ring

theorem Sy.val_mul {v w u : Sy} (h : v.mul w = some u) : u.val s y π = v.val s y π * w.val s y π := by
  unfold Sy.mul at h
  split at h
  · rename_i e1 e2
    obtain rfl := Option.some.inj h
    simp only [Sy.val, e1, e2, dot, ev_pprod]
    rw [pow_add]; field_simp; ring
  · rename_i e2
    split at h
    · rename_i c e3
      obtain rfl := Option.some.inj h
      simp only [Sy.val, e2, e3, dot, ev, rv, ev_sc, dot_rsc]
      rw [pow_add]; field_simp; ring
    · exact absurd h (by simp)
  · rename_i e1 e2
    split at h
    · rename_i c e3
      obtain rfl := Option.some.inj h
      simp only [Sy.val, e1, e3, dot, ev, rv, ev_sc, dot_rsc]
      rw [pow_add]; field_simp; ring
    · exact absurd h (by simp)
  · exact absurd h (by simp)
end

/-! ## Constants -/

/-- `n` with the sign of the word `w`. -/
def wsg (w n : ℕ) : Int := if w < 2 ^ 63 then .ofNat n else -.ofNat n

/-- A word as an integer over `2^k`, `k = 1075 - E` or less if the significand ends in zeros. -/
def wsy (w : ℕ) : Option Sy :=
  if w = 0 then some ⟨0, [], []⟩ else
    let E := w / 2 ^ 52 % 2048
    let M := 2 ^ 52 + w % 2 ^ 52
    let t := min (Nat.log2 (Nat.gcd M (2 ^ 52))) (1075 - E)
    if w < 2 ^ 64 ∧ 0 < E ∧ E + t ≤ 1075 ∧ M % 2 ^ t = 0 then
      some ⟨1075 - (E + t), [[wsg w (M / 2 ^ t)]], []⟩
    else none

theorem wsy_val {w : ℕ} {v : Sy} (h : wsy w = some v) (s y : ℝ) (π : ℕ → ℝ) : val (SL.word w) = v.val s y π := by
  unfold wsy at h
  split_ifs at h with h0
  · obtain rfl := Option.some.inj h
    subst h0
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    simp only [Sy.val, ev, dot]
    exact this.2.trans (by norm_num)
  · dsimp only at h
    split_ifs at h with hc
    obtain ⟨hw, hE0, hE, ht⟩ := hc
    obtain rfl := Option.some.inj h
    generalize min (Nat.log2 (Nat.gcd (2 ^ 52 + w % 2 ^ 52) (2 ^ 52))) (1075 - w / 2 ^ 52 % 2048) = t at *
    set E := w / 2 ^ 52 % 2048 with hEd
    obtain ⟨f, v⟩ := val_ofNatBits_normal (decide (2 ^ 63 ≤ w)) E (w % 2 ^ 52) hE0 (by omega) (Nat.mod_lt _ (by norm_num))
    have e : (if decide (2 ^ 63 ≤ w) = true then 2 ^ 63 else 0) + E * 2 ^ 52 + w % 2 ^ 52 = w := by
      by_cases hs : 2 ^ 63 ≤ w <;> simp only [hs, decide_true, decide_false, ite_true] <;> simp <;> omega
    rw [e] at v
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ht
    have hq' : (2 ^ 52 + w % 2 ^ 52) / 2 ^ t = q := by rw [hq]; exact Nat.mul_div_cancel_left _ (by positivity)
    have p : (2 : ℝ) ^ ((E : ℤ) - 1075) * 2 ^ t * 2 ^ (1075 - (E + t)) = 1 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_zero (2 : ℝ)]
      congr 1; omega
    simp only [Sy.val, ev, dot, rv, hq']
    rw [eq_div_iff (by positivity)]
    unfold SL.word
    rw [v, hq]
    have hc : ∀ n : ℕ, ((Int.ofNat n : ℤ) : ℝ) = n := fun n => by rw [Int.ofNat_eq_natCast]; exact Int.cast_natCast n
    by_cases hs : w < 2 ^ 63
    · have hs' : ¬ 2 ^ 63 ≤ w := by omega
      have g : ((wsg w q : Int) : ℝ) = q := by unfold wsg; rw [ite_eq_left hs, hc]
      rw [g, ite_eq_right (by simpa using hs')]; push_cast
      linear_combination (q : ℝ) * p
    · have hs' : 2 ^ 63 ≤ w := by omega
      have g : ((wsg w q : Int) : ℝ) = -q := by unfold wsg; rw [ite_eq_right hs, Int.cast_neg, hc]
      rw [g, ite_eq_left (by simpa using hs')]; push_cast
      linear_combination -(q : ℝ) * p

/-! ## The run -/

def argSy (as : List Sy) : SL.Arg → Option Sy
  | .v i => as[i]?
  | .n i => (as[i]?).map (·.sc (-1))
  | .c w => wsy w

/-- The values of the operation `n`. -/
def opSy (n : ℕ) (as : List Sy) : SL.Op → Option (List Sy)
  | .mul a b => do return [← (← argSy as a).mul (← argSy as b)]
  | .add a b => do return [(← argSy as a).add (← argSy as b)]
  | .sub a b => do return [(← argSy as a).add ((← argSy as b).sc (-1))]
  | .fma a b c => do return [(← (← argSy as a).mul (← argSy as b)).add (← argSy as c)]
  | .div _ _ => none
  | .sum2 a b => do return [((← argSy as a).add (← argSy as b)).add ⟨0, [], rsc (-1) (atom n)⟩, ⟨0, [], atom n⟩]
  | .prod2 a b | .dek2 a b => do return [(← (← argSy as a).mul (← argSy as b)).add ⟨0, [], rsc (-1) (atom n)⟩, ⟨0, [], atom n⟩]

def symRun : ℕ → List SL.Op → List Sy → Option (List Sy)
  | _, [], as => some as
  | n, o :: os, as => do symRun (n + 1) os ((← opSy n as o) ++ as)

/-- The values are the ideals. -/
def Sys (s y : ℝ) (π : ℕ → ℝ) (as : List Sy) (Xs : List ℝ) : Prop := List.Forall₂ (fun a X => X = a.val s y π) as Xs

section
variable {s y : ℝ} {π : ℕ → ℝ}

theorem Sys.get {as : List Sy} {Xs : List ℝ} (h : Sys s y π as Xs) : ∀ {i : ℕ} {a : Sy}, as[i]? = some a → Xs.getD i 0 = a.val s y π := by
  induction h with
  | nil => intro i a hi; simp at hi
  | cons e _ ih =>
    intro i a hi
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simpa using e
    | succ i => simp only [List.getElem?_cons_succ] at hi; simpa using ih hi

theorem argSy_val {as : List Sy} {Xs : List ℝ} (h : Sys s y π as Xs) {a : SL.Arg} {v : Sy} (hv : argSy as a = some v) :
    a.ideal Xs = v.val s y π := by
  cases a with
  | v i => exact h.get hv
  | n i =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv
    simp only [SL.Arg.ideal, h.get hu, Sy.val_sc]; push_cast; ring
  | c w => exact wsy_val hv s y π

theorem opSy_val {n : ℕ} {as rs : List Sy} {Xs : List ℝ} (h : Sys s y π as Xs) {o : SL.Op} (ho : opSy n as o = some rs) :
    Sys s y π rs (o.idealG (π n) Xs) := by
  have at1 : (⟨0, [], atom n⟩ : Sy).val s y π = π n := by simp [Sy.val, ev, dot_atom]
  have at2 : (⟨0, [], rsc (-1) (atom n)⟩ : Sy).val s y π = -π n := by simp [Sy.val, ev, dot_rsc, dot_atom]
  cases o with
  | div a b => simp [opSy] at ho
  | mul a b =>
    simp only [opSy, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at ho
    obtain ⟨u, hu, w, hw, m, hm, rfl⟩ := ho
    exact .cons (by rw [argSy_val h hu, argSy_val h hw, Sy.val_mul hm]) .nil
  | add a b =>
    simp only [opSy, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at ho
    obtain ⟨u, hu, w, hw, rfl⟩ := ho
    exact .cons (by rw [argSy_val h hu, argSy_val h hw, Sy.val_add]) .nil
  | sub a b =>
    simp only [opSy, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at ho
    obtain ⟨u, hu, w, hw, rfl⟩ := ho
    exact .cons (by rw [argSy_val h hu, argSy_val h hw, Sy.val_add, Sy.val_sc]; push_cast; ring) .nil
  | fma a b c =>
    simp only [opSy, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at ho
    obtain ⟨u, hu, w, hw, m, hm, x, hx, rfl⟩ := ho
    exact .cons (by rw [argSy_val h hu, argSy_val h hw, argSy_val h hx, Sy.val_add, Sy.val_mul hm]) .nil
  | sum2 a b =>
    simp only [opSy, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at ho
    obtain ⟨u, hu, w, hw, rfl⟩ := ho
    exact .cons (by rw [argSy_val h hu, argSy_val h hw, Sy.val_add, Sy.val_add, at2]; ring) (.cons at1.symm .nil)
  | prod2 a b =>
    simp only [opSy, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at ho
    obtain ⟨u, hu, w, hw, m, hm, rfl⟩ := ho
    exact .cons (by rw [argSy_val h hu, argSy_val h hw, Sy.val_add, Sy.val_mul hm, at2]; ring) (.cons at1.symm .nil)
  | dek2 a b =>
    simp only [opSy, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at ho
    obtain ⟨u, hu, w, hw, m, hm, rfl⟩ := ho
    exact .cons (by rw [argSy_val h hu, argSy_val h hw, Sy.val_add, Sy.val_mul hm, at2]; ring) (.cons at1.symm .nil)

theorem symRun_val : ∀ (os : List SL.Op) (n : ℕ) {as rs : List Sy} (ps : List ℝ) {Xs : List ℝ}, (∀ m, ps.getD m 0 = π (n + m)) →
    Sys s y π as Xs → symRun n os as = some rs → Sys s y π rs (SL.irunG os ps Xs)
  | [], n, as, rs, ps, Xs, _, h, hr => by obtain rfl := Option.some.inj hr; exact h
  | o :: os, n, as, rs, ps, Xs, hp, h, hr => by
    simp only [symRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨r, h1, h2⟩ := hr
    have e : ps.headD 0 = π n := by have := hp 0; cases ps <;> simpa using this
    refine symRun_val os (n + 1) ps.tail (fun m => ?_) ?_ h2
    · have := hp (m + 1)
      rw [show n + 1 + m = n + (m + 1) by omega, ← this]
      cases ps <;> simp
    · rw [e]; exact List.rel_append (opSy_val h h1) h
end

/-- The values `i` and `j` of the kernel add up to `P/2^k`. -/
def symOK (os : List SL.Op) (as : List Sy) (i j k : ℕ) (P : Poly) : Bool :=
  match symRun 0 os as with
  | none => false
  | some rs => match rs[i]?, rs[j]? with
    | some a, some b => let c := a.add b; decide (c.k = k) && decide (c.P = P) && c.L.all (· == 0)
    | _, _ => false

theorem symOK_val {os : List SL.Op} {as : List Sy} {i j k : ℕ} {P : Poly} (H : symOK os as i j k P = true) {s y : ℝ}
    {xs : List Binary64} {Xs : List ℝ} (h : ∀ π, Sys s y π as Xs) :
    (SL.irun os xs Xs).getD i 0 + (SL.irun os xs Xs).getD j 0 = ev P s y / 2 ^ k := by
  obtain ⟨ps, e⟩ := SL.irun_eq os xs Xs
  rw [e]
  unfold symOK at H
  split at H
  · exact absurd H (by simp)
  rename_i rs hr
  split at H
  · rename_i a b ha hb
    have R := symRun_val (π := fun m => ps.getD m 0) os 0 ps (fun m => by rw [zero_add]) (h _) hr
    rw [R.get ha, R.get hb, ← Sy.val_add]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at H
    obtain ⟨⟨h1, h2⟩, h3⟩ := H
    have d0 : ∀ (L : Row) (π : ℕ → ℝ) (n : ℕ), L.all (· == 0) = true → dot L π n = 0 := fun L => by
      induction L with
      | nil => intros; rfl
      | cons a L ih =>
        intro π n hL
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hL
        simp only [dot, hL.1, ih π (n + 1) hL.2]; simp
    simp only [Sy.val, h1, h2, d0 _ _ _ h3, add_zero]
  · exact absurd H (by simp)

/-! ## Other variables -/

/-- `D^n·p((a + b·z)/D)`, for a row of at most `n` terms. -/
def rsub (a b D : Int) : ℕ → Row → Row
  | _, [] => []
  | 0, _ :: _ => []
  | n + 1, c :: p => radd [c * D ^ (n + 1)] (let q := rsub a b D n p; radd (rsc a q) (0 :: rsc b q))

theorem rv_rsub {a b D : Int} (hD : (D : ℝ) ≠ 0) (z : ℝ) : ∀ (n : ℕ) (p : Row), p.length ≤ n →
    rv (rsub a b D n p) z = D ^ n * rv p ((a + b * z) / D)
  | n, [], _ => by simp [rsub, rv]
  | 0, _ :: _, h => by simp at h
  | n + 1, c :: p, h => by
    simp only [rsub, rv_radd, rv_rsc, rv, rv_rsub hD z n p (by simpa using h)]
    push_cast; field_simp; ring

/-- `D^n·E^m·p((A + B·t)/E, (a + b·z)/D)`. -/
def psub (A B E a b D : Int) (n : ℕ) : ℕ → Poly → Poly
  | _, [] => []
  | 0, _ :: _ => []
  | m + 1, r :: p => padd [rsc (E ^ (m + 1)) (rsub a b D n r)] (pt A B (psub A B E a b D n m p))

theorem ev_psub {A B E a b D : Int} (hE : (E : ℝ) ≠ 0) (hD : (D : ℝ) ≠ 0) (n : ℕ) (t z : ℝ) : ∀ (m : ℕ) (p : Poly), p.length ≤ m →
    (∀ r ∈ p, r.length ≤ n) → ev (psub A B E a b D n m p) t z = D ^ n * E ^ m * ev p ((A + B * t) / E) ((a + b * z) / D)
  | m, [], _, _ => by simp [psub, ev]
  | 0, _ :: _, h, _ => by simp at h
  | m + 1, r :: p, h, hr => by
    simp only [psub, ev_padd, ev_pt, ev, rv_rsc, rv_rsub hD z n r (hr r (by simp)),
      ev_psub hE hD n t z m p (by simpa using h) (fun q hq => hr q (by simp [hq]))]
    push_cast; field_simp; ring

/-- `|p/2^k - q/2^j| ≤ e/2^90` in the variables of `q`. -/
def nearOK (A B E a b D : Int) (n m k j : ℕ) (p q : Poly) (e : ℕ) : Bool :=
  decide (0 < E ∧ 0 < D ∧ p.length ≤ m) && p.all (fun r => decide (r.length ≤ n)) &&
    decide (pmag (pE (padd (pmap (rsc (2 ^ j)) (psub A B E a b D n m p)) (pmap (rsc (-(2 ^ k * D ^ n * E ^ m))) q))) * 2 ^ 90 ≤
      e * 2 ^ (k + j) * D ^ n * E ^ m)

theorem poly_near {A B E a b D : Int} {n m k j : ℕ} {p q : Poly} {e : ℕ} (H : nearOK A B E a b D n m k j p q e = true) {t z : ℝ}
    (ht : |t| ≤ 2) (hz : |z| ≤ 2) : |ev p ((A + B * t) / E) ((a + b * z) / D) / 2 ^ k - ev q t z / 2 ^ j| ≤ e / 2 ^ 90 := by
  simp only [nearOK, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨hE, hD, hm⟩, hn⟩, hb⟩ := H
  have E0 : (0 : ℝ) < E := by exact_mod_cast hE
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hn' : ∀ r ∈ p, r.length ≤ n := fun r hr => by simpa using List.all_eq_true.1 hn r hr
  have hv := abs_ev_le ht hz (padd (pmap (rsc (2 ^ j)) (psub A B E a b D n m p)) (pmap (rsc (-(2 ^ k * D ^ n * E ^ m))) q))
  have hb' : (pmag (pE (padd (pmap (rsc (2 ^ j)) (psub A B E a b D n m p)) (pmap (rsc (-(2 ^ k * D ^ n * E ^ m))) q))) : ℝ) * 2 ^ 90 ≤
      e * 2 ^ (k + j) * D ^ n * E ^ m := by exact_mod_cast hb
  rw [ev_padd, ev_sc, ev_sc, ev_psub E0.ne' D0.ne' n t z m p hm hn'] at hv
  set u := ev p ((A + B * t) / E) ((a + b * z) / D)
  have K : (0 : ℝ) < 2 ^ k * 2 ^ j * (D ^ n * E ^ m) := by positivity
  have e1 : ((2 ^ j : Int) : ℝ) * (D ^ n * E ^ m * u) + ((-(2 ^ k * D ^ n * E ^ m) : Int) : ℝ) * ev q t z =
      (u / 2 ^ k - ev q t z / 2 ^ j) * (2 ^ k * 2 ^ j * (D ^ n * E ^ m)) := by push_cast; field_simp; ring
  rw [e1, abs_mul, abs_of_pos K] at hv
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ K
  calc _ = |u / 2 ^ k - ev q t z / 2 ^ j| * (2 ^ k * 2 ^ j * (D ^ n * E ^ m)) * 2 ^ 90 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (by positivity)
    _ ≤ _ := hb'
    _ = _ := by rw [pow_add]; ring

end Mathri.Special.GammaInc.Cheb
